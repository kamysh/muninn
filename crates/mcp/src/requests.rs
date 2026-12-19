//! Recoverable searches persist the resolved intent before starting index work.
use crate::tools::{self, SearchContext, SearchParams};
use anyhow::{bail, ensure, Context, Result};
use muninn_core::{db, family_store, knowledge, owned_control, repo_resolver, store, worktrees};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use uuid::Uuid;

#[derive(Deserialize, Serialize)]
struct Intent {
    tool: String,
    args: Value,
    git_dir: Option<PathBuf>,
}

async fn target(ctx: &SearchContext, args: &Value) -> Result<(Uuid, PathBuf, Option<PathBuf>)> {
    let locator = args["repo"]
        .as_str()
        .or_else(|| args["cwd"].as_str())
        .context("provide repo or cwd for a recoverable search")?;
    let path = Path::new(locator);
    if let Some(git) = repo_resolver::discover_git_checkout(path).await? {
        let family = worktrees::registered_family(&ctx.client, &git.root)
            .await?
            .context("repository family is not registered")?;
        return Ok((family.id, git.root, Some(git.git_dir)));
    }
    let repo = tools::resolve_repo(
        &ctx.client,
        &SearchParams {
            query: String::new(),
            repo: Some(locator.to_owned()),
            cwd: None,
            limit: None,
            exact: None,
        },
    )
    .await?;
    Ok((repo.id, PathBuf::from(repo.path), None))
}

pub async fn search(ctx: &SearchContext, tool: &str, args: Value) -> Result<Value> {
    let id = match args.get("operation_id") {
        None => Uuid::new_v4().to_string(),
        Some(v) => v
            .as_str()
            .context("operation_id must be a UUID")?
            .to_owned(),
    };
    match start(ctx, tool, &id, args).await {
        Err(error) if error.is::<tokio_postgres::Error>() => Err(error.context(format!(
            "database error, retry the same search with operation_id {id}"
        ))),
        result => result,
    }
}

pub(super) async fn start(
    ctx: &SearchContext,
    tool: &str,
    id: &str,
    mut args: Value,
) -> Result<Value> {
    let arrival = Instant::now();
    let submitted = std::time::SystemTime::now();
    let is_search = matches!(
        tool,
        "search_fulltext" | "search_hybrid" | "search_semantic" | "search_structural"
    );
    if is_search && tool != "search_structural" {
        let params: SearchParams = serde_json::from_value(args.clone())?;
        tools::normalize_limit(params.limit)?;
    }
    let id = Uuid::parse_str(id)?.to_string();
    let (family, root, git_dir) = target(ctx, &args).await?;
    let unpublished = if is_search && git_dir.is_some() {
        match worktrees::resolve(&ctx.client, &root).await {
            Ok(Some(_)) => false,
            Ok(None) => !store::get_repo_by_path(&ctx.client, &root.to_string_lossy())
                .await?
                .is_some_and(|repo| repo.ever_indexed),
            Err(e) if e.is::<worktrees::PendingIndex>() => true,
            Err(e) => return Err(e),
        }
    } else {
        false
    };
    let blocked = if unpublished {
        let git = repo_resolver::discover_git_checkout(&root)
            .await?
            .context("checkout disappeared")?;
        repo_resolver::inspect_git_operation_state(&git)
            .await?
            .is_blocked()
    } else {
        false
    };
    args["repo"] = serde_json::to_value(root)?;
    let fields = args
        .as_object_mut()
        .context("search arguments must be an object")?;
    fields.remove("operation_id");
    fields.remove("cwd");
    let intent = serde_json::to_value(Intent {
        tool: tool.to_owned(),
        args,
        git_dir,
    })?;
    let mut client =
        db::connect_with_app_name(&ctx.config.database, "muninn-mcp-search-receipt").await?;
    let schema = store::repo_schema(family);
    let receipt_table = format!("{schema}.receipts");
    if !client
        .query_one("SELECT to_regclass($1) IS NOT NULL", &[&receipt_table])
        .await?
        .get::<_, bool>(0)
    {
        db::run_repo_migrations(&mut client, &schema).await?;
    }
    let tx = client
        .transaction()
        .await
        .context("retry saving this request with the same operation ID")?;
    if is_search {
        // Serialize only admission. The lock ends before any indexing or provider work.
        tx.execute("SELECT pg_advisory_xact_lock(6802175552911)", &[])
            .await?;
    }
    ensure!(
        !owned_control::marker_exists(&tx, &id).await?,
        "operation ID already used"
    );
    if owned_control::claim_mcp_request(&tx, &id, family).await? {
        if is_search {
            let slot=tx.query_opt(
              "SELECT n::smallint FROM generate_series(0,3) AS n
              WHERE NOT EXISTS (SELECT 1 FROM mcp_request_owners o WHERE o.family_id IS NOT NULL AND o.search_slot=n)
              ORDER BY n LIMIT 1",
              &[],
            ).await?;
            let Some(slot) = slot else {
                tx.rollback().await?;
                return Ok(
                    json!({"status":"busy","accepted":false,"retryable":true,"retry_after_ms":RETRY_MS}),
                );
            };
            let number: i16 = slot.get(0);
            tx.execute(
              "UPDATE mcp_request_owners SET search_slot=$2,submitted_at=$3 WHERE operation_id=$1",
              &[&id,&number,&submitted],
            ).await?;
        }
        ensure!(
            owned_control::accept_receipt(&tx, &schema, &id, &intent, &json!({})).await?,
            "request ID already has a receipt"
        );
    } else {
        ensure!(
            owned_control::mcp_request_owner(&tx, &id).await? == Some(Some(family)),
            "operation ID already used"
        );
        let receipt = owned_control::read_receipt(&tx, &schema, &id)
            .await?
            .context("saved search receipt unavailable")?;
        ensure!(
            receipt.input.as_ref() == Some(&intent),
            "operation ID already bound to a different request"
        );
    }
    // This dedicated connection bridges admission and execution. A watcher
    // cannot race a new ticket between commit and the first worker statement.
    // Dropping the connection releases the session lock even on timeout.
    if is_search && !blocked {
        tx.query_one(
            "SELECT pg_try_advisory_lock(hashtextextended($1, 3971))",
            &[&id],
        )
        .await?;
    }
    tx.commit()
        .await
        .with_context(|| format!("save outcome unknown, retry with operation_id {id}"))?;
    if is_search {
        ensure!(
            !blocked,
            "indexing blocked by an incomplete Git operation, resume with continue_request using operation_id {id}"
        );
        let work = execute_ticket(ctx, family, &id, &mut client);
        let result = if unpublished {
            // Leave room for serializing the indexing response. Cancellation
            // drops only the attempt lock. The watcher retains the ticket.
            match tokio::time::timeout_at(arrival + Duration::from_millis(1750), work).await {
                Ok(result) => result,
                Err(_) => Ok(json!({"status":"indexing","operation_id":id,"finished":false})),
            }
        } else {
            // An existing view requires a real result, even for a late save.
            work.await
        };
        if arrival.elapsed() > Duration::from_secs(2) {
            tracing::warn!(%id,elapsed_ms=arrival.elapsed().as_millis(),"search exceeded the warm response budget");
        }
        return result.with_context(|| {
            format!(
            "request {id} remains recoverable with continue_request if its checkout is available"
        )
        });
    }
    let result = complete(ctx, family, &id).await.with_context(|| {
        format!(
            "request {id} remains recoverable with continue_request if its checkout is available"
        )
    })?;
    Ok(result)
}

/// An unowned ID may belong to another kind of operation.
pub async fn resume(ctx: &SearchContext, id: &str) -> Result<Option<Value>> {
    let Ok(id) = Uuid::parse_str(id) else {
        return Ok(None);
    };
    let id = id.to_string();
    let Some(owner) = owned_control::mcp_request_owner(ctx.client.as_ref(), &id).await? else {
        return Ok(None);
    };
    let Some(family) = owner else {
        return Ok(Some(
            json!({"resumed": false, "guidance": "The request family was removed and the operation ID has been retained."}),
        ));
    };
    let result = complete(ctx, family, &id).await?;
    if result.get("finished") == Some(&Value::Bool(false)) {
        return Ok(Some(result));
    }
    Ok(Some(
        json!({"resumed": true, "finished": true, "result": result}),
    ))
}

async fn complete(ctx: &SearchContext, family: Uuid, id: &str) -> Result<Value> {
    let client = ctx.client.as_ref();
    let schema = store::repo_schema(family);
    let registration = family_store::get_family(client, family)
        .await?
        .context("search family removed")?;
    ensure!(registration.retired_at.is_none(), "search family retired");
    let receipt = owned_control::read_receipt(client, &schema, id)
        .await?
        .context("saved search receipt unavailable")?;
    if receipt.state == "finished" {
        return receipt.result.context("finished search has no result");
    }
    let intent: Intent =
        serde_json::from_value(receipt.input.context("saved search missing intent")?)?;
    if !matches!(
        intent.tool.as_str(),
        "record_knowledge" | "delete_knowledge"
    ) {
        // An explicit takeover finishes the saved attempt. If another worker
        // already owns the lock run_search returns progress immediately.
        return run_search(ctx, family, id).await;
    }
    let (current_family, current_root, git_dir) = target(ctx, &intent.args).await?;
    ensure!(
        family == current_family
            && git_dir == intent.git_dir
            && current_root.as_os_str()
                == intent.args["repo"]
                    .as_str()
                    .context("saved search missing root")?,
        "the saved search checkout is no longer at its recorded location"
    );
    complete_note(ctx, family, id, &schema, intent).await
}

enum NoteAction {
    Write(Box<tools::PreparedNote>),
    Delete(knowledge::NoteLocation, Uuid),
}

async fn complete_note(
    ctx: &SearchContext,
    family: Uuid,
    id: &str,
    schema: &str,
    intent: Intent,
) -> Result<Value> {
    // Providers run before the row lock. At most one mutation and receipt
    // commit, even when two connections prepare the same intent.
    let action = if intent.tool == "record_knowledge" {
        let prepared = tools::prepare_note(ctx, serde_json::from_value(intent.args)?).await?;
        ensure!(
            prepared.location.family_id == Some(family),
            "note family has no scoped policy"
        );
        NoteAction::Write(Box::new(prepared))
    } else {
        let params: tools::DeleteKnowledgeParams = serde_json::from_value(intent.args)?;
        let repo = params
            .repo
            .context("repository required to continue a note deletion")?;
        let location = knowledge::NoteLocation::resolve(&ctx.client, &repo).await?;
        ensure!(
            location.family_id == Some(family),
            "note family has no scoped policy"
        );
        NoteAction::Delete(location, Uuid::parse_str(&params.id)?)
    };
    let mut writer =
        db::connect_with_app_name(&ctx.config.database, "muninn-mcp-note-receipt").await?;
    let tx = writer.transaction().await?;
    tx.query_one(
        "SELECT id FROM public.repos WHERE id=$1 AND retired_at IS NULL FOR KEY SHARE",
        &[&family],
    )
    .await?;
    let receipt = owned_control::lock_receipt(&tx, schema, id)
        .await?
        .context("saved note request unavailable")?;
    if receipt.state == "finished" {
        return receipt
            .result
            .context("finished note request has no result");
    }
    let result = match action {
        NoteAction::Write(prepared) => {
            serde_json::to_value(tools::write_note(&tx, *prepared).await?)?
        }
        NoteAction::Delete(location, id) => {
            json!({"deleted": knowledge::delete_scoped(&tx, &location, id).await?})
        }
    };
    ensure!(owned_control::finish_receipt(&tx, schema, id, &result).await? == 1);
    tx.commit().await?;
    Ok(result)
}

async fn execute(ctx: &SearchContext, tool: &str, args: Value) -> Result<Value> {
    let result = match tool {
        "search_hybrid" => tools::search_hybrid(ctx, serde_json::from_value(args)?).await?,
        "search_fulltext" => tools::search_fulltext(ctx, serde_json::from_value(args)?).await?,
        "search_semantic" => tools::search_semantic(ctx, serde_json::from_value(args)?).await?,
        "search_structural" => {
            return tools::search_structural(ctx, serde_json::from_value(args)?).await
        }
        _ => bail!("unknown search: {tool}"),
    };
    Ok(serde_json::to_value(result)?)
}

use muninn_core::{
    config::GlobalConfig,
    embeddings::{expected_dimension, make_backend},
};
use std::sync::Arc;
use tokio::time::{Duration, Instant};

const RETRY_MS: u64 = 500;

fn pending(id: &str) -> Value {
    json!({"status":"pending","operation_id":id,"finished":false})
}

// A transaction-scoped lock guards each attempt. Losing its connection
// releases ownership without losing the committed ticket.
async fn run_search(ctx: &SearchContext, family: Uuid, id: &str) -> Result<Value> {
    let mut worker =
        db::connect_with_app_name(&ctx.config.database, "muninn-search-worker").await?;
    execute_ticket(ctx, family, id, &mut worker).await
}

async fn execute_ticket(
    ctx: &SearchContext,
    family: Uuid,
    id: &str,
    worker: &mut tokio_postgres::Client,
) -> Result<Value> {
    let tx = worker.transaction().await?;
    if !tx
        .query_one(
            "SELECT pg_try_advisory_xact_lock(hashtextextended($1, 3971))",
            &[&id],
        )
        .await?
        .get::<_, bool>(0)
    {
        return Ok(pending(id));
    }
    let schema = store::repo_schema(family);
    ensure!(
        owned_control::mcp_request_owner(&tx, id).await? == Some(Some(family)),
        "expired search ID"
    );
    let receipt = owned_control::read_receipt(&tx, &schema, id)
        .await?
        .context("expired search ID")?;
    if receipt.state == "finished" {
        return receipt.result.context("missing saved result");
    }
    let intent: Intent = serde_json::from_value(receipt.input.context("missing search intent")?)?;
    let (owner, root, git_dir) = target(ctx, &intent.args).await?;
    ensure!(
        owner == family
            && intent.git_dir == git_dir
            && Some(root.as_os_str()) == intent.args["repo"].as_str().map(std::ffi::OsStr::new),
        "saved checkout changed"
    );
    let result = execute(ctx, &intent.tool, intent.args).await?;
    // Serialize the publication with retirement, without pinning the
    // registration for the duration of a slow checkout build.
    tx.query_opt(
        "SELECT id FROM repos WHERE id=$1 AND retired_at IS NULL FOR SHARE",
        &[&family],
    )
    .await?
    .context("expired search ID")?;
    ensure!(
        owned_control::mcp_request_owner(&tx, id).await? == Some(Some(family)),
        "expired search ID"
    );
    let changed = owned_control::finish_receipt(&tx, &schema, id, &result).await?;
    let reply = if changed == 1 {
        result
    } else {
        owned_control::read_receipt(&tx, &schema, id)
            .await?
            .and_then(|r| r.result)
            .context("expired search ID")?
    };
    release(&tx, id).await?;
    tx.commit().await?;
    Ok(reply)
}

pub async fn release(client: &impl tokio_postgres::GenericClient, id: &str) -> Result<()> {
    client.execute(
        "UPDATE mcp_request_owners SET search_slot=NULL WHERE operation_id=$1 AND search_slot IS NOT NULL",
        &[&id],
    ).await?;
    Ok(())
}

async fn recover_loop(cfg: &GlobalConfig) -> Result<()> {
    let client =
        Arc::new(db::connect_with_app_name(&cfg.database, "muninn-search-recovery").await?);
    let ctx = Arc::new(SearchContext {
        client: client.clone(),
        config: cfg.clone(),
        family_embedders: Default::default(),
        embedder: Arc::from(make_backend(&cfg.embeddings)),
        embedding_dim: expected_dimension(&cfg.embeddings),
        record_usage: false,
    });
    let mut active = std::collections::HashMap::new();
    let mut tasks = tokio::task::JoinSet::new();
    loop {
        while let Some(done) = tasks.try_join_next() {
            let id: String = done?;
            active.remove(&id);
        }
        let tickets = client
            .query(
                "SELECT operation_id,family_id FROM mcp_request_owners
             WHERE search_slot IS NOT NULL AND family_id IS NOT NULL ORDER BY search_slot",
                &[],
            )
            .await?;
        if tickets.is_empty() && active.is_empty() {
            worktrees::clear_vector_cache().await;
        }
        for row in tickets {
            let id: String = row.get(0);
            let family: Uuid = row.get(1);
            if active.contains_key(&id) {
                continue;
            }
            let context = ctx.clone();
            let ticket = id.clone();
            let handle = tasks.spawn(async move {
                if let Err(error) = run_search(&context, family, &ticket).await {
                    tracing::debug!(%error,"saved search remains pending");
                }
                ticket
            });
            active.insert(id, handle);
        }
        tokio::time::sleep(Duration::from_millis(250)).await;
    }
}

pub async fn recover(cfg: GlobalConfig) {
    loop {
        if let Err(error) = recover_loop(&cfg).await {
            tracing::warn!(%error,"reconnecting search recovery");
        }
        tokio::time::sleep(Duration::from_secs(1)).await;
    }
}
