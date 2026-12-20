//! First search of a linked checkout must register and publish it on demand.
use super::{dispatch_tool, tools::SearchContext};
use anyhow::{ensure, Context, Result};
use muninn_core::{
    config::GlobalConfig,
    db,
    embeddings::{EmbedFuture, EmbeddingBackend},
    repo_resolver, store, worktrees,
};
use serde::Deserialize;
use serde_json::json;
use std::{fs, path::Path, process::Command, sync::Arc};
use tokio_postgres::NoTls;
use uuid::Uuid;

#[derive(Deserialize)]
struct Target {
    host: String,
    port: u16,
    database: String,
    user: String,
    password: String,
    run_id: String,
    fixture_root: std::path::PathBuf,
}

struct Dummy(usize);
impl EmbeddingBackend for Dummy {
    fn embed<'a>(&'a self, texts: &'a [String]) -> EmbedFuture<'a> {
        Box::pin(async move {
            ensure!(
                texts.iter().all(|text| !text.starts_with("offline\n")),
                "provider intentionally unavailable"
            );
            Ok(texts.iter().map(|_| vec![1.0; self.0]).collect())
        })
    }
}

fn git(path: &Path, args: &[&str]) -> Result<()> {
    let result = Command::new("git")
        .current_dir(path)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .args(args)
        .output()?;
    ensure!(
        result.status.success(),
        "git failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}

#[tokio::test]
#[ignore = "requires the guarded disposable PostgreSQL harness"]
async fn first_structural_query_indexes_new_worktree() -> Result<()> {
    verify_first_structural_query(false).await
}

#[tokio::test]
#[ignore = "requires the guarded disposable PostgreSQL harness"]
async fn expanded_structural_search_uses_the_linked_checkout() -> Result<()> {
    verify_first_structural_query(true).await
}

async fn verify_first_structural_query(expanded: bool) -> Result<()> {
    let config_path = std::env::var("MUNINN_PERSISTENCE_TEST_CONFIG")?;
    let target: Target = serde_json::from_slice(&fs::read(config_path)?)?;
    ensure!(
        target.host == "127.0.0.1"
            && target.port == 5451
            && target.database == "muninn_persistence_test"
            && target.user == target.database,
        "refusing a database outside the disposable harness"
    );
    let mut pg = tokio_postgres::Config::new();
    pg.host(&target.host)
        .port(target.port)
        .dbname(&target.database)
        .user(&target.user)
        .password(&target.password)
        .options("-c search_path=public,ag_catalog");
    let (mut client, connection) = pg.connect(NoTls).await?;
    tokio::spawn(connection);
    let identity = client
        .query_one(
            "SELECT current_database(), current_user, rolsuper FROM pg_roles WHERE rolname=current_user",
            &[],
        )
        .await?;
    ensure!(identity.get::<_, String>(0) == target.database);
    ensure!(identity.get::<_, String>(1) == target.user);
    ensure!(!identity.get::<_, bool>(2));
    ensure!(
        client
            .query_one("SELECT run_id FROM public.muninn_persistence_test_run", &[])
            .await?
            .get::<_, String>(0)
            == target.run_id
    );
    db::run_migrations(&mut client).await?;

    let fixture = target
        .fixture_root
        .join(format!("first-query-{}", Uuid::new_v4()));
    let main = fixture.join("main");
    let linked = fixture.join("linked");
    fs::create_dir_all(&main)?;
    git(&main, &["init", "-b", "main"])?;
    git(&main, &["config", "user.name", "Fixture"])?;
    git(&main, &["config", "user.email", "fixture@example.invalid"])?;
    fs::write(main.join("a.rs"), "fn alpha() { beta(); }\nfn beta() {}\n")?;
    let samples = [
        (
            "services/engine-go/room.go",
            "package engine\nfunc wsSend() {}\n",
        ),
        (
            "services/engine-go/preflight_followup.go",
            "package engine\nfunc followUp() { wsSend() }\n",
        ),
        (
            "tools/speccheck/main.go",
            "package main\nfunc parseModule() {}\nfunc main() { parseModule() }\n",
        ),
    ];
    let yovico = std::env::var_os("MUNINN_GO_SAMPLE_CHECKOUT");
    for (path, example) in samples.into_iter().filter(|_| expanded) {
        let destination = main.join(path);
        fs::create_dir_all(destination.parent().unwrap())?;
        if let Some(root) = &yovico {
            fs::copy(Path::new(root).join(path), destination)?;
        } else {
            fs::write(destination, example)?;
        }
    }
    if expanded {
        for (path, example) in [
            ("KnowledgeReview/Preservation/Dispatcher/PublicationPointerFoundation.agda", "module Yovico.KnowledgeReview.Preservation.Dispatcher.PublicationPointerFoundation where\n\npointer-false-is-impossible : Set₁\npointer-false-is-impossible = Set\n"),
            ("KnowledgeReview/Preservation/Dispatcher/PublicationReleaseNodes.agda", "module Yovico.KnowledgeReview.Preservation.Dispatcher.PublicationReleaseNodes where\n\nopen import Yovico.KnowledgeReview.Preservation.Dispatcher.PublicationPointerFoundation using (pointer-false-is-impossible)\n\nrelease = pointer-false-is-impossible\n"),
            ("AccountLifecycle.agda", "module Yovico.AccountLifecycle where\n\nno-skip-active-to-deleted : Set₁\nno-skip-active-to-deleted = Set\n"),
            ("AuthStateMachine.agda", "module Yovico.AuthStateMachine where\n\nregistrationStep : Bool → Set₁\nregistrationStep true = Set\nregistrationStep false = Set\n\nfinish-needs-explicit-name : registrationStep true\npending-cancelled-is-absent : registrationStep false\n"),
            ("Meeting/Selection.agda", "open import Yovico.Account.Identity\nopen import Yovico.Persona.Identity\nmodule Yovico.Meeting.Selection where\n\nopen import Yovico.Equality\nopen import Yovico.Memory.ScalarEquality\nopen import Yovico.Obligations.CoordinatorResponse\nopen import Yovico.Predicates\nopen import Yovico.Types\n\ntrue≢false : Set₁\ntrue≢false = Set\n\nantiRepeat-noConsecutive x with x\n... | true = Set\n... | false = true≢false\n"),
            ("Meeting/CoordinatorStep.agda", "module Yovico.Meeting.CoordinatorStep where\n\nopen import Yovico.Meeting.Selection\n"),
            ("Account/Identity.agda", "module Yovico.Account.Identity where\n"),
            ("Persona/Identity.agda", "module Yovico.Persona.Identity where\n"),
            ("Equality.agda", "module Yovico.Equality where\n"),
            ("Memory/ScalarEquality.agda", "module Yovico.Memory.ScalarEquality where\n"),
            ("Obligations/CoordinatorResponse.agda", "module Yovico.Obligations.CoordinatorResponse where\n"),
            ("Predicates.agda", "module Yovico.Predicates where\n"),
            ("Types.agda", "module Yovico.Types where\n"),
            ("LibraryIngestion.agda", "module Yovico.LibraryIngestion where\n\ntrue≢false : Set₁\ntrue≢false = Set\n\nnatMember-false-means-absent x\n  with x\n... | yes = true≢false\n\nuniqueNats-sound = Set\n\nstringMember-false-means-absent x\n  with x\n... | no = true≢false\n\nuniqueStrings-sound = Set\n"),
        ] {
            let path = Path::new("spec/Yovico").join(path);
            let destination = main.join(&path);
            fs::create_dir_all(destination.parent().unwrap())?;
            if let Some(root) = &yovico {
                fs::copy(Path::new(root).join(path), destination)?;
            } else {
                fs::write(destination, example)?;
            }
        }
        fs::write(
            main.join("build-script"),
            "#!/usr/bin/env bash\n\nrun_build() { echo done; }\n",
        )?;
    }
    git(&main, &["add", "."])?;
    git(&main, &["commit", "-m", "base"])?;
    let repo = store::register_repo(&mut client, main.to_str().unwrap(), "fixture", 32).await?;
    let embedder: Arc<dyn EmbeddingBackend> = Arc::new(Dummy(32));
    worktrees::reconcile_family(
        &mut client,
        repo.id,
        &main,
        embedder.clone(),
        16,
        32,
        &[],
        &[],
        |_, _, _| {},
    )
    .await?;
    git(
        &main,
        &["worktree", "add", "-b", "linked", linked.to_str().unwrap()],
    )?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let source = linked.join("real_sources");
        fs::create_dir(&source)?;
        fs::write(source.join("b.rs"), "fn allowword() {}\n")?;
        fs::write(source.join("skip.rs"), "fn skipword() {}\n")?;
        fs::write(linked.join(".gitignore"), "/walk_alias/skip.rs\n")?;
        fs::write(fixture.join("outside.rs"), "fn outsideword() {}\n")?;
        symlink("real_sources", linked.join("walk_alias"))?;
        symlink("real_sources/b.rs", linked.join("file_alias.rs"))?;
        symlink("../outside.rs", linked.join("outside_alias.rs"))?;
        symlink(fixture.join("returns"), linked.join("reentry.rs"))?;
        symlink(source.join("b.rs"), fixture.join("returns"))?;
        symlink("b.rs-loop", source.join("loop.rs"))?;
        symlink("loop.rs", source.join("b.rs-loop"))?;
    }
    ensure!(worktrees::resolve(&client, &linked).await?.is_none());

    let mut config = GlobalConfig::default();
    config.database.host = target.host;
    config.database.port = target.port;
    config.database.dbname = target.database;
    config.database.user = target.user;
    let mut context = SearchContext {
        client: Arc::new(client),
        embedder,
        embedding_dim: 32,
        config,
        family_embedders: Default::default(),
        record_usage: false,
    };
    let id = Uuid::new_v4().to_string();
    let args =
        json!({"symbol": "alpha", "relation": "callees", "repo": linked, "operation_id": id});
    let linked_git = repo_resolver::discover_git_checkout(&linked)
        .await?
        .unwrap();
    let merge = linked_git.git_dir.join("MERGE_HEAD");
    fs::write(&merge, "0000000000000000000000000000000000000000\n")?;
    let pending = dispatch_tool(&context, "search_structural", args.clone()).await;
    ensure!(
        pending.is_err(),
        "a new checkout cannot publish during a merge"
    );
    ensure!(
        muninn_core::owned_control::mcp_request_owner(context.client.as_ref(), &id).await?
            == Some(Some(repo.id)),
        "the blocked first search did not save its request"
    );
    fs::remove_file(merge)?;
    context.client = Arc::new(db::connect(&context.config.database).await?);
    let continued =
        dispatch_tool(&context, "continue_request", json!({"operation_id": id})).await?;
    ensure!(continued["resumed"] == true && continued["finished"] == true);
    let response = &continued["result"];
    ensure!(dispatch_tool(&context, "search_structural", args.clone()).await? == *response);
    let mut different = args;
    different["symbol"] = json!("beta");
    ensure!(dispatch_tool(&context, "search_structural", different)
        .await
        .is_err());
    let symbols = response["symbols"].as_array().unwrap();
    ensure!(
        symbols.len() == 1
            && symbols[0]["name"] == "beta"
            && symbols[0]["file_path"]
                .as_str()
                .unwrap()
                .starts_with(linked.to_str().unwrap()),
        "first search returned the wrong checkout's structural results: {response}"
    );
    let candidates = response["candidates"].as_array().unwrap();
    ensure!(
        candidates.len() == 1
            && candidates[0]["source"]["name"] == "alpha"
            && candidates[0]["target"] == symbols[0]
            && candidates[0]["relation"] == "Calls"
            && candidates[0]["source"]["file_path"]
                .as_str()
                .is_some_and(|path| path.starts_with(linked.to_str().unwrap())),
        "relationship evidence must describe both endpoints in the linked checkout: {response}"
    );
    let resolved = worktrees::resolve(&context.client, &linked).await?.unwrap();
    if expanded {
        let mut index_client = db::connect(&context.config.database).await?;
        let schema = store::repo_schema(repo.id);
        let go_version = format!(
            "SELECT v.id FROM {schema}.checkout_file_versions m
            JOIN {schema}.file_versions v ON m.version=v.id
            WHERE m.checkout=$1 AND v.path='services/engine-go/room.go'"
        );
        let original_go_version: Uuid = index_client
            .query_one(&go_version, &[&resolved.checkout])
            .await?
            .get(0);
        index_client
            .execute(
                &format!(
                    "UPDATE {schema}.file_versions SET chunk_revision='muninn-2.0-tree-sitter-0.25-extractor-4' WHERE path LIKE '%.agda'"
                ),
                &[],
            )
            .await?;
        index_client
            .execute(
                &format!(
                    "UPDATE {schema}.checkout_structural_snapshots
                SET analysis_revision=NULL, nodes='[]', edges='[]' WHERE checkout=$1"
                ),
                &[&resolved.checkout],
            )
            .await?;
        worktrees::reconcile_family(
            &mut index_client,
            repo.id,
            &main,
            context.embedder.clone(),
            16,
            32,
            &[],
            &[],
            |_, _, _| {},
        )
        .await?;
        let rebuilt_go_version: Uuid = index_client
            .query_one(&go_version, &[&resolved.checkout])
            .await?
            .get(0);
        assert_eq!(rebuilt_go_version, original_go_version);
        for (symbol, file) in [
            ("wsSend", "services/engine-go/room.go"),
            ("parseModule", "tools/speccheck/main.go"),
        ] {
            let definition = dispatch_tool(
                &context,
                "search_structural",
                json!({"repo":linked,"symbol":symbol,"relation":"definition"}),
            )
            .await?;
            let definitions = definition["symbols"]
                .as_array()
                .context("definition result")?;
            assert_eq!(definitions.len(), 1, "{definition}");
            assert_eq!(definitions[0]["name"], symbol);
            assert_eq!(
                definitions[0]["file_path"],
                linked.join(file).to_str().unwrap()
            );

            let callers = dispatch_tool(
                &context,
                "search_structural",
                json!({"repo":linked,"symbol":symbol,"relation":"callers"}),
            )
            .await?;
            let candidates = callers["candidates"].as_array().context("caller result")?;
            assert!(!candidates.is_empty(), "{symbol}: {callers}");
            assert!(candidates
                .iter()
                .all(|edge| edge["target"] == definitions[0]));
            if symbol == "wsSend" {
                let peer = linked.join("services/engine-go/preflight_followup.go");
                assert!(candidates
                    .iter()
                    .any(|edge| edge["source"]["file_path"] == peer.to_str().unwrap()));
            }
        }
        for (symbol, file, matches) in [
            (
                "pointer-false-is-impossible",
                "spec/Yovico/KnowledgeReview/Preservation/Dispatcher/PublicationPointerFoundation.agda",
                1,
            ),
            ("run_build", "build-script", 1),
        ] {
            let result = dispatch_tool(
                &context,
                "search_structural",
                json!({"repo":linked,"symbol":symbol,"relation":"definition"}),
            )
            .await?;
            let symbols = result["symbols"].as_array().context("definition result")?;
            assert_eq!(symbols.len(), matches, "{result}");
            assert!(symbols.iter().all(|row| row["name"] == symbol
                && row["file_path"] == linked.join(file).to_str().unwrap()));
        }
        for (symbol, relation, endpoint, expected) in [
            (
                "pointer-false-is-impossible",
                "callers",
                "source",
                "PublicationReleaseNodes.agda",
            ),
            (
                "registrationStep",
                "callers",
                "source",
                "AuthStateMachine.agda",
            ),
            (
                "Yovico.Meeting.Selection",
                "imported_by",
                "source",
                "CoordinatorStep.agda",
            ),
            (
                "Yovico.Meeting.CoordinatorStep",
                "imports",
                "target",
                "Selection.agda",
            ),
            (
                "no-skip-active-to-deleted",
                "definition",
                "",
                "AccountLifecycle.agda",
            ),
        ] {
            let result = dispatch_tool(
                &context,
                "search_structural",
                json!({"repo":linked,"symbol":symbol,"relation":relation}),
            )
            .await?;
            let found = if relation == "definition" {
                result["symbols"].as_array().unwrap().iter().any(|row| {
                    row["file_path"]
                        .as_str()
                        .is_some_and(|path| path.ends_with(expected))
                })
            } else {
                result["candidates"].as_array().unwrap().iter().any(|row| {
                    row[endpoint]["file_path"]
                        .as_str()
                        .is_some_and(|path| path.ends_with(expected))
                        && (symbol != "registrationStep"
                            || row[endpoint]["name"] == "finish-needs-explicit-name")
                })
            };
            assert!(found, "{symbol} {relation}: {result}");
        }
        let registration = dispatch_tool(
            &context,
            "search_structural",
            json!({"repo":linked,"symbol":"registrationStep","relation":"callers"}),
        )
        .await?;
        let calls = registration["candidates"]
            .as_array()
            .context("registration callers")?;
        let callers: std::collections::BTreeSet<_> = calls
            .iter()
            .filter_map(|edge| edge["source"]["name"].as_str())
            .collect();
        assert_eq!(calls.len(), 2, "{registration}");
        assert_eq!(
            callers,
            ["finish-needs-explicit-name", "pending-cancelled-is-absent"].into()
        );
        assert_eq!(calls[0]["target"], calls[1]["target"]);

        let contradictions = dispatch_tool(
            &context,
            "search_structural",
            json!({"repo":linked,"symbol":"true≢false","relation":"callers"}),
        )
        .await?;
        let calls = contradictions["candidates"]
            .as_array()
            .context("true≢false callers")?;
        let ingestion_callers: std::collections::BTreeSet<_> = calls
            .iter()
            .filter(|edge| {
                edge["source"]["file_path"]
                    .as_str()
                    .is_some_and(|path| path.ends_with("/LibraryIngestion.agda"))
            })
            .filter_map(|edge| edge["source"]["name"].as_str())
            .collect();
        assert!(
            ingestion_callers.contains("natMember-false-means-absent"),
            "{ingestion_callers:?}"
        );
        assert!(
            ingestion_callers.contains("stringMember-false-means-absent"),
            "{ingestion_callers:?}"
        );
        assert!(!ingestion_callers.contains("with"), "{ingestion_callers:?}");
        for symbol in ["uniqueNats-sound", "uniqueStrings-sound", "with"] {
            let result = dispatch_tool(
                &context,
                "search_structural",
                json!({"repo":linked,"symbol":symbol,"relation":"definition"}),
            )
            .await?;
            let in_ingestion = result["symbols"]
                .as_array()
                .context("ingestion definitions")?
                .iter()
                .any(|row| {
                    row["file_path"]
                        .as_str()
                        .is_some_and(|path| path.ends_with("/LibraryIngestion.agda"))
                });
            assert_eq!(in_ingestion, symbol != "with", "{symbol}: {result}");
        }
        assert!(
            calls
                .iter()
                .any(|edge| edge["source"]["name"] == "antiRepeat-noConsecutive"),
            "{contradictions}"
        );
        assert!(
            calls.iter().all(|edge| !matches!(
                edge["source"]["name"].as_str(),
                Some("yes" | "true" | "false")
            )),
            "{contradictions}"
        );
        let truth = dispatch_tool(
            &context,
            "search_structural",
            json!({"repo":linked,"symbol":"true≢false","relation":"definition"}),
        )
        .await?;
        assert_eq!(
            truth["symbols"]
                .as_array()
                .context("true≢false definitions")?
                .iter()
                .filter(|symbol| symbol["file_path"]
                    .as_str()
                    .is_some_and(|path| path.ends_with("/Meeting/Selection.agda")))
                .count(),
            1,
            "{truth}"
        );

        let imports = dispatch_tool(
            &context,
            "search_structural",
            json!({"repo":linked,"symbol":"Yovico.Meeting.Selection","relation":"imports"}),
        )
        .await?;
        let targets: std::collections::BTreeSet<_> = imports["candidates"]
            .as_array()
            .context("Selection imports")?
            .iter()
            .filter_map(|edge| edge["target"]["name"].as_str())
            .collect();
        assert_eq!(
            targets,
            [
                "Yovico.Account.Identity",
                "Yovico.Persona.Identity",
                "Yovico.Equality",
                "Yovico.Memory.ScalarEquality",
                "Yovico.Obligations.CoordinatorResponse",
                "Yovico.Predicates",
                "Yovico.Types",
            ]
            .into(),
            "{imports}"
        );
        return Ok(());
    }
    let s = format!("\"{}\"", store::repo_schema(repo.id));
    let count: i64 = context
        .client
        .query_one(
            &format!("SELECT count(*) FROM {s}.checkout_structural_snapshots WHERE checkout=$1"),
            &[&resolved.checkout],
        )
        .await?
        .get(0);
    ensure!(
        count == 1,
        "first query did not publish a structural snapshot"
    );
    #[cfg(unix)]
    {
        let by_word = |query| {
            dispatch_tool(
                &context,
                "search_fulltext",
                json!({"query": query, "repo": linked}),
            )
        };
        for (word, mut expected) in [
            (
                "allowword",
                vec!["file_alias.rs", "real_sources/b.rs", "walk_alias/b.rs"],
            ),
            ("skipword", vec!["real_sources/skip.rs"]),
            ("outsideword", vec![]),
        ] {
            let found = by_word(word).await?;
            let mut paths: Vec<_> = found["results"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| {
                    Path::new(row["file_path"].as_str().unwrap())
                        .strip_prefix(&linked)
                        .unwrap()
                        .to_str()
                        .unwrap()
                })
                .collect();
            paths.sort_unstable();
            expected.sort_unstable();
            ensure!(paths == expected, "wrong aliases for {word}: {paths:?}");
        }
    }
    let semantic_args = json!({"query": "alpha", "repo": linked, "exact": true, "limit": 1});
    let pending = dispatch_tool(&context, "search_semantic", semantic_args.clone()).await?;
    ensure!(pending["results"] == json!([]));
    ensure!(pending["coverage"]["exact"] == true && pending["coverage"]["complete"] == false);
    ensure!(pending["coverage"]["total"].as_i64().unwrap_or_default() > 0);
    ensure!(pending["coverage"]["total"] == pending["coverage"]["pending"]);
    let mut writer = db::connect(&context.config.database).await?;
    ensure!(muninn_core::pipeline::backfill_once(&mut writer, repo.id, &Dummy(32), 32).await? > 0);
    let exact = dispatch_tool(&context, "search_semantic", semantic_args.clone()).await?;
    ensure!(exact["coverage"]["complete"] == true);
    ensure!(exact["results"]
        .as_array()
        .is_some_and(|rows| rows.len() == 1));
    let fused = dispatch_tool(
        &context,
        "search_hybrid",
        json!({"query":"alpha","repo":linked,"limit":10}),
    )
    .await?;
    let hits = fused["results"].as_array().context("missing hybrid page")?;
    ensure!(!hits.is_empty() && hits.len() <= 10);
    for hit in hits {
        ensure!(
            hits.iter()
                .filter(|row| row["file_path"] == hit["file_path"])
                .count()
                <= 3
        );
    }
    let mut approximate_args = semantic_args;
    approximate_args["exact"] = json!(false);
    let approximate = dispatch_tool(&context, "search_semantic", approximate_args).await?;
    ensure!(approximate["coverage"]["exact"] == false);
    ensure!(approximate["coverage"]["complete"] == true);
    ensure!(
        approximate["coverage"]["candidate_count"]
            .as_i64()
            .unwrap_or_default()
            > 0
    );
    ensure!(exact["results"] == approximate["results"]);
    if !expanded {
        verify_search_recovery(&context, &linked).await?;
        let unseen = fixture.join("unpublished");
        git(
            &main,
            &["worktree", "add", "--detach", unseen.to_str().unwrap()],
        )?;
        ensure!(worktrees::resolve(&context.client, &unseen)
            .await?
            .is_none());
        let ticket = Uuid::new_v4().to_string();
        let first = dispatch_tool(
            &context,
            "search_structural",
            json!({"repo":unseen,"operation_id":ticket,"symbol":"alpha","relation":"definition"}),
        )
        .await?;
        ensure!(first["status"] == "indexing" && first["operation_id"] == ticket);
        // Do not poll continue_request here. That would run the worker in
        // the foreground and conceal a watcher that never resumes the query.
        recover_in_watcher(&context, std::slice::from_ref(&ticket)).await?;
        let page =
            dispatch_tool(&context, "continue_request", json!({"operation_id":ticket})).await?;
        ensure!(page["finished"] == true && page["result"]["symbols"][0]["name"] == "alpha");
    }
    check_note_receipts(&mut context, &fixture).await?;
    check_mutation_replay(&context, &fixture).await?;
    let mut client = Arc::try_unwrap(context.client)
        .map_err(|_| anyhow::anyhow!("test client is still shared"))?;
    store::delete_repo(&mut client, repo.id).await?;
    Ok(())
}

async fn check_note_receipts(context: &mut SearchContext, fixture: &Path) -> Result<()> {
    use muninn_core::family_policy::{Backend, Policy};
    let root = fixture.join("notes");
    fs::create_dir(&root)?;
    let legacy = Uuid::new_v4().to_string();
    let direct = dispatch_tool(
        context,
        "search_knowledge",
        json!({"repo":root,"query":"legacy","operation_id":legacy}),
    )
    .await?;
    ensure!(direct["results"].is_array());
    ensure!(
        muninn_core::owned_control::mcp_request_owner(&*context.client, &legacy)
            .await?
            .is_none()
    );
    let mut policy = Policy::shipped("scoped notes".into());
    policy.embeddings.backend = Backend::Local;
    policy.embeddings.model = None;
    let registered = dispatch_tool(
        context,
        "register_family",
        json!({
            "repo": root, "draft": {"api_version": 1, "policy": policy}
        }),
    )
    .await?;
    let family = Uuid::parse_str(registered["family_id"].as_str().unwrap())?;
    let locator = root.to_str().unwrap();
    let baseline: i64 = context
        .client
        .query_one(
            "SELECT count(*) FROM public.mcp_usage WHERE repo_path=$1",
            &[&locator],
        )
        .await?
        .get(0);
    context.client.execute("INSERT INTO public.mcp_usage(tool,repo_path,duration_ms) VALUES ('inspect_status',$1,0),('inspect_status',$2,0)", &[&locator,&format!("{locator}/")]).await?;
    let snapshot = dispatch_tool(context, "inspect_status", json!({"repo":root})).await?;
    ensure!(
        snapshot["family_id"] == registered["family_id"]
            && snapshot["policy"] == registered["policy"]
    );
    ensure!(snapshot["indexing"]["enabled"] == false && snapshot["indexing"]["pending"] == false);
    ensure!(
        snapshot["recorded_usage"]
            == json!({"scope":"exact_path","path":locator,"count":baseline+1})
    );
    context.config.embeddings.backend = muninn_core::config::EmbeddingBackend::Local;
    context.config.embeddings.model = None;
    context.embedder = Arc::new(Dummy(512));
    let id = Uuid::new_v4().to_string();
    let args = json!({"repo": root, "title": "kept", "body": "same request", "operation_id": id});
    let (left, right) = tokio::try_join!(
        dispatch_tool(context, "record_knowledge", args.clone()),
        dispatch_tool(context, "record_knowledge", args)
    )?;
    ensure!(left == right);
    let list = dispatch_tool(context, "list_knowledge", json!({"repo": root})).await?;
    ensure!(list.as_array().is_some_and(|items| items.len() == 1));
    let receipt = dispatch_tool(context, "continue_request", json!({"operation_id": id})).await?;
    ensure!(receipt["result"] == left);
    let deletion = Uuid::new_v4().to_string();
    let args = json!({"repo": root, "id": left["id"], "operation_id": deletion});
    ensure!(dispatch_tool(context, "delete_knowledge", args.clone()).await?["deleted"] == true);
    ensure!(dispatch_tool(context, "delete_knowledge", args).await?["deleted"] == true);
    let offline = dispatch_tool(context, "record_knowledge", json!({
        "repo": root, "title": "offline", "body": "provider is unavailable", "operation_id": Uuid::new_v4()
    })).await?;
    let saved_offline = Uuid::parse_str(offline["id"].as_str().unwrap())?;
    ensure!(context
        .client
        .query_one(
            "SELECT embedding IS NULL FROM public.knowledge WHERE id=$1",
            &[&saved_offline]
        )
        .await?
        .get::<_, bool>(0));
    let forgotten = dispatch_tool(
        context,
        "record_knowledge",
        json!({
            "repo": root, "title": "forgotten", "body": "owned by the removed family"
        }),
    )
    .await?;
    dispatch_tool(
        context,
        "start_family",
        json!({
            "repo": root, "draft": {
                "api_version": 1, "expected_family_id": family, "expected_revision": 1,
            }
        }),
    )
    .await?;
    fs::write(root.join("text.txt"), "retirement example")?;
    let mut writer = db::connect(&context.config.database).await?;
    muninn_core::pipeline::index_repo(
        &mut writer,
        family,
        &root,
        Arc::clone(&context.embedder),
        8,
        512,
        &[],
        &[],
        |_, _, _| {},
    )
    .await?;
    let schema = store::repo_schema(family);
    let counts = format!(
        "SELECT (SELECT count(*) FROM {schema}.chunks),
        (SELECT count(*) FROM {schema}.policy_versions),
        (SELECT count(*) FROM public.knowledge WHERE family_id=$1)"
    );
    let before = writer.query_one(&counts, &[&family]).await?;
    ensure!(before.get::<_, i64>(0) > 0);
    let recreate = json!({"repo": root, "draft": {
        "api_version": 1, "expected_family_id": family, "expected_revision": 1,
        "backend": "openai", "model": "text-embedding-3-small"
    }});
    ensure!(dispatch_tool(context, "recreate_index", recreate.clone()).await?["recreated"] == true);
    let saved_note = Uuid::parse_str(forgotten["id"].as_str().unwrap())?;
    let note = writer
        .query_one(
            "SELECT body,embedding IS NULL FROM public.knowledge WHERE id=$1",
            &[&saved_note],
        )
        .await?;
    ensure!(note.get::<_, String>(0) == "owned by the removed family");
    ensure!(note.get::<_, bool>(1));
    let searchable = dispatch_tool(
        context,
        "search_knowledge",
        json!({
            "repo": root, "query": "forgotten"
        }),
    )
    .await?;
    ensure!(searchable["semantic_available"] == false);
    ensure!(searchable["results"][0]["id"] == forgotten["id"]);
    ensure!(
        writer
            .query_one(&counts, &[&family])
            .await?
            .get::<_, i64>(0)
            == 0
    );
    muninn_core::pipeline::index_repo(
        &mut writer,
        family,
        &root,
        Arc::new(Dummy(1536)),
        8,
        1536,
        &[],
        &[],
        |_, _, _| {},
    )
    .await?;
    ensure!(dispatch_tool(context, "recreate_index", recreate).await?["recreated"] == false);
    let checkout_sql =
        format!("SELECT id FROM {schema}.checkouts WHERE registration_state='active'");
    let prior_checkout: Uuid = writer.query_one(&checkout_sql, &[]).await?.get(0);
    git(&root, &["init", "-b", "main"])?;
    git(&root, &["config", "user.name", "Fixture"])?;
    git(&root, &["config", "user.email", "fixture@example.invalid"])?;
    git(&root, &["add", "."])?;
    git(&root, &["commit", "-m", "convert"])?;
    let convert = json!({"repo": root, "draft": {
        "api_version": 1, "expected_family_id": family, "expected_revision": 2
    }});
    ensure!(
        dispatch_tool(context, "convert_directory", convert.clone()).await?["converted"] == true
    );
    ensure!(dispatch_tool(context, "convert_directory", convert).await?["converted"] == false);
    let converted_checkout: Uuid = writer.query_one(&checkout_sql, &[]).await?.get(0);
    ensure!(converted_checkout == prior_checkout);
    let before = writer.query_one(&counts, &[&family]).await?;
    ensure!(before.get::<_, i64>(0) > 0);
    // Retiring the family invalidates a committed note search even if
    // another connection holds its worker lock. It cannot become a legacy read.
    let abandoned = Uuid::new_v4().to_string();
    let mut blocker = db::connect(&context.config.database).await?;
    let held = blocker.transaction().await?;
    held.execute(
        "SELECT pg_advisory_xact_lock(hashtextextended($1, 3971))",
        &[&abandoned],
    )
    .await?;
    let search = json!({"repo":root,"query":"forgotten","operation_id":abandoned});
    let pending = dispatch_tool(context, "search_knowledge", search.clone()).await?;
    ensure!(pending["status"] == "pending");
    dispatch_tool(context, "unregister_family", json!({"repo": root})).await?;
    held.rollback().await?;
    let expired: bool = writer.query_one("SELECT family_id IS NULL AND search_slot IS NULL FROM mcp_request_owners WHERE operation_id=$1",&[&abandoned]).await?.get(0);
    ensure!(expired);
    let gone = dispatch_tool(
        context,
        "continue_request",
        json!({"operation_id":abandoned}),
    )
    .await?;
    ensure!(gone["resumed"] == false && gone.get("result").is_none());
    ensure!(dispatch_tool(context, "search_knowledge", search)
        .await
        .is_err());
    let after = writer.query_one(&counts, &[&family]).await?;
    ensure!(after.get::<_, i64>(0) == 0);
    ensure!(before.get::<_, i64>(1) == after.get::<_, i64>(1));
    ensure!(before.get::<_, i64>(2) == after.get::<_, i64>(2));
    dispatch_tool(context, "forget_repository", json!({"repo": root})).await?;
    let forgotten_id = Uuid::parse_str(forgotten["id"].as_str().unwrap())?;
    let remains: bool = context
        .client
        .query_one(
            "SELECT EXISTS(SELECT FROM public.knowledge WHERE id=$1)",
            &[&forgotten_id],
        )
        .await?
        .get(0);
    ensure!(!remains);
    let compacted = dispatch_tool(context, "continue_request", json!({"operation_id": id})).await?;
    ensure!(compacted["resumed"] == false);
    ensure!(compacted.get("result").is_none());
    Ok(())
}

// Simulate four client workers losing their connections after saving a ticket.
// Hold the actual worker locks until the admission and overload checks finish.
async fn verify_search_recovery(ctx: &SearchContext, checkout: &Path) -> Result<()> {
    for limit in [0, -1, muninn_core::search::MAX_LIMIT + 1] {
        let invalid = Uuid::new_v4().to_string();
        let result = dispatch_tool(
            ctx,
            "search_semantic",
            json!({"repo":checkout,"query":"alpha","limit":limit,"operation_id":invalid}),
        )
        .await;
        ensure!(result.is_err());
        ensure!(
            muninn_core::owned_control::mcp_request_owner(&*ctx.client, &invalid)
                .await?
                .is_none()
        );
    }
    for args in [
        json!({"repo":checkout,"symbol":"alpha","relation":"bogus"}),
        json!({"repo":checkout,"symbol":false,"relation":"definition"}),
    ] {
        let id = Uuid::new_v4().to_string();
        let mut query = args;
        query["operation_id"] = json!(&id);
        ensure!(dispatch_tool(ctx, "search_structural", query)
            .await
            .is_err());
        ensure!(
            muninn_core::owned_control::mcp_request_owner(&*ctx.client, &id)
                .await?
                .is_none()
        );
    }
    let mut holder = db::connect(&ctx.config.database).await?;
    // Delay the actual save beyond the warm deadline. A completed retry
    // must recover the original receipt, including its submission time.
    let delayed = Uuid::new_v4().to_string();
    let args = json!({"repo":checkout,"query":"alpha","operation_id":delayed});
    let lock = holder.transaction().await?;
    lock.execute("SELECT pg_advisory_xact_lock(6802175552911)", &[])
        .await?;
    let (result, unlocked) =
        tokio::join!(dispatch_tool(ctx, "search_fulltext", args.clone()), async {
            tokio::time::sleep(std::time::Duration::from_millis(2100)).await;
            lock.rollback().await
        });
    unlocked?;
    let late = result?;
    ensure!(late["results"].is_array());
    let submitted = |row: tokio_postgres::Row| row.get::<_, std::time::SystemTime>(0);
    let read_time =
        "SELECT submitted_at FROM mcp_request_owners WHERE operation_id=$1 AND search_slot IS NULL";
    let original = submitted(holder.query_one(read_time, &[&delayed]).await?);
    ensure!(original.elapsed()?.as_millis() >= 2000);
    ensure!(dispatch_tool(ctx, "search_fulltext", args).await? == late);
    ensure!(submitted(holder.query_one(read_time, &[&delayed]).await?) == original);
    let tx = holder.transaction().await?;
    let mut ids = Vec::new();
    for _ in 0..4 {
        let id = Uuid::new_v4().to_string();
        tx.execute(
            "SELECT pg_advisory_xact_lock(hashtextextended($1, 3971))",
            &[&id],
        )
        .await?;
        let reply = dispatch_tool(
            ctx,
            "search_structural",
            json!({"repo":checkout,"symbol":"alpha","relation":"definition","operation_id":id}),
        )
        .await?;
        ensure!(
            reply["finished"] == false && reply["operation_id"] == id,
            "unexpected admission: {reply}"
        );
        ids.push(id);
    }
    let busy = dispatch_tool(
        ctx,
        "search_fulltext",
        json!({"repo":checkout,"query":"alpha"}),
    )
    .await?;
    ensure!(busy["accepted"] == false && busy["status"] == "busy" && busy["retryable"] == true);
    let note_id = Uuid::new_v4().to_string();
    let note = json!({"repo":checkout,"query":"alpha","operation_id":note_id});
    let busy_note = dispatch_tool(ctx, "search_knowledge", note.clone()).await?;
    ensure!(busy_note["status"] == "busy" && busy_note["accepted"] == false);
    ensure!(
        muninn_core::owned_control::mcp_request_owner(&*ctx.client, &note_id)
            .await?
            .is_none()
    );
    let cancel = dispatch_tool(
        ctx,
        "cancel_work",
        json!({"repo":checkout,"operation_id":ids[0]}),
    )
    .await?;
    ensure!(cancel["cancelled"] == true);
    let reply = dispatch_tool(
        ctx,
        "search_fulltext",
        json!({"repo":checkout,"query":"alpha"}),
    )
    .await?;
    ensure!(reply.get("results").is_some(), "slot not released: {reply}");
    tx.execute(
        "SELECT pg_advisory_xact_lock(hashtextextended($1, 3971))",
        &[&note_id],
    )
    .await?;
    let saved_note = dispatch_tool(ctx, "search_knowledge", note.clone()).await?;
    ensure!(saved_note["finished"] == false);
    tx.rollback().await?;
    let mut abandoned = ids.clone();
    abandoned.push(note_id.clone());
    recover_in_watcher(ctx, &abandoned).await?;
    let recovered_note =
        dispatch_tool(ctx, "continue_request", json!({"operation_id":note_id})).await?;
    ensure!(recovered_note["finished"] == true && recovered_note["result"]["results"].is_array());
    ensure!(dispatch_tool(ctx, "search_knowledge", note).await? == recovered_note["result"]);
    for id in &ids[1..] {
        let page = dispatch_tool(ctx, "continue_request", json!({"operation_id":id})).await?;
        ensure!(
            page["finished"] == true && page["result"]["symbols"].is_array(),
            "missing saved result: {page}"
        );
    }
    Ok(())
}

async fn recover_in_watcher(ctx: &SearchContext, ids: &[String]) -> Result<()> {
    let mut database = ctx.config.database.clone();
    database.max_connections = Some(1);
    let pool = db::watcher_pool::Pool::new(&database)?;
    let recovery = tokio::spawn(muninn_mcp::requests::recover(ctx.config.clone(), pool));
    let drained = tokio::time::timeout(std::time::Duration::from_secs(30), async {
        loop {
            let row = ctx
                .client
                .query_one(
                    "SELECT count(*) FROM mcp_request_owners
                 WHERE search_slot IS NULL AND family_id IS NOT NULL AND operation_id=ANY($1)",
                    &[&ids],
                )
                .await?;
            if row.get::<_, i64>(0) == ids.len() as i64 {
                return Ok::<_, anyhow::Error>(());
            }
            tokio::time::sleep(std::time::Duration::from_millis(100)).await;
        }
    })
    .await;
    recovery.abort();
    drained.context("watcher failed to finish abandoned searches")?
}

async fn check_mutation_replay(context: &SearchContext, fixture: &Path) -> Result<()> {
    use muninn_core::family_policy::{Backend, Policy};
    let root = fixture.join("mutation-replay");
    fs::create_dir(&root)?;
    let mut policy = Policy::shipped("initial".into());
    policy.embeddings.backend = Backend::Local;
    policy.embeddings.model = None;
    let registration =
        json!({"repo":root,"mutation_id":Uuid::new_v4(),"draft":{"api_version":1,"policy":policy}});
    let registered = dispatch_tool(context, "register_family", registration.clone()).await?;
    ensure!(dispatch_tool(context, "register_family", registration).await? == registered);
    let family = registered["family_id"].clone();
    policy.name = "updated".into();
    let id = Uuid::new_v4();
    let args = json!({"repo":root,"mutation_id":id,"draft":{"api_version":1,
        "expected_family_id":family,"expected_revision":1,"acknowledge_reindex":false,"policy":policy}});
    let (first, second) = tokio::join!(
        dispatch_tool(context, "apply_policy", args.clone()),
        dispatch_tool(context, "apply_policy", args.clone())
    );
    let first = first?;
    ensure!(first["revision"] == 2 && first["changed"] == true && second? == first);
    let mut changed = args.clone();
    changed["draft"]["policy"]["name"] = json!("different");
    ensure!(dispatch_tool(context, "apply_policy", changed)
        .await
        .is_err());
    ensure!(
        dispatch_tool(context, "continue_request", json!({"operation_id":id})).await?["result"]
            == first
    );
    let paused = json!({"repo":root,"mutation_id":Uuid::new_v4()});
    let original = dispatch_tool(context, "pause_family", paused.clone()).await?;
    dispatch_tool(context, "resume_family", json!({"repo":root})).await?;
    ensure!(dispatch_tool(context, "pause_family", paused).await? == original);
    let current = dispatch_tool(context, "inspect_status", json!({"repo":root})).await?;
    ensure!(current["paused"] == false && current["revision"] == 2);
    // Lose the response *between* the business transaction and the adapter
    // returning. A wrapper that records only successful returns will fail.
    let lost = Uuid::new_v4();
    let mut input = args.clone();
    input.as_object_mut().unwrap().remove("mutation_id");
    input["draft"]["expected_revision"] = json!(2);
    input["draft"]["policy"]["name"] = json!("after disconnect");
    let attempt = muninn_core::mutation::Attempt::begin(
        &context.config.database,
        lost,
        json!(["apply_policy", input]),
    )
    .await?;
    let lost_reply: Result<serde_json::Value> = attempt
        .run(async {
            super::admin::apply_policy(context, root.to_str().unwrap(), &input["draft"]).await?;
            anyhow::bail!("simulated lost reply")
        })
        .await;
    ensure!(lost_reply.unwrap_err().to_string() == "simulated lost reply");
    input["mutation_id"] = json!(lost);
    let replay = dispatch_tool(context, "apply_policy", input).await?;
    ensure!(replay["revision"] == 3 && replay["changed"] == true);
    let forget = json!({"repo":root,"mutation_id":Uuid::new_v4()});
    let removed = dispatch_tool(context, "forget_repository", forget.clone()).await?;
    ensure!(dispatch_tool(context, "forget_repository", forget).await? == removed);
    ensure!(dispatch_tool(context, "apply_policy", args).await.is_err());
    Ok(())
}
