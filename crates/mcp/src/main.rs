mod admin;
mod protocol;
use muninn_mcp::requests;
use muninn_mcp::tools;
use protocol::{success, Wire};

use clap::Parser;

#[derive(Parser)]
#[command(name = "muninn-mcp", about = "muninn MCP server", version)]
struct Cli {}

use muninn_core::{
    config::GlobalConfig,
    db,
    embeddings::{expected_dimension, make_backend},
};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
    time::{Duration, SystemTime},
};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tools::SearchContext;
use tracing_appender::non_blocking::WorkerGuard;
use tracing_subscriber::{layer::SubscriberExt, util::SubscriberInitExt, EnvFilter};

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    db::exit_on_migration_failure();
    let _cli = Cli::parse();
    let cfg = GlobalConfig::load()?;
    let _log_guard = init_logging(&cfg)?;
    let embedder: Arc<dyn muninn_core::embeddings::EmbeddingBackend> =
        Arc::from(make_backend(&cfg.embeddings));
    let embedding_dim = expected_dimension(&cfg.embeddings);
    let mut ctx = match connect_context(&cfg, Arc::clone(&embedder), embedding_dim).await {
        Ok(connected) => Some(Arc::new(connected)),
        Err(error) => {
            tracing::warn!("database connection unavailable: {error:#}");
            None
        }
    };

    let stdin = tokio::io::stdin();
    let stdout = tokio::io::stdout();
    let mut lines = BufReader::new(stdin).lines();
    let mut writer = stdout;
    let mut reconnect_timer = tokio::time::interval(Duration::from_secs(1));
    let mut requests = tokio::task::JoinSet::new();
    let mut input_closed = false;
    let mut session = protocol::Session::default();

    while !input_closed || !requests.is_empty() {
        let line = tokio::select! {
            result = lines.next_line(), if !input_closed => result?,
            result = requests.join_next(), if !requests.is_empty() => {
                if let Some(result) = result {
                    let (response, report): (Option<serde_json::Value>, requests::FrameReport) = result?;
                    if let Some(response) = response {
                        let mut out = serde_json::to_string(&response)?;
                        out.push('\n');
                        writer.write_all(out.as_bytes()).await?;
                        writer.flush().await?;
                        report.flushed();
                    }
                }
                continue;
            }
            _ = reconnect_timer.tick(), if !input_closed => {
                if ctx.as_ref().is_none_or(|c| c.client.is_closed()) {
                    if let Ok(connected) = connect_context(&cfg, Arc::clone(&embedder), embedding_dim).await {
                        ctx = Some(Arc::new(connected));
                        tracing::info!("database connection restored");
                    }
                }
                continue;
            }
        };
        let Some(line) = line else {
            input_closed = true;
            continue;
        };

        let arrival = requests::Arrival::now();
        let frame = session.parse(&line);
        if frame.needs_database() && ctx.as_ref().is_none_or(|c| c.client.is_closed()) {
            match connect_context(&cfg, Arc::clone(&embedder), embedding_dim).await {
                Ok(connected) => ctx = Some(Arc::new(connected)),
                Err(error) => {
                    tracing::warn!("database connection unavailable: {error:#}");
                    ctx = None;
                }
            }
        }
        let request_context = ctx.clone();
        requests.spawn(async move {
            arrival
                .measure(frame.respond(request_context.as_deref()))
                .await
        });
    }

    Ok(())
}

async fn connect_context(
    cfg: &GlobalConfig,
    embedder: Arc<dyn muninn_core::embeddings::EmbeddingBackend>,
    embedding_dim: usize,
) -> anyhow::Result<SearchContext> {
    let client = tokio::time::timeout(
        Duration::from_secs(3),
        db::connect_with_app_name(&cfg.database, "muninn-mcp"),
    )
    .await??;
    let mut migrate_client = tokio::time::timeout(
        Duration::from_secs(3),
        db::connect_with_app_name(&cfg.database, "muninn-mcp-migrate"),
    )
    .await??;
    db::run_migrations(&mut migrate_client).await?;
    Ok(SearchContext {
        config: cfg.clone(),
        family_embedders: Default::default(),
        client: Arc::new(client),
        embedder,
        embedding_dim,
        record_usage: cfg.mcp.record_usage,
    })
}

// Muninn.McpAnnotations covers the strongest effect of any legal call.
// All routes can resolve a checkout on disk. Usage telemetry is independent.
#[derive(Clone, Copy)]
enum Effect {
    Observe,
    Change,
    SetFlag,
}

impl Effect {
    fn annotations(self) -> serde_json::Value {
        serde_json::json!({
            "readOnlyHint": matches!(self, Self::Observe),
            "destructiveHint": !matches!(self, Self::Observe),
            "idempotentHint": !matches!(self, Self::Change),
            "openWorldHint": true,
        })
    }
}

fn catalog() -> &'static serde_json::Value {
    static CATALOG: std::sync::OnceLock<serde_json::Value> = std::sync::OnceLock::new();
    CATALOG.get_or_init(||{
            let walk_suffix = "Supply 'repo' (absolute checkout/directory path) or 'cwd' (a directory inside it); 'repo' takes precedence. Git worktrees resolve through Git and registered families; directory roots through database registration. A first search can register and index a new linked worktree when its family already permits indexing. Subsequent searches use that checkout's last completed index; incomplete Git operations retain it.";
            let cwd_desc = "Directory inside the target checkout or registered directory. Used when 'repo' is absent; no configuration marker is needed.";
            let operation_desc = "Optional UUID. Supply it for recovery after disconnect. Otherwise the server generates one. Use continue_request with the returned operation_id for indexing or pending status. Busy means no admission, retry after retry_after_ms.";
        serde_json::json!({
                    "tools": [
                        {
                            "name": "search_hybrid",
                            "annotations": Effect::Change.annotations(),
                            "description": format!("Semantic + fulltext hybrid search over indexed repos. {walk_suffix}"),
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "query": {"type": "string"},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout/worktree or indexed directory. Optional if 'cwd' is provided."},
                                    "cwd": {"type": "string", "description": cwd_desc},
                                    "limit": {"type": "integer"},
                                    "operation_id": {"type": "string", "format": "uuid", "description": operation_desc}
                                },
                                "required": ["query"]
                            }
                        },
                        {
                            "name": "search_fulltext",
                            "annotations": Effect::Change.annotations(),
                            "description": format!("Tokenized full-text keyword search, not literal substring or regex matching. {walk_suffix}"),
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "query": {"type": "string"},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout/worktree or indexed directory. Optional if 'cwd' is provided."},
                                    "cwd": {"type": "string", "description": cwd_desc},
                                    "limit": {"type": "integer"},
                                    "operation_id": {"type": "string", "format": "uuid", "description": operation_desc}
                                },
                                "required": ["query"]
                            }
                        },
                        {
                            "name": "search_semantic",
                            "annotations": Effect::Change.annotations(),
                            "description": format!("Vector similarity search. {walk_suffix}"),
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "query": {"type": "string"},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout/worktree or indexed directory. Optional if 'cwd' is provided."},
                                    "cwd": {"type": "string", "description": cwd_desc},
                                    "limit": {"type": "integer"},
                                    "exact": {"type": "boolean", "description": "Scan all eligible vectors in the selected index. Defaults to approximate candidate retrieval."},
                                    "operation_id": {"type": "string", "format": "uuid", "description": operation_desc}
                                },
                                "required": ["query"]
                            }
                        },
                        {
                            "name": "search_structural",
                            "annotations": Effect::Change.annotations(),
                            "description": format!("Use definition for an exact symbol name or find name-based related-symbol candidates, not compiler-verified bindings. For Git checkouts, call resolution prefers matches in the caller file, keeping ties; otherwise it keeps checkout-wide matches. Verify paths and source. {walk_suffix}"),
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "symbol": {"type": "string"},
                                    "relation": {
                                        "type": "string",
                                        "enum": ["definition","callers","callees","imports","imported_by","defines","inheritors","inherits"]
                                    },
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout/worktree or indexed directory. Optional if 'cwd' is provided."},
                                    "cwd": {"type": "string", "description": cwd_desc},
                                    "operation_id": {"type": "string", "format": "uuid", "description": operation_desc}
                                },
                                "required": ["symbol", "relation"]
                            }
                        },
                        {
                            "name": "record_knowledge",
                            "annotations": Effect::Change.annotations(),
                            "description": "Store a curated knowledge item shared across a registered family by default. Choose checkout scope for a local note. Provide 'id' to update a visible item.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo":          {"type": "string", "description": "Registered repository or worktree path. Unregistered keys use literal scope."},
                                    "title":         {"type": "string", "description": "Short title."},
                                    "body":          {"type": "string", "description": "Full content of the note or lesson."},
                                    "tags":          {"type": "array", "items": {"type": "string"}, "description": "Optional tags for categorisation."},
                                    "related_files": {"type": "array", "items": {"type": "string"}, "description": "Repo-relative file paths that this item describes."},
                                    "id":            {"type": "string", "description": "UUID of an existing visible item. Omit to insert."},
                                    "scope":         {"type": "string", "enum": ["family", "checkout"], "description": "For new notes in registered families. Default is family."},
                                    "operation_id":  {"type": "string", "format": "uuid", "description": "Caller-generated UUID for a resumable write in a registered family."}
                                },
                                "required": ["repo", "title", "body"]
                            }
                        },
                        {
                            "name": "search_knowledge",
                            "annotations": Effect::Change.annotations(),
                            "description": "Hybrid search over visible family and checkout notes. Registered searches save a resumable ticket and result. Legacy path keys read directly.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "query": {"type": "string"},
                                    "repo":  {"type": "string", "description": "Repository path or worktree path used to select visible notes."},
                                    "limit": {"type": "integer"},
                                    "operation_id": {"type": "string", "format": "uuid", "description": operation_desc}
                                },
                                "required": ["query", "repo"]
                            }
                        },
                        {
                            "name": "delete_knowledge",
                            "annotations": Effect::Change.annotations(),
                            "description": "Delete a visible knowledge item by its UUID and repository path. A legacy path-keyed item can still be deleted using just its UUID.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "id": {"type": "string", "description": "UUID of the knowledge item to delete."},
                                    "repo": {"type": "string", "description": "Repository or worktree path. Required for notes with a family or checkout scope."},
                                    "operation_id": {"type": "string", "format": "uuid", "description": "Caller-generated UUID for a resumable deletion in a registered family."}
                                },
                                "required": ["id"]
                            }
                        },
                        {
                            "name": "list_knowledge",
                            "annotations": Effect::Observe.annotations(),
                            "description": "List notes visible from the selected repository or worktree, most recently updated first.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "repo": {"type": "string", "description": "Repository or worktree path used to select visible notes."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "inspect_policy",
                            "annotations": Effect::Observe.annotations(),
                            "description": "Inspect the current stored policy and effective configuration for a registered family.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "check_policy",
                            "annotations": Effect::Observe.annotations(),
                            "description": "Validate a policy draft without writing anything.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}, "draft": {"type": "object"}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "apply_policy",
                            "annotations": Effect::Change.annotations(),
                            "description": "Apply a validated policy draft atomically.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}, "draft": {"type": "object"}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "preflight_family",
                            "annotations": Effect::Observe.annotations(),
                            "description": "Creation defaults and advice for an unregistered directory.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "register_family",
                            "annotations": Effect::Change.annotations(),
                            "description": "Register a directory with a frozen creation policy.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}, "draft": {"type": "object"}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "start_family",
                            "annotations": Effect::Change.annotations(),
                            "description": "Authorize indexing for a registered family.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}, "draft": {"type": "object"}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "reindex_family",
                            "annotations": Effect::Change.annotations(),
                            "description": "Run the foreground index for a registered family.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "pause_family",
                            "annotations": Effect::SetFlag.annotations(),
                            "description": "Pause indexing while preserving accepted work.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "resume_family",
                            "annotations": Effect::SetFlag.annotations(),
                            "description": "Resume paused indexing.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "cancel_work",
                            "annotations": Effect::Change.annotations(),
                            "description": "Cancel accepted work for one operation; committed results stay.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}, "operation_id": {"type": "string"}
                                },
                                "required": ["repo", "operation_id"]
                            }
                        },
                        {
                            "name": "inspect_status",
                            "annotations": Effect::Observe.annotations(),
                            "description": "Family policy and indexing state, plus recorded usage for the exact supplied path.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "unregister_family",
                            "annotations": Effect::Change.annotations(),
                            "description": "Retire a family and remove its derived code index. Preserve its settings and curated notes.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "forget_repository",
                            "annotations": Effect::Change.annotations(),
                            "description": "Delete a registered or retired family, its index, settings and owned curated notes.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."}
                                },
                                "required": ["repo"]
                            }
                        },
                        {
                            "name": "recreate_index",
                            "annotations": Effect::Change.annotations(),
                            "description": "Clear derived code and note vectors, then set a new embedding profile. Preserve family identity, note text, and other settings.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the target checkout or indexed directory."},
                                    "draft": {"type": "object", "properties": {
                                        "api_version": {"type": "integer", "enum": [1]},
                                        "expected_family_id": {"type": "string", "format": "uuid"},
                                        "expected_revision": {"type": "integer"},
                                        "backend": {"type": "string", "enum": ["local", "openai", "voyage"]},
                                        "model": {"type": ["string", "null"]}
                                    }, "required": ["api_version", "expected_family_id", "expected_revision", "backend", "model"]}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "convert_directory",
                            "annotations": Effect::Change.annotations(),
                            "description": "Keep a registered directory usable after it becomes a Git repository.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "mutation_id": {"type":"string","format":"uuid","description":"Optional caller UUID. Reuse with the same arguments to recover a lost reply."},
                                    "repo": {"type": "string", "description": "Absolute path of the registered directory, now a primary Git checkout."},
                                    "draft": {"type": "object", "properties": {
                                        "api_version": {"type": "integer", "enum": [1]},
                                        "expected_family_id": {"type": "string", "format": "uuid"},
                                        "expected_revision": {"type": "integer"}
                                    }, "required": ["api_version", "expected_family_id", "expected_revision"]}
                                },
                                "required": ["repo", "draft"]
                            }
                        },
                        {
                            "name": "continue_request",
                            "annotations": Effect::Change.annotations(),
                            "description": "Resume saved work or return the saved result for an operation ID.",
                            "inputSchema": {
                                "type": "object",
                                "properties": {
                                    "operation_id": {"type": "string"}, "message": {"type": "string"}
                                },
                                "required": ["operation_id"]
                            }
                        },
                    ]
        })
    })
}

async fn handle_request(
    ctx: Option<&SearchContext>,
    req: &serde_json::Value,
    wire: Wire,
) -> serde_json::Value {
    let id = &req["id"];
    let method = req["method"].as_str().expect("admitted request");
    let params = &req["params"];
    match method {
        "initialize" => {
            let Wire::Legacy(version)=wire else {unreachable!()};
            success(id,serde_json::json!({"protocolVersion":version,"capabilities":{"tools":{}},"serverInfo":{"name":"muninn","version":env!("CARGO_PKG_VERSION")}}))
        }
        "ping" => success(id,serde_json::json!({})),
        "server/discover" => wire.result(id,serde_json::json!({"capabilities":{"tools":{}},"supportedVersions":protocol::VERSIONS,"_meta":{"io.modelcontextprotocol/serverInfo":{"name":"muninn","version":env!("CARGO_PKG_VERSION")}}}),true),
        "tools/list" => {
            wire.result(id,catalog().clone(),true)
        }
        "tools/call" => {
            let Some(ctx) = ctx else {
                return serde_json::json!({"jsonrpc":"2.0", "id":id, "error": {"code":-32603, "message":"Cannot reach the database. Muninn will reconnect automatically. Retry with the original tool arguments when access returns."}});
            };
            let tool_name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
            let args = params
                .get("arguments")
                .cloned()
                .unwrap_or(serde_json::Value::Object(Default::default()));

            let repo_hint = extract_repo_hint(&args);
            let query_hint = extract_query_hint(&args);
            let started = requests::Arrival::current();
            let result = dispatch_tool(ctx, tool_name, args).await;
            match result {
                Ok(content) => {
                    let duration_ms = started.elapsed().as_millis() as i64;
                    let result_count = count_results(&content);
                    tracing::info!(
                        tool = tool_name,
                        repo = repo_hint.as_deref().unwrap_or(""),
                        query = query_hint.as_deref().unwrap_or(""),
                        duration_ms,
                        result_count = result_count.unwrap_or(-1)
                    );
                    if ctx.record_usage {
                        if let Err(e) = record_usage(
                            &ctx.client,
                            tool_name,
                            repo_hint.as_deref(),
                            duration_ms,
                            result_count,
                        )
                        .await
                        {
                            tracing::warn!(error = %e, "failed to record mcp usage");
                        }
                    }
                    wire.result(id,serde_json::json!({"content":[{"type":"text","text":content.to_string()}]}),false)
                }
                Err(e) => {
                    tracing::warn!(tool = tool_name, error = %e, "tool call failed");
                    if ctx.client.is_closed() {
                        return serde_json::json!({"jsonrpc":"2.0", "id":id, "error": {"code":-32603, "message":"Database connection lost. Muninn will reconnect automatically. Retry with the original arguments or call continue_request with the supplied operation_id."}});
                    }
                    wire.failure(id,&e.to_string(),e.is::<serde_json::Error>())
                }
            }
        }
        _ => serde_json::json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": -32601, "message": "method not found" }
        }),
    }
}

fn init_logging(cfg: &GlobalConfig) -> anyhow::Result<Option<WorkerGuard>> {
    let env_filter = EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info"));
    let stderr_layer = tracing_subscriber::fmt::layer().with_writer(std::io::stderr);

    if !cfg.mcp.logging.enabled {
        tracing_subscriber::registry()
            .with(env_filter)
            .with(stderr_layer)
            .init();
        return Ok(None);
    }

    let log_dir = expand_tilde(&cfg.mcp.logging.dir);
    std::fs::create_dir_all(&log_dir)?;

    if cfg.mcp.logging.retention_days > 0 {
        let _ = prune_log_dir(&log_dir, cfg.mcp.logging.retention_days);
        if cfg.mcp.logging.prune_interval_hours > 0 {
            let log_dir = log_dir.clone();
            let retention = cfg.mcp.logging.retention_days;
            let interval = Duration::from_secs(cfg.mcp.logging.prune_interval_hours * 3600);
            tokio::spawn(async move {
                let mut ticker = tokio::time::interval(interval);
                loop {
                    ticker.tick().await;
                    let _ = prune_log_dir(&log_dir, retention);
                }
            });
        }
    }

    let file_appender = tracing_appender::rolling::daily(&log_dir, "muninn-mcp.log");
    let (file_writer, guard) = tracing_appender::non_blocking(file_appender);
    let file_layer = tracing_subscriber::fmt::layer()
        .with_writer(file_writer)
        .with_ansi(false);

    tracing_subscriber::registry()
        .with(env_filter)
        .with(stderr_layer)
        .with(file_layer)
        .init();

    Ok(Some(guard))
}

fn expand_tilde(path: &str) -> PathBuf {
    if path == "~" {
        return std::env::var("HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from(path));
    }
    if let Some(rest) = path.strip_prefix("~/") {
        if let Ok(home) = std::env::var("HOME") {
            return PathBuf::from(home).join(rest);
        }
    }
    PathBuf::from(path)
}

fn prune_log_dir(dir: &Path, retention_days: u64) -> std::io::Result<()> {
    let cutoff = match SystemTime::now()
        .checked_sub(Duration::from_secs(retention_days.saturating_mul(86_400)))
    {
        Some(t) => t,
        None => return Ok(()),
    };

    for entry in std::fs::read_dir(dir)? {
        let entry = match entry {
            Ok(e) => e,
            Err(_) => continue,
        };
        let path = entry.path();
        let meta = match entry.metadata() {
            Ok(m) => m,
            Err(_) => continue,
        };
        if !meta.is_file() {
            continue;
        }
        let modified = match meta.modified() {
            Ok(m) => m,
            Err(_) => continue,
        };
        if modified < cutoff {
            let _ = std::fs::remove_file(path);
        }
    }
    Ok(())
}

fn extract_repo_hint(args: &serde_json::Value) -> Option<String> {
    if let Some(repo) = args.get("repo").and_then(|v| v.as_str()) {
        return Some(repo.to_string());
    }
    if let Some(cwd) = args.get("cwd").and_then(|v| v.as_str()) {
        return Some(cwd.to_string());
    }

    None
}

fn extract_query_hint(args: &serde_json::Value) -> Option<String> {
    if let Some(query) = args.get("query").and_then(|v| v.as_str()) {
        return Some(query.to_string());
    }
    if let Some(symbol) = args.get("symbol").and_then(|v| v.as_str()) {
        return Some(symbol.to_string());
    }
    None
}

fn count_results(content: &serde_json::Value) -> Option<i64> {
    if let Some(results) = content.get("results").and_then(|v| v.as_array()) {
        return Some(results.len() as i64);
    }
    if let Some(symbols) = content.get("symbols").and_then(|v| v.as_array()) {
        return Some(symbols.len() as i64);
    }
    None
}

async fn record_usage(
    client: &tokio_postgres::Client,
    tool: &str,
    repo_path: Option<&str>,
    duration_ms: i64,
    result_count: Option<i64>,
) -> anyhow::Result<()> {
    // These columns are PostgreSQL INT (int4), so their wire values must be i32.
    // Checked conversions keep unusually large measurements from wrapping.
    let duration_ms = i32::try_from(duration_ms)?;
    let result_count = result_count.map(i32::try_from).transpose()?;
    client
        .execute(
            "INSERT INTO mcp_usage (tool, repo_path, duration_ms, result_count) \
             VALUES ($1, $2, $3, $4)",
            &[&tool, &repo_path, &duration_ms, &result_count],
        )
        .await?;
    Ok(())
}

#[cfg(test)]
#[path = "usage_tests.rs"]
mod usage_tests;

#[cfg(test)]
mod worktree_tests;

fn repo_arg(args: &serde_json::Value) -> anyhow::Result<&str> {
    args["repo"]
        .as_str()
        .ok_or_else(|| anyhow::anyhow!("missing 'repo'"))
}

fn draft_arg(args: &serde_json::Value) -> anyhow::Result<&serde_json::Value> {
    args.get("draft")
        .ok_or_else(|| anyhow::anyhow!("missing 'draft'"))
}

async fn dispatch_tool(
    ctx: &SearchContext,
    name: &str,
    args: serde_json::Value,
) -> anyhow::Result<serde_json::Value> {
    let mut args = args;
    let note = matches!(name, "record_knowledge" | "delete_knowledge");
    let mutation = matches!(
        name,
        "apply_policy"
            | "register_family"
            | "start_family"
            | "reindex_family"
            | "pause_family"
            | "resume_family"
            | "cancel_work"
            | "unregister_family"
            | "forget_repository"
            | "recreate_index"
            | "convert_directory"
    );
    let mut attempt = None;
    if mutation || note {
        let supplied = args
            .as_object_mut()
            .and_then(|a| a.remove("mutation_id"))
            .map(serde_json::from_value::<uuid::Uuid>)
            .transpose()?;
        if note && args.get("operation_id").is_some_and(|v| !v.is_null()) {
            if let Some(id) = supplied {
                anyhow::ensure!(
                    serde_json::from_value::<uuid::Uuid>(args["operation_id"].clone())? == id,
                    "conflicting note IDs"
                );
            }
        } else {
            let id = supplied.unwrap_or_else(uuid::Uuid::new_v4);
            if note
                && args["repo"].as_str().is_some()
                && muninn_core::knowledge::NoteLocation::resolve(&ctx.client, repo_arg(&args)?)
                    .await?
                    .family_id
                    .is_some()
            {
                args["operation_id"] = serde_json::json!(id);
            } else {
                let intent = serde_json::json!([name, args]);
                attempt = Some(
                    muninn_core::mutation::Attempt::begin(&ctx.config.database, id, intent).await?,
                );
            }
        }
    }
    let action = Box::pin(async {
        match name {
            "search_hybrid" => requests::search(ctx, "search_hybrid", args).await,
            "search_fulltext" => requests::search(ctx, "search_fulltext", args).await,
            "search_semantic" => requests::search(ctx, "search_semantic", args).await,
            "search_structural" => requests::search(ctx, "search_structural", args).await,
            "record_knowledge" => {
                let params: tools::RecordKnowledgeParams = serde_json::from_value(args)?;
                let resp = tools::record_knowledge(ctx, params).await?;
                Ok(serde_json::to_value(resp)?)
            }
            "search_knowledge" => requests::search(ctx, "search_knowledge", args).await,
            "delete_knowledge" => {
                let params: tools::DeleteKnowledgeParams = serde_json::from_value(args)?;
                let resp = tools::delete_knowledge(ctx, params).await?;
                Ok(resp)
            }
            "list_knowledge" => {
                let repo = args["repo"]
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("missing 'repo'"))?
                    .to_string();
                let resp = tools::list_knowledge(ctx, &repo).await?;
                Ok(resp)
            }
            "inspect_policy" => Ok(admin::inspect_policy(ctx, repo_arg(&args)?).await?),
            "check_policy" => {
                Ok(admin::check_policy(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "apply_policy" => {
                Ok(admin::apply_policy(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "preflight_family" => Ok(admin::preflight_family(ctx, repo_arg(&args)?).await?),
            "register_family" => {
                Ok(admin::register_family(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "start_family" => {
                Ok(admin::start_family(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "reindex_family" => Ok(admin::reindex_family(ctx, repo_arg(&args)?).await?),
            "pause_family" => Ok(admin::pause_family(ctx, repo_arg(&args)?).await?),
            "resume_family" => Ok(admin::resume_family(ctx, repo_arg(&args)?).await?),
            "cancel_work" => Ok(admin::cancel_work(
                ctx,
                repo_arg(&args)?,
                args["operation_id"]
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("missing 'operation_id'"))?,
            )
            .await?),
            "inspect_status" => Ok(admin::inspect_status(ctx, repo_arg(&args)?).await?),
            "unregister_family" => Ok(admin::unregister_family(ctx, repo_arg(&args)?).await?),
            "forget_repository" => Ok(admin::forget_repository(ctx, repo_arg(&args)?).await?),
            "recreate_index" => {
                Ok(admin::recreate_index(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "convert_directory" => {
                Ok(admin::convert_directory(ctx, repo_arg(&args)?, draft_arg(&args)?).await?)
            }
            "continue_request" => Ok(admin::continue_request(
                ctx,
                args["operation_id"]
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("missing 'operation_id'"))?,
                args["message"].as_str().map(str::to_string),
            )
            .await?),
            other => Err(anyhow::anyhow!("unknown tool: {}", other)),
        }
    });
    match attempt {
        Some(attempt) => attempt.run(action).await,
        None => action.await,
    }
}

#[test]
fn advertised_effects_cover_every_tool() {
    let mut seen = std::collections::BTreeSet::new();
    for tool in catalog()["tools"].as_array().unwrap() {
        let name = tool["name"].as_str().unwrap();
        assert!(seen.insert(name));
        let (read, repeat) = match name {
            "list_knowledge" | "inspect_policy" | "check_policy" | "inspect_status"
            | "preflight_family" => (true, true),
            "pause_family" | "resume_family" => (false, true),
            "search_knowledge" | "search_hybrid" | "search_fulltext" | "search_semantic"
            | "search_structural" | "record_knowledge" | "delete_knowledge" | "apply_policy"
            | "register_family" | "start_family" | "reindex_family" | "cancel_work"
            | "unregister_family" | "forget_repository" | "recreate_index"
            | "convert_directory" | "continue_request" => (false, false),
            _ => panic!("unclassified tool {name}"),
        };
        assert_eq!(
            tool["annotations"],
            serde_json::json!({
                "readOnlyHint": read, "destructiveHint": !read,
                "idempotentHint": repeat, "openWorldHint": true
            }),
            "{name}"
        );
    }
    assert_eq!(seen.len(), 24);
}
