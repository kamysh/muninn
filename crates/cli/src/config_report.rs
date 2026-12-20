//! Human-readable inspection. Only explicitly public fields reach the renderer.
use anyhow::{ensure, Context, Result};
use muninn_core::{
    config::{self, GlobalConfig, SslMode, EXCLUDE_DEFAULTS, VENDOR_DEFAULTS},
    db,
    family_policy::{self as policy, Backend, Defaults, Policy},
};
use serde_json::json;
use std::{env, fmt::Write, path::Path};

pub async fn run(path: Option<&Path>) -> Result<()> {
    let raw = std::fs::read_to_string(GlobalConfig::config_path())
        .context("cannot read ~/.config/muninn/config.toml")?;
    let cfg = GlobalConfig::from_toml_str(&raw)?;
    cfg.validate()?;
    let limit = db::watcher_pool::Pool::limit(&cfg.database)?;
    cfg.database.check_tls()?;
    let log = &cfg.mcp.logging;
    ensure!(
        !log.enabled
            || log.retention_days == 0
            || log.prune_interval_hours.checked_mul(3600).is_some(),
        "mcp.logging.prune_interval_hours overflows seconds"
    );
    let mut report = String::new();
    let (source, policy, defaults) = if let Some(path) = path {
        let mut client = db::connect(&cfg.database)
            .await
            .map_err(|_| anyhow::anyhow!("cannot connect to the configured database"))?;
        let mut view = policy::readonly::query(
            &mut client,
            path,
            policy::readonly::Operation::Inspect,
            None,
        )
        .await?;
        writeln!(
            report,
            "Registered family {} · revision {} · defaults {}",
            view["family_id"], view["revision"], view["defaults_revision"]
        )?;
        let policy: Policy = serde_json::from_value(view["policy"].take())?;
        let defaults: Defaults = serde_json::from_value(view["defaults"].take())?;
        policy.validate()?;
        defaults.validate()?;
        ("family policy", policy, defaults)
    } else {
        writeln!(report, "Global settings · ~/.config/muninn/config.toml\nFamily settings apply to new registrations. Existing families keep their saved policy.")?;
        (
            "config.toml",
            policy::policy_from_global("preview".into(), &cfg)?,
            policy::defaults_from_global(&cfg)?,
        )
    };
    let configured = config::configured_keys(&raw)?;
    let source_for = |key: &str| {
        if configured(key) {
            "config.toml"
        } else {
            "built-in default"
        }
    };
    macro_rules! row {
        ($key:literal, $value:expr, $source:expr, $meaning:expr) => {
            writeln!(
                report,
                "{} = {}  [{}]\n    {}",
                $key, $value, $source, $meaning
            )?
        };
        ($key:literal, $value:expr, $meaning:expr) => {
            row!($key, $value, source_for($key), $meaning)
        };
    }
    let db = &cfg.database;
    let optional = |s: &Option<String>| s.as_ref().map_or("unset".into(), |x| json!(x).to_string());
    writeln!(report, "\nDatabase")?;
    row!(
        "database.host",
        json!(db.host),
        "PostgreSQL host or Unix socket directory."
    );
    row!("database.port", db.port, "PostgreSQL port number.");
    row!(
        "database.dbname",
        json!(db.dbname),
        "Database containing the registry and family schemas."
    );
    row!("database.user", json!(db.user), "PostgreSQL login role.");
    let password = db.password_source();
    row!(
        "database.password",
        if password.is_some() {
            "<redacted>"
        } else {
            "unset"
        },
        password.unwrap_or("no matching credential"),
        "Uses a configured password first, then PGPASSWORD, then a matching password file entry."
    );
    let (file, from) = match (&db.pgpassfile, env::var_os("PGPASSFILE")) {
        (Some(s), _) => (json!(s).to_string(), "config.toml"),
        (_, Some(s)) => (format!("{s:?}"), "PGPASSFILE"),
        _ => ("~/.pgpass".into(), "built-in default"),
    };
    row!("database.pgpassfile",file,from,"Fallback credentials for this host, port, database and role. Ignored with a direct password or insecure file permissions.");
    row!(
        "database.dsn_override",
        if db.dsn_override.is_some() {
            "<redacted>"
        } else {
            "unset"
        },
        "Ignored. Muninn connects using the separate database fields."
    );
    let tls = db.ssl_mode.unwrap_or(SslMode::Prefer);
    row!("database.ssl_mode",json!(tls),match tls {
        SslMode::Prefer => "Try TLS first and allow plaintext if unsupported. Server identity is unchecked.",
        SslMode::Disable => "Use plaintext only.",
        SslMode::Allow => "Try plaintext first and retry with TLS on server rejection. Server identity is unchecked.",
        SslMode::Require => "Require TLS without checking server identity.",
        SslMode::VerifyCa => "Require TLS and verify the certificate chain only.",
        SslMode::VerifyFull => "Require TLS and verify the certificate chain and hostname.",
    });
    row!(
        "database.ssl_root_cert",
        optional(&db.ssl_root_cert),
        "PEM trust bundle replacing system roots for certificate verification."
    );
    row!(
        "database.ssl_client_cert",
        optional(&db.ssl_client_cert),
        "PEM certificate for client authentication over TLS. Requires the matching key."
    );
    row!(
        "database.ssl_client_key",
        if db.ssl_client_key.is_some() {
            "<redacted>"
        } else {
            "unset"
        },
        "Private key file for the client certificate. Requires the matching certificate."
    );
    row!("database.max_connections",limit,"Maximum PostgreSQL connections shared across all repositories in one watcher process. CLI and MCP processes connect separately.");
    row!(
        "database.connect_timeout",
        db.connect_timeout.map_or(
            "no explicit timeout (10 seconds for dedicated family preparation)".into(),
            |v| format!("{v} seconds")
        ),
        "Time allowed to establish a connection, independent of query duration."
    );
    row!("database.application_name",optional(&db.application_name),"Session label in pg_stat_activity. Role-specific names such as muninn-index take precedence.");

    writeln!(report, "\nEmbedding and watcher settings")?;
    let backend = policy.embeddings.backend;
    row!(
        "embeddings.backend",
        json!(backend),
        source,
        "Provider used to turn text into vectors for semantic search."
    );
    row!(
        "embeddings.model",
        json!(backend.model_identity()),
        if backend == Backend::Local {
            "fixed local model"
        } else {
            source
        },
        "Vector model. Local embeddings ignore the configured model."
    );
    let credential = crate::readonly::credential_availability(&cfg, backend);
    row!("embeddings.api_key",match credential {
        "configured_not_verified" => "<redacted, unverified>",
        "not_required" => "unused",
        _ => "missing for selected provider",
    },source_for("embeddings.api_key"),"Only used for a hosted provider matching the global backend. Missing credentials prevent hosted embedding.");
    let (cache, from) = match cfg
        .embeddings
        .cache_dir
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        Some(s) => (json!(s).to_string(), "config.toml"),
        None => match env::var_os("HF_HUB_CACHE") {
            Some(s) => (format!("{s:?}"), "HF_HUB_CACHE"),
            None => match env::var("HF_HOME") {
                Ok(s) => (format!("{:?}", Path::new(&s).join("hub")), "HF_HOME"),
                Err(_) => ("~/.cache/huggingface/hub".into(), "built-in default"),
            },
        },
    };
    row!("embeddings.cache_dir",cache,from,"Cache for local model files. Blank paths fall back to the environment. Hosted providers ignore this path.");
    row!(
        "embeddings.batch_size",
        policy.embeddings.batch_size,
        source,
        "Texts per embedding batch. The local encoder processes its input slice together."
    );
    row!(
        "watcher.debounce_ms",
        policy.watcher.debounce_ms,
        source,
        "Milliseconds to collect file changes before processing them together."
    );
    writeln!(
        report,
        "\nFile selection · apply rules in order, ! reverses a match"
    )?;
    let setting_source = |key| {
        if path.is_some() {
            source
        } else {
            source_for(key)
        }
    };
    row!(
        "index.limits.selected_bytes",
        policy.limits.selected_bytes,
        setting_source("index.limits.selected_bytes"),
        "Maximum file size in bytes for indexing."
    );
    row!("index.limits.structural_bytes",policy.limits.structural_bytes,setting_source("index.limits.structural_bytes"),"Maximum size in bytes for structural parsing. Larger selected files still receive text indexing.");
    if path.is_some() {
        row!(
            "name",
            json!(policy.name),
            source,
            "Display name shared by this family's worktrees."
        );
        row!(
            "index.exclude",
            json!(defaults.index.exclude),
            "saved defaults",
            "Base rules for skipping files."
        );
        row!(
            "index.vendor",
            json!(defaults.index.vendor),
            "saved defaults",
            "Base rules for classifying vendored files."
        );
    } else {
        row!(
            "index.exclude",
            json!(EXCLUDE_DEFAULTS),
            "shipped rules",
            "Base rules for skipping files."
        );
        row!(
            "index.vendor",
            json!(VENDOR_DEFAULTS),
            "shipped rules",
            "Base rules for classifying vendored files."
        );
    }
    row!(
        "index.exclude",
        if path.is_some() {
            json!(policy.index.exclude)
        } else {
            json!(cfg.index.exclude)
        },
        setting_source("index.exclude"),
        "Additional rules applied after the base list. Excluded files are skipped entirely."
    );
    row!("index.vendor",if path.is_some() {json!(policy.index.vendor)} else {json!(cfg.index.vendor)},setting_source("index.vendor"),"Additional rules applied after the base list. Vendored files stay searchable with lower priority and lazy embeddings.");
    writeln!(report, "\nMCP")?;
    row!(
        "mcp.record_usage",
        cfg.mcp.record_usage,
        "Record tool usage in PostgreSQL independently of file logging."
    );
    row!(
        "mcp.logging.enabled",
        log.enabled,
        "Write MCP diagnostic logs to disk. When disabled all logging options below are ignored."
    );
    row!(
        "mcp.logging.dir",
        json!(log.dir),
        "Directory for MCP log files. A leading ~/ denotes the home directory."
    );
    row!(
        "mcp.logging.retention_days",
        log.retention_days,
        "Remove logs older than this many days. Zero disables pruning."
    );
    row!(
        "mcp.logging.prune_interval_hours",
        log.prune_interval_hours,
        "Hours between pruning passes. Zero means startup only. Ignored when retention is zero."
    );
    let status = match credential {
        "not_required" => "Configuration valid. The local model was not loaded.",
        "configured_not_verified" => "Configuration valid. Provider access was not tested.",
        _ => "Settings validated. Hosted embeddings are unavailable without a matching API key.",
    };
    println!("{report}\n{status}");
    Ok(())
}
