use serde::{Deserialize, Serialize};

// ── Embedding backend ──────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum EmbeddingBackend {
    Voyage,
    OpenAI,
    Local,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct EmbeddingConfig {
    pub backend: EmbeddingBackend,
    /// Required for `voyage` and `openai`; ignored (and not required) for `local`,
    /// which uses a hardcoded bundled model.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model: Option<String>,
    pub api_key: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache_dir: Option<String>,
    pub batch_size: usize,
}

impl Default for EmbeddingConfig {
    fn default() -> Self {
        Self {
            backend: EmbeddingBackend::Voyage,
            model: Some("voyage-code-3".to_string()),
            api_key: None,
            cache_dir: None,
            batch_size: 64,
        }
    }
}

// ── SSL mode ──────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum SslMode {
    Disable,
    Allow,
    Prefer,
    Require,
    VerifyCa,
    VerifyFull,
}

// ── Database config ────────────────────────────────────────────────────────

#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct DatabaseConfig {
    // Required fields — must be present in every config layer.
    pub host: String,
    pub port: u16,
    pub dbname: String,
    pub user: String,
    /// Literal password; precedes PGPASSWORD and password-file lookup.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub password: Option<String>,
    /// Password file; precedes PGPASSFILE and ~/.pgpass.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pgpassfile: Option<String>,

    // Optional fields — absent means use the driver or pool default.
    /// Accepted for compatibility. The connection builder ignores this field.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dsn_override: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_mode: Option<SslMode>,
    /// Path to a PEM CA bundle for server certificate verification.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_root_cert: Option<String>,
    /// Path to a PEM client certificate (mutual TLS).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_client_cert: Option<String>,
    /// Path to a PEM client private key (mutual TLS).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ssl_client_key: Option<String>,
    /// Connection pool size. Default: 10.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_connections: Option<u32>,
    /// Seconds to wait for a connection before giving up. Default: no timeout.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub connect_timeout: Option<u64>,
    /// Shown in pg_stat_activity. Default: binary name chosen by driver.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub application_name: Option<String>,
}

impl std::fmt::Debug for DatabaseConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DatabaseConfig")
            .field("host", &self.host)
            .field("port", &self.port)
            .field("dbname", &self.dbname)
            .field("user", &self.user)
            .field("password", &self.password.as_ref().map(|_| "[REDACTED]"))
            .field("pgpassfile", &self.pgpassfile)
            .field("ssl_mode", &self.ssl_mode)
            .finish_non_exhaustive()
    }
}

impl Default for DatabaseConfig {
    fn default() -> Self {
        Self {
            host: "localhost".to_string(),
            port: 5432,
            dbname: "muninn".to_string(),
            user: std::env::var("USER").unwrap_or_else(|_| "muninn".to_string()),
            password: None,
            pgpassfile: None,
            dsn_override: None,
            ssl_mode: None,
            ssl_root_cert: None,
            ssl_client_cert: None,
            ssl_client_key: None,
            max_connections: None,
            connect_timeout: None,
            application_name: None,
        }
    }
}

// ── Watcher config ─────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct WatcherConfig {
    pub debounce_ms: u64,
}

impl Default for WatcherConfig {
    fn default() -> Self {
        Self { debounce_ms: 300 }
    }
}

// ── Index config ─────────────────────────────────────────────────────────────

/// Shipped default `exclude` globs (drop — degenerate / generated junk).
/// Spec: Muninn.Config.excludeDefaults.
pub const EXCLUDE_DEFAULTS: &[&str] = &[
    ".git/",
    "**/*.min.js",
    "**/*.min.css",
    "**/*.map",
    "**/*.snap",
    "**/package-lock.json",
    "**/yarn.lock",
    "**/pnpm-lock.yaml",
    "**/Cargo.lock",
    "**/poetry.lock",
    "**/Gemfile.lock",
    "**/composer.lock",
];

/// Shipped default `vendor` globs (down-weight — real code, rarely wanted first).
/// Spec: Muninn.Config.vendorDefaults.
pub const VENDOR_DEFAULTS: &[&str] = &[
    "**/node_modules/**",
    "**/vendor/**",
    "vendor/",
    "**/.venv/**",
    "**/venv/**",
    "**/site-packages/**",
    "**/target/**",
    "**/dist/**",
    "**/build/**",
    "**/.tox/**",
    "**/__pycache__/**",
];

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Default)]
#[serde(default, deny_unknown_fields)]
pub struct IndexConfig {
    /// Glob patterns (relative to the repo root) to DROP from indexing entirely.
    /// muninn indexes everything by default — including files normally hidden by
    /// .gitignore — because they are often worth searching. Resolution layers
    /// shipped defaults ++ global (last-match-wins, `!pattern` negates);
    /// see `EffectiveConfig::from_global`. Spec: Muninn.Config.exclude.
    pub exclude: Vec<String>,
    /// Glob patterns to classify as Tier 2 (vendored): indexed but down-weighted
    /// in search and embedded lazily, rather than dropped. Same layered-fold
    /// resolution as `exclude`. Spec: Muninn.Config.vendor.
    pub vendor: Vec<String>,
    pub limits: FileLimits,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(default, deny_unknown_fields)]
pub struct FileLimits {
    pub selected_bytes: u64,
    pub structural_bytes: u64,
}

impl Default for FileLimits {
    fn default() -> Self {
        Self {
            selected_bytes: 10 * 1024 * 1024,
            structural_bytes: 1024 * 1024,
        }
    }
}

// ── MCP config ───────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(default, deny_unknown_fields)]
pub struct McpLogConfig {
    pub enabled: bool,
    pub dir: String,
    pub retention_days: u64,
    pub prune_interval_hours: u64,
}

impl Default for McpLogConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            dir: "~/.local/state/muninn/mcp".to_string(),
            retention_days: 7,
            prune_interval_hours: 24,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(default, deny_unknown_fields)]
pub struct McpConfig {
    #[serde(default = "default_true")]
    pub record_usage: bool,
    #[serde(default)]
    pub logging: McpLogConfig,
}

impl Default for McpConfig {
    fn default() -> Self {
        Self {
            record_usage: true,
            logging: McpLogConfig::default(),
        }
    }
}

fn default_true() -> bool {
    true
}

// ── Global config ──────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(deny_unknown_fields)]
pub struct GlobalConfig {
    pub database: DatabaseConfig,
    pub embeddings: EmbeddingConfig,
    pub watcher: WatcherConfig,
    #[serde(default)]
    pub index: IndexConfig,
    #[serde(default)]
    pub mcp: McpConfig,
}

impl GlobalConfig {
    pub fn config_path() -> std::path::PathBuf {
        let home = std::env::var("HOME").unwrap_or_default();
        std::path::PathBuf::from(home).join(".config/muninn/config.toml")
    }

    pub fn template_content() -> &'static str {
        CONFIG_TEMPLATE
    }

    pub fn from_toml_str(content: &str) -> anyhow::Result<Self> {
        toml::from_str(content).map_err(|e: toml::de::Error| {
            let line = e.span().map(|span| {
                content[..span.start]
                    .bytes()
                    .filter(|b| *b == b'\n')
                    .count()
                    + 1
            });
            anyhow::anyhow!(
                "invalid Muninn config TOML{}",
                line.map(|n| format!(" at line {n}")).unwrap_or_default()
            )
        })
    }

    pub fn validate(&self) -> anyhow::Result<()> {
        anyhow::ensure!(
            !self.database.host.trim().is_empty(),
            "[database] host must not be empty"
        );
        anyhow::ensure!(
            !self.database.dbname.trim().is_empty(),
            "[database] dbname must not be empty"
        );
        anyhow::ensure!(
            !self.database.user.trim().is_empty(),
            "[database] user must not be empty"
        );
        anyhow::ensure!(
            self.embeddings.batch_size > 0,
            "[embeddings] batch_size must be greater than 0"
        );
        if self.embeddings.backend != EmbeddingBackend::Local {
            anyhow::ensure!(
                self.embeddings
                    .model
                    .as_deref()
                    .map(|s| !s.trim().is_empty())
                    .unwrap_or(false),
                "[embeddings] model is required for voyage and openai backends"
            );
        }
        Ok(())
    }

    pub fn load() -> anyhow::Result<Self> {
        let path = Self::config_path();
        if !path.exists() {
            anyhow::bail!(
                "no config file found at {}\n\
                 Run `muninn config --global` to create one.",
                path.display()
            );
        }
        // Config may contain API keys — warn if it is readable by group or world.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if let Ok(meta) = std::fs::metadata(&path) {
                let mode = meta.permissions().mode();
                if mode & 0o077 != 0 {
                    eprintln!(
                        "WARNING: {} has permissions {:04o} — it may contain API keys \
                         and should be readable only by the owner (chmod 600 {:?})",
                        path.display(),
                        mode & 0o777,
                        path
                    );
                }
            }
        }
        let content = std::fs::read_to_string(&path)?;
        Self::from_toml_str(&content)
    }

    pub fn load_from(path: &std::path::Path) -> anyhow::Result<Self> {
        let content = std::fs::read_to_string(path)
            .map_err(|e| anyhow::anyhow!("cannot read config {}: {}", path.display(), e))?;
        Self::from_toml_str(&content)
    }

    /// Create a template config at the default path.
    /// Returns an error if the file already exists.
    pub fn create_template() -> anyhow::Result<std::path::PathBuf> {
        let path = Self::config_path();
        if path.exists() {
            anyhow::bail!("config already exists at {}", path.display());
        }
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        use std::io::Write;
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        options.open(&path)?.write_all(CONFIG_TEMPLATE.as_bytes())?;
        Ok(path)
    }
}

const CONFIG_TEMPLATE: &str = r#"# ~/.config/muninn/config.toml — muninn global configuration
#
# Lines marked REQUIRED must be filled in before muninn will work correctly.
# Everything else can be left at its default value to start.
#
# After editing, run:  muninn add <path/to/your/repo>

# ── Database ──────────────────────────────────────────────────────────────────
# muninn stores chunks, embeddings, and the symbol graph in PostgreSQL.
# See docs/get-started.md — Step 2 shows how to create the database and user.

[database]
host   = "localhost"
port   = 5432
dbname = "muninn"
user   = "YOUR_DB_USER"    # REQUIRED — replace with your PostgreSQL username (e.g. "alice")

# Password precedence: password, nonempty PGPASSWORD, then password file.
# File selection: pgpassfile, PGPASSFILE, then ~/.pgpass (chmod 600).
# password = "literal password"   # Optional; TOML string escaping applies.
# pgpassfile = "/path/to/pgpass"   # Optional explicit password file.

# ── Optional connection settings ──────────────────────────────────────────────
# ssl_mode = "prefer"        # disable | allow | prefer | require | verify-ca | verify-full
# ssl_root_cert   = "/path/to/ca.pem"           # CA bundle for server cert verification
# ssl_client_cert = "/path/to/client-cert.pem"  # client certificate (mutual TLS)
# ssl_client_key  = "/path/to/client-key.pem"   # client private key  (mutual TLS)
# max_connections = 10       # shared by all repositories in one watcher
# connect_timeout = 30       # seconds, default unset except dedicated preparation (10 seconds)
# application_name = "muninn"  # shown in pg_stat_activity

# The legacy dsn_override setting is ignored. Use the fields above.
# Run muninn config check to inspect the effective settings.

# ── Embeddings ────────────────────────────────────────────────────────────────
# Embeddings power semantic (vector) search.  Choose one backend:
#
#   voyage  — Voyage AI (https://www.voyageai.com).  Best quality for code.
#             Get a key at https://dash.voyageai.com  →  API Keys.
#             Default model: voyage-code-3 (1024 dims).
#
#   openai  — OpenAI Embeddings API.
#             Get a key at https://platform.openai.com  →  API keys.
#             Suggested model: text-embedding-3-small (1536 dims).
#
#   local   — No API key required.  Runs potion-base-32M static embeddings
#             (512 dims) entirely on-device, pure-Rust.  ~120 MB download on
#             first use; embeds ~6k chunks/sec (fast enough to index deps too).
#             Lower contextual quality than a transformer (voyage/openai) but
#             ample for code search.
#
# WARNING: the backend (and therefore the vector dimension) is frozen after the
# first index run.  To switch backends you must unregister and re-index the repo.

[embeddings]
backend    = "voyage"           # voyage | openai | local
model      = "voyage-code-3"    # REQUIRED for voyage/openai; omit for local (model is bundled)
api_key    = "YOUR_API_KEY"     # REQUIRED for voyage/openai — paste your key here
cache_dir  = "/path/to/cache"   # optional: local model cache directory
batch_size = 64                 # texts sent to the API in one request; reduce if you hit rate limits

# ── Watcher ───────────────────────────────────────────────────────────────────
# The muninn-index daemon watches your repos for file changes and re-indexes
# modified files automatically.  debounce_ms is how long to wait after the last
# change before triggering a re-index (avoids thrashing during large saves/rebases).
# The daemon discovers repos automatically from the database — no scan_roots needed.
# Use `muninn add <path>` to add a repo and `muninn remove <path>` to remove it.

[watcher]
debounce_ms = 300   # milliseconds; 300 is a good default for most editors

# ── Index ─────────────────────────────────────────────────────────────────────
# muninn indexes EVERYTHING under a repo root by default — including files that
# .gitignore normally hides (node_modules, build output, dotfiles) — because
# those are often worth searching. Only `.git/`, binary files, and files larger
# than 10 MiB are skipped automatically. Add glob patterns here (relative to the
# repo root) to opt specific paths back out. Leave empty to index everything.

[index]
exclude = []   # e.g. ["target/", "dist/", "**/*.min.js"]

# ── MCP (Claude Code) ─────────────────────────────────────────────────────────
# muninn-mcp serves search tools to Claude Code and can keep a local usage log.
# Logs are rotated daily; old logs are pruned periodically.

[mcp]
record_usage = true  # write aggregate usage stats into the database

[mcp.logging]
enabled = true
dir = "~/.local/state/muninn/mcp"
retention_days = 7
prune_interval_hours = 24
"#;

// ── Effective config ───────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct EffectiveConfig {
    pub database: DatabaseConfig,
    pub embeddings: EmbeddingConfig,
    pub watcher: WatcherConfig,
    /// Resolved exclusion rules from stored policy or global defaults.
    pub exclude: Vec<String>,
    /// Resolved vendor rules from stored policy or global defaults.
    pub vendor: Vec<String>,
    pub repo_name: String,
}

impl EffectiveConfig {
    /// Runtime defaults for database registrations without a stored family policy.
    pub fn from_global(global: &GlobalConfig, dir_name: &str) -> Self {
        Self {
            database: global.database.clone(),
            embeddings: global.embeddings.clone(),
            watcher: global.watcher.clone(),
            exclude: EXCLUDE_DEFAULTS
                .iter()
                .map(|s| s.to_string())
                .chain(global.index.exclude.iter().cloned())
                .collect(),
            vendor: VENDOR_DEFAULTS
                .iter()
                .map(|s| s.to_string())
                .chain(global.index.vendor.iter().cloned())
                .collect(),
            repo_name: dir_name.to_owned(),
        }
    }
}

// ── TOML key editing (config get/set/unset) ─────────────────────────────────
// Comment- and formatting-preserving edits to a TOML config file, keyed by a
// dotted path (e.g. "database.port", "index.exclude"). Pure content→content so
// the caller can validate the result (by typed parse) before writing. Used by
// `muninn config get/set/unset --global`.

/// Set a dotted `key` to a TOML value literal (`value` is parsed as TOML, so
/// `7432`, `"voyage"`, `["a","b"]`, `true` all work). Intermediate tables are
/// created as needed. Returns the new file content.
pub fn toml_set(content: &str, key: &str, value: &str) -> anyhow::Result<String> {
    use toml_edit::{DocumentMut, Item, Table, Value};
    let mut doc: DocumentMut = content
        .parse()
        .map_err(|_| anyhow::anyhow!("config is not valid TOML"))?;
    // Parse the value as a TOML literal (number / bool / array / quoted string);
    // fall back to a bare string when it doesn't parse, so `backend=local` and
    // `model=voyage-code-3` work without shell-quoting the inner quotes. Type
    // mismatches are caught by the caller's typed validation after the edit.
    let val: Value = value.parse().unwrap_or_else(|_| Value::from(value));
    let segs: Vec<&str> = key.split('.').collect();
    anyhow::ensure!(
        !segs.iter().any(|s| s.is_empty()),
        "invalid config key `{}`",
        key
    );
    let (last, parents) = segs.split_last().unwrap();
    let mut tbl: &mut Table = doc.as_table_mut();
    for p in parents {
        let entry = tbl.entry(p).or_insert(Item::Table(Table::new()));
        tbl = entry
            .as_table_mut()
            .ok_or_else(|| anyhow::anyhow!("config key `{}`: `{}` is not a table", key, p))?;
    }
    tbl.insert(last, Item::Value(val));
    Ok(doc.to_string())
}

/// Remove a dotted `key`. Absent keys are a no-op. Returns the new file content.
pub fn toml_unset(content: &str, key: &str) -> anyhow::Result<String> {
    use toml_edit::DocumentMut;
    let mut doc: DocumentMut = content
        .parse()
        .map_err(|_| anyhow::anyhow!("config is not valid TOML"))?;
    let segs: Vec<&str> = key.split('.').collect();
    let (last, parents) = segs.split_last().unwrap();
    let mut tbl = doc.as_table_mut();
    for p in parents {
        match tbl.get_mut(p).and_then(|i| i.as_table_mut()) {
            Some(t) => tbl = t,
            None => return Ok(doc.to_string()),
        }
    }
    tbl.remove(last);
    Ok(doc.to_string())
}

/// Read a dotted `key`, returning its rendered TOML value, or None if absent.
pub fn toml_get(content: &str, key: &str) -> anyhow::Result<Option<String>> {
    use toml_edit::DocumentMut;
    let doc: DocumentMut = content
        .parse()
        .map_err(|_| anyhow::anyhow!("config is not valid TOML"))?;
    // Navigate with `.get()` (not `&item[seg]`, whose Index impl panics on a
    // missing or non-table segment). Any absent / through-scalar segment → None.
    let mut item = doc.as_item();
    for seg in key.split('.') {
        match item.as_table_like().and_then(|t| t.get(seg)) {
            Some(i) => item = i,
            None => return Ok(None),
        }
    }
    if item.is_none() {
        return Ok(None);
    }
    // Render just the value — never the surrounding decor (a trailing `# comment`
    // on the source line lives in the value's suffix decor, and `to_string()`
    // would include it). Strings come out unquoted for clean scripting.
    let rendered = match item.as_value() {
        Some(toml_edit::Value::String(s)) => s.value().clone(),
        Some(v) => {
            let mut v = v.clone();
            v.decor_mut().set_prefix("");
            v.decor_mut().set_suffix("");
            v.to_string().trim().to_string()
        }
        None => item.to_string().trim().to_string(),
    };
    Ok(Some(rendered))
}

/// Test explicit presence without rendering values, including credentials.
/// Defaults cannot be distinguished from explicit equal values after deserialization.
pub fn configured_keys(content: &str) -> anyhow::Result<impl Fn(&str) -> bool> {
    let tree: toml::Value =
        toml::from_str(content).map_err(|_| anyhow::anyhow!("invalid Muninn config TOML"))?;
    Ok(move |key: &str| {
        key.split('.')
            .try_fold(&tree, |node, part| node.get(part))
            .is_some()
    })
}

impl DatabaseConfig {
    pub fn check_tls(&self) -> anyhow::Result<()> {
        crate::tls::connector(
            &self.ssl_mode.unwrap_or(SslMode::Prefer),
            self.ssl_root_cert.as_deref(),
            self.ssl_client_cert.as_deref(),
            self.ssl_client_key.as_deref(),
        )
        .map(|_| ())
        .map_err(|e| anyhow::anyhow!("database TLS configuration failed: {}", e))
    }

    /// Only disclose the source. Follow the driver's password precedence and file checks.
    pub fn password_source(&self) -> Option<&'static str> {
        crate::password::resolve_with_source(
            self.password.as_deref(),
            self.pgpassfile.as_deref(),
            &self.host,
            self.port,
            &self.dbname,
            &self.user,
        )
        .map(|(source, _)| source)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::LineRange;

    #[test]
    fn line_range_valid() {
        let r = LineRange { start: 1, end: 10 };
        assert!(r.is_valid());
    }

    #[test]
    fn line_range_single_line_valid() {
        let r = LineRange { start: 5, end: 5 };
        assert!(r.is_valid());
    }

    #[test]
    fn line_range_inverted_invalid() {
        let r = LineRange { start: 10, end: 5 };
        assert!(!r.is_valid());
    }

    #[test]
    fn toml_get_missing_and_nested_does_not_panic() {
        // Verifier: does chained Item indexing panic on missing / through-scalar keys?
        assert_eq!(toml_get("a = 1\n", "a.b").unwrap(), None);
        assert_eq!(toml_get("", "x.y").unwrap(), None);
        assert_eq!(toml_get("[t]\nk = 1\n", "missing").unwrap(), None);
        assert_eq!(
            toml_get("[t]\nk = 1\n", "t.k").unwrap(),
            Some("1".to_string())
        );
        assert_eq!(toml_get("[t]\nk = 1\n", "t.k.deeper").unwrap(), None);
    }

    #[test]
    fn toml_set_then_get_roundtrip_and_string_fallback() {
        let s = toml_set("", "embeddings.backend", "local").unwrap();
        // strings render unquoted, no decor
        assert_eq!(
            toml_get(&s, "embeddings.backend").unwrap(),
            Some("local".to_string())
        );
        let s2 = toml_set(&s, "database.port", "7432").unwrap();
        assert_eq!(
            toml_get(&s2, "database.port").unwrap(),
            Some("7432".to_string())
        );
    }

    #[test]
    fn toml_get_strips_trailing_comment_and_quotes() {
        let content = "[embeddings]\nbackend = \"local\"           # voyage | openai | local\n";
        assert_eq!(
            toml_get(content, "embeddings.backend").unwrap(),
            Some("local".to_string())
        );
        let arr = "[index]\nexclude = [\"a\",\"b\"]  # globs\n";
        assert_eq!(
            toml_get(arr, "index.exclude").unwrap(),
            Some("[\"a\",\"b\"]".to_string())
        );
    }

    #[test]
    fn config_default_embedding_is_voyage() {
        let cfg = EmbeddingConfig::default();
        assert_eq!(cfg.backend, EmbeddingBackend::Voyage);
        assert_eq!(cfg.model, Some("voyage-code-3".to_string()));
        assert_eq!(cfg.batch_size, 64);
    }

    #[test]
    fn config_default_debounce() {
        let cfg = WatcherConfig::default();
        assert_eq!(cfg.debounce_ms, 300);
    }

    #[test]
    fn unbound_registration_uses_global_settings_and_shipped_rules() {
        let mut global = GlobalConfig::default();
        global.embeddings.backend = EmbeddingBackend::Local;
        global.embeddings.model = None;
        global.embeddings.batch_size = 32;
        global.database.port = 5433;
        global.watcher.debounce_ms = 777;
        global.index.exclude = vec!["generated/".into(), "!keep/".into()];
        global.index.vendor = vec!["third_party/".into()];
        let effective = EffectiveConfig::from_global(&global, "example");
        assert_eq!(effective.repo_name, "example");
        assert_eq!(effective.database.port, 5433);
        assert_eq!(effective.embeddings.backend, EmbeddingBackend::Local);
        assert_eq!(effective.embeddings.batch_size, 32);
        assert_eq!(effective.watcher.debounce_ms, 777);
        let mut exclusions: Vec<String> = EXCLUDE_DEFAULTS.iter().map(|s| s.to_string()).collect();
        exclusions.extend(global.index.exclude);
        assert_eq!(effective.exclude, exclusions);
        let mut vendors: Vec<String> = VENDOR_DEFAULTS.iter().map(|s| s.to_string()).collect();
        vendors.extend(global.index.vendor);
        assert_eq!(effective.vendor, vendors);
    }

    #[test]
    fn global_rules_survive_toml_set_get_round_trip() {
        let base = GlobalConfig::template_content();
        let updated = toml_set(base, "index.exclude", "[\"a/\", \"b/\"]").unwrap();
        assert_eq!(
            toml_get(&updated, "index.exclude").unwrap(),
            Some("[\"a/\", \"b/\"]".into())
        );
        let global = GlobalConfig::from_toml_str(&updated).unwrap();
        assert_eq!(global.index.exclude, ["a/", "b/"]);
    }
}
