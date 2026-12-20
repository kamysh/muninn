use std::{fs, process::Command};

const CONFIG: &str = r#"
[database]
host = "127.0.0.1"
port = 1
dbname = "fixture"
user = "test"
[embeddings]
backend = "local"
batch_size = 32
api_key = "secret-canary"
[watcher]
debounce_ms = 100
"#;

fn check(input: &str, args: &[&str], success: bool) -> String {
    let home = tempfile::tempdir().unwrap();
    let dir = home.path().join(".config/muninn");
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("config.toml");
    fs::write(&file, input).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_muninn"))
        .env("HOME", home.path())
        .env("PGPASSWORD", "secret-environment")
        .env("HF_HUB_CACHE", "/cache/fixture")
        .args(["config", "check"])
        .args(args)
        .output()
        .unwrap();
    assert_eq!(fs::read_to_string(file).unwrap(), input);
    assert_eq!(fs::read_dir(dir).unwrap().count(), 1);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(!stdout.contains("secret-") && !stderr.contains("secret-"));
    assert_eq!(output.status.success(), success, "{stderr}");
    if success {
        stdout
    } else {
        assert!(stdout.is_empty());
        assert!(!stderr.is_empty());
        stderr
    }
}

#[test]
fn offline_report_explains_every_global_field() {
    let report = check(CONFIG, &[], true);
    for line in [
        "database.max_connections = 10  [built-in default]",
        "database.password = <redacted>  [PGPASSWORD]",
        "database.ssl_mode = \"prefer\"  [built-in default]",
        "embeddings.cache_dir = \"/cache/fixture\"  [HF_HUB_CACHE]",
        "embeddings.model = \"minishlab/potion-base-32M\"  [fixed local model]",
        "index.limits.selected_bytes = 10485760",
        "index.limits.structural_bytes = 1048576",
        "mcp.logging.retention_days = 7",
        "mcp.logging.prune_interval_hours = 24",
        "mcp.record_usage = true",
        "index.exclude = [\".git/\"",
    ] {
        assert!(report.contains(line), "{line}");
    }
    for (section,fields) in [
        ("database","host port dbname user password pgpassfile dsn_override ssl_mode ssl_root_cert ssl_client_cert ssl_client_key max_connections connect_timeout application_name"),
        ("embeddings","backend model api_key cache_dir batch_size"),
        ("watcher","debounce_ms"),("index","exclude vendor limits.selected_bytes limits.structural_bytes"),
        ("mcp","record_usage logging.enabled logging.dir logging.retention_days logging.prune_interval_hours")
    ] {
        for field in fields.split_whitespace() {
            let prefix = format!("{section}.{field} = ");
            let mut lines = report.lines().skip_while(|line| !line.starts_with(&prefix));
            assert!(lines.next().is_some_and(|line|line.ends_with(']')),"{prefix}");
            assert!(lines.next().is_some_and(|line|line.starts_with("    ") && !line.trim().is_empty()),"{prefix}");
        }
    }
}

#[test]
fn explicit_settings_keep_their_origin_even_when_equal_to_defaults() {
    let raw = CONFIG.replace("port = 1", "port = 1\nmax_connections = 10\npassword = 'secret-password'\ndsn_override = 'secret-dsn'")
        .replace("backend = \"local\"", "backend = 'voyage'\nmodel = 'voyage-code-3'");
    let report = check(
        &format!("{raw}\n[mcp.logging]\nenabled = false\n[index]\nexclude = ['!keep.rs']"),
        &["--global"],
        true,
    );
    for entry in [
        "database.max_connections = 10  [config.toml]",
        "database.password = <redacted>  [config.toml]",
        "embeddings.api_key = <redacted, unverified>",
        "mcp.logging.enabled = false  [config.toml]",
        "index.exclude = [\"!keep.rs\"]  [config.toml]",
    ] {
        assert!(report.contains(entry), "{entry}");
    }
}

#[test]
fn invalid_settings_fail_without_echoing_input() {
    for invalid in [
        "max_connections = 0",
        "max_connections = 'secret-wrong-type'",
        "ssl_client_key = 'secret-key'",
        "unknown_key = 'secret-unknown'",
        "password = 'secret-unterminated",
    ] {
        check(
            &CONFIG.replace("port = 1", &format!("port = 1\n{invalid}")),
            &[],
            false,
        );
    }
    check(
        &format!("{CONFIG}\n[index.limits]\nselected_bytes=1\nstructural_bytes=2"),
        &[],
        false,
    );
    check(CONFIG, &["--global", "."], false);
}
