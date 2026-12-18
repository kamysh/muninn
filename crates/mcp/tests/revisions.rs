//! Real stdio frames, isolated from the user's config and database.
use serde_json::{json, Value};
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

const MODERN: &str = "2026-07-28";
const OLD: [&str; 4] = ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25"];

fn exchange(frames: Vec<Value>) -> Vec<Value> {
    let home = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
    let config = home.join(".config/muninn");
    fs::create_dir_all(&config).unwrap();
    fs::write(
        config.join("config.toml"),
        r#"
[database]
host="127.0.0.1"
port=1
dbname="unused"
user="unused"
[embeddings]
backend="local"
batch_size=16
[watcher]
debounce_ms=300
[mcp.logging]
enabled=false
"#,
    )
    .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_muninn-mcp"))
        .env("HOME", &home)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    for f in frames {
        if f.is_null() {
            writeln!(input, "{{").unwrap();
        } else {
            writeln!(input, "{f}").unwrap();
        }
    }
    drop(input);
    let output = child.wait_with_output().unwrap();
    fs::remove_dir_all(home).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect()
}

fn request(id: i32, method: &str, params: Value) -> Value {
    json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})
}
fn init(v: &str) -> Value {
    request(
        1,
        "initialize",
        json!({"protocolVersion":v,"capabilities":{},"clientInfo":{"name":"test","version":"1"}}),
    )
}
fn tagged(id: i32, method: &str, mut p: Value) -> Value {
    p["_meta"] = json!({"io.modelcontextprotocol/protocolVersion":MODERN,"io.modelcontextprotocol/clientCapabilities":{}});
    request(id, method, p)
}
fn get(rows: &[Value], id: i32) -> &Value {
    rows.iter().find(|r| r["id"] == id).unwrap()
}

#[test]
fn legacy_handshakes_and_batches() {
    for version in OLD {
        let rows = exchange(vec![
            init(version),
            request(2, "tools/list", json!({})),
            request(3, "ping", json!({})),
            json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            request(4, "tools/list", json!({})),
            request(
                5,
                "tools/call",
                json!({"name":"search_fulltext","arguments":{"query":false}}),
            ),
            json!([request(6,"ping",json!({})),{"jsonrpc":"2.0","method":"notifications/ignored"}]),
            request(
                7,
                "tools/call",
                json!({"name":"search_fulltext","arguments":{"query":"offline"}}),
            ),
            request(8, "initialize", init(version)["params"].clone()),
        ]);
        assert_eq!(rows.len(), 8);
        assert_eq!(get(&rows, 1)["result"]["protocolVersion"], version);
        assert_eq!(get(&rows, 2)["error"]["code"], -32600);
        assert_eq!(get(&rows, 3)["result"], json!({}));
        let page = &get(&rows, 4)["result"];
        assert_eq!(page["tools"].as_array().unwrap().len(), 24);
        assert!(page.get("resultType").is_none());
        if version == "2025-11-25" {
            assert_eq!(get(&rows, 5)["result"]["isError"], true);
        } else {
            assert_eq!(get(&rows, 5)["error"]["code"], -32602);
        }
        if version == "2025-03-26" {
            assert!(rows
                .iter()
                .any(|v| v == &json!([{"jsonrpc":"2.0","id":6,"result":{}}])));
        } else {
            assert!(rows
                .iter()
                .any(|v| v["id"].is_null() && v["error"]["code"] == -32600));
        }
        assert_eq!(get(&rows, 7)["error"]["code"], -32603);
        assert_eq!(get(&rows, 8)["error"]["code"], -32600);
    }
}

#[test]
fn modern_request_is_self_contained() {
    let rows = exchange(vec![
        tagged(1, "tools/list", json!({})),
        tagged(2, "server/discover", json!({})),
        request(3, "tools/list", json!({})),
        tagged(
            4,
            "tools/call",
            json!({"name":"search_fulltext","arguments":{"query":1}}),
        ),
        tagged(5, "tools/call", json!({"name":"absent"})),
        request(
            6,
            "server/discover",
            json!({"_meta":{"io.modelcontextprotocol/protocolVersion":"future"}}),
        ),
        tagged(7, "ping", json!({})),
        tagged(
            8,
            "tools/call",
            json!({"name":"record_knowledge","arguments":false}),
        ),
        tagged(
            9,
            "tools/call",
            json!({"name":"search_fulltext","arguments":{"query":"offline"}}),
        ),
        request(
            10,
            "tools/list",
            json!({"_meta":{"io.modelcontextprotocol/protocolVersion":MODERN}}),
        ),
    ]);
    assert_eq!(rows.len(), 10);
    for id in [1, 2] {
        let page = &get(&rows, id)["result"];
        assert_eq!(page["resultType"], "complete");
        assert_eq!(page["ttlMs"], 0);
        assert_eq!(page["cacheScope"], "private");
    }
    let d = &get(&rows, 2)["result"];
    assert_eq!(
        d["supportedVersions"],
        json!([MODERN, OLD[3], OLD[2], OLD[1], OLD[0]])
    );
    assert_eq!(d["capabilities"], json!({"tools":{}}));
    for id in [3, 5, 8, 10] {
        assert_eq!(get(&rows, id)["error"]["code"], -32602);
    }
    assert_eq!(get(&rows, 4)["result"]["isError"], true);
    assert_eq!(get(&rows, 4)["result"]["resultType"], "complete");
    assert_eq!(get(&rows, 6)["error"]["code"], -32022);
    assert_eq!(
        get(&rows, 6)["error"]["data"]["supported"],
        d["supportedVersions"]
    );
    assert_eq!(get(&rows, 7)["error"]["code"], -32601);
    assert_eq!(get(&rows, 9)["error"]["code"], -32603);
}

#[test]
fn framing_and_direct_compatibility() {
    let rows = exchange(vec![
        Value::Null,
        json!({"jsonrpc":"2.0","method":"tools/call","params":{"name":"delete_knowledge"}}),
        json!({"jsonrpc":"2.0","method":"tools/list","id":"string"}),
        request(
            2,
            "tools/call",
            json!({"name":"search_fulltext","arguments":{"query":"offline"}}),
        ),
        init("future"),
    ]);
    assert_eq!(rows.len(), 5);
    for code in [-32700, -32600] {
        assert!(rows.iter().any(|r| r["error"]["code"] == code));
    }
    assert!(rows
        .iter()
        .any(|r| r["id"] == "string" && r["result"]["tools"].is_array()));
    assert_eq!(get(&rows, 2)["error"]["code"], -32603);
    assert_eq!(get(&rows, 1)["result"]["protocolVersion"], OLD[3]);
}

#[test]
fn invalid_probes_do_not_bind_a_revision_or_open_the_gate() {
    let rows = exchange(vec![
        request(
            11,
            "initialize",
            json!({"protocolVersion":5,"capabilities":{},"clientInfo":{"name":"test","version":"1"}}),
        ),
        request(
            12,
            "server/discover",
            json!({"_meta":{"io.modelcontextprotocol/protocolVersion":MODERN,
            "io.modelcontextprotocol/clientCapabilities":[]}}),
        ),
        init(OLD[2]),
        tagged(13, "server/discover", json!({})),
        request(14, "tools/list", json!({})),
        json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
        request(15, "tools/list", json!({})),
        request(16, "tools/list", json!({"cursor":"missing"})),
        request(17, "not/a/method", json!({})),
        json!({"jsonrpc":"2.0","id":false,"method":"tools/call","params":{"name":"forget_repository","arguments":{"repo":"/unused"}}}),
    ]);
    assert_eq!(rows.len(), 9);
    for id in [11, 12, 16] {
        assert_eq!(get(&rows, id)["error"]["code"], -32602);
    }
    assert_eq!(get(&rows, 1)["result"]["protocolVersion"], OLD[2]);
    assert_eq!(get(&rows, 13)["result"]["resultType"], "complete");
    assert_eq!(get(&rows, 14)["error"]["code"], -32600);
    assert!(get(&rows, 15)["result"]["tools"].is_array());
    assert!(get(&rows, 15)["result"].get("resultType").is_none());
    assert_eq!(get(&rows, 17)["error"]["code"], -32601);
    assert!(rows
        .iter()
        .any(|r| r["id"].is_null() && r["error"]["code"] == -32600));
}
