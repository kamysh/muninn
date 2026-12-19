//! The stdio state transitions in Muninn.McpProtocol run in input order.
//! Tool futures may finish out of order, but never negotiate the wire format.
use serde_json::{json, Value};
use std::collections::HashMap;
use tokio::sync::oneshot;

const CURRENT: &str = "2026-07-28";
const NOVEMBER: &str = "2025-11-25";
const MARCH: &str = "2025-03-26";
pub const VERSIONS: [&str; 5] = [CURRENT, NOVEMBER, "2025-06-18", MARCH, "2024-11-05"];
const VERSION: &str = "io.modelcontextprotocol/protocolVersion";
const CAPS: &str = "io.modelcontextprotocol/clientCapabilities";
const INFO: &str = "io.modelcontextprotocol/clientInfo";

#[derive(Default)]
enum Phase {
    #[default]
    Fresh,
    Tagged,
    Waiting(&'static str),
    Ready(&'static str),
}

#[derive(Clone, Copy, PartialEq)]
pub enum Wire {
    Direct,
    Legacy(&'static str),
    Modern,
}

#[derive(Default)]
pub struct Session {
    phase: Phase,
    pending: HashMap<String, oneshot::Sender<()>>,
}

pub fn error(id: &Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
}

pub fn success(id: &Value, result: Value) -> Value {
    json!({"jsonrpc":"2.0","id":id,"result":result})
}

impl Wire {
    pub fn result(self, id: &Value, mut body: Value, page: bool) -> Value {
        if self == Self::Modern {
            body["resultType"] = json!("complete");
            if page {
                body["ttlMs"] = json!(0);
                body["cacheScope"] = json!("private");
            }
        }
        success(id, body)
    }

    pub fn failure(self, id: &Value, message: &str, argument: bool) -> Value {
        if argument && !matches!(self, Self::Modern | Self::Legacy(NOVEMBER)) {
            return error(id, -32602, message);
        }
        if self == Self::Direct {
            return error(id, -32603, message);
        }
        self.result(
            id,
            json!({"isError":true,"content":[{"type":"text","text":message}]}),
            false,
        )
    }
}

pub enum Action {
    Reply(Value),
    Run(Value, Wire, Option<oneshot::Receiver<()>>),
}

pub struct Frame {
    batch: bool,
    actions: Vec<Action>,
}

impl Frame {
    pub fn needs_database(&self) -> bool {
        self.actions
            .iter()
            .any(|a| matches!(a, Action::Run(_, _, Some(_))))
    }

    pub async fn respond(self, ctx: Option<&super::SearchContext>) -> Option<Value> {
        let mut replies = Vec::new();
        for action in self.actions {
            let response = match action {
                Action::Reply(value) => value,
                Action::Run(request, wire, cancel) => {
                    let task =
                        super::requests::measure_call(super::handle_request(ctx, &request, wire));
                    if let Some(cancel) = cancel {
                        tokio::select! {
                            biased;
                            Ok(()) = cancel => continue,
                            value = task => value,
                        }
                    } else {
                        task.await
                    }
                }
            };
            replies.push(response);
        }
        if self.batch && !replies.is_empty() {
            Some(Value::Array(replies))
        } else {
            replies.pop()
        }
    }
}

fn info(v: &Value) -> bool {
    v["name"].is_string() && v["version"].is_string()
}
fn valid_id(id: &Value) -> bool {
    id.is_string() || id.is_i64() || id.is_u64()
}

impl Session {
    pub fn parse(&mut self, line: &str) -> Frame {
        let single = |reply| Frame {
            batch: false,
            actions: vec![Action::Reply(reply)],
        };
        match serde_json::from_str(line) {
            Err(_) => single(error(&Value::Null, -32700, "Invalid JSON")),
            Ok(Value::Array(items)) => {
                if items.is_empty() || !matches!(self.phase, Phase::Ready(MARCH)) {
                    return single(error(
                        &Value::Null,
                        -32600,
                        "Expected a single request outside an initialized March 2025 batch",
                    ));
                }
                Frame {
                    batch: true,
                    actions: items
                        .into_iter()
                        .filter_map(|r| self.admit(r, true))
                        .collect(),
                }
            }
            Ok(request) => Frame {
                batch: false,
                actions: self.admit(request, false).into_iter().collect(),
            },
        }
    }

    fn admit(&mut self, r: Value, batch: bool) -> Option<Action> {
        use Action::{Reply, Run};
        let id = &r["id"];
        let Some(method) = r["method"].as_str().filter(|_| r["jsonrpc"] == "2.0") else {
            return Some(Reply(error(
                &Value::Null,
                -32600,
                "Expected a JSON-RPC 2.0 request",
            )));
        };
        let empty = json!({});
        let p = r.get("params").unwrap_or(&empty);
        if r.get("id").is_none() && method.starts_with("notifications/") {
            if p.is_object() && p.get("_meta").is_none_or(Value::is_object) {
                match method {
                    "notifications/initialized" => {
                        if let Phase::Waiting(v) = self.phase {
                            self.phase = Phase::Ready(v);
                        }
                    }
                    "notifications/cancelled" if valid_id(&p["requestId"]) => {
                        if let Some(stop) = self.pending.remove(&p["requestId"].to_string()) {
                            let _ = stop.send(());
                        }
                    }
                    _ => (),
                }
            }
            return None;
        }
        if !valid_id(id) {
            return Some(Reply(error(
                &Value::Null,
                -32600,
                "Expected a string or integer request ID",
            )));
        }
        let invalid = |msg| Some(Reply(error(id, -32602, msg)));
        if !p.is_object() || p.get("_meta").is_some_and(|m| !m.is_object()) {
            return invalid("params and _meta must be objects");
        }
        let m = &p["_meta"];
        let wire = if let Some(version) = m.get(VERSION) {
            if !version.is_string() {
                return invalid("Expected a string protocol version");
            }
            if version != CURRENT {
                let mut reply = error(id, -32022, "Unsupported protocol version");
                reply["error"]["data"] = json!({"requested":version,"supported":VERSIONS});
                return Some(Reply(reply));
            }
            if batch || !m[CAPS].is_object() || m.get(INFO).is_some_and(|i| !info(i)) {
                return invalid("Use a single request with clientCapabilities and optional clientInfo containing name and version");
            }
            if matches!(self.phase, Phase::Fresh) {
                self.phase = Phase::Tagged;
            }
            if matches!(method, "initialize" | "ping") {
                return Some(Reply(error(
                    id,
                    -32601,
                    "Method unavailable in this revision",
                )));
            }
            Wire::Modern
        } else {
            if m.get(CAPS).is_some() || m.get(INFO).is_some() || method == "server/discover" {
                return invalid("Supply io.modelcontextprotocol/protocolVersion and io.modelcontextprotocol/clientCapabilities in params._meta");
            }
            match method {
                "initialize" => {
                    let Some(offered) = p["protocolVersion"]
                        .as_str()
                        .filter(|_| p["capabilities"].is_object() && info(&p["clientInfo"]))
                    else {
                        return invalid("Expected protocolVersion, capabilities and clientInfo with name and version");
                    };
                    if matches!(self.phase, Phase::Ready(_) | Phase::Waiting(_)) {
                        return Some(Reply(error(id, -32600, "Already initialized")));
                    }
                    let v = VERSIONS[1..]
                        .iter()
                        .copied()
                        .find(|v| *v == offered)
                        .unwrap_or(NOVEMBER);
                    self.phase = Phase::Waiting(v);
                    Wire::Legacy(v)
                }
                "ping" => Wire::Direct,
                _ => match self.phase {
                    Phase::Fresh => Wire::Direct,
                    Phase::Tagged => return invalid("Supply protocol metadata on each request"),
                    Phase::Waiting(_) => {
                        return Some(Reply(error(
                            id,
                            -32600,
                            "Awaiting notifications/initialized",
                        )))
                    }
                    Phase::Ready(v) => Wire::Legacy(v),
                },
            }
        };
        if method == "tools/list" && p.get("cursor").is_some() {
            return invalid("No more pages. Omit cursor");
        }
        if method != "tools/call" {
            return Some(Run(r, wire, None));
        }
        let Some(name) = p["name"].as_str() else {
            return invalid("Expected a tool name");
        };
        let args = p.get("arguments").unwrap_or(&empty);
        if !args.is_object() {
            return invalid("arguments must be an object");
        }
        let Some(tool) = super::catalog()["tools"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["name"] == name)
        else {
            return invalid("Unknown tool. Use tools/list");
        };
        if let Err(message) = validate(&tool["inputSchema"], args, "arguments") {
            return Some(Reply(wire.failure(id, &message, true)));
        }
        self.pending.retain(|_, tx| !tx.is_closed());
        let key = id.to_string();
        if self.pending.contains_key(&key) {
            return Some(Reply(error(id, -32600, "Tool ID already in flight")));
        }
        let (tx, rx) = oneshot::channel();
        self.pending.insert(key, tx);
        Some(Run(r, wire, Some(rx)))
    }
}

// The schema vocabulary used by Muninn's own tool catalog.
fn validate(schema: &Value, value: &Value, path: &str) -> Result<(), String> {
    let fits = |kind: &Value| match kind.as_str() {
        Some("object") => value.is_object(),
        Some("string") => value.is_string(),
        Some("integer") => value.is_u64() || value.is_i64(),
        Some("boolean") => value.is_boolean(),
        Some("array") => value.is_array(),
        Some("null") => value.is_null(),
        _ => false,
    };
    if let Some(kind) = schema.get("type") {
        let matches = match kind {
            Value::Array(options) => options.iter().any(fits),
            single => fits(single),
        };
        if !matches {
            return Err(format!("{path} must match type {kind}"));
        }
    }
    if schema["enum"]
        .as_array()
        .is_some_and(|options| !options.contains(value))
    {
        return Err(format!("{path} must be one of {}", schema["enum"]));
    }
    if schema["format"] == "uuid"
        && uuid::Uuid::parse_str(value.as_str().unwrap_or_default()).is_err()
    {
        return Err(format!("{path} must be a UUID"));
    }
    if let Some(required) = schema["required"].as_array() {
        for key in required.iter().filter_map(Value::as_str) {
            if value.get(key).is_none() {
                return Err(format!("Missing {path}.{key}"));
            }
        }
    }
    if let Some(fields) = schema["properties"].as_object() {
        for (k, child) in fields {
            if let Some(v) = value.get(k) {
                validate(child, v, &format!("{path}.{k}"))?;
            }
        }
    }
    if let (Some(items), Some(values)) = (schema.get("items"), value.as_array()) {
        for (i, v) in values.iter().enumerate() {
            validate(items, v, &format!("{path}[{i}]"))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn cancellation_is_typed_and_does_not_replace_the_pending_request() {
        let mut session = Session::default();
        let call = |id: Value| {
            json!({"jsonrpc":"2.0","id":id,"method":"tools/call",
            "params":{"name":"search_fulltext","arguments":{"query":"example"}}})
            .to_string()
        };
        let first = session.parse(&call(json!(7)));
        let other = session.parse(&call(json!("7")));
        let duplicate = session.parse(&call(json!(7)));
        assert_eq!(
            duplicate.respond(None).await.unwrap()["error"]["code"],
            -32600
        );
        let cancel =
            json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":7}});
        assert!(session
            .parse(&cancel.to_string())
            .respond(None)
            .await
            .is_none());
        assert!(first.respond(None).await.is_none());
        assert_eq!(other.respond(None).await.unwrap()["id"], "7");
    }

    #[test]
    fn validate_nested_nullable_model_before_execution() {
        let schema = &crate::catalog()["tools"]
            .as_array()
            .unwrap()
            .iter()
            .find(|tool| tool["name"] == "recreate_index")
            .unwrap()["inputSchema"];
        let mut args = json!({"repo":"example","draft":{"expected_family_id":uuid::Uuid::nil(),
            "api_version":1,"expected_revision":2,"backend":"local","model":null}});
        assert!(validate(schema, &args, "arguments").is_ok());
        args["draft"]["model"] = json!("example");
        assert!(validate(schema, &args, "arguments").is_ok());
        args["draft"]["model"] = json!(4);
        assert!(validate(schema, &args, "arguments")
            .unwrap_err()
            .contains("draft.model"));
    }
}
