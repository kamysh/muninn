use crate::store::graph_name;
use crate::types::{StructuralEdge, StructuralMatch, StructuralRelation, Symbol, SymbolKind};
use anyhow::{Context, Result};
use tokio_postgres::Client;
use uuid::Uuid;

// ─── Per-statement graph-write timeout (Tier 2 safety net) ───────────────────
//
// Each AGE Cypher write uses PREPARE/EXECUTE/DEALLOCATE via simple_query
// (plain-text protocol). The Cypher query string is a SQL literal in the
// PREPARE statement; user data (file paths, symbol names) goes into the EXECUTE
// call as a typed agtype parameter ($1). This enforces the query/data boundary
// at the protocol level — the Cypher query structure can never be altered by
// user input.
//
// Each write is bracketed by SET/RESET statement_timeout so that any single AGE
// operation that gets pathologically slow aborts after GRAPH_STATEMENT_TIMEOUT_SECS.
// On timeout the helper logs a structured warning and returns Ok(()) — the file's
// chunks remain indexed (full-text + semantic search work); only the symbol-graph
// portion for that op is partial or missing.
// Spec: Muninn.Storage (IsolatedGraph + timeout addendum).
const GRAPH_STATEMENT_TIMEOUT_SECS: u64 = 60;

fn is_statement_timeout(err: &tokio_postgres::Error) -> bool {
    // SQLSTATE 57014 = query_canceled (covers statement_timeout and lock_timeout)
    err.code() == Some(&tokio_postgres::error::SqlState::QUERY_CANCELED)
}

/// Run PREPARE / EXECUTE / DEALLOCATE for a Cypher write that takes one
/// agtype parameter, using simple_query (plain-text protocol).
/// `stmt_name` must be unique per call (use a UUID-derived name).
/// `prepare_sql` is the full PREPARE statement.
/// `agtype_json` is the raw JSON object (user data); sql_esc is applied here.
async fn age_execute(
    client: &Client,
    stmt_name: &str,
    prepare_sql: &str,
    agtype_json: &str,
) -> Result<()> {
    client.simple_query(prepare_sql).await?;
    let exec = format!("EXECUTE {}('{}')", stmt_name, sql_esc(agtype_json));
    let result = client.simple_query(&exec).await;
    let _ = client
        .simple_query(&format!("DEALLOCATE {}", stmt_name))
        .await;
    result?;
    Ok(())
}

/// Escape an agtype JSON literal for embedding inside a SQL string literal.
/// Single-quote doubling only — the JSON layer is handled by serde_json serialization.
fn sql_esc(s: &str) -> String {
    s.replace('\'', "''")
}

async fn exec_cypher_write_with_timeout(
    client: &Client,
    gname: &str,
    stmt_name: &str,
    prepare_sql: &str,
    agtype_json: &str,
    op: &'static str,
    context: &str,
) -> Result<()> {
    client
        .execute(
            &format!("SET statement_timeout = '{GRAPH_STATEMENT_TIMEOUT_SECS}s'"),
            &[],
        )
        .await?;
    let result = age_execute(client, stmt_name, prepare_sql, agtype_json).await;
    let _ = client.execute("SET statement_timeout = 0", &[]).await;
    match result {
        Ok(_) => Ok(()),
        Err(e) => {
            // Check if the underlying cause is a statement timeout.
            let is_timeout = e
                .downcast_ref::<tokio_postgres::Error>()
                .map(is_statement_timeout)
                .unwrap_or(false);
            if is_timeout {
                tracing::warn!(
                    op = op,
                    context = context,
                    graph = gname,
                    timeout_secs = GRAPH_STATEMENT_TIMEOUT_SECS,
                    "graph write timed out — chunks remain indexed; symbol graph for this op is partial or missing."
                );
                Ok(())
            } else {
                Err(e)
            }
        }
    }
}

/// Drop a checkout-owned graph through AGE. Caller may own a publication transaction.
pub async fn drop_graph(client: &Client, id: Uuid) -> Result<()> {
    let name = graph_name(id);
    if client
        .query_one(
            "SELECT EXISTS(SELECT 1 FROM ag_catalog.ag_graph WHERE name=$1)",
            &[&name],
        )
        .await?
        .get::<_, bool>(0)
    {
        client
            .batch_execute(&format!("SELECT ag_catalog.drop_graph('{name}', true)"))
            .await?;
    }
    Ok(())
}

/// Input for one symbol node in a batch upsert.
pub struct SymbolNodeInput {
    pub chunk_id: Uuid,
    pub name: String,
    pub kind: SymbolKind,
    pub file_path: String,
    pub start_line: u32,
    pub end_line: u32,
}

fn kind_label(kind: &SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Function => "Function",
        SymbolKind::Class => "Class",
        SymbolKind::Module => "Module",
        SymbolKind::Import => "Import",
    }
}

fn relation_label(rel: &StructuralRelation) -> &'static str {
    match rel {
        StructuralRelation::Calls => "CALLS",
        StructuralRelation::Imports => "IMPORTS",
        StructuralRelation::Defines => "DEFINES",
        StructuralRelation::InheritsFrom => "INHERITS_FROM",
    }
}

/// Batch-upsert symbol nodes into the per-repo AGE graph using one
/// PREPARE/EXECUTE per distinct node label (≤4 round-trips total).
pub async fn upsert_symbol_nodes(
    client: &Client,
    repo_id: Uuid,
    nodes: &[SymbolNodeInput],
) -> Result<()> {
    if nodes.is_empty() {
        return Ok(());
    }
    let gname = graph_name(repo_id);

    let mut by_label: std::collections::HashMap<&'static str, Vec<serde_json::Value>> =
        std::collections::HashMap::new();
    for n in nodes {
        by_label
            .entry(kind_label(&n.kind))
            .or_default()
            .push(serde_json::json!({
                "chunk_id": n.chunk_id.to_string(),
                "name": n.name,
                "file_path": n.file_path,
                "start_line": n.start_line,
                "end_line": n.end_line,
            }));
    }

    for (label, rows) in by_label {
        let params = serde_json::json!({ "rows": rows });
        let agtype_json = params.to_string();
        let stmt = format!(
            "muninn_upsert_{}_{}",
            label.to_lowercase(),
            Uuid::new_v4().simple()
        );
        // label and relation_label are &'static str from closed match arms — never user input.
        let cypher = format!(
            r#"UNWIND $rows AS r
               MERGE (n:{label} {{chunk_id: r.chunk_id}})
               SET n.name = r.name,
                   n.kind = '{label}',
                   n.file_path = r.file_path,
                   n.start_line = r.start_line,
                   n.end_line = r.end_line"#,
        );
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{gname}', $$ {cypher} $$, $1) AS (v ag_catalog.agtype)"
        );
        exec_cypher_write_with_timeout(
            client,
            &gname,
            &stmt,
            &prepare,
            &agtype_json,
            "upsert_symbol_nodes",
            label,
        )
        .await?;
    }
    Ok(())
}

/// Batch-upsert directed edges into the per-repo graph using one
/// PREPARE/EXECUTE per distinct relation type (≤4 round-trips).
pub async fn upsert_edges(client: &Client, repo_id: Uuid, edges: &[StructuralEdge]) -> Result<()> {
    if edges.is_empty() {
        return Ok(());
    }
    let gname = graph_name(repo_id);

    let mut by_rel: std::collections::HashMap<&'static str, Vec<serde_json::Value>> =
        std::collections::HashMap::new();
    for e in edges {
        by_rel
            .entry(relation_label(&e.relation))
            .or_default()
            .push(serde_json::json!({
                "from": e.from.to_string(),
                "to": e.to.to_string(),
            }));
    }

    for (rel, rows) in by_rel {
        let params = serde_json::json!({ "rows": rows });
        let agtype_json = params.to_string();
        let stmt = format!(
            "muninn_upsert_edge_{}_{}",
            rel.to_lowercase(),
            Uuid::new_v4().simple()
        );
        let cypher = format!(
            r#"UNWIND $rows AS r
               MATCH (a {{chunk_id: r.from}}), (b {{chunk_id: r.to}})
               MERGE (a)-[:{rel}]->(b)"#,
        );
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{gname}', $$ {cypher} $$, $1) AS (v ag_catalog.agtype)"
        );
        exec_cypher_write_with_timeout(
            client,
            &gname,
            &stmt,
            &prepare,
            &agtype_json,
            "upsert_edges",
            rel,
        )
        .await?;
    }
    Ok(())
}

/// Delete all symbol nodes (and their incident edges) for a file from the
/// per-repo graph.
pub async fn delete_file_symbols(client: &Client, repo_id: Uuid, file_path: &str) -> Result<()> {
    let gname = graph_name(repo_id);
    let params = serde_json::json!({ "sym_file_path": file_path });
    let agtype_json = params.to_string();
    let stmt = format!("muninn_del_file_{}", Uuid::new_v4().simple());
    let prepare = format!(
        "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{gname}', \
         $$ MATCH (n {{file_path: $sym_file_path}}) DETACH DELETE n $$, \
         $1) AS (v ag_catalog.agtype)"
    );
    exec_cypher_write_with_timeout(
        client,
        &gname,
        &stmt,
        &prepare,
        &agtype_json,
        "delete_file_symbols",
        file_path,
    )
    .await?;
    Ok(())
}

/// Query symbols related to a given symbol name by relation type and direction.
pub async fn query_related(
    client: &mut Client,
    repo_id: Uuid,
    symbol_name: &str,
    relation: StructuralRelation,
    incoming: bool,
) -> Result<Vec<Symbol>> {
    Ok(
        query_relationships(client, repo_id, symbol_name, relation, incoming)
            .await?
            .iter()
            .map(|edge| edge.related(incoming).clone())
            .collect(),
    )
}

pub async fn query_relationships(
    client: &mut Client,
    repo_id: Uuid,
    symbol_name: &str,
    relation: StructuralRelation,
    incoming: bool,
) -> Result<Vec<StructuralMatch>> {
    if let Some(target) = crate::worktrees::base_target(client, repo_id).await? {
        return crate::worktrees::query_relationships(
            client,
            &target,
            symbol_name,
            relation,
            incoming,
        )
        .await;
    }
    let guard = crate::maintenance::read(client, repo_id).await?;
    let hidden = crate::maintenance::legacy_hidden_paths(&guard, repo_id).await?;
    query_relationships_unlocked(
        guard.client(),
        repo_id,
        symbol_name,
        relation,
        incoming,
        &hidden,
    )
    .await
}

pub async fn query_definitions(
    client: &mut Client,
    repo_id: Uuid,
    name: &str,
) -> Result<Vec<Symbol>> {
    if let Some(target) = crate::worktrees::base_target(client, repo_id).await? {
        return Ok(
            crate::worktrees::query_definitions_report(client, &target, name)
                .await?
                .0,
        );
    }
    let guard = crate::maintenance::read(client, repo_id).await?;
    let hidden = crate::maintenance::legacy_hidden_paths(&guard, repo_id).await?;
    query_definitions_unlocked(guard.client(), repo_id, name, &hidden).await
}

pub(crate) async fn query_definitions_unlocked(
    client: &Client,
    repo_id: Uuid,
    name: &str,
    hidden: &std::collections::BTreeSet<String>,
) -> Result<Vec<Symbol>> {
    let rows = structural_rows(
        client,
        repo_id,
        name,
        "MATCH (n {name: $sym_name}) RETURN {chunk_id: n.chunk_id, name: n.name,
         file_path: n.file_path, kind: n.kind, range: {start: n.start_line, end: n.end_line}}",
    )
    .await?;
    let mut symbols: Vec<Symbol> = decode_structural_rows(rows)?;
    symbols.retain(|symbol| !hidden.contains(&symbol.file_path));
    sort_definitions(&mut symbols);
    Ok(symbols)
}

pub(crate) fn sort_definitions(symbols: &mut [Symbol]) {
    symbols.sort_by(|a, b| {
        (&a.file_path, a.range.start, a.range.end, a.chunk_id).cmp(&(
            &b.file_path,
            b.range.start,
            b.range.end,
            b.chunk_id,
        ))
    });
}

pub(crate) async fn query_relationships_unlocked(
    client: &Client,
    repo_id: Uuid,
    symbol_name: &str,
    relation: StructuralRelation,
    incoming: bool,
    hidden: &std::collections::BTreeSet<String>,
) -> Result<Vec<StructuralMatch>> {
    let edge_type = match relation {
        StructuralRelation::Calls => "CALLS",
        StructuralRelation::Imports => "IMPORTS",
        StructuralRelation::Defines => "DEFINES",
        StructuralRelation::InheritsFrom => "INHERITS_FROM",
    };

    // edge_type is a &'static str from a closed match — never user input.
    let pattern = if incoming {
        format!("(a)-[:{edge_type}]->(b {{name: $sym_name}})")
    } else {
        format!("(a {{name: $sym_name}})-[:{edge_type}]->(b)")
    };
    let cypher = format!(
        "MATCH {pattern}
         RETURN {{source: {{chunk_id: a.chunk_id, name: a.name, file_path: a.file_path,
                           kind: a.kind, range: {{start: a.start_line, end: a.end_line}}}},
                  target: {{chunk_id: b.chunk_id, name: b.name, file_path: b.file_path,
                           kind: b.kind, range: {{start: b.start_line, end: b.end_line}}}}}}"
    );

    #[derive(serde::Deserialize)]
    struct Endpoints {
        source: Symbol,
        target: Symbol,
    }
    let rows = structural_rows(client, repo_id, symbol_name, &cypher).await?;
    let mut edges = Vec::new();
    for Endpoints { source, target } in decode_structural_rows(rows)? {
        if !hidden.contains(&source.file_path) && !hidden.contains(&target.file_path) {
            edges.push(StructuralMatch {
                source,
                target,
                relation: relation.clone(),
            });
        }
    }
    sort_relationships(&mut edges, incoming);
    Ok(edges)
}

async fn structural_rows(
    client: &Client,
    repo_id: Uuid,
    name: &str,
    cypher: &str,
) -> Result<Vec<tokio_postgres::SimpleQueryMessage>> {
    let gname = graph_name(repo_id);
    let agtype_json = serde_json::json!({"sym_name": name}).to_string();
    let stmt = format!("muninn_qrel_{}", Uuid::new_v4().simple());
    let prepare = format!(
        "PREPARE {stmt}(agtype) AS SELECT r::text \
         FROM ag_catalog.cypher('{gname}', $$ {cypher} $$, $1) AS (r ag_catalog.agtype)"
    );

    client.simple_query(&prepare).await?;
    let exec = format!("EXECUTE {}('{}')", stmt, sql_esc(&agtype_json));
    let msgs = client.simple_query(&exec).await;
    let _ = client.simple_query(&format!("DEALLOCATE {}", stmt)).await;
    Ok(msgs?)
}

fn decode_structural_rows<T: serde::de::DeserializeOwned>(
    rows: Vec<tokio_postgres::SimpleQueryMessage>,
) -> Result<Vec<T>> {
    rows.into_iter()
        .filter_map(|msg| match msg {
            tokio_postgres::SimpleQueryMessage::Row(row) => Some(
                row.get(0)
                    .context("missing structural search result")
                    .and_then(|json| {
                        serde_json::from_str(json).context("decode structural search result")
                    }),
            ),
            _ => None,
        })
        .collect()
}

pub(crate) fn sort_relationships(edges: &mut [StructuralMatch], incoming: bool) {
    edges.sort_by(|a, b| {
        let left = a.related(incoming);
        let right = b.related(incoming);
        (
            &left.file_path,
            left.range.start,
            a.source.chunk_id,
            a.target.chunk_id,
        )
            .cmp(&(
                &right.file_path,
                right.range.start,
                b.source.chunk_id,
                b.target.chunk_id,
            ))
    });
}

/// All symbol names currently in the repo's graph, mapped to their chunk_id.
/// This is repo-wide (every file already indexed), unlike the per-file
/// `name_to_chunk` map `index_file` builds from a single file's own symbols —
/// used to resolve cross-file CALLS edges. See
/// `pipeline::backfill_structural_edges`.
pub async fn all_symbol_chunk_ids(
    client: &Client,
    repo_id: Uuid,
) -> Result<std::collections::HashMap<String, Uuid>> {
    let gname = graph_name(repo_id);
    let query = format!(
        "SELECT r::text FROM ag_catalog.cypher('{gname}', \
         $$ MATCH (n) RETURN {{name: n.name, chunk_id: n.chunk_id}} $$) AS (r ag_catalog.agtype)"
    );
    let msgs = client.simple_query(&query).await?;

    let mut map = std::collections::HashMap::new();
    for msg in msgs {
        if let tokio_postgres::SimpleQueryMessage::Row(row) = msg {
            let raw = row.get(0).unwrap_or_default();
            let val: serde_json::Value =
                serde_json::from_str(raw).unwrap_or(serde_json::Value::Null);
            let name = val
                .get("name")
                .and_then(|v| v.as_str())
                .map(|s| s.trim_matches('"').to_string());
            let chunk_id = val
                .get("chunk_id")
                .and_then(|v| v.as_str())
                .and_then(|s| s.trim_matches('"').parse::<Uuid>().ok());
            if let (Some(name), Some(chunk_id)) = (name, chunk_id) {
                map.entry(name).or_insert(chunk_id);
            }
        }
    }
    Ok(map)
}

/// Symbol names to chunk_id, scoped to one file. Unlike `all_symbol_chunk_ids`
/// (repo-wide, ambiguous whenever two files define a same-named symbol — e.g.
/// every crate's own `main`), this is used to resolve a CALLS edge's *caller*
/// side unambiguously: the caller is always defined in the file currently
/// being processed. See `pipeline::backfill_structural_edges`.
pub async fn symbol_chunk_ids_for_file(
    client: &Client,
    repo_id: Uuid,
    file_path: &str,
) -> Result<std::collections::HashMap<String, Uuid>> {
    let gname = graph_name(repo_id);
    let params = serde_json::json!({ "sym_file_path": file_path });
    let agtype_json = params.to_string();
    let stmt = format!("muninn_filenames_{}", Uuid::new_v4().simple());
    let prepare = format!(
        "PREPARE {stmt}(agtype) AS SELECT r::text FROM ag_catalog.cypher('{gname}', \
         $$ MATCH (n {{file_path: $sym_file_path}}) RETURN {{name: n.name, chunk_id: n.chunk_id}} $$, \
         $1) AS (r ag_catalog.agtype)"
    );

    client.simple_query(&prepare).await?;
    let exec = format!("EXECUTE {}('{}')", stmt, sql_esc(&agtype_json));
    let msgs = client.simple_query(&exec).await;
    let _ = client.simple_query(&format!("DEALLOCATE {}", stmt)).await;
    let msgs = msgs?;

    let mut map = std::collections::HashMap::new();
    for msg in msgs {
        if let tokio_postgres::SimpleQueryMessage::Row(row) = msg {
            let raw = row.get(0).unwrap_or_default();
            let val: serde_json::Value =
                serde_json::from_str(raw).unwrap_or(serde_json::Value::Null);
            let name = val
                .get("name")
                .and_then(|v| v.as_str())
                .map(|s| s.trim_matches('"').to_string());
            let chunk_id = val
                .get("chunk_id")
                .and_then(|v| v.as_str())
                .and_then(|s| s.trim_matches('"').parse::<Uuid>().ok());
            if let (Some(name), Some(chunk_id)) = (name, chunk_id) {
                map.entry(name).or_insert(chunk_id);
            }
        }
    }
    Ok(map)
}

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use super::*;

    #[test]
    fn structural_order_keeps_distinct_matches_at_one_location() {
        let symbol = |path: &str, start, id| Symbol {
            name: "same_name".into(),
            kind: SymbolKind::Function,
            file_path: path.into(),
            range: crate::types::LineRange { start, end: start },
            chunk_id: Uuid::from_u128(id),
        };
        let candidate = |source, path, start, target| StructuralMatch {
            source: symbol("origin.rs", 1, source),
            target: symbol(path, start, target),
            relation: StructuralRelation::Calls,
        };
        let mut edges = vec![
            candidate(3, "b.rs", 1, 7),
            candidate(2, "a.rs", 1, 8),
            candidate(1, "a.rs", 1, 8),
            candidate(1, "a.rs", 2, 9),
        ];
        sort_relationships(&mut edges, false);
        assert_eq!(
            edges
                .iter()
                .map(|edge| (
                    edge.source.chunk_id.as_u128(),
                    edge.target.chunk_id.as_u128()
                ))
                .collect::<Vec<_>>(),
            [(1, 8), (2, 8), (1, 9), (3, 7)]
        );
    }

    #[tokio::test]
    #[ignore = "requires the guarded disposable PostgreSQL harness"]
    async fn test_graph_setup_reports_failure() -> Result<()> {
        let mut client = crate::test_support::connect().await?;
        let id = Uuid::new_v4();
        let g = graph_name(id);
        client
            .batch_execute(&format!("SELECT ag_catalog.create_graph('{g}')"))
            .await?;
        // An ordinary relation occupying a required label name is an error,
        // not evidence that the AGE label already exists.
        client
            .batch_execute(&format!("CREATE TABLE {g}.\"CALLS\" (unrelated integer)"))
            .await?;
        let tx = client.transaction().await?;
        assert!(crate::store::ensure_graph(tx.client(), id).await.is_err());
        tx.rollback().await?;
        let labels: i64 = client.query_one(
            "SELECT count(*) FROM ag_catalog.ag_label l JOIN ag_catalog.ag_graph g ON g.graphid=l.graph WHERE g.name=$1",
            &[&g],
        ).await?.get(0);
        assert_eq!(
            labels, 2,
            "failed setup must roll back newly created labels"
        );
        client
            .batch_execute(&format!("DROP TABLE {g}.\"CALLS\""))
            .await?;
        crate::store::ensure_graph(&client, id).await?;
        crate::store::ensure_graph(&client, id).await?;
        let labels: i64 = client.query_one(
            "SELECT count(*) FROM ag_catalog.ag_label l JOIN ag_catalog.ag_graph g ON g.graphid=l.graph WHERE g.name=$1",
            &[&g],
        ).await?.get(0);
        assert_eq!(labels, 10);
        drop_graph(&client, id).await?;
        Ok(())
    }

    #[tokio::test]
    #[ignore = "requires the guarded disposable PostgreSQL harness"]
    async fn test_write_via_execute() {
        let client = crate::test_support::connect().await.expect("disposable DB");
        let graph_id = Uuid::new_v4();
        let gname = graph_name(graph_id);
        client
            .simple_query(&format!("SELECT ag_catalog.create_graph('{gname}')"))
            .await
            .expect("create test graph");
        let params = serde_json::json!({"rows": [{"chunk_id": "write-test-uuid", "name": "write_test", "file_path": "/test.rs", "start_line": 1, "end_line": 5}]});
        let agtype_json = params.to_string();
        let stmt = format!("test_write_{}", Uuid::new_v4().simple());
        let prepare = format!(
            "PREPARE {stmt}(agtype) AS SELECT * FROM ag_catalog.cypher('{gname}', \
             $$ UNWIND $rows AS r MERGE (n:Function {{chunk_id: r.chunk_id}}) \
             SET n.name = r.name, n.kind = 'Function', n.file_path = r.file_path, \
             n.start_line = r.start_line, n.end_line = r.end_line $$, \
             $1) AS (v ag_catalog.agtype)"
        );
        age_execute(&client, &stmt, &prepare, &agtype_json)
            .await
            .expect("MERGE via PREPARE/EXECUTE should succeed");

        let read_params = serde_json::json!({"chunk_id": "write-test-uuid"});
        let read_stmt = format!("test_read_{}", Uuid::new_v4().simple());
        let read_prepare = format!(
            "PREPARE {read_stmt}(agtype) AS SELECT r.v::text \
             FROM ag_catalog.cypher('{gname}', \
             $$ MATCH (n {{chunk_id: $chunk_id}}) RETURN {{name: n.name, kind: n.kind}} $$, \
             $1) AS r(v ag_catalog.agtype)"
        );
        client
            .simple_query(&read_prepare)
            .await
            .expect("prepare read");
        let exec = format!(
            "EXECUTE {}('{}')",
            read_stmt,
            sql_esc(&read_params.to_string())
        );
        let msgs = client.simple_query(&exec).await.expect("execute read");
        let _ = client
            .simple_query(&format!("DEALLOCATE {read_stmt}"))
            .await;

        let rows: Vec<_> = msgs
            .iter()
            .filter_map(|m| {
                if let tokio_postgres::SimpleQueryMessage::Row(r) = m {
                    Some(r)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(rows.len(), 1, "node should have been written");
        let raw = rows[0].get(0).unwrap();
        let map: serde_json::Value = serde_json::from_str(raw).unwrap();
        assert_eq!(
            map.get("name").and_then(|v| v.as_str()).unwrap_or(""),
            "write_test"
        );
        drop_graph(&client, graph_id)
            .await
            .expect("drop test graph");
    }
}
