mod fusion;
use super::{schema, CheckoutCoverage, Target};
use crate::{search::MAX_LIMIT, store::NEEDS_VECTOR, types::*};
use anyhow::{ensure, Result};
use pgvector::Vector;
use std::{collections::BTreeMap, path::PathBuf};
use tokio_postgres::{Client, GenericClient, Row, Transaction};
use uuid::Uuid;

fn common(s: &str, hidden: &str) -> String {
    format!(
        "eligible AS MATERIALIZED (
      SELECT m.version
      FROM {s}.checkout_file_versions m JOIN {s}.checkouts c ON c.id=m.checkout
      WHERE c.id=$1 AND c.registration_state='active' AND c.indexed_at IS NOT NULL
        AND NOT EXISTS (SELECT FROM unnest({hidden}::uuid[]) h(v) WHERE h.v=m.version))"
    )
}

pub(super) async fn hidden_paths(
    tx: &Transaction<'_>,
    target: &Target,
) -> Result<BTreeMap<String, Uuid>> {
    let direct = crate::maintenance::generation(tx, target.family, target.checkout).await?;
    let family = crate::maintenance::generation(tx, target.family, target.family).await?;
    if direct.is_none() && family.is_none() {
        return Ok(BTreeMap::new());
    }
    let s = schema(target.family);
    let manifest = super::manifest(tx, &s, target.checkout).await?;
    let policy = crate::family_policy::runtime::policy(tx, target.family).await?;
    let selection =
        crate::family_policy::runtime::Selection::new(&target.root, policy.as_ref(), &[], &[])?;
    let paths: Vec<PathBuf> = manifest.keys().map(PathBuf::from).collect();
    let ignored = crate::git_ignore::check(&target.root, &paths).await?;
    Ok(manifest
        .into_iter()
        .zip(paths)
        .zip(ignored)
        .filter_map(|(((name, version), path), ignored)| {
            use crate::pipeline::Decision::Drop;
            let excluded = selection.classify_with_git(&path, false, ignored) == Drop
                || path
                    .ancestors()
                    .skip(1)
                    .filter(|p| !p.as_os_str().is_empty())
                    .any(|parent| selection.classify(parent, true) == Drop);
            excluded.then_some((name, version))
        })
        .collect())
}

pub(super) async fn visibility_epoch(
    client: &impl GenericClient,
    target: &Target,
) -> Result<(Option<i64>, Option<i64>, Option<i64>)> {
    let s = schema(target.family);
    let row = client
        .query_one(
            &format!(
                "SELECT (SELECT current_revision FROM {s}.family_policy WHERE singleton),
          (SELECT requested FROM {s}.selection_maintenance WHERE target=$1),
          (SELECT requested FROM {s}.selection_maintenance WHERE target=$2)"
            ),
            &[&target.checkout, &target.family],
        )
        .await?;
    Ok((row.get(0), row.get(1), row.get(2)))
}
fn rows(target: &Target, rows: Vec<Row>) -> Result<Vec<SearchResult>> {
    rows.into_iter()
        .map(|row| {
            Ok(SearchResult {
                score: row.try_get("score")?,
                chunk: Chunk {
                    id: row.try_get("id")?,
                    repo_id: target.family,
                    file_path: target
                        .root
                        .join(row.try_get::<_, String>("file_path")?)
                        .to_string_lossy()
                        .into_owned(),
                    range: LineRange {
                        start: row.try_get::<_, i32>("start_line")? as u32,
                        end: row.try_get::<_, i32>("end_line")? as u32,
                    },
                    content: row.try_get("content")?,
                    embedding: None,
                    tier: if row.try_get::<_, i16>("tier")? == 2 {
                        Tier::Tier2
                    } else {
                        Tier::Tier1
                    },
                    embedding_state: match row.try_get::<_, &str>("embedding_state")? {
                        "pending" => EmbeddingState::Pending,
                        "embedded" => EmbeddingState::Embedded,
                        _ => EmbeddingState::Absent,
                    },
                    content_hash: None,
                },
            })
        })
        .collect()
}
fn validate(limit: i64) -> Result<()> {
    ensure!((1..=MAX_LIMIT).contains(&limit), "invalid search limit");
    Ok(())
}

pub async fn semantic_search(
    client: &mut Client,
    target: &Target,
    query: &[f32],
    limit: i64,
) -> Result<Vec<SearchResult>> {
    Ok(semantic_search_report(client, target, query, limit, false)
        .await?
        .0
        .into_iter()
        .map(|(hit, _)| hit)
        .collect())
}

#[derive(serde::Serialize)]
pub struct SemanticCoverage {
    pub total: i64,
    pub usable: i64,
    pub pending: i64,
    pub waiting: i64,
    pub complete: bool,
    pub exact: bool,
    pub candidate_count: i64,
}

/// Read the eligible inventory and results from the same checkout snapshot.
/// Only an explicit exact request bypasses nearest-neighbor candidate selection.
pub async fn semantic_search_report(
    client: &mut Client,
    target: &Target,
    query: &[f32],
    limit: i64,
    exact: bool,
) -> Result<(Vec<(SearchResult, f64)>, SemanticCoverage, CheckoutCoverage)> {
    validate(limit)?;
    ensure!(
        crate::embeddings::usable_vector(query),
        "query embedding must be finite and nonzero"
    );
    super::ensure_checkout_schema(client, target.family).await?;
    loop {
        let tx = crate::maintenance::read(client, target.family).await?;
        let expected = visibility_epoch(&tx, target).await?;
        let view = super::checkout_coverage(&tx, target).await?;
        let hidden: Vec<_> = hidden_paths(&tx, target).await?.into_values().collect();
        let (results, coverage) = semantic_snapshot(
            &tx,
            target,
            query,
            limit,
            exact,
            SemanticScope::Checkout(&hidden),
        )
        .await?;
        tx.commit().await?;
        if visibility_epoch(client, target).await? == expected {
            return Ok((results, coverage, view));
        }
    }
}

pub async fn directory_semantic_search_report(
    client: &mut Client,
    family: Uuid,
    query: &[f32],
    limit: i64,
    exact: bool,
) -> Result<(Vec<(SearchResult, f64)>, SemanticCoverage)> {
    validate(limit)?;
    ensure!(
        crate::embeddings::usable_vector(query),
        "query embedding must be finite and nonzero"
    );
    let tx = crate::maintenance::read(client, family).await?;
    let hidden: Vec<_> = crate::maintenance::legacy_hidden_paths(&tx, family)
        .await?
        .into_iter()
        .collect();
    let target = Target {
        family,
        checkout: family,
        graph: family,
        root: PathBuf::new(),
    };
    let result = semantic_snapshot(
        &tx,
        &target,
        query,
        limit,
        exact,
        SemanticScope::Directory(&hidden),
    )
    .await?;
    tx.commit().await?;
    Ok(result)
}

pub(crate) async fn directory_hybrid_search(
    client: &mut Client,
    family: Uuid,
    vector: &[f32],
    query: &str,
    limit: i64,
) -> Result<Vec<SearchResult>> {
    validate(limit)?;
    let tx = crate::maintenance::read(client, family).await?;
    let hidden = crate::maintenance::legacy_hidden_paths(&tx, family)
        .await?
        .into_iter()
        .collect();
    let target = Target {
        family,
        checkout: family,
        graph: family,
        root: PathBuf::new(),
    };
    let page = fusion::page(
        &tx,
        &target,
        vector,
        query,
        limit as usize,
        &SemanticScope::Directory(&hidden),
    )
    .await?;
    tx.commit().await?;
    Ok(page)
}

enum SemanticScope<'a> {
    Checkout(&'a Vec<Uuid>),
    Directory(&'a Vec<String>),
}

impl SemanticScope<'_> {
    fn inventory(&self, schema: &str, hidden: &str) -> String {
        match self {
            Self::Checkout(_) => common(schema, hidden),
            Self::Directory(_) => {
                format!("eligible AS (SELECT $1::uuid AS family, {hidden}::text[] AS hidden)")
            }
        }
    }

    fn predicate(&self) -> &'static str {
        match self {
            Self::Checkout(_) => "(file_version IN (SELECT version FROM eligible)) IS TRUE",
            Self::Directory(_) => {
                "repo_id=(SELECT family FROM eligible) AND file_version IS NULL
                                  AND file_path <> ALL((SELECT hidden FROM eligible)::text[])"
            }
        }
    }

    // Use the file-version index for the exact path. An array membership
    // test during graph traversal can instead cost one linear scan per hit.
    fn exact_predicate(&self) -> &'static str {
        match self {
            Self::Checkout(_) => "file_version=ANY(ARRAY(SELECT version FROM eligible))",
            Self::Directory(_) => self.predicate(),
        }
    }

    // A bounded index-only probe avoids paying for a graph search plus
    // a separate coverage scan on small or heavily filtered views.
    async fn large_view(&self, tx: &Transaction<'_>, target: &Target) -> Result<bool> {
        let s = schema(target.family);
        let sql = format!(
            "WITH {} SELECT EXISTS(SELECT FROM {s}.chunks
            WHERE {} OFFSET 12000 LIMIT 1)",
            self.inventory(&s, "$2"),
            self.exact_predicate()
        );
        Ok(tx
            .query_one(&sql, &[&target.checkout, self.hidden()])
            .await?
            .try_get(0)?)
    }

    fn hidden(&self) -> &(dyn tokio_postgres::types::ToSql + Sync) {
        match self {
            Self::Checkout(paths) => *paths,
            Self::Directory(paths) => *paths,
        }
    }
}

struct Pool {
    ids: Vec<Uuid>,
    scores: Vec<f64>,
    candidates: i64,
    inventory: Option<(i64, i64)>,
}

impl Pool {
    fn read(rows: Vec<Row>, exhaustive: bool) -> Result<Self> {
        let mut pool = Self {
            ids: Vec::new(),
            scores: Vec::new(),
            candidates: rows.first().map_or(0, |row| row.get("candidates")),
            inventory: None,
        };
        if exhaustive {
            // The aggregate always produces a row, including an empty view.
            let count = &rows[0];
            ensure!(
                count.try_get::<_, i64>("invalid")? == 0,
                "invalid pgvector cosine distance"
            );
            pool.inventory = Some((count.try_get("total")?, count.try_get("pending")?));
        }
        for row in rows {
            if let Some(score) = row.try_get::<_, Option<f64>>("cosine")? {
                ensure!(
                    (-1.0..=1.0).contains(&score),
                    "invalid pgvector cosine distance"
                );
                if score > 0.0 {
                    pool.ids.push(row.try_get("id")?);
                    pool.scores.push(score);
                }
            }
        }
        Ok(pool)
    }
}

async fn vector_candidates(
    tx: &Transaction<'_>,
    target: &Target,
    query: &[f32],
    depth: i64,
    exact: bool,
    scope: &SemanticScope<'_>,
) -> Result<Pool> {
    let s = schema(target.family);
    let inventory = scope.inventory(&s, "$4");
    let eligible = scope.predicate();
    let v = Vector::from(query.to_vec());
    if !exact && scope.large_view(tx, target).await? {
        // Keep the indexed ORDER BY a bare distance operator. Apply the UUID
        // tie-break to the observed candidates outside the graph scan.
        let budget = depth.clamp(100, MAX_LIMIT);
        tx.batch_execute(
            "SET LOCAL hnsw.iterative_scan = strict_order; SET LOCAL hnsw.ef_search = 800",
        )
        .await?;
        let sql = format!(
            "WITH {inventory}, pool AS MATERIALIZED (
            SELECT id,1::float8-(embedding <=> $2) AS cosine
            FROM {s}.chunks WHERE {eligible} AND embedding IS NOT NULL
              AND embedding_state='embedded' AND vector_norm(embedding)>0
            ORDER BY embedding <=> $2 LIMIT $5)
            SELECT id,cosine,count(*) OVER () AS candidates FROM pool
            ORDER BY cosine DESC,id LIMIT $3"
        );
        let rows = tx
            .query(
                &sql,
                &[&target.checkout, &v, &depth, scope.hidden(), &budget],
            )
            .await?;
        let pool = Pool::read(rows, false)?;
        if pool.ids.len() >= depth as usize {
            return Ok(pool);
        }
    }
    let eligible = scope.exact_predicate();
    // Explicit exact requests and short filtered pools take this path.
    // Materializing scalar scores prevents an ANN plan and computes coverage
    // in the same snapshot, including when no similarity is positive.
    // Joining the sparse exceptions by primary key avoids fetching each
    // toasted embedding once for its norm and again for its distance.
    let sql = format!(
        "WITH {inventory}, scored AS MATERIALIZED (
        SELECT c.id,(bad.id IS NOT NULL AND c.embedding_state <> 'absent') AS pending,
            CASE WHEN bad.id IS NULL THEN 1::float8-(embedding <=> $2) END AS cosine
        FROM (SELECT id,embedding_state,embedding FROM {s}.chunks WHERE {eligible}) c
        LEFT JOIN (
            SELECT id FROM {s}.chunks WHERE {eligible} AND
               (embedding_state='embedded' AND embedding IS NOT NULL
                AND public.vector_norm(embedding)>0) IS NOT TRUE
        ) bad ON c.id=bad.id
    ), coverage AS (
        SELECT count(*) AS total, count(cosine) AS candidates,
               count(*) FILTER (WHERE pending) AS pending,
               count(*) FILTER (WHERE cosine NOT BETWEEN -1 AND 1) AS invalid
        FROM scored
    ), page AS (
        SELECT id,cosine FROM scored WHERE cosine>0 ORDER BY cosine DESC,id LIMIT $3
    )
    SELECT coverage.*,p.id,p.cosine FROM coverage LEFT JOIN page p ON true
    ORDER BY p.cosine DESC,p.id"
    );
    Pool::read(
        tx.query(&sql, &[&target.checkout, &v, &depth, scope.hidden()])
            .await?,
        true,
    )
}

async fn semantic_snapshot(
    tx: &Transaction<'_>,
    target: &Target,
    query: &[f32],
    limit: i64,
    exact: bool,
    scope: SemanticScope<'_>,
) -> Result<(Vec<(SearchResult, f64)>, SemanticCoverage)> {
    let s = schema(target.family);
    let Pool {
        ids,
        scores,
        candidates: candidate_count,
        inventory,
    } = vector_candidates(tx, target, query, limit, exact, &scope).await?;
    let (total, usable, pending) = if let Some((total, pending)) = inventory {
        (total, candidate_count, pending)
    } else {
        // Count the complement using chunks_unusable_idx. This includes
        // zero vectors marked embedded, as well as missing and pending rows.
        let eligible = scope.predicate();
        let sql = format!(
            "WITH {} SELECT
               (SELECT count(*) FROM {s}.chunks WHERE {eligible}) AS total,
               (SELECT count(*) FROM {s}.chunks WHERE {eligible} AND
                  (embedding_state='embedded' AND embedding IS NOT NULL
                   AND public.vector_norm(embedding)>0) IS NOT TRUE) AS unusable,
               (SELECT count(*) FROM {s}.chunks WHERE {eligible} AND
                  {NEEDS_VECTOR}) AS pending",
            scope.inventory(&s, "$2")
        );
        let count = tx
            .query_one(&sql, &[&target.checkout, scope.hidden()])
            .await?;
        let total: i64 = count.try_get("total")?;
        (
            total,
            total - count.try_get::<_, i64>("unusable")?,
            count.try_get("pending")?,
        )
    };
    let found = hydrate(
        tx,
        target,
        &ids,
        &scores.iter().map(|x| *x as f32).collect::<Vec<_>>(),
    )
    .await?;
    let coverage = SemanticCoverage {
        total,
        usable,
        pending,
        waiting: total - usable - pending,
        complete: total == usable,
        exact,
        candidate_count,
    };
    Ok((found.into_iter().zip(scores).collect(), coverage))
}
pub async fn fulltext_search(
    client: &mut Client,
    target: &Target,
    query: &str,
    limit: i64,
) -> Result<Vec<SearchResult>> {
    Ok(fulltext_search_report(client, target, query, limit)
        .await?
        .0)
}

pub async fn fulltext_search_report(
    client: &mut Client,
    target: &Target,
    query: &str,
    limit: i64,
) -> Result<(Vec<SearchResult>, CheckoutCoverage)> {
    validate(limit)?;
    super::ensure_checkout_schema(client, target.family).await?;
    let s = schema(target.family);
    let sql=format!("WITH {} SELECT c.id,c.file_path,c.start_line,c.end_line,c.content,c.tier,c.embedding_state,
       ts_rank(ts_vector,plainto_tsquery('english',$2)) AS score FROM {s}.chunks c
       WHERE file_version IN (SELECT version FROM eligible) AND ts_vector @@ plainto_tsquery('english',$2)
       ORDER BY score DESC,c.id LIMIT $3",common(&s,"$4"));
    query_snapshot(client, target, &sql, &[&target.checkout, &query, &limit]).await
}
/// One repeatable-read transaction pins both modalities to the selected view.
pub async fn hybrid_search(
    client: &mut Client,
    target: &Target,
    vector: &[f32],
    query: &str,
    limit: i64,
) -> Result<Vec<SearchResult>> {
    Ok(hybrid_search_report(client, target, vector, query, limit)
        .await?
        .0)
}

pub async fn hybrid_search_report(
    client: &mut Client,
    target: &Target,
    vector: &[f32],
    query: &str,
    limit: i64,
) -> Result<(Vec<SearchResult>, CheckoutCoverage)> {
    validate(limit)?;
    super::ensure_checkout_schema(client, target.family).await?;
    loop {
        let tx = crate::maintenance::read(client, target.family).await?;
        let expected = visibility_epoch(&tx, target).await?;
        let view = super::checkout_coverage(&tx, target).await?;
        let hidden: Vec<_> = hidden_paths(&tx, target).await?.into_values().collect();
        let found = fusion::page(
            &tx,
            target,
            vector,
            query,
            limit as usize,
            &SemanticScope::Checkout(&hidden),
        )
        .await?;
        tx.commit().await?;
        if visibility_epoch(client, target).await? == expected {
            return Ok((found, view));
        }
    }
}

async fn query_snapshot(
    client: &mut Client,
    target: &Target,
    sql: &str,
    args: &[&(dyn tokio_postgres::types::ToSql + Sync)],
) -> Result<(Vec<SearchResult>, CheckoutCoverage)> {
    loop {
        let tx = crate::maintenance::read(client, target.family).await?;
        let expected = visibility_epoch(&tx, target).await?;
        let view = super::checkout_coverage(&tx, target).await?;
        let hidden: Vec<_> = hidden_paths(&tx, target).await?.into_values().collect();
        let mut params = args.to_vec();
        params.push(&hidden);
        let found = tx.query(sql, &params).await?;
        tx.commit().await?;
        // The read pins its checkout snapshot. A changed policy or Git
        // selection request must be applied before releasing those results.
        if visibility_epoch(client, target).await? == expected {
            return Ok((rows(target, found)?, view));
        }
    }
}

#[cfg(test)]
mod replay;

async fn hydrate(
    tx: &Transaction<'_>,
    target: &Target,
    ids: &[Uuid],
    scores: &[f32],
) -> Result<Vec<SearchResult>> {
    let s = schema(target.family);
    let found=tx.query(&format!("SELECT c.id,c.file_path,c.start_line,c.end_line,c.content,c.tier,c.embedding_state,p.score
       FROM unnest($1::uuid[],$2::real[]) WITH ORDINALITY p(id,score,n) JOIN {s}.chunks c ON c.id=p.id ORDER BY p.n"), &[&ids,&scores]).await?;
    ensure!(found.len() == ids.len(), "missing search result");
    rows(target, found)
}
