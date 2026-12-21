//! Read-only retrieval benchmark on an isolated, stationary copy. No repository
//! names, source text, vectors or result identities are printed.
use super::*;
use crate::embeddings::{EmbeddingBackend, LocalBackend};
use std::time::Instant;

#[tokio::test]
#[ignore = "requires a disposable local snapshot and cached Potion model"]
async fn replay_snapshot() -> Result<()> {
    let socket = std::env::var("REPLAY_SOCKET")?;
    ensure!(socket.starts_with('/'));
    let family = Uuid::parse_str(&std::env::var("REPLAY_FAMILY")?)?;
    let prompts = std::fs::read_to_string(std::env::var("REPLAY_PROMPTS")?)?;
    let terms: Vec<_> = prompts.lines().map(String::from).collect();
    ensure!(!terms.is_empty());
    let (mut client, conn) = tokio_postgres::Config::new()
        .host(&socket)
        .user("postgres")
        .dbname("postgres")
        .options("-c default_transaction_read_only=on")
        .connect(tokio_postgres::NoTls)
        .await?;
    tokio::spawn(conn);
    let tx = client
        .build_transaction()
        .read_only(true)
        .isolation_level(tokio_postgres::IsolationLevel::RepeatableRead)
        .start()
        .await?;
    let s = schema(family);
    let checkout = tx
        .query_one(
            &format!(
                "SELECT m.checkout FROM {s}.checkout_file_versions m
        JOIN {s}.checkouts c ON c.id=m.checkout WHERE registration_state='active'
        AND indexed_at IS NOT NULL GROUP BY m.checkout ORDER BY count(*) DESC,m.checkout LIMIT 1"
            ),
            &[],
        )
        .await?
        .get(0);
    let target = Target {
        family,
        checkout,
        graph: family,
        root: PathBuf::new(),
    };
    let hidden: Vec<Uuid> = if std::env::var_os("REPLAY_NARROW").is_some() {
        tx.query(
            &format!(
                "SELECT version FROM {s}.checkout_file_versions WHERE checkout=$1
            AND left(md5(version::text),1)<>'0'"
            ),
            &[&checkout],
        )
        .await?
        .iter()
        .map(|r| r.get(0))
        .collect()
    } else {
        vec![]
    };
    // Optional TSV labels are fixed by an independent assessor on the
    // same immutable snapshot before running retrieval. One or more UUIDs
    // follow the tab, separated by whitespace. Unlabelled rows stay visible.
    let mut gold = Vec::new();
    let mut queries = Vec::new();
    for line in terms {
        let (q, labels) = line.split_once('\t').unwrap_or((&line, ""));
        ensure!(!q.trim().is_empty());
        queries.push(q.to_owned());
        gold.push(
            labels
                .split_whitespace()
                .map(Uuid::parse_str)
                .collect::<Result<Vec<_>, _>>()?,
        );
    }
    let vectors = LocalBackend::new(32, None).embed(&queries).await?;
    ensure!(vectors.len() == queries.len());
    let mut judged = 0;
    let mut successes = 0;
    let started = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)?
        .as_micros();
    let clock = Instant::now();
    println!("begin {started}");
    let mut units = 0;
    let mut scored = 0;
    for (i, (term, v)) in queries.iter().zip(vectors).enumerate() {
        let start = Instant::now();
        let (approx, c) = semantic_snapshot(
            &tx,
            &target,
            &v,
            10,
            false,
            SemanticScope::Checkout(&hidden),
        )
        .await?;
        let approx_us = start.elapsed().as_micros();
        let start = Instant::now();
        let hybrids = fusion::page(
            &tx,
            &target,
            &v,
            term,
            10,
            &SemanticScope::Checkout(&hidden),
        )
        .await?;
        let hybrid_us = start.elapsed().as_micros();
        if !gold[i].is_empty() {
            judged += 1;
            if hybrids.iter().any(|hit| gold[i].contains(&hit.chunk.id)) {
                successes += 1;
            }
        }
        let start = Instant::now();
        let (reference, exact) =
            semantic_snapshot(&tx, &target, &v, 10, true, SemanticScope::Checkout(&hidden)).await?;
        let exact_us = start.elapsed().as_micros();
        ensure!((c.total, c.usable, c.pending) == (exact.total, exact.usable, exact.pending));
        ensure!(exact.candidate_count == exact.usable && c.candidate_count <= c.usable);
        ensure!(approx.is_empty() == reference.is_empty() && approx.len() <= reference.len());
        ensure!(hybrids.len() <= 10);
        let mut paths = std::collections::HashMap::new();
        let mut unique = std::collections::HashSet::new();
        for r in &hybrids {
            ensure!(unique.insert(r.chunk.id));
            let n = paths.entry(&r.chunk.file_path).or_insert(0);
            *n += 1;
            ensure!(*n <= 3);
        }
        let ids: Vec<_> = approx.iter().map(|(r, _)| r.chunk.id).collect();
        ensure!(ids.iter().collect::<std::collections::HashSet<_>>().len() == ids.len());
        ensure!(approx
            .windows(2)
            .all(|p| p[0].1 > p[1].1 || (p[0].1 == p[1].1 && p[0].0.chunk.id < p[1].0.chunk.id)));
        let matches = reference
            .iter()
            .filter(|(r, _)| ids.contains(&r.chunk.id))
            .count();
        if !reference.is_empty() {
            scored += 1;
            units += 2520 * matches / reference.len();
        }
        println!(
            "sample {i} {} {} {} {approx_us} {hybrid_us} {exact_us} {matches} {} {}",
            c.total,
            c.usable,
            c.candidate_count,
            reference.len(),
            hybrids.len()
        );
    }
    println!("end {}", started + clock.elapsed().as_micros());
    println!("hybrid_success {successes} {judged}");
    println!("recall_units {units} {scored}");
    Ok(())
}
