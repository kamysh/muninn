//! Integration tests for tiered indexing (pipeline.rs::index_repo).
//!
//! Indexes a real temp repo and asserts each chunk's tier / embedding_state /
//! content_hash / embedding against the per-repo chunks table. Tier 1 chunks are
//! embedded eagerly; Tier 2 (vendored) chunks are full-text-only and Pending.
//!
//! Run through muninn-setup/test-all.sh against its disposable database.

mod support;

use futures::FutureExt;
use muninn_core::{
    db,
    embeddings::EmbeddingBackend,
    pipeline::{backfill_once, index_repo},
    store::{self, chunks_ref},
    types::{content_sha256, Chunk, EmbeddingState, LineRange, Tier},
};
use std::future::Future;
use std::panic::AssertUnwindSafe;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use tokio_postgres::Client;
use uuid::Uuid;

const TEST_DIM: usize = 64;

// ── helpers ────────────────────────────────────────────────────────────────

async fn connect() -> Client {
    let mut client = support::connect().await.expect("connect to disposable DB");
    db::run_migrations(&mut client)
        .await
        .expect("public migrations");
    client
}

/// A stub embedder that returns a fixed-dimension non-empty vector per text.
struct StubEmbedder {
    dim: usize,
}
impl EmbeddingBackend for StubEmbedder {
    fn embed<'a>(
        &'a self,
        texts: &'a [String],
    ) -> Pin<Box<dyn Future<Output = anyhow::Result<Vec<Vec<f32>>>> + Send + 'a>> {
        let dim = self.dim;
        let n = texts.len();
        Box::pin(async move { Ok((0..n).map(|_| vec![0.1f32; dim]).collect()) })
    }
}

/// One chunk row's tiering fields, read back from the per-repo table.
struct ChunkRow {
    file_path: String,
    tier: i16,
    embedding_state: String,
    has_embedding: bool,
    has_hash: bool,
}

async fn read_chunks(client: &Client, repo_id: Uuid) -> Vec<ChunkRow> {
    let table = chunks_ref(repo_id);
    let rows = client
        .query(
            &format!(
                r#"SELECT file_path, tier, embedding_state,
                          (embedding IS NOT NULL) AS has_emb,
                          (content_hash IS NOT NULL) AS has_hash
                   FROM {table}"#
            ),
            &[],
        )
        .await
        .expect("query chunks");
    rows.iter()
        .map(|r| ChunkRow {
            file_path: r.get("file_path"),
            tier: r.get("tier"),
            embedding_state: r.get("embedding_state"),
            has_embedding: r.get("has_emb"),
            has_hash: r.get("has_hash"),
        })
        .collect()
}

// ── test ───────────────────────────────────────────────────────────────────

#[tokio::test]
async fn foreground_index_splits_tier1_eager_tier2_pending() {
    let mut client = connect().await;

    // Build a temp repo: first-party src, a vendored node_modules file, and an
    // excluded minified file.
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path();
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::create_dir_all(root.join("node_modules/dep")).unwrap();
    std::fs::write(root.join("src/a.rs"), "fn first_party() { let x = 1; }\n").unwrap();
    std::fs::write(
        root.join("node_modules/dep/i.js"),
        "function vendored() { return 2; }\n",
    )
    .unwrap();
    std::fs::write(root.join("bundle.min.js"), "var a=1;var b=2;var c=3;\n").unwrap();

    let repo = store::register_repo(
        &mut client,
        &format!("/tmp/tiered-test-{}", Uuid::new_v4()),
        "tiered-test",
        TEST_DIM,
    )
    .await
    .expect("register repo");
    let repo_id = repo.id;

    // Run the assertions panic-safe so the test repo is always cleaned up.
    let outcome = AssertUnwindSafe(async {
        let embedder: Arc<dyn EmbeddingBackend> = Arc::new(StubEmbedder { dim: TEST_DIM });
        let exclude = vec!["**/*.min.js".to_string()];
        let vendor = vec!["**/node_modules/**".to_string()];
        index_repo(
            &mut client,
            repo_id,
            root,
            embedder,
            16,
            TEST_DIM,
            &exclude,
            &vendor,
            |_, _, _| {},
        )
        .await
        .expect("index_repo");

        let chunks = read_chunks(&client, repo_id).await;

        // The excluded *.min.js produced no chunks.
        assert!(
            !chunks
                .iter()
                .any(|c| c.file_path.ends_with("bundle.min.js")),
            "excluded file should have no chunks"
        );

        let src: Vec<&ChunkRow> = chunks
            .iter()
            .filter(|c| c.file_path.ends_with("src/a.rs"))
            .collect();
        assert!(!src.is_empty(), "src/a.rs should have chunks");
        for c in &src {
            assert_eq!(c.tier, Tier::Tier1.as_i16(), "src is Tier 1");
            assert_eq!(c.embedding_state, EmbeddingState::Embedded.as_str());
            assert!(c.has_embedding, "Tier 1 chunk is embedded");
            assert!(c.has_hash, "content_hash set for all chunks");
        }

        let vend: Vec<&ChunkRow> = chunks
            .iter()
            .filter(|c| c.file_path.ends_with("node_modules/dep/i.js"))
            .collect();
        assert!(!vend.is_empty(), "node_modules file should have chunks");
        for c in &vend {
            assert_eq!(c.tier, Tier::Tier2.as_i16(), "node_modules is Tier 2");
            assert_eq!(c.embedding_state, EmbeddingState::Pending.as_str());
            assert!(!c.has_embedding, "Tier 2 chunk has no embedding yet");
            assert!(c.has_hash, "content_hash set for Tier 2 chunk (dedup)");
        }
    })
    .catch_unwind()
    .await;

    // Always clean up the test repo, even on assertion failure, then re-raise.
    let _ = store::delete_repo(&mut client, repo_id).await;
    drop(tmp); // remove the temp repo dir
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}

/// An embedder that counts how many texts it was asked to embed.
struct CountingEmbedder {
    dim: usize,
    calls: Arc<AtomicUsize>,
}
impl EmbeddingBackend for CountingEmbedder {
    fn embed<'a>(
        &'a self,
        texts: &'a [String],
    ) -> Pin<Box<dyn Future<Output = anyhow::Result<Vec<Vec<f32>>>> + Send + 'a>> {
        let dim = self.dim;
        let n = texts.len();
        self.calls.fetch_add(n, Ordering::SeqCst);
        Box::pin(async move { Ok((0..n).map(|_| vec![0.2f32; dim]).collect()) })
    }
}

fn pending_chunk(repo_id: Uuid, file_path: &str, content: &str) -> Chunk {
    Chunk {
        id: Uuid::new_v4(),
        repo_id,
        file_path: file_path.to_string(),
        range: LineRange { start: 1, end: 1 },
        content: content.to_string(),
        embedding: None,
        tier: Tier::Tier2,
        embedding_state: EmbeddingState::Pending,
        content_hash: Some(content_sha256(content)),
    }
}

#[tokio::test]
async fn backfill_skips_cascading_deletes_and_retries_survivors() -> anyhow::Result<()> {
    let mut writer = connect().await;
    let mut collector = support::connect().await?;
    let repo = store::register_repo(
        &mut writer,
        &format!("/tmp/backfill-locks-{}", Uuid::new_v4()),
        "backfill-locks",
        TEST_DIM,
    )
    .await?;
    let id = repo.id;
    let schema = store::repo_schema(id);
    let embedder = StubEmbedder { dim: TEST_DIM };
    let outcome = AssertUnwindSafe(async {
        // Bound a regression even though the collector waits for us to finish.
        writer.batch_execute("SET lock_timeout = '2s'").await?;
        let locked = pending_chunk(id, "old.js", "shared content");
        store::upsert_chunk(&writer, &locked).await?;
        store::upsert_chunk(&writer, &pending_chunk(id, "live.js", "shared content")).await?;
        let version = Uuid::new_v4();
        writer
            .execute(
                &format!(
                    "INSERT INTO {schema}.file_versions(id,path,content_hash,tier)
                      SELECT $1,file_path,content_hash,tier FROM {schema}.chunks WHERE id=$2"
                ),
                &[&version, &locked.id],
            )
            .await?;
        writer
            .execute(
                &format!("UPDATE {schema}.chunks SET file_version=$1 WHERE id=$2"),
                &[&version, &locked.id],
            )
            .await?;

        // Hold the same chunk lock as garbage collection, without relying on timing.
        let tx = collector.transaction().await?;
        let delete = format!("DELETE FROM {schema}.file_versions WHERE id=$1");
        assert_eq!(tx.execute(&delete, &[&version]).await?, 1);
        assert_eq!(
            backfill_once(&mut writer, id, &embedder, TEST_DIM).await?,
            1
        );
        assert_eq!(
            backfill_once(&mut writer, id, &embedder, TEST_DIM).await?,
            0
        );
        assert!(store::has_pending_embeddings(&writer, id).await?);
        tx.rollback().await?;

        assert_eq!(
            backfill_once(&mut writer, id, &embedder, TEST_DIM).await?,
            1
        );
        assert!(!store::has_pending_embeddings(&writer, id).await?);
        let chunks = read_chunks(&writer, id).await;
        assert_eq!(chunks.len(), 2);
        assert!(chunks
            .iter()
            .all(|c| c.has_embedding && c.embedding_state == "embedded"));
        Ok(())
    })
    .catch_unwind()
    .await;
    store::delete_repo(&mut writer, id).await?;
    outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

#[tokio::test]
async fn backfill_dedups_identical_content() {
    let mut client = connect().await;
    let repo = store::register_repo(
        &mut client,
        &format!("/tmp/backfill-test-{}", Uuid::new_v4()),
        "backfill-test",
        TEST_DIM,
    )
    .await
    .expect("register repo");
    let repo_id = repo.id;

    let calls = Arc::new(AtomicUsize::new(0));
    let outcome = AssertUnwindSafe(async {
        // Three pending chunks: two share identical content (same hash), one distinct.
        store::upsert_chunk(&client, &pending_chunk(repo_id, "a.js", "DUPLICATE BODY"))
            .await
            .unwrap();
        store::upsert_chunk(&client, &pending_chunk(repo_id, "b.js", "DUPLICATE BODY"))
            .await
            .unwrap();
        store::upsert_chunk(&client, &pending_chunk(repo_id, "c.js", "UNIQUE BODY"))
            .await
            .unwrap();

        let embedder = CountingEmbedder {
            dim: TEST_DIM,
            calls: calls.clone(),
        };
        let updated = backfill_once(&mut client, repo_id, &embedder, TEST_DIM)
            .await
            .expect("backfill_once");

        // Two unique contents embedded (not three) — dedup by content_hash.
        assert_eq!(
            calls.load(Ordering::SeqCst),
            2,
            "embed called per unique content"
        );
        // All three chunks updated (the shared embedding fanned out to both dupes).
        assert_eq!(updated, 3, "all 3 pending chunks become embedded");

        // Every chunk is now embedded; the two dupes share the same vector.
        let chunks = read_chunks(&client, repo_id).await;
        assert_eq!(chunks.len(), 3);
        assert!(chunks.iter().all(|c| c.embedding_state == "embedded"));
        assert!(chunks.iter().all(|c| c.has_embedding));

        // A second pass finds nothing left to do.
        let again = backfill_once(&mut client, repo_id, &embedder, TEST_DIM)
            .await
            .expect("backfill_once #2");
        assert_eq!(again, 0, "no pending chunks remain");
    })
    .catch_unwind()
    .await;

    let _ = store::delete_repo(&mut client, repo_id).await;
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}

#[tokio::test]
async fn invalid_claims_are_repaired_without_retrying_signal_free_text() -> anyhow::Result<()> {
    let mut client = connect().await;
    let repo = store::register_repo(
        &mut client,
        &format!("/tmp/repair-{}", Uuid::new_v4()),
        "repair",
        TEST_DIM,
    )
    .await?;
    let id = repo.id;
    let outcome = AssertUnwindSafe(async {
        let table = chunks_ref(id);
        let mut sample = pending_chunk(id, "empty.txt", "unrepresentable");
        sample.embedding_state = EmbeddingState::Embedded;
        assert!(store::upsert_chunk(&client, &sample).await.is_err());
        sample.embedding = Some(vec![0.; TEST_DIM]);
        assert!(store::upsert_chunk(&client, &sample).await.is_err());
        assert!(read_chunks(&client, id).await.is_empty());
        for (file, content) in [
            ("a.txt", "recoverable"),
            ("b.txt", "unrepresentable"),
            ("c.txt", "unrepresentable"),
        ] {
            store::upsert_chunk(&client, &pending_chunk(id, file, content)).await?;
        }
        // Simulate old records. One missing vector and two zero vectors,
        // including a duplicate whose legacy hash is missing.
        client
            .execute(
                &format!(
                    "UPDATE {table} SET embedding_state='embedded',
           embedding=CASE WHEN file_path='a.txt' THEN NULL ELSE $1::public.vector END,
           content_hash=CASE WHEN file_path='c.txt' THEN NULL ELSE content_hash END"
                ),
                &[&pgvector::Vector::from(vec![0.; TEST_DIM])],
            )
            .await?;
        assert!(store::has_pending_embeddings(&client, id).await?);
        assert_eq!(
            store::pending_content_groups(&client, id, 10).await?.len(),
            2
        );
        assert!(
            backfill_once(&mut client, id, &StubEmbedder { dim: 1 }, TEST_DIM)
                .await
                .is_err()
        );
        assert_eq!(
            store::pending_content_groups(&client, id, 10).await?.len(),
            2
        );

        struct Mixed;
        impl EmbeddingBackend for Mixed {
            fn embed<'a>(
                &'a self,
                texts: &'a [String],
            ) -> muninn_core::embeddings::EmbedFuture<'a> {
                Box::pin(async move {
                    Ok(texts
                        .iter()
                        .map(|t| vec![if t == "recoverable" { 1. } else { 0. }; TEST_DIM])
                        .collect())
                })
            }
        }
        assert_eq!(backfill_once(&mut client, id, &Mixed, TEST_DIM).await?, 3);
        let rows = read_chunks(&client, id).await;
        assert_eq!(rows.len(), 3);
        for row in rows {
            let usable = row.file_path == "a.txt";
            assert_eq!(row.has_embedding, usable);
            assert_eq!(
                row.embedding_state,
                if usable { "embedded" } else { "absent" }
            );
        }
        assert!(!store::has_pending_embeddings(&client, id).await?);
        assert_eq!(backfill_once(&mut client, id, &Mixed, TEST_DIM).await?, 0);
        Ok(())
    })
    .catch_unwind()
    .await;
    store::delete_repo(&mut client, id).await?;
    outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}
