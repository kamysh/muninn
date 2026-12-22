use crate::config::DatabaseConfig;
use crate::db::connect_for_lock;
use crate::types::{Chunk, Repo};
use anyhow::Result;
use chrono::{DateTime, Utc};
use pgvector::Vector;
use std::sync::Arc;
use tokio_postgres::{Client, Row};
use uuid::Uuid;

/// The repo columns selected into a `Repo` by `row_to_repo`. Kept as one
/// constant so every query stays in sync with the struct.
const REPO_COLUMNS: &str = "id, path, name, indexed_at, ever_indexed, \
     embedding_dim, preempt_requested, paused";

/// Derive the per-repo Postgres schema name from the repo UUID. Each repo gets
/// its own schema (via kryzhen's schema-templating — see db::run_repo_migrations)
/// containing a single `chunks` table. Uses the simple (no-hyphen) UUID hex so
/// the name is a valid SQL identifier.
pub fn repo_schema(repo_id: Uuid) -> String {
    format!("repo_{}", repo_id.as_simple())
}

/// The schema-qualified `chunks` table reference for a repo, e.g.
/// `"repo_<uuid>"."chunks"`. Used to interpolate into SQL text.
pub fn chunks_ref(repo_id: Uuid) -> String {
    format!(r#""{}"."chunks""#, repo_schema(repo_id))
}

/// Derive the per-repo AGE graph name from the repo UUID.
pub fn graph_name(repo_id: Uuid) -> String {
    format!("code_graph_{}", repo_id.as_simple())
}

pub async fn register_repo(
    client: &mut Client,
    path: &str,
    name: &str,
    embedding_dim: usize,
) -> Result<Repo> {
    let row = client
        .query_one(
            &format!(
                r#"
        INSERT INTO repos (id, path, name, indexed_at, embedding_dim)
        VALUES ($1, $2, $3, NULL, $4)
        ON CONFLICT (path) WHERE retired_at IS NULL
        DO UPDATE SET name = EXCLUDED.name
        RETURNING {REPO_COLUMNS}
        "#
            ),
            &[&Uuid::new_v4(), &path, &name, &(embedding_dim as i32)],
        )
        .await?;

    let repo = row_to_repo(row)?;
    let stored_dim = repo.embedding_dim as usize;
    anyhow::ensure!(
        stored_dim == embedding_dim,
        "repo {} registered with embedding_dim {} but config expects {}; \
         unregister + re-register to change embedding backends",
        repo.path,
        stored_dim,
        embedding_dim
    );

    // Create/backfill the repo's own schema + `chunks` table (including the
    // dimension-typed `embedding` column) via kryzhen's schema-templating
    // (migrations/repo/, applied identically to every repo's schema; idempotent
    // — kryzhen tracks what's applied per schema). This repos row must exist
    // first: the migration's dynamic embedding-column step reads embedding_dim
    // back from it via current_schema().
    let schema = repo_schema(repo.id);
    crate::db::run_repo_migrations(client, &schema).await?;

    ensure_graph(client, repo.id).await?;

    Ok(repo)
}

pub(crate) async fn ensure_graph(client: &Client, repo_id: Uuid) -> Result<()> {
    // Create per-repo AGE graph (idempotent: check before create)
    let gname = graph_name(repo_id);
    let graph_exists: bool = client
        .query_one(
            "SELECT EXISTS(SELECT 1 FROM ag_catalog.ag_graph WHERE name = $1)",
            &[&gname],
        )
        .await?
        .get(0);

    if !graph_exists {
        client
            .execute(
                &format!("SELECT * FROM ag_catalog.create_graph('{gname}')"),
                &[],
            )
            .await?;
    }

    // Ensure the four known vertex labels exist and have property indexes on
    // `chunk_id` (MERGE hot path in upsert_symbol_nodes) and `file_path` (MATCH
    // hot path in delete_file_symbols). Idempotent; mirrors migration 014.
    client
        .execute(
            &format!(
                r#"
        DO $do$
        DECLARE
            lbl    TEXT;
            labels TEXT[] := ARRAY['Function', 'Class', 'Import', 'Module'];
        BEGIN
            FOREACH lbl IN ARRAY labels LOOP
                IF NOT EXISTS (
                    SELECT 1 FROM ag_catalog.ag_label l
                    JOIN ag_catalog.ag_graph g ON g.graphid = l.graph
                    WHERE g.name = '{gname}' AND l.name = lbl
                ) THEN
                    EXECUTE format('SELECT ag_catalog.create_vlabel(%L, %L)', '{gname}', lbl);
                END IF;
                IF EXISTS (
                    SELECT 1
                    FROM pg_class c
                    JOIN pg_namespace n ON c.relnamespace = n.oid
                    WHERE n.nspname = '{gname}' AND c.relname = lbl
                ) THEN
                    EXECUTE format(
                        'CREATE INDEX IF NOT EXISTS %I ON %I.%I USING btree '
                        '((properties -> ''"chunk_id"''::ag_catalog.agtype))',
                        lbl || '_chunk_id_idx', '{gname}', lbl
                    );
                    EXECUTE format(
                        'CREATE INDEX IF NOT EXISTS %I ON %I.%I USING btree '
                        '((properties -> ''"file_path"''::ag_catalog.agtype))',
                        lbl || '_file_path_idx', '{gname}', lbl
                    );
                END IF;
            END LOOP;
        END
        $do$;
        "#
            ),
            &[],
        )
        .await?;

    // Ensure the four known edge labels exist (idempotent).
    // AGE requires explicit create_elabel before MERGE can create edges of that type.
    client
        .execute(
            &format!(
                r#"
        DO $do$
        DECLARE
            lbl TEXT;
            labels TEXT[] := ARRAY['CALLS', 'IMPORTS', 'DEFINES', 'INHERITS_FROM'];
        BEGIN
            FOREACH lbl IN ARRAY labels LOOP
                IF NOT EXISTS (
                    SELECT 1 FROM ag_catalog.ag_label l
                    JOIN ag_catalog.ag_graph g ON g.graphid = l.graph
                    WHERE g.name = '{gname}' AND l.name = lbl
                ) THEN
                    EXECUTE format('SELECT ag_catalog.create_elabel(%L, %L)', '{gname}', lbl);
                END IF;
            END LOOP;
        END
        $do$;
        "#
            ),
            &[],
        )
        .await?;

    Ok(())
}

pub async fn delete_repo(client: &mut Client, repo_id: Uuid) -> Result<()> {
    delete_family(client, repo_id, false).await
}

/// Explicit forget also removes user-authored records owned by the family.
pub async fn forget_repo(client: &mut Client, repo_id: Uuid) -> Result<()> {
    delete_family(client, repo_id, true).await
}

/// Retire the registration and remove derived code data while keeping
/// configuration history, usage and curated notes.
pub async fn unregister_repo(client: &mut Client, repo_id: Uuid) -> Result<()> {
    let schema = repo_schema(repo_id);
    crate::db::run_repo_migrations(client, &schema).await?;
    let tx = client.transaction().await?;
    crate::worktrees::lock(&tx, repo_id).await?;
    tx.query_one(
        "SELECT id FROM public.repos WHERE id=$1 AND retired_at IS NULL FOR UPDATE",
        &[&repo_id],
    )
    .await?;
    tx.execute(
        "UPDATE public.repos SET retired_at=now(), indexed_at=NULL WHERE id=$1",
        &[&repo_id],
    )
    .await?;
    for row in tx
        .query(&format!("SELECT id FROM \"{schema}\".checkouts"), &[])
        .await?
    {
        crate::graph::drop_graph(tx.client(), row.get(0)).await?;
    }
    crate::graph::drop_graph(tx.client(), repo_id).await?;
    let s = format!("\"{schema}\"");
    tx.batch_execute(&format!(
        "DELETE FROM {s}.worktree_base;
         DELETE FROM {s}.checkouts;
         DELETE FROM {s}.file_versions;
         DELETE FROM {s}.chunks;
         DELETE FROM {s}.selection_maintenance;
         DELETE FROM {s}.legacy_files;
         DELETE FROM {s}.staging;
         DELETE FROM {s}.accepted_work;
         DELETE FROM {s}.cleanup_work;
         DELETE FROM {s}.active_readers;
         DELETE FROM {s}.continuations;
         INSERT INTO public.receipt_markers (operation_id)
           SELECT operation_id FROM {s}.receipts ON CONFLICT DO NOTHING;
         DELETE FROM {s}.receipts;"
    ))
    .await?;
    notify_repos_changed(tx.client()).await?;
    crate::mutation::seal(
        &tx,
        None,
        &serde_json::json!({"unregistered":true,"family_id":repo_id}),
    )
    .await?;
    tx.commit().await?;
    Ok(())
}

async fn delete_family(client: &mut Client, repo_id: Uuid, forget_notes: bool) -> Result<()> {
    let tx = client.transaction().await?;
    tx.query_one(
        "SELECT pg_advisory_xact_lock(hashtextextended($1,771913))",
        &[&repo_id.to_string()],
    )
    .await?;
    let schema = repo_schema(repo_id);
    if tx
        .query_opt(
            "SELECT id FROM public.repos WHERE id=$1 FOR UPDATE",
            &[&repo_id],
        )
        .await?
        .is_none()
    {
        return Ok(());
    }
    if forget_notes {
        tx.execute(
            "DELETE FROM public.knowledge WHERE family_id=$1",
            &[&repo_id],
        )
        .await?;
    }
    if tx
        .query_one(
            "SELECT to_regclass($1) IS NOT NULL",
            &[&format!("{schema}.checkouts")],
        )
        .await?
        .get::<_, bool>(0)
    {
        for row in tx
            .query(&format!("SELECT id FROM \"{schema}\".checkouts"), &[])
            .await?
        {
            crate::graph::drop_graph(tx.client(), row.get(0)).await?;
        }
    }
    crate::graph::drop_graph(tx.client(), repo_id).await?;
    if tx
        .query_one(
            "SELECT to_regclass($1) IS NOT NULL",
            &[&format!("{schema}.receipts")],
        )
        .await?
        .get::<_, bool>(0)
    {
        tx.execute(
            &format!(
                "INSERT INTO public.receipt_markers (operation_id)
            SELECT operation_id FROM \"{schema}\".receipts ON CONFLICT DO NOTHING"
            ),
            &[],
        )
        .await?;
    }
    tx.batch_execute(&format!("DROP SCHEMA IF EXISTS \"{schema}\" CASCADE"))
        .await?;
    tx.execute("DELETE FROM public.repos WHERE id=$1", &[&repo_id])
        .await?;
    crate::mutation::seal(
        &tx,
        None,
        &serde_json::json!({"forgotten":forget_notes,"family_id":repo_id}),
    )
    .await?;
    tx.commit().await?;
    Ok(())
}

pub async fn get_repo_by_path(client: &Client, path: &str) -> Result<Option<Repo>> {
    let row = client
        .query_opt(
            &format!(r#"SELECT {REPO_COLUMNS} FROM repos WHERE path = $1 AND retired_at IS NULL"#),
            &[&path],
        )
        .await?;
    row.map(row_to_repo).transpose()
}

/// Explicit removal can also purge a retained, retired family. Prefer the
/// active registration if a replacement clone now occupies the same path.
pub async fn get_repo_by_path_for_removal(client: &Client, path: &str) -> Result<Option<Repo>> {
    let row = client
        .query_opt(
            &format!(
                "SELECT {REPO_COLUMNS} FROM repos WHERE path=$1 \
                 ORDER BY (retired_at IS NULL) DESC, retired_at DESC LIMIT 1"
            ),
            &[&path],
        )
        .await?;
    row.map(row_to_repo).transpose()
}

pub async fn list_repos(client: &Client) -> Result<Vec<Repo>> {
    let rows = client
        .query(
            &format!(r#"SELECT {REPO_COLUMNS} FROM repos WHERE retired_at IS NULL ORDER BY name"#),
            &[],
        )
        .await?;
    rows.into_iter().map(row_to_repo).collect()
}

/// Notify the indexer daemon that the set of registered repos has changed.
pub async fn notify_repos_changed(client: &Client) -> Result<()> {
    client
        .execute("SELECT pg_notify('muninn_repos_changed', '')", &[])
        .await?;
    Ok(())
}

pub async fn mark_indexed(client: &Client, repo_id: Uuid) -> Result<()> {
    client
        .execute(
            r#"UPDATE repos SET indexed_at = NOW(), ever_indexed = TRUE WHERE id = $1"#,
            &[&repo_id],
        )
        .await?;
    Ok(())
}

pub async fn upsert_chunk(client: &Client, chunk: &Chunk) -> Result<Uuid> {
    anyhow::ensure!(
        chunk.range.is_valid(),
        "invalid LineRange: start {} > end {}",
        chunk.range.start,
        chunk.range.end
    );
    anyhow::ensure!(
        !chunk.file_path.is_empty(),
        "NonEmptyFilePath violation: chunk file_path must not be empty"
    );
    anyhow::ensure!(
        !chunk.content.is_empty(),
        "chunk content must not be empty (ValidChunk invariant)"
    );

    anyhow::ensure!(
        match (chunk.embedding_state, chunk.embedding.as_deref()) {
            (crate::types::EmbeddingState::Embedded, Some(v)) =>
                crate::embeddings::usable_vector(v),
            (
                crate::types::EmbeddingState::Pending | crate::types::EmbeddingState::Absent,
                None,
            ) => true,
            _ => false,
        },
        "chunk state and embedding disagree or vector is unusable"
    );
    let table = chunks_ref(chunk.repo_id);
    let embedding: Option<Vector> = chunk
        .embedding
        .as_ref()
        .map(|emb| Vector::from(emb.clone()));

    let sql = format!(
        r#"
        INSERT INTO {table} (id, repo_id, file_path, start_line, end_line, content, embedding,
                               tier, embedding_state, content_hash)
        VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)
        ON CONFLICT (id) DO UPDATE
            SET file_path       = EXCLUDED.file_path,
                start_line      = EXCLUDED.start_line,
                end_line        = EXCLUDED.end_line,
                content         = EXCLUDED.content,
                embedding       = EXCLUDED.embedding,
                tier            = EXCLUDED.tier,
                embedding_state = EXCLUDED.embedding_state,
                content_hash    = EXCLUDED.content_hash
        RETURNING id
        "#
    );

    let row = client
        .query_one(
            &sql,
            &[
                &chunk.id,
                &chunk.repo_id,
                &chunk.file_path,
                &(chunk.range.start as i32),
                &(chunk.range.end as i32),
                &chunk.content,
                &embedding,
                &chunk.tier.as_i16(),
                &chunk.embedding_state.as_str(),
                &chunk.content_hash,
            ],
        )
        .await?;

    let id: Uuid = row.try_get(0)?;
    Ok(id)
}

pub async fn delete_file_chunks(client: &Client, repo_id: Uuid, file_path: &str) -> Result<()> {
    anyhow::ensure!(
        !file_path.is_empty(),
        "NonEmptyFilePath violation: file_path must not be empty"
    );
    let table = chunks_ref(repo_id);
    client
        .execute(
            &format!(r#"DELETE FROM {table} WHERE file_path = $1"#),
            &[&file_path],
        )
        .await?;
    Ok(())
}

// Muninn.IndexFsm.ChunkRepair. Keep the partial-index predicate intact:
// even a family with no pending work should not scan all its vectors.
pub(crate) const NEEDS_VECTOR: &str = "embedding_state <> 'absent' AND
    (embedding_state='embedded' AND embedding IS NOT NULL AND public.vector_norm(embedding)>0) IS NOT TRUE";

/// Group by exact input as well as hash. Legacy rows may lack a hash.
pub async fn pending_content_groups(
    client: &Client,
    repo_id: Uuid,
    limit: i64,
) -> Result<Vec<(Vec<u8>, String)>> {
    let table = chunks_ref(repo_id);
    let rows = client
        .query(
            &format!(
                r#"SELECT DISTINCT COALESCE(content_hash, sha256(convert_to(content,'UTF8'))) AS hash, content
                   FROM {table}
                   WHERE {NEEDS_VECTOR}
                   ORDER BY hash, content
                   LIMIT $1"#
            ),
            &[&limit],
        )
        .await?;
    Ok(rows
        .iter()
        .map(|r| (r.get::<_, Vec<u8>>(0), r.get::<_, String>(1)))
        .collect())
}

// EXISTS can favor a sequential scan on a nearly complete index. Count the
// exceptions so PostgreSQL can use chunks_unusable_idx even on an idle tick.
pub async fn has_pending_embeddings(client: &Client, repo_id: Uuid) -> Result<bool> {
    Ok(client
        .query_one(
            &format!(
                "SELECT (SELECT COUNT(*) > 0 FROM {} WHERE {NEEDS_VECTOR})
                 OR EXISTS(SELECT FROM public.knowledge k JOIN public.repos r ON r.id=k.family_id
                    WHERE k.family_id=$1 AND k.embedding IS NULL AND r.family_key IS NOT NULL
                    AND r.indexing_enabled_at IS NOT NULL AND NOT r.paused AND r.retired_at IS NULL)",
                chunks_ref(repo_id)
            ),
            &[&repo_id],
        )
        .await?
        .get(0))
}

/// Resolve unlocked pending duplicates and return the number of rows updated.
/// File-version garbage collection can cascade through chunks in a different
/// order. Never wait on those rows while holding other chunk locks. Surviving
/// skipped rows remain pending for the next backfill pass.
pub(crate) async fn set_embeddings_for_contents(
    client: &Client,
    repo_id: Uuid,
    contents: Vec<(Vec<u8>, String, Option<Vec<f32>>)>,
) -> Result<u64> {
    let table = chunks_ref(repo_id);
    let mut hashes = Vec::with_capacity(contents.len());
    let mut texts = Vec::with_capacity(contents.len());
    let mut vectors = Vec::with_capacity(contents.len());
    for (hash, text, embedding) in contents {
        hashes.push(hash);
        texts.push(text);
        anyhow::ensure!(
            embedding
                .as_deref()
                .is_none_or(crate::embeddings::usable_vector),
            "unusable backfill vector"
        );
        vectors.push(embedding.map(Vector::from));
    }
    let n = client
        .execute(
            &format!(
                "WITH locked AS (
                     SELECT c.id, incoming.vec AS embedding
                     FROM {table} AS c
                     JOIN unnest($1::bytea[], $2::text[], $3::public.vector[])
                        AS incoming(hash, content, vec)
                       ON COALESCE(c.content_hash, sha256(convert_to(c.content,'UTF8'))) = incoming.hash AND c.content = incoming.content
                     WHERE {NEEDS_VECTOR}
                     FOR UPDATE OF c SKIP LOCKED
                 )
                 UPDATE {table} AS c
                 SET embedding = locked.embedding,
                     embedding_state = CASE WHEN locked.embedding IS NULL THEN 'absent' ELSE 'embedded' END
                 FROM locked WHERE c.id = locked.id"
            ),
            &[&hashes, &texts, &vectors],
        )
        .await?;
    Ok(n)
}

/// Delete every chunk for a repo whose `file_path` is not in `keep`.
pub async fn prune_chunks_not_in(client: &Client, repo_id: Uuid, keep: &[String]) -> Result<u64> {
    let table = chunks_ref(repo_id);
    let n = client
        .execute(
            &format!(r#"DELETE FROM {table} WHERE file_path <> ALL($1)"#),
            &[&keep],
        )
        .await?;
    Ok(n)
}

/// Distinct `file_path`s currently in the repo's chunk store that are NOT in `keep`.
pub async fn file_paths_not_in(
    client: &Client,
    repo_id: Uuid,
    keep: &[String],
) -> Result<Vec<String>> {
    let table = chunks_ref(repo_id);
    let rows = client
        .query(
            &format!(r#"SELECT DISTINCT file_path FROM {table} WHERE file_path <> ALL($1)"#),
            &[&keep],
        )
        .await?;
    Ok(rows.into_iter().map(|r| r.get::<_, String>(0)).collect())
}

// ---- indexing lock (PostgreSQL session-scoped advisory lock) ----------------
//
// The advisory lock is held on a DEDICATED connection for the index's duration.
// Liveness is the TCP session itself: if the holder's process dies, PostgreSQL
// frees the lock automatically. Spec: Muninn.AdvisoryLock.

/// The advisory-lock key for a repo: the first 8 bytes of its UUID as an i64.
fn advisory_key(repo_id: Uuid) -> i64 {
    let b = repo_id.as_bytes();
    i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// The worker owns this session exclusively until unlock or disconnect.
pub async fn try_lock_writer(client: &Client, repo_id: Uuid) -> Result<bool> {
    Ok(client
        .query_one("SELECT pg_try_advisory_lock($1)", &[&advisory_key(repo_id)])
        .await?
        .get(0))
}

/// Try to acquire the repo's advisory lock without blocking. On success returns
/// an `Arc<Client>` whose underlying connection holds the lock. On contention
/// returns `None`.
pub async fn try_lock(cfg: &DatabaseConfig, repo_id: Uuid) -> Result<Option<Arc<Client>>> {
    let lock_client = connect_for_lock(cfg).await?;
    let got = try_lock_writer(&lock_client, repo_id).await?;
    if got {
        Ok(Some(lock_client))
    } else {
        Ok(None)
    }
}

/// Block until the repo's advisory lock is acquired, then return the connection
/// holding it.
pub async fn lock_blocking(cfg: &DatabaseConfig, repo_id: Uuid) -> Result<Arc<Client>> {
    let lock_client = connect_for_lock(cfg).await?;
    lock_client
        .execute("SELECT pg_advisory_lock($1)", &[&advisory_key(repo_id)])
        .await?;
    Ok(lock_client)
}

/// Release the advisory lock. Call on the normal completion path; a crash /
/// Ctrl-C releases it automatically when the session ends.
pub async fn unlock(conn: &Client, repo_id: Uuid) -> Result<()> {
    conn.execute("SELECT pg_advisory_unlock($1)", &[&advisory_key(repo_id)])
        .await?;
    Ok(())
}

/// Mark a repo as owed a (re)index. Spec: Muninn.IndexFsm.interrupt.
pub async fn mark_unindexed(client: &Client, repo_id: Uuid) -> Result<()> {
    client
        .execute(
            r#"UPDATE repos SET indexed_at = NULL WHERE id = $1"#,
            &[&repo_id],
        )
        .await?;
    Ok(())
}

/// Set or clear a repo's paused flag. Spec: Muninn.Index.daemonDecision.
pub async fn set_paused(
    client: &impl tokio_postgres::GenericClient,
    repo_id: Uuid,
    paused: bool,
) -> Result<()> {
    client
        .execute(
            r#"UPDATE repos SET paused = $2 FROM (SELECT pg_advisory_xact_lock(hashtextextended($1::uuid::text,771913))) gate WHERE id = $1"#,
            &[&repo_id, &paused],
        )
        .await?;
    Ok(())
}

/// Signal that a foreground job is waiting for the lock. Spec: Muninn.AdvisoryLock preempt.
pub async fn request_preempt(client: &Client, repo_id: Uuid) -> Result<()> {
    client
        .execute(
            r#"UPDATE repos SET preempt_requested = TRUE WHERE id = $1"#,
            &[&repo_id],
        )
        .await?;
    Ok(())
}

/// Clear the preempt flag.
pub async fn clear_preempt(client: &Client, repo_id: Uuid) -> Result<()> {
    client
        .execute(
            r#"UPDATE repos SET preempt_requested = FALSE WHERE id = $1"#,
            &[&repo_id],
        )
        .await?;
    Ok(())
}

/// Whether a foreground job has requested preemption.
pub async fn is_preempt_requested(client: &Client, repo_id: Uuid) -> Result<bool> {
    let row = client
        .query_opt(
            r#"SELECT preempt_requested FROM repos WHERE id = $1"#,
            &[&repo_id],
        )
        .await?;
    Ok(row.map(|r| r.get::<_, bool>(0)).unwrap_or(false))
}

// ---- helpers ----------------------------------------------------------------

fn row_to_repo(row: Row) -> Result<Repo> {
    Ok(Repo {
        id: row.try_get("id")?,
        path: row.try_get("path")?,
        name: row.try_get("name")?,
        indexed_at: row.try_get::<_, Option<DateTime<Utc>>>("indexed_at")?,
        ever_indexed: row.try_get("ever_indexed")?,
        embedding_dim: row.try_get::<_, i32>("embedding_dim")? as u32,
        preempt_requested: row.try_get("preempt_requested")?,
        paused: row.try_get("paused")?,
    })
}
