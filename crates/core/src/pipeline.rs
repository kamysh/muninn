use crate::{
    embeddings::EmbeddingBackend,
    graph,
    parser::{chunk_file, extract_edges, parse_file, Language},
    store::{delete_file_chunks, upsert_chunk},
    types::{content_sha256, BatchOutcome, EmbeddingState, StructuralEdge, Tier},
};
use anyhow::Result;
use std::path::Path;
use std::sync::Arc;
use tokio_postgres::Client;
use uuid::Uuid;

use crate::config::FileLimits;

pub(crate) enum Input {
    Text(String),
    Binary,
    Oversized,
}

thread_local! {
    static SCRATCH: std::cell::RefCell<[u8; 4096]> = const { std::cell::RefCell::new([0; 4096]) };
}

// Synchronous: the thread-local borrow never spans an await or another file.
pub(crate) fn read_within_limit(path: &Path, limit: u64) -> std::io::Result<Input> {
    let metadata = std::fs::metadata(path)?;
    if !metadata.is_file() || metadata.len() > limit {
        return Ok(Input::Oversized);
    }
    tracing::trace!(path = %path.display(), "reading selected file contents");
    let mut file = std::fs::File::open(path)?;
    SCRATCH.with_borrow_mut(|buf| read_text(&mut file, limit, buf))
}

fn read_text(
    input: &mut impl std::io::Read,
    limit: u64,
    buf: &mut [u8; 4096],
) -> std::io::Result<Input> {
    let mut text = Vec::new();
    let mut valid = 0;
    loop {
        let remaining = limit - text.len() as u64;
        let cap = remaining.saturating_add(1).min(buf.len() as u64) as usize;
        let n = match input.read(&mut buf[..cap]) {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        if n == 0 {
            return Ok(String::from_utf8(text).map_or(Input::Binary, Input::Text));
        }
        if n as u64 > remaining {
            return Ok(Input::Oversized);
        }
        if buf[..n].contains(&0) {
            return Ok(Input::Binary);
        }
        text.extend_from_slice(&buf[..n]);
        // Recheck only the unfinished character from the preceding block.
        match std::str::from_utf8(&text[valid..]) {
            Ok(_) => valid = text.len(),
            Err(e) if e.error_len().is_none() => valid += e.valid_up_to(),
            Err(_) => return Ok(Input::Binary),
        }
    }
}

/// Per-file watchdog for `index_repo`'s inner loop. If a single file's full
/// pipeline (parse + edge extract + chunking + embed + DB writes) takes
/// longer than this, the file is skipped with a structured warning and a
/// `SkipRecord`. End-users can therefore never be silently hung by a single
/// file regardless of the failure mode (parser recursion, embedding stall,
/// network flake, etc.) — this is the file-level analogue of the per-cypher
/// `statement_timeout` in `graph.rs` (see issue #6 for the TypeScript .d.ts
/// parser-hang that motivated this). Spec: `Muninn.Storage` — IsolatedGraph
/// holds vacuously when a file is skipped (no chunks written → no symbols
/// referencing them either).
const FILE_INDEX_TIMEOUT_SECS: u64 = 120;

#[allow(clippy::too_many_arguments)]
pub async fn index_file(
    client: &mut Client,
    repo_id: Uuid,
    path: &Path,
    embedder: &dyn EmbeddingBackend,
    max_chars: usize,
    embed_batch_size: usize,
    expected_dim: usize,
    tier: Tier,
) -> Result<()> {
    let tx = crate::maintenance::ordinary_write(client, repo_id).await?;
    let limits = crate::family_policy::runtime::policy(&tx, repo_id)
        .await?
        .map_or_else(FileLimits::default, |view| view.policy.limits);
    index_file_unlocked(
        tx.client(),
        repo_id,
        path,
        path,
        embedder,
        max_chars,
        embed_batch_size,
        expected_dim,
        tier,
        limits,
    )
    .await?;
    tx.commit().await?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
async fn index_file_unlocked(
    client: &Client,
    repo_id: Uuid,
    path: &Path,
    physical: &Path,
    embedder: &dyn EmbeddingBackend,
    max_chars: usize,
    embed_batch_size: usize,
    expected_dim: usize,
    tier: Tier,
    limits: FileLimits,
) -> Result<()> {
    let file_path = path.to_string_lossy().to_string();
    let input = read_within_limit(physical, limits.selected_bytes)?;
    if matches!(input, Input::Oversized) {
        tracing::warn!(path=%path.display(), limit=limits.selected_bytes,
            "selected file exceeds family byte limit; raise the limit, exclude the path, or reduce the file");
    }
    let Input::Text(source) = input else {
        delete_file_chunks(client, repo_id, &file_path).await?;
        graph::delete_file_symbols(client, repo_id, &file_path).await?;
        return Ok(());
    };

    let structured = source.len() as u64 <= limits.structural_bytes;
    let language = Language::detect_source(&file_path, &source).filter(|_| structured);
    let (chunks, symbols) = prepare_chunks(
        repo_id,
        file_path.clone(),
        source.clone(),
        embedder,
        max_chars,
        embed_batch_size,
        expected_dim,
        tier,
        structured,
    )
    .await?;

    delete_file_chunks(client, repo_id, &file_path).await?;
    graph::delete_file_symbols(client, repo_id, &file_path).await?;
    for chunk in &chunks {
        upsert_chunk(client, chunk).await?;
    }

    let mut range_to_chunk: std::collections::HashMap<(u32, u32), uuid::Uuid> =
        std::collections::HashMap::new();
    let mut name_to_chunk: std::collections::HashMap<String, uuid::Uuid> =
        std::collections::HashMap::new();

    let mut node_inputs: Vec<graph::SymbolNodeInput> = Vec::new();
    for chunk in &chunks {
        if let Some(sym) = symbols.iter().find(|s| s.range.start == chunk.range.start) {
            if language == Some(Language::Agda)
                && range_to_chunk.contains_key(&(sym.range.start, sym.range.end))
            {
                continue;
            }
            node_inputs.push(graph::SymbolNodeInput {
                chunk_id: chunk.id,
                name: sym.name.clone(),
                kind: sym.kind.clone(),
                file_path: file_path.clone(),
                start_line: sym.range.start,
                end_line: sym.range.end,
            });
            range_to_chunk.insert((sym.range.start, sym.range.end), chunk.id);
            name_to_chunk.entry(sym.name.clone()).or_insert(chunk.id);
        }
    }
    graph::upsert_symbol_nodes(client, repo_id, &node_inputs).await?;

    if let Some(lang) = language {
        let known: std::collections::HashSet<String> =
            symbols.iter().map(|s| s.name.clone()).collect();
        let parsed_edges = extract_edges(&symbols, &source, &lang, &known);
        let mut edges: Vec<StructuralEdge> = Vec::new();
        for pe in parsed_edges {
            let from_id = range_to_chunk.get(&(pe.from_range.start, pe.from_range.end));
            let to_id = name_to_chunk.get(&pe.to_name);
            if let (Some(&from), Some(&to)) = (from_id, to_id) {
                edges.push(StructuralEdge {
                    from,
                    to,
                    relation: pe.relation,
                });
            }
        }
        graph::upsert_edges(client, repo_id, &edges).await?;
    }

    Ok(())
}

/// Prepare chunks without changing the database. Shared by ordinary indexing
/// and atomic worktree publication.
#[allow(clippy::too_many_arguments)]
pub(crate) async fn prepare_chunks(
    repo_id: Uuid,
    file_path: String,
    source: String,
    embedder: &dyn EmbeddingBackend,
    max_chars: usize,
    embed_batch_size: usize,
    expected_dim: usize,
    tier: Tier,
    structured: bool,
) -> Result<(Vec<crate::types::Chunk>, Vec<crate::parser::ParsedSymbol>)> {
    let (mut chunks, symbols) =
        prepare_text_chunks(repo_id, &file_path, &source, max_chars, tier, structured);
    if chunks.is_empty() {
        return Ok((chunks, symbols));
    }
    match tier {
        Tier::Tier1 => {
            let batch_size = if embed_batch_size == 0 {
                chunks.len()
            } else {
                embed_batch_size
            };
            for chunk_batch in chunks.chunks_mut(batch_size) {
                let texts: Vec<String> = chunk_batch.iter().map(|c| c.content.clone()).collect();
                let embeddings = embedder.embed(&texts).await?;
                anyhow::ensure!(
                    embeddings.len() == texts.len(),
                    "provider returned the wrong number of embeddings"
                );
                for (c, emb) in chunk_batch.iter_mut().zip(embeddings) {
                    if emb.is_empty()
                        || (emb.len() == expected_dim && !crate::embeddings::usable_vector(&emb))
                    {
                        tracing::warn!(
                            "embedder returned empty vector for chunk in {}; storing without embedding",
                            file_path
                        );
                        c.embedding_state = EmbeddingState::Absent;
                    } else if emb.len() != expected_dim {
                        anyhow::bail!(
                            "ValidStoredEmbedding violation: embedding dimension {} != expected {} \
                             for chunk in {}; switching backends requires unregister + re-index",
                            emb.len(),
                            expected_dim,
                            file_path
                        );
                    } else {
                        c.embedding = Some(emb);
                        c.embedding_state = EmbeddingState::Embedded;
                    }
                }
            }
        }
        Tier::Tier2 => {
            for c in &mut chunks {
                c.embedding_state = EmbeddingState::Pending;
            }
        }
    }
    Ok((chunks, symbols))
}

pub(crate) fn prepare_text_chunks(
    repo_id: Uuid,
    file_path: &str,
    source: &str,
    max_chars: usize,
    tier: Tier,
    structured: bool,
) -> (Vec<crate::types::Chunk>, Vec<crate::parser::ParsedSymbol>) {
    let language = Language::detect_source(file_path, source).filter(|_| structured);
    let symbols = match &language {
        Some(lang) => parse_file(source, *lang).unwrap_or_default(),
        None => vec![],
    };

    let mut chunks = chunk_file(source, &symbols, max_chars);
    for c in &mut chunks {
        c.repo_id = repo_id;
        c.file_path = file_path.to_owned();
        // Tier and content_hash are set for every chunk at index time. The hash
        // lets the daemon dedup identical Tier-2 content during backfill.
        c.tier = tier;
        c.content_hash = Some(content_sha256(&c.content));
    }

    chunks.retain(|c| {
        if c.content.is_empty() {
            tracing::warn!("dropping empty-content chunk in {}", file_path);
            false
        } else {
            true
        }
    });
    (chunks, symbols)
}

/// One file's worth of work for `backfill_structural_edges`, factored out so
/// it can be wrapped in the same per-file timeout `index_repo`'s main loop
/// uses — without it, a single pathological file (dense minified/generated
/// source; see issue #6) can silently stall the whole backfill pass with no
/// per-file protection, unlike every other parse site in the pipeline.
async fn backfill_one_file(
    client: &Client,
    repo_id: Uuid,
    file: &std::path::Path,
    physical: &Path,
    known_ids: &std::collections::HashMap<String, Uuid>,
    known_names: &std::collections::HashSet<String>,
    structural_limit: u64,
) -> Result<()> {
    let file_path = file.to_string_lossy().to_string();
    let Ok(Input::Text(source)) = read_within_limit(physical, structural_limit) else {
        return Ok(());
    };
    let Some(lang) = Language::detect_source(&file_path, &source) else {
        return Ok(());
    };
    let symbols = parse_file(&source, lang).unwrap_or_default();
    if symbols.is_empty() {
        return Ok(());
    }

    // Resolve the caller (`from`) side against this file's own nodes only —
    // the repo-wide `known_ids` map is ambiguous whenever two files define a
    // same-named symbol (e.g. every crate's own `main`), and the caller is
    // always defined in this file.
    let local_ids = graph::symbol_chunk_ids_for_file(client, repo_id, &file_path).await?;
    let range_to_name: std::collections::HashMap<(u32, u32), &str> = symbols
        .iter()
        .map(|s| ((s.range.start, s.range.end), s.name.as_str()))
        .collect();

    let parsed_edges = extract_edges(&symbols, &source, &lang, known_names);
    let mut edges: Vec<StructuralEdge> = Vec::new();
    for pe in parsed_edges {
        let from_id = range_to_name
            .get(&(pe.from_range.start, pe.from_range.end))
            .and_then(|n| local_ids.get(*n));
        let to_id = known_ids.get(&pe.to_name);
        if let (Some(&from), Some(&to)) = (from_id, to_id) {
            edges.push(StructuralEdge {
                from,
                to,
                relation: pe.relation,
            });
        }
    }
    if !edges.is_empty() {
        graph::upsert_edges(client, repo_id, &edges).await?;
    }
    Ok(())
}

/// Second pass over `files`, run once per `index_repo` call after every file
/// has had its own chunks and symbol nodes written. `index_file`'s immediate
/// pass can only resolve CALLS edges within the same file — its `known` set
/// is that file's own symbols, so a function in file A calling one in file B
/// is invisible to A's pass, regardless of walk order. This pass re-parses
/// each file with the now-complete repo-wide name -> chunk_id table as
/// `known`, so cross-file calls resolve, and writes any newly-found edges via
/// the same idempotent MERGE `upsert_edges` already uses.
///
/// Read-only w.r.t. chunks: never re-chunks, re-embeds, or rewrites symbol
/// nodes, only adds edges. Only called from `index_repo` (bulk add/reindex);
/// the daemon's incremental single-file watcher path does not call this — a
/// newly-added cross-file call is only picked up by the next full reindex.
///
/// `on_progress` is called after each file, same `(files_done, total_files,
/// path)` shape as `index_repo`'s — this pass does one extra DB round-trip
/// per source file on top of a full re-parse, so on a large repo it can run
/// long after the main loop's progress bar reaches 100%; without its own
/// progress output that looks indistinguishable from a hang.
async fn backfill_structural_edges(
    client: &Client,
    repo_id: Uuid,
    files: &[(std::path::PathBuf, std::path::PathBuf)],
    on_progress: &impl Fn(usize, usize, &Path),
    structural_limit: u64,
) -> Result<()> {
    let known_ids = graph::all_symbol_chunk_ids(client, repo_id).await?;
    if known_ids.is_empty() {
        return Ok(());
    }
    let known_names: std::collections::HashSet<String> = known_ids.keys().cloned().collect();

    let total = files.len();
    for (i, (file, physical)) in files.iter().enumerate() {
        let work = backfill_one_file(
            client,
            repo_id,
            file,
            physical,
            &known_ids,
            &known_names,
            structural_limit,
        );
        match tokio::time::timeout(
            std::time::Duration::from_secs(FILE_INDEX_TIMEOUT_SECS),
            work,
        )
        .await
        {
            Ok(Ok(())) => {}
            Ok(Err(e)) => {
                tracing::warn!("structural backfill failed for {}: {}", file.display(), e)
            }
            Err(_elapsed) => {
                tracing::warn!(
                    file = %file.display(),
                    timeout_secs = FILE_INDEX_TIMEOUT_SECS,
                    "structural backfill timed out for file — skipping"
                );
            }
        }
        on_progress(i + 1, total, file);
    }
    Ok(())
}

/// A file that failed to index, along with the reason. The reason string is
/// the full anyhow-style cause chain rendered once at skip-time so the CLI
/// can print it later without holding the underlying error.
#[derive(Debug, Clone)]
pub struct SkipRecord {
    pub path: std::path::PathBuf,
    pub reason: String,
}

/// Build an `ignore::overrides::Override` from a layered glob list (relative to
/// `repo_path`). A bare pattern `p` adds `p` to the set (an `ignore`-crate
/// negated glob `!p`, which `path_excluded` reads as "in the set"); a
/// `!p`-prefixed pattern REMOVES a prior match (an `ignore`-crate whitelist glob
/// `p`). Patterns are applied in order, last match wins — so a later `!p` can
/// un-set an earlier `p`. With only these entries the `ignore` crate matches
/// everything by default and only the resolved set is "ignored". Shared by the
/// full-repo walk and the file watcher so both apply identical rules.
pub fn build_excludes(repo_path: &Path, exclude: &[String]) -> ignore::overrides::Override {
    use ignore::overrides::OverrideBuilder;
    let mut builder = OverrideBuilder::new(repo_path);
    for pat in exclude {
        let pat = pat.trim();
        if pat.is_empty() {
            continue;
        }
        // A user `!p` (negation) becomes an ignore-crate WHITELIST glob `p`,
        // which last-match-wins un-sets a prior membership. A bare `p` becomes
        // the ignore-crate negated glob `!p` (membership).
        let entry = match pat.strip_prefix('!') {
            Some(rest) => rest.to_string(),
            None => format!("!{pat}"),
        };
        if let Err(e) = builder.add(&entry) {
            tracing::warn!("ignoring invalid exclude glob {:?}: {}", pat, e);
        }
    }
    builder.build().unwrap_or_else(|e| {
        tracing::warn!(
            "failed to build exclude globset for {}: {}",
            repo_path.display(),
            e
        );
        ignore::overrides::Override::empty()
    })
}

/// Whether `rel` (a path relative to the repo root) is excluded by `overrides`.
///
/// The full-repo walk relies on `WalkBuilder` to prune excluded directories as
/// it descends, so a single `Override::matched` per entry suffices there. The
/// file watcher, however, receives deep paths with no traversal context — and
/// `Override::matched` (unlike `Gitignore::matched_path_or_any_parents`) tests
/// only the exact path, not its ancestors. So a change to `target/debug/x.rs`
/// under a `target/` exclude would slip through. This walks the path's
/// ancestors so a directory exclude correctly covers everything beneath it.
pub fn path_excluded(overrides: &ignore::overrides::Override, rel: &Path) -> bool {
    if overrides.is_empty() {
        return false;
    }
    if overrides.matched(rel, false).is_ignore() {
        return true;
    }
    rel.ancestors()
        .skip(1)
        .take_while(|a| !a.as_os_str().is_empty())
        .any(|ancestor| overrides.matched(ancestor, true).is_ignore())
}

/// The classification of a repo-relative path. Spec: Muninn.Config.Decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Decision {
    /// Matched `exclude` — never indexed.
    Drop,
    /// First-party source: full weight, eager embed.
    Tier1,
    /// Matched `vendor` — indexed but down-weighted and lazily embedded.
    Tier2,
}

/// Classify a repo-relative path against the two glob axes. `exclude` drops first
/// and wins on overlap; `vendor` then classifies survivors as Tier 2; everything
/// else is Tier 1. Both axes use the same last-match-wins / `!`-negation matcher
/// as `build_excludes`. Spec: Muninn.Config.classify.
pub fn classify(repo_root: &Path, exclude: &[String], vendor: &[String], rel: &Path) -> Decision {
    if path_excluded(&build_excludes(repo_root, exclude), rel) {
        return Decision::Drop;
    }
    if path_excluded(&build_excludes(repo_root, vendor), rel) {
        return Decision::Tier2;
    }
    Decision::Tier1
}

/// Index all files in a repo.
///
/// Returns the overall `BatchOutcome` plus a list of files that were skipped
/// (with reasons). The CLI prints this list after its progress bar finishes,
/// since the progress bar's `\r`-redraw would otherwise overwrite any
/// in-flight `tracing::warn!` output. The daemon ignores the list (it relies
/// on the tracing warning that also fires).
///
/// `on_progress` is called after each file with `(files_done, total_files, path)`.
/// Pass `|_, _, _| {}` for no-op (daemon background use).
// Client, ids, embedder, config knobs and a progress callback — all distinct
// concerns; a param struct would obscure more than it clarifies.
#[allow(clippy::too_many_arguments)]
pub async fn index_repo(
    client: &mut Client,
    repo_id: Uuid,
    repo_path: &Path,
    embedder: Arc<dyn EmbeddingBackend>,
    embed_batch_size: usize,
    expected_dim: usize,
    exclude: &[String],
    vendor: &[String],
    on_progress: impl Fn(usize, usize, &Path),
) -> Result<(BatchOutcome, Vec<SkipRecord>)> {
    if crate::repo_resolver::discover_git_checkout(repo_path)
        .await?
        .is_some_and(|g| g.root == repo_path)
    {
        return crate::worktrees::reconcile_family(
            client,
            repo_id,
            repo_path,
            embedder,
            embed_batch_size,
            expected_dim,
            exclude,
            vendor,
            on_progress,
        )
        .await;
    }
    let tx = client.transaction().await?;
    crate::worktrees::lock(&tx, repo_id).await?;
    let generation = crate::maintenance::generation(&tx, repo_id, repo_id).await?;
    let view = crate::family_policy::runtime::lock_policy(&tx, repo_id).await?;
    let selection =
        crate::family_policy::runtime::Selection::new(repo_path, view.as_ref(), exclude, vendor)?;
    let embed_batch_size = view.as_ref().map_or(embed_batch_size, |v| {
        v.policy.embeddings.batch_size as usize
    });
    let result = index_directory(
        tx.client(),
        repo_id,
        repo_path,
        embedder,
        embed_batch_size,
        expected_dim,
        &selection,
        on_progress,
    )
    .await
    .and_then(|result| {
        anyhow::ensure!(
            generation.is_none() || result.1.is_empty(),
            "directory selection refresh incomplete: {:?}",
            result.1
        );
        Ok(result)
    });
    let result = match result {
        Ok(result) => result,
        Err(error) => {
            tx.rollback().await?;
            crate::maintenance::failed(client, repo_id, repo_id, &format!("{error:#}")).await?;
            return Err(error);
        }
    };
    crate::maintenance::complete(&tx, repo_id, repo_id, generation).await?;
    tx.commit().await?;
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
async fn index_directory(
    client: &Client,
    repo_id: Uuid,
    repo_path: &Path,
    embedder: Arc<dyn EmbeddingBackend>,
    embed_batch_size: usize,
    expected_dim: usize,
    selection: &crate::family_policy::runtime::Selection,
    on_progress: impl Fn(usize, usize, &Path),
) -> Result<(BatchOutcome, Vec<SkipRecord>)> {
    let walker = selection.walker(repo_path);
    let limits = selection.limits();
    let mut files = Vec::new();
    let mut skips = Vec::new();
    for entry in walker {
        let entry = entry?;
        if entry.file_type().is_some_and(|t| t.is_symlink()) {
            crate::worktrees::symlinks::visit_files(
                repo_path,
                entry.path().strip_prefix(repo_path)?,
                |path, is_dir| selection.classify(path, is_dir) != Decision::Drop,
                |path, physical| files.push((repo_path.join(path), physical)),
                |path, error| {
                    skips.push(SkipRecord {
                        path: repo_path.join(path),
                        reason: error.to_string(),
                    })
                },
            );
        } else if entry.file_type().is_some_and(|t| t.is_file()) {
            let path = entry.path().to_owned();
            files.push((path.clone(), path));
        }
    }

    let mut keep: Vec<String> = files
        .iter()
        .map(|(path, _)| path.to_string_lossy().into_owned())
        .collect();
    if !skips.is_empty() {
        for old in crate::store::file_paths_not_in(client, repo_id, &keep).await? {
            if skips
                .iter()
                .any(|skip| Path::new(&old).starts_with(&skip.path))
            {
                keep.push(old);
            }
        }
    }

    let total = files.len();
    let mut done = 0usize;
    let mut any_succeeded = false;

    for (file, physical) in &files {
        // Survivors of the exclude-pruned walk: Tier 2 if the vendor override
        // matches, else Tier 1. Spec: Muninn.Config.classify.
        let rel = file.strip_prefix(repo_path).unwrap_or(file);
        let tier = if selection.classify(rel, false) == Decision::Tier2 {
            Tier::Tier2
        } else {
            Tier::Tier1
        };
        let work = index_file_unlocked(
            client,
            repo_id,
            file,
            physical,
            embedder.as_ref(),
            1500,
            embed_batch_size,
            expected_dim,
            tier,
            limits,
        );
        match tokio::time::timeout(
            std::time::Duration::from_secs(FILE_INDEX_TIMEOUT_SECS),
            work,
        )
        .await
        {
            Ok(Ok(())) => any_succeeded = true,
            Ok(Err(e)) => {
                let reason = format!("{:#}", e);
                tracing::warn!("skipping {}: {}", file.display(), reason);
                skips.push(SkipRecord {
                    path: file.clone(),
                    reason,
                });
            }
            Err(_elapsed) => {
                let reason = format!(
                    "file index timed out after {FILE_INDEX_TIMEOUT_SECS}s — likely \
                     pathological parser recursion (see issue #6). Skipped; chunks \
                     and symbols for this file are absent."
                );
                tracing::warn!(
                    file = %file.display(),
                    timeout_secs = FILE_INDEX_TIMEOUT_SECS,
                    "file index timed out — skipping"
                );
                skips.push(SkipRecord {
                    path: file.clone(),
                    reason,
                });
            }
        }
        done += 1;
        on_progress(done, total, file);
    }

    let any_failed = !skips.is_empty();
    if any_succeeded || files.is_empty() {
        let orphans = crate::store::file_paths_not_in(client, repo_id, &keep).await?;
        for path in &orphans {
            crate::graph::delete_file_symbols(client, repo_id, path).await?;
        }
        crate::store::prune_chunks_not_in(client, repo_id, &keep).await?;
        if any_succeeded {
            backfill_structural_edges(
                client,
                repo_id,
                &files,
                &on_progress,
                limits.structural_bytes,
            )
            .await?;
        }

        crate::store::mark_indexed(client, repo_id).await?;
        let outcome = if any_failed {
            BatchOutcome::SomeSucceeded
        } else {
            BatchOutcome::AllSucceeded
        };
        Ok((outcome, skips))
    } else {
        tracing::error!(
            "repo {}: all {} files failed to index — not marking as indexed",
            repo_id,
            files.len()
        );
        Err(anyhow::anyhow!(
            "BatchOutcome: no files were successfully indexed in repo {}",
            repo_id
        ))
    }
}

/// Max distinct contents embedded per backfill pass — bounds one daemon tick.
const BACKFILL_BATCH: i64 = 128;

/// Drain one batch of the repo's Tier-2 embedding backlog: embed each UNIQUE
/// pending content once and fan the vector out to matching unlocked chunks.
/// A zero update count ends this worker even if locked rows remain pending.
/// The daemon checks for remaining work on its next tick. Spec: Muninn.IndexFsm
/// .EmbedStep (Pending → Embedded; only ever advances pending chunks).
pub async fn backfill_once(
    client: &mut Client,
    repo_id: Uuid,
    embedder: &dyn EmbeddingBackend,
    expected_dim: usize,
) -> Result<usize> {
    let groups = crate::store::pending_content_groups(client, repo_id, BACKFILL_BATCH).await?;
    if groups.is_empty() {
        return Ok(0);
    }
    let texts: Vec<String> = groups.iter().map(|(_, c)| c.clone()).collect();
    let embeddings = embedder.embed(&texts).await?;
    anyhow::ensure!(
        embeddings.len() == groups.len(),
        "provider returned the wrong number of embeddings"
    );
    let mut valid = Vec::with_capacity(groups.len());
    for ((hash, content), emb) in groups.into_iter().zip(embeddings) {
        anyhow::ensure!(
            emb.is_empty() || emb.len() == expected_dim,
            "backfill embedding dimension {} != {expected_dim} in family {repo_id}",
            emb.len()
        );
        let vector = crate::embeddings::usable_vector(&emb).then_some(emb);
        valid.push((hash, content, vector));
    }
    Ok(crate::store::set_embeddings_for_contents(client, repo_id, valid).await? as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_rejection_stops_at_the_deciding_block() {
        let mut scratch = [0; 4096];
        for (offset, byte) in [(0, 0x89), (4095, 0), (4096, 0), (8100, 0xff)] {
            let mut bytes = vec![b'x'; 1024 * 1024];
            bytes[offset] = byte;
            let mut reader = std::io::Cursor::new(bytes);
            assert!(matches!(
                read_text(&mut reader, u64::MAX, &mut scratch).unwrap(),
                Input::Binary
            ));
            assert_eq!(reader.position(), ((offset / 4096 + 1) * 4096) as u64);
        }
    }

    #[test]
    fn text_boundaries_and_growth() {
        let mut scratch = [0; 4096];
        for split in 1..=3 {
            let text = "x".repeat(4096 - split) + "🦀";
            let len = text.len() as u64;
            let read = |mut bytes: &[u8], limit, scratch: &mut [u8; 4096]| {
                read_text(&mut bytes, limit, scratch).unwrap()
            };
            assert!(matches!(read(text.as_bytes(), len, &mut scratch),Input::Text(s) if s == text));
            assert!(matches!(
                read(&text.as_bytes()[..4096], len, &mut scratch),
                Input::Binary
            ));
            assert!(matches!(
                read(text.as_bytes(), len - 1, &mut scratch),
                Input::Oversized
            ));
        }
    }

    fn ov(globs: &[&str]) -> ignore::overrides::Override {
        let v: Vec<String> = globs.iter().map(|s| s.to_string()).collect();
        build_excludes(Path::new("/repo"), &v)
    }

    fn cls(exclude: &[&str], vendor: &[&str], rel: &str) -> Decision {
        let ex: Vec<String> = exclude.iter().map(|s| s.to_string()).collect();
        let vn: Vec<String> = vendor.iter().map(|s| s.to_string()).collect();
        classify(Path::new("/repo"), &ex, &vn, Path::new(rel))
    }

    #[test]
    fn classify_exclude_wins_over_vendor() {
        // A path matching both axes is dropped (exclude wins).
        assert_eq!(cls(&["**/x/**"], &["**/x/**"], "x/a.js"), Decision::Drop);
    }

    #[test]
    fn classify_vendor_then_tier1() {
        assert_eq!(
            cls(&[], &["**/node_modules/**"], "node_modules/p/i.js"),
            Decision::Tier2
        );
        assert_eq!(
            cls(&[], &["**/node_modules/**"], "src/main.rs"),
            Decision::Tier1
        );
    }

    #[test]
    fn classify_negation_reclaims_tier1() {
        // vendor matches target/, but a repo `!` negation un-sets it → Tier 1.
        assert_eq!(
            cls(&[], &["**/target/**", "!**/target/**"], "target/x.rs"),
            Decision::Tier1
        );
    }

    #[test]
    fn classify_unmatched_is_tier1() {
        assert_eq!(cls(&[], &[], "src/lib.rs"), Decision::Tier1);
    }

    #[test]
    fn empty_excludes_index_everything() {
        let o = ov(&[]);
        assert!(!path_excluded(&o, Path::new("src/main.rs")));
        assert!(!path_excluded(&o, Path::new("node_modules/pkg/index.js")));
    }

    #[test]
    fn dir_exclude_covers_descendants() {
        let o = ov(&["target/"]);
        assert!(path_excluded(&o, Path::new("target/debug/build/x.rs")));
        assert!(path_excluded(&o, Path::new("target/foo")));
        assert!(!path_excluded(&o, Path::new("src/lib.rs")));
        assert!(!path_excluded(
            &o,
            Path::new("node_modules/left-pad/index.js")
        ));
    }

    #[test]
    fn glob_exclude_matches_files() {
        let o = ov(&["**/*.min.js"]);
        assert!(path_excluded(&o, Path::new("web/static/app.min.js")));
        assert!(!path_excluded(&o, Path::new("web/static/app.js")));
    }

    #[test]
    fn multiple_patterns_combine() {
        let o = ov(&["target/", "dist/", "**/*.lock"]);
        assert!(path_excluded(&o, Path::new("target/x")));
        assert!(path_excluded(&o, Path::new("dist/bundle.js")));
        assert!(path_excluded(&o, Path::new("a/b/Cargo.lock")));
        assert!(!path_excluded(&o, Path::new("src/main.rs")));
    }

    #[test]
    fn blank_patterns_ignored() {
        let o = ov(&["", "   "]);
        assert!(!path_excluded(&o, Path::new("anything.rs")));
    }
}
