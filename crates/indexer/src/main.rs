mod events;
mod logging;
mod watcher;

use clap::Parser;
use muninn_core::{
    config::GlobalConfig,
    db::{self, watcher_pool::Pool},
    embeddings::{expected_dimension, make_backend},
    pipeline::index_repo,
    store,
    types::{BatchOutcome, IndexState},
};
use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::Mutex;
use tokio::task::JoinHandle;
use uuid::Uuid;

/// A running watcher's task handle plus the (exclude, vendor) glob lists it was
/// started with. A change to either list restarts the watcher so a stale list
/// can't mis-exclude or mis-classify changed files.
type WatcherEntry = (
    JoinHandle<()>,
    (Vec<String>, Vec<String>, u64, usize, Option<u64>),
);

#[derive(Parser)]
#[command(name = "muninn-index", about = "muninn indexer daemon", version)]
struct Cli {}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    // Public preparation is fatal below. Family errors must stay local to the job.
    let _cli = Cli::parse();
    let repeated_events = logging::RepeatedEvents::default();
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("info")),
        )
        .with_ansi(false)
        .event_format(repeated_events.clone())
        .with_writer(std::io::stderr)
        .init();
    let summary_task = repeated_events.start_summaries();

    let cfg = GlobalConfig::load()?;
    // Self-apply migrations on startup: the daemon may come up (launchd/systemd)
    // before any CLI command has migrated the DB, and every scan SELECTs the
    // current repo columns. Idempotent. Spec: schema is current before queries.
    let pool = Pool::new(&cfg.database)?;
    let mut migrate_client = loop {
        match pool.acquire().await {
            Ok(client) => break client,
            Err(error) => {
                tracing::warn!("database unavailable at startup: {error:#}");
                tokio::select! {
                    _ = tokio::time::sleep(std::time::Duration::from_secs(1)) => {}
                    _ = tokio::signal::ctrl_c() => return Ok(()),
                }
            }
        }
    };
    db::run_migrations(migrate_client.client()).await?;
    migrate_client.recycle();
    tokio::spawn(muninn_mcp::requests::recover(cfg.clone(), pool.clone()));
    tracing::info!("muninn-index started — watching all repos registered in the database");

    // Map from repo_id to the running watcher task handle and the exclude
    // glob list it was started with. Storing the handle lets us abort the
    // watcher before a full reindex; storing the exclude list lets us detect
    // config changes and restart the watcher so newly-excluded paths stop
    // being re-indexed by a stale watcher after a foreground CLI reindex.
    let mut watched: HashMap<Uuid, WatcherEntry> = HashMap::new();
    let mut vector_workers = HashMap::new();
    // Track repos with a reindex in flight to prevent duplicate spawns.
    let reindexing: Arc<Mutex<std::collections::HashSet<Uuid>>> =
        Arc::new(Mutex::new(std::collections::HashSet::new()));

    let mut prepared = std::collections::HashSet::new();
    loop {
        let result = tokio::select! {
            result = scan_and_dispatch(
                &cfg, &pool, &mut prepared, &mut watched, &reindexing, &mut vector_workers,
            ) => result,
            _ = tokio::signal::ctrl_c() => break,
        };
        if let Err(error) = result {
            prepared.clear();
            tracing::warn!("registry scan interrupted: {error:#}");
            tokio::select! {
                _ = tokio::time::sleep(std::time::Duration::from_secs(1)) => continue,
                _ = tokio::signal::ctrl_c() => break,
            }
        }
        tokio::select! {
            _=wait_for_dispatch(pool.wake())=>{},
            _=tokio::signal::ctrl_c()=>break,
        }
    }
    summary_task.abort();
    repeated_events.flush_stderr();
    Ok(())
}

async fn wait_for_dispatch(wake: &tokio::sync::Notify) {
    tokio::select! {
        _=wake.notified()=>{},
        _=tokio::time::sleep(std::time::Duration::from_secs(60))=>{},
    }
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;
    #[tokio::test]
    async fn notifications_dispatch_promptly_and_coalesce() {
        let wake = tokio::sync::Notify::new();
        wake.notify_one();
        wake.notify_one();
        let timeout = std::time::Duration::from_millis(25);
        tokio::time::timeout(timeout, wait_for_dispatch(&wake))
            .await
            .unwrap();
        assert!(tokio::time::timeout(timeout, wait_for_dispatch(&wake))
            .await
            .is_err());
    }
}

/// Query the repos table and dispatch watcher / reindex tasks as needed.
async fn scan_and_dispatch(
    cfg: &GlobalConfig,
    pool: &Pool,
    prepared: &mut std::collections::HashSet<Uuid>,
    watched: &mut HashMap<Uuid, WatcherEntry>,
    reindexing: &Arc<Mutex<std::collections::HashSet<Uuid>>>,
    vector_workers: &mut HashMap<Uuid, tokio::task::JoinHandle<()>>,
) -> anyhow::Result<()> {
    let mut lease = pool.acquire().await?;
    let client = lease.client();
    let repos = store::list_repos(client).await?;

    // WatchedSubsetOfLive: abort and evict watcher handles for repos that are no
    // longer registered. Without this, an unregistered repo's watcher keeps
    // running and tries to write into a dropped chunks table.
    let live_ids: std::collections::HashSet<Uuid> = repos.iter().map(|r| r.id).collect();
    prepared.retain(|id| live_ids.contains(id));
    vector_workers.retain(|id, worker| {
        if !live_ids.contains(id) {
            worker.abort();
        }
        live_ids.contains(id) && !worker.is_finished()
    });
    watched.retain(|id, (handle, _)| {
        if live_ids.contains(id) {
            true
        } else {
            handle.abort();
            tracing::info!("evicted watcher for unregistered repo {}", id);
            false
        }
    });

    for repo in repos {
        // Yield to queued tickets and workers, even with just one slot.
        // A lost transport is one outage, not a failure of every repository.
        anyhow::ensure!(!lease.client().is_closed(), "registry connection closed");
        lease.recycle();
        lease = pool.acquire().await?;
        let client = lease.client();
        match muninn_core::family_store::retire_if_missing(client, repo.id).await {
            Ok(muninn_core::family_store::MissingState::Retired) => {
                if let Some(worker) = vector_workers.remove(&repo.id) {
                    worker.abort();
                }
                if let Some((handle, _)) = watched.remove(&repo.id) {
                    handle.abort();
                }
                tracing::info!("retired missing repository {} ({})", repo.path, repo.id);
                continue;
            }
            Ok(muninn_core::family_store::MissingState::Pending) => {
                if let Some(worker) = vector_workers.remove(&repo.id) {
                    worker.abort();
                }
                if let Some((handle, _)) = watched.remove(&repo.id) {
                    handle.abort();
                }
                continue;
            }
            Ok(muninn_core::family_store::MissingState::Present) => {}
            Err(error) => {
                tracing::warn!("cannot check missing repository {}: {}", repo.id, error);
            }
        }
        // Paused repos are skipped entirely — no reindex, no watcher — without
        // dropping data. If a watcher is running for a now-paused repo, evict it.
        // Spec: Muninn.Index.daemonDecision (paused → Skip).
        if repo.paused {
            if let Some(worker) = vector_workers.remove(&repo.id) {
                worker.abort();
            }
            if let Some((handle, _)) = watched.remove(&repo.id) {
                handle.abort();
                tracing::info!("paused {} — stopped its watcher", repo.path);
            }
            continue;
        }

        let root = match muninn_core::family_policy::runtime::root(
            client,
            repo.id,
            std::path::Path::new(&repo.path),
        )
        .await
        {
            Ok(path) => path,
            Err(e) => {
                tracing::warn!("cannot resolve family root {}: {}", repo.id, e);
                continue;
            }
        };
        let repo_path = root.as_path();

        let (eff, policy) = match muninn_core::family_policy::runtime::config(
            client, repo.id, repo_path, cfg,
        )
        .await
        {
            Ok(value) => value,
            Err(e) => {
                if let Some((handle, _)) = watched.remove(&repo.id) {
                    handle.abort();
                }
                tracing::warn!("skipping {}: {}", repo.path, e);
                continue;
            }
        };
        if policy.as_ref().is_some_and(|p| !p.indexing_enabled) {
            if let Some(worker) = vector_workers.remove(&repo.id) {
                worker.abort();
            }
            if let Some((handle, _)) = watched.remove(&repo.id) {
                handle.abort();
            }
            continue;
        }
        let signature = (
            eff.exclude.clone(),
            eff.vendor.clone(),
            eff.watcher.debounce_ms,
            eff.embeddings.batch_size,
            policy.as_ref().map(|p| p.revision),
        );
        let repo_dim = expected_dimension(&eff.embeddings);

        // DimFrozen check: stored dimension must match configured backend.
        if repo.embedding_dim as usize != repo_dim {
            tracing::error!(
                "repo {} stored embedding_dim {} but configured backend yields {}; \
                 unregister + re-index to switch backends",
                repo.path,
                repo.embedding_dim,
                repo_dim
            );
            continue;
        }

        // Finish the entire family template before even inspecting the vector
        // backlog. A failed family remains absent and retries next scan.
        if !prepared.contains(&repo.id) {
            let schema = store::repo_schema(repo.id);
            if let Err(error) = db::run_repo_migrations(client, &schema).await {
                if client.is_closed() {
                    return Err(error);
                }
                tracing::error!(%schema, "family upgrade deferred: {error:#}");
                // A failed upgrade may have changed session state.
                drop(lease);
                lease = pool.acquire().await?;
                continue;
            }
            prepared.insert(repo.id);
        }

        // Provider latency must not delay attaching the watcher or dispatching
        // work for other families. Keep one active vector batch per family.
        if !vector_workers.contains_key(&repo.id) {
            match store::has_pending_embeddings(client, repo.id).await {
                Ok(true) => {
                    let pool = pool.clone();
                    let embeddings = eff.embeddings.clone();
                    let id = repo.id;
                    let path = repo.path.clone();
                    let revision = policy.as_ref().map(|p| p.revision);
                    let task = tokio::spawn(async move {
                        let mut cursor = None;
                        let mut notes = revision;
                        let mut code = true;
                        let mut embedder = None;
                        while code || notes.is_some() {
                            let mut lease = match pool.acquire().await {
                                Ok(lease) => lease,
                                Err(error) => {
                                    tracing::warn!(%path, %error, "cannot connect vector worker");
                                    return;
                                }
                            };
                            let embedder =
                                embedder.get_or_insert_with(|| make_backend(&embeddings));
                            let mut clean = true;
                            if let Some(revision) = notes {
                                let previous = cursor;
                                match muninn_core::knowledge::retry_note(
                                    lease.client(),
                                    id,
                                    revision,
                                    repo_dim,
                                    embedder.as_ref(),
                                    &mut cursor,
                                )
                                .await
                                {
                                    Ok(false) => notes = None,
                                    Ok(true) => (),
                                    Err(error) => {
                                        clean = false;
                                        if cursor == previous {
                                            notes = None;
                                        }
                                        tracing::warn!(%path, %error, "note vector remains pending");
                                    }
                                }
                            }
                            if !code {
                                if clean {
                                    lease.recycle();
                                }
                                continue;
                            }
                            let batch = muninn_core::pipeline::backfill_once(
                                lease.client(),
                                id,
                                embedder.as_ref(),
                                repo_dim,
                            );
                            match tokio::time::timeout(std::time::Duration::from_secs(60), batch)
                                .await
                            {
                                Ok(Ok(0)) => code = false,
                                Ok(Ok(count)) => {
                                    tracing::info!(%path, count, "resolved pending vector rows")
                                }
                                Ok(Err(error)) => {
                                    clean = false;
                                    tracing::warn!(%path, %error, "vector backfill failed");
                                    code = false;
                                }
                                Err(_) => {
                                    clean = false;
                                    tracing::warn!(%path, "vector batch timed out and remains pending");
                                    code = false;
                                }
                            }
                            if clean {
                                lease.recycle();
                            }
                        }
                    });
                    vector_workers.insert(id, task);
                }
                Ok(false) => {}
                Err(error) => {
                    tracing::warn!(path=%repo.path, %error, "cannot inspect pending vectors")
                }
            }
        }

        if repo.indexed_at.is_none() {
            if !repo.ever_indexed && policy.is_none() {
                // Freshly registered, never indexed. Daemon never first-indexes;
                // the user must run `muninn add` (foreground). Spec:
                // Muninn.IndexFsm.DaemonNeverFirstIndexes.
                continue;
            }

            // A foreground job is waiting for this repo. Do not start a background
            // reindex we'd only have to yield — the foreground job will index it.
            // Spec: Muninn.IndexFsm foreground priority.
            if repo.preempt_requested {
                tracing::debug!(
                    "repo {} has a foreground waiter — leaving it for the CLI",
                    repo.path
                );
                continue;
            }

            // Was indexed before; `muninn reindex --background` reset indexed_at.
            // Skip if a reindex is already in flight for this process.
            if reindexing.lock().await.contains(&repo.id) {
                continue;
            }

            // Abort the watcher if one is running, to prevent it from racing
            // with index_repo (both would delete-and-reinsert chunks).
            if let Some((handle, _)) = watched.remove(&repo.id) {
                handle.abort();
                tracing::info!("paused watcher for {} to run full reindex", repo.path);
            }

            reindexing.lock().await.insert(repo.id);
            let embedder: Arc<dyn muninn_core::embeddings::EmbeddingBackend> =
                Arc::from(make_backend(&eff.embeddings));
            let batch_size = eff.embeddings.batch_size;
            let exclude = eff.exclude.clone();
            let vendor = eff.vendor.clone();
            let repo_id = repo.id;
            let repo_path_owned = repo_path.to_path_buf();
            let repo_path_str = repo.path.clone();
            let reindexing2 = Arc::clone(reindexing);
            let pool = pool.clone();
            tokio::spawn(async move {
                let job = async {
                    let mut writer = pool.acquire().await?;
                    if !store::try_lock_writer(writer.client(), repo_id).await? {
                        writer.recycle();
                        return Ok::<(), anyhow::Error>(());
                    }
                    // Admission may have queued behind a foreground build.
                    let active=writer.client().query_opt(
                        "SELECT 1 FROM public.repos WHERE id=$1 AND indexed_at IS NULL AND retired_at IS NULL AND NOT paused AND NOT preempt_requested",
                        &[&repo_id]).await?.is_some();
                    if !active {
                        store::unlock(writer.client(), repo_id).await?;
                        writer.recycle();
                        return Ok(());
                    }
                    let finished = {
                        // Run the index while polling the preempt flag every 10 s. If a
                        // foreground job requests the lock, abort (drop the index future)
                        // and yield by releasing the advisory lock — the foreground job's
                        // blocking acquire then wakes. Spec: Muninn.AdvisoryLock.
                        let index_fut = index_repo(
                            writer.client(),
                            repo_id,
                            &repo_path_owned,
                            embedder,
                            batch_size,
                            repo_dim,
                            &exclude,
                            &vendor,
                            |_, _, _| {},
                        );
                        tokio::pin!(index_fut);
                        let mut ticker = tokio::time::interval(std::time::Duration::from_secs(10));
                        ticker.tick().await; // consume the immediate first tick

                        loop {
                            tokio::select! {
                                r = &mut index_fut => break Some(r),
                                _ = ticker.tick() => {
                                    if let Ok(Some(mut poll)) = pool.spare().await {
                                        match store::is_preempt_requested(poll.client(),repo_id).await {
                                            Ok(preempt)=>{poll.recycle(); if preempt {break None;}},
                                            Err(error)=>tracing::warn!(%error,"preempt check failed"),
                                        }
                                    }
                                }
                            }
                        }
                    };
                    if let Some(result) = finished {
                        let (outcome, skips) = result?;
                        store::unlock(writer.client(), repo_id).await?;
                        if outcome == BatchOutcome::SomeSucceeded {
                            tracing::warn!(
                                "reindex of {} completed with {} files skipped",
                                repo_path_str,
                                skips.len()
                            );
                        } else {
                            tracing::info!("reindex of {} complete", repo_path_str);
                        }
                        store::notify_repos_changed(writer.client()).await?;
                        writer.recycle();
                    } else {
                        // Dropping the writer closes the locked session and rolls
                        // back any in-flight transaction before another borrower.
                        tracing::info!("yielded {} to a waiting foreground job", repo_path_str);
                    }
                    Ok(())
                };
                if let Err(error) = job.await {
                    tracing::error!("reindex of {} failed: {error:#}", repo_path_str);
                }
                reindexing2.lock().await.remove(&repo_id);
            });
            continue;
        }

        // start watcher if not already watching, or restart it if the
        // exclude/vendor config has changed.
        if let Some((handle, running_globs)) = watched.get(&repo.id) {
            if !handle.is_finished() && *running_globs == signature {
                continue; // watcher is running with the correct exclude+vendor config
            }
            let finished = handle.is_finished();
            handle.abort();
            watched.remove(&repo.id);
            if finished {
                tracing::info!("restarting exited watcher for {}", repo.path);
            } else {
                tracing::info!(
                    "restarting watcher for {} (watcher policy changed)",
                    repo.path
                );
            }
        }

        // DaemonMayWatch: a foreground/CLI reindex sets indexed_at = NULL for its
        // whole duration, so reaching here (indexed_at set) means no index holds
        // the lock; it is safe to attach a watcher.
        tracing::info!("starting watcher for {}", repo.path);

        let embedder: Arc<dyn muninn_core::embeddings::EmbeddingBackend> =
            Arc::from(make_backend(&eff.embeddings));
        let debounce = eff.watcher.debounce_ms;
        let batch_size = eff.embeddings.batch_size;
        let exclude = eff.exclude.clone();
        let vendor = eff.vendor.clone();
        let id = repo.id;
        let repo_path_owned = repo_path.to_path_buf();
        let initial_state = Arc::new(Mutex::new(IndexState::Watching));
        let pool = pool.clone();
        let configured = policy.is_some();

        let handle = tokio::spawn(async move {
            if let Err(e) = watcher::watch_repo(
                pool,
                configured,
                id,
                repo_path_owned,
                embedder,
                debounce,
                initial_state,
                batch_size,
                repo_dim,
                exclude,
                vendor,
            )
            .await
            {
                tracing::error!("watcher error for {}: {:#}", id, e);
            }
        });

        watched.insert(repo.id, (handle, signature));
    }
    anyhow::ensure!(!lease.client().is_closed(), "registry connection closed");
    lease.recycle();
    Ok(())
}

#[cfg(test)]
mod tests;
