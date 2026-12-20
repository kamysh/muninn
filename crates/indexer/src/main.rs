mod logging;
mod watcher;

use clap::Parser;
use muninn_core::{
    config::GlobalConfig,
    db,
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
    db::exit_on_migration_failure();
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
    let mut migrate_client = loop {
        match db::connect_with_app_name(&cfg.database, "muninn-index-migrate").await {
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
    db::run_migrations(&mut migrate_client).await?;
    drop(migrate_client);

    // Dedicated connection for LISTEN/NOTIFY.
    // The spawned task drives the connection; notifications arrive via the channel.
    // Combined with the 60 s fallback poll, no notifications are permanently lost.
    let (mut client, mut listen_client, mut notify_rx) = loop {
        match reconnect_dispatch(&cfg).await {
            Ok(connections) => break connections,
            Err(error) => {
                tracing::warn!("database unavailable at startup: {error:#}");
                tokio::select! {
                    _ = tokio::time::sleep(std::time::Duration::from_secs(1)) => {}
                    _ = tokio::signal::ctrl_c() => return Ok(()),
                }
            }
        }
    };

    tokio::spawn(muninn_mcp::requests::recover(cfg.clone()));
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

    // Initial scan
    scan_and_dispatch(
        &cfg,
        &mut client,
        &mut watched,
        &reindexing,
        &mut vector_workers,
    )
    .await;

    let mut notifications_open = true;
    loop {
        if client.is_closed() || !notifications_open || listen_client.is_closed() {
            for (_, (handle, _)) in watched.drain() {
                handle.abort();
            }
            match reconnect_dispatch(&cfg).await {
                Ok((new_client, new_listener, new_rx)) => {
                    client = new_client;
                    listen_client = new_listener;
                    notify_rx = new_rx;
                    notifications_open = true;
                    tracing::info!("database connections restored");
                    scan_and_dispatch(
                        &cfg,
                        &mut client,
                        &mut watched,
                        &reindexing,
                        &mut vector_workers,
                    )
                    .await;
                }
                Err(error) => {
                    tracing::warn!("database reconnect failed: {error:#}");
                    tokio::select! {
                        _ = tokio::time::sleep(std::time::Duration::from_secs(1)) => {}
                        _ = tokio::signal::ctrl_c() => break,
                    }
                }
            }
            continue;
        }
        tokio::select! {
            _ = wait_for_dispatch(&mut notify_rx, &mut notifications_open) => {}
            _ = wait_for_closed_client(&client) => {}
            _ = tokio::signal::ctrl_c() => {
                tracing::info!("shutting down");
                break;
            }
        }
        scan_and_dispatch(
            &cfg,
            &mut client,
            &mut watched,
            &reindexing,
            &mut vector_workers,
        )
        .await;
    }

    summary_task.abort();
    repeated_events.flush_stderr();
    Ok(())
}

async fn wait_for_closed_client(client: &tokio_postgres::Client) {
    while !client.is_closed() {
        tokio::time::sleep(std::time::Duration::from_secs(1)).await;
    }
}

async fn reconnect_dispatch(
    cfg: &GlobalConfig,
) -> anyhow::Result<(
    tokio_postgres::Client,
    tokio_postgres::Client,
    tokio::sync::mpsc::UnboundedReceiver<tokio_postgres::Notification>,
)> {
    let client = db::connect_with_app_name(&cfg.database, "muninn-index").await?;
    let (listener, rx) = db::connect_listener(&cfg.database).await?;
    listener
        .batch_execute("LISTEN muninn_repos_changed; LISTEN muninn_family_policy_changed")
        .await?;
    Ok((client, listener, rx))
}

/// A closed receiver stays ready forever; remove it from the select rather
/// than repeatedly waking the dispatcher (and logging the same failure).
async fn wait_for_dispatch<T>(
    rx: &mut tokio::sync::mpsc::UnboundedReceiver<T>,
    notifications_open: &mut bool,
) {
    tokio::select! {
        msg = rx.recv(), if *notifications_open => {
            if msg.is_some() {
                tracing::debug!("received repository change notification");
            } else {
                *notifications_open = false;
                tracing::warn!("LISTEN channel closed — reconnecting");
            }
        }
        _ = tokio::time::sleep(std::time::Duration::from_secs(60)) => {
            tracing::debug!("60 s poll tick");
        }
    }
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;

    #[tokio::test]
    async fn closed_notifications_trigger_reconnect() {
        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel::<()>();
        drop(tx);
        let mut open = true;
        tokio::time::timeout(
            std::time::Duration::from_millis(25),
            wait_for_dispatch(&mut rx, &mut open),
        )
        .await
        .unwrap();
        assert!(!open);
        // Subsequent dispatcher iterations also wait instead of re-logging.
        assert!(tokio::time::timeout(
            std::time::Duration::from_millis(25),
            wait_for_dispatch(&mut rx, &mut open),
        )
        .await
        .is_err());
    }

    #[tokio::test]
    async fn notifications_still_dispatch_promptly() {
        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        tx.send(()).unwrap();
        let mut open = true;
        tokio::time::timeout(
            std::time::Duration::from_secs(1),
            wait_for_dispatch(&mut rx, &mut open),
        )
        .await
        .unwrap();
        assert!(open);
    }
}

/// Query the repos table and dispatch watcher / reindex tasks as needed.
async fn scan_and_dispatch(
    cfg: &GlobalConfig,
    client: &mut tokio_postgres::Client,
    watched: &mut HashMap<Uuid, WatcherEntry>,
    reindexing: &Arc<Mutex<std::collections::HashSet<Uuid>>>,
    vector_workers: &mut HashMap<Uuid, tokio::task::JoinHandle<()>>,
) {
    let repos = match store::list_repos(client).await {
        Ok(r) => r,
        Err(e) => {
            tracing::error!("failed to list repos: {}", e);
            return;
        }
    };

    // WatchedSubsetOfLive: abort and evict watcher handles for repos that are no
    // longer registered. Without this, an unregistered repo's watcher keeps
    // running and tries to write into a dropped chunks table.
    let live_ids: std::collections::HashSet<Uuid> = repos.iter().map(|r| r.id).collect();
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

        // Provider latency must not delay attaching the watcher or dispatching
        // work for other families. Keep one active vector batch per family.
        if !vector_workers.contains_key(&repo.id) {
            match store::has_pending_embeddings(client, repo.id).await {
                Ok(true) => {
                    let embedder = make_backend(&eff.embeddings);
                    let database = cfg.database.clone();
                    let id = repo.id;
                    let path = repo.path.clone();
                    let revision = policy.as_ref().map(|p| p.revision);
                    let task = tokio::spawn(async move {
                        let mut writer = match db::connect_with_app_name(
                            &database,
                            "muninn-index-vectors",
                        )
                        .await
                        {
                            Ok(writer) => writer,
                            Err(error) => {
                                tracing::warn!(%path, %error, "cannot connect vector worker");
                                return;
                            }
                        };
                        let mut cursor = None;
                        let mut notes = revision;
                        let mut code = true;
                        while code || notes.is_some() {
                            if let Some(revision) = notes {
                                let previous = cursor;
                                match muninn_core::knowledge::retry_note(
                                    &mut writer,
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
                                        if cursor == previous {
                                            notes = None;
                                        }
                                        tracing::warn!(%path, %error, "note vector remains pending");
                                    }
                                }
                            }
                            if !code {
                                continue;
                            }
                            let batch = muninn_core::pipeline::backfill_once(
                                &mut writer,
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
                                    tracing::warn!(%path, %error, "vector backfill failed");
                                    code = false;
                                }
                                Err(_) => {
                                    tracing::warn!(%path, "vector batch timed out and remains pending");
                                    code = false;
                                }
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

            // IndexingPre: acquire the repo's advisory lock as the background
            // holder. If someone else holds it, skip — they will NOTIFY when done.
            let lock_conn = match store::try_lock(&cfg.database, repo.id).await {
                Ok(Some(conn)) => conn,
                Ok(None) => {
                    tracing::debug!(
                        "repo {} lock held by another process — skipping reindex this cycle",
                        repo.path
                    );
                    continue;
                }
                Err(e) => {
                    tracing::error!("try_lock for {}: {}", repo.path, e);
                    continue;
                }
            };

            // Spawn background full reindex. After success, notify the daemon so
            // it re-scans and re-attaches the watcher.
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
            let db_cfg = cfg.database.clone();
            tokio::spawn(async move {
                // Open a dedicated client for this background reindex task.
                let mut index_client =
                    match db::connect_with_app_name(&db_cfg, "muninn-index-reindex").await {
                        Ok(c) => c,
                        Err(e) => {
                            tracing::error!(
                                "failed to open reindex client for {}: {}",
                                repo_path_str,
                                e
                            );
                            reindexing2.lock().await.remove(&repo_id);
                            return;
                        }
                    };

                // Bring this repo's schema current via kryzhen before touching its
                // table — covers repos registered on an older version of the schema
                // template. Done as its own short &mut borrow, before index_repo
                // (which only needs &Client and runs concurrently with the preempt
                // polling loop below).
                if let Err(e) = db::run_repo_migrations(
                    &mut index_client,
                    &muninn_core::store::repo_schema(repo_id),
                )
                .await
                {
                    tracing::error!("schema backfill for {} failed: {:#}", repo_path_str, e);
                    reindexing2.lock().await.remove(&repo_id);
                    return;
                }

                // Run the index while polling the preempt flag every 10 s. If a
                // foreground job requests the lock, abort (drop the index future)
                // and yield by releasing the advisory lock — the foreground job's
                // blocking acquire then wakes. Spec: Muninn.AdvisoryLock.
                let index_fut = index_repo(
                    &mut index_client,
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

                let finished = loop {
                    tokio::select! {
                        r = &mut index_fut => break Some(r),
                        _ = ticker.tick() => {
                            match store::is_preempt_requested(&lock_conn, repo_id).await {
                                Ok(true) => break None,
                                Ok(false) => {}
                                Err(e) => tracing::warn!(
                                    "preempt check failed for {}: {}",
                                    repo_id,
                                    e
                                ),
                            }
                        }
                    }
                };

                match finished {
                    Some(result) => {
                        if let Err(e) = store::unlock(&lock_conn, repo_id).await {
                            tracing::warn!("unlock for {} failed: {}", repo_path_str, e);
                        }
                        match result {
                            Ok((outcome, skips)) => {
                                if outcome == BatchOutcome::SomeSucceeded {
                                    tracing::warn!(
                                        "reindex of {} completed with {} files skipped",
                                        repo_path_str,
                                        skips.len()
                                    );
                                } else {
                                    tracing::info!("reindex of {} complete", repo_path_str);
                                }
                                // mark_indexed was called inside index_repo; now notify
                                // so the daemon re-scans and re-attaches the watcher.
                                if let Err(e) = store::notify_repos_changed(&lock_conn).await {
                                    tracing::warn!(
                                        "reindex of {} complete but notify failed: {}",
                                        repo_path_str,
                                        e
                                    );
                                }
                            }
                            Err(e) => tracing::error!("reindex of {} failed: {}", repo_path_str, e),
                        }
                    }
                    None => {
                        // Preempted by a foreground job. The index future is dropped
                        // at scope end (cancelled). Release the advisory lock so the
                        // waiting foreground job acquires it; leave preempt_requested
                        // set so the daemon's scan guard does not re-grab before the
                        // foreground job clears it on acquire.
                        if let Err(e) = store::unlock(&lock_conn, repo_id).await {
                            tracing::warn!("unlock (yield) for {} failed: {}", repo_path_str, e);
                        }
                        tracing::info!("yielded {} to a waiting foreground job", repo_path_str);
                    }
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
        let db_cfg = cfg.database.clone();

        let handle = tokio::spawn(async move {
            // Open a dedicated client for this watcher task.
            let watcher_client =
                match db::connect_with_app_name(&db_cfg, "muninn-index-watcher").await {
                    Ok(c) => c,
                    Err(e) => {
                        tracing::error!("failed to open watcher client: {}", e);
                        return;
                    }
                };
            if let Err(e) = watcher::watch_repo(
                Arc::new(watcher_client),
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
}

#[cfg(test)]
mod tests;
