use crate::events::Subscription;
use anyhow::Result;
use muninn_core::db::watcher_pool::Pool;
use muninn_core::embeddings::EmbeddingBackend;
use muninn_core::pipeline::{build_excludes, index_file};
use muninn_core::types::{HolderKind, IndexState, Tier};
use notify::RecursiveMode;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::mpsc;
use tokio::sync::Mutex;
use uuid::Uuid;

const AUDIT_INTERVAL: Duration = Duration::from_secs(300);

struct AuditSchedule {
    next: tokio::time::Instant,
}

impl AuditSchedule {
    fn select(
        &self,
        changed: Option<Vec<PathBuf>>,
        now: tokio::time::Instant,
    ) -> Option<Vec<PathBuf>> {
        if now >= self.next {
            None
        } else {
            changed
        }
    }

    fn completed(&mut self, full: bool, success: bool, now: tokio::time::Instant) {
        if full && success {
            self.next = now + AUDIT_INTERVAL;
        }
    }
}

// Client, ids, embedder, debounce, shared state and config knobs — all distinct
// concerns; bundling them into a struct would not improve clarity.
#[allow(clippy::too_many_arguments)]
pub async fn watch_repo(
    pool: Pool,
    configured: bool,
    repo_id: Uuid,
    repo_path: PathBuf,
    embedder: Arc<dyn EmbeddingBackend>,
    debounce_ms: u64,
    state: Arc<Mutex<IndexState>>,
    embed_batch_size: usize,
    expected_dim: usize,
    exclude: Vec<String>,
    vendor: Vec<String>,
) -> Result<()> {
    if configured
        || muninn_core::repo_resolver::discover_git_checkout(&repo_path)
            .await?
            .is_some_and(|g| g.root == repo_path)
    {
        return watch_family(
            pool,
            repo_id,
            repo_path,
            embedder,
            debounce_ms,
            embed_batch_size,
            expected_dim,
            exclude,
            vendor,
        )
        .await;
    }

    let overrides = build_excludes(&repo_path, &exclude);
    let vendor_overrides = build_excludes(&repo_path, &vendor);

    let (tx, mut rx) = mpsc::channel::<PathBuf>(256);

    let overflow = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut watcher = Subscription::new(&repo_path, RecursiveMode::Recursive, tx, overflow.clone());
    watcher.watch(&repo_path)?;
    tracing::info!("watching {} for changes", repo_path.display());

    let debounce = Duration::from_millis(debounce_ms);

    loop {
        let Some(first) = rx.recv().await else { break };
        let mut batch = vec![first];

        // Transition to Stale (changes detected, not yet reindexed)
        // detectChange: Watching → Stale  (or Stale → Stale on failed-batch re-entry)
        {
            let mut s = state.lock().await;
            debug_assert!(
                *s == IndexState::Watching || *s == IndexState::Stale,
                "detectChange: expected Watching or Stale, got {:?}",
                *s
            );
            *s = IndexState::Stale;
        }

        // collect more events within the debounce window
        let _ = tokio::time::timeout(debounce, async {
            while let Some(p) = rx.recv().await {
                batch.push(p);
            }
        })
        .await;

        batch.sort();
        batch.dedup();

        // reindexStale: Stale → Indexing
        {
            let mut s = state.lock().await;
            debug_assert!(
                *s == IndexState::Stale,
                "reindexStale: expected Stale, got {:?}",
                *s
            );
            // The watcher is the daemon; its reindex always holds the lock as Bg.
            *s = IndexState::Indexing(HolderKind::Bg);
        }

        let mut lease = pool.acquire().await?;
        if overflow.swap(false, std::sync::atomic::Ordering::AcqRel) {
            muninn_core::pipeline::index_repo(
                lease.client(),
                repo_id,
                &repo_path,
                embedder.clone(),
                embed_batch_size,
                expected_dim,
                &exclude,
                &vendor,
                |_, _, _| {},
            )
            .await?;
            lease.recycle();
            *state.lock().await = IndexState::Watching;
            continue;
        }
        let mut clean = true;
        let mut any_succeeded = false;
        for path in batch {
            let is_git_internal = path.components().any(|c| c.as_os_str() == ".git");
            let is_excluded = path
                .strip_prefix(&repo_path)
                .map(|rel| muninn_core::pipeline::path_excluded(&overrides, rel))
                .unwrap_or(false);
            if is_git_internal || is_excluded {
                continue;
            }

            if path.is_file() {
                // Classify the changed file: Tier 2 if it matches the vendor
                // override, else Tier 1. Spec: Muninn.Config.classify.
                let tier = path
                    .strip_prefix(&repo_path)
                    .map(|rel| {
                        if muninn_core::pipeline::path_excluded(&vendor_overrides, rel) {
                            Tier::Tier2
                        } else {
                            Tier::Tier1
                        }
                    })
                    .unwrap_or(Tier::Tier1);
                match index_file(
                    lease.client(),
                    repo_id,
                    &path,
                    embedder.as_ref(),
                    1500,
                    embed_batch_size,
                    expected_dim,
                    tier,
                )
                .await
                {
                    Ok(()) => any_succeeded = true,
                    Err(e) => {
                        clean = false;
                        tracing::warn!("incremental index error for {}: {}", path.display(), e)
                    }
                }
            } else {
                let fp = path.to_string_lossy();
                let tx = muninn_core::maintenance::ordinary_write(lease.client(), repo_id).await?;
                muninn_core::store::delete_file_chunks(tx.client(), repo_id, fp.as_ref()).await?;
                muninn_core::graph::delete_file_symbols(tx.client(), repo_id, fp.as_ref()).await?;
                tx.commit().await?;
                any_succeeded = true;
            }
        }

        if clean {
            lease.recycle();
        }
        // BatchOutcome invariant: finishIndex (Indexing → Indexed) requires at
        // least one file successfully processed. A totally-failed batch stays Stale.
        if any_succeeded {
            // finishIndex: Indexing → Indexed
            {
                let mut s = state.lock().await;
                debug_assert!(
                    *s == IndexState::Indexing(HolderKind::Bg),
                    "finishIndex: expected Indexing(Bg), got {:?}",
                    *s
                );
                *s = IndexState::Indexed;
            }
        } else {
            tracing::warn!(
                "watcher batch for repo {} had no successes — staying Stale",
                repo_id
            );
            {
                let mut s = state.lock().await;
                debug_assert!(
                    *s == IndexState::Indexing(HolderKind::Bg),
                    "stay-Stale: expected Indexing(Bg), got {:?}",
                    *s
                );
                *s = IndexState::Stale;
            }
            continue;
        }
        // attachWatcher: Indexed → Watching
        {
            let mut s = state.lock().await;
            debug_assert!(
                *s == IndexState::Indexed,
                "attachWatcher: expected Indexed, got {:?}",
                *s
            );
            *s = IndexState::Watching;
        }
    }

    Ok(())
}

// notify 6 restarts the shared FSEvents stream for each registration and
// ignores FSEventStreamStart failures. Register whole trees on macOS.
const FAMILY_MODE: RecursiveMode = if cfg!(target_os = "macos") {
    RecursiveMode::Recursive
} else {
    RecursiveMode::NonRecursive
};

// Index selection is independent. Keep the periodic audit authoritative
// even for generated files explicitly included by a family policy.
fn watch_directories(root: &std::path::Path) -> impl Iterator<Item = PathBuf> {
    ignore::WalkBuilder::new(root)
        .max_depth(matches!(FAMILY_MODE, RecursiveMode::Recursive).then_some(0))
        .standard_filters(false)
        .follow_links(false)
        .filter_entry(|entry| {
            entry.depth() == 0
                || (entry.file_type().is_some_and(|ty| ty.is_dir())
                    && !crate::events::pruned_directory(entry.file_name()))
        })
        .build()
        .filter_map(|entry| match entry {
            Ok(entry) if entry.file_type().is_some_and(|ty| ty.is_dir()) => Some(entry.into_path()),
            Ok(_) => None,
            Err(error) => {
                tracing::warn!("directory watch discovery failed: {error}");
                None
            }
        })
}

/// A family watcher watches available worktrees and Git administrative changes.
/// Periodic discovery catches creation/removal and retries suspended checkouts.
#[allow(clippy::too_many_arguments)]
async fn watch_family(
    pool: Pool,
    repo_id: Uuid,
    root: PathBuf,
    embedder: Arc<dyn EmbeddingBackend>,
    debounce_ms: u64,
    batch: usize,
    dimension: usize,
    exclude: Vec<String>,
    vendor: Vec<String>,
) -> Result<()> {
    let (tx, mut rx) = mpsc::channel::<PathBuf>(1024);
    let overflow = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut watcher = Subscription::with_pruning(
        &root,
        FAMILY_MODE,
        tx,
        overflow.clone(),
        cfg!(target_os = "macos"),
    );
    let mut watched = std::collections::HashSet::new();
    let mut changed: Option<Vec<PathBuf>> = None;
    let mut cache = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .or_else(|| std::env::home_dir().map(|p| p.join(".cache")))
        .map(|p| muninn_core::worktrees::AuditCache::persistent(p.join("muninn/audit")))
        .unwrap_or_default();
    let mut audit = AuditSchedule {
        next: tokio::time::Instant::now(),
    };
    loop {
        let mut lease = pool.acquire().await?;
        // Install watches before scanning so edits during reconciliation are
        // queued for another pass. Failed/missing roots will be retried.
        let refresh = watched.is_empty()
            || audit.next <= tokio::time::Instant::now()
            || changed
                .as_ref()
                .is_none_or(|paths| paths.iter().any(|p| p.is_dir() || watched.contains(p)));
        if refresh {
            let roots = if let Some(git) =
                muninn_core::repo_resolver::discover_git_checkout(&root).await?
            {
                let mut paths = muninn_core::repo_resolver::list_git_worktrees(&git.common_dir)
                    .await?
                    .into_iter()
                    .map(|e| e.path)
                    .collect::<Vec<_>>();
                if !matches!(FAMILY_MODE, RecursiveMode::Recursive)
                    || !paths
                        .iter()
                        .any(|p| git.common_dir.starts_with(p) && p.is_dir())
                {
                    paths.push(git.common_dir);
                }
                paths
            } else {
                vec![root.clone()]
            };
            let mut live = std::collections::HashSet::new();
            for path in roots
                .iter()
                .filter(|root| root.is_dir())
                .flat_map(|p| watch_directories(p))
            {
                if !live.insert(path.clone()) {
                    continue;
                }
                if !watched.contains(&path) {
                    match watcher.watch(&path) {
                        Ok(()) => {
                            watched.insert(path);
                        }
                        Err(e) => {
                            tracing::warn!("cannot watch {}: {}", path.display(), e);
                        }
                    }
                }
            }
            watched.retain(|path| {
                if live.contains(path) {
                    true
                } else {
                    watcher.unwatch(path);
                    false
                }
            });
        }
        let git_family = muninn_core::repo_resolver::discover_git_checkout(&root)
            .await?
            .is_some_and(|g| g.root == root);
        if git_family {
            changed = audit.select(changed, tokio::time::Instant::now());
        }
        let full_audit = changed.is_none();
        let result = if git_family {
            muninn_core::worktrees::AuditCache::reconcile(
                &mut cache,
                lease.client(),
                repo_id,
                &root,
                &exclude,
                &vendor,
                changed.as_deref(),
            )
            .await
        } else {
            muninn_core::pipeline::index_repo(
                lease.client(),
                repo_id,
                &root,
                Arc::clone(&embedder),
                batch,
                dimension,
                &exclude,
                &vendor,
                |_, _, _| {},
            )
            .await
        };
        let mut retry = Vec::new();
        let mut retry_all = false;
        match result {
            Ok((_, skips)) => {
                lease.recycle();
                if skips.is_empty()
                    && (full_audit || changed.as_ref().is_some_and(|paths| !paths.is_empty()))
                {
                    tracing::info!(root = %root.display(), watches = watched.len(), full_audit, "family reconciliation completed");
                }
                if git_family {
                    audit.completed(full_audit, skips.is_empty(), tokio::time::Instant::now());
                }
                for skip in skips {
                    tracing::warn!(
                        "retained index for {}: {}",
                        skip.path.display(),
                        skip.reason
                    );
                    retry.push(skip.path);
                }
            }
            Err(e) => {
                tracing::warn!(root = %root.display(), "family reconciliation failed: {e:#}");
                drop(lease);
                retry_all = true;
                retry.push(root.clone());
            }
        }
        tokio::select! {
            event=rx.recv()=>{
                if let Some(path)=event {retry.push(path);} else {return Ok(());}
                tokio::time::sleep(Duration::from_millis(debounce_ms)).await;
                // Bound each drain so a continuous event stream cannot keep
                // the loop from checking the full-audit deadline.
                while retry.len() < 1024 {
                    match rx.try_recv() {
                        Ok(path) => retry.push(path),
                        Err(_) => break,
                    }
                }
            }
            _=tokio::time::sleep(Duration::from_secs(60))=>{}
            _=tokio::time::sleep_until(audit.next), if audit.next > tokio::time::Instant::now()=>{}
        }
        changed = if retry_all || overflow.swap(false, std::sync::atomic::Ordering::AcqRel) {
            None
        } else {
            Some(retry)
        };
    }
}

#[cfg(test)]
mod audit_tests {
    use super::*;

    #[cfg(target_os = "macos")]
    #[tokio::test]
    #[ignore = "creates and removes 100,000 temporary directories"]
    async fn hundred_thousand_directories_use_one_watch() -> anyhow::Result<()> {
        use std::sync::atomic::{AtomicBool, Ordering};
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        // 100 parent directories, each with 999 children.
        for i in 0..100 {
            let parent = root.join(i.to_string());
            std::fs::create_dir(&parent)?;
            for j in 0..999 {
                std::fs::create_dir(parent.join(j.to_string()))?;
            }
        }
        let roots = watch_directories(&root).collect::<Vec<_>>();
        assert_eq!(roots, vec![root.clone()]);
        let (tx, mut rx) = mpsc::channel(128);
        let lost = Arc::new(AtomicBool::new(false));
        let mut sub = Subscription::with_pruning(&root, FAMILY_MODE, tx, lost.clone(), true);
        sub.watch(&roots[0])?;
        for relative in ["0/0/first.md", "99/998/last.md"] {
            let path = root.join(relative);
            for action in ["create", "edit", "delete"] {
                if action == "delete" {
                    std::fs::remove_file(&path)?;
                } else {
                    std::fs::write(&path, action)?;
                }
                tokio::time::timeout(Duration::from_secs(10), async {
                    loop {
                        if rx.recv().await.expect("open watcher") == path {
                            break;
                        }
                    }
                })
                .await?;
                // A single write can produce multiple notifications.
                tokio::time::sleep(Duration::from_millis(200)).await;
                while rx.try_recv().is_ok() {}
                assert!(!lost.load(Ordering::Acquire));
                println!("100000 directories, 1 watch: {relative} {action} received");
            }
        }
        drop(sub);
        tmp.close()?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn directory_watches_stay_inside_physical_sources() {
        let root = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        for name in [
            "src/nested",
            ".git/refs",
            ".direnv/flake-inputs",
            "target/debug",
            "node_modules/pkg",
        ] {
            std::fs::create_dir_all(root.path().join(name)).unwrap();
        }
        std::os::unix::fs::symlink(outside.path(), root.path().join("alias")).unwrap();
        let dirs: Vec<_> = watch_directories(root.path()).collect();
        if cfg!(target_os = "macos") {
            assert_eq!(dirs, vec![root.path().to_path_buf()]);
            assert!(matches!(FAMILY_MODE, RecursiveMode::Recursive));
            return;
        }
        assert_eq!(dirs.len(), 5);
        assert!(dirs.contains(&root.path().join("src/nested")));
        assert!(dirs.contains(&root.path().join(".git/refs")));
    }

    #[test]
    fn audit_deadline_survives_events_and_failed_audits() {
        let start = tokio::time::Instant::now();
        let mut audit = AuditSchedule { next: start };
        assert!(audit
            .select(Some(vec![PathBuf::from("changed")]), start)
            .is_none());
        audit.completed(true, true, start);
        let event = || Some(vec![PathBuf::from("changed")]);
        assert!(audit
            .select(event(), start + Duration::from_secs(299))
            .is_some());
        assert!(audit
            .select(event(), start + Duration::from_secs(300))
            .is_none());
        audit.completed(true, false, start + Duration::from_secs(300));
        assert!(audit
            .select(event(), start + Duration::from_secs(301))
            .is_none());
        audit.completed(true, true, start + Duration::from_secs(301));
        assert!(audit
            .select(event(), start + Duration::from_secs(302))
            .is_some());
    }
}
