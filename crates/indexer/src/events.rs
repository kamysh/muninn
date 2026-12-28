//! A native watcher owns an OS event queue and (on Linux) a thread.
//! Share registrations, including overlapping worktrees. Never block a native
//! callback waiting for the database or for a registration command to finish.
use notify::{Event, EventKind, RecommendedWatcher, RecursiveMode, Watcher};
use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex, OnceLock,
    },
};
use tokio::sync::mpsc;

struct Sink {
    tx: mpsc::Sender<PathBuf>,
    root: PathBuf,
    lost: Arc<AtomicBool>,
    prune_build_dirs: bool,
}
pub fn pruned_directory(name: &std::ffi::OsStr) -> bool {
    matches!(name.to_str(), Some(".direnv" | "target" | "node_modules"))
}

impl Sink {
    // Match the non-recursive directory walk, relative to this registration.
    // Keep events for the directory entry itself, skipping only descendants.
    fn accepts(&self, key: &Path, path: &Path) -> bool {
        !self.prune_build_dirs
            || !path
                .strip_prefix(key)
                .ok()
                .and_then(Path::parent)
                .is_some_and(|parent| parent.iter().any(pruned_directory))
    }

    fn send(&self, path: &Path) {
        if self.tx.try_send(path.to_owned()).is_err() {
            self.lost.store(true, Ordering::Release);
            let _ = self.tx.try_send(self.root.clone());
        }
    }
}

type Routes = HashMap<PathBuf, Vec<Arc<Sink>>>;

fn route(routes: &Routes, event: notify::Result<Event>, recursive: bool) {
    if let Some(event) = event
        .ok()
        .filter(|event| !event.need_rescan() && !event.paths.is_empty())
    {
        if matches!(
            event.kind,
            EventKind::Create(_) | EventKind::Modify(_) | EventKind::Remove(_)
        ) {
            for path in event.paths {
                for key in path
                    .ancestors()
                    .take(if recursive { usize::MAX } else { 2 })
                {
                    if let Some(sinks) = routes.get(key) {
                        for sink in sinks {
                            if sink.accepts(key, &path) {
                                sink.send(&path);
                            }
                        }
                    }
                }
            }
        }
        return;
    }
    let mut sent = HashSet::new();
    for sink in routes.values().flatten() {
        if sent.insert(Arc::as_ptr(sink)) {
            sink.lost.store(true, Ordering::Release);
            sink.send(&sink.root);
        }
    }
}

struct Hub {
    native: Mutex<Option<RecommendedWatcher>>,
    routes: Arc<Mutex<Routes>>,
    mode: RecursiveMode,
}

pub struct Subscription {
    hub: &'static Hub,
    sink: Arc<Sink>,
    paths: HashSet<PathBuf>,
}

impl Subscription {
    pub fn new(
        root: &Path,
        mode: RecursiveMode,
        tx: mpsc::Sender<PathBuf>,
        lost: Arc<AtomicBool>,
    ) -> Self {
        Self::with_pruning(root, mode, tx, lost, false)
    }

    pub fn with_pruning(
        root: &Path,
        mode: RecursiveMode,
        tx: mpsc::Sender<PathBuf>,
        lost: Arc<AtomicBool>,
        prune_build_dirs: bool,
    ) -> Self {
        static DIRECT: OnceLock<Hub> = OnceLock::new();
        static TREE: OnceLock<Hub> = OnceLock::new();
        let slot = match mode {
            RecursiveMode::Recursive => &TREE,
            RecursiveMode::NonRecursive => &DIRECT,
        };
        let hub = slot.get_or_init(|| Hub {
            native: Mutex::new(None),
            routes: Default::default(),
            mode,
        });
        Self {
            hub,
            sink: Arc::new(Sink {
                tx,
                root: root.to_owned(),
                lost,
                prune_build_dirs,
            }),
            paths: HashSet::new(),
        }
    }

    pub fn watch(&mut self, path: &Path) -> notify::Result<()> {
        if self.paths.contains(path) {
            return Ok(());
        }
        let mut native = self.hub.native.lock().unwrap();
        let mode = self.hub.mode;
        if native.is_none() {
            let routes = self.hub.routes.clone();
            *native = Some(notify::recommended_watcher(move |event| {
                route(
                    &routes.lock().unwrap(),
                    event,
                    matches!(mode, RecursiveMode::Recursive),
                );
            })?);
        }
        let first = {
            let mut routes = self.hub.routes.lock().unwrap();
            let sinks = routes.entry(path.to_owned()).or_default();
            sinks.push(self.sink.clone());
            sinks.len() == 1
        };
        // notify may synchronously wait on the callback thread. The route lock
        // must be free before making either native call.
        if let Err(e) = if first {
            native.as_mut().unwrap().watch(path, mode)
        } else {
            Ok(())
        } {
            self.hub.routes.lock().unwrap().remove(path);
            return Err(e);
        }
        self.paths.insert(path.to_owned());
        Ok(())
    }

    pub fn unwatch(&mut self, path: &Path) {
        if !self.paths.remove(path) {
            return;
        }
        let mut native = self.hub.native.lock().unwrap();
        let mut routes = self.hub.routes.lock().unwrap();
        let sinks = routes.get_mut(path).unwrap();
        sinks.retain(|s| !Arc::ptr_eq(s, &self.sink));
        if sinks.is_empty() {
            routes.remove(path);
            drop(routes);
            let _ = native.as_mut().unwrap().unwatch(path);
        }
    }
}

impl Drop for Subscription {
    fn drop(&mut self) {
        for path in self.paths.clone() {
            self.unwatch(&path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[tokio::test]
    async fn recursive_family_receives_nested_edits_and_filters_build_trees() -> anyhow::Result<()>
    {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        let nested = root.join("src/nested");
        std::fs::create_dir_all(&nested)?;
        let path = nested.join("edit");
        std::fs::write(&path, "before")?;
        let (tx, mut rx) = mpsc::channel(32);
        let mut sub = Subscription::with_pruning(
            &root,
            RecursiveMode::Recursive,
            tx,
            Arc::new(AtomicBool::new(false)),
            true,
        );
        sub.watch(&root)?;
        assert!(sub.sink.accepts(&root, &root.join("target")));
        for dir in [".direnv", "node_modules", "target"] {
            assert!(!sub.sink.accepts(&root, &nested.join(dir).join("build")));
        }
        std::fs::write(&path, "after")?;
        tokio::time::timeout(Duration::from_secs(5), async {
            while let Some(event) = rx.recv().await {
                if event == path {
                    return;
                }
            }
            panic!("watch channel closed");
        })
        .await?;
        Ok(())
    }

    #[tokio::test]
    async fn shared_directories_survive_unsubscribe_and_signal_overflow() -> anyhow::Result<()> {
        // FSEvents delivers canonical paths even when TMPDIR uses /var.
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        let subscribe = || {
            let (tx, rx) = mpsc::channel(1);
            let lost = Arc::new(AtomicBool::new(false));
            let mut sub = Subscription::new(&root, RecursiveMode::NonRecursive, tx, lost.clone());
            sub.watch(&root).unwrap();
            (sub, rx, lost)
        };
        let (first, _, _) = subscribe();
        let (second, mut rx, lost) = subscribe();
        drop(first);
        let path = root.join("edit");
        std::fs::write(&path, "hello")?;
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(5), rx.recv()).await?,
            Some(path.clone())
        );
        second.sink.send(&path);
        second.sink.send(&path);
        assert!(lost.load(Ordering::Acquire));
        Ok(())
    }
}
