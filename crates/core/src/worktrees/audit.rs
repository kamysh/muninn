//! Evidence for Muninn.AuditReuse. Owned by one watcher, never persisted.
use super::{pipeline::Decision, Scan, SourceFile};
use crate::config::FileLimits;
use std::{
    collections::{BTreeMap, HashMap},
    fs::Metadata,
    path::PathBuf,
};
use uuid::Uuid;

#[derive(Default)]
pub struct AuditCache {
    pub(super) checkouts: HashMap<Uuid, Checkout>,
}

#[derive(Default)]
pub(super) struct Checkout {
    entries: HashMap<String, Entry>,
}

struct Entry {
    stamp: Stamp,
    text: Option<(Uuid, SourceFile)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Stamp {
    device: u64,
    inode: u64,
    length: u64,
    modified: (i64, i64),
    changed: (i64, i64),
    decision: Decision,
    limits: FileLimits,
}

impl Stamp {
    #[cfg(unix)]
    pub(super) fn new(m: &Metadata, decision: Decision, limits: FileLimits) -> Option<Self> {
        use std::os::unix::fs::MetadataExt;
        Some(Self {
            device: m.dev(),
            inode: m.ino(),
            length: m.len(),
            modified: (m.mtime(), m.mtime_nsec()),
            changed: (m.ctime(), m.ctime_nsec()),
            decision,
            limits,
        })
    }

    // Without a change stamp, fall back to the cold path.
    #[cfg(not(unix))]
    pub(super) fn new(_: &Metadata, _: Decision, _: FileLimits) -> Option<Self> {
        None
    }
}

impl Checkout {
    pub(super) fn validate(&mut self, previous: &BTreeMap<String, Uuid>, rebuild: bool) {
        self.entries.retain(|path, entry| {
            !rebuild && entry.text.as_ref().map(|(id, _)| id) == previous.get(path)
        });
    }

    // Outer None means cold. Some(None) is a known non-text input.
    pub(super) fn lookup(&self, path: &str, stamp: Stamp) -> Option<Option<SourceFile>> {
        self.entries
            .get(path)
            .filter(|e| e.stamp == stamp)
            .map(|e| e.text.as_ref().map(|(_, file)| file.clone()))
    }

    pub(super) fn publish(
        &mut self,
        scan: &mut Scan,
        desired: &BTreeMap<String, Uuid>,
        changes: Option<&[(PathBuf, Option<SourceFile>)]>,
    ) {
        if let Some(changes) = changes {
            for (path, _) in changes {
                if let Some(key) = path.to_str() {
                    self.entries.remove(key);
                }
            }
        } else {
            self.entries.clear();
        }
        for file in &mut scan.files {
            if let Some(stamp) = scan.stamps.remove(&file.path) {
                file.source = None;
                self.entries.insert(
                    file.path.clone(),
                    Entry {
                        stamp,
                        text: Some((desired[&file.path], file.clone())),
                    },
                );
            }
        }
        for (path, stamp) in scan.stamps.drain() {
            self.entries.insert(path, Entry { stamp, text: None });
        }
    }
}
