//! Evidence for Muninn.AuditReuse. Only committed, source-free evidence may survive restart.
use super::{pipeline::Decision, Scan, SourceFile, Target, ANALYSIS_REVISION};
use crate::config::FileLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, HashMap},
    fs::Metadata,
    path::PathBuf,
};
use uuid::Uuid;

#[derive(Default)]
pub struct AuditCache {
    directory: Option<PathBuf>,
    pub(super) checkouts: HashMap<Uuid, Checkout>,
}

#[derive(Default)]
pub(super) struct Checkout {
    entries: HashMap<String, Entry>,
    directory: Option<PathBuf>,
    snapshot: Option<Snapshot>,
    dirty: bool,
}

#[derive(Serialize, Deserialize)]
struct Entry {
    stamp: Stamp,
    text: Option<(Uuid, SourceFile)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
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
        let count = self.entries.len();
        self.entries.retain(|path, entry| {
            !rebuild && entry.text.as_ref().map(|(id, _)| id) == previous.get(path)
        });
        self.dirty |= self.entries.len() != count;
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
        // Compare before replacing the table. Avoid rewriting every snapshot on
        // each five-minute inventory. Partial passes wait for a full checkpoint.
        self.dirty |= changes.is_some()
            || self.entries.len() != scan.stamps.len()
            || scan.stamps.iter().any(|(path, stamp)| {
                self.entries.get(path).is_none_or(|e| {
                    e.stamp != *stamp || e.text.as_ref().map(|(id, _)| id) != desired.get(path)
                })
            });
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
        if changes.is_none() && self.dirty {
            if let Some(snapshot) = &self.snapshot {
                match snapshot.save(&self.entries) {
                    Ok(()) => self.dirty = false,
                    Err(error) => tracing::debug!(%error, "audit checkpoint unavailable"),
                }
            }
        }
    }
}

impl AuditCache {
    /// Watchers opt into checkpointing. One-shot operations remain transient.
    pub fn persistent(directory: PathBuf) -> Self {
        Self {
            directory: Some(directory),
            ..Self::default()
        }
    }

    pub(super) fn checkout(&mut self, id: Uuid) -> &mut Checkout {
        self.checkouts.entry(id).or_insert_with(|| Checkout {
            directory: self.directory.clone(),
            ..Checkout::default()
        })
    }
}

struct Snapshot {
    path: PathBuf,
    scope: [u8; 32],
}

impl Checkout {
    pub(super) fn restore(&mut self, target: &Target, storage: &str, rebuild: bool) {
        let Some(directory) = &self.directory else {
            return;
        };
        let scope = Sha256::new()
            .chain_update(b"muninn-audit-v1")
            .chain_update(super::PROJECTED_REVISION)
            .chain_update(ANALYSIS_REVISION)
            .chain_update(target.family.as_bytes())
            .chain_update(target.checkout.as_bytes())
            .chain_update(storage.as_bytes())
            .chain_update([0])
            .chain_update(target.root.as_os_str().as_encoded_bytes())
            .finalize()
            .into();
        if self.snapshot.as_ref().is_some_and(|s| s.scope == scope) {
            return;
        }
        self.entries.clear();
        if directory.starts_with(&target.root) || !directory.is_absolute() {
            self.snapshot = None;
            return;
        }
        let snapshot = Snapshot {
            scope,
            path: directory.join(target.checkout.to_string()),
        };
        if !rebuild {
            self.entries = snapshot.load().unwrap_or_default();
        }
        self.snapshot = Some(snapshot);
    }
}

impl Snapshot {
    // Bind the checksum to the caller's scope, never a scope supplied by disk.
    fn checksum(&self, payload: &[u8]) -> [u8; 32] {
        Sha256::new()
            .chain_update(self.scope)
            .chain_update(payload)
            .finalize()
            .into()
    }

    fn load(&self) -> Option<HashMap<String, Entry>> {
        let bytes = std::fs::read(&self.path).ok()?;
        let (digest, payload) = bytes.split_at_checked(32)?;
        if digest != self.checksum(payload) {
            return None;
        }
        serde_json::from_slice(payload).ok()
    }

    fn save(&self, entries: &HashMap<String, Entry>) -> std::io::Result<()> {
        use std::io::Write;
        let dir = self
            .path
            .parent()
            .expect("checkout snapshot has a directory");
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.recursive(true).create(dir)?;
        let payload = serde_json::to_vec(entries)?;
        let mut temp = tempfile::NamedTempFile::new_in(dir)?;
        temp.write_all(&self.checksum(&payload))?;
        temp.write_all(&payload)?;
        temp.persist(&self.path)?;
        Ok(())
    }
}
