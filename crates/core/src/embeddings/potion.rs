//! Bounded reader for the published, unquantized Potion Base 32M snapshot.
//! An open file pins the inode. The OS shares cached pages between processes.
//! Do not borrow a 'static slice from a file that another process can truncate.
use super::{LOCAL_DIM, LOCAL_MODEL};
use anyhow::{ensure, Context, Result};
use hf_hub::{api::sync::ApiBuilder, Cache, Repo, RepoType};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use tokenizers::Tokenizer;

const REVISION: &str = "1e5a03f8eeb2c98b928fbbd846f22f816360919f";
const TOKENIZER: &str = "7d75cbc54318138807c401b0f0c9721117c628b39de8e8e0edb6cb17e0ee7d18";
const TENSOR: &str = "99f6c33204c9231a7391871b7a3c91409b532c8f587a9ea44fc282303d8dec28";
const ROWS: usize = 63091;
const STRIDE: usize = LOCAL_DIM * size_of::<f32>();
// This snapshot has one F32 tensor, immediately after its 8+80 byte header.
// The digest pins the shape, offsets, dtype and absence of weights/mapping.
const OFFSET: u64 = 88;

pub(super) struct Potion {
    tokenizer: Tokenizer,
    unknown: Option<u32>,
    char_limit: usize,
    weights: Mutex<File>,
    checks: Vec<[u8; 32]>,
}

fn assets(cache: Cache) -> Result<(PathBuf, PathBuf)> {
    let repo = Repo::with_revision(LOCAL_MODEL.into(), RepoType::Model, REVISION.into());
    for local in [cache.repo(repo.clone()), cache.model(LOCAL_MODEL.into())] {
        if let (Some(t), Some(w)) = (local.get("tokenizer.json"), local.get("model.safetensors")) {
            if w.parent()
                .and_then(Path::file_name)
                .is_some_and(|name| name == REVISION)
            {
                return Ok((t, w));
            }
        }
    }
    ensure!(
        std::env::var_os("HF_HUB_OFFLINE").is_none(),
        "local Potion model missing in offline mode"
    );
    let remote = ApiBuilder::from_cache(cache).build()?.repo(repo);
    Ok((
        remote.get("tokenizer.json")?,
        remote.get("model.safetensors")?,
    ))
}

impl Potion {
    pub(super) fn open(dir: Option<PathBuf>) -> Result<Self> {
        let cache = dir
            .or_else(|| std::env::var_os("HF_HUB_CACHE").map(PathBuf::from))
            .map_or_else(Cache::from_env, Cache::new);
        let (tokenizer, weights) = assets(cache)?;
        Self::load(&tokenizer, &weights)
    }

    fn load(tokenizer: &Path, weights: &Path) -> Result<Self> {
        let data = std::fs::read(tokenizer)?;
        ensure!(
            format!("{:x}", Sha256::digest(&data)) == TOKENIZER,
            "unexpected Potion tokenizer"
        );
        let tokenizer = Tokenizer::from_bytes(&data).map_err(|e| anyhow::anyhow!("{e}"))?;
        let spec: serde_json::Value = serde_json::from_slice(&data)?;
        let unknown = spec["model"]["unk_token"]
            .as_str()
            .map(|s| tokenizer.token_to_id(s).context("unknown token missing"))
            .transpose()?;
        let mut lengths: Vec<_> = tokenizer.get_vocab(false).keys().map(|s| s.len()).collect();
        lengths.sort_unstable();
        let char_limit = 512 * lengths[lengths.len() / 2];

        let weights = File::open(weights)?;
        ensure!(
            weights.metadata()?.len() == OFFSET + (ROWS * STRIDE) as u64,
            "invalid Potion tensor size"
        );
        let mut reader = BufReader::new(&weights);
        let mut digest = Sha256::new();
        let mut header = [0; OFFSET as usize];
        reader.read_exact(&mut header)?;
        digest.update(header);
        let mut checks = Vec::with_capacity(ROWS);
        let mut row = [0; STRIDE];
        for _ in 0..ROWS {
            reader.read_exact(&mut row)?;
            digest.update(row);
            checks.push(Sha256::digest(row).into());
        }
        ensure!(
            format!("{:x}", digest.finalize()) == TENSOR,
            "unexpected Potion weights"
        );
        Ok(Self {
            tokenizer,
            unknown,
            char_limit,
            weights: Mutex::new(weights),
            checks,
        })
    }

    pub(super) fn encode(&self, texts: &[String]) -> Result<Vec<Vec<f32>>> {
        let mut result = Vec::with_capacity(texts.len());
        for batch in texts.chunks(1024) {
            let inputs: Vec<String> = batch
                .iter()
                .map(|s| {
                    let end = s
                        .char_indices()
                        .nth(self.char_limit)
                        .map_or(s.len(), |(i, _)| i);
                    s[..end].to_owned()
                })
                .collect();
            let encodings = self
                .tokenizer
                .encode_batch_fast(inputs, false)
                .map_err(|e| anyhow::anyhow!("{e}"))?;
            for encoding in encodings {
                let ids = encoding
                    .get_ids()
                    .iter()
                    .copied()
                    .filter(|&id| Some(id) != self.unknown)
                    .take(512);
                result.push(self.pool(ids)?);
            }
        }
        Ok(result)
    }

    fn pool(&self, ids: impl Iterator<Item = u32>) -> Result<Vec<f32>> {
        let mut sum = vec![0f32; LOCAL_DIM];
        let mut n = 0usize;
        let mut row = [0; STRIDE];
        let mut file = self
            .weights
            .lock()
            .map_err(|_| anyhow::anyhow!("weight reader unavailable"))?;
        for token in ids {
            let id = token as usize;
            let expected = self.checks.get(id).context("invalid Potion token")?;
            file.seek(SeekFrom::Start(OFFSET + (id * STRIDE) as u64))?;
            file.read_exact(&mut row)?;
            let actual: [u8; 32] = Sha256::digest(row).into();
            ensure!(actual == *expected, "Potion weight changed during use");
            for (s, bytes) in sum.iter_mut().zip(row.as_chunks::<4>().0) {
                *s += f32::from_le_bytes(*bytes);
            }
            n += 1;
        }
        drop(file);
        for value in &mut sum {
            *value /= n.max(1) as f32;
        }
        let norm = sum.iter().map(|x| x * x).sum::<f32>().sqrt().max(1e-12);
        for value in &mut sum {
            *value /= norm;
        }
        Ok(sum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_and_short_rows_fail() -> Result<()> {
        use std::io::Write;
        let file = tempfile::tempfile()?;
        file.set_len(OFFSET + STRIDE as u64)?;
        let mut writer = file.try_clone()?;
        let model = Potion {
            tokenizer: Tokenizer::new(tokenizers::models::wordlevel::WordLevel::default()),
            unknown: None,
            char_limit: 512,
            weights: Mutex::new(file),
            checks: vec![Sha256::digest([0; STRIDE]).into()],
        };
        assert!(model.pool([0].into_iter()).is_ok());
        writer.seek(SeekFrom::Start(OFFSET))?;
        writer.write_all(&[1])?;
        assert!(model.pool([0].into_iter()).is_err());
        writer.set_len(OFFSET)?;
        assert!(model.pool([0].into_iter()).is_err());
        assert!(model.pool([1].into_iter()).is_err());
        Ok(())
    }

    #[test]
    #[ignore = "requires the cached Potion reference model"]
    fn reference_equivalence() -> Result<()> {
        let cache = Cache::from_env();
        let (tokenizer, weights) = assets(cache)?;
        let model = Potion::load(&tokenizer, &weights)?;
        let reference = model2vec_rs::model::StaticModel::from_pretrained(
            weights.parent().unwrap(),
            None,
            Some(true),
            None,
        )?;
        let mut cases = vec![
            "".into(),
            "fn main() { π(); }".into(),
            "[UNK] 🦀 [UNK]".into(),
            "repeat ".repeat(1200),
            "мир 你好 ∀ ℕ".repeat(1000),
        ];
        cases.extend((0..1025).map(|i| format!("fn search_{i}() {{ rank(rank(x), y) }}")));
        assert_eq!(model.encode(&cases)?, reference.encode(&cases));
        Ok(())
    }
}
