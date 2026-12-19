//! One process-wide inventory. The key and the returned rows are read
//! under the same repeatable-read snapshot as checkout visibility.
use super::*;
use futures::TryStreamExt;
use tokio::sync::Mutex;

const CAPACITY: usize = 224 * 1024 * 1024;
static CACHE: Mutex<Option<Inventory>> = Mutex::const_new(None);

pub async fn clear_vector_cache() {
    *CACHE.lock().await = None;
}

#[derive(PartialEq)]
struct Key {
    family: Uuid,
    checkout: Uuid,
    stamps: Vec<Uuid>,
}

struct Inventory {
    key: Key,
    total: i64,
    pending: i64,
    width: usize,
    units: Vec<(Uuid, f64)>,
    coordinates: Vec<f32>,
}

fn dot(x: &[f32], y: &[f32]) -> f64 {
    x.iter()
        .zip(y)
        .rev()
        .fold(0., |s, (&a, &b)| f64::from(a) * f64::from(b) + s)
}

fn fits(count: usize, width: usize) -> bool {
    let stride = size_of::<(Uuid, f64)>().saturating_add(width.saturating_mul(size_of::<f32>()));
    width > 0 && count <= CAPACITY / stride
}

impl Inventory {
    fn rank(&self, query: &[f32], limit: usize) -> Vec<(Uuid, f64)> {
        let norm = dot(query, query).sqrt();
        let mut scored: Vec<_> = self
            .units
            .iter()
            .zip(self.coordinates.chunks_exact(self.width))
            .filter_map(|(&(id, length), xs)| {
                let score = (dot(query, xs) / (length * norm)).min(1.);
                (score > 0.).then_some((id, score))
            })
            .collect();
        let order = |a: &(Uuid, f64), b: &(Uuid, f64)| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0));
        if scored.len() > limit {
            scored.select_nth_unstable_by(limit, order);
            scored.truncate(limit);
        }
        scored.sort_unstable_by(order);
        scored
    }

    async fn load(tx: &Transaction<'_>, s: &str, key: Key, width: usize) -> Result<Option<Self>> {
        let from=format!("FROM {s}.chunks c JOIN {s}.checkout_file_versions m ON c.file_version=m.version WHERE m.checkout=$1");
        let counts = tx
            .query_one(
                &format!(
                    "SELECT count(*),count(*) FILTER(WHERE embedding_state='pending'),
            count(*) FILTER(WHERE embedding_state='embedded' AND embedding IS NOT NULL) {from}"
                ),
                &[&key.checkout],
            )
            .await?;
        let count = usize::try_from(counts.get::<_, i64>(2))?;
        if !fits(count, width) {
            return Ok(None);
        }
        let mut units = Vec::with_capacity(count);
        let mut coordinates = Vec::with_capacity(count * width);
        let sql=format!("SELECT c.id,c.embedding {from} AND c.embedding_state='embedded' AND c.embedding IS NOT NULL");
        let stream = tx.query_raw(&sql, [&key.checkout]).await?;
        tokio::pin!(stream);
        while let Some(row) = stream.try_next().await? {
            let vector: Vector = row.try_get(1)?;
            let xs = vector.as_slice();
            ensure!(xs.len() == width, "query embedding dimension mismatch");
            let length = dot(xs, xs).sqrt();
            if length > 0. && length.is_finite() {
                units.push((row.try_get(0)?, length));
                coordinates.extend_from_slice(xs);
            }
        }
        Ok(Some(Self {
            key,
            total: counts.get(0),
            pending: counts.get(1),
            width,
            units,
            coordinates,
        }))
    }
}

pub(super) async fn search(
    tx: &Transaction<'_>,
    target: &Target,
    query: &[f32],
    limit: i64,
    exact: bool,
) -> Result<Option<(Vec<(SearchResult, f64)>, SemanticCoverage)>> {
    let s = schema(target.family);
    let available: bool = tx
        .query_one(
            "SELECT to_regclass($1) IS NOT NULL",
            &[&format!("{s}.vector_revision")],
        )
        .await?
        .get(0);
    if !available {
        return Ok(None);
    }
    let stamps:Vec<Uuid>=tx.query_one(&format!("SELECT ARRAY(SELECT token FROM {s}.vector_revision
        WHERE EXISTS(SELECT FROM {s}.checkouts WHERE id=$1 AND registration_state='active' AND indexed_at IS NOT NULL)
        ORDER BY token LIMIT 129)"), &[&target.checkout]).await?.get(0);
    if stamps.is_empty() || stamps.len() > 128 {
        return Ok(None);
    }
    let key = Key {
        family: target.family,
        checkout: target.checkout,
        stamps,
    };
    let mut cache = CACHE.lock().await;
    if cache.as_ref().is_none_or(|old| old.key != key) {
        *cache = None;
        *cache = Inventory::load(tx, &s, key, query.len()).await?;
    }
    let Some(inventory) = cache.as_ref() else {
        return Ok(None);
    };
    ensure!(
        inventory.width == query.len(),
        "query embedding dimension mismatch"
    );
    let usable = inventory.units.len() as i64;
    let coverage = SemanticCoverage {
        total: inventory.total,
        usable,
        pending: inventory.pending,
        waiting: inventory.total - usable - inventory.pending,
        complete: inventory.total == usable,
        exact,
        candidate_count: usable,
    };
    let (ids, scores): (Vec<_>, Vec<_>) = inventory.rank(query, limit as usize).into_iter().unzip();
    drop(cache);
    let found=tx.query(&format!("SELECT c.id,c.file_path,c.start_line,c.end_line,c.content,c.tier,c.embedding_state,
      p.similarity::real AS score FROM unnest($1::uuid[],$2::float8[]) WITH ORDINALITY AS p(id,similarity,n)
      JOIN {s}.chunks c ON c.id=p.id ORDER BY p.n"), &[&ids,&scores]).await?;
    ensure!(
        found.len() == ids.len(),
        "missing cached search result in snapshot"
    );
    Ok(Some((
        rows(target, found)?.into_iter().zip(scores).collect(),
        coverage,
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bounded_inventory_and_right_fold() {
        assert!(fits(100_000, 512));
        assert!(!fits(120_000, 512));
        assert!(!fits(usize::MAX, usize::MAX));
        assert_eq!(dot(&[1., 1e20, -1e20], &[1.; 3]), 1.);
    }
}
