//! One process-wide inventory. The key and the returned rows are read
//! under the same repeatable-read snapshot as checkout visibility.
use super::*;
use futures::TryStreamExt;
use std::collections::HashMap;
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

struct View {
    key: Key,
    total: i64,
    pending: i64,
    members: Vec<usize>,
}

type Generation = (Uuid, Uuid);

struct Inventory {
    family: Uuid,
    width: usize,
    units: Vec<(Generation, f64)>,
    coordinates: Vec<f32>,
    views: Vec<View>,
}

pub(super) fn dot(x: &[f32], y: &[f32]) -> f64 {
    x.iter()
        .zip(y)
        .rev()
        .fold(0., |s, (&a, &b)| f64::from(a) * f64::from(b) + s)
}

fn fits(count: usize, width: usize) -> bool {
    let stride = (size_of::<(Generation, f64)>() + 2 * size_of::<usize>())
        .saturating_add(width.saturating_mul(size_of::<f32>()));
    width > 0 && count <= CAPACITY / stride
}

impl Inventory {
    fn rank(&self, view: &View, query: &[f32], limit: usize) -> Vec<(Uuid, f64)> {
        let norm = dot(query, query).sqrt();
        // Interleave independent passages. Each accumulator still visits
        // coordinates from last to first, with a separate f64 product and sum.
        let mut scored = Vec::with_capacity(view.members.len());
        let (blocks, remainder) = view.members.as_chunks::<4>();
        let row = |i: usize| &self.coordinates[i * self.width..(i + 1) * self.width];
        let mut emit = |i: usize, product: f64| {
            let ((id, _), length) = self.units[i];
            let score = (product / (length * norm)).min(1.);
            if score > 0. {
                scored.push((id, score));
            }
        };
        for block in blocks {
            let [a, b, c, d] = [row(block[0]), row(block[1]), row(block[2]), row(block[3])];
            let mut sums = [0.; 4];
            for n in (0..query.len()).rev() {
                let q = f64::from(query[n]);
                sums[0] += q * f64::from(a[n]);
                sums[1] += q * f64::from(b[n]);
                sums[2] += q * f64::from(c[n]);
                sums[3] += q * f64::from(d[n]);
            }
            for (&i, sum) in block.iter().zip(sums) {
                emit(i, sum);
            }
        }
        for &i in remainder {
            emit(i, dot(query, row(i)));
        }
        let order = |a: &(Uuid, f64), b: &(Uuid, f64)| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0));
        if scored.len() > limit {
            scored.select_nth_unstable_by(limit, order);
            scored.truncate(limit);
        }
        scored.sort_unstable_by(order);
        scored
    }

    fn new(family: Uuid, width: usize) -> Self {
        Self {
            family,
            width,
            units: vec![],
            coordinates: vec![],
            views: vec![],
        }
    }

    // A manifest owns membership and coverage. Only immutable rows may
    // survive a revision change. Eviction never changes the requested set.
    fn retain_rows(&mut self, wanted: &HashMap<Generation, usize>) {
        self.views.clear();
        let mut dst = 0;
        for src in 0..self.units.len() {
            if wanted.contains_key(&self.units[src].0) {
                self.units[dst] = self.units[src];
                self.coordinates
                    .copy_within(src * self.width..(src + 1) * self.width, dst * self.width);
                dst += 1;
            }
        }
        self.units.truncate(dst);
        self.coordinates.truncate(dst * self.width);
    }

    async fn refresh(&mut self, tx: &Transaction<'_>, s: &str, key: Key) -> Result<bool> {
        self.views.retain(|v| v.key.stamps == key.stamps);
        let from=format!("FROM {s}.chunks c JOIN {s}.checkout_file_versions m ON c.file_version=m.version WHERE m.checkout=$1");
        let eligible = "embedding_state='embedded' AND embedding IS NOT NULL";
        let counts = tx
            .query_one(
                &format!(
                    "SELECT count(*),count(*) FILTER(WHERE embedding_state='pending'),
             count(*) FILTER(WHERE {eligible}) {from}"
                ),
                &[&key.checkout],
            )
            .await?;
        let count = usize::try_from(counts.get::<_, i64>(2))?;
        if !fits(count, self.width) {
            return Ok(false);
        }
        let mut wanted = HashMap::with_capacity(count);
        let sql = format!("SELECT c.id,c.vector_generation {from} AND {eligible}");
        let stream = tx.query_raw(&sql, [&key.checkout]).await?;
        tokio::pin!(stream);
        while let Some(row) = stream.try_next().await? {
            wanted.insert((row.try_get(0)?, row.try_get(1)?), usize::MAX);
        }
        ensure!(wanted.len() == count, "inconsistent vector manifest");
        let shared = self
            .units
            .iter()
            .filter(|(key, _)| wanted.contains_key(key))
            .count();
        let missing = count - shared;
        if !fits(self.units.len() + missing, self.width) {
            self.retain_rows(&wanted);
        }
        for (i, (identity, _)) in self.units.iter().enumerate() {
            if let Some(slot) = wanted.get_mut(identity) {
                *slot = i;
            }
        }
        self.units.reserve_exact(missing);
        self.coordinates.reserve_exact(missing * self.width);
        if missing > 0 {
            let ids: Vec<_> = wanted
                .iter()
                .filter_map(|(&(id, _), &i)| (i == usize::MAX).then_some(id))
                .collect();
            let sql =
                format!("SELECT id,vector_generation,embedding FROM {s}.chunks WHERE id=ANY($1)");
            let rows = tx.query_raw(&sql, [&ids]).await?;
            tokio::pin!(rows);
            while let Some(row) = rows.try_next().await? {
                let identity = (row.try_get(0)?, row.try_get(1)?);
                let vector: Vector = row.try_get(2)?;
                let xs = vector.as_slice();
                ensure!(xs.len() == self.width, "query embedding dimension mismatch");
                let slot = wanted
                    .get_mut(&identity)
                    .ok_or_else(|| anyhow::anyhow!("unexpected vector generation"))?;
                *slot = self.units.len();
                self.units.push((identity, dot(xs, xs).sqrt()));
                self.coordinates.extend_from_slice(xs);
            }
        }
        let mut members = Vec::with_capacity(count);
        for i in wanted.into_values() {
            ensure!(i < self.units.len(), "missing vector in snapshot");
            let length = self.units[i].1;
            if length > 0. && length.is_finite() {
                members.push(i);
            }
        }
        members.sort_unstable();
        if self.views.len() == 2 {
            self.views.remove(0);
        }
        self.views.push(View {
            key,
            total: counts.get(0),
            pending: counts.get(1),
            members,
        });
        Ok(true)
    }
}

pub(super) async fn ranked(
    tx: &Transaction<'_>,
    target: &Target,
    query: &[f32],
    limit: i64,
    exact: bool,
) -> Result<Option<(Vec<(Uuid, f64)>, SemanticCoverage)>> {
    let s = schema(target.family);
    let available: bool = tx
        .query_one(
            "SELECT to_regclass($2) IS NOT NULL AND EXISTS (SELECT FROM pg_attribute WHERE attrelid=to_regclass($1) AND attname='vector_generation' AND NOT attisdropped)",
            &[&format!("{s}.chunks"),&format!("{s}.vector_revision")],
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
    if !cache.as_ref().is_some_and(|c| {
        c.width == query.len() && c.family == target.family && c.views.iter().any(|v| v.key == key)
    }) {
        // Cancellation or failure drops the whole unfinished inventory.
        let mut next = cache
            .take()
            .filter(|c| c.width == query.len() && c.family == target.family)
            .unwrap_or_else(|| Inventory::new(target.family, query.len()));
        if !next.refresh(tx, &s, key).await? {
            return Ok(None);
        }
        *cache = Some(next);
    }
    let inventory = cache.as_ref().expect("published inventory");
    let view = inventory
        .views
        .iter()
        .find(|v| v.key.checkout == target.checkout)
        .expect("published checkout");
    let usable = view.members.len() as i64;
    let coverage = SemanticCoverage {
        total: view.total,
        usable,
        pending: view.pending,
        waiting: view.total - usable - view.pending,
        complete: view.total == usable,
        exact,
        candidate_count: usable,
    };
    Ok(Some((
        inventory.rank(view, query, limit as usize),
        coverage,
    )))
}

pub(super) async fn search(
    tx: &Transaction<'_>,
    target: &Target,
    query: &[f32],
    limit: i64,
    exact: bool,
) -> Result<Option<(Vec<(SearchResult, f64)>, SemanticCoverage)>> {
    let Some((ranked, coverage)) = ranked(tx, target, query, limit, exact).await? else {
        return Ok(None);
    };
    let s = schema(target.family);
    let (ids, scores): (Vec<_>, Vec<_>) = ranked.into_iter().unzip();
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
    fn interleaving_preserves_reversed_binary64_sums_and_ties() {
        let mut cache = Inventory::new(Uuid::nil(), 513);
        let query: Vec<f32> = (0..513).map(|n| (n as f32 + 1.).recip()).collect();
        let mut expected = Vec::new();
        for i in 0..11 {
            let xs: Vec<f32> = query
                .iter()
                .enumerate()
                .map(|(j, &x)| {
                    if j % 7 == 0 {
                        x * 0.125
                    } else {
                        x * (i % 5 + 1) as f32
                    }
                })
                .collect();
            let id = Uuid::from_u128(11 - i);
            let length = dot(&xs, &xs).sqrt();
            cache.units.push(((id, Uuid::nil()), length));
            cache.coordinates.extend_from_slice(&xs);
            expected.push((
                id,
                (dot(&query, &xs) / (length * dot(&query, &query).sqrt())).min(1.),
            ));
        }
        let view = View {
            key: Key {
                family: Uuid::nil(),
                checkout: Uuid::nil(),
                stamps: vec![],
            },
            total: 11,
            pending: 0,
            members: (0..11).collect(),
        };
        expected.sort_unstable_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
        for limit in 1..=11 {
            assert_eq!(cache.rank(&view, &query, limit), expected[..limit]);
        }
    }
    #[test]
    fn compaction_preserves_only_matching_generations_and_their_coordinates() {
        let mut cache = Inventory::new(Uuid::nil(), 2);
        let old = (Uuid::from_u128(1), Uuid::from_u128(2));
        let fresh = (old.0, Uuid::from_u128(3));
        let shared = (Uuid::from_u128(4), Uuid::from_u128(5));
        cache.units = vec![(old, 1.), (shared, 2.), (fresh, 3.)];
        cache.coordinates = vec![1., 0., 0., 2., -3., 0.];
        cache.views.push(View {
            key: Key {
                family: cache.family,
                checkout: Uuid::nil(),
                stamps: vec![],
            },
            total: 1,
            pending: 0,
            members: vec![0],
        });
        cache.retain_rows(&HashMap::from([(fresh, 0), (shared, 0)]));
        assert!(cache.views.is_empty());
        assert_eq!(cache.units, [(shared, 2.), (fresh, 3.)]);
        assert_eq!(cache.coordinates, [0., 2., -3., 0.]);
    }

    #[test]
    fn bounded_inventory_and_right_fold() {
        assert!(fits(100_000, 512));
        assert!(!fits(120_000, 512));
        assert!(!fits(usize::MAX, usize::MAX));
        assert_eq!(dot(&[1., 1e20, -1e20], &[1.; 3]), 1.);
    }
}
