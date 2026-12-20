//! Purpose.fusion. The first occurrence in vectors ++ words breaks ties.
use super::*;
use futures::TryStreamExt;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug)]
struct Hit {
    id: Uuid,
    first: usize,
    num: u128,
    den: u128,
}

impl Hit {
    fn order(&self, other: &Self) -> std::cmp::Ordering {
        (other.num * self.den)
            .cmp(&(self.num * other.den))
            .then(self.first.cmp(&other.first))
    }
    fn discount(mut self, vendor: bool) -> Self {
        if vendor {
            self.num *= 3;
            self.den *= 10;
        }
        self
    }
}

fn merge(vectors: Vec<Uuid>, words: Vec<Uuid>) -> Result<Vec<Hit>> {
    // At most two 33-bit denominators per ID, including the offset.
    // Even after tier scaling, cross products fit in 128 bits.
    let mut hits = Vec::<Hit>::with_capacity(vectors.len() + words.len());
    let mut positions = HashMap::<Uuid, usize>::with_capacity(vectors.len());
    for list in [vectors, words] {
        for (i, id) in list.into_iter().enumerate() {
            let rank = 60 + u128::from(u32::try_from(i)?);
            if let Some(&slot) = positions.get(&id) {
                let h = &mut hits[slot];
                h.num = h.den + rank;
                h.den *= rank;
            } else {
                let first = hits.len();
                positions.insert(id, first);
                hits.push(Hit {
                    id,
                    first,
                    num: 1,
                    den: rank,
                });
            }
        }
    }
    hits.sort_unstable_by(Hit::order);
    Ok(hits)
}

fn diverse(sorted: &[(Hit, String)], limit: usize) -> Vec<Hit> {
    let mut seen = HashMap::new();
    sorted
        .iter()
        .filter_map(|(hit, path)| {
            let count = seen.entry(path).or_insert(0usize);
            *count += 1;
            (*count <= 3).then_some(*hit)
        })
        .take(limit)
        .collect()
}

async fn scan(
    tx: &Transaction<'_>,
    target: &Target,
    q: &[f32],
    hidden: &[Uuid],
) -> Result<Vec<Uuid>> {
    let s = schema(target.family);
    let sql=format!("WITH {} SELECT c.id,c.embedding FROM {s}.chunks c JOIN {s}.checkout_file_versions m
     ON c.file_version=m.version WHERE m.checkout=$1 AND m.version=ANY((SELECT versions FROM eligible)::uuid[])
     AND c.embedding_state='embedded' AND c.embedding IS NOT NULL",common(&s,"$2"));
    let params: [&(dyn tokio_postgres::types::ToSql + Sync); 2] = [&target.checkout, &hidden];
    let stream = tx.query_raw(&sql, params).await?;
    tokio::pin!(stream);
    let norm = cache::dot(q, q).sqrt();
    let mut scores = Vec::new();
    while let Some(row) = stream.try_next().await? {
        let v: Vector = row.try_get(1)?;
        let x = v.as_slice();
        ensure!(x.len() == q.len(), "query embedding dimension mismatch");
        let len = cache::dot(x, x).sqrt();
        if len > 0. && len.is_finite() {
            let score = (cache::dot(x, q) / (len * norm)).min(1.);
            if score > 0. {
                scores.push((row.try_get::<_, Uuid>(0)?, score));
            }
        }
    }
    scores.sort_unstable_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
    Ok(scores.into_iter().map(|(id, _)| id).collect())
}

pub(super) async fn page(
    tx: &Transaction<'_>,
    target: &Target,
    q: &[f32],
    query: &str,
    limit: usize,
    hidden: &[Uuid],
) -> Result<Vec<SearchResult>> {
    ensure!(
        cache::dot(q, q) > 0. && q.iter().all(|n| n.is_finite()),
        "invalid query vector"
    );
    let s = schema(target.family);
    let cached = if hidden.is_empty() {
        cache::ranked(tx, target, q, i64::MAX, true).await?
    } else {
        None
    };
    let vectors = match cached {
        Some((scores, _)) => scores.into_iter().map(|(id, _)| id).collect(),
        None => scan(tx, target, q, hidden).await?,
    };
    let sql=format!("WITH {} SELECT c.id FROM {s}.chunks c WHERE c.file_version=ANY((SELECT versions FROM eligible)::uuid[])
       AND ts_vector @@ plainto_tsquery('english',$2) ORDER BY ts_rank(ts_vector,plainto_tsquery('english',$2)) DESC,c.id",common(&s,"$3"));
    let words = tx
        .query(&sql, &[&target.checkout, &query, &hidden])
        .await?
        .into_iter()
        .map(|r| r.get(0))
        .collect();
    let candidates = merge(vectors, words)?;
    let mut known = Vec::new();
    let mut winners = Vec::new();
    for batch in candidates.chunks(512) {
        // Remaining weights can only decrease. No later first occurrence
        // can displace a winner at an equal weight either.
        if winners.len() == limit && Hit::order(&winners[limit - 1], &batch[0]).is_lt() {
            break;
        }
        let ids: Vec<_> = batch.iter().map(|h| h.id).collect();
        let metadata = tx
            .query(
                &format!("SELECT id,file_path,tier FROM {s}.chunks WHERE id=ANY($1)"),
                &[&ids],
            )
            .await?;
        let mut by_id: HashMap<Uuid, (String, i16)> = metadata
            .into_iter()
            .map(|r| (r.get(0), (r.get(1), r.get(2))))
            .collect();
        for hit in batch {
            let (path, tier) = by_id
                .remove(&hit.id)
                .ok_or_else(|| anyhow::anyhow!("missing ranked chunk"))?;
            known.push((hit.discount(tier == 2), path));
        }
        known.sort_unstable_by(|a, b| a.0.order(&b.0));
        winners = diverse(&known, limit);
    }
    let ids: Vec<_> = winners.iter().map(|h| h.id).collect();
    let scores: Vec<_> = winners
        .iter()
        .map(|h| (h.num as f64 / h.den as f64) as f32)
        .collect();
    let found=tx.query(&format!("SELECT c.id,c.file_path,c.start_line,c.end_line,c.content,c.tier,c.embedding_state,p.score
       FROM unnest($1::uuid[],$2::real[]) WITH ORDINALITY p(id,score,n) JOIN {s}.chunks c ON c.id=p.id ORDER BY p.n"), &[&ids,&scores]).await?;
    ensure!(found.len() == ids.len(), "missing hybrid result");
    rows(target, found)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn deep_overlap_ties_discount_and_diversity() {
        let ids: Vec<_> = (0..101).map(Uuid::from_u128).collect();
        let hits = merge(ids.clone(), vec![ids[100], Uuid::from_u128(200)]).unwrap();
        assert_eq!(hits[0].id, ids[100]);
        assert_eq!(hits[1].id, ids[0]);
        assert_eq!(hits[2].id, ids[1]);
        let mut items: Vec<_> = hits
            .into_iter()
            .map(|h| {
                (
                    h.discount(h.id == ids[100]),
                    if h.id == ids[5] { "other" } else { "same" }.into(),
                )
            })
            .collect();
        items.sort_unstable_by(|a, b| a.0.order(&b.0));
        let page = diverse(&items, 10);
        assert_eq!(
            page.iter().map(|h| h.id).collect::<Vec<_>>(),
            [ids[0], ids[1], Uuid::from_u128(200), ids[5]]
        );
    }
}
