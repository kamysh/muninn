# PostgreSQL search replay, 20 December 2026

## Decision

For the default search, ask PostgreSQL for a filtered nearest-neighbor
pool on large views. Keep a single exhaustive pass on small views and
for explicit exact requests. Return only the selected results and the
scalar information needed for ranking. Keep the vectors in PostgreSQL.
The larger view still misses the 500 ms p95 target for explicit exact
search. This replay cannot qualify a release.

## Scope and method

A read-only export supplied the chunk, checkout and membership tables
for two families. The isolated PostgreSQL 16.11 server had pgvector
0.8.1, a private Unix socket and no network. The restore rebuilt the
HNSW graph. Graph structure can differ after a rebuild. The server and
export were removed after measurement.

The baseline used the exhaustive implementation at `eca4188`. Both
builds used the same Rust test profile and snapshot, the local Potion
model, ten hits, and 20 fixed engineering queries per group. The large
family held 180,703 vectors and the smaller one 17,623. Each broad view
was the active indexed checkout with the most file versions. Narrow
views retained versions whose UUID text had an MD5 digest starting with
zero. These filters simulate selection pressure. They do not represent
a measured distribution of user filters. Seven vectors in the large
broad view were zero despite being marked embedded. Coverage correctly
reported 95,688 usable out of 95,695 in both implementations.

The [replay procedure](development.md#checking-search-quality) times
retrieval and hydration from a repeatable-read transaction after query
encoding. It excludes MCP, ticket admission, policy resolution and
startup. Queries ran against a stable copy on a shared machine. Builds
and fixture checks also used the machine during parts of the replay.
The comparison is descriptive. It gives no confidence bounds for a
different corpus, installation or workload.

## Results

All times are milliseconds. Each cell shows median / nearest-rank p95.
The order within a sample was default semantic, hybrid, then exact.
The baseline used exhaustive ranking even in the default mode.

| Visible chunks | Default before | Default after | Hybrid before | Hybrid after | Exact before | Exact after | Default recall@10 after |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 95,695 | 1493 / 1535 | 114 / 124 | 2580 / 2699 | 45 / 79 | 1491 / 1527 | 1017 / 1036 | 99% |
| 4,209 | 72 / 77 | 59 / 63 | 143 / 151 | 78 / 99 | 72 / 76 | 48 / 51 | 100% |
| 11,269 | 135 / 149 | 89 / 93 | 258 / 286 | 95 / 109 | 135 / 142 | 86 / 90 | 100% |
| 803 | 14 / 15 | 13 / 17 | 32 / 34 | 20 / 23 | 13 / 14 | 11 / 13 | 100% |

Across the 80 semantic pages, mean recall against the exact top ten
was 99.75%. The exhaustive baseline matched 100%. The default mode
missed two reference identities in total. Only the largest view used
bounded retrieval in this comparison. A separate partial-coverage
fixture with 12,005 visible chunks and three usable vectors exercised
the short-pool fallback on six queries. All six matched the reference.

Four clients then split the 20 queries evenly on the largest view. Their
retrieval intervals overlapped for 8.04 seconds. They completed 60 mixed
requests in 8.18 seconds (7.34 per second). Default semantic p95 was
147 ms, hybrid p95 was 97 ms and exact p95 was 1,452 ms. None exceeded
two seconds at the retrieval boundary. The exact latency still exceeds
both warm percentile targets. A slower submission or encoding step can
also cause a deadline miss.

In a separate four-client run, one client per group looked up eight
function names selected by digest order before search. Source declarations
provided the relevant chunk IDs independently of ranking. Hybrid success@10
was 31/32, with one miss in the 803-chunk view. This measures symbol
lookup only. Semantic recall was 99.69%. The clients completed 96 mixed
requests in 9.56 seconds (10.04 per second), with only 0.20 seconds
of overlap across all four. Avoid interpreting this as sustained
four-client capacity.

Maximum observed individual replay process RSS across the four serial
groups was 53.7 MiB before and 54.8 MiB after, rounded to one decimal
place using the largest recorded KiB value for each run. The highest
individual client peak during the mixed-group replay was 54.9 MiB.
PostgreSQL's isolated cgroup sampled at 200 ms during part of the final
replay peaked at 163 MiB of anonymous plus shared memory. Up to 2,240 MiB
of additional file cache was charged to that container after restoring,
building indexes and running earlier trials. Neither figure isolates
the incremental cost of one query.

## Why these choices

- A graph width of 200 achieved 95.25% overall but only 84.5% in the
  large family's narrow view. Width 800 reached 95% in that group.
  Exhaustive scoring was faster there and gave 100%. The 12,000-chunk
  crossover is a conservative tuning choice above the largest tested
  small view. The interval up to 95,695 needs more data.
- A representative large-view plan used the existing HNSW index and
  returned 100 visible candidates after rejecting 407 rows. With node
  timing disabled, EXPLAIN ANALYZE measured 42 ms for that plan and
  57 ms for coverage. These were separate probes using a stored vector.
- The partial index on unusable chunks occupied 16 KiB in the larger
  family and 8 KiB in the smaller one. It allowed index-only counting
  of exceptions. The exact query joins the exceptions by chunk ID,
  avoiding a second read of each stored vector for norm validation.
  In the four-client trial before this change all 20 exact calls missed
  two seconds. Its p95 was 2,332 ms.
- The comparison does not include a sustained indexing workload,
  recovery-time relevance judgments, or the full release sample sizes.
  The formal [release conditions](../spec/Muninn/ReleaseBudget.lagda.md)
  continue to apply independently of this experiment.
