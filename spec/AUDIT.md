# Muninn correspondence audit

This review covers the search and watcher changes for 2.2.0. The workload
was measured before the version bump, with binaries reporting 2.1.0. It replaces the November inventory.
The operation catalogs now account for the public routes and recorded daemon
jobs. **The release performance gate remains open.** The formal results also
have premises that the Rust build does not discharge.

## What a passing check establishes

[Purpose](Muninn/Purpose.lagda.md) defines eight requirements and a resumption
condition. [The aggregate](Muninn.lagda.md) takes a registry, adapter and plan.
Its Execution module requires induction evidence and a raw history. Its Result
module also takes the induction evidence. Checking these functions verifies
the implication in Agda. It does not construct an induction proof from Rust
source or guarantee that a running server produces only those histories.

The following table separates runtime observations from obligations that
still require evidence. Each row is about the running product, including
operations on a populated family.

| Requirement | Correspondence examined | Limit |
| --- | --- | --- |
| 1. Isolation | Linked checkout resolution, scoped note reads and writes, family retirement and claim ownership. Replaying an old policy after removal must fail. | Family ownership inferred from an exact legacy path cannot reconstruct all renamed worktrees. Older AGE compatibility reads remain. |
| 2. Indexing | Checkout membership refers to immutable file versions. Migration and publication tests exercise legacy history, protected readers and retired checkouts. | A membership row alone cannot say which Git paths were ignored. The projection also needs the filesystem observation. |
| 3. Retrieval | Linked structural, full-text, exact and approximate search routes, candidate coverage and generation invalidation. The worktree fixture compares exact and approximate results on its corpus. | Agreement on the fixture gives no recall guarantee on arbitrary corpora. The SQL checker cannot infer ranking from an update target. |
| 4. Convergence | Watcher checkout reconciliation and automatic repair of missing note vectors. Test cases cover disabled, paused, changed revision and edited text. | Completion requires a stable eligible family, running watcher and eventual provider success. Hosted services were not contacted. |
| 5. Recovery | Saved search continuation, concurrent policy retries, lost acknowledgement after commit, stale intent rejection and receipt expiration. | No crash injection at every SQL statement or provider boundary. Global settings use their existing file workflow. |
| 6. Economy | Checked bounded batches, guarded note writes and cache invalidation. The new run exceeded the idle and recovery budgets. | A batch bound does not bound whole-process memory. See the populated workload below. |
| 7. Responsiveness | Search admission, slot release, first-publication reply and recovery paths. | The new run cleared the hard deadline and p95 gates but still failed median latency in four modes. |
| 8. Honest reporting | Status reads policy, indexing flags and exact-path usage in one read-only snapshot. Tests distinguish path spellings. | Usage counts recorded rows only. Pending indexing does not measure embedding coverage or percentage complete. |
| Resumption | First search returns a continuation while publication is pending. The fixture runs watcher recovery before asking for the result. | This exercises disconnected recovery on the fixture, not every outage length or competing removal schedule. |

## Populated workload, December 20

**Release gate failed.** Both checkouts reached 100,000 usable passages.
The maintained runner accepted 5,517 requests, including one cold request,
with zero busy responses, storage failures, removals or deadline misses.
Cold latency fell from 5,446 to 3,700 ms. All 24 p95 values were below
500 ms. Sixteen medians exceeded 150 ms. Each warm serving cohort has 100
observations. Recovery cohorts have 359 or 360 each.

The previous run had 2,756 requests and two misses. Compiler activity was
reported then. The new run started after builds and tests finished. The
comparison describes two observed runs and cannot isolate the effect of
each patch. Each cell below gives median / p95 in milliseconds.

| Checkout and mode | Previous serving | Current serving | Current recovery |
| --- | ---: | ---: | ---: |
| Main Words | 201.3 / 327.9 | 132.8 / 141.7 | 139.5 / 192.8 |
| Main Exact | 238.4 / 372.7 | 170.6 / 179.0 | 172.5 / 398.9 |
| Main Approximate | 234.7 / 365.2 | 170.3 / 179.0 | 172.9 / 395.0 |
| Main Hybrid | 1266.8 / 1698.2 | 248.7 / 267.4 | 259.4 / 482.4 |
| Main Structural | 1342.8 / 1902.6 | 195.6 / 204.9 | 198.7 / 212.1 |
| Main Notes | 115.3 / 208.2 | 101.6 / 108.3 | 101.4 / 110.3 |
| Linked Words | 220.0 / 347.5 | 143.8 / 152.4 | 149.9 / 203.7 |
| Linked Exact | 248.4 / 386.9 | 180.7 / 190.7 | 183.0 / 428.8 |
| Linked Approximate | 245.7 / 378.8 | 181.2 / 193.7 | 182.3 / 406.2 |
| Linked Hybrid | 1312.0 / 1720.9 | 262.5 / 280.2 | 270.9 / 486.6 |
| Linked Structural | 1386.9 / 1875.5 | 208.7 / 220.5 | 210.9 / 223.6 |
| Linked Notes | 118.6 / 209.2 | 107.3 / 116.0 | 108.8 / 118.7 |

| Peak proportional memory, MiB | Previous | Current | Limit |
| --- | ---: | ---: | ---: |
| Idle watcher | 62.0 | 65.5 | 64 |
| Serving group | 580.2 | 335.0 | report only |
| Incremental group | 1188.6 | 750.5 | 512 |
| Rebuild group | 410.8 | 172.5 | 640 |

Sampling was at approximately 100 ms intervals and excludes PostgreSQL.
A missed peak can increase the true maximum. The watcher grew in steps
during repair. Process maps showed several large anonymous regions. They
cannot distinguish retained free space from live objects. A useful next
measurement is simultaneous live allocation and resident memory at the
same publication boundaries. Do not infer a leak from RSS alone.

All 20 deltas started with 1,000 missing vectors and finished with zero
in 36.99–58.55 seconds each. An unobserved rename was recovered in 3.28 s.
The collector compared approximate and exact result locations during stable
serving. It does not establish recall across different concurrent revisions.
First publication took 87.26 seconds from CLI start. That interval includes
initialization and is distinct from the measured rename recovery time.

Reproduce with the [development procedure](../docs/development.md) using
FILES=10000, SAMPLES=100, DELTAS=20 and MUNINN_TEST_TIMEOUT_SECONDS=7200.
The original 512 MiB PostgreSQL test filesystem filled at 16,000 vectors.
The large workload now uses a 6 GiB disposable filesystem and 8 GiB
database container limit. Ordinary test limits and product thresholds remain
unchanged. Both fixtures were removed after use.

## Discrepancies repaired

### Hybrid retrieval and structural memory

The checkout SQL discarded contributions below a fixed candidate cutoff
and omitted tier discount and per-file diversity. The new route ranks
all positive vectors and lexical matches in one snapshot. It compares
rational scores, preserves first occurrence on ties, discounts vendor hits
and limits a path to three winners. Metadata reads may stop only when the
undiscounted next candidate already loses to the final winner. Bodies are
fetched after selection. The legacy directory path remains separate.
[VectorCache](Muninn/VectorCache.lagda.md) proves inventory substitution
preserves the fused page for arbitrary ranking, path and vendor functions.
An isolated mutation truncating the vector ranking before fusion failed
Agda verification. A Rust regression exercises a rank-101 overlap. Another
compares interleaved vector scoring against scalar reverse-order sums.

The watcher serializes typed graph records directly. Definition queries
filter names inside PostgreSQL before decoding results. They still scan
the snapshot. No symbol table migration was made. Estimated main-checkout
median time after admission was 205 ms for hybrid and 151 ms for structural
search. Admission alone cannot explain these misses. Those intervals use
client arrival plus the server save duration and include transport costs.


### Worktrees, cleanup and foreground interruption

[CheckoutProjection](Muninn/CheckoutProjection.lagda.md) separates a Git
observation from the stored version and membership. The record map previously
described retired tables. Two subqueries in the legacy cleanup batch could
resolve an unqualified ID to the inner reader or work row. They now reference
the outer candidate explicitly. The persistence fixture exercises held,
released and unprotected candidates and a repeated pass. This helper has
no production caller. The watcher collects published and prepared versions
through its separate garbage collection path.

[CLIInterrupt](Muninn/CLIInterrupt.lagda.md) and
[IndexWorkControl](Muninn/IndexWorkControl.lagda.md) agree with foreground
reindexing. Ctrl-C exits with status 130 and leaves accepted work available
to the watcher. Only an explicit pause stops the family. The audit checked
the handler and its durable transition. It did not send a live signal.

### Missing vectors and status

[NoteRepair](Muninn/NoteRepair.lagda.md) makes a missing vector a reason to
schedule work. Previously a provider failure could leave saved text with
no worker to complete it. The watcher interleaves a code batch with a note
attempt. Advancing the cursor after a failure prevents a single bad note
from blocking the pass. A new pass can retry it. Publication checks the
family, permission, revision, dimension, note identity, title, body and
missing vector again. An edit during inference discards the stale result.
A crash can repeat a provider request.

[FamilyStatus](Muninn/FamilyStatus.lagda.md) fixes a route that returned
policy alone. The MCP response retains those fields and adds enabled,
paused, ever indexed and pending state. The usage path is the caller's
literal string. Combining worktrees would imply an attribution the stored
usage data cannot establish.

### Mutation identity

[MutationReplay](Muninn/MutationReplay.lagda.md) explains why the receipt
lookup precedes revision checks. The [adapter](../crates/core/src/mutation.rs)
serializes attempts on a dedicated database connection. The
[migration](../migrations/public/mutation_receipts.sql) stores a request digest,
optional owner and result. A result may contain application data. Retirement
expires family receipts while ownership prevents reuse. Scoped notes retain
their existing request mechanism.

The MCP fixture races identical policy saves, changes the arguments under
the same ID, loses the reply after a policy transaction commits, retries a
pause after resume, and retries removal after the schema is gone. The CLI
checks UUID parsing. The editor retains an ID for an unchanged retry.
A caller that needs to retry after a disconnect should supply an ID in
advance. A freshly generated ID on a later invocation is a new request.

Single-transaction writes save the business outcome with the change.
Multi-transaction work can repeat unfinished computation before its final
checkpoint. For instance, a committed start authorization can survive even
if the foreground progress summary does not. The receipt cannot guarantee
exactly one provider invocation or reproduce transient diagnostics. Changing
interfaces or path spellings is outside the replay guarantee. The global
settings file has no receipt mechanism and was left unchanged.

## Checks and reproducibility

Run from the release checkout in the development shell.

* `python3 scripts/check_reader_spec.py` checked the Agda aggregate and
  rendered 49 reader topics. Isolated mutations were rejected when they
  changed interrupt to pause, dropped note revalidation, dropped migration
  inheritance or omitted the note job case.
* The CLI, MCP and daemon catalog checks matched 70 declaration variants,
  24 tools, 21 jobs and 54 recorded daemon calls. See the
  [source map](OPERATION-SOURCES.md). A catalog entry records a route.
* `python3 scripts/check_operation_routes.py` checked 51 handler effects
  and 38 transition conditions. The record checker matched 36 categories
  and 118 SQL targets. The crash checker matched three exclusion boundaries.
  These checks inspect selected source constructs. A matching call can
  still be unreachable. Generated SQL, cascade effects and arbitrary
  reorderings need separate review.
* `python3 -m unittest discover -s tests` passed 59 tests, including
  changes to handler bodies, migration predicates and CLI argument scope.
* `cargo fmt --all -- --check` and
  `cargo clippy --workspace --all-targets -- -D warnings` passed.
* `bash muninn-setup/test-all.sh` passed 248 Rust cases in the isolated
  harness. The first run with the expanded retry tests overflowed the
  test thread stack during the first-query worktree scenario. Allocating
  the dispatch future on the heap allowed the unchanged scenario and
  full suite to pass with the default stack limit. The harness verified
  removal of the disposable container, fixture and credentials and release
  of the test port.
