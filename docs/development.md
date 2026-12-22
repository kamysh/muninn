# Building and development

## Building and testing

Use the pinned Nix flake from a source checkout containing the intended version:

```sh
nix develop
cargo build --locked
cargo test -p muninn-core --lib parser::tests
cargo fmt --check
cargo clippy --workspace --all-targets -- -D warnings
```

These are development commands, not a claim that every check has passed on every
platform. The database distribution for integration work is
[postgres-ai](https://github.com/kamysh/postgres-ai). It supplies compatible
PostgreSQL/pgvector/AGE components; independently assembling them is an
[advanced, non-recommended alternative](own-database.md).

The dev shell exports example `DATABASE_URL`/`TEST_DATABASE_URL` values, but the
application reads `~/.config/muninn/config.toml` and `~/.pgpass`. Do not treat the
shell's example variables as proof of a disposable database target. The guarded
integration harness supplies its own credentials and identity checks:

```sh
# Inside the dev shell, with Docker and the harness's pinned image available.
bash muninn-setup/test-all.sh
```

Read the script's image, port, container and resource requirements first. It uses
a disposable container, a temporary data filesystem, generated credentials and
an ownership marker, and verifies cleanup. It refuses a conflicting container
or port. The complete runner executes every workspace target, including ignored
database, terminal and latency tests, followed by documentation tests. Database
tests use the guarded fixture and refuse to fall back to normal configuration.
The PTY child entry point runs through its parent scenarios rather than directly.
The historical migration test runs first on the empty fixture, before the
remaining tests use the prepared public tables.
Run `bash muninn-setup/test-persistence.sh` for the smaller persistence subset.
Fixtures and their temporary files are created under `/var/tmp`.
For the focused `muninn start` progress regression, run
`bash muninn-setup/test-start-progress.sh` inside the dev shell. It uses the same
guarded disposable database and checks live lock-wait feedback, Git and directory
file progress, stored chunks, failures, and the unchanged JSON output contract.
Its vendor-only fixtures do not request embeddings or download a model.
Set `MUNINN_TEST_CLI` to an absolute executable path to run these same process
checks against a staged release binary, for example after a static build.
The runner mounts disposable credentials and configuration at the application's
normal lookup paths inside the test processes only, including TUI reloads. It
requires existing `~/.pgpass` and `~/.config` mount points; host files are unchanged.
The complete suite has a 30-minute execution deadline; the smaller persistence
runner retains its 10-minute limit per invocation. Override either with
`MUNINN_TEST_TIMEOUT_SECONDS` when needed.

For distributable binaries:

```sh
nix build .#muninn-static
result/bin/muninn --version
result/bin/muninn-index --version
result/bin/muninn-mcp --version
```

On Linux this target links statically with musl. The build includes native
OpenSSL and a C++ dependency via the tokenizer; it is not a pure-Rust dependency
stack. macOS uses system frameworks. A plain `cargo build --release` does not
promise a portable static executable. `nix build .#muninn` is the Nix-managed
variant, which may reference its Nix store dependencies.

The [release workflow](../.github/workflows/release.yml) builds Linux x86_64,
Linux ARM64 and macOS ARM64. Other assets, such as macOS Intel, must be verified
on the particular release. See [installation/version selection](get-started.md#3-install-matching-binaries).

## Architecture and rationale

The four crates are `core` (shared implementation), `cli` (`muninn`), `indexer`
(`muninn-index`) and `mcp` (`muninn-mcp`). All use PostgreSQL through
`tokio-postgres`; SQLx migration/cache instructions from older plans do not apply.

The index saves repeated exploration and embedding work. Linked worktrees need
independent searchable views of largely identical files. Every checkout commits
its own view of family-shared file versions. Search uses the selected checkout's
published view while preparation continues.

### Storage ownership

| Area | Ownership and contents |
| --- | --- |
| `public.repos` | Family routing, identity, preparation state and indexing authorization; retains legacy locator fields |
| `repo_<uuid>` | One application schema per Git family or independent directory: chunks, shared file versions, checkout memberships, structural snapshots, checkout registry and saved policy/history |
| AGE graph schemas | Structural relationships for the primary checkout and older linked checkouts that have not published a snapshot. AGE creates/removes these through its API |
| `public.knowledge` | Curated notes with family or checkout scope, plus legacy notes with literal path keys |

Kryzhen's Rust library creates application schemas while applying migrations.
Each migration directory is one dependency graph applied to **one target schema**:
`public/` targets public; `repo/` is replayed as a template for each application
schema. AGE graph schemas are not Kryzhen targets and do not belong in `repo/`.

Embedding dimension is fixed for the family's vector column. Current policy
operations reject changes to the registered embedding profile; there is no general
model-migration command. Removing a family is destructive, not an ordinary way
to edit its settings.

### Worktree indexing and search

`repo_resolver` obtains checkout roots and Git common-directory identity from Git.
`family_store` coordinates identity/preparation; `family_policy` implements policy,
preflight and start; `worktrees` reconciles file versions and structural views.

Each checkout references immutable family-shared `file_versions` through
`checkout_file_versions`. Updating a checkout replaces only its affected
references. Text chunks and compatible vectors are shared. Preparations commit
per file before publication, so compatible work can survive retries. New
vectors are filled separately from text and structural publication.

### Reading and refreshing unchanged files

The reader in [pipeline.rs](../crates/core/src/pipeline.rs) reuses a
4 KiB buffer per thread. It accumulates accepted text separately, carries
incomplete UTF-8 sequences across reads and stops on definite binary input.
The buffer size bounds a single read. It sets no bound on total file memory.

The watcher saves per-checkout metadata under `$XDG_CACHE_HOME/muninn/audit`
when the cache root is absolute, otherwise under `$HOME/.cache/muninn/audit`
when available. Paths, hashes and version IDs can be sensitive. Source
bodies are skipped during serialization. On Unix, reuse requires matching
device, inode, length, modification and change times, selection decision
and limits. Validate against published membership before reusing a version.
The checkpoint checksum binds the family, checkout, storage, root and
analysis and projection revisions. A rebuild, invalid checkpoint or missing
change stamp forces fresh work. Filesystem events and periodic audits still
discover changes. See [audit.rs](../crates/core/src/worktrees/audit.rs).

[Search projection](../crates/core/src/parser/projection.rs) runs before
chunk splitting. Keep original text for hashes, source caching and parsing.
For files changed by the filter, `search-projection-1` distinguishes new
chunks from older versions of identical source. A rule change must invalidate
both the audit scope and affected chunk versions. See the
[literate contract](../spec/Muninn/IndexFsm.lagda.md).

To test an upgrade, publish fixtures with the previous build in a disposable
database. Verify the two executables contain their intended revisions.
Reconcile unchanged files with the candidate. Compare cached source hashes,
checkout membership, retained text and line ranges. Include a payload-only
file, mixed code and payload, a long identifier and invisible padding.
Reconcile again and check that retained IDs stay stable. Verify missed edits
are discovered after restart as well.

### Publication and coverage

The selected checkout's membership, structural snapshot, and publication
generation advance in one transaction. Structural search uses the saved
snapshot and can read an older checkout's AGE graph until its next publication.
Read transactions retain a committed view through PostgreSQL MVCC while
publication and reclamation proceed. A short lock coordinates competing
registry updates, and publication checks the selected checkout and policy
generations. See the [checkout publication contract](../spec/CHECKOUT-PUBLICATION.md).

Git ignore changes and saved policy changes enqueue durable refresh requests.
Search filters affected paths before ranking even while a refresh is pending.
Text and vector queries rank versions referenced by the selected checkout.
Hybrid search ranks both modalities against one snapshot before RRF. Semantic
search reports vector coverage and candidate count. Set `exact: true` to
rank all usable vectors in the selected checkout or directory. The
default permits approximate retrieval. Both use native pgvector cosine
distance. PostgreSQL filters visibility before the candidate limit and
orders the resulting pool by similarity and UUID. A short positive pool
triggers an exhaustive retry inside the same repeatable-read snapshot.

A bounded probe checks whether more than 12,000 chunks are visible.
Small views use one exact pass for scores and coverage. Larger views can
use the existing HNSW index with strict iterative scanning and a search
width of 800. These choices reflect the measured cost of filtering a
large graph for a small checkout. Re-evaluate them on other workloads.
The candidate pool for semantic search holds at least 100 slots or the
page size if larger. Hybrid search uses ten times the page size, bounded
to 100–1,000 per leg. It fuses all retrieved ranks, discounts vendor code
and returns at most three hits per file. A candidate count describes the
selected pool, not internal graph visits or the number of usable vectors.

The coverage migration scans each family's chunks once and builds a
partial B-tree on file version for unusable embeddings. PostgreSQL checks
the predicate on writes. Counts include pending, absent and zero-norm
vectors in the missing total even when a row is marked embedded. Provision
for the index build and its write lock when upgrading a large family.

The backfill worker groups eligible chunks by content and skips locked
rows. An embedded claim with a missing or zero-norm vector is eligible.
A usable result restores semantic eligibility. An empty result or a
correctly sized vector with no signal resolves to absent. Wrong nonempty
dimensions are errors. Exercise these transitions with the guarded
`tiered_indexing` tests, including the second pass over absent rows.

File watching and fallback Git discovery find edits, newly linked checkouts and
worktree removal. A first search of a new linked checkout in an already indexed,
enabled family also registers and indexes that checkout. Git worktree moves
preserve checkout identity and completed views; reconciliation updates the root
and refreshes paths before adding new checkouts, including reuse of a moved
worktree's former location. Removal from a successfully read Git registry retires
the checkout, removes its structural snapshot and drops any older AGE graph. A
worktree that Git still lists but whose directory stays missing for 60 seconds is
also retired; its stored view is retained. Permission and other filesystem errors do
not prove removal. A family root that stays missing for 60 seconds is logically retired by the daemon,
which keeps the family's index and policy while stopping retries. A replacement
clone may register at the same path with a new family ID. Discovery does not
invoke `git worktree prune`.

**Merge/rebase/conflicts suspend publication for the affected checkout.** It keeps
its last completed index; an uninitialized checkout has no completed view. The
watcher retries after completion/abort. Ordinary edits are indexable. Git hooks
are not required for correctness; the current discovery/watch/poll path provides
reconciliation. The SQL transaction cannot make the external filesystem atomic
against uncooperative concurrent writers.

Structural edges are name-based candidates rather than language-server bindings.
For Git call resolution, matches in the caller's file take priority, all local
ties are kept, and otherwise all checkout-wide name matches are retained. Inspect
source to establish the actual binding.

### Configuration and daemon coordination

Initial `add`/save does not start indexing. Explicit `start` or the TUI Start
confirmation enables the family and runs foreground indexing; the daemon can
continue an interrupted authorized run. New linked worktrees inherit family policy.

The global config holds connection/credentials and service/legacy settings.
New family defaults take file-size limits from `index.limits`. A family
can set its own `limits.selected_bytes` and `limits.structural_bytes` in the
revision-guarded policy. Existing families without those fields keep the
previous 10 MiB text and 1 MiB structural defaults.
New family policy snapshots the global family settings; frozen file rules
combine shipped rules with the captured global additions. Stored defaults and revisioned
policy do not silently change when global settings or a new binary change defaults.
Read-only policy queries never prepare schemas or write configuration. The current
policy is locked against stale-policy publication during reconciliation.

The daemon reads registrations from the database, receives `muninn_repos_changed`
notifications and has a 60-second fleet fallback. Family watchers additionally
reconcile their Git inventory. Notifications improve responsiveness; they are not
durable job records. Every pooled connection listens for registry and policy changes. Duplicate
wakeups coalesce. When a transport closes, its driver wakes the dispatcher.
The next checkout replaces a closed connection.

The watcher shares one Deadpool pool across registry scans, migration,
reindex, filesystem batches, vector work and saved searches. The configured
`database.max_connections` applies to this process, including idle sessions.
The default is ten. One slot works, with more waiting behind long operations.
No repository keeps a session while waiting for filesystem events. Native
event sources are shared across directories. Overlapping subscriptions
receive their own events and an overflow triggers reconciliation.

Kryzhen applies a whole schema template before dispatch reads its vector
backlog. Family upgrades run serially, with parallel maintenance disabled
only on watcher connections. A failed family retries on a later scan.
Failure to prepare the public registry stops startup.

Each reindex uses its writer for the session advisory lock. Every ten seconds
it checks foreground priority if a spare slot is available. Otherwise the
foreground request waits for a handoff. Recovery releases the polling lease
before claiming a ticket. One session owns the ticket lock across checkout
resolution and search, then publishes the result and releases the slot in
one transaction. Only a clean handoff returns a session to the pool.
Cancellation discards it to release transaction and advisory locks.

Daemon logs print the first distinct formatted event in full with an `event` ID.
Identical events (same level, target, span context and fields) are suppressed;
once per minute, compact summaries report additional occurrences by that ID.
Pending counts are also flushed on graceful Ctrl-C shutdown. The in-memory
fingerprint cache holds at most 1,024 events, evicting the least recently seen
entry and reporting its pending count. An evicted event or a daemon restart can
print the full message again. Different field values remain distinct diagnostics.
This limits duplicate output, but does not bound logs containing unique events.

Existing directory and legacy registrations use the pipeline
appropriate to their registration state.

Foreground and background full-index jobs coordinate admission and handover.
Ordinary checkout publication validates the selected checkout and current
family policy in a short transaction. Search can use the committed view while
file preparation and publication continue.

### MCP and knowledge

The MCP server is a stdio JSON-RPC process. Code search
requires `repo` or `cwd`; explicit `repo` wins. Resolve to the actual checkout,
not the MCP process's working directory. Git and database registration resolve
the selected checkout or registered directory.

New curated notes are shared across a registered repository family by default.
Use checkout scope when a note applies to a single worktree. Existing literal
path keys remain readable and unregistered paths still use literal keys.
Code searches, registered note searches and registered note changes can take a caller-generated
UUID as `operation_id`. `continue_request` uses the UUID to resume saved
work or replay a committed response. Note changes and their finished receipts
commit in one transaction.

Registered searches share four active slots across MCP processes. A full
queue returns retryable busy without saving a new ticket. Keep the same UUID
when retrying an uncertain save. A first search without a published Git
checkout returns indexing status and its UUID after commit. The watcher
resumes the saved request, even after a disconnect. An already published
checkout returns a page even when delivery is late. Unregistering a family
invalidates its search IDs. Note search can save a receipt and result, so
the tool advertises mutation even though legacy lookup remains direct.

### Measuring search and recovery

Run on Linux with the [release workload](../spec/Muninn/ReleaseBudget.lagda.md),
a cached local encoder, and the same disposable database prerequisites as
the integration suite. Finish other builds before collecting measurements.
The following smaller diagnostic checks the runner and intentionally fails
the release size and sample requirements.

```sh
cargo build --release --workspace --locked --offline
cargo build --release -p muninn-mcp --example search_budget --locked --offline
export MUNINN_REPORT_DIR="$(mktemp -d)"
FILES=300 SAMPLES=5 DELTAS=2 MUNINN_TEST_TIMEOUT_SECONDS=1200 \
  bash muninn-setup/test-persistence.sh "$(command -v python3)" "$PWD/muninn-setup/measure-search.py"
target/release/examples/search_budget < "$MUNINN_REPORT_DIR"/muninn-measure-*/observations.jsonl
```

Use a new report directory per run. For the reference workload use 10,000
files, 100 warm samples per checkout and mode, and enough independent
100-file deltas to reach 100 overlapping admissions per cohort. Increase
the fixture timeout accordingly. Each delta creates 1,000 new passages.
The collector alternates checkouts across six modes while the database
reports outstanding vectors. It restarts the watcher after an unobserved
rename and checks publication. Inspect the emitted wire responses, timing
ledger, process samples and child logs together.

The Rust evaluator reads a single closed run. Use unique UUIDs and a shared
monotonic nanosecond clock. An accepted row with no reply counts as a miss
unless removal occurred by its cutoff. Optional publication and resumption
timestamps measure a continuation separately. The isolated run assumes
continuous external availability. Its client includes stdio transport time
and estimates admission from the server's save duration. Polling bounds the
observed repair interval. Group memory uses sampled proportional resident
size and the raw log includes RSS and high-water marks. Samples can miss
brief peaks. This is a performance check only. It does not establish the
hardware conditions, exhaustive ranking correctness or runtime refinement.

### Checking search quality

See the [isolated retrieval measurements](search-replay.md) for the indexed
comparison, quality breakdown and remaining exact-search latency gap.

The generated fixture writes `stationary-quality.json`. It compares each
stable page with its exact reference, including short pages, and reports
empty references separately. The gate is 95% mean recall@10 over nonempty
references. Hybrid success@10 uses the declarations generated for each
known query. The stationary fixture alone cannot qualify a release.

For a frozen local PostgreSQL copy with the same 512-dimensional Potion
profile, use the optional read-only replay. It needs a private Unix socket
and the `postgres` database and role. Load the family schema's chunks,
checkouts, checkout file versions and indexes. Use a different family
and prompt file for each required group. Supply a cached model. Each
line of the prompt file is a query, optionally followed by a tab and
space-separated relevant chunk UUIDs judged before retrieval. Keep the
input private. The ordinary test fixture does not supply a user snapshot.

```sh
HF_HUB_OFFLINE=1 REPLAY_SOCKET="$socket_dir" REPLAY_FAMILY="$family_uuid" \
  REPLAY_PROMPTS="$prompts" cargo test --locked --offline -p muninn-core \
  --lib replay_snapshot -- --ignored --nocapture
```

The replay selects the active indexed checkout with the most file versions.
Set `REPLAY_NARROW=1` to retain only versions whose MD5 digest starts
with zero. Sample columns give the zero-based query number, total visible
chunks, usable vectors, candidates, approximate, hybrid and exact times
in microseconds, semantic matches, reference length and hybrid length.
The final lines report hybrid successes and judged count, then semantic
credit in units of 1/2520 and scored count. Sum credits and denominators
before applying the threshold. The times cover retrieval and hydration.
They exclude model startup, admission, embedding and MCP transport.
Run separate clients together to measure overlap. Preserve their begin
and end times and the group reports. A release also requires the workload
and timing evidence described in [SearchQuality](../spec/Muninn/SearchQuality.lagda.md).

### Current limitations

- No 100-worktree load measurement or established large-delta latency/recall budget.
  Delta search cost grows with changed chunks; graph reconstruction can parse
  many files even when chunks/vectors are reused.
- Git search reports the selected snapshot's generation and its recorded Git
  suspension and partial-index state. Search does not rescan the filesystem to
  certify that the published view is current.
- `status PATH`, `pause`, `resume`, `remove` look up the registered locator, not
  arbitrary worktree paths. `config PATH --json` and code searches resolve families.
- Hybrid fusion multiplies vendor scores by 3/10. The watcher can fill
  pending vectors independently of text search. An absent vector remains
  in the [coverage denominator](upgrading.md#verify-search-coverage).
- New families snapshot global provider/model settings. Use the guarded
  `recreate_index` MCP operation to change an existing profile. It preserves
  authored notes and clears derived vectors so an old profile cannot be reused.
- `dsn_override` is parsed but unused. Authentication and
  TLS policy, including its real-server regression matrix, is documented in
  [Database credentials and TLS](database-connections.md).
- Formal models contain abstractions and known runtime mismatches. See
  [the proof boundary](../spec/README.md); type-checking alone does not close them.

## Changing migrations

Existing migration blocks are immutable: their recorded identity/checksum matters.
Append semantically related blocks to the appropriate file, or introduce a semantic
filename for a distinct set. Do not rename existing files or introduce numerical
names merely to force ordering. Kryzhen orders by dependencies, including implicit
in-file predecessors.

`db.rs` embeds the public and repo directories and calls the Kryzhen library with
an explicit target schema. Each block commits with its record; the whole set is
not an outer all-or-nothing transaction. Preparation can resume after partial
completion. AGE lifecycle is coordinated separately through its API.

Normal startup/preparation applies pending migrations. Read-only inspect/check/
preflight do not. Users do not need a separate migration script for upgrades.
See [Upgrading](upgrading.md).

## Contributing to parsers, embeddings and specifications

Parser grammars, chunking and relationship extraction are in
[`parser.rs`](../crates/core/src/parser.rs). Test representative source and edge
cases, including generated/minified files; multiple symbols on one line must not
multiply identical source spans into thousands of chunks.

Embedding implementations live in [`embeddings.rs`](../crates/core/src/embeddings.rs).
Adding a model requires agreement on a stable dimension and corresponding policy
validation. Backend credentials belong in global configuration, not saved family
policy JSON.

Agda models live under `spec/`; [`spec/README.md`](../spec/README.md) distinguishes
abstract laws from implementation guarantees and lists current gaps. For a final
aggregate type check, from the source root:

```sh
nix develop --command sh -c 'cd spec && agda Muninn.lagda.md'
```

Type-checking proves statements of that model, not a refinement proof of the Rust,
SQL, Git detector or AGE implementation. Do not weaken a model just to describe an
implementation defect. Historical plans are retained as records and marked as such;
use this guide and current source for implemented behavior.
