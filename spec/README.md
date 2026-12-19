# Formal specification and implementation boundary

[`Muninn.lagda.md`](Muninn.lagda.md) is the aggregate entry point. These modules state mathematical
contracts for chunks, policies, registration, checkout views and indexing. They
are not generated Rust and do not constitute a refinement proof of the running
application. [Development](../docs/development.md) describes the 2.1.0
implementation; historical proposal/status records remain under `docs/plans/`.

The [reading guide](../SPEC-READING-GUIDE.md) links to the literate modules by
operation, along with their Rust adapters and tests.

## Application guarantees

Read [Purpose](Muninn/Purpose.lagda.md) first. The [source inventory](Muninn/SourceInventory.lagda.md)
defines the independent denominator. [Service](Muninn/Service.lagda.md)
proves refinement, and [Dispatcher](Muninn/Dispatcher.lagda.md) requires
evidence for every path before a system can dispatch. Verification of this
contract and certification of a specific implementation are separate.

## Current implementation in brief

The application uses one schema per family, managed through Kryzhen. Checkouts
share immutable file versions and chunks through ordinary membership references.
Each checkout publishes its own membership and structural snapshot in one
transaction. Structural search can use older AGE graphs until their checkout
publishes a replacement snapshot.

Family policies/default histories are in the database. A TUI and guarded JSON
interface provide configuration and metadata preflight, with explicit first start.
Enabled families discover worktrees automatically. Incomplete merge/rebase or
conflicted Git state retains the last completed index until reconciliation can
publish again.

Those runtime statements are established by code and implementation verification,
not solely by the model's type check.

## Checkout publication for 1.4.0

[Checkout publication and sharing](CHECKOUT-PUBLICATION.md) governs the 1.4.0
rewrite. Each checkout advances its own stable view of shared immutable
versions. Ordinary indexing and searches can proceed concurrently, and
invalidation of a path preserves compatible work already prepared for others.
`Muninn.CheckoutPublication` states and proves the selector, admission, and
preparation laws.

## Historical serialized selection maintenance (issue #203)

The earlier restart contract was
[serialized selection maintenance](ISSUE-203-SERIALIZED-MAINTENANCE.md).
It permits temporary family unavailability and transaction retry instead of
requiring concurrent cleanup, durable reader pins and cleanup receipt machinery
for this operation. `Muninn.SerializedMaintenance` specifies its general laws.
The linked contract states the superseded obligations, retained sharing and rule
semantics, runtime mapping, verification, and limits. The local implementation
uses `maintenance.rs` and an additive migration; this document does not claim
the released binaries implement that protocol.

## General laws represented

| Modules | Scope |
| --- | --- |
| `Worktree`, `FileMap` | Abstract file lookup over stable baselines, overrides/deletions and minimal differences |
| `CheckoutPublication` | Checkout-local selector updates, independent publications, ordinary search admission, and per-file continuation |
| `Schema`, `Storage` | Application/graph roles, readiness evidence, family isolation and abstract publication/reference lifetimes |
| `GraphMembership` | Selected-view symbol/edge membership and endpoint visibility; no compiler name-resolution proof |
| `Config`, `Policy`, `Registration` | Bootstrap/policy separation, frozen defaults, revision guards, registration intent/retry and authorization preservation |
| `IndexFsm`, `Index`, `CheckoutState`, `Cli` | First-start and subsequent-work gates, checkout reconciliation, retained views during blocked Git operations and abstract command intents |
| `Types`, `Embeddings`, `Knowledge` | Chunk/vector validity and knowledge-scoping contracts |
| `AdvisoryLock`, `Concurrency` | Index exclusion/preemption and watcher coordination contracts |

`FileMap.movingBasePreservesWorktree` and `movingBaseKeepsMinimalDelta` state
representation laws. Functional maps and retained baseline abstractions are
mathematical models; they do not require physical persistent trees or copying
unchanged chunks. A predicate requiring isolated assignments does not prove that
a particular live SQL registry satisfies it.

The [operation catalog](OPERATION-CATALOG.md) inventories current and planned
entry points without modeling search algorithms or unsaved editor drafts.
The dispatcher and runtime coverage remain separate obligations.
## Internal symlinks

`SymlinkTraversal` resolves ordinary internal links one path component at a
time. Every intermediate expansion stays within the selected checkout.
Termination is derived from a proof-only measure that decreases on each
internal expansion; it does not prescribe runtime storage or a new service. `SymlinkSelection` applies Git and ordered rule-match
observations independently to each visible path, preserves the underlying
filesystem object identity, and proves that separately included paths remain
visible. A complete logical scan covers every visible path that resolves to a
file.

The modules require a consistent filesystem observation and a valid decreasing
measure; they do not derive either from filesystem operations. Git and rule
observations must correspond to the checkout and its actual policy. The
filesystem, Git, path-encoding and complete-scan correspondence remains an
implementation obligation, including integration with the Git-backed selection
work in #26 and the correspondence work in #52.

`Dialogue` models clarification and response steps without changing the task,
completed work or modeled world, and retains prior information for later turns.
Its guidance carries an explanation and next action. The dispatcher must still
connect actual requests and prerequisites to these transitions; nonempty text
alone does not prove that an explanation is useful. Issue #20 remains open.

`RequestState` uses the closed catalog and complete typed operation inputs for
request identity. Admitted changes include an internally resolved owner that
must match the typed target; compact used-ID markers retain no owner or request
content. Registration still needs its resolved family binding (#32). It models
admission, continuation and committed receipts, and connects clarification to
the conversation state.
The modeled request cannot execute with incomplete latest context or while an
answer is pending, and the generic receipt path cannot complete arbitrary data
changes. The later dispatcher must establish that reconstructed inputs express
the original task and each operation meets its independent outcome; adapter
normalization and Rust correspondence also remain outstanding (#51–#52).

[Family note state](NOTE-STATE.md) defines family and worktree visibility,
atomic note changes with request receipts, profile recreation and preservation
of unrelated state. The adapter preserves historical literal note keys and
uses stable checkout IDs for new scoped notes.

## Known model/runtime gaps

These are unresolved correspondence obligations, not authorization to weaken the
model or silently change the application during a documentation edit:

| Area | Model | Current runtime |
| --- | --- | --- |
| Graph ownership | `Storage.SchemaAssignment` maps a family to a `SchemaPair`; `sameFamilySameSchemaPair` covers both roles | New structural snapshots live in the family application schema. Compatibility reads can still reach older checkout AGE graphs |
| Curated knowledge receipts | `KnowledgeState` and `NoteRequests` model notes and durable request receipts | The MCP adapter enforces scope and commits receipts for changes with a supplied operation ID. Legacy calls omit the ID |
| Removal | `Cli` distinguishes abstract directory/family intents | MCP unregister preserves policy and notes while clearing code. MCP forget also removes family-owned notes. Legacy `remove PATH` uses the registered locator and retains its historical behavior |

Other abstract fields/constructors should be traced to their concrete runtime
representation before asserting equivalence. Passing a type check does not close
these gaps. The current model still contains terminology from earlier baseline
and schema-pair designs; do not treat historical physical-layout suggestions as
current implementation instructions.

## What the proofs do not establish

The model does not prove the correctness of Git discovery, filesystem reads,
canonical-path conversion, JSON/glob parsing, SQL migrations, transaction drivers,
AGE APIs or the Rust implementation. AGE readiness and graph ownership require
runtime verification against actual catalog state. A filesystem watcher and a
quiet interval do not provide an atomic snapshot against arbitrary external writers.

SQL storage sharing, garbage collection, HNSW recall, name-based relationship
resolution and performance at 100 worktrees require implementation analysis and
measurement. Integration tests exercise concrete scenarios; they are distinct
from universally quantified Agda laws.

## Checking and changing the model

From the source root, final aggregate verification is:

```sh
nix develop --command sh -c 'cd spec && agda Muninn.lagda.md'
```

Use a persistent `agda --interaction-json` process in the project environment for
proof development, then check the aggregate. Preserve general quantified laws
and the existing safe options. `Muninn.Float` retains its primitive Float boundary.
Do not add a postulate, weaken a guard or substitute a concrete example simply
to make a proof pass. A behavior or architecture change needs explicit agreement;
an implementation discrepancy is evidence to investigate, not permission to
rewrite the specification to fit it.

## File-size admission

`FileLimits` specifies raw-byte limits and text-only coverage when structural analysis is unavailable. `IndexFileLimits` models a batch of already-selected files: files within the family limit proceed while oversized files receive guidance. The selection predicate is supplied by the separate selection specification; integration with the implementation remains to be verified.

## Exclusion acceptance

`Muninn.ExclusionAcceptance` commits the new family policy, a fixed workset
captured from the family record inventory, and the active request receipt as
one state transition. A later policy change supersedes prior tasks and preserves
other request receipts. The worker must check current policy and references
before deleting; this module does not prove worker convergence or correspondence
with Rust or database transactions.

## Compatible work reuse

`ReusePolicy` identifies analysis by exact bytes and versioned settings, and vectors by exact input and profile. Completed compatible work is reused; source spans are unique half-open byte intervals. Ordinary indexing retains saved work, while an explicit clean rebuild clears only the selected family. The cache-to-storage correspondence remains under #52.

`IncrementalObservation`, `IncrementalIdentity`, `IncrementalStructure`, and
`IncrementalPublication` specify event coverage, exact-input reuse, selected
structural relationships and guarded publication. See
[incremental reconciliation](INCREMENTAL-RECONCILIATION.md) for the explicit
filesystem, parser, policy and runtime correspondence boundaries.

## Staged text and vectors

`StagedContent` permits text and symbols to publish while vector work remains pending for either file tier. Vector readiness requires a valid value for the same source and embedding profile, and coverage is derived from the stored state. Runtime correspondence and compatible-work reuse remain separate obligations.

## Status and usage

`StatusReport` reads saved request and indexing progress, reports vector coverage from published content, and exposes stored guidance when vector work needs attention. It distinguishes a saved result from an independently verified cleanup outcome and checks for recorded cleanup work. Usage rows are structured and separate from local logs, whose default retention is seven days. These are specification guarantees; the running implementation still requires correspondence work.
## Lock ownership and handoff

`LockOwnership` models the earlier indexing mutex and distinguishes the
session and request holding it from the owner of a publication transaction.
Release, preemption and session loss preserve committed work. This ownership
model does not require a family-wide mutex for ordinary 1.4.0 operations.
Exceptional coordination follows the
[checkout publication contract](CHECKOUT-PUBLICATION.md).

## Repository identity and registration

`RepositoryIdentity` distinguishes database identities from locations and Git/filesystem identity evidence. Confirmed moves preserve identity, uncertain associations require context, and explicit directory-to-Git conversion retains the registration. `RepositoryRegistration` models atomic registration, retry and isolation of other families. Runtime correspondence remains separate.

## Retirement and reclamation

`Retirement` requires 60 seconds of confirmed absence before retirement. Uncertain inspection is not absence; verified identity reactivates the registration. Retired index data is reclaimed as soon as the existing cleanup transaction establishes that it is unneeded and unprotected, without an additional retention period.

## Repository removal

`RepositoryRemoval` models unregistration and forgetting as an accepted request, waits for earlier readers and work, and commits removal with permanent request-ID markers. Unregistration preserves modeled notes and settings; forgetting removes records owned by the family. Simultaneous removal requests share cleanup, with an explicit forget selecting the wider scope. The model checks that a pending removal prevents reader admission, publication and reactivation. The proofs cover interruption, admissible store state and preservation of unrelated modeled records. Completed receipts whose recorded request ownership includes the family are compacted in full. Forgetting also removes repository-attributed usage records, log entries and buffered entries before completion. The model requires accurate ownership attribution; correspondence to real saved results, log files and runtime effects remains a separate obligation.

## Fair scheduling

`FairScheduling` reserves configurable interactive capacity, yields a single shared slot when an interactive request waits, and gives waiting background work fair turns under an explicit productive-work assumption. Yield preserves the accepted job, authorization and committed results. Runtime scheduler correspondence remains a separate obligation.

## Index work control

`IndexWorkControl` separates registration from explicit first-start authorization. It describes accepted work surviving client disconnection, pause (including Ctrl-C) and resume preserving progress, and cancellation removing the work while keeping committed results. The cleanup is modeled as part of cancellation; correspondence to runtime effects remains a separate obligation.

## Embedding profile recreation

`ProfileRecreation` treats a profile change as an atomic replacement of derived data. It preserves repository identity, settings and curated notes, removes the affected code and note vectors, and leaves other families unchanged. A repeat after completion preserves rebuilt data. Storage and implementation correspondence remain separate obligations.

## First-search readiness

`FirstSearch` retains the query and selected checkout across reconnection, arranges authorized indexing when no view is available, and continues once a view is ready. Coverage distinguishes unavailable, stale, partial, Git-suspended and observed-current states. Result evidence requires the selected stored view and the admitted family selection rules. The Git and filesystem observations must correspond to actual external state.

## Eligible text and semantic retrieval

[Retrieval](RETRIEVAL.md) binds matches to the current eligible checkout, actual
postings and vector associations, the stored binary32 representation and
binary64 scoring. Stored vector payloads stay uninterpreted; the adapter
supplies the typed decode with a consistency obligation. Exact mode requires
global completeness; approximate mode reports its weaker candidate guarantee.
All responses preserve numerical and page bounds and expose actual semantic
coverage. Source-provider and final dispatch correspondence remain the
existing series obligations.

## Structural search candidates

`StructuralSearch` returns name-based relationship candidates over the selected
published structural snapshot, not compiler-resolved bindings. Both endpoints
must be stored symbols visible under the current policy with actual source
evidence, and the edge must be family-owned and in the selected view. Ordering
is related-symbol path, position, then edge identity; every candidate is
retained. See [structural search](STRUCTURAL-SEARCH.md). Payload decoding and
implementation correspondence remain separate obligations.

## Crash injection for exclusion

`CRASH-BOUNDARIES.json` names the exclusion operation's commit boundaries
(admission, deletion batches, receipt checkpoints, follow-up capture,
finalization) and `muninn-setup/crash-injection-check.sh` checks them inside
the guarded disposable fixture against the adapter's `CRASH_BOUNDARIES`
registration. The adapter registers all five boundaries
(`crates/core/src/cleanup.rs`) and `scripts/check_crash_boundaries.py`
verifies the registration in the pre-commit hook and CI; retry assertions land
with the adapter and never as a happy-path substitute.
See [crash injection](CRASH-INJECTION.md).

## Final coverage audit

[AUDIT.md](AUDIT.md) records the complete verification pass (aggregate plus
all mechanical checkers and their tests) and the honest gap list: the seven
record categories realized by #202, the exclusion cleanup adapter with
registered crash boundaries from #203, the administration MCP adapters from
#204, the missing CLI interrupt handler, and runtime correspondence as an
explicit boundary for every operation family. The audit never claims that
type checking proves Rust correct.

## Record and effect correspondence

`RECORD-CORRESPONDENCE.json` maps every formal `OwnedState.Body` constructor to
its physical realization (table, column, derived representation or an explicit
unmapped status), and `check_record_correspondence.py` enforces both directions
against the workspace write statements: undeclared statements, missing
manifest entries and drifted sites all fail. All 36 categories are mapped;
the seven previously unmapped ones have family-owned tables
(`accepted_work`, `active_readers`, `cleanup_work`, `continuations`,
`legacy_files`, `receipts`, `staging`). See
[record correspondence](RECORD-CORRESPONDENCE.md). Matching names does not
prove transition semantics; crash injection and the final audit remain #53/#54.

## Proof-carrying dispatcher

The dispatcher requires both local database contracts and system-wide
evidence over raw histories. It excludes local editor actions from database
dispatch. See [the dispatcher contract](DISPATCHER.md).
Catalog/coverage consistency is enforced mechanically by the three catalog
checkers (#48–#50); Rust correspondence and the final audit remain #52–#54.

## Historical moving-base publication

`ContentPublication` fixes the publication result independently of the storage transaction: the current family selection policy is applied to the completed selected file map, the shared base advances for a base publication, other checkouts retain their completed maps filtered by the current policy, and stored rows are checked against those calculated maps. `ContentViews` projects actual base and delta binding rows into logical maps; `GenericFileMap` supplies the logical map algebra. `Plan` proves map resolution and minimal overlays; `PolicyGuard` reads the expected immutable policy pointer inside the shared transaction and returns to the corrective dialogue when it changed; `Outcome` fixes the real final world including other-checkout isolation, structural snapshot publication, captured obsolete references and the durable cleanup task; `Prepared` carries the adapter's actual `ReceiptLedger.Effect` with its commit proof and the fixed outcome; `Run` composes the guarded effect with the receipt checkpoint and proves commit, retry, boundary and convergence. Storage realization and Rust correspondence remain separate obligations (#51, #52).

## Continuation state

`Muninn.Continuation` describes an idle continuation, a running call, a
request to restart, and completion. Starting a later page requires the original
view to be available and valid. Each continued page preserves earlier pages, and entries carry eligibility
evidence. Only a running call
holds the view in this model. The interpretation of availability, validity,
eligibility and holds must be connected to the actual stored views and
dispatcher; this module alone does not prove Rust or database correspondence.

Database specifies the shared logical transaction semantics. Its correspondence to Rust and PostgreSQL is a separate obligation.

GeneralRecovery defines the shared interruption and retry contract. See RECOVERY.md for its environment and dispatcher boundaries.

`CheckoutState` states per-file progress and policy-filtered visibility over stored checkout views. Connecting its reconciliation transition to storage publication and proving runtime correspondence remain open; this module alone does not establish those guarantees for Rust.

ApplicationWorld describes logical ownership, reference invariants, and world-level outcomes. See APPLICATION-WORLD.md for the storage boundary. Runtime correspondence and dispatcher integration remain separate work.
## Shared database effect semantics

`Muninn.Database` defines one finite-store meaning of reads, scans, writes,
deletions, bounded predicate deletion, commit and rollback. Transaction reads
observe tentative writes; abort discards the complete tentative state. Only a
completed transaction publishes a new store.

Its general laws establish deletion absence, preservation of other keys,
visible writes, complete rollback, retention under selection and strict size
decrease when a deletable record exists. The deletion bound counts deleted
records rather than examined records, so a retained prefix cannot prevent
progress.

This is the common effect foundation for the authoritative specification. It
is not yet connected to every product operation, and it is not a proof that
Rust, SQL or AGE effects implement these semantics. Closed operation dispatch,
complete persistent-state coverage and implementation correspondence remain
explicit obligations of the specification series.

## Shared recovery contracts

`Muninn.Recovery` uses the fixed database transaction semantics to define scripts,
all committed prefixes, interruption and completion. Its general laws characterize
the first atomic boundary, unchanged worlds after returning a result, and prefix
composition. Tentative statement effects are never published before commit.

The `Recoverable` interface requires preservation at every committed prefix, interruption/retry convergence
and constructive termination proofs. The outcome and preservation relation are
interface parameters fixed by the caller; an operation cannot supply weaker ones
as record fields. This is a specification interface, not a runtime change or the
completed closed dispatcher. Catalog integration remains a separate obligation.

These are local execution laws once a transaction can execute against the given
world. Database outages and waiting for external input belong in the application
protocol; this interface alone does not establish eventual service availability.

## Fixed-workset progress

`Muninn.Workset` supplies a finite-manifest cleanup kernel with proof-carrying
scan decisions, non-starvation behind blocked records, strict productive progress
and preservation of saved checkpoints outside the captured IDs.
See [the workset contract and environment assumptions](WORKSETS.md). This does
not yet implement the exclusion worker or prove Rust/SQL correspondence.

## Complete owned-state inventory

`Muninn.OwnedState` represents each owned record category, including pending
work and control state, with explicit owner placement, unique identities and
typed strong references. It proves preservation of other owners and of whole
world admissibility when removing an unreferenced record.

See [the source inventory and model boundary](OWNED-STATE.md) for every current
storage category, agreed state still absent from Rust, weak-reference semantics
and remaining operation-specific obligations. This is an ownership/reference
foundation, not the completed product state machine or a runtime cleanup fix.

## Closed operation and adapter catalog

`Muninn.CatalogInputs`, `Muninn.Catalog` and `Muninn.CatalogSources` give shared
semantic input types, separate finite background jobs, closed current MCP names,
local UI/control inputs, exhaustive outcome ownership and source assignments.
General laws establish wire-name round trips, exclusion of unknown names from
the current tool set and transport-independent outcome ownership.

See [the operation source inventory and coverage boundary](OPERATION-SOURCES.md).
This catalog has no raw-script request constructor or execution dispatcher.
Individual outcome/progress proofs, corrected input admission and Rust coverage
remain required before the final proof-requiring dispatcher can be installed.

## Generic corrective dialogue

`Muninn.Dialogue` defines context reuse, batched corrections, actionable guidance,
explicit alternatives and certified admission/completion around the closed
catalog. General laws preserve known facts and work, keep dialogue effects out
of the persistent world and rule out consecutive internal assessment steps.
See [the dialogue contract and integration boundary](DIALOGUE.md). Missing context
uses the same restatement dialogue regardless of why it became unavailable;
this adds no special persistence for unidentified repositories.

## Normalized mutation and job identity

`Muninn.Canonical`, `Muninn.RequestCodecs` and `Muninn.RequestIdentity`
compare complete typed inputs, with record reconstruction proofs, exhaustive
constructor coverage and transport-independent meaning. Ordered rules and all
actual field values remain significant. See [the identity contract and adapter
boundary](REQUEST-IDENTITY.md). The receipt/admission integration is described
below; these formal modules add no runtime persistence behavior.

## Durable request receipts

`Muninn.ReceiptTypes` and `Muninn.ReceiptLedger` refine receipt state in the
existing owned world. Acceptance, checkpoint commits, replay and ID-only
retention use the shared database semantics, with mandatory receipt-isolation
proofs for business effects. See [the state machine and integration
boundary](RECEIPTS.md). Operation outcomes, physical adapters and worker
progress remain separate obligations; no runtime persistence is added.

## Identity-aware corrective admission

`Muninn.IdentityDialogue` and `Muninn.RequestAdmission` bind context recovery,
normalized identity and receipt-first replay to the generic dialogue model. The
transaction-bound gate requires identity/prerequisite certificates and preserves
accepted work while asking for clarification. Completion answers require both
the independent outcome and a durable receipt. See [the integration contract and
remaining adapter/dispatcher obligations](IDENTITY-ADMISSION.md).

## Independent exclusion outcomes

`Muninn.ExclusionOutcomes` derives need and temporary protection from every
owned record category and defines complete-world capture, safety and completion
contracts. Mixed snapshots are projected without retaining excluded members;
rootless components cannot justify their own retention. See [the outcome model
and cleanup-core boundary](EXCLUSION-OUTCOMES.md). `ExclusionRecovery` connects
actual committed cleanup passes to the common interruption and retry protocol.
Every interrupted prefix preserves the original safety contract. A retry uses
the same captured IDs and reaches the independent outcome after temporary holds
are released, subject to complete coverage of the current family records.
Scheduling, newly introduced blockers and the assembled worker remain separate
obligations; no runtime cleanup is implemented here.

## Finite exclusion classification

`Muninn.FiniteClosure` and `Muninn.ExclusionClassifier` construct exact decisions
for lasting need and temporary protection in the complete owned world. Their
size decrease and saturation proofs handle cyclic dependencies without arbitrary
cutoffs. See [the classifier and remaining cleanup boundary](EXCLUSION-CLASSIFICATION.md).
No deletion effects or runtime cleanup are implemented by this slice.

## Bounded cleanup effects

`Muninn.CleanupStorage` and `Muninn.CleanupEffects` prove complete-world safety,
reference/identity preservation and actual committed deletion/projection effects
for current-snapshot cleanup. Their mutation bound is indexed by the database
transaction itself. See [the transaction contract and convergence boundary](CLEANUP-EFFECTS.md).
Progress and retry convergence remain #73 under #70; no runtime cleanup is added.

## Finite active cleanup passes

`Muninn.CleanupProgress` proves strict decrease of actual deletion/projection
effects, bounded arbitrary mutating traces and a total current-world cleanup
pass. Repeating a stopped pass without state changes performs no edits. See
[the progress kernel and completion boundary](CLEANUP-PROGRESS.md). Worker
integration remains unfinished under #84.

## Cleanup completion and constructive progress

`Muninn.CleanupCompletion` constructs the existing completion certificate when
no requested cleanup remains. `CleanupOrder` and `closedComponentProgress` prove
that a closed, nonempty group of unneeded, unprotected records contains an
actual eligible deletion. Diagnostic-only stopped-state classifications have
been removed. See [completion and constructive progress](CLEANUP-COMPLETION.md).
The runtime worker and its integration remain unfinished under #84.

## Historical cleanup preservation

`Muninn.CleanupHistory` derives the existing original-to-final safety contract
for actual cleanup traces and resumed passes from admissible stores. It proves
need/protection persistence and composes projected snapshot content. See [the
historical frame and external-recovery boundary](CLEANUP-HISTORY.md). External
transitions and full eventual recovery remain #81 under #77.

## Original-request cleanup completion

`CleanupAlignment` derives the full existing `ExclusionOutcomes.Complete`
contract for the original world from actual cleanup traces and the final
observed completion certificate. `CleanupReverseViews` and `CleanupReverseNeed`
rule out new visibility and permanent need introduced by cleanup. The executable
pass and resumed-pass corollaries preserve the fixed captured identities.
See [completion alignment](CLEANUP-ALIGNMENT.md) for the proof and external-recovery
boundary. These are formal laws, not runtime cleanup implementation.

## Executable cleanup completion

`CleanupLoop.Run.finishes` proves that the executable deletion/projection pass
reaches the existing full completion contract after pending use is released.
`CleanupReleased` proves that actual edits preserve this condition. Bounded
follow-up captures cover newer blocking records and preserve the original task
record and captured IDs. See [executable cleanup completion](CLEANUP-LOOP.md).
Admission and scheduling integration remain #84; this is not a runtime cleanup fix.

## Reader admission during cleanup

`CleanupAdmission` checks canonical roots and the proposed new reader's exact
footprint against all saved cleanup worksets in one shared transaction. It
prevents new direct or indirect holds on pending records while preserving
existing holders, task IDs and receipts. Proposals that still touch pending
data take the existing current-view replanning continuation without writing a reader. See
[reader admission](CLEANUP-ADMISSION.md). View production and lifecycle/scheduling
integration remain #84.

## Reader resumption after cleanup

`CleanupResumption` derives the admission guard from the completed fresh family
cleanup pass, then executes the existing reader transaction for the original
request. Its shared script has a constructive completion proof and preserves
saved task worksets. See [reader resumption](CLEANUP-RESUMPTION.md). Canonical
view production, holder lifecycle and scheduling remain under #84.

## Releasing completed readers

`ReaderRelease` removes a completed search’s private reader record atomically,
preserves indexed records and other holders, and proves retry idempotence.
`ReaderReleaseCleanup` executes release followed by productive cleanup and
proves the full cleanup outcome when other pending use has ended. The shared
store and admission enforce private reader identities. See [reader release](READER-RELEASE.md).
Lifecycle scheduling and current-view production remain under #84.

## Durable follow-up cleanup capture

`CleanupScheduling` commits a fixed follow-up workset and its existing receipt
checkpoint atomically. It preserves original tasks, derives the worker intent
from the persisted IDs, and proves old-checkpoint retries do not recapture.
See [durable follow-up capture](CLEANUP-SCHEDULING.md). Full lifecycle scheduling,
current-view production and policy integration remain under #84.

## Fresh tracked record incarnations

`RecordAllocation` constructs an incarnation outside the complete row/weak-ID
reservation set and uses it inside the shared reader and task transactions.
The existing admission guards, durable captures and receipt retry guarantees
remain. See [record allocation](RECORD-ALLOCATION.md). Current-view production
and lifecycle integration remain under #84.

## Database access and request resumption

`DatabaseStartup` models automatic reconnection and operation restart after transactional rollback. It retains configured bootstrap data and requires application migration and AGE graph readiness before an operation runs. The model does not establish correspondence with real migration boundaries or connection drivers.

`DatabaseResumption` keeps known conversations responsive without a database
transaction while access is unavailable, then resumes or replays actual saved
work through the current shared receipt. It preserves context and bootstrap
credentials across connection observations. See [database resumption](DATABASE-RESUMPTION.md).
Initial bootstrap, migrations and full runtime integration remain under #46.

## Exact search read footprints

`Protected` derives its dependency scope from the stored holder origin. Search
readers follow their saved-view references; background work keeps its existing
attachment scope. The exact classifier, admission guard, cleanup preservation
and reader-release proofs use that same rule. See [search footprints](READ-FOOTPRINT.md).
Fresh-view production and full lifecycle integration remain under #84.

## Private execution bookkeeping

The shared admissibility invariant now prevents strong references to readers,
cleanup tasks, accepted work, continuations and receipts. Admission checks the
same predicate; private records' no-incoming-reference guard is derived.
Cleanup captures carry the same typed request ID as their accepting receipt.
See [private bookkeeping](PRIVATE-BOOKKEEPING.md). Full lifecycle integration
remains under #84.

## Verified cleanup-task completion

`CleanupFinalization` checks the actual saved workset, then removes its private
task and updates its existing receipt atomically. The original request stays
active while sibling tasks remain and finishes only after its last task.
Productive cleanup constructs readiness; unresolved work keeps the whole store
and continues the conversation. Retry, indexed-data preservation and
compact-marker retention are proved.
See [task completion](CLEANUP-FINALIZATION.md). Policy selection, fresh-view
production and full lifecycle scheduling remain under #84.

## Current published views

`PublishedViews` distinguishes the checkout's current published structural
view from older retained snapshots. Publication references provide permanent
reachability; a stored snapshot is not itself a root. The model states uniqueness
and checkout agreement, and preserves cleanup/history laws with the corrected
references. See [current views](CURRENT-VIEWS.md). Fresh-view construction,
publication and closed-catalog enforcement remain under #84.

## Filtered snapshot preparation

`SnapshotPreparation` reads an actual source snapshot, allocates inside the
transaction and inserts its independently specified filtered copy before
invoking the publication continuation. The copy is canonical in the resulting
store; original records, receipts and current-view invariants are preserved.
See [snapshot preparation](SNAPSHOT-PREPARATION.md). Association replacement,
receipt sealing and full lifecycle assembly remain under #84.

## Current-view selector replacement

`ViewReplacement` guards the actual current association and target checkout,
then replaces only that private selector. Shared admission prevents selector
holds; existing snapshot data, receipts and current-view invariants survive.
Unresolved contexts roll back through the existing continuation.
See [selector replacement](VIEW-REPLACEMENT.md). Complete publication
composition, canonicality and receipt replay remain under #84.

## Canonicality across publication writes

`PublicationVisibility` derives unchanged binding, symbol and edge observations
from actual snapshot/selector/receipt writes and proves canonical filtering
persists. The policy input stays fixed; the entrypoints still compute query
facts from the actual world. See [publication filtering](PUBLICATION-VISIBILITY.md).
Receipt-sealed publication composition and reader resumption remain under #84.

## Atomic current-view publication

`ViewPublication` commits the filtered snapshot, current selector and original
request checkpoint together. It derives canonicality after the actual writes,
preserves saved data/readers/worksets and proves interrupted retry convergence
without repeating allocation. See [view publication](VIEW-PUBLICATION.md).
Stored-policy selection, new-reader construction and full lifecycle assembly
remain under #84.

## Structural readers from the current view

`CurrentReader` selects the actual stored current snapshot and admits its saved
reader in one transaction. It preserves old rows/readers/worksets and derives
successful admission after the existing productive cleanup pass, including
canonicality under the new reader insertion. See [current readers](CURRENT-READER.md).
Query-specific footprints and full lifecycle assembly remain under #84.

## Current stored policy selection

`StoredPolicy` resolves typed policy-version contents and frozen defaults through
the actual current pointer. It constructs the effective rule inside the shared
transaction and redirects stale version/revision continuations to the current
rule. Resolution completeness and deterministic policy selection are proved.
See [stored policy](STORED-POLICY.md). Rule parsing, atomic policy acceptance,
history/supersession and full lifecycle integration remain separate obligations.

## Cleanup effects under current stored policy

`PolicyCleanupBatch` resolves policy and verifies the actual saved task before
executing the existing bounded deletion/projection effect in the same transaction.
It keeps the original capture, derives productive progress and preserves receipts,
protected data, stored policy and current-view invariants. See
[current-policy cleanup batches](POLICY-CLEANUP-BATCH.md). Complete acceptance,
supersession reporting and lifecycle scheduling remain under #84/#25.

## Total glob matching

`GlobMatching` gives explicit syntax-tree languages and a total match decision
through complete finite path splits. Its computed Boolean is sound and complete
for the independent relation; ordinary wildcards/classes cannot consume path
separators. See [glob matching](GLOB-MATCHING.md). Raw parsing, rule precedence,
ignored-parent traversal and selection integration remain under #26.

## Certified glob class scanning

`GlobLexing` scans escaped units and bracketed classes with actual source-grammar
evidence. Recognition completeness, deterministic meaning, source reconstruction
and strict suffix progress are proved for arbitrary input. See
[glob class scanning](GLOB-LEXING.md). Range interpretation, complete raw parsing
and selection integration remain under #26.

## Certified class-range interpretation

`GlobRanges` turns actual scanned class units into ordered singleton/range
meaning and constructs the matching atom from both source certificates.
Recognition completeness, deterministic atom/suffix meaning and inherited
source progress are proved. See [class ranges](GLOB-RANGES.md). The complete
selection integration is described in [Git authority](SELECTION-INTEGRATION.md).

## Certified raw glob tokens

`GlobTokens` assigns source-certified token meanings, including position-sensitive
recursive wildcards and compiled classes. Recognition, determinism, exact source
consumption and strict suffix progress are proved. See [raw glob tokens](GLOB-TOKENS.md).
Whole-body assembly and selection integration use these tokens; see
[Git authority](SELECTION-INTEGRATION.md).

## Complete raw glob-body parsing

`GlobBody` supplies actual position/group context and assembles certified tokens
into complete matcher trees. General laws prove full recognition, unique meaning,
a source-length transition bound and raw-pattern match soundness/completeness.
See [complete glob bodies](GLOB-BODY.md). Rule framing and policy integration are connected through
[Git authority](SELECTION-INTEGRATION.md).

## Source-certified rule framing and scope

`RulePatterns` compiles actual negation/root/directory framing around certified
bodies; `RuleScope` decides scoped and ancestor matching through complete finite
path splits. General laws prove recognition, unique compiled meaning and sound/
complete matching. See [rule framing and scope](RULE-PATTERNS.md). Entry admission,
Git precedence and traversal are connected through [Git authority](SELECTION-INTEGRATION.md).

## Ordered selection from compiled rules

`OrderedSelection` compiles complete ordered lists and resolves actual certified
matches from the Git default through frozen-default and family overrides. General
laws establish matching-tail precedence, unmatched preservation, deterministic
family decisions and vendor isolation. See [ordered selection](ORDERED-SELECTION.md).
Entry/Git admission and indexing/search/cleanup share the concrete
[selection integration](SELECTION-INTEGRATION.md).

## Strict policy admission and family selection

`StrictGlob` and `PolicyRuleAdmission` validate complete original-input policy
entries and lists, preserving quoted literals and the strict class requirement.
`AdmittedSelection` connects those certificates to normalized effective family
rules and deterministic selection. See [policy admission](POLICY-RULE-ADMISSION.md).
Git supplies batched defaults; traversal and stored-policy integration are
described in [Git authority](SELECTION-INTEGRATION.md).
