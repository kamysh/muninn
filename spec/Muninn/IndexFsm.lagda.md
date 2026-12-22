# Index lifecycle and checkout readiness

```agda
{-# OPTIONS --safe #-}
-- Proposed lifecycle: explicit first family start, automatic linked worktrees,
-- application/AGE pair readiness, and snapshot retention during Git operations.
module Muninn.IndexFsm where

open import Muninn.AdvisoryLock using (HolderKind; Fg; Bg)
open import Muninn.Types using (EmbeddingState; Embedded; Pending; Absent)
open import Muninn.Schema using (SchemaState; Missing; Migrating; Ready)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

data GitState : Set where
  Settled : GitState -- ordinary uncommitted edits are allowed
  Operating : GitState -- merge/rebase in progress, including a paused operation
  Conflicted : GitState -- unresolved index conflicts, even without operation metadata

data GitBlocked : GitState → Set where
  operationBlocked : GitBlocked Operating
  conflictBlocked : GitBlocked Conflicted

data IndexState : Set where
  Unindexed : IndexState
  Indexing : HolderKind → IndexState
  Indexed Watching Stale : IndexState

data BatchOutcome : Set where
  AllSucceeded SomeSucceeded : BatchOutcome

-- Source and destination family-start flags are explicit. Only a CLI start
-- can change false to true. Background indexing of any worktree requires true.
-- The pair's readiness and Git state are observations rechecked during work.
-- SchemaStep supplies the migration/AGE receipt contract for a Ready report;
-- this job FSM consumes that report, not the physical database catalog.
data Step : Bool → SchemaState → GitState → IndexState → Bool → IndexState → Set where
  cliIndex : ∀ {started} → Step started Ready Settled Unindexed true (Indexing Fg)
  cliReindex : Step true Ready Settled Indexed true (Indexing Fg)
  cliReindexStale : Step true Ready Settled Stale true (Indexing Fg)
  autoDiscovered : Step true Ready Settled Unindexed true (Indexing Bg)
  bgReindex : Step true Ready Settled Indexed true (Indexing Bg)
  bgReindexStale : Step true Ready Settled Stale true (Indexing Bg)
  finish : ∀ {k} → BatchOutcome → Step true Ready Settled (Indexing k) true Indexed
  fail : ∀ {s g k} → Step true s g (Indexing k) true Stale
  interrupt : ∀ {s g} → Step true s g (Indexing Fg) true Stale
  yield : ∀ {s g} → Step true s g (Indexing Bg) true Stale
  suspend : ∀ {s g k} → GitBlocked g → Step true s g (Indexing k) true Stale
  attachWatcher : Step true Ready Settled Indexed true Watching
  detectChange : ∀ {g} → Step true Ready g Watching true Stale

noAutoBeforeFamilyStart : ∀ s g before after →
  ¬ Step false s g before after (Indexing Bg)
noAutoBeforeFamilyStart s g before after ()

blockedCannotStart : ∀ {b s g before after k} → GitBlocked g →
  ¬ Step b s g before after (Indexing k)
blockedCannotStart () cliIndex
blockedCannotStart () cliReindex
blockedCannotStart () cliReindexStale
blockedCannotStart () autoDiscovered
blockedCannotStart () bgReindex
blockedCannotStart () bgReindexStale

indexingRequiresReadySchema : ∀ {b s g before after k} →
  Step b s g before after (Indexing k) → s ≡ Ready
indexingRequiresReadySchema cliIndex = refl
indexingRequiresReadySchema cliReindex = refl
indexingRequiresReadySchema cliReindexStale = refl
indexingRequiresReadySchema autoDiscovered = refl
indexingRequiresReadySchema bgReindex = refl
indexingRequiresReadySchema bgReindexStale = refl

-- Publication is separate from job state: failure, suspension, and retries
-- keep the entire last snapshot (including graph), even when no snapshot exists.
chooseSnapshot : ∀ {A : Set} → GitState → Maybe A → Maybe A → Maybe A
chooseSnapshot Operating previous candidate = previous
chooseSnapshot Conflicted previous candidate = previous
chooseSnapshot Settled previous nothing = previous
chooseSnapshot Settled previous (just candidate) = just candidate

blockedRetainsSnapshot : ∀ {A : Set} g (previous candidate : Maybe A) →
  GitBlocked g → chooseSnapshot g previous candidate ≡ previous
blockedRetainsSnapshot .Operating previous candidate operationBlocked = refl
blockedRetainsSnapshot .Conflicted previous candidate conflictBlocked = refl

data SnapshotStatus : Set where
  Current CatchingUp Pending SuspendedStale SuspendedPending : SnapshotStatus

snapshotStatus : ∀ {A : Set} → GitState → Maybe A → (current : Bool) → SnapshotStatus
snapshotStatus Operating nothing _ = SuspendedPending
snapshotStatus Operating (just _) _ = SuspendedStale
snapshotStatus Conflicted nothing _ = SuspendedPending
snapshotStatus Conflicted (just _) _ = SuspendedStale
snapshotStatus Settled nothing _ = Pending
snapshotStatus Settled (just _) false = CatchingUp
snapshotStatus Settled (just _) true = Current

blockedSnapshotIsExplicitlyStale : ∀ {A : Set} g (snapshot : A) current →
  GitBlocked g → snapshotStatus g (just snapshot) current ≡ SuspendedStale
blockedSnapshotIsExplicitlyStale Operating snapshot current operationBlocked = refl
blockedSnapshotIsExplicitlyStale Conflicted snapshot current conflictBlocked = refl

-- ─── The daemon's per-poll decision while holding the lock as Bg ─────────────────
-- The background worker checks for requests after notifications or a configured polling interval.
-- If a foreground job is waiting it yields (unlocks); otherwise it keeps indexing.

DEFAULT_PREEMPT_POLL : ℕ
DEFAULT_PREEMPT_POLL = 10   -- default fallback polling interval in seconds

data BgDecision : Set where
  Yield    : BgDecision   -- abort, unlock, hand the lock to the waiting foreground job
  Continue : BgDecision   -- keep indexing

bgPollDecision : (preemptRequested : Bool) → BgDecision
bgPollDecision true  = Yield
bgPollDecision false = Continue

-- A waiting foreground request asks a background worker to yield. Actual
-- handoff also depends on notification delivery, database access and scheduling.
foregroundPriority : ∀ {b} → b ≡ true → bgPollDecision b ≡ Yield
foregroundPriority refl = refl

-- ─── Reindex decision (state-driven, not content-diff-driven) ─────────────────────
-- A repo's index is "owed" iff indexedAt is nothing (never / interrupted / reset /
-- stale-after-watcher). Abstract over the timestamp type: only presence matters.

NeedsReindex : ∀ {A : Set} → Maybe A → Set
NeedsReindex (just _) = ⊥   -- clean: nothing owed
NeedsReindex nothing  = ⊤   -- (re)index owed

-- Saving policy on a family that has never started does not start indexing.
-- Once started, a changed policy or stale view requests the existing foreground
-- reindex behavior. Automatic first indexing applies only to linked worktrees.
data ConfigureAction : Set where
  WaitForStart : ConfigureAction
  ReindexFg : ConfigureAction
  ReportClean : ConfigureAction   -- "index up to date; nothing to do"

configureAction : ∀ {A : Set} → (familyStarted contentChanged : Bool) → Maybe A → ConfigureAction
configureAction false _ _ = WaitForStart
configureAction true true _ = ReindexFg
configureAction true false (just _) = ReportClean
configureAction true false nothing = ReindexFg

configureNeverStartsFamily : ∀ {A : Set} {c} {at : Maybe A} →
  configureAction false c at ≡ WaitForStart
configureNeverStartsFamily = refl

configureNeverSkipsOwed : ∀ {A : Set} {c} →
  configureAction {A} true c nothing ≡ ReindexFg
configureNeverSkipsOwed {c = true} = refl
configureNeverSkipsOwed {c = false} = refl

-- Text publication and vector preparation are independent for either tier.
-- Pending vector work can complete after the text is already available.
data EmbedStep : EmbeddingState → EmbeddingState → Set where
  backfill : EmbedStep Pending Embedded
  noDirection : EmbedStep Pending Absent
  retryUnavailable : EmbedStep Absent Pending

-- A completed vector is not replaced by a backfill step.
backfillOnlyFromPending : ¬ EmbedStep Embedded Embedded
backfillOnlyFromPending ()

```

## When a stored chunk needs work

An old row marked embedded can contain a zero vector. Cosine distance has
no direction for that row. Treat the claim as pending until the configured
provider has processed the exact current text. A missing vector with the
same claim needs the same repair. Do this during the ordinary watcher pass
so that repair needs neither a repository edit nor a rebuild. Keep the
text and its lexical index throughout.

The database supplies the dimension and finite-coordinate checks on stored
vectors. For a new row the application also checks these conditions before
admission. A direct write claiming success without a usable vector is
invalid. For reuse from another file version, both a successful state and a
usable vector are necessary. A failed lookup yields pending work.

```agda
module ChunkRepair where
  effective : EmbeddingState → Bool → EmbeddingState
  effective Embedded false = Pending
  effective state _ = state

  reuse : EmbeddingState → Bool → Bool
  reuse Embedded true = true
  reuse _ _ = false

  reuseSound : ∀ state valid → reuse state valid ≡ true → state ≡ Embedded
  reuseSound Embedded true _ = refl
  reuseSound Embedded false ()
  reuseSound Pending _ ()
  reuseSound Absent _ ()

  noInvalidReuse : ∀ state → reuse state false ≡ false
  noInvalidReuse Embedded = refl
  noInvalidReuse Pending = refl
  noInvalidReuse Absent = refl

  needsWork : EmbeddingState → Bool → Bool
  needsWork state valid with effective state valid
  ... | Pending = true
  ... | _ = false

  data Reply : Set where
    direction noSignal failed : Reply

  publish : EmbeddingState → Bool → Bool → Reply → EmbeddingState
  publish state valid current reply with needsWork state valid
  ... | false = state
  ... | true with current | reply
  ...   | false | _ = state
  ...   | true | failed = state
  ...   | true | direction = Embedded
  ...   | true | noSignal = Absent

  preserve : ∀ state valid current reply → needsWork state valid ≡ false →
    publish state valid current reply ≡ state
  preserve state valid current reply idle rewrite idle = refl

  retryable : ∀ state valid current →
    publish state valid current failed ≡ state
  retryable state valid current with needsWork state valid | current
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = refl

  stale : ∀ state valid reply → publish state valid false reply ≡ state
  stale state valid reply with needsWork state valid
  ... | false = refl
  ... | true = refl

  completeRepair : ∀ state valid → needsWork state valid ≡ true →
    EmbedStep Pending (publish state valid true direction)
  completeRepair state valid eligible rewrite eligible = backfill

  exhausted : ∀ state valid → needsWork state valid ≡ true →
    EmbedStep Pending (publish state valid true noSignal)
  exhausted state valid eligible rewrite eligible = noDirection
```

A single missing hash must not strand old data. Compute a missing key
from the text, and always compare the complete text as well as the key.
At publication, require the row still to need work and match that input.
Skip locked rows. An interrupted attempt, provider error, wrong dimension
or non-finite coordinate leaves work outstanding. A valid batch can mix
representable inputs with inputs yielding no direction. In particular,
a long encoded blob may tokenize entirely to unknown IDs. An empty or
all-zero answer then yields absent with no stored vector. A fabricated
direction would corrupt ranking. Immediate retries would repeatedly
process the same input and starve later work. Absent stays outside
automatic backfill until a new preparation or explicit retry. It still
counts against semantic coverage.

The following law covers every combination of persisted state and observed
validity. In particular a claim of success cannot suppress repair unless
the row actually has a usable vector. An absent row is never a reuse hit.

```agda
module RepairCoverage where
  open ChunkRepair
  open import Data.Bool using (not)
  open import Relation.Binary.PropositionalEquality using (_≢_)

  repairOrReuse : ∀ state valid → state ≢ Absent →
    needsWork state valid ≡ not (reuse state valid)
  repairOrReuse Embedded false _ = refl
  repairOrReuse Embedded true _ = refl
  repairOrReuse Pending valid _ = refl
  repairOrReuse Absent valid active = Data.Empty.⊥-elim (active refl)

  settled : ∀ valid → needsWork Absent valid ≡ false
  settled valid = refl
```

## Which parts of a file belong in a search chunk?

A generated JavaScript line can contain a useful function, an encoded asset
and another useful function. Splitting first turns the asset into many
apparently unrelated words. Dropping the line or the entire file loses both
functions. Instead, parse and cache the original source, then project each
line for search, before applying the byte budget or computing embeddings.
Full-text and semantic indexes consume the same projected chunks. The path,
extension and embedding provider have no vote in the decision.

Scan maximal runs of ASCII letters, digits, plus, slash and equals on each
line. None of those characters includes a quote or a field separator.
An encoded candidate has at least 2048 characters, a length divisible by four,
at most two trailing equals signs with no internal equals, and at least 48
distinct non-padding characters. Require a matching pair of single or double
quotes, a comma before the run and a closing quote (embedded data URI), or
a whole line containing both plus and slash. The last restriction protects
bare identifiers. A digest in hex cannot meet the diversity threshold.
These are conservative selection criteria, not a claim that every Base64
string is useless. A short literal remains searchable. A very long encoded
literal can still matter to a reader, so the original source remains intact.

Padding is different. In a quoted value, a tab-separated field or a
space-delimited field on a pipe-separated row, remove only maximal stretches
of at least 4096 identical alphanumerics. Keep a short prefix or suffix.
For example a test result containing a label followed by ten thousand
copies of one letter retains its label. Long identifiers in ordinary code
do not qualify merely because they repeat a letter. The limits exceed the
normal 1500-byte chunk budget so ordinary, short examples survive.

Replace each excluded span with a space. This separates the neighbours
without inventing a searchable word. A line made exclusively of spaces,
tabs and zero-width spaces, including at least one U+200B, becomes a space.
Keep every line boundary, including a blank line between declarations.
Never emit a chunk made only of whitespace. In contrast, an invisible
character inside an otherwise visible line survives.

The model consumes the scanner's maximal runs. Boundaries and the alphabet
are checked below. Tab fields have a tab on at least one side and a tab or
line edge on the other. For padding, the containing run supplies the field
boundaries. Its individual identical subruns supply the lengths.

```agda
module SearchProjection where
  open import Data.List using (List; []; _∷_; _++_; length; map; reverse; deduplicate)
  open import Data.Bool.ListAction using (all; any)
  open import Data.Nat using (_≤ᵇ_; _≡ᵇ_)
  open import Data.Nat.DivMod using (_%_)
  open import Data.Nat.Properties using (_≟_)
  open import Data.Bool using (_∧_; _∨_; if_then_else_)

  Line = List ℕ

  alphaNum : ℕ → Bool
  alphaNum n = ((48 ≤ᵇ n) ∧ (n ≤ᵇ 57)) ∨ ((65 ≤ᵇ n) ∧ (n ≤ᵇ 90)) ∨
               ((97 ≤ᵇ n) ∧ (n ≤ᵇ 122))

  alphabet : ℕ → Bool
  alphabet n = alphaNum n ∨ (n ≡ᵇ 43) ∨ (n ≡ᵇ 47)

  unpad : Line → Line
  unpad [] = []
  unpad (x ∷ xs) = if x ≡ᵇ 61 then xs else x ∷ xs

  strip : Line → Line
  strip xs = unpad (unpad xs)

  record Bounds : Set where
    constructor bounds
    field left right : Maybe ℕ
          hasPipe : Bool
  open Bounds

  isQuote : ℕ → Bool
  isQuote c = (c ≡ᵇ 34) ∨ (c ≡ᵇ 39)

  quoted : Bounds → Bool
  quoted (bounds (just l) (just r) _) = isQuote r ∧ (l ≡ᵇ r)
  quoted _ = false

  enclosure : Bounds → Line → Bool
  enclosure (bounds (just l) (just r) _) _ = isQuote r ∧ ((l ≡ᵇ r) ∨ (l ≡ᵇ 44))
  enclosure (bounds nothing nothing _) xs = any (43 ≡ᵇ_) xs ∧ any (47 ≡ᵇ_) xs
  enclosure _ _ = false

  fieldBounds : Bounds → Bool
  fieldBounds (bounds (just l) nothing _) = l ≡ᵇ 9
  fieldBounds (bounds nothing (just r) _) = r ≡ᵇ 9
  fieldBounds b@(bounds (just l) (just r) pipe) =
    quoted b ∨ ((l ≡ᵇ 9) ∧ (r ≡ᵇ 9)) ∨ (pipe ∧ (l ≡ᵇ 32) ∧ (r ≡ᵇ 32))
  fieldBounds _ = false

  encoded : Bounds → Line → Bool
  encoded b xs = (2048 ≤ᵇ length xs) ∧ ((length xs % 4) ≡ᵇ 0) ∧
                 enclosure b xs ∧ all alphabet body ∧
                 (48 ≤ᵇ length (deduplicate _≟_ body))
    where body = strip (reverse xs)

  blank : Line → Bool
  blank xs = any (8203 ≡ᵇ_) xs ∧ all (λ n → (n ≡ᵇ 32) ∨ (n ≡ᵇ 9) ∨ (n ≡ᵇ 8203)) xs

  padding : Bounds → ℕ → ℕ → Bool
  padding b c size = fieldBounds b ∧ alphaNum c ∧ (4096 ≤ᵇ size)

  replace : Bool → Line → Line
  replace remove xs = if remove then 32 ∷ [] else xs

  surrounding : ∀ (before xs after : Line) →
    before ++ (replace true xs ++ after) ≡ before ++ (32 ∷ after)
  surrounding before xs after = refl

  preserveVisible : ∀ (xs : Line) → replace false xs ≡ xs
  preserveVisible xs = refl

  lineCount : ∀ (project : Line → Line) (lines : List Line) →
    length (map project lines) ≡ length lines
  lineCount project [] = refl
  lineCount project (x ∷ xs) rewrite lineCount project xs = refl
```

## How unchanged files acquire the new projection

Invalidate the previous audit cache once. Content hashes alone cannot
distinguish two projections of identical source. Files whose projection
changes use a new chunk revision, including files without a parser.
Other files keep their ordinary revision. Reuse still requires all the
existing source, tier and parser checks. Publish through normal checkout
reconciliation and collect an old version only after its final reference
is gone. This avoids a blanket rebuild and preserves other checkouts.

```agda
module ProjectionRevision where
  open import Data.Bool using (_∧_; not)
  same : Bool → Bool → Bool
  same false x = not x
  same true x = x
  reuse : Bool → Bool → Bool → Bool
  reuse ordinary before after = ordinary ∧ same before after

  upgrade : ∀ ordinary → reuse ordinary false true ≡ false
  upgrade false = refl
  upgrade true = refl

  stable : ∀ ordinary flag → reuse ordinary flag flag ≡ ordinary
  stable false _ = refl
  stable true false = refl
  stable true true = refl
```
