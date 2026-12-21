# The populated local release workload

These are proposed release targets, not measurements. Fix the reference
machine before running the comparison. Use a Ryzen 7 5700U with 16 logical
CPUs, local SSD, local PostgreSQL, cached local encoder weights, and no
other builds. A cold request starts without a resident encoder. A warm
request reuses it. Include the entire watcher, search processes and encoder
group in the resident peak. Measure the database separately. Use simultaneous
resident samples with shared pages counted once, plus process high-water
marks to detect missed peaks.

Use two linked checkouts, a shared baseline of 10,000 eligible text files
and 100,000 passages, and a delta of 100 files with 1,000 passages. Cap each
benchmark passage at 256 tokens. Run at least 100 warm requests per mode
on each checkout, then repeat during recovery. That gives 1,200 measured
warm requests in each load class across six modes. Repeat independent
deltas as needed. Count calls from all repetitions, including those made
while coverage is partial. A request on the linked checkout can compete
with repair on the base checkout. Classify load across the whole group. Exercise rare definitions,
an absent name, scope collisions and a lost rename event. For each ordinary semantic request, use the independent exhaustive
ranking at the same read snapshot. Comparing with a later exact request
during recovery could count newly repaired vectors as misses. Every accepted request enters the ledger. Report timely removals separately. Each other admission
counts, including a timeout. Keep the offered, accepted and busy counts
separate. Do not remove the slowest requests before computing percentiles.

## Why separate limits?

A single mean hides the cost of loading the model and stalls behind bulk
work. Five seconds allows a cold start. On warm workloads the median target
is 150 ms and the p95 target is 500 ms. A two-second ceiling tolerates short
bursts and still caps waiting behind other requests. Each 500 ms reservation
leaves room for four requests at once. This is an admission limit, not a
claim that all warm calls take 500 ms. Under competing work keep the same
hard ceiling. The watcher should settle within 64 MiB after 60 seconds of
quiet. Allow 512 MiB during incremental work and 640 MiB during a full build.
Require at least 95% mean recall@10 across nonempty semantic references.
Require a separate independently judged hybrid success@10 report. Both
include the [quality breakdown](SearchQuality.lagda.md) across family
size and filter selectivity and overlapping client requests. Run extra
families if the two linked checkouts do not exercise all four groups.
The two specified baseline checkouts remain mandatory.

The verifier records the ranked candidate streams before paging, the
independent visible inventory, read revision and report. It must never
assert that examined and usable counts agree for approximate queries.
For a request with 100,000 usable rows and 50 candidates, the denominator
for recall is the exact top ten, and the coverage denominator remains
the full eligible inventory. A later exact call is only a cross-check.
The existing Python diagnostic still checks exhaustive enumeration and
individual pages. It cannot certify this revised release contract.

A five-minute audit is discovery time. Budget another minute for publication
and a separate sustained rate of five validated passages per second for a
local backlog. Derive the recovery deadline from the size of the backlog.
A fixed deadline independent of repository size would eventually be
impossible. Throughput is measured over the entire backlog including
retries. If a 1,000-passage repair takes 201 seconds, it fails this target.

```agda
{-# OPTIONS --safe #-}
module Muninn.ReleaseBudget where

import Muninn.Purpose as P
import Muninn.SearchQuality as Quality
open import Data.Nat using (ℕ; _*_; _≤_; _≤?_; _+_; _<_; suc)
open import Data.Nat.Properties using (≤-trans; *-monoʳ-≤; *-comm; *-assoc)
open import Data.Unit using (tt)
open import Data.Product using (_,_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans; sym; cong)

pool : P.Gate.Pool
pool = record
  { slice = 500 ; span = 2000 ; slots = 4
  ; fitsAll = toWitness {a? = 4 * 500 ≤? 2000} tt
  ; nonempty = toWitness {a? = 1 ≤? 4} tt
  ; positive = toWitness {a? = 1 ≤? 500} tt
  ; room = toWitness {a? = 500 ≤? 2000} tt }

MiB : ℕ
MiB = 1024 * 1024

limits : ℕ → P.Limits
limits backlog = record
  { build = 60000 ; repair = 200 * backlog
  ; cold = 5000 ; warm = 2000 ; concurrent = 2000
  ; median = 150 ; p95 = 500
  ; idleBytes = 64 * MiB ; incrementalBytes = 512 * MiB
  ; rebuildBytes = 640 * MiB ; recallPercent = 95
  ; recallPositive = toWitness {a? = 1 ≤? 95} tt
  ; recallBounded = toWitness {a? = 95 ≤? 100} tt
  ; ordered = toWitness {a? = 150 ≤? 500} tt , toWitness {a? = 500 ≤? 2000} tt }

sweepFits : let n = P.Gate.Pool.slots pool in suc n + n ≤ P.Gate.Pool.span pool
sweepFits = toWitness {a? = 9 ≤? 2000} tt

fits : ∀ backlog temp → P.Gate.Pool.span pool ≤ P.deadline (limits backlog) temp
fits n P.first = toWitness {a? = 2000 ≤? 5000} tt
fits n P.reused = toWitness {a? = 2000 ≤? 2000} tt
fits n P.competing = toWitness {a? = 2000 ≤? 2000} tt

queueIncluded : ∀ {now tail finish cursor} →
  P.Gate.Step pool now tail (P.Gate.reserved finish) cursor →
  ∀ n temp → finish ≤ now + P.deadline (limits n) temp
queueIncluded accepted n temp = P.Gate.withinDeadline accepted _ (fits n temp)

rate : ∀ n duration → duration ≤ P.Limits.repair (limits n) →
  5 * duration ≤ 1000 * n
rate n duration elapsed = subst (5 * duration ≤_) (sym (*-assoc 5 200 n))
  (*-monoʳ-≤ 5 elapsed)
```

## Apply the targets to the original workload

Compute the reference from independent source observations and fix the
queue before interpreting arrivals. This prevents a registry from dropping
a search from the latency denominator by changing the queue size retrospectively.
Two calls with identical text still have separate transport identities.
A completed continuation can be matched to only one admitted call.

```agda
import Muninn.ReferenceSearch as R
import Muninn.SourceInventory as S
open import Data.Product using (Σ; _×_; proj₁)
open import Data.List.Membership.Propositional using (_∈_)

module Workload (facts : R.Evidence) (environment : P.Reference) where
  module Comparison = R.Compute facts (record environment { pool = pool })
  open Comparison using (reference)
  open P.Reference using (offers; temperature; ticketUnique)
  open P.Gate
  now = P.Reference.activeTime reference


  coverage : S.Binding (R.Evidence.scans facts) reference
  coverage = Comparison.bound

  module Intake (h : P.Trace) where
    module Arrivals = Stream now pool (offers reference) (P.released h)

    acceptedInput : ∀ t q → P.arrives reference h t q →
      (q ∈ offers reference t) × Reservation pool (now t) q (Arrivals.decisions t)
    acceptedInput t q issued = Arrivals.Shift.admitted t (Arrivals.history t) q (proj₁ issued)

    unambiguous : ∀ t u q r → P.arrives reference h t q → P.arrives reference h u r →
      P.Query.ticket q ≡ P.Query.ticket r → (t ≡ u) × (q ≡ r)
    unambiguous t u q r first second = ticketUnique reference t u q r
      (proj₁ (acceptedInput t q first)) (proj₁ (acceptedInput u r second))

    reservedByDeadline : ∀ n t q → P.arrives reference h t q → Σ ℕ λ end →
      (receipt (now t) q (reserved end) ∈ Arrivals.decisions t) ×
      (now t ≤ end) × (end ≤ now t + P.deadline (limits n) (temperature reference t q))
    reservedByDeadline n t q issued with acceptedInput t q issued
    ... | _ , end , tail , row , step =
      end , row , proj₁ (timely step) , queueIncluded step n (temperature reference t q)
```

## Which samples count?

One fast query copied a hundred times could make both percentile checks
pass. Require distinct operation IDs. Include every accepted warm query
in the entire run for that checkout, load and mode. A resident encoder
under contention still counts. A cold start has its own hard deadline. Test
both checkouts at rest and while the watcher is doing incremental work.
Retain all admissions for the cancellation report. The minimum of 100
applies after excluding timely removals. Search budgets are identical
for every repair backlog, so the count uses the common search limits.

```agda
open import Data.List using (length; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product using (proj₂)
open import Relation.Binary.PropositionalEquality using (_≢_)

record Cohort (e : P.Reference) (h : P.Trace)
              (c : P.Checkout) (kind : P.Load) (m : P.Mode) : Set where
  field key : ℕ
  rows = P.cohortRows e h key
  cancelledCount = P.Latency.cancellations (limits 0) e h rows
  member : ℕ → P.Query → Set
  member t q = P.arrives e h t q ×
    (P.Query.mode q ≡ m) × (P.Query.selected q ≡ c) ×
    (P.Reference.demand e t ≡ kind) × (P.Reference.temperature e t q ≢ P.first)
  field
    enough : 100 ≤ P.Latency.measured (limits 0) e h rows
    separate : Unique (map (λ row → P.Query.ticket (proj₂ row)) rows)
    include : ∀ t q → member t q → (t , q) ∈ rows
    exclude : ∀ t q → (t , q) ∈ rows → member t q

```

## Establish that the benchmark actually exercises recovery

Count distinct source identities, including the ones absent from storage.
Require both linked checkouts to have the populated baseline at every
serving admission. For each repair, start the throughput clock at the
first publication of a controlled fixture with 1,000 missing vectors.
Use a fresh revision in each replay. This measures repair of an existing
backlog independently of how many vectors ordinary publication prepares.
The broader incremental memory limit also covers work before publication.
Starting at the first successful embedding would hide queueing and
retries. Finish when the whole revision is complete. Accept an incremental
sample only while at least one of those vectors is still outstanding on
one of the two checkouts. This permits searching the other checkout.
A second batch has its own clock and cannot dilute a slow first batch.

```agda
open import Data.List using (List)
open import Data.Bool using (true)
open import Data.Maybe using (just)
open import Data.Sum using (_⊎_)

record Count (n : ℕ) (required : ℕ → Set) : Set where
  field
    ids : List ℕ
    size : length ids ≡ n
    distinct : Unique ids
    sound : ∀ i → i ∈ ids → required i
    exhaustive : ∀ i → required i → i ∈ ids

record Baseline (e : P.Reference) (h : P.Trace) (c : P.Checkout) (t : ℕ) : Set where
  required : P.Kind → ℕ → Set
  required k i = P.Reference.needed e c (P.Reference.revision e t c) (S.key k i) ≡ true
  field
    covered : P.Healthy e h t c
    files : Count 10000 (required P.file)
    passages : Count 100000 (required P.passage)

record Repair (e : P.Reference) (h : P.Trace) (c : P.Checkout) (t : ℕ) : Set where
  field start duration : ℕ
  finish : ℕ
  finish = start + duration
  revision : P.Revision
  revision = P.Reference.revision e start c
  outstanding : ℕ → ℕ → Set
  outstanding u i = (P.Reference.needed e c revision (S.key P.vector i) ≡ true) ×
    (P.View.item (P.Trace.view h u c) (S.key P.vector i) ≢ P.ready)
  field
    published : P.View.published (P.Trace.view h start c) ≡ just revision
    first : ∀ u → u < start → P.View.published (P.Trace.view h u c) ≢ just revision
    backlog : Count 1000 (outstanding start)
    stable : P.Stable e c start finish
    overlaps : (start ≤ t) × (t < finish)
    pending : Σ ℕ λ i → (i ∈ Count.ids backlog) × outstanding t i
    done : P.Complete e h finish c
    timely : duration ≤ P.Limits.repair (limits 1000)

  throughput : 5 * duration ≤ 1000 * 1000
  throughput = rate 1000 duration timely

record Measurements (e : P.Reference) (h : P.Trace) : Set where
  field
    base linked : P.Checkout
    different : base ≢ linked
    sameFamily : P.Reference.familyOf e base ≡ P.Reference.familyOf e linked
    recovering : ∀ t q → P.arrives e h t q → P.Reference.demand e t ≡ P.incremental →
      Repair e h base t ⊎ Repair e h linked t
    populated : ∀ t q → P.arrives e h t q → P.Reference.demand e t ≡ P.serving →
      Baseline e h base t × Baseline e h linked t
    servingBase : ∀ m → Cohort e h base P.serving m
    servingLinked : ∀ m → Cohort e h linked P.serving m
    updatingBase : ∀ m → Cohort e h base P.incremental m
    updatingLinked : ∀ m → Cohort e h linked P.incremental m
```

## Measure a search separately from a sleeping watcher

A resident encoder can serve a query while no files change. Applying the
idle watcher limit to that process group would charge useful work to idle
time. Report the highest simultaneous group reading in this phase. Both
an upper bound and a tick attaining it are required, so a guessed upper
bound cannot serve as the measurement. There is no pass threshold for
this reading. During repair and rebuilding the group limits still apply,
even when searches overlap. After a full minute of continuous quiet check
the watcher at every subsequent quiet tick, including the first eligible
one. A run without such an interval supplies no idle evidence.

```agda
open import Data.Empty using (⊥)
import Muninn.AdmissionProof as Admission
import Muninn.Service as Service

record Resources (l : P.Limits) (e : P.Reference) (h : P.Trace) : Set where
  open P.Reference e
  open P.Trace h
  open P.Limits l
  Quiet : ℕ → ℕ → Set
  Quiet a t = P.During a t (λ u → demand u ≡ P.idle)
  field
    subset : ∀ t → watcherBytes t ≤ peakBytes t
    active : ∀ t q → P.arrives e h t q → demand t ≢ P.idle
    settled : Σ ℕ λ a → Quiet a (a + 60000)
    idleWatcher : ∀ a t → a + 60000 ≤ t → Quiet a t → watcherBytes t ≤ idleBytes
    servingPeak : ℕ
    observed : Σ ℕ λ t → (demand t ≡ P.serving) × (peakBytes t ≡ servingPeak)
    maximum : ∀ t → demand t ≡ P.serving → peakBytes t ≤ servingPeak
    incremental : ∀ t → demand t ≡ P.incremental → peakBytes t ≤ incrementalBytes
    rebuild : ∀ t → demand t ≡ P.rebuilding → peakBytes t ≤ rebuildBytes
    rebuilt : Σ ℕ λ t → demand t ≡ P.rebuilding
```

## A release needs one consistent set of observations

A four-slot reservation establishes room on the calendar. It cannot
make the database commit on time. Test actual completion on the same
history as the memory readings and percentile counts. Pin the repair
allowance to the prescribed 1,000-passage delta. Repeating the delta
does not buy a larger allowance for one repair. Check individual calls
as well as percentiles. A single late commit fails qualification even
if all other requests finish immediately.

```agda
record Qualification (study : Quality.Plan) (l : P.Limits) (e : P.Reference) (h : P.Trace) : Set where
  field
    fixed : l ≡ limits 1000
    capacity : P.Reference.pool e ≡ pool
    samples : Measurements e h
    retrievalQuality : Quality.Qualified study l e h
    coldStart : Σ ℕ λ t → Σ P.Query λ q →
      P.arrives e h t q × (P.Reference.temperature e t q ≡ P.first)
    costs : Resources l e h
    schedule : Service.Schedule l e h
    resumed : ∀ t q a → P.arrives e h t q → P.Responded h t q a →
      P.Reply.delivery a ≡ P.indexing (P.Query.ticket q) → ∀ u v → P.Reply.returned a ≤ u →
      P.View.published (P.Trace.view h u (P.Query.selected q)) ≡ just v →
      P.LiveThrough e h u q (P.Limits.concurrent l) → Σ P.Reply λ r →
        (P.Trace.completed h (P.Query.ticket q) ≡ just r) ×
        (P.Reference.activeTime e (P.Reply.returned r) ≤ P.Reference.activeTime e u + P.Limits.concurrent l)
    median : ∀ k → 50 * P.Latency.measured l e h (P.cohortRows e h k) ≤
      100 * P.onTime e h (P.Limits.median l) (P.cohortRows e h k)
    tail : ∀ k → 95 * P.Latency.measured l e h (P.cohortRows e h k) ≤
      100 * P.onTime e h (P.Limits.p95 l) (P.cohortRows e h k)
    deadlines : ∀ t q → P.arrives e h t q → Admission.Check.passes e h l t q ≡ true

  performance : Service.Readers l e h → P.Performance l e h
  performance readers = record
    { freshness = record { observes = Service.Progress.scans schedule
                         ; publishes = Service.Progress.publishes schedule }
    ; repairs = Service.Progress.repairs schedule
    ; initial = initial
    ; continuationDue = resumed
    ; p50Pass = median
    ; p95Pass = tail }
    where
    module Check = Admission.Check e h l
    initial : ∀ t q → P.arrives e h t q → P.Due l e h t q → Σ P.Reply λ r →
      P.Responded h t q r × (t ≤ P.Reply.readAt r) × (P.Reply.readAt r ≤ P.Reply.returned r) ×
      (P.Reference.activeTime e (P.Reply.returned r) ≤ Check.limitAt t q)
    initial t q issued due with Check.sent t q due (deadlines t q issued)
    ... | r , receipt with Service.Answers.identify readers t q r issued receipt
    ...   | packet , refl = _ , receipt , Service.Packet.accepted packet ,
      Service.Packet.sent packet , Check.timed t q _ receipt (deadlines t q issued)

missDisqualifies : ∀ {study l e h} t q → P.arrives e h t q →
  Admission.Check.outcome e h l t q ≡ Admission.Check.missedBudget →
  Qualification study l e h → ⊥
missDisqualifies {study} {l} {e} {h} t q issued miss qualified =
  Admission.Check.rejected e h l t q miss (Qualification.deadlines qualified t q issued)
```

## What a passing release guarantees about recall

A benchmark author cannot choose a lower target by passing different
limits. Every qualified run contains at least one scored query and
reaches the fixed 95% mean. The inequality keeps the exact 2,520 units
of credit per query, so rounding the displayed percentage cannot turn
a miss into a pass.

```agda
releaseRecall : ∀ {study l e h} (run : Qualification study l e h) →
  let report = Quality.Qualified.recall (Qualification.retrievalQuality run)
      score = Quality.Report.overall report
  in (0 < Quality.Tally.scored score) ×
     (95 * (2520 * Quality.Tally.scored score) ≤ 100 * Quality.Tally.units score)
releaseRecall run =
  subst (λ target → Quality.Pass target (Quality.Report.overall
    (Quality.Qualified.recall (Qualification.retrievalQuality run))))
    (Qualification.fixed run) (Quality.Qualified.meetsTarget (Qualification.retrievalQuality run))
```
