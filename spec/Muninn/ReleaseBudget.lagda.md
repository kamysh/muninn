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
on each checkout, then repeat during recovery. Exercise rare definitions,
an absent name, scope collisions and a lost rename event. Exact search
provides the comparison for approximate recall. Every accepted request enters the ledger. Report timely removals separately. Each other admission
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
Record a 95 percent minimum recall on each approximate page. With fewer than
20 hits, losing one already violates the target.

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
in the measurement interval for that checkout, load and mode. The
separate hard deadline still applies to cold and competing calls. Test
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
  field first last key : ℕ
  rows = P.cohortRows e h key
  cancelledCount = P.Latency.cancellations (limits 0) e h rows
  member : ℕ → P.Query → Set
  member t q = (first ≤ t) × (t ≤ last) × P.arrives e h t q ×
    (P.Query.mode q ≡ m) × (P.Query.selected q ≡ c) ×
    (P.Reference.demand e t ≡ kind) × (P.Reference.temperature e t q ≡ P.reused)
  field
    enough : 100 ≤ P.Latency.measured (limits 0) e h rows
    separate : Unique (map (λ row → P.Query.ticket (proj₂ row)) rows)
    include : ∀ t q → member t q → (t , q) ∈ rows
    exclude : ∀ t q → (t , q) ∈ rows → member t q

record Measurements (e : P.Reference) (h : P.Trace) : Set where
  field
    base linked : P.Checkout
    different : base ≢ linked
    quietBase : ∀ m → Cohort e h base P.idle m
    quietLinked : ∀ m → Cohort e h linked P.idle m
    updatingBase : ∀ m → Cohort e h base P.incremental m
    updatingLinked : ∀ m → Cohort e h linked P.incremental m
```
