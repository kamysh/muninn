# A ticket cannot start a second clock

Consider a warm call with a two-second budget. A database transaction
which consumes 2.1 charged seconds has exhausted the budget before a
worker can read the request. A fast answer afterwards cannot repair the
miss. Likewise an application cannot omit the ticket and declare the
write failed without a database rejection.

This test of the admission boundary quantifies over all workloads,
registries and deadlines. It uses the instant of the very first read
and the monotonicity of the external clock. It makes no assumption
about the speed of the search algorithm.

```agda
{-# OPTIONS --safe #-}
module Muninn.AdmissionProof where

import Muninn.Purpose as P
import Muninn.SearchClock as Clock
open import Data.Nat using (_≤_; _<_; _+_)
open import Data.Nat.Properties using (≤-trans; ≤⇒≯)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (nothing)
open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

module Check (e : P.Reference) (h : P.Trace) (l : P.Limits) where
  open P.Reference e
  open P.Trace h
  open P.Query
  module Time = Clock.Count monitor

  required : ∀ t q → P.Admission e h t →
    q ∈ P.Gate.accepted (P.reservations e h t) → rejectedSave t q ≡ nothing →
    P.arrives e h t q
  required t q rules seat noFault with committed t q in saved
  ... | true = seat , refl
  ... | false with P.Admission.attempted rules q seat saved
  ...   | fault , evidence with trans (sym noFault) evidence
  ...     | ()

  bound : ∀ t q → P.Performance l e h → P.arrives e h t q → P.Due l e h t q →
    activeTime t ≤ activeTime (submitted q) + P.deadline l (temperature t q)
  bound t q service issued due with P.Performance.initial service t q issued due
  ... | r , sent , started , ended , timely = ≤-trans (Time.monotone (≤-trans started ended)) timely

  missed : ∀ t q → q ∈ P.Gate.accepted (P.reservations e h t) →
    rejectedSave t q ≡ nothing → P.Due l e h t q →
    activeTime (submitted q) + P.deadline l (temperature t q) < activeTime t →
    P.Purpose l e h → P.Performance l e h → ⊥
  missed t q seat noFault due late goals perf = ≤⇒≯ (bound t q perf
    (required t q (P.Responsive.admission service t) seat noFault) due) late
    where service = P.Purpose.m7 goals
```

## Complete the work even when the release check fails

A deadline is a measurement boundary. It cannot delete a ticket.
For every admitted request, look at the actual initial packet. A missing
packet passes only if removal had already terminated the ticket at the
cutoff. A packet that arrived late remains visible and counts as a miss.
This check also covers cold requests and concurrent searches which do
not belong to any warm benchmark cohort.

```agda
  open import Data.Nat using (_≤?_)
  open import Data.Maybe using (just)
  open import Data.Product using (Σ; _×_; proj₁; proj₂)
  open import Data.Bool using (Bool)
  open import Relation.Nullary using (yes; no)
  open import Data.Nat.Properties using (≤-reflexive)
  module Latency = P.Latency l e h

  limitAt : P.Time → P.Query → P.Time
  limitAt t q = activeTime (submitted q) + P.deadline l (temperature t q)

  passes : P.Time → P.Query → Bool
  passes t q with answer t q
  ... | nothing = expired (Latency.cutoff t q) (ticket q)
  ... | just a with activeTime (P.Reply.returned a) ≤? limitAt t q
  ...   | yes _ = true
  ...   | no _ = false

  sent : ∀ t q → P.Due l e h t q → passes t q ≡ true →
    Σ P.Reply λ r → P.Responded h t q r
  sent t q due ok with answer t q
  ... | just r = r , refl
  ... | nothing with trans (sym ok)
    (due _ (proj₁ (Latency.within t q)) (≤-reflexive (proj₂ (Latency.within t q))))
  ...   | ()

  timed : ∀ t q r → P.Responded h t q r → passes t q ≡ true →
    activeTime (P.Reply.returned r) ≤ activeTime (submitted q) + P.deadline l (temperature t q)
  timed t q r recorded rewrite recorded with activeTime (P.Reply.returned r) ≤? limitAt t q
  ... | yes ok = λ _ → ok
  ... | no _ = λ ()

  late : ∀ t q r → P.Responded h t q r → t ≤ P.Reply.returned r →
    activeTime (submitted q) + P.deadline l (temperature t q) < activeTime t → passes t q ≡ false
  late t q r recorded later overdue rewrite recorded
    with activeTime (P.Reply.returned r) ≤? limitAt t q
  ... | no _ = refl
  ... | yes ok = ⊥-elim (≤⇒≯ (≤-trans (Time.monotone later) ok) overdue)
```

## Count misses without changing ticket ownership

Keep three outcomes. A cancelled ticket has a removal receipt by the
cutoff and no delivered answer. It is reported separately. An on-time
answer is a success. Every other admission is a miss. In particular,
posting a late result must leave that miss visible, even when the client
reads the saved result later. Compute the outcome from observations.
A worker cannot set its own success flag.

```agda
  data Outcome : Set where
    onSchedule removedByCutoff missedBudget : Outcome

  outcome : P.Time → P.Query → Outcome
  outcome t q with passes t q
  ... | false = missedBudget
  ... | true with Latency.cancelled t q
  ...   | true = removedByCutoff
  ...   | false = onSchedule

  failed : ∀ t q → passes t q ≡ false → outcome t q ≡ missedBudget
  failed t q bad rewrite bad = refl

  rejected : ∀ t q → outcome t q ≡ missedBudget → passes t q ≡ true → ⊥
  rejected t q miss ok with passes t q
  ... | false = impossible ok
    where
    impossible : false ≡ true → ⊥
    impossible ()
  ... | true with Latency.cancelled t q
  ...   | true = impossible miss
    where
    impossible : removedByCutoff ≡ missedBudget → ⊥
    impossible ()
  ...   | false = impossible miss
    where
    impossible : onSchedule ≡ missedBudget → ⊥
    impossible ()
```
