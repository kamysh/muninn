# Which milliseconds count?

A one-second queue, followed by a ten-second power outage and 300 ms
of computation costs 1,300 ms of the search budget. Record all 11,300 ms
on the wall clock. Never restart the timer at recovery. A hung worker,
an internal crash, contention, retries and loading the model all consume
the budget. Only an independent monitor's evidence of external downtime
can stop it. A missing measurement supplies no such evidence.

The monitor supplies the affected wall ticks and its incident identifier.
The witness of eventual availability is an external liveness assumption.
Without it a server might remain without power forever. It gives no bound
on how soon the next tick occurs and says nothing about internal progress.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchClock where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′; ≤-refl; m≤n⇒m≤1+n; ≤-trans; <-cmp; <-irrefl)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_)
open import Data.Empty using (⊥-elim)

data External : Set where
  power host network requiredDependency : ℕ → External

live : Maybe External → Bool
live nothing = true
live (just _) = false

record Monitor : Set where
  field
    verified : ℕ → Maybe External
    recovers : ∀ t → Σ ℕ λ u → (t ≤ u) × (verified u ≡ nothing)

module Count (m : Monitor) where
  up : ℕ → Bool
  up t = live (Monitor.verified m t)

  elapsed : ℕ → ℕ
  elapsed zero = zero
  elapsed (suc t) with up t
  ... | false = elapsed t
  ... | true = suc (elapsed t)

  paused : ∀ t → up t ≡ false → elapsed (suc t) ≡ elapsed t
  paused t down rewrite down = refl

  charged : ∀ t → up t ≡ true → elapsed (suc t) ≡ suc (elapsed t)
  charged t online rewrite online = refl

  grows : ∀ t → elapsed t ≤ elapsed (suc t)
  grows t with up t
  ... | false = ≤-refl
  ... | true = m≤n⇒m≤1+n ≤-refl

  monotone′ : ∀ {t u} → t ≤′ u → elapsed t ≤ elapsed u
  monotone′ ≤′-refl = ≤-refl
  monotone′ {u = suc u} (≤′-step le) = ≤-trans (monotone′ le) (grows u)

  monotone : ∀ {t u} → t ≤ u → elapsed t ≤ elapsed u
  monotone le = monotone′ (≤⇒≤′ le)

  strict : ∀ {t u} → up t ≡ true → t < u → elapsed t < elapsed u
  strict {t} online earlier = subst (_≤ _) (charged t online) (monotone earlier)

  uniqueLive : ∀ t u → up t ≡ true → up u ≡ true → elapsed t ≡ elapsed u → t ≡ u
  uniqueLive t u first second same with <-cmp t u
  ... | tri< lt _ _ = ⊥-elim (<-irrefl same (strict first lt))
  ... | tri≈ _ equal _ = equal
  ... | tri> _ _ gt = ⊥-elim (<-irrefl (sym same) (strict second gt))
```

The last lemma prevents a paused clock from creating extra response slots.
Two live deliveries at the same charged instant must share a wall tick.

## A paused deadline is still reachable

A promise to deliver at a charged instant would be empty if the clock
could stop forever. First obtain an upper wall bound from the independent
monitor. Then walk back to a tick with the exact charge. The monitor
need not predict the first available instant. No assumption about how
often the scheduler chooses the search enters this argument.

```agda
open import Data.Product using (_,_)
open import Data.Nat using (_+_; s≤s; z≤n)
open import Data.Nat.Properties using (+-identityʳ; +-suc; m≤m+n; ≤-antisym; ≤-<-trans; ≤-total; ≤⇒≯)
open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Sum using (inj₁; inj₂)

module Deadline (m : Monitor) where
  open Count m

  upper : ∀ n → Σ ℕ λ u → n ≤ elapsed u
  upper zero = zero , z≤n
  upper (suc n) with upper n
  ... | u , reached with Monitor.recovers m u
  ...   | v , later , online = suc v , ≤-trans (s≤s (≤-trans reached (monotone later)))
    (strict (cong live online) (s≤s ≤-refl))

  exact : ∀ n u → n ≤ elapsed u → Σ ℕ λ v → elapsed v ≡ n
  exact zero _ _ = zero , refl
  exact (suc n) (suc u) reached with ≤-total (suc n) (elapsed u)
  ... | inj₁ earlier = exact (suc n) u earlier
  ... | inj₂ later with up u in online
  ...   | false = u , ≤-antisym later reached
  ...   | true with <-cmp (elapsed u) (suc n)
  ...     | tri< less _ _ = suc u , Relation.Binary.PropositionalEquality.trans
    (charged u online) (≤-antisym less reached)
  ...     | tri≈ _ same _ = u , same
  ...     | tri> _ _ greater = ⊥-elim (≤⇒≯ later greater)

  reaches : ∀ t d → Σ ℕ λ u → (t ≤ u) × (elapsed u ≡ elapsed t + d)
  reaches t d with upper (elapsed t + d)
  ... | w , bound with exact (elapsed t + d) w bound
  ...   | u , same with ≤-total t u
  ...     | inj₁ later = u , later , same
  ...     | inj₂ earlier = t , ≤-refl , ≤-antisym (m≤m+n _ _)
    (subst (_≤ elapsed t) same (monotone earlier))
```

## The last instant available for a reply

An outage can put several wall ticks at the same charged millisecond.
Choose the live one. For example, if power fails at 1,999 ms and returns
an hour later, a 2,000 ms deadline still allows the next charged tick.
The first tick with that clock reading could itself be offline. Looking
backwards from a strictly larger reading finds the live tick that advanced
the clock. This also gives a single cutoff for cancellation accounting.

```agda
module Window (m : Monitor) where
  open Count m

  find : ∀ n u → n < elapsed u → Σ ℕ λ v → (up v ≡ true) × (elapsed v ≡ n)
  find n (suc u) reached with up u in online
  ... | false = find n u reached
  ... | true with Data.Nat.Properties.≤-<-connex (elapsed u) n
  ...   | inj₂ earlier = find n u earlier
  ...   | inj₁ later = u , online , ≤-antisym later (Data.Nat.Properties.≤-pred reached)

  liveAt : ∀ n → Σ ℕ λ v → (up v ≡ true) × (elapsed v ≡ n)
  liveAt n with Deadline.upper m (suc n)
  ... | u , reached = find n u reached

  last : ∀ {u v} → up v ≡ true → elapsed u ≤ elapsed v → u ≤ v
  last {u} {v} online le with ≤-total u v
  ... | inj₁ earlier = earlier
  ... | inj₂ later with <-cmp v u
  ...   | tri< lt _ _ = ⊥-elim (≤⇒≯ le (strict online lt))
  ...   | tri≈ _ refl _ = ≤-refl
  ...   | tri> _ _ gt = ⊥-elim (≤⇒≯ later gt)
```
