# A live dispatch turn for each reservation

A queue size limit alone permits a worker to ignore a caller forever.
Keep a stable slot number for the life of each admitted ticket. Compacting
the **time** reserved for a cancelled request is safe. Renumbering waiting
tickets on every cancellation could move a request just past the cursor.

Cycle through one maintenance position and each search position in
descending order. An empty position can run maintenance too. Indexing
continuations keep their position without stopping another search. For
four slots the cursor reads 4, 3, 2, 1, 0 and repeats. Position 4 is for
maintenance. A new request for position 2 arriving at position 1 can
wait through 1, 0, 4 and 3. Only live ticks advance the cursor.

This is a dispatch opportunity, not a claim that an encoder runs in a
millisecond. The driver must show that preparation finishes before
a finite final sweep. That sweep can be late. Only the measured response
time determines whether the release deadline was met. Later proofs use a conservative bound of two rotations,
allowing us to choose a fresh cycle without inspecting the current slot.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchScheduler where

import Muninn.SearchClock as Clock
import Muninn.Dispatcher as D
import Data.Sum.Base
import Relation.Nullary
import Data.Empty
import Muninn.Purpose as P
open import Data.Nat using (ℕ; suc; zero; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤n⇒m≤1+n; +-mono-≤; +-assoc; m≤m+n; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Bool using (true)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)

module Cycle (n : ℕ) where
  next : ℕ → ℕ
  next zero = n
  next (suc i) = i

  cursor : ℕ → ℕ
  cursor zero = n
  cursor (suc t) = next (cursor t)

  bounded : ∀ t → cursor t ≤ n
  bounded zero = ≤-refl
  bounded (suc t) with cursor t | bounded t
  ... | zero | _ = ≤-refl
  ... | suc i | le = ≤-trans (m≤n⇒m≤1+n ≤-refl) le

  descend : ∀ k i t → i ≤ k → cursor t ≡ k →
    Σ ℕ λ u → (t ≤ u) × (u ≤ t + k) × (cursor u ≡ i)
  descend zero zero t _ here = t , ≤-refl , m≤m+n _ _ , here
  descend (suc k) i t le here with Data.Nat.Properties.≤-<-connex i k
  ... | Data.Sum.Base.inj₂ gt = t , ≤-refl , m≤m+n _ _ ,
    trans here (Data.Nat.Properties.≤-antisym gt le)
  ... | Data.Sum.Base.inj₁ earlier with descend k i (suc t) earlier (cong next here)
  ...   | u , later , bound , chosen = u , ≤-trans (m≤n⇒m≤1+n ≤-refl) later ,
    subst (u ≤_) (sym (Data.Nat.Properties.+-suc t k)) bound , chosen

  allowance = suc n + n

  turn : ∀ t i → i ≤ n → Σ ℕ λ u → (t ≤ u) × (u ≤ t + allowance) × (cursor u ≡ i)
  turn t i slot with descend (cursor t) 0 t z≤n refl
  ... | u , after , bound , bottom with descend n i (suc u) slot (cong next bottom)
  ...   | v , later , end , chosen = v , ≤-trans (m≤n⇒m≤1+n after) later ,
    ≤-trans end (≤-trans (+-mono-≤ reset ≤-refl) (≤-reflexive (+-assoc t (suc n) n))) , chosen
    where
    reset : suc u ≤ t + suc n
    reset = subst (suc u ≤_) (sym (Data.Nat.Properties.+-suc t n))
      (s≤s (≤-trans bound (+-mono-≤ ≤-refl (bounded t))))

module Schedule (e : P.Reference) where
  open P.Reference e
  open Cycle (P.Gate.Pool.slots pool) public
  module W = Clock.Window monitor

  record Board : Set where
    field
      position : ℕ → D.World → P.Query → ℕ
      assigned : ∀ t w q → position t w q < P.Gate.Pool.slots pool
      ready : ℕ → D.World → ℕ → Maybe (ℕ × P.Query)
      other : ℕ → D.World → D.Action

  module Drive (b : Board) where
    open Board b

    choose : ℕ → D.World → ℕ → D.Action
    choose t w i with Data.Nat._<?_ i (P.Gate.Pool.slots pool)
    ... | Relation.Nullary.no _ = other t w
    ... | Relation.Nullary.yes _ with ready t w i
    ...   | nothing = other t w
    ...   | just (a , q) = D.search a q

    driver : ℕ → D.World → D.Action
    driver t w = choose t w (cursor (activeTime t))

    dispatch : ∀ t w i a q → i < P.Gate.Pool.slots pool →
      cursor (activeTime t) ≡ i → ready t w i ≡ just (a , q) → driver t w ≡ D.search a q
    dispatch t w i a q valid turnAt queued rewrite turnAt with Data.Nat._<?_ i (P.Gate.Pool.slots pool)
    ... | Relation.Nullary.no invalid = Data.Empty.⊥-elim (invalid valid)
    ... | Relation.Nullary.yes _ rewrite queued = refl

  opportunity : ∀ start i → i ≤ P.Gate.Pool.slots pool →
    Σ ℕ λ u → (start ≤ activeTime u) × (activeTime u ≤ start + allowance) ×
      (available u ≡ true) × (cursor (activeTime u) ≡ i)
  opportunity start i valid with turn start i valid
  ... | x , after , bound , chosen with W.liveAt x
  ...   | u , up , refl = u , after , bound , up , chosen
```

A request may need most of its allowance to prepare an answer. Start
the final sweep one rotation allowance before the end of that interval. The
following argument locates a real tick in that interval even when an
outage spans the start or end of the sweep. An admission during an
outage cannot be scheduled before its wall-clock arrival.

```agda
  open import Data.Nat using (_∸_)
  open import Data.Nat.Properties using (m∸n+n≡m)

  opening : ℕ → ℕ → ℕ
  opening t d = activeTime t + (d ∸ allowance)

  sweep : ∀ t d i → allowance ≤ d → i ≤ P.Gate.Pool.slots pool →
    Σ ℕ λ u → (t ≤ u) × (opening t d ≤ activeTime u) ×
      (activeTime u ≤ activeTime t + d) ×
      (available u ≡ true) × (cursor (activeTime u) ≡ i)
  sweep t d i room valid with opportunity (opening t d) i valid
  ... | u , after , bound , up , selected =
    u , W.last {t} {u} up (≤-trans (m≤m+n _ _) after) , after ,
    ≤-trans bound (≤-reflexive (trans (+-assoc (activeTime t) _ allowance)
      (cong (activeTime t +_) (m∸n+n≡m room)))) , up , selected
```
