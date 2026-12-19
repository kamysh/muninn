# The commit that ends a search

A removal request may fail or wait behind a reader. Do not cancel work
when the request arrives. Compare the live registrations immediately
before and after each commit. Retirement and deletion both end the
registration. A paused watcher still has a live registration.

Both removal scopes erase the local continuation. The history below is a
mathematical observation of earlier events. The only durable information
needed after deletion is that the operation ID expired. Neither the search
terms nor an old result need to survive. Re-registering the same path must
never reactivate that ID. A fresh search after the removal gets its own ID.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchRemoval where

import Muninn.Purpose as P
import Muninn.OwnedState as O
import Muninn.RemovalStore as Store
import Muninn.RepositoryIdentity as Identity
import Muninn.SharedResultRemoval as Shared
import Muninn.ReceiptLedger as L
import Muninn.CatalogInputs as I
import Muninn.Worktree as W
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_,_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-step; ≤′-refl)
open import Data.Nat.Properties using (≤⇒≤′)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open P.Query

eraseLocal : ∀ scope refs payload →
  Store.localActionFor scope (O.continuation refs payload) ≡ Store.erase
eraseLocal Store.unregister _ _ = refl
eraseLocal Store.forget _ _ = refl

active : W.FamilyId → O.World → Bool
active family [] = false
active family ((_ , O.recordOf _ (O.registration info)) ∷ rest)
  with O.RegistrationInfo.identity info
... | nothing = active family rest
... | just f with Shared.sameFamily f family
...   | no _ = active family rest
...   | yes _ = not (O.RegistrationInfo.retired info) ∨ active family rest
active family (_ ∷ rest) = active family rest

familyOf : P.Query → W.FamilyId
familyOf q = Identity.FamilyBinding.id (familyBinding q)

removed : O.World → O.World → P.Query → Bool
removed w v q = active (familyOf q) w ∧ not (active (familyOf q) v)

rollback : ∀ w q → removed w w q ≡ false
rollback w q with active (familyOf q) w
... | true = refl
... | false = refl

batch : (P.Query → Bool) → I.OperationId → List P.Query → Bool
batch test id [] = false
batch test id (q ∷ qs) with L.sameId (ticket q) id
... | no _ = batch test id qs
... | yes _ = test q ∨ batch test id qs

right : ∀ b {c} → c ≡ true → b ∨ c ≡ true
right true _ = refl
right false p = p

matched : ∀ test q qs → q ∈ qs → test q ≡ true → batch test (ticket q) qs ≡ true
matched test q (.q ∷ qs) (here refl) gone with L.sameId (ticket q) (ticket q)
... | no different = ⊥-elim (different refl)
... | yes _ rewrite gone = refl
matched test q (x ∷ qs) (there later) gone with L.sameId (ticket x) (ticket q)
... | no _ = matched test q qs later gone
... | yes _ = right _ (matched test q qs later gone)

module History (e : P.Reference) (path : ℕ → O.World) where
  open P.Reference e
  earlier : (P.Query → Bool) → I.OperationId → ℕ → Bool
  earlier test id zero = batch test id (offers zero)
  earlier test id (suc t) = batch test id (offers (suc t)) ∨ earlier test id t

  seen : ∀ test t u q → t ≤′ u → q ∈ offers t → test q ≡ true →
    earlier test (ticket q) u ≡ true
  seen test zero .zero q ≤′-refl member gone = matched test q _ member gone
  seen test (suc t) .(suc t) q ≤′-refl member gone
    rewrite matched test q _ member gone = refl
  seen test t (suc u) q (≤′-step le) member gone = right _ (seen test t u q le member gone)

  expired : ℕ → I.OperationId → Bool
  expired zero id = false
  expired (suc u) id = expired u id ∨ earlier (removed (path u) (path (suc u))) id u

  terminate : ∀ t u q → t ≤ u → q ∈ offers t → removed (path u) (path (suc u)) q ≡ true →
    expired (suc u) (ticket q) ≡ true
  terminate t u q le member gone = right _ (seen _ t u q (≤⇒≤′ le) member gone)

  stays : ∀ t u id → t ≤′ u → expired t id ≡ true → expired u id ≡ true
  stays t .t id ≤′-refl old = old
  stays t (suc u) id (≤′-step le) old rewrite stays t u id le old = refl

  permanent : ∀ t u id → t ≤ u → expired t id ≡ true → expired u id ≡ true
  permanent t u id le = stays t u id (≤⇒≤′ le)
```

## Isolation across removals

If no submission for an ID lost its live family in a transition, that
transition cannot change expiry for that ID. This includes an unchanged
database, removal of a different family, and the absence of any earlier
submission. A new registration leaves previous expiry intact.

```agda
  untouched : ∀ test id qs →
    (∀ q → q ∈ qs → ticket q ≡ id → test q ≡ false) →
    batch test id qs ≡ false
  untouched test id [] keep = refl
  untouched test id (x ∷ xs) keep with L.sameId (ticket x) id
  ... | no _ = untouched test id xs (λ q member → keep q (there member))
  ... | yes equal rewrite keep x (here refl) equal =
    untouched test id xs (λ q member → keep q (there member))

  unrelated : ∀ test id u →
    (∀ t q → q ∈ offers t → ticket q ≡ id → test q ≡ false) →
    earlier test id u ≡ false
  unrelated test id zero keep = untouched test id _ (keep zero)
  unrelated test id (suc u) keep rewrite untouched test id _ (keep (suc u)) =
    unrelated test id u keep

  unchanged : ∀ u id →
    (∀ t q → q ∈ offers t → ticket q ≡ id →
      removed (path u) (path (suc u)) q ≡ false) →
    expired (suc u) id ≡ expired u id
  unchanged u id keep rewrite unrelated (removed (path u) (path (suc u))) id u keep
    with expired u id
  ... | false = refl
  ... | true = refl

  failedRemoval : ∀ u id → path u ≡ path (suc u) → expired (suc u) id ≡ expired u id
  failedRemoval u id same = unchanged u id intact
    where
    intact : ∀ t q → q ∈ offers t → ticket q ≡ id →
      removed (path u) (path (suc u)) q ≡ false
    intact t q _ _ rewrite same = rollback (path (suc u)) q
```
