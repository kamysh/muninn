# Inspecting a family

The caller needs the existing policy snapshot, the state of indexing and
the number of recorded calls. If two worktrees use different paths, counting
them as one gives a misleading history after a rename. Compare the original
path string exactly. Do not count rows with no path. A zero means no recorded
calls at this path, since recording may have been disabled.

All fields come from a single read-only snapshot. A paused family may have
published data, and a pending reindex may retain the previous publication.
For this reason, report authorization, pause, prior publication and outstanding
index work separately. The previous policy document remains intact.

```agda
{-# OPTIONS --safe #-}
module Muninn.FamilyStatus where

open import Data.Bool using (Bool; true; false)
open import Data.String using (String; _≟_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥-elim)

count : String → List (Maybe String) → ℕ
count path [] = zero
count path (nothing ∷ rest) = count path rest
count path (just p ∷ rest) with path ≟ p
... | yes _ = suc (count path rest)
... | no _ = count path rest

same : ∀ p rest → count p (just p ∷ rest) ≡ suc (count p rest)
same p rest with p ≟ p
... | yes _ = refl
... | no differs = ⊥-elim (differs refl)

other : ∀ p q rest → ¬ (p ≡ q) → count p (just q ∷ rest) ≡ count p rest
other p q rest different with p ≟ q
... | yes equal = ⊥-elim (different equal)
... | no _ = refl

owed : Bool → Bool → Bool
owed true false = true
owed _ _ = false

record Report (A : Set) : Set where
  constructor result
  field policy : A
        enabled paused everIndexed pending : Bool
        path : String
        calls : ℕ

inspect : ∀ {A} → A → Bool → Bool → Bool → Bool → String → List (Maybe String) → Report A
inspect policy enabled paused ever current p rows =
  result policy enabled paused ever (owed enabled current) p (count p rows)

preserve : ∀ {A} (policy : A) e paused ever current p rows →
  Report.policy (inspect policy e paused ever current p rows) ≡ policy
preserve policy e paused ever current p rows = refl
```
