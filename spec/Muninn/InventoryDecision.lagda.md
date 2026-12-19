# Deriving coverage from source observations

Traverse the independently captured checkout once conceptually for each
requested identity. This reference computation need not be the database
query plan. It tells us what must exist even when the checkout has no
indexed rows. A vendor file still counts. A selected file beyond its
structural limit can contribute text and vectors without contributing
structural candidates. Notes have their own visibility list.

The decision is constructive. A positive result gives the occurrence and
its selection evidence. A negative result rules out every occurrence in
the scan. A single successful lookup in a partial index cannot replace
either direction.

```agda
{-# OPTIONS --safe #-}
module Muninn.InventoryDecision where

open import Muninn.Purpose
open import Muninn.SourceInventory
import Muninn.AdmittedSelection as A
import Muninn.Config as C
import Muninn.FileLimits as F
open import Data.Nat using (ℕ; _≟_; _≤?_)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; length; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; Σ; _,_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (map′; _×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open Source
open Snapshot

Found : List Source → (Source → Set) → Set
Found xs p = Σ Source λ f → f ∈ xs × p f

find : ∀ xs {p} → (∀ f → Dec (p f)) → Dec (Found xs p)
find [] test = no λ { (_ , () , _) }
find (f ∷ rest) test with test f
... | yes ok = yes (f , here refl , ok)
... | no reject with find rest test
...   | yes (x , member , ok) = yes (x , there member , ok)
...   | no rejected = no λ { (_ , here refl , proof) → reject proof
                        ; (x , there later , proof) → rejected (x , later , proof) }

member? : ∀ n (xs : List ℕ) → Dec (n ∈ xs)
member? n [] = no λ ()
member? n (x ∷ xs) with n ≟ x
... | yes same = yes (here same)
... | no diff with member? n xs
...   | yes p = yes (there p)
...   | no miss = no λ { (here eq) → diff eq ; (there p) → miss p }

include? : ∀ d → Dec (d ≢ C.Drop)
include? C.Drop = no λ diff → diff refl
include? C.T1 = yes λ ()
include? C.T2 = yes λ ()

supported? : ∀ b → Dec (b ≡ true)
supported? false = no λ ()
supported? true = yes refl

module Scan (s : Snapshot) where
  caps = C.FamilyPolicy.limits (policy s)
  parse? : ∀ f → Dec (Parsed s f)
  parse? f = (length (contents f) ≤? C.FileLimits.selectedBytes caps) ×-dec
    ((length (contents f) ≤? C.FileLimits.structuralBytes caps) ×-dec supported? (parser f))

  seek : ∀ {p : Source → Set} → (∀ f → Dec (p f)) →
    Dec (Σ Source λ f → Selected s f × p f)
  seek {p} test = map′
    (λ { (f , member , (ok , fits) , result) →
      f , record { exists = member ; included = ok ; fits = fits } , result })
    (λ { (f , record { exists = member ; included = ok ; fits = fits } , result) →
      f , member , (ok , fits) , result })
    (find (texts s) λ f →
      (include? (A.classify (policy s) (admitted s) (gitDefault f) (path f) false) ×-dec
       (length (contents f) ≤? C.FileLimits.selectedBytes caps)) ×-dec test f)

  decide : ∀ i → Dec (Required s i)
  decide (record { kind = file ; identity = n }) = map′
    (λ { (f , sel , refl) → source f sel })
    (λ { (source f sel) → f , sel , refl })
    (seek λ f → n ≟ identity f)
  decide (record { kind = passage ; identity = n }) = map′
    (λ { (f , sel , occ) → text f n sel occ })
    (λ { (text f _ sel occ) → f , sel , occ })
    (seek λ f → member? n (passages f))
  decide (record { kind = posting ; identity = n }) = map′
    (λ { (f , sel , occ) → wordsOf f n sel occ })
    (λ { (wordsOf f _ sel occ) → f , sel , occ })
    (seek λ f → member? n (passages f))
  decide (record { kind = vector ; identity = n }) = map′
    (λ { (f , sel , occ) → vectorOf f n sel occ })
    (λ { (vectorOf f _ sel occ) → f , sel , occ })
    (seek λ f → member? n (passages f))
  decide (record { kind = definition ; identity = n }) = map′
    (λ { (f , sel , ok , occ) → symbol f n sel ok occ })
    (λ { (symbol f _ sel ok occ) → f , sel , ok , occ })
    (seek λ f → parse? f ×-dec member? n (definitions f))
  decide (record { kind = relationship ; identity = n }) = map′
    (λ { (f , sel , ok , occ) → edge f n sel ok occ })
    (λ { (edge f _ sel ok occ) → f , sel , ok , occ })
    (seek λ f → parse? f ×-dec member? n (relationships f))
  decide (record { kind = note ; identity = n }) = map′
    (annotation n) (λ { (annotation _ ok) → ok }) (member? n (visibleNotes s))

inventory : Sources → Reference → Reference
inventory src e = record e { needed = λ c v i → does (Scan.decide (src c v) i) }

open import Data.Empty using (⊥-elim)

accept : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
accept (yes _) _ = refl
accept (no refute) proof = ⊥-elim (refute proof)

extract : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
extract (yes proof) _ = proof
extract (no _) ()

binding : ∀ src e → Binding src (inventory src e)
binding src e = record
  { includes = λ c v i → accept (Scan.decide (src c v) i)
  ; excludes = λ c v i → extract (Scan.decide (src c v) i) }
```
