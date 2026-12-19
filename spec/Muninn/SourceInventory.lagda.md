# Where the coverage denominator comes from

If an index loses a file, every stored passage can still have a vector.
The independent comparison begins with the selected checkout's filesystem
and the captured family policy. For each regular text source the parser
and chunker emit source occurrences with stable identities. Their evidence
is upstream of storage. Distinct occurrences include the path even when
the same file is visible through several checkouts.

A file costs one inventory entry even if it contains no symbols. Every
extracted passage requires its own text, posting and vector. Structure is
additional work only when supported and within the structural limit. For
example, a file between the two limits still contributes passages. A note
uses its effective checkout or family visibility independently of file
selection. The evidence adapter must enumerate the actual filesystem and
source occurrences, including failures. A SQL query over saved chunks is
not such an adapter.

```agda
{-# OPTIONS --safe #-}
module Muninn.SourceInventory where

open import Muninn.Purpose
import Muninn.AdmittedSelection as A
import Muninn.Config as C
import Muninn.FileLimits as F
open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false)
open import Data.String using (String)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Product using (proj₂)

key : Kind → ℕ → Item
key k n = record { kind = k ; identity = n }

record Source : Set where
  field
    path : String
    identity : ℕ
    gitDefault parser : Bool
    contents : F.Contents
    passages definitions relationships : List ℕ

record Snapshot : Set where
  field
    policy : C.FamilyPolicy
    admitted : A.FamilyEntries policy
    texts : List Source
    visibleNotes : List ℕ

open Source
open Snapshot

record Selected (s : Snapshot) (f : Source) : Set where
  field
    exists : f ∈ texts s
    included : A.classify (policy s) (admitted s) (gitDefault f) (path f) false ≢ C.Drop
    fits : F.TextAllowed (C.FamilyPolicy.limits (policy s)) (contents f)

Parsed : Snapshot → Source → Set
Parsed s f = F.StructureAllowed (C.FamilyPolicy.limits (policy s)) (contents f) (parser f)

data Required (s : Snapshot) : Item → Set where
  source : ∀ f → Selected s f → Required s (key file (identity f))
  text : ∀ f n → Selected s f → n ∈ passages f → Required s (key passage n)
  wordsOf : ∀ f n → Selected s f → n ∈ passages f → Required s (key posting n)
  vectorOf : ∀ f n → Selected s f → n ∈ passages f → Required s (key vector n)
  symbol : ∀ f n → Selected s f → Parsed s f → n ∈ definitions f → Required s (key definition n)
  edge : ∀ f n → Selected s f → Parsed s f → n ∈ relationships f → Required s (key relationship n)
  annotation : ∀ n → n ∈ visibleNotes s → Required s (key note n)

Sources = Checkout → Revision → Snapshot

record Binding (sources : Sources) (e : Reference) : Set where
  field
    includes : ∀ c v i → Required (sources c v) i → Reference.needed e c v i ≡ true
    excludes : ∀ c v i → Reference.needed e c v i ≡ true → Required (sources c v) i
```

## What a complete report implies

Pick any file from the independent inventory and any passage in that file.
The following proofs never look for a row to decide whether it is owed.
They apply to every complete report, including status reads during repair.
An omitted item makes a complete claim impossible.

```agda
module Claims {sources e} (bound : Binding sources e)
              {h t c r} (truth : Truth e h t c r)
              (complete : Report.claimsComplete r ≡ true) where
  current = sources c (Reference.revision e t c)
  prepared : ∀ i → Required current i → View.item (Trace.view h t c) i ≡ ready
  prepared i required = noHiddenOmission truth complete i
    (Binding.includes bound c _ i required)

  everyFile : ∀ f → Selected current f →
    View.item (Trace.view h t c) (key file (identity f)) ≡ ready
  everyFile f eligible = prepared _ (source f eligible)

  everyVector : ∀ f n → Selected current f → n ∈ passages f →
    View.item (Trace.view h t c) (key vector n) ≡ ready
  everyVector f n eligible member = prepared _ (vectorOf f n eligible member)
```
