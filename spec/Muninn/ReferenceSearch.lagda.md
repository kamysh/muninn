# Computing the comparison page

A saved result cannot serve as its own reference. Start with all occurrences
from the independent source scan. Check the stored version, current policy,
and per-item availability before scoring. The catalog input supplies the
original search text and, for structural requests, the relation and direction.
The comparison engine receives no page limit or approximation switch.

For example, if three eligible functions share a name, the term dictionary
may match all three. The reference orders the whole set before applying the
page limit. A failed encoder leaves the posting eligible. Removing the file
from policy revokes both routes.

```agda
{-# OPTIONS --safe #-}
module Muninn.ReferenceSearch where

open import Muninn.Purpose
open import Muninn.SourceInventory using (Source; Snapshot; Sources; key; Binding)
import Muninn.InventoryDecision as I
import Muninn.RetrievalNumerics as N
import Muninn.RetrievalSelection as Order
import Muninn.RetrievalText as T
import Muninn.AdmittedSelection as A
import Muninn.Config as C
import Muninn.VectorData as V
import Muninn.Worktree as W
open import Muninn.Float using (Float; fromℕF)
open import Agda.Builtin.Float using (primFloatLess)
open import Data.Nat using (ℕ; _≟_; _≤?_)
open import Data.List using (List; []; _∷_; _++_; concatMap)
open import Data.String using (String; toList)
import Data.String as Str
open import Data.Bool using (Bool; false; true; _∧_; _∨_; if_then_else_)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Provider observations are indexed by original input. No field accepts
-- a list of winners. Hit identities are versioned and include source paths.
record Evidence : Set where
  field
    scans : Sources
    dictionary : T.Engine
    pgvector : N.PgVector
    content path : Hit → String
    fileKey chunkKey : Hit → ℕ
    queryVector : Checkout → Revision → String → V.Value
    storedVector : Checkout → Revision → Hit → V.Value
    profile : Checkout → Revision → W.EmbeddingKey
    queryProfile : ∀ c v q → V.Value.profile (queryVector c v q) ≡ profile c v
    queryInput : ∀ c v q → V.Value.source (queryVector c v q) ≡ q
    vectorInput : ∀ c v x → V.Value.source (storedVector c v x) ≡ content x
    vectorProfile : ∀ c v x →
      V.Value.profile (storedVector c v x) ≡ profile c v
    gitDefault : Time → Checkout → String → Bool
    definitionsOnly : String → Bool
    relation subject sourceSymbol targetSymbol : Hit → ℕ
    soughtRelation soughtName : String → ℕ
    relatedPath : Hit → String
    line : Hit → ℕ

select : (Hit → Bool) → List Hit → List Hit
select test [] = []
select test (x ∷ xs) with test x
... | true = x ∷ select test xs
... | false = select test xs

insertOnce : (Hit → Hit → Bool) → Hit → List Hit → List Hit
insertOnce earlier x [] = x ∷ []
insertOnce earlier x (y ∷ ys) with x ≟ y
... | yes _ = y ∷ ys
... | no _ with earlier x y
...   | true = x ∷ y ∷ ys
...   | false = y ∷ insertOnce earlier x ys

sort : (Hit → Hit → Bool) → List Hit → List Hit
sort before [] = []
sort before (x ∷ xs) = insertOnce before x (sort before xs)

containsWord : String → List String → Bool
containsWord word [] = false
containsWord word (x ∷ xs) = does (word Str.≟ x) ∨ containsWord word xs

allTerms : List String → List String → Bool
allTerms [] doc = true
allTerms (x ∷ xs) doc = containsWord x doc ∧ allTerms xs doc

meaningful : List String → List String → Bool
meaningful [] doc = false
meaningful (x ∷ xs) doc = allTerms (x ∷ xs) doc

byScore : (Hit → Hit → Bool) → (Hit → Float) → Hit → Hit → Bool
byScore tie score x y with primFloatLess (score y) (score x)
... | true = true
... | false with primFloatLess (score x) (score y)
...   | true = false
...   | false = tie x y

module Compute (facts : Evidence) (env : Reference) where
  open Evidence facts
  open T.Engine dictionary
  open Snapshot
  current : Time → Checkout → Snapshot
  current t c = scans c (Reference.revision env t c)

  classify : Time → Checkout → Hit → C.Decision
  classify t c x = A.classify (policy s) (admitted s)
    (gitDefault t c (path x)) (path x) false
    where s = current t c
  vendor : Time → Checkout → Hit → Bool
  vendor t c x with classify t c x
  ... | C.T2 = true
  ... | _ = false

  tie : Hit → Hit → Bool
  tie x y with chunkKey x ≟ chunkKey y
  ... | no _ = does (chunkKey x ≤? chunkKey y)
  ... | yes _ = Order.lexical (toList (path x)) (toList (path y))

  edgeOrder : Hit → Hit → Bool
  edgeOrder x y with relatedPath x Str.≟ relatedPath y
  ... | no _ = Order.lexical (toList (relatedPath x)) (toList (relatedPath y))
  ... | yes _ with line x ≟ line y
  ...   | no _ = does (line x ≤? line y)
  ...   | yes _ = does (x ≤? y)

  module Read (t : Time) (c : Checkout) (v : Revision) where
    s = scans c v
    present : Kind → Hit → Bool
    present k x = does (I.Scan.decide s (key k x))

    code : Hit → Bool
    code x with classify t c x
    ... | C.Drop = false
    ... | _ = present passage x ∨ present definition x ∨ present relationship x

    visibleNote : Hit → Bool
    visibleNote x = present note x ∧ contains x (visibleNotes (current t c))

    allowed : Hit → Bool
    allowed x = code x ∨ visibleNote x

    module Lookup (q : String) (readyFor : Item → Bool) where
      wordsMatch : Hit → Bool
      wordsMatch x = meaningful (normalize q) (normalize (content x))

      similarity : Hit → Float
      similarity x = N.similarity pgvector (V.Value.values (queryVector c v q))
        (V.Value.values (storedVector c v x))

      endpoint : Hit → Bool
      endpoint x = code x ∧ present definition x ∧ readyFor (key definition x)

      related : Hit → Bool
      related x = code x ∧ present relationship x ∧ readyFor (key relationship x) ∧
        endpoint (sourceSymbol x) ∧ endpoint (targetSymbol x) ∧
        does (relation x ≟ soughtRelation q) ∧ does (subject x ≟ soughtName q)

      passages = concatMap Source.passages (texts s)
      eligible : Kind → Hit → Bool
      eligible k x = code x ∧ present k x ∧ readyFor (key passage x) ∧ readyFor (key k x)

      lexical = sort (byScore tie (λ x → rank64 q (content x)))
        (select (λ x → eligible posting x ∧ wordsMatch x) passages)
      semantic = sort (byScore tie similarity)
        (select (λ x → eligible vector x ∧ primFloatLess (fromℕF 0) (similarity x)) passages)
      structure = if definitionsOnly q
        then sort edgeOrder (select (λ x → endpoint x ∧ does (subject x ≟ soughtName q))
          (concatMap Source.definitions (texts s)))
        else sort edgeOrder (select related (concatMap Source.relationships (texts s)))

      annotations = select (λ x → visibleNote x ∧ readyFor (key note x)) (visibleNotes s)
      noteOrder = λ x y → does (x ≤? y)
      noteVectors = sort (byScore noteOrder similarity) annotations
      noteWords = sort (byScore noteOrder (λ x → rank64 q (content x)))
        (select wordsMatch annotations)
      notesPage = order (λ x → combine false (contribution x 0 noteVectors)
        (contribution x 0 noteWords)) [] (noteVectors ++ noteWords)

  reference : Reference
  reference = I.inventory scans (record env
    { allowed = Read.allowed
    ; lexical = λ t c q v → Read.Lookup.lexical t c v q
    ; exhaustive = λ t c q v → Read.Lookup.semantic t c v q
    ; structuralHits = λ t c q v → Read.Lookup.structure t c v q
    ; noteHits = λ t c q v → Read.Lookup.notesPage t c v q
    ; fileOf = fileKey
    ; vendor = vendor })

  bound : Binding scans reference
  bound = record
    { includes = λ c v i → I.accept (I.Scan.decide (scans c v) i)
    ; excludes = λ c v i → I.extract (I.Scan.decide (scans c v) i) }
```

This executable reference assumes versioned extraction and provider
observations. The production comparison must supply the actual texts,
coordinates and graph observations. It cannot supply preselected pages.

## Why the reference cannot silently lose a matching occurrence

Deduplication may collapse repeated occurrences of one identity. It must
preserve every distinct matching identity, regardless of the comparator
or where the occurrence appears in the scan. For example, two functions
with the same score and different paths must both reach the reference
ranking before pagination. The proof covers arbitrary scores and tie orders.

```agda
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

selectedMember : ∀ test {x xs} → x ∈ xs → test x ≡ true → x ∈ select test xs
selectedMember test {x} (here refl) found rewrite found = here refl
selectedMember test {xs = y ∷ ys} (there later) found with test y
... | true = there (selectedMember test later found)
... | false = selectedMember test later found

inserted : ∀ before x xs → x ∈ insertOnce before x xs
inserted before x [] = here refl
inserted before x (y ∷ ys) with x ≟ y
... | yes equal = here equal
... | no _ with before x y
...   | true = here refl
...   | false = there (inserted before x ys)

retained : ∀ before x {y xs} → y ∈ xs → y ∈ insertOnce before x xs
retained before x {xs = z ∷ zs} member with x ≟ z
... | yes _ = member
... | no _ with before x z
...   | true = there member
...   | false with member
...     | here eq = here eq
...     | there later = there (retained before x later)

rankedMember : ∀ before {x xs} → x ∈ xs → x ∈ sort before xs
rankedMember before {xs = y ∷ ys} (here refl) = inserted before y (sort before ys)
rankedMember before {xs = y ∷ ys} (there later) = retained before y (rankedMember before later)

exhaustiveMember : ∀ before test {x xs} → x ∈ xs → test x ≡ true →
  x ∈ sort before (select test xs)
exhaustiveMember before test member found = rankedMember before (selectedMember test member found)
```

## Check the connection to the ranking used by readers

A proof about a sorting helper alone would still accept a reference that
passed an empty list to it. Start from a specific occurrence in the scan
and conclude membership through the reference fields used by the reader.
For lexical retrieval a matching posting suffices even if its embedding
is pending. For semantic retrieval the vector and passage must both be
usable and the similarity must be positive.

```agda
module Candidates (facts : Evidence) (env : Reference)
                  (t : Time) (c : Checkout) (v : Revision)
                  (q : String) (readyFor : Item → Bool) where
  module R = Compute facts env
  module L = R.Read.Lookup t c v q readyFor

  semantic : ∀ x → x ∈ L.passages → L.eligible vector x ≡ true →
    primFloatLess (fromℕF 0) (L.similarity x) ≡ true →
    x ∈ Reference.exhaustive R.reference t c q v readyFor
  semantic x occurrence usable positive =
    exhaustiveMember (byScore R.tie L.similarity)
      (λ y → L.eligible vector y ∧ primFloatLess (fromℕF 0) (L.similarity y))
      occurrence match
    where
    match : L.eligible vector x ∧ primFloatLess (fromℕF 0) (L.similarity x) ≡ true
    match rewrite usable | positive = refl

  lexical : ∀ x → x ∈ L.passages → L.eligible posting x ≡ true →
    L.wordsMatch x ≡ true →
    x ∈ Reference.lexical R.reference t c q v readyFor
  lexical x occurrence usable positive =
    exhaustiveMember (byScore R.tie (λ y → T.Engine.rank64 (Evidence.dictionary facts)
      q (Evidence.content facts y))) (λ y → L.eligible posting y ∧ L.wordsMatch y)
      occurrence match
    where
    match : L.eligible posting x ∧ L.wordsMatch x ≡ true
    match rewrite usable | positive = refl
```
