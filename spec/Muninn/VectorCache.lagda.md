# Reusing a published vector inventory

A local search over 100,000 passages of 512 coordinates can expand into
51,200,000 intermediate rows if the database computes each sum over an
unnested vector. Keep one compact inventory per process. Cache binary32
coordinates and precomputed binary64 lengths. An entry has a 224 MiB
payload limit including IDs and lengths. The 512-coordinate workload
needs about 198 MiB. Multiple entries would multiply that cost for linked
checkouts. Drop the old entry before allocating another. The watcher
releases its inventory after the recovery queue drains.

A checkout publication number alone is unsafe. Backfill can turn a pending
row into a usable vector without a new publication. Give each repository
schema an opaque revision. Change it in the same transaction as a change
to the chunks or checkout memberships, including truncation. This covers
writes made by other connections. An aborted write leaves the old revision
visible. Read the revision, active checkout, inventory, coverage, and
requested result rows in one repeatable-read snapshot. A later publication
can only affect a later snapshot. A changed policy still requires the
outer visibility check before answering.

Use the database path when the inventory exceeds the cap, the schema lacks
a revision, the scope is a legacy directory, or a maintenance filter hides
versions. Never take a prefix of a large inventory to make it fit. A cache
miss can cost more than a hit. Serving an old page instead would hide edits.

```agda
{-# OPTIONS --safe #-}
module Muninn.VectorCache where

import Muninn.Purpose as P
import Data.Empty
import Muninn.RetrievalNumerics as N
open import Muninn.Float using (Float)
open import Agda.Builtin.Float using (primFloatSqrt)
open import Data.List using (List; []; _∷_; take; length)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤?_; _≟_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (*-monoˡ-≤; *-monoʳ-≤)
open import Data.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

limit : ℕ
limit = 224 * 1024 * 1024

-- The family and checkout select the inventory within a database revision.
record Key : Set where
  constructor key
  field family checkout revision : ℕ

record Inventory : Set where
  field vectors : List (P.Hit × List Float)
        pending waiting : ℕ

module Read (snapshot : Key → Inventory) where
  record Entry : Set where
    constructor cache
    field at : Key
          payload : Inventory
          loaded : payload ≡ snapshot at
          bytes : ℕ
          bounded : bytes ≤ limit

  select : Bool → Key → Entry → Inventory
  select false current _ = snapshot current
  select true (key f c v) (cache (key g d u) dataSet _ _ _) with f ≟ g | c ≟ d | v ≟ u
  ... | yes _ | yes _ | yes _ = dataSet
  ... | _ | _ | _ = snapshot (key f c v)

  faithful : ∀ allowed current entry → select allowed current entry ≡ snapshot current
  faithful false _ _ = refl
  faithful true (key f c v) (cache (key g d u) dataSet proof _ _) with f ≟ g | c ≟ d | v ≟ u
  ... | yes refl | yes refl | yes refl = proof
  ... | yes _ | yes _ | no _ = refl
  ... | yes _ | no _ | _ = refl
  ... | no _ | _ | _ = refl
```

## Why approximate requests can also use the exhaustive page

The local scan visits all usable candidates. Widen each coordinate before
multiplying and accumulate from the last coordinate toward the first,
as in `dot64`. Changing the reduction order can swap nearly tied results.
Sort positive scores descending with the chunk ID ascending for a tie.
The coverage flag continues to identify the requested mode. The examined
count reports the actual scan. Returning the exhaustive prefix in this
mode satisfies both the order and recall requirements for every page size.

```agda
open import Muninn.Float using (_/F_; _*F_)

norm : List Float → Float
norm xs = primFloatSqrt (N.dot64 xs xs)

score : List Float → List Float → Float → Float
score q xs size = N.clampCosine (N.dot64 q xs /F (norm q *F size))

sameScore : ∀ q xs → score q xs (norm xs) ≡ N.clampCosine (N.cosine64 q xs)
sameScore q xs = refl

omit : ∀ xs → P.OrderedSubset [] xs
omit [] = P.empty
omit (_ ∷ xs) = P.skip (omit xs)

prefix : ∀ n xs → P.OrderedSubset (take n xs) xs
prefix zero xs = omit xs
prefix (suc _) [] = P.empty
prefix (suc n) (_ ∷ xs) = P.keep (prefix n xs)

size : ∀ n (xs : List P.Hit) → length (take n xs) ≤ n
size zero xs = z≤n
size (suc n) [] = z≤n
size (suc n) (_ ∷ xs) = s≤s (size n xs)

headPresent : ∀ {x xs ys} → P.OrderedSubset (x ∷ xs) ys → P.contains x ys ≡ true
headPresent {x} (P.keep _) with x ≟ x
... | yes _ = refl
... | no contra = Data.Empty.⊥-elim (contra refl)
headPresent {x} (P.skip {x = y} sub) with x ≟ y
... | yes _ = refl
... | no _ = headPresent sub

dropHead : ∀ {x xs ys} → P.OrderedSubset (x ∷ xs) ys → P.OrderedSubset xs ys
dropHead (P.keep sub) = P.skip sub
dropHead (P.skip sub) = P.skip (dropHead sub)

allMatch : ∀ xs ys → P.OrderedSubset xs ys → P.matches xs ys ≡ length xs
allMatch [] ys _ = refl
allMatch (x ∷ xs) ys sub rewrite headPresent sub | allMatch xs ys (dropHead sub) = refl

identical : ∀ xs → P.OrderedSubset xs xs
identical [] = P.empty
identical (_ ∷ xs) = P.keep (identical xs)

recall : ∀ l xs → P.Limits.recallPercent l * length xs ≤ 100 * P.matches xs xs
recall l xs rewrite allMatch xs xs (identical xs) =
  *-monoˡ-≤ (length xs) (P.Limits.recallBounded l)

approximate : ∀ l n xs → P.Distinct xs → P.Approx l n xs (take n xs)
approximate l n xs unique = record
  { uniqueReference = unique ; orderedHits = prefix n xs
  ; bound = size n xs ; recall = recall l (take n xs) }
```

## Concurrent writers

One shared counter would serialize unrelated writers. A writer could
hold a chunk lock while waiting for that counter and block another writer
that acquired the locks in reverse order. Instead the revision is the
complete ordered set of visible transaction stamps. Each writing
transaction publishes a fresh stamp and discards older stamps that can
be locked immediately. Concurrent stamps can coexist. Never compare only
the greatest stamp, since the earlier writer may commit last. A reader
uses the database if more than 128 stamps remain. The next writer can
compact the set. Multiple statements in one transaction need only one
stamp because readers use separate read-only transactions.

```agda
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Relation.Binary.PropositionalEquality using (_≢_)

changed : ∀ {stamp : ℕ} {before after} → stamp ∉ before → stamp ∈ after → before ≢ after
changed absent present refl = absent present
```
