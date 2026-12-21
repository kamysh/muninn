# Candidate retrieval in one database snapshot

Resolve the checkout and exclude hidden file versions before admitting
candidates. Apply the equivalent path filter in a directory. Bind coverage,
candidate streams and winning rows to one repeatable read. A later snapshot
sees a committed vector replacement even if the checkout ID stays the same.
An implementation can use an index, or scan when few eligible rows remain.
An index probe that returns only invisible hits cannot establish absence.
Widen the search or fall back to an exact query in that snapshot.

```agda
{-# OPTIONS --safe #-}
module Muninn.NativeSearch where

import Muninn.Purpose as P
import Data.Empty
open import Muninn.Float using (Float)
open import Data.List using (List; []; _∷_; take; length; map)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤?_; _≟_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (*-monoˡ-≤; *-monoʳ-≤)
open import Data.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_; proj₁)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
```

## The same inventory must drive hybrid search

A lexical hit at position one might also occur at position 101 in the
semantic reference. A search that retrieved 100 semantic candidates
credits the lexical match alone. A search that retrieved 101 including
that hit credits both legs. Neither may drop an observed contribution.
Feed all retrieved identities to the same fusion rule, discount vendor
code, impose the per-file cap and only then paginate. The proof below
shows that dropping the score columns while preserving stream order
preserves the final fused page for any candidate count.

```agda
ids : List (P.Hit × Float) → List P.Hit
ids [] = []
ids ((hit , _) ∷ rest) = hit ∷ ids rest

allRows : ∀ rows → ids rows ≡ map proj₁ rows
allRows [] = refl
allRows ((hit , _) ∷ rest) = cong (hit ∷_) (allRows rest)

hybridPage : ∀ path vendor text n rows →
  take n (P.fusion path vendor (ids rows) text) ≡
  take n (P.fusion path vendor (map proj₁ rows) text)
hybridPage path vendor text n rows =
  cong (λ xs → take n (P.fusion path vendor xs text)) (allRows rows)
```

## Why approximate requests can also use the exhaustive page

A small visible set may be cheaper to scan. The resulting exact prefix
is a legal approximate answer and matches every reference identity.
This construction supplies one permitted strategy. The candidate
contract in [Purpose](Purpose.lagda.md) also admits strict subsets.
The count examined need not equal the number of usable embeddings.

```agda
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

approximate : ∀ n xs → P.Distinct xs → P.Approx n xs (take n xs) xs
approximate n xs unique = record
  { uniqueReference = unique ; candidates = identical xs
  ; page = refl ; hasCandidate = λ present → present }

-- Any measured, nonempty ordered subset can be paged directly.
fromPool : ∀ n xs ys → P.Distinct xs → P.OrderedSubset ys xs →
  (xs ≢ [] → ys ≢ []) → P.Approx n xs (take n ys) ys
fromPool n xs ys unique subset visible = record
  { uniqueReference = unique ; candidates = subset
  ; page = refl ; hasCandidate = visible }
```

## Proving that a smaller pool really is permitted

A statement that a pool may be smaller would be misleading if some other
field forced all the missing identities back in. Construct the complete
page certificate from any ordered candidate subset that preserves presence.
The identity and prefix lemmas prove that selection cannot introduce a
duplicate. The last construction works for every nonempty suffix of a
distinct reference. Even omitting earlier hits can satisfy the individual
page contract. It can still cost enough recall to reject the workload.

```agda
absentSubset : ∀ x {ys xs} → P.OrderedSubset ys xs →
  P.contains x xs ≡ false → P.contains x ys ≡ false
absentSubset x P.empty p = refl
absentSubset x (P.keep {x = y} sub) p with x ≟ y
... | yes _ = p
... | no _ = absentSubset x sub p
absentSubset x (P.skip {x = y} sub) p with x ≟ y
... | yes _ = Data.Empty.⊥-elim (impossible p)
  where
  impossible : true ≢ false
  impossible ()
... | no _ = absentSubset x sub p

distinctSubset : ∀ {ys xs} → P.OrderedSubset ys xs → P.Distinct xs → P.Distinct ys
distinctSubset P.empty P.none = P.none
distinctSubset (P.keep {x = x} sub) (P.fresh unseen rest) =
  P.fresh (absentSubset x sub unseen) (distinctSubset sub rest)
distinctSubset (P.skip sub) (P.fresh _ rest) = distinctSubset sub rest

candidatePage : ∀ n ref ys → P.Distinct (P.Ranking.primary ref) →
  P.OrderedSubset ys (P.Ranking.primary ref) →
  (P.Ranking.primary ref ≢ [] → ys ≢ []) →
  P.Page P.approximate n ref (take n ys) (P.collected ys [])
candidatePage n ref ys unique subset present =
  distinctSubset (prefix n ys) (distinctSubset subset unique) ,
  fromPool n _ ys unique subset present

open import Data.List using (_++_)
suffix : ∀ xs ys → P.OrderedSubset ys (xs ++ ys)
suffix [] ys = identical ys
suffix (_ ∷ xs) ys = P.skip (suffix xs ys)

omissionAllowed : ∀ n xs ys path tier → ys ≢ [] → P.Distinct (xs ++ ys) →
  P.Page P.approximate n (P.rankInputs (xs ++ ys) [] path tier)
    (take n ys) (P.collected ys [])
omissionAllowed n xs ys path tier present unique =
  candidatePage n (P.rankInputs (xs ++ ys) [] path tier) ys unique
    (suffix xs ys) (λ _ → present)
```

## What can be reused between searches?

A connection that owns a ticket lock must close on disconnect. Returning
it to a pool could leave a worker locked out. Reuse only the TLS connector
that prepares a new connection. Keep a separate entry for each transport
mode. Verification modes, explicit roots and client identities rebuild on
every open so certificate replacement is visible immediately. For the
remaining modes the trust store does not determine acceptance. Credentials,
transaction state, advisory locks and connection failures never enter this cache.

Git identity has a shorter lifetime. Within admission, the family lookup
and publication check may use the same discovery of a canonical directory.
Start execution with an empty discovery cache even if the same process
just committed the ticket. A linked worktree could have been replaced in
between. Recheck ownership against the saved root and administrative
directory. A failed discovery, a negative answer and an unrelated directory
are never aliases. Database membership and visibility are always read anew.
For example, two paths inside one family can have different checkout IDs.
Caching by family would silently answer from the wrong tree.

The following immutable row reuse law applies to encoder weight rows.
The ordered token sequence can contain repeated IDs.

```agda
open import Relation.Binary.PropositionalEquality using (cong₂)

data Transport : Set where
  disabled optional preferred required verifyAuthority verifyHost : Transport

shareConnector : Transport → Bool → Bool
shareConnector _ true = false
shareConnector verifyAuthority false = false
shareConnector verifyHost false = false
shareConnector _ false = true

freshMaterial : ∀ mode → shareConnector mode true ≡ false
freshMaterial mode = refl

module Reuse (read : ℕ → List Float) where
  record Slot : Set where
    constructor stored
    field identity : ℕ
          values : List Float
          valid : values ≡ read identity

  fetch : ℕ → Slot → List Float
  fetch i (stored j xs _) with i ≟ j
  ... | yes _ = xs
  ... | no _ = read i

  exactRow : ∀ i slot → fetch i slot ≡ read i
  exactRow i (stored j xs proof) with i ≟ j
  ... | yes refl = proof
  ... | no _ = refl

  refresh : List ℕ → (ℕ → Slot) → List (List Float)
  refresh ids slots = map (λ i → fetch i (slots i)) ids

  exactManifest : ∀ ids slots → refresh ids slots ≡ map read ids
  exactManifest [] slots = refl
  exactManifest (i ∷ ids) slots =
    cong₂ _∷_ (exactRow i (slots i)) (exactManifest ids slots)

discovery : ℕ → ℕ → ℕ → ℕ → Bool
discovery phase directory savedPhase savedDirectory
  with phase ≟ savedPhase | directory ≟ savedDirectory
... | yes _ | yes _ = true
... | _ | _ = false

newPhase : ∀ p q d e → p ≢ q → discovery p d q e ≡ false
newPhase p q d e different with p ≟ q | d ≟ e
... | yes equal | _ = Data.Empty.⊥-elim (different equal)
... | no _ | _ = refl
```

## The local encoder

The watcher and MCP read the same published Potion Base 32M files.
Reading a 123 MiB tensor into a buffer and decoding into a second equally
large array makes a short allocation overlap the other process's model.
Instead let the operating system share file pages. Open the model once,
check the expected artifact and read only requested rows into private
buffers. Pin the open file across pathname replacement and reject a short
or altered row. Reopening a changed artifact requires validation. This
avoids dangling borrowed slices and lets the operating system evict cold
pages. A request pays for row reads, so measure indexing as well as search.

Keep the existing tokenizer, character and token limits, unknown-token
filter, binary32 mean and normalization. Repeated IDs contribute repeatedly.
For example, a sequence containing the same word twice and another once
has three terms. Deduplicating lookups must preserve that multiplicity.
The storage rule below passes exactly the same ordered rows to every
pooling operation. An unreadable row is an error, never a zero vector.

```agda
module Encoder (weights : ℕ → List Float) where
  open Reuse weights
  pooled : ∀ (pool : List (List Float) → List Float) ids slots →
    pool (refresh ids slots) ≡ pool (map weights ids)
  pooled pool ids slots = Relation.Binary.PropositionalEquality.cong pool (exactManifest ids slots)
```

## Token bounds

The local encoder accepts the verified model and tokenizer from
`minishlab/potion-base-32M` revision
`1e5a03f8eeb2c98b928fbbd846f22f816360919f`. A new encoder revision
needs a new equivalence check. A partial or changed file cannot produce a
successful embedding. For each text take the first 512 times the median
vocabulary token length in characters, tokenize without special tokens,
remove unknown IDs and take at most 512 remaining IDs in order. Use the
upper median of token lengths in UTF-8 bytes. Sum rows in binary32, divide
by at least one term and normalize with the existing norm floor of 10⁻¹².

```agda
known : ℕ → List ℕ → List ℕ
known unknown [] = []
known unknown (i ∷ ids) with unknown ≟ i
... | yes _ = known unknown ids
... | no _ = i ∷ known unknown ids

tokens : ℕ → List ℕ → List ℕ
tokens unknown ids = take 512 (known unknown ids)

tokenBound : ∀ unknown ids → length (tokens unknown ids) ≤ 512
tokenBound unknown ids = size 512 (known unknown ids)
```
