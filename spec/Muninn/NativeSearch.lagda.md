# Native vector search in one database snapshot

For a checkout, read only its published file versions after visibility
filtering. For a directory, select its own non-hidden chunks. Read coverage,
distances and winning rows from the same repeatable-read snapshot. If a
writer replaces a vector under an existing chunk ID, the next snapshot sees
the replacement even without a checkout publication. No process stores a
second searchable inventory. Older clients still depend on revision triggers,
so retain those migrations during coexistence.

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

A lexical hit at position one can also be a semantic hit at position
101. With a ten-result page, stopping each input after 100 hits loses
its second contribution. Rank the full positive vector list and full
lexical list in the same snapshot. Apply the vendor factor before
ordering and count at most three winners per path. On equal weights
keep first occurrence in vector then text order. Only then take the page.
Reading passage bodies for every candidate would waste memory. Reading
only final bodies is safe when their IDs and scores have been fixed
in that same snapshot.

The query transfers ranked identities. Replacing a database stream with
the same complete ordered list preserves every fused page. Truncation
before fusion invalidates the equality in general.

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

Use pgvector cosine distance for every eligible usable row, including
when the caller permits approximation. An approximate index can stop
before discovering a visible match in a heavily filtered checkout. The
exhaustive prefix gives full recall without a second search. Return the
requested mode and the actual number examined. Only positive scores
participate. Equal scores use ascending chunk identity.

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

approximate : ∀ l n xs → P.Distinct xs → P.Approx l n xs (take n xs)
approximate l n xs unique = record
  { uniqueReference = unique ; orderedHits = prefix n xs
  ; bound = size n xs ; recall = recall l (take n xs) }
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
