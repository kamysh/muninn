# Reusing a published vector inventory

A local search over 100,000 passages of 512 coordinates can expand into
51,200,000 intermediate rows if the database computes each sum over an
unnested vector. Keep one compact inventory per process. Cache binary32
coordinates and precomputed binary64 lengths. An entry has a 224 MiB
payload limit including IDs and lengths. The 512-coordinate workload
needs about 198 MiB. Separate coordinate arrays would multiply that cost for linked
checkouts. Share coordinates across bounded checkout views. The watcher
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

For every vector ranking function, path map, vendor classification,
lexical list and page size, switching inventory sources preserves the
entire fused page. This uses the revision and ownership evidence of
`faithful`. It does not assume that a prefix preserves fusion.

```agda
  hybridPage : ∀ (rank : Inventory → List P.Hit) path vendor text n allowed current entry →
    take n (P.fusion path vendor (rank (select allowed current entry)) text) ≡
    take n (P.fusion path vendor (rank (snapshot current)) text)
  hybridPage rank path vendor text n allowed current entry
    rewrite faithful allowed current entry = refl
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

For the inventory, store coordinates once per family and chunk generation.
Each insert or update receives a fresh opaque generation, including an
update that retains the chunk ID. Treat the complete visible stamp set as
the validity boundary for checkout membership and coverage. After a change
refresh the manifest from the same snapshot, reuse only matching generations,
and read the missing coordinates. An edit to one checkout must neither
invalidate the meaning of an unchanged coordinate nor leak a new hit to
another checkout. If a second view would exceed the payload budget, evict
old views before loading it. Never publish a partial refresh after a read
failure or cancellation.

The following rule separates reuse of immutable values from decisions
about which values belong to an answer. The natural number names a complete
identity in the relevant domain, including the phase for Git. A manifest
is the ordered list selected by the current snapshot. The proof covers
arbitrary changes to membership and order, including deletion of every row.

```agda
open import Data.List using (map)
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

## Refresh and failure boundaries

Use at most two checkout views, evicting the oldest on a third distinct
checkout. This covers alternating main and linked searches. A third view
can be reconstructed without duplicating coordinates. A revision change
discards every view, including counts of pending and waiting chunks.
When the union overflows, compact to the generations still requested
before adding rows. Charge each row for the two UUIDs, the binary64 length,
all binary32 coordinates and two membership offsets. A single oversized
view goes to the database. If either revision metadata or the generation
column is missing during upgrade, use that same path.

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
open import Data.Maybe using (Maybe; just; nothing)

data Route : Set where
  database compact extend : Route

route : Bool → ℕ → ℕ → Route
route false _ _ = database
route true requested combined with requested ≤? limit
... | no _ = database
... | yes _ with combined ≤? limit
...   | yes _ = extend
...   | no _ = compact

oversized : ∀ metadata request combined → (request ≤ limit → Data.Empty.⊥) →
            route metadata request combined ≡ database
oversized false _ _ _ = refl
oversized true request combined tooLarge with request ≤? limit
... | no _ = refl
... | yes fits = Data.Empty.⊥-elim (tooLarge fits)

publish : Bool → Inventory → Maybe Inventory
publish false _ = nothing
publish true complete = just complete

failedRefresh : ∀ partial → publish false partial ≡ nothing
failedRefresh partial = refl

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
