# What a five-minute audit must do

A dropped event must not leave search stale. Keep the full inventory from
`IncrementalEventual`, including Git ignore and alias resolution. For each
checkout and relative path, classify the current observation again. Missing
and excluded paths have no membership. A directory error stays pending.
A file above the byte limit only needs a size check. None needs a content read.

For an eligible file, keep a witness in the family watcher after successful
publication. Store the published version and its indexing attributes, or the
fact that the input was binary or invalid UTF-8. Keeping source bytes would
duplicate the database in memory. A cold watcher reads once to establish
evidence. Maintenance may deliberately discard evidence to rebuild the index.

The key below uses natural numbers as lossless identifiers for each component,
including signed timestamps. Compare the whole tuple. In order these are device,
inode, length, modification seconds and nanoseconds, status-change seconds and
nanoseconds, tier, selection limit, structural limit and the current published
version (an absent version has a distinct code). The checkout and path select
the table entry. Replacing a file changes its identity. Rewriting an existing
file and restoring its mtime still changes its ctime on the supported filesystem.
Size and mtime alone would miss that edit.

```agda
{-# OPTIONS --safe #-}
module Muninn.AuditReuse where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; _≟_)
open import Data.Vec using (Vec)
import Data.Vec.Properties as V
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Empty using (⊥-elim)

Key = Vec ℕ 11

data Entry : Set where
  cold : Entry
  saved : Key → Entry

data Work : Set where
  inherit read : Work

plan : Entry → Key → Work
plan cold now = read
plan (saved old) now with V.≡-dec _≟_ old now
... | yes _ = inherit
... | no _ = read

unchanged : ∀ key → plan (saved key) key ≡ inherit
unchanged key with V.≡-dec _≟_ key key
... | yes _ = refl
... | no contra = ⊥-elim (contra refl)

missedEdit : ∀ old now → old ≢ now → plan (saved old) now ≡ read
missedEdit old now changed with V.≡-dec _≟_ old now
... | yes eq = ⊥-elim (changed eq)
... | no _ = refl
```

A reuse decision skips reading, decoding, hashing and preparing new chunks.
The filesystem premise is essential. A stable key must identify the same
readable bytes. If a filesystem hides a change to every field, metadata
cannot distinguish the two histories. The following law exposes exactly
where this premise enters recovery. Even without an event the result of
a warm audit must agree with a fresh observation.

```agda
result : ∀ {A : Set} → Work → A → A → A
result inherit prior fresh = prior
result read prior fresh = fresh

recovery : ∀ {A : Set} old now (prior fresh : A) →
  (old ≡ now → prior ≡ fresh) →
  result (plan (saved old) now) prior fresh ≡ fresh
recovery old now prior fresh stable with V.≡-dec _≟_ old now
... | yes eq = stable eq
... | no _ = refl
```

Only admit evidence from a stable read. A changed stamp across the read
invalidates the attempt. A failed publication cannot bless a new version.
A complete audit replaces the table, dropping disappeared paths. A partial
pass updates touched paths only. Validation uses the last committed evidence,
so a new observation cannot certify itself.

Oversized paths remain visible in status. A warning describes entry into
that condition at a successful commit. For example, two audits of a 12 MiB
file under a 10 MiB limit give one warning. Shrinking below the limit and
then growing above it warrants a second warning. Logging every observation
would also report speculative scans and rollbacks. A time throttle would
eventually repeat the same warning and could hide a genuine recurrence.

```agda
publish : ∀ {A : Set} → Bool → A → A → A
publish false prior next = prior
publish true prior next = next

rollback : ∀ {A : Set} (prior next : A) → publish false prior next ≡ prior
rollback prior next = refl

warn : Bool → Bool → Bool → Bool
warn true false true = true
warn _ _ _ = false

quiet : ∀ committed state → warn committed state state ≡ false
quiet false state = refl
quiet true false = refl
quiet true true = refl

open import Data.Product using (_×_; _,_)

onlyEntry : ∀ committed prior next → warn committed prior next ≡ true →
  (committed ≡ true) × (prior ≡ false) × (next ≡ true)
onlyEntry false _ _ ()
onlyEntry true true _ ()
onlyEntry true false true refl = refl , refl , refl

rearmed : ∀ prior → warn true (publish true prior false) true ≡ true
rearmed prior = refl
```
