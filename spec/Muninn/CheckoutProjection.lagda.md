# Reading independent checkout memberships

Suppose a checkout keeps version 7 of a file while the primary checkout
publishes version 8. Reading the primary as a fallback would silently change
the first checkout. Instead the selected membership determines the answer.
A shared baseline can still express that answer in the logical file model.
An absent file against a present baseline is a deletion. Equal entries
inherit. A different entry replaces the baseline.

The projection takes the path lookup after joining versions and attaching
the Git selection observation. A version ID alone does not encode Git ignore
rules. Equality covers the complete entry. The first law shows the lookup
is independent of the chosen baseline. The second excludes redundant deltas.

```agda
{-# OPTIONS --safe #-}
module Muninn.CheckoutProjection where

open import Muninn.ContentViews using (Entry; module Files)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Bool using (Bool; true; false)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

module View (equal : (a b : Maybe Entry) → Dec (a ≡ b)) where
  overlay : Files.Manifest → Files.Manifest → Files.Overlay
  overlay base selected p = Files.fileDifference equal (base p) (selected p)

  lookup : Files.Manifest → Files.Manifest → Files.Manifest
  lookup base selected p = Files.applyOverride (base p) (overlay base selected p)

  exact : ∀ base selected p → lookup base selected p ≡ selected p
  exact base selected p = Files.fileDifferenceResolves equal (base p) (selected p)

  independent : ∀ old new selected p → lookup old selected p ≡ lookup new selected p
  independent old new selected p = trans (exact old selected p) (sym (exact new selected p))

  minimal : ∀ base selected → Files.MinimalOverlay base (overlay base selected)
  minimal base selected p = Files.fileDifferenceMinimal equal (base p) (selected p)
```

## Upgrading historical data

The old SQL tables had two sources of membership. A delta row suppressed
inheritance even when its version was null. A retired checkout retains only
its own explicit versions. An unpublished active checkout inherits nothing.
The two SQL branches below are checked against that independent policy for
every path, including deletions. This law concerns the migration model.
The SQL predicates are checked separately.

```agda
rows : Bool → Bool → Maybe Entry → Files.Override → Maybe Entry
rows true false b Files.Inherit = b
rows true _ b (Files.Changed x) = just x
rows false true b (Files.Changed x) = just x
rows _ _ _ _ = nothing

policy : Bool → Bool → Maybe Entry → Files.Override → Maybe Entry
policy _ true b d = Files.applyOverride nothing d
policy true false b d = Files.applyOverride b d
policy false false b d = nothing

migration : ∀ indexed retired b d → rows indexed retired b d ≡ policy indexed retired b d
migration true false b Files.Inherit = refl
migration true false b Files.Deleted = refl
migration true false b (Files.Changed x) = refl
migration true true b Files.Inherit = refl
migration true true b Files.Deleted = refl
migration true true b (Files.Changed x) = refl
migration false true b Files.Inherit = refl
migration false true b Files.Deleted = refl
migration false true b (Files.Changed x) = refl
migration false false b d = refl
```

## Protecting legacy chunks during a captured cleanup batch

For a reader R holding chunk C, the identity to test is C. Looking for R in
its own list usually misses C. The same mistake applies to an accepted job.
The two predicates below are existential lookups over all reader and job
reference arrays in the statement snapshot. Rows outside the captured set,
rows belonging to a version and base rows are ineligible before this test.

```agda
open import Data.Nat using (ℕ)

deleteChunk : Bool → (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
deleteChunk false readers jobs c = false
deleteChunk true readers jobs c with readers c | jobs c
... | false | false = true
... | _ | _ = false

readerKeeps : ∀ eligible readers jobs c → readers c ≡ true →
  deleteChunk eligible readers jobs c ≡ false
readerKeeps false readers jobs c held = refl
readerKeeps true readers jobs c held rewrite held = refl

jobKeeps : ∀ eligible readers jobs c → jobs c ≡ true →
  deleteChunk eligible readers jobs c ≡ false
jobKeeps false readers jobs c held = refl
jobKeeps true readers jobs c held rewrite held with readers c
... | true = refl
... | false = refl

released : ∀ readers jobs c → readers c ≡ false → jobs c ≡ false →
  deleteChunk true readers jobs c ≡ true
released readers jobs c free idle rewrite free | idle = refl
```
