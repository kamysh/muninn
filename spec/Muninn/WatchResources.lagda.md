# What needs a directory watch?

An event is a hint. A complete audit is the authority. A recursive OS watch
can descend through a build environment link into an entire package tree.
Register physical directories individually instead. Watch the root and Git
administration so a new directory or branch can be discovered. Skip directory
links and generated trees such as .direnv, target and node_modules for event
delivery. This choice can delay discovery of explicitly included generated
files or changes through aliases. Keep those paths in the ordinary selection
and five-minute audit rules. Refresh registrations after topology changes and
on audits. A registration failure leaves the periodic audit available.

For example, changing a linked source without a notification must have the
same effect on membership as changing it under a watched directory. The
following law quantifies over every outcome of the complete inventory.

```agda
{-# OPTIONS --safe #-}
module Muninn.WatchResources where

open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Directory : Set where
  physical generated alias : Directory

register : Directory → Bool
register physical = true
register generated = false
register alias = false

reconcile : ∀ {A : Set} → Bool → Bool → A → A → A
reconcile true  _     old observed = observed
reconcile false true  old observed = observed
reconcile false false old observed = old

auditRecovers : ∀ {A : Set} d (old observed : A) →
  reconcile true (register d) old observed ≡ observed
auditRecovers d old observed = refl
```

## Comparing a cold checkout

Keeping every historical source for every matching path multiplies memory
by the number of versions. First compare bounded groups against the version
in the previous manifest. Release text only when identity, indexing attributes
and exact bytes agree. A hash match alone would accept a collision. Leave
all other inputs to the existing version search. For example, changing a
parser revision must still trigger preparation for identical text.

```agda
release : Bool → Bool → Bool
release true sameBytes = sameBytes
release false _ = false

exact : ∀ attributes bytes → release attributes bytes ≡ true → bytes ≡ true
exact true bytes proof = proof
exact false bytes ()

compatible : ∀ attributes bytes → release attributes bytes ≡ true → attributes ≡ true
compatible true bytes proof = refl
compatible false bytes ()
```
