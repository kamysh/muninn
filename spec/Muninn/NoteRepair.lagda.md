# Retrying a missing knowledge vector

Saving text must remain possible during a provider outage. Otherwise a user
could lose the note entirely. Leaving it permanently lexical would also be a
failure. A null vector is the durable retry signal. The worker visits pending
family notes in increasing ID order, once per pass. Advancing past an error
lets later notes succeed even when one input always fails. A later scan starts
a new pass. A crash can repeat a provider call, but cannot overwrite a vector
that another writer already supplied.

Before sending the title, a newline and the body to the configured family
provider, require an active registration, indexing permission, no pause,
and the same provider policy revision and dimension. Legacy path-only notes
have no such authority. Check these conditions again at publication. For
example, if the text changes while a provider is busy, its old result cannot
be used. Checking only the note ID would associate new words with an old
meaning. Never hold database locks over a provider request.

```agda
{-# OPTIONS --safe #-}
module Muninn.NoteRepair where

open import Data.Bool using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

record Snapshot : Set where
  constructor snapshot
  field registered enabled unpaused profileMatches missing : Bool

eligible : Snapshot → Bool
eligible (snapshot r e u p m) = r ∧ e ∧ u ∧ p ∧ m

-- same means identical family, note ID, title and body. Valid means one
-- finite nonzero vector of the configured dimension.
publish : Snapshot → Snapshot → Bool → Bool → Bool
publish before now same valid = same ∧ valid ∧ eligible before ∧ eligible now

stale : ∀ before now valid → publish before now false valid ≡ false
stale before now valid = refl

failed : ∀ before now same → publish before now same false ≡ false
failed before now false = refl
failed before now true = refl

revoked : ∀ before now → eligible now ≡ false → publish before now true true ≡ false
revoked before now stop rewrite stop with eligible before
... | false = refl
... | true = refl

repair : ∀ before now → eligible before ≡ true → eligible now ≡ true →
  publish before now true true ≡ true
repair before now accepted current rewrite accepted | current = refl

paused : ∀ r e p m → eligible (snapshot r e false p m) ≡ false
paused false e p m = refl
paused true false p m = refl
paused true true p m = refl
```
