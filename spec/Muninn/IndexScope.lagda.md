# Which index may a step change?

An independent Boolean permission for every checkout at every instant
could forbid a repair forever or authorize a write during a search.
Instead use the canonical request dispatched in that step. This concerns
published code and its artifacts. Writing usage or a note, for example,
can change other database rows without touching the code view.

The ownership map is the checkout identity established at registration.
The same family may have a main checkout and a linked checkout. A publish
job names exactly one. Testing only the family would allow it to replace
the other checkout. A family watcher can reconcile both. A shared code
embedding can also affect both views. Background indexing requires an
enabled target. Explicit removal and administrative replacement must
still work when the watcher has stopped.

A fleet reindex uses the resolved owner list recorded with the request.
A scan, receipt lookup or restart alone has no index write authority.
Recovery dispatches the original scoped work. Unrecognized new catalog
operations must be classified before this module can type-check.

```agda
{-# OPTIONS --safe #-}
module Muninn.IndexScope where

import Muninn.Catalog as C
import Data.Empty
import Muninn.CatalogInputs as I
import Muninn.Worktree as W
import Muninn.Canonical as K
import Muninn.RequestCodecs as Code
import Muninn.SharedResultRemoval as Shared
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (proj₁)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

module At (owner : W.CheckoutId → W.FamilyId) (enabled : W.CheckoutId → Bool)
          (c : W.CheckoutId) where
  family : W.FamilyId → Bool
  family f = does (Shared.sameFamily f (owner c))

  owned : I.Owner → Bool
  owned I.installationOwner = false
  owned (I.repositoryOwner f) = family f
  owned (I.repositoriesOwner fs) = Shared.member (owner c) fs

  target : I.FamilyTarget → Bool
  target f = family (I.FamilyTarget.expectedFamily f)

  scoped : I.Owner → I.ReindexTarget → Bool
  scoped o (I.foregroundIndex f) = target f
  scoped o (I.detachedIndex f) = target f
  scoped o I.allRegistered = owned o

  user : ∀ i → I.IntentInput i → Bool
  user I.inspectGlobal _ = false
  user I.replaceGlobal _ = false
  user I.inspectPolicy _ = false
  user I.checkPolicy _ = false
  user I.applyPolicy x = target (I.PolicyTarget.target (proj₁ (I.Mutation.input x)))
  user I.preflight _ = false
  user I.register x = owned (I.Mutation.owner x)
  user I.start x = target (I.PolicyTarget.target (I.Mutation.input x))
  user I.reindex x = scoped (I.Mutation.owner x) (I.Mutation.input x)
  user I.pause _ = false
  user I.resume _ = false
  user I.cancel _ = false
  user I.unregister x = target (I.Mutation.input x)
  user I.forget x = target (I.Mutation.input x)
  user I.recreateIndex x = target (proj₁ (I.Mutation.input x))
  user I.convertDirectory x = target (I.Mutation.input x)
  user I.status _ = false
  user I.usage _ = false
  user (I.searchCode _) _ = false
  user I.searchStructure _ = false
  user I.writeNote _ = false
  user I.searchNotes _ = false
  user I.deleteNote _ = false
  user I.listNotes _ = false
  user I.continueRequest _ = false

  group : I.FamilyJob → Bool
  group j = family (I.FamilyJob.family j)

  one : I.CheckoutJob → Bool
  one j = does (K.compare Code.checkoutId (I.CheckoutJob.checkout j) c) ∧ group (I.CheckoutJob.parent j)

  job : ∀ j → I.JobInput j → Bool
  job I.preparePublic _ = false
  job I.prepareFamily _ = false
  job I.prepareGraph _ = false
  job I.fleetScan _ = false
  job I.discoverCheckouts f = group f
  job I.observeCheckout _ = false
  job I.reconcileFamily f = group f
  job I.reconcileCheckout j = one j
  job I.watchBatch x = group (proj₁ x)
  job I.analyzeFile x = one (I.FileJob.parent x)
  job I.publishCheckout j = one j
  job I.embedCode x = group (proj₁ x)
  job I.embedNote _ = false
  job I.reclaimExcluded f = group f
  job I.reclaimRetired f = group f
  job I.handoff _ = false
  job I.recoverOperation _ = false
  job I.recordUsage _ = false
  job I.appendLog _ = false
  job I.pruneLogs _ = false
  job I.flushDiagnostics _ = false

  allows : Maybe C.Request → Bool
  allows nothing = false
  allows (just (C.user a i)) = user (C.canonicalIntent a) i
  allows (just (C.background j i)) = job j i ∧ enabled c
  allows (just (C.control _ _)) = false
  allows (just (C.localUi _)) = false

  sibling : ∀ j → I.CheckoutJob.checkout j ≢ c →
    allows (just (C.background I.publishCheckout j)) ≡ false
  sibling j different with K.compare Code.checkoutId (I.CheckoutJob.checkout j) c
  ... | no _ = refl
  ... | yes same = Data.Empty.⊥-elim (different same)

  unrelated : ∀ f → I.FamilyJob.family f ≢ owner c →
    allows (just (C.background I.reconcileFamily f)) ≡ false
  unrelated f different with Shared.sameFamily (I.FamilyJob.family f) (owner c)
  ... | no _ = refl
  ... | yes same = Data.Empty.⊥-elim (different same)

  repair : ∀ j → I.CheckoutJob.checkout j ≡ c →
    I.FamilyJob.family (I.CheckoutJob.parent j) ≡ owner c → enabled c ≡ true →
    allows (just (C.background I.publishCheckout j)) ≡ true
  repair j same parent on with K.compare Code.checkoutId (I.CheckoutJob.checkout j) c
  ... | no wrong = Data.Empty.⊥-elim (wrong same)
  ... | yes _ with Shared.sameFamily (I.FamilyJob.family (I.CheckoutJob.parent j)) (owner c)
  ...   | no wrong = Data.Empty.⊥-elim (wrong parent)
  ...   | yes _ = on
```
