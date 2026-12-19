# What can a tool call change?

A search can save a receipt and build an index for a linked checkout. Even
full-text search can take this path. A saved request can also finish an upsert
or deletion of a note. Calling every search or continuation a read would hide
these effects. Policy checks and inventory examine a checkout without changing
its policy. Listing notes resolves the checkout on disk, so even a read can
interact with the outside world.

The boundary here is application work. Diagnostic logging and optional usage
accounting can still record successful calls. Index replacement, changes to
authorization and cancellation count as changes, even when authored code
survives. Setting the pause flag twice has the same effect as setting it once.
A repeated search can see another checkout revision and do more work.

A client can grant permission separately. Changing that permission must never
change the effects advertised by the server. The catalogue covers every legal
argument, including optional arguments. An exhaustive match makes a new tool
a decision the author must make before Agda accepts the catalogue.

```agda
{-# OPTIONS --safe #-}
module Muninn.McpAnnotations where

open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Muninn.Catalog as C

data Tool : Set where
  ordinary : C.McpTool → Tool
  admin : C.McpAdministration → Tool
  continuation : Tool

data Effect : Set where
  observe change setFlag : Effect

record Profile : Set where
  constructor profile
  field
    effect : Effect
    external : Bool

classify : Tool → Profile
classify (ordinary C.searchHybrid) = profile change true
classify (ordinary C.searchFulltext) = profile change true
classify (ordinary C.searchSemantic) = profile change true
classify (ordinary C.searchStructural) = profile change true
classify (ordinary C.recordKnowledge) = profile change true
classify (ordinary C.searchKnowledge) = profile change true
classify (ordinary C.deleteKnowledge) = profile change true
classify (ordinary C.listKnowledge) = profile observe true
classify (admin C.inspect) = profile observe true
classify (admin C.check) = profile observe true
classify (admin C.apply) = profile change true
classify (admin C.inventory) = profile observe true
classify (admin C.registerFamily) = profile change true
classify (admin C.startFamily) = profile change true
classify (admin C.reindexFamily) = profile change true
classify (admin C.pauseFamily) = profile setFlag true
classify (admin C.resumeFamily) = profile setFlag true
classify (admin C.cancelWork) = profile change true
classify (admin C.inspectStatus) = profile observe true
classify (admin C.unregisterFamily) = profile change true
classify (admin C.forgetRepository) = profile change true
classify (admin C.recreateDerived) = profile change true
classify (admin C.convert) = profile change true
classify continuation = profile change true

```

Only observation is read-only. Destructive means that existing state can change or
disappear. Repeatability refers to further effects with the same arguments,
even if the response differs. For reads the two write hints are immaterial.

```agda
record Hints : Set where
  constructor hints
  field
    readOnlyHint destructiveHint idempotentHint openWorldHint : Bool

open Hints

encode : Profile → Hints
encode (profile observe x) = hints true false true x
encode (profile change  x) = hints false true false x
encode (profile setFlag x) = hints false true true x

annotations : Tool → Hints
annotations t = encode (classify t)

external-preserved : ∀ t → openWorldHint (annotations t) ≡ Profile.external (classify t)
external-preserved t with classify t
... | profile observe x = refl
... | profile change x = refl
... | profile setFlag x = refl

read-only-exact : ∀ t → readOnlyHint (annotations t) ≡ true → Profile.effect (classify t) ≡ observe
read-only-exact t with classify t
... | profile observe x = λ _ → refl
... | profile change x = λ ()
... | profile setFlag x = λ ()

change-warns : ∀ t → Profile.effect (classify t) ≡ change →
  destructiveHint (annotations t) ≡ true
change-warns t with classify t
... | profile observe x = λ ()
... | profile change x = λ _ → refl
... | profile setFlag x = λ ()

```

## Which searches reserve a ticket?

A registered note search saves its intent and result even if the checkout
has no code index yet. For example, a fifth note search competing with four
code searches receives the same retryable busy response. Using a separate
note queue would bypass the admission limit. A legacy key outside a family
has no family receipt store and continues to read directly. A single MCP
annotation must cover both routes. Losing a registration during an accepted
request invalidates its ID and cannot redirect it to legacy notes.

```agda
import Muninn.Purpose as P

data Scope : Set where
  registered legacyNotes : Scope

data Route : Set where
  reserve direct : Route

noteRoute : Scope → Route
noteRoute registered = reserve
noteRoute legacyNotes = direct

searchWrites : ∀ m → Profile.effect (classify (ordinary (P.tool m))) ≡ change
searchWrites P.words = refl
searchWrites P.exact = refl
searchWrites P.approximate = refl
searchWrites P.hybrid = refl
searchWrites P.structural = refl
searchWrites P.notes = refl

directOnlyOutside : ∀ s → noteRoute s ≡ direct → s ≡ legacyNotes
directOnlyOutside registered ()
directOnlyOutside legacyNotes _ = refl
```
