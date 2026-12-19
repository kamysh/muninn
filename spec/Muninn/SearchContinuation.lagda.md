# Reconnecting to an admitted search

A tool call has a JSON-RPC ID on one connection. Its saved search has an
operation ID that survives losing that connection. Reusing the integer 7
on a new connection must never select an earlier search. Use the same
operation ID type as the catalog's continuation request. A new request
gets a distinct ticket. Looking up a previous operation never enters the
admission queue.

For example, a client may reconnect before publication and poll again
after completion. The first lookup must recover the saved checkout and
query. The second can return the result. A future result in an execution
history must remain invisible until its actual delivery time. Removal takes priority over both pending and completed lookups. Return
an expired-ID response without the old query or page. The optional
message in a continuation cannot replace the saved search.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchContinuation where

import Muninn.CatalogInputs as I
import Muninn.Catalog as C
import Muninn.Purpose as P
open import Data.Bool using (true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Nat using (_≤_; _<_; _≤?_)
open import Data.Nat.Properties using (<⇒≱)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open P.Trace
open P.Reply
open P.Query

data Lookup : Set where
  expiredId unknown : Lookup
  waiting : P.Time → P.Query → Lookup
  delivered : P.Reply → Lookup

saved : Maybe (P.Time × P.Query) → Lookup
saved nothing = unknown
saved (just (t , q)) = waiting t q

lookup : P.Trace → P.Time → I.ContinueInput → Lookup
lookup h u (I.continueInput id _) with expired h u id
... | true = expiredId
... | false with completed h id
...   | nothing = saved (held h u id)
...   | just r with returned r ≤? u
...     | yes _ = delivered r
...     | no _ = saved (held h u id)

invalid : ∀ h u id message → expired h u id ≡ true →
  lookup h u (I.continueInput id message) ≡ expiredId
invalid h u id message gone rewrite gone = refl

before : ∀ h u id message t q →
  expired h u id ≡ false → held h u id ≡ just (t , q) →
  (∀ r → completed h id ≡ just r → u < returned r) →
  lookup h u (I.continueInput id message) ≡ waiting t q
before h u id message t q live kept later rewrite live with completed h id
... | nothing rewrite kept = refl
... | just r with returned r ≤? u
...   | yes early = ⊥-elim (<⇒≱ (later r refl) early)
...   | no _ rewrite kept = refl

after : ∀ h u id message r → expired h u id ≡ false → completed h id ≡ just r → returned r ≤ u →
  lookup h u (I.continueInput id message) ≡ delivered r
after h u id message r live result due rewrite live | result with returned r ≤? u
... | yes _ = refl
... | no late = ⊥-elim (late due)

reconnect : ∀ {l e h} → P.Purpose l e h →
  ∀ t q a → P.arrives e h t q → P.Responded h t q a →
  delivery a ≡ P.indexing (ticket q) → ∀ u → returned a ≤ u → expired h u (ticket q) ≡ false →
  (∀ r → completed h (ticket q) ≡ just r → u < returned r) →
  ∀ message → lookup h u (I.continueInput (ticket q) message) ≡ waiting t q
reconnect {h = h} goals t q a issued answered pending u started live later message =
  before h u (ticket q) message t q live
    (P.Resumption.preserve (P.Purpose.continuation goals) t q a issued answered pending u started live later)
    later
```
