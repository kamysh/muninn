# Who completes a saved search?

All stdio connections compete for the same four positions. Each position
belongs to one committed operation. A new connection does not create a
second pool. When a client omits the operation ID the server allocates a
UUID before attempting admission. An explicit ID lets a client look up the
same request after losing the connection. Reuse with different input fails.

The first tick of the scheduler sees the result of admission. For example,
if a database starts empty and a save succeeds, the first scheduled read
sees the new row. Looking up the ID before applying the transaction would
contradict the admission rule. The database arbitrates simultaneous saves.
The proof below separates a free position, identified by a bounded index,
from a full pool. A save failure creates no reservation. A failed connection
during commit may leave the outcome unknown. A retry must use the original
ID to resolve it.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchOwnership where

import Muninn.Purpose as P
import Muninn.ReleaseBudget as B
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

Slot = Fin (P.Gate.Pool.slots B.pool)

data Notice : Set where
  wait retry : Notice
  accepted : Slot → Notice

record Ticket : Set where
  constructor save
  field
    original : P.Query
    position : Slot

transaction : P.Query → Maybe Slot → Bool → Notice × Maybe Ticket
transaction q nothing _ = wait , nothing
transaction q (just i) false = retry , nothing
transaction q (just i) true = accepted i , just (save q i)

receipt : ∀ q free committed i →
  Data.Product.proj₁ (transaction q free committed) ≡ accepted i →
  (committed ≡ true) × (Data.Product.proj₂ (transaction q free committed) ≡ just (save q i))
receipt q nothing _ i ()
receipt q (just _) false i ()
receipt q (just _) true i refl = refl , refl

rollback : ∀ q free → Data.Product.proj₂ (transaction q free false) ≡ nothing
rollback q nothing = refl
rollback q (just _) = refl
```

## A connection can disappear at any step

The MCP process handles a connected request. The existing watcher polls
unfinished search slots and can take over after the database releases the
worker lock. Requiring a client to reconnect would strand work indefinitely.
A per-ticket lock excludes a second worker while the original still runs.
The admitting connection claims execution before the commit exposes a new
ticket. Otherwise the watcher can race an immediate search and cause the
caller to receive only a progress report. The lock lives on the dedicated
connection, so losing that connection after commit makes the work available
again. A retry never displaces an active owner.
The watcher must never execute an unrelated saved note operation.

An initial response can report indexing and the ticket ID. It releases
the connection but keeps the slot. The worker stores the final page before
releasing the slot. A client reconnecting later can read the stored result.
Removal invalidates outstanding and finished results alike. An unavailable
worker leaves the original query and deadline intact for recovery.

```agda
data Worker : Set where
  client watcher : Worker

data Event : Set where
  interrupt indexing remove : Event
  finish : P.Reply → Event

data State : Set where
  pending : Ticket → State
  finished : Ticket → P.Reply → State
  expired : State

step : Worker → Event → State → State
step _ remove _ = expired
step _ interrupt s = s
step _ indexing s = s
step _ (finish r) (pending t) = finished t r
step _ (finish r) (finished t a) = finished t a
step _ (finish r) expired = expired

slot : State → Maybe Slot
slot (pending t) = just (Ticket.position t)
slot _ = nothing

removal : ∀ w s → slot (step w remove s) ≡ nothing
removal w s = refl

irreversible : ∀ w e → step w e expired ≡ expired
irreversible w remove = refl
irreversible w interrupt = refl
irreversible w indexing = refl
irreversible w (finish _) = refl

retained : ∀ w v t → step w interrupt (step v indexing (pending t)) ≡ pending t
retained w v t = refl

recover : ∀ w t r →
  step watcher (finish r) (step w interrupt (pending t)) ≡ finished t r
recover w t r = refl

singleResult : ∀ w v t r a →
  step w (finish a) (step v (finish r) (pending t)) ≡ finished t r
singleResult w v t r a = refl
```

## Describe waiting truthfully

Only a missing snapshot justifies an indexing reply. If another worker
holds the request while a snapshot already exists, report that the request
is pending, without claiming an indexing event or a completed delivery.
For a new checkout with an incomplete Git operation, keep the ticket and
tell the caller which operation can be resumed after Git settles. Claiming
that indexing is running would hide the obstacle. An existing published
view stays usable while Git is busy. A transport poll is separate from the search result. If the original
deadline expires, a progress message about a published snapshot cannot
be counted as a timely result. Saving or polling again keeps the original
submission clock. On cancellation store the terminal cancellation and free
the position in one transaction.

```agda
data Progress : Set where
  building running : Progress

progress : Maybe P.Revision → Progress
progress nothing = building
progress (just _) = running

honestProgress : ∀ snapshot → progress snapshot ≡ building → snapshot ≡ nothing
honestProgress nothing _ = refl
honestProgress (just _) ()

cancel : State → State
cancel (pending _) = expired
cancel s = s

released : ∀ s → slot (cancel s) ≡ nothing
released (pending _) = refl
released (finished _ _) = refl
released expired = refl
```

## Reclaiming an interrupted attempt

A client can explicitly resume an interrupted search. If a worker already
owns the ticket, return progress. Otherwise the caller can take over the
work, including an unfinished index build. Cancelling every takeover at the
original response cutoff would restart the same build on every attempt.
The original submission time and the first publication time remain fixed.
This explicit takeover can wait for the result. The initial call has its
own response deadline. A takeover does not reset or excuse a missed deadline.

```agda
data Attempt : Set where
  reportProgress execute : Attempt

takeover : Bool → Attempt
takeover true = reportProgress
takeover false = execute

exclusive : ∀ occupied → takeover occupied ≡ execute → occupied ≡ false
exclusive false _ = refl
exclusive true ()
```

## Ownership across commit

Take the free lock before publishing a new ticket. Polling from the watcher
preserves the connected owner. Loss of that connection frees the lock, so
a later poll can acquire it without changing the ticket.

```agda
claim : Worker → Maybe Worker → Maybe Worker
claim w nothing = just w
claim _ (just w) = just w

disconnect : Worker → Maybe Worker → Maybe Worker
disconnect client (just client) = nothing
disconnect watcher (just watcher) = nothing
disconnect _ owner = owner

ownershipExclusive : ∀ w v → claim v (claim w nothing) ≡ just w
ownershipExclusive w v = refl

transferOwnership : ∀ w v → claim v (disconnect w (claim w nothing)) ≡ just v
transferOwnership client v = refl
transferOwnership watcher v = refl
```

## Reject malformed requests before reserving capacity

A page size of zero cannot produce a valid search. Saving such a request
would make the watcher retry it forever. Four invalid requests would then
block every valid caller. After decoding the schema, check the page size
before touching the ticket table. A missing size defaults to ten. The
admissible integers are one through one thousand, inclusive. The decoder
rejects negative integers before this natural-number check. Structural
lookups have no page-size argument.

```agda
open import Data.Nat using (zero; suc; _≤?_; _<_)
open import Relation.Nullary using (yes; no)

checked : ℕ → P.Query → Maybe Slot → Bool → Maybe (Notice × Maybe Ticket)
checked zero _ _ _ = nothing
checked (suc n) q i ok with n ≤? 999
... | yes _ = just (transaction q i ok)
... | no _ = nothing

bounded : ∀ n q i ok result → checked n q i ok ≡ just result →
  (0 < n) × (n < 1001) × (result ≡ transaction q i ok)
bounded zero _ _ _ _ ()
bounded (suc n) q i ok result with n ≤? 999
... | no _ = λ ()
... | yes le = λ { refl → Data.Nat.s≤s Data.Nat.z≤n ,
  Data.Nat.s≤s (Data.Nat.s≤s le) , refl }
```

## Installing the reservation in the scheduler

The commit must change both lookup directions together. A client looks up
an operation ID, while the worker scans the positions. A row reachable by
only one route would strand a search or allow two workers to charge the
same position. For example, while position two is free, another position
may still be serving a previous request. Inserting into position two must
leave every other entry in both indexes intact. A pair of independent
updates with a crash between them would violate this property.

Build the table used by the scheduler from the old table and two absence
checks. The new reservation contains the original request and its arrival
clock. Only the admission tick is new. Each lookup uses one equality test.
The proofs use the old reverse lookup to rule out an old row occupying
the new slot, and the old forward lookup to rule out a reused ID.

```agda
import Muninn.SearchStore as Store
import Muninn.CatalogInputs as I
import Muninn.Types as T
import Data.String
import Data.Fin
import Data.Empty
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; _≢_)
open import Data.Maybe.Properties using (just-injective)

sameId : ∀ (a b : I.OperationId) → Dec (a ≡ b)
sameId a b with T.UUID.value (I.OperationId.value a) Data.String.≟
                T.UUID.value (I.OperationId.value b)
... | yes eq = yes (cong (λ s → record { value = record { value = s } }) eq)
... | no bad = no (λ eq → bad (cong (λ i → T.UUID.value (I.OperationId.value i)) eq))

module Install (e : P.Reference) where
  module DB = Store.Store e
  open DB using (Reservation; Row; Table; row)
  open Reservation using (id)
  open Row
  open Table

  module Insert (before : Table) (r : Reservation)
    (fresh : byId before (id r) ≡ nothing)
    (free : atSlot before (Reservation.slot r) ≡ nothing) where
    entry = row r Store.preparing

    lookupId : I.OperationId → Maybe Row
    lookupId i with sameId i (id r)
    ... | yes _ = just entry
    ... | no _ = byId before i

    lookupSlot : ℕ → Maybe Row
    lookupSlot n with n Data.Nat.≟ Reservation.slot r
    ... | yes _ = just entry
    ... | no _ = atSlot before n

    savedId : lookupId (id r) ≡ just entry
    savedId with sameId (id r) (id r)
    ... | yes _ = refl
    ... | no bad = Data.Empty.⊥-elim (bad refl)

    savedSlot : lookupSlot (Reservation.slot r) ≡ just entry
    savedSlot with Reservation.slot r Data.Nat.≟ Reservation.slot r
    ... | yes _ = refl
    ... | no bad = Data.Empty.⊥-elim (bad refl)

    otherId : ∀ i → i ≢ id r → lookupId i ≡ byId before i
    otherId i apart with sameId i (id r)
    ... | yes eq = Data.Empty.⊥-elim (apart eq)
    ... | no _ = refl

    otherSlot : ∀ n → n ≢ Reservation.slot r → lookupSlot n ≡ atSlot before n
    otherSlot n apart with n Data.Nat.≟ Reservation.slot r
    ... | yes eq = Data.Empty.⊥-elim (apart eq)
    ... | no _ = refl

    distinct : ∀ {A : Set} {x y : A} {z : Row} (f : A → Maybe Row) →
      f x ≡ just z → f y ≡ nothing → x ≢ y
    distinct f found empty refl with trans (sym found) empty
    ... | ()

    key : ∀ i x → lookupId i ≡ just x → id (original x) ≡ i
    key i x eq with sameId i (id r)
    ... | yes same rewrite sym (just-injective eq) = sym same
    ... | no _ = keyed before i x eq

    forward : ∀ i x → lookupId i ≡ just x → lookupSlot (Reservation.slot (original x)) ≡ just x
    forward i x eq with sameId i (id r)
    ... | yes _ rewrite sym (just-injective eq) = savedSlot
    ... | no _ = trans (otherSlot _ (distinct (atSlot before) old free)) old
      where old = indexed before i x eq

    backward : ∀ n x → lookupSlot n ≡ just x →
      (Reservation.slot (original x) ≡ n) × (lookupId (id (original x)) ≡ just x)
    backward n x eq with n Data.Nat.≟ Reservation.slot r
    ... | yes same rewrite sym (just-injective eq) = sym same , savedId
    ... | no _ = Data.Product.proj₁ prior ,
      trans (otherId _ (distinct (byId before) old fresh)) old
      where
      prior = Table.reverse before n x eq
      old = Data.Product.proj₂ prior

    after : Table
    after = record
      { byId = lookupId ; atSlot = lookupSlot ; keyed = key
      ; indexed = forward ; reverse = backward }
```

## From acknowledgment to a runnable row

The gate and the scheduler must use the same capacity. The bound on the
client's position supplies the scheduler's bound directly. For every
accepted request the two absence checks are made against the table locked
during admission. Under these checks the following construction produces a
table and both lookup proofs. It needs no hypothesis that a scheduler has
already seen the ticket.

```agda
import Data.Fin.Properties
open import Relation.Binary.PropositionalEquality using (subst)

module Admission (e : P.Reference)
  (capacity : P.Gate.Pool.slots B.pool ≡ P.Gate.Pool.slots (P.Reference.pool e)) where
  module DB = Store.Store e
  open DB.Table

  reserve : ℕ → P.Query → Slot → DB.Reservation
  reserve t q i = DB.reserve t q (Data.Fin.toℕ i)
    (subst (Data.Fin.toℕ i <_) capacity (Data.Fin.Properties.toℕ<n i))

  runnable : ∀ before t q free committed i →
    Data.Product.proj₁ (transaction q free committed) ≡ accepted i →
    byId before (P.Query.ticket q) ≡ nothing →
    atSlot before (Data.Fin.toℕ i) ≡ nothing →
    Σ DB.Table λ after →
      (committed ≡ true) ×
      (byId after (P.Query.ticket q) ≡ just (DB.row (reserve t q i) Store.preparing)) ×
      (atSlot after (Data.Fin.toℕ i) ≡ just (DB.row (reserve t q i) Store.preparing))
  runnable before t q free committed i ack fresh vacant =
    insertion.after , Data.Product.proj₁ (receipt q free committed i ack) ,
    insertion.savedId , insertion.savedSlot
    where module insertion = Install.Insert e before (reserve t q i) fresh vacant
```
