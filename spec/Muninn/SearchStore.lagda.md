# Restarting a search from the committed queue

A process can disappear after telling a client that indexing is in
progress. The next process has no access to its memory. Saving only a
query string would lose the checkout, operation ID, admission time and
position in the queue. Repeating admission would charge a different
deadline and might reject a request which already owns a slot.

Keep one immutable reservation and a separate processing phase. The
query carries the resolved checkout and family, the original tool input
and the ticket. The clock origin is the submission tick for the first
response. After an indexing response there is no running second timer
until publication. Save that first publication tick once. Later snapshots
cannot postpone the second deadline.

For example, if a search arrived at charged time 100 and a process
crashes at 350, restarting at 400 leaves 300 ms charged. A verified
external outage between those observations contributes zero additional
charged time. Neither the worker nor a recovery caller supplies an
elapsed-time estimate.

```agda
{-# OPTIONS --safe #-}
module Muninn.SearchStore where

import Data.Maybe.Properties
import Data.Empty
import Data.String
import Data.List
import Muninn.Purpose as P
import Muninn.OwnedState as O
import Muninn.CatalogInputs as I
import Muninn.SearchRemoval as R
import Muninn.SearchScheduler as Scheduler
import Muninn.Dispatcher as D
import Muninn.SearchClock as Clock
import Muninn.ReceiptLedger as L
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _∸_; _+_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; ≤-trans; ≤-refl; m≤n⇒m≤1+n; ∸-monoˡ-≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; false; true)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)

data Phase : Set where
  preparing sendInitial awaitingPublication : Phase
  resuming sendFinal : ℕ → Phase

publish : ℕ → Phase → Phase
publish u awaitingPublication = resuming u
publish _ p = p

fixedOrigin : ∀ t u → publish u (resuming t) ≡ resuming t
fixedOrigin t u = refl

module Store (e : P.Reference) where
  open P.Reference e
  module Wheel = Scheduler.Schedule e
  module Count = Clock.Count monitor

  record Reservation : Set where
    constructor reserve
    field
      admission : ℕ
      query : P.Query
      slot : ℕ
      valid : slot < P.Gate.Pool.slots pool
    id = P.Query.ticket query
    checkout = P.Query.selected query
    family = R.familyOf query
  open Reservation

  record Row : Set where
    constructor row
    field
      original : Reservation
      phase : Phase
  open Row

  origin : Row → Maybe ℕ
  origin (row r awaitingPublication) = nothing
  origin (row r (resuming k)) = just k
  origin (row r (sendFinal k)) = just k
  origin (row r _) = just (P.Query.submitted (query r))

  charged : ℕ → Row → Maybe ℕ
  charged u r with origin r
  ... | nothing = nothing
  ... | just t = just (activeTime u ∸ activeTime t)

  saveTimeCounts : ∀ t r → charged t (row r preparing) ≡
    just (activeTime t ∸ activeTime (P.Query.submitted (query r)))
  saveTimeCounts t r = refl

  firstStillCharged : ∀ t r → charged t (row r sendInitial) ≡ charged t (row r preparing)
  firstStillCharged t r = refl

  resumeStillCharged : ∀ t r k → charged t (row r (sendFinal k)) ≡
    just (activeTime t ∸ activeTime k)
  resumeStillCharged t r k = refl

  neverReset : ∀ t u v → u ≤ v →
    activeTime u ∸ activeTime t ≤ activeTime v ∸ activeTime t
  neverReset t u v later = ∸-monoˡ-≤ (activeTime t) (Count.monotone later)

  paused : ∀ u r → available u ≡ false → charged (suc u) r ≡ charged u r
  paused u r down with origin r
  ... | nothing = refl
  ... | just t rewrite Count.paused u down = refl

  data Change : ℕ → Phase → Phase → Set where
    keep : ∀ {t p} → Change t p p
    prepared : ∀ {t} → Change t preparing sendInitial
    indexing : ∀ {t} → Change t sendInitial awaitingPublication
    published : ∀ {t} → Change t awaitingPublication (publish t awaitingPublication)
    finished : ∀ {t k} → Change t (resuming k) (sendFinal k)

  data Commit : ℕ → Bool → Row → Maybe Row → Set where
    remove : ∀ {t r} → Commit t true r nothing
    progress : ∀ {t r p q} → Change t p q → Commit t false (row r p) (just (row r q))
    answered : ∀ {t r} → Commit t false (row r sendInitial) nothing
    resumed : ∀ {t r k} → Commit t false (row r (sendFinal k)) nothing

  wins : ∀ {t r after} → Commit t true r after → after ≡ nothing
  wins remove = refl

  preserves : ∀ {t gone before after} → Commit t gone before (just after) →
    original after ≡ original before
  preserves (progress _) = refl
```

## What the database supplies

Use one typed table with a ticket lookup and a slot lookup. The two
directions of the index law forbid a hidden ticket, two owners of one
slot and a runnable request with no admission. A provisional reservation is invisible until its ticket commits.
The first visible state and every surviving state need a committed row. The row must
belong to the registration matching the query. A reference to an
unrelated family or a log message is insufficient.

The storage boundary is the meaning of the rows. A restart reads only
the committed world. The same world must recover the same reservation
and phase even when the process, connection and current time change.
This leaves the encoding of the payload to the storage adapter.

```agda
  record Table : Set where
    field
      byId : I.OperationId → Maybe Row
      atSlot : ℕ → Maybe Row
      keyed : ∀ i r → byId i ≡ just r → id (original r) ≡ i
      indexed : ∀ i r → byId i ≡ just r → atSlot (slot (original r)) ≡ just r
      reverse : ∀ n r → atSlot n ≡ just r →
        (slot (original r) ≡ n) × (byId (id (original r)) ≡ just r)
  open Table

  unique : ∀ db i j r s → byId db i ≡ just r → byId db j ≡ just s →
    slot (original r) ≡ slot (original s) → i ≡ j
  unique db i j r s first second same
    with Data.Maybe.Properties.just-injective
      (trans (sym (indexed db i r first)) (trans (cong (atSlot db) same) (indexed db j s second)))
  ... | refl = trans (sym (keyed db i r first)) (keyed db j r second)

  record Backed (w : O.World) (key : ℕ) (r : Row) : Set where
    field
      registration owner : ℕ
      info : O.RegistrationInfo
      registered : O.DB.lookup registration w ≡
        just (O.recordOf (O.family owner) (O.registration info))
      belongs : O.RegistrationInfo.identity info ≡ just (family (original r))
      active : O.RegistrationInfo.retired info ≡ false
      refs : Data.List.List ℕ
      payload : Data.String.String
      stored : O.DB.lookup key w ≡
        just (O.recordOf (O.family owner) (O.continuation refs payload))

  record Adapter : Set where
    field
      load : O.World → Table
      meaning : ℕ → Data.List.List ℕ → Data.String.String → Maybe Row
      address : I.OperationId → ℕ
      other : ℕ → O.World → D.Action

  recover : Adapter → O.World → I.OperationId → Maybe Row
  recover db w = byId (Adapter.load db w)

  decode : Adapter → Maybe O.Record → Maybe Row
  decode db (just (O.recordOf (O.family owner) (O.continuation refs payload))) =
    Adapter.meaning db owner refs payload
  decode _ _ = nothing

  Matches : Adapter → O.World → I.OperationId → Set
  Matches db w i = recover db w i ≡ decode db (O.DB.lookup (Adapter.address db i) w)

  -- Unrelated writes can change the rest of the database during recovery.
  restart : ∀ db w v i → Matches db w i → Matches db v i →
    O.DB.lookup (Adapter.address db i) w ≡ O.DB.lookup (Adapter.address db i) v →
    recover db w i ≡ recover db v i
  restart db w v i before after kept = trans before (trans (cong (decode db) kept) (sym after))

  deleted : ∀ db w i → Matches db w i → O.DB.lookup (Adapter.address db i) w ≡ nothing →
    recover db w i ≡ nothing
  deleted db w i match absent = trans match (cong (decode db) absent)

  saved : Maybe Row → Maybe (ℕ × P.Query)
  saved nothing = nothing
  saved (just (row r _)) = just (admission r , query r)

  runnable : Maybe Row → Maybe (ℕ × P.Query)
  runnable (just (row r sendInitial)) = just (admission r , query r)
  runnable (just (row r (sendFinal _))) = just (admission r , query r)
  runnable _ = nothing

  number : Maybe Row → ℕ
  number nothing = zero
  number (just r) = slot (original r)

  bound : ∀ r → number r < P.Gate.Pool.slots pool
  bound nothing = P.Gate.Pool.nonempty pool
  bound (just r) = valid (original r)

  module Use (db : Adapter) where
    open Adapter db
    lookup : ℕ → O.World → I.OperationId → Maybe Row
    lookup t w = byId (load w)

    board : Wheel.Board
    board = record
      { position = λ t w q → number (lookup t w (P.Query.ticket q))
      ; assigned = λ t w q → bound (lookup t w (P.Query.ticket q))
      ; ready = λ t w n → runnable (atSlot (load w) n)
      ; other = other }

    presentAt : Maybe Row → Bool
    presentAt nothing = false
    presentAt (just _) = true

    observe : ((ℕ → O.World) → P.Trace) →
      (ℕ → O.World) → P.Trace
    observe external path = record (external path)
      { committed = λ t q → presentAt (lookup t (path t) (P.Query.ticket q))
      ; held = λ t i → saved (lookup t (path t) i) }
```

## Prove retention from single commits

A rule asking each future observer to remember an old ticket would
assume the recovery guarantee. Check one admission and one commit at a
time instead. A commit can end an outstanding reservation only if the
release calculation says it is over. On recovery an existing ticket is
read from the committed table before new admissions. A fresh admission
cannot overwrite it. A removed ticket cannot reappear as a fresh one.

The induction below follows the original reservation through an arbitrary
number of interrupted and completed steps. Its slot is part of the
induction result. Keeping just the query while changing its slot could
otherwise make it miss every dispatch turn.

```agda
    module History (path : ℕ → O.World) (h : P.Trace) where
      open P.Trace h
      current : ℕ → I.OperationId → Maybe Row
      current u = lookup u (path u)

      data Start (t : ℕ) (q : P.Query) : Maybe Row → Set where
        start : ∀ n valid → Start t q (just (row (reserve t q n valid) preparing))
        immediate : ∀ n valid → Start t q (just (row (reserve t q n valid) sendInitial))

      -- A phase is evidence about the actual initial response and index.
      -- Publication time must be the first visible revision after indexing.
      Waiting : Reservation → ℕ → Set
      Waiting r u = Σ P.Reply λ a → P.Responded h (admission r) (query r) a ×
        (P.Reply.delivery a ≡ P.indexing (id r)) × (P.Reply.returned a ≤ u)

      Awake : Reservation → ℕ → ℕ → Set
      Awake r u k = (k ≤ u) × Waiting r k ×
        (Σ ℕ λ v → P.View.published (view k (checkout r)) ≡ just v) ×
        (∀ j → j < k → Waiting r j → P.View.published (view j (checkout r)) ≡ nothing)

      validPhase : ℕ → Row → Set
      validPhase u (row r preparing) = ∀ a → P.Responded h (admission r) (query r) a → u < P.Reply.returned a
      validPhase u (row r sendInitial) = ∀ a → P.Responded h (admission r) (query r) a → u ≤ P.Reply.returned a
      validPhase u (row r awaitingPublication) = Waiting r u
      validPhase u (row r (resuming k)) = Awake r u k
      validPhase u (row r (sendFinal k)) = Awake r u k

      record Step (u : ℕ) : Set where
        field
          birth : ∀ q → P.arrives e h u q → Start u q (current u (P.Query.ticket q))
          exact : ∀ i → Matches db (path u) i
          originOf : ∀ i r → current u i ≡ just r →
            (admission (original r) ≤ u) ×
            P.arrives e h (admission (original r)) (query (original r)) ×
            (P.released h u (admission (original r)) (query (original r)) ≡ false) ×
            validPhase u r
          backing : ∀ i r → recover db (path u) i ≡ just r →
            Backed (path u) (address i) r
          distinct : ∀ i j r s → recover db (path u) i ≡ just r →
            recover db (path u) j ≡ just s → address i ≡ address j → i ≡ j
          erased : ∀ i → expired u i ≡ true → O.DB.lookup (address i) (path u) ≡ nothing
          update : ∀ i r → current u i ≡ just r →
            Commit u (expired (suc u) i) r (recover db (path (suc u)) i)
          terminal : ∀ i r → current u i ≡ just r →
            recover db (path (suc u)) i ≡ nothing →
            P.released h (suc u) (admission (original r)) (query (original r)) ≡ true

      module Across (steps : ∀ u → Step u) where
        invalid : ∀ u i → expired u i ≡ true → current u i ≡ nothing
        invalid u i gone = deleted db (path u) i (Step.exact (steps u) i) (Step.erased (steps u) i gone)

        stable : ∀ u v i → O.DB.lookup (address i) (path u) ≡ O.DB.lookup (address i) (path v) →
          current u i ≡ current v i
        stable u v i = restart db (path u) (path v) i (Step.exact (steps u) i) (Step.exact (steps v) i)

        noTicket : ∀ u i → O.DB.lookup (address i) (path u) ≡ nothing →
          current u i ≡ nothing
        noTicket u i = deleted db (path u) i (Step.exact (steps u) i)

        record Present (t : ℕ) (q : P.Query) (u : ℕ) : Set where
          constructor present
          field
            entry : Row
            found : current u (P.Query.ticket q) ≡ just entry
            atTime : admission (original entry) ≡ t
            same : query (original entry) ≡ q
            fixed : slot (original entry) ≡ number (current t (P.Query.ticket q))

        begin : ∀ t q → P.arrives e h t q → Present t q t
        begin t q issued with current t (P.Query.ticket q) in eq | Step.birth (steps t) q issued
        ... | _ | start n valid = present _ eq refl refl (sym (cong number eq))
        ... | _ | immediate n valid = present _ eq refl refl (sym (cong number eq))

        durable : ∀ t q u → Present t q u → Σ Row λ r →
          Backed (path u) (address (P.Query.ticket q)) r ×
          (admission (original r) ≡ t) × (query (original r) ≡ q) ×
          (slot (original r) ≡ number (current t (P.Query.ticket q)))
        durable t q u (present r found atTime same fixed) =
          r , Step.backing (steps u) _ r found , atTime , same , fixed

        carry : ∀ t q u → Present t q u →
          P.released h (suc u) t q ≡ false → Present t q (suc u)
        carry t q u (present r found atTime same fixed) pending
          with recover db (path (suc u)) (P.Query.ticket q) in stored
             | Step.update (steps u) (P.Query.ticket q) r found
        ... | nothing | _ = ⊥-elim (impossible ended)
          where
          impossible : true ≡ false → Data.Empty.⊥
          impossible ()
          ended : true ≡ false
          ended = trans (sym (Step.terminal (steps u) _ r found stored))
            (trans (cong (λ a → P.released h (suc u) a (query (original r))) atTime)
              (trans (cong (P.released h (suc u) t) same) pending))
        ... | just s | change = present s stored
          (trans (cong admission (preserves change)) atTime)
          (trans (cong query (preserves change)) same)
          (trans (cong slot (preserves change)) fixed)

        holds : ∀ t q u → P.arrives e h t q → t ≤′ u →
          (∀ v → v ≤ u → P.released h v t q ≡ false) → Present t q u
        holds t q .t issued ≤′-refl live = begin t q issued
        holds t q (suc u) issued (≤′-step earlier) live = carry t q u
          (holds t q u issued earlier (λ v le → live v (m≤n⇒m≤1+n le)))
          (live (suc u) ≤-refl)

        remembered : ∀ t q u → P.arrives e h t q → t ≤ u →
          (∀ v → v ≤ u → P.released h v t q ≡ false) →
          saved (current u (P.Query.ticket q)) ≡ just (t , q)
        remembered t q u issued later live with holds t q u issued (≤⇒≤′ later) live
        ... | present (row r p) found atTime same fixed rewrite found | atTime | same = refl
```

## No early release from a future reply

Delivery logs cover the whole run. A later answer in a log must never
free the slot at an earlier tick. The distinction matters for indexing
responses because only the final result ends that reservation.

```agda
open import Data.Nat using (_<?_)
open import Data.Nat.Properties using (≤⇒≯)
open import Relation.Nullary using (does)
open P.Trace
open P.Reply
open P.Query

future : ∀ v u r → v ≤ u → u < returned r → does (returned r <? v) ≡ false
future v u r earlier later with returned r <? v in test
... | no _ = cong does test
... | yes sent = ⊥-elim (≤⇒≯ (≤-trans earlier (Data.Nat.Properties.<⇒≤ later)) sent)

unfinished : ∀ v u result → v ≤ u →
  (∀ r → result ≡ just r → u < returned r) → P.finalBefore v result ≡ false
unfinished v u nothing earlier later = refl
unfinished v u (just r) earlier later with delivery r
... | P.results = future v u r earlier (later r refl)
... | P.indexing _ = refl

pending : ∀ h t q u v → committed h t q ≡ true → v ≤ u → expired h v (ticket q) ≡ false →
  (∀ r → P.Responded h t q r → u < returned r) →
  (∀ r → completed h (ticket q) ≡ just r → u < returned r) →
  P.released h v t q ≡ false
pending h t q u v recorded earlier live waiting final rewrite live | recorded with answer h t q
... | nothing = refl
... | just r with delivery r
...   | P.results = future v u r earlier (waiting r refl)
...   | P.indexing _ = unfinished v u (completed h (ticket q)) earlier final

continuing : ∀ h t q a u v → committed h t q ≡ true → v ≤ u → expired h v (ticket q) ≡ false →
  P.Responded h t q a → delivery a ≡ P.indexing (ticket q) →
  (∀ r → completed h (ticket q) ≡ just r → u < returned r) →
  P.released h v t q ≡ false
continuing h t q a u v recorded earlier live received waiting final
  rewrite live | recorded | received | waiting = unfinished v u (completed h (ticket q)) earlier final
```
