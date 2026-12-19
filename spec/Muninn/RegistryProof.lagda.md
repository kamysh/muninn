# Constructing a registry certificate from transition proofs

Checking one completed script says nothing about an interrupted sibling
or a worker that stops scheduling. Work from the initial database and a
preservation argument for each constructor of the transition relation.
The induction includes idle ticks and all permitted interruption points.
The reference scan, reservations and comparison pages are computed before
the argument starts. Changing the reference to fit a run is impossible.

The driver is the [rotating scheduler](SearchScheduler.lagda.md).
Its board and the continuation observer both read the
[typed reservation table](SearchStore.lagda.md) at the current world.
The proof derives retention from admission and single-step commits.
The admission world fixes the
slot number, even when a later publication wakes a continuation. A
pending request must be ready throughout its last sweep and the actual
search action must produce its packet. Earlier completion also suffices.
On the tick where
the processing allowance ends it must have an encoded packet, unless the
registration has ended. The same argument applies to the second deadline
after publication. For example, a request that waits through a host outage
returns to the same queue position with its earlier elapsed time charged.
The monitor provides the existence of another live tick. It does not say
that a worker handled anything.

```agda
{-# OPTIONS --safe #-}
module Muninn.RegistryProof where

import Muninn.Purpose as P
import Muninn.Service as S
import Muninn.Dispatcher as D
import Muninn.ReferenceSearch as R
import Muninn.ReleaseBudget as B
import Muninn.SearchScheduler as Scheduler
import Muninn.SearchStore as Store
import Muninn.AdmissionProof as Admission
import Muninn.SearchClock as Clock
open import Data.Nat.Properties using (≤-pred; m≤n⇒m≤1+n)
import Muninn.SearchRemoval as Removal
open import Data.Bool using (true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _*_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; <-irrefl; ≤-trans)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.List using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)

import Muninn.SourceInventory as I

module Derive (sources : I.Sources) (e : P.Reference) (l : P.Limits)
              readView (external : (ℕ → D.World) → P.Trace) (registry : D.Registry) (initialWorld : D.World)
              (adapter : Store.Store.Adapter e)
              (firstRoom : ∀ temp → Scheduler.Schedule.allowance e ≤ P.deadline l temp)
              (nextRoom : Scheduler.Schedule.allowance e ≤ P.Limits.concurrent l) where
  module Wheel = Scheduler.Schedule e
  module DB = Store.Store e
  module Saved = DB.Use adapter
  open Saved using (board)
  observe = Saved.observe external
  module Driver = Wheel.Drive board
  open Wheel.Board board using (position; assigned) renaming (ready to slotAt)
  system : D.System
  system = record { registry = registry ; initial = initialWorld ; driver = Driver.driver }
  module M = D.Machine sources e readView observe system
  open P.Reference e
  open P.Limits l
  open P.Query
  open P.Reply

  module Run (path : M.History) where
    h = M.trace path
    module Metric = Admission.Check e h l
    module Ledger = Saved.History path h
    open P.Trace h
    open P.View

    slot : ℕ → P.Query → ℕ
    slot a q = position a (path a) q

    -- At every live tick of the final sweep, a request has either
    -- replied already or occupies its original slot with a ready answer.
    Prepared : ℕ → ℕ → P.Query → ℕ → ℕ → Set → Set
    Prepared u a q t d Done = t ≤ u → expired u (ticket q) ≡ false →
      available u ≡ true → Wheel.opening t d ≤ activeTime u →
      activeTime u ≤ activeTime t + d →
      Done ⊎ ((slotAt u (path u) (slot a q) ≡ just (a , q)) ×
              (M.action path u ≡ D.search a q → Done))

    finish : ∀ a q t d {Done} → Wheel.allowance ≤ d →
      (∀ u → Prepared u a q t d Done) → P.LiveThrough e h t q d → Done
    finish a q t d room work live with Wheel.sweep t d (slot a q) room
      (≤-trans (m≤n⇒m≤1+n ≤-refl) (assigned a (path a) q))
    ... | u , later , openNow , due , up , turn
      with work u later (live u later due) up openNow due
    ...   | inj₁ done = done
    ...   | inj₂ (entry , send) = send
      (Driver.dispatch u (path u) _ a q (assigned a (path a) q) turn entry)

    First : ℕ → P.Query → Set
    First t q = Σ (S.Packet l e h t q) λ p →
      answer t q ≡ just (S.Packet.encode p)

    Next : ℕ → P.Query → ℕ → Set
    Next start q u = Σ (S.Packet l e h start q) λ p →
      (completed (ticket q) ≡ just (S.Packet.encode p)) ×
      (activeTime (S.Packet.end p) ≤ activeTime u + concurrent) ×
      Σ ℕ λ w → published (view (S.Packet.read p) (selected q)) ≡ just w

    -- A tick's database projection carries an observation for every
    -- artifact, including those for which no stored row was found.
    record Snapshot (u : ℕ) : Set where
      field
        writes : ∀ c → S.Move (view u c) (P.mayChange e h u c) (failedPublication u c)
          (enabled (suc u) c) (view (suc u) c)
        source : ∀ c → Σ ℕ λ a → (a ≤ u) ×
          (∀ v → published (view u c) ≡ just v → revision a c ≡ v)
        cells : ∀ c v → published (view u c) ≡ just v → ∀ i →
          S.Cell (obstacle u c i) (needed c v i) (item (view u c) i)
        charged : ∀ c i → S.Order (item (view u c) i) (changedInput u c i) (work u c i)
        peak : S.Budget (peakBytes u) (P.footprint l (demand u))
        reportAt : ∀ c r → status u c ≡ just r →
          Σ (Dec (P.Healthy e h u c)) λ test → S.describe e h u c test ≡ r
        audits : ∀ a c → a + S.interval ≡ u →
          Σ ℕ λ k → (a ≤ k) × (k ≤ u) × (P.Running e c k → audit k c ≡ true)
        publish : ∀ a c → audit a c ≡ true → a + build ≤ u →
          P.Stable e c a u → published (view u c) ≡ just (revision a c)
        repairItem : ∀ a c i → audit a c ≡ true → a + build + repair ≤ u →
          P.Stable e c a u → needed c (revision a c) i ≡ true →
          P.During a u (λ x → obstacle x c i ≡ nothing) → item (view u c) i ≡ P.ready

    record Queue (u : ℕ) : Set where
      field
        admitted : P.Admission e h u
        intakeAt : intake u ≡ P.decisions e h u
        ledger : Ledger.Step u
        initial : ∀ t q → P.arrives e h t q →
          Prepared u t q t (P.deadline l (temperature t q)) (First t q)
        continuation : ∀ t q a k v → P.arrives e h t q → P.Responded h t q a →
          delivery a ≡ P.indexing (ticket q) → returned a ≤ k →
          published (view k (selected q)) ≡ just v →
          Prepared u t q k concurrent (Next (returned a) q k)
```

## A missed deadline does not cancel a search

The processing obligation starts with a durable reservation. At that
point the driver must finish even if the database was slow. The release
check uses the earlier submission clock. A worker completing a warm call
100 ms after a 2,100 ms save has done the required work. The 2,200 ms
total still fails the two-second target. The late-commit theorem produces
both the actual script output and the failed check without assuming a
passing sample. Removal during processing still takes precedence.

## Receipts must match the selected action

Check both directions at the actual delivery tick. A log without a script
completion and an unrecorded completion are different failures. The
action equality below names the original query, so a maintenance action
cannot be used to certify delivery. The reverse check handles the
initial and resumed result separately.

```agda
    record Delivery (u : ℕ) : Set₁ where
      field
        initial : ∀ t q a → returned a ≡ u → P.Responded h t q a →
          (expired u (ticket q) ≡ false) × First t q
        final : ∀ t q r → returned r ≡ u → P.arrives e h t q →
          completed (ticket q) ≡ just r →
          (expired u (ticket q) ≡ false) ×
          Σ P.Reply λ a → P.Responded h t q a × (delivery a ≡ P.indexing (ticket q)) ×
          Σ (S.Packet l e h (returned a) q) λ p →
            (S.Packet.encode p ≡ r) ×
            Σ ℕ λ w → published (view (S.Packet.read p) (selected q)) ≡ just w
        output : ∀ t q r → returned r ≡ u →
          (P.Responded h t q r ⊎ M.Resumed path t q r) →
          (available u ≡ true) × (M.action path u ≡ D.search t q) ×
          D.Output (D.reader (D.System.registry system) q) (input q)
            (path u) (path (suc u)) t q r
        log : ∀ t q r → returned r ≡ u → available u ≡ true →
          M.action path u ≡ D.search t q →
          D.Output (D.reader (D.System.registry system) q) (input q)
            (path u) (path (suc u)) t q r →
          P.arrives e h t q × (P.Responded h t q r ⊎ M.Resumed path t q r)

    record Tick (u : ℕ) : Set₁ where
      field
        storage : Snapshot u
        clients : Queue u
        dispatch : Delivery u

    module Assemble (ticks : ∀ t → Tick t) where
      db = λ t → Tick.storage (ticks t)
      queue = λ t → Tick.clients (ticks t)
      sends = λ t → Tick.dispatch (ticks t)

      module History = Ledger.Across (λ u → Queue.ledger (queue u))

      erased : ∀ u i → expired u i ≡ true → held u i ≡ nothing
      erased u i gone = cong DB.saved (History.invalid u i gone)

      earlier : ∀ v u i → v ≤ u → expired u i ≡ false → expired v i ≡ false
      earlier v u i le live with expired v i in statusAt
      ... | false = refl
      ... | true = ⊥-elim (contra (trans (sym (Removal.History.permanent e path v u i le statusAt)) live))
        where
        contra : true ≡ false → Data.Empty.⊥
        contra ()

      emitted : ∀ t q r → (P.Responded h t q r ⊎ M.Resumed path t q r) → M.Emits path t q r
      emitted t q r observed with Delivery.output (sends (returned r)) t q r refl observed
      ... | live , selectedAction , ran = live ,
        subst (λ action → D.Sent (D.System.registry system) t q r action
          (path (returned r)) (path (suc (returned r)))) (sym selectedAction) (D.searchReply ran)

      logged : ∀ t q r → M.Emits path t q r →
        P.arrives e h t q × (P.Responded h t q r ⊎ M.Resumed path t q r)
      logged t q r (live , sent) = invert _ refl sent
        where
        invert : ∀ a → M.action path (returned r) ≡ a →
          D.Sent (D.System.registry system) t q r a (path (returned r)) (path (suc (returned r))) →
          P.arrives e h t q × (P.Responded h t q r ⊎ M.Resumed path t q r)
        invert _ equality (D.searchReply output) =
          Delivery.log (sends (returned r)) t q r refl live equality output

      -- Progress has no hypothesis about the release score.
      complete : ∀ t q → P.arrives e h t q →
        P.LiveThrough e h t q (P.deadline l (temperature t q)) → First t q
      complete t q issued live = finish t q t _ (firstRoom (temperature t q))
        (λ u → Queue.initial (queue u) t q issued) live

      lateCommit : ∀ t q → P.arrives e h t q →
        P.LiveThrough e h t q (P.deadline l (temperature t q)) →
        Metric.limitAt t q < activeTime t →
        Σ P.Reply λ r → P.Responded h t q r × M.Emits path t q r × (Metric.passes t q ≡ false)
      lateCommit t q issued live late with complete t q issued live
      ... | p , received = S.Packet.encode p , received ,
        emitted t q _ (inj₁ received) , Metric.late t q _ received
          (≤-trans (S.Packet.accepted p) (S.Packet.sent p)) late

      serve : (∀ t q → P.arrives e h t q → Metric.passes t q ≡ true) →
        ∀ t q → P.arrives e h t q →
        (P.Due l e h t q ⊎ (Σ P.Reply λ r → P.Responded h t q r)) →
        Σ (S.Packet l e h t q) λ p → (answer t q ≡ just (S.Packet.encode p)) ×
          S.Budget (activeTime (S.Packet.end p)) (Metric.limitAt t q)
      serve score t q issued obligation with reported obligation
        where
        reported : P.Due l e h t q ⊎ (Σ P.Reply λ r → P.Responded h t q r) →
          Σ P.Reply λ r → P.Responded h t q r
        reported (inj₁ due) = Metric.sent t q due (score t q issued)
        reported (inj₂ observed) = observed
      ... | a , observed with proj₂ (Delivery.initial (sends (returned a)) t q a refl observed)
      ...   | p , received = p , received , record
        { reserved = Metric.limitAt t q
        ; charged = Metric.timed t q _ received (score t q issued)
        ; admitted = ≤-refl }

      resume : ∀ t q a → P.arrives e h t q → P.Responded h t q a →
        delivery a ≡ P.indexing (ticket q) → ∀ k v → returned a ≤ k →
        published (view k (selected q)) ≡ just v →
        P.LiveThrough e h k q concurrent → Next (returned a) q k
      resume t q a issued observed pending k v later ready live =
        finish t q k concurrent nextRoom (λ u →
          Queue.continuation (queue u) t q a k v issued observed pending later ready) live

      completion : ∀ t q a r → P.arrives e h t q → P.Responded h t q a →
        completed (ticket q) ≡ just r →
        (delivery a ≡ P.indexing (ticket q)) ×
        Σ (S.Packet l e h (returned a) q) λ p → S.Packet.encode p ≡ r ×
          Σ ℕ λ w → published (view (S.Packet.read p) (selected q)) ≡ just w
      completion t q a r issued observed done
        with Delivery.final (sends (returned r)) t q r refl issued done
      ... | live , other , original , packet with just-injective (trans (sym observed) original)
      ...   | refl = packet

      afterArrival : ∀ t q a → P.Responded h t q a → t ≤ returned a
      afterArrival t q a received with proj₂ (Delivery.initial (sends (returned a)) t q a refl received)
      ... | p , same = subst (t ≤_) (cong returned (just-injective (trans (sym same) received)))
        (≤-trans (S.Packet.accepted p) (S.Packet.sent p))

      afterInitial : ∀ t q a r → P.arrives e h t q → P.Responded h t q a →
        completed (ticket q) ≡ just r → returned a ≤ returned r
      afterInitial t q a r issued received delivered with completion t q a r issued received delivered
      ... | _ , p , refl , _ = ≤-trans (S.Packet.accepted p) (S.Packet.sent p)

      saved : ∀ t q → P.arrives e h t q → ∀ u → t ≤ u → expired u (ticket q) ≡ false →
        (∀ r → P.Responded h t q r → u < returned r) → held u (ticket q) ≡ just (t , q)
      saved t q issued u later live waiting = History.remembered t q u issued later
        (λ v le → Store.pending h t q u v (proj₂ issued) le (earlier v u _ le live) waiting final)
        where
        final : ∀ r → completed (ticket q) ≡ just r → u < returned r
        final r done with Delivery.final (sends (returned r)) t q r refl issued done
        ... | _ , a , received , _ = ≤-trans (waiting a received)
          (afterInitial t q a r issued received done)

      retained : ∀ t q a → P.arrives e h t q → P.Responded h t q a →
        delivery a ≡ P.indexing (ticket q) → ∀ u → returned a ≤ u → expired u (ticket q) ≡ false →
        (∀ r → completed (ticket q) ≡ just r → u < returned r) →
        held u (ticket q) ≡ just (t , q)
      retained t q a issued received waiting u later live final =
        History.remembered t q u issued (≤-trans (afterArrival t q a received) later)
          (λ v le → Store.continuing h t q a u v (proj₂ issued) le (earlier v u _ le live) received waiting final)

      schedule : S.Schedule l e h
      schedule = record
        { checkpoint = λ a c → Snapshot.audits (db (a + S.interval)) a c refl
        ; commit = λ a u c → Snapshot.publish (db u) a c
        ; finish = λ a u c i → Snapshot.repairItem (db u) a c i }

      store : S.Storage e h
      store = record
        { step = λ t → Snapshot.writes (db t)
        ; captured = λ t → Snapshot.source (db t)
        ; content = λ t → Snapshot.cells (db t) }

      meter : S.Meter l e h
      meter = record
        { orders = λ t → Snapshot.charged (db t)
        ; resident = λ t → Snapshot.peak (db t) }

      -- A slow delivery still owes isolation, ranking and an honest report.
      packetOf : ∀ t q a → P.Responded h t q a →
        Σ (S.Packet l e h t q) λ p → S.Packet.encode p ≡ a
      packetOf t q a reply with proj₂ (Delivery.initial (sends (returned a)) t q a refl reply)
      ... | p , same = p , just-injective (trans (sym same) reply)

      isolation : P.Isolation e h
      isolation t q a issued reply with packetOf t q a reply
      ... | p , refl = refl , S.Packet.visible p

      coverage : P.Indexing e h
      coverage t c v proof = S.cells {e} {t} {c} {v} {view t c}
        (Snapshot.cells (db t) c v proof)

      retrieval : P.Retrieval l e h
      retrieval t q a issued reply with packetOf t q a reply
      ... | p , refl = S.Packet.page p

      freshness : P.Freshness l e h
      freshness = record
        { observes = S.Progress.scans schedule
        ; publishes = S.Progress.publishes schedule }

      recovery : P.Recovery l e h
      recovery = S.Durable.recovery schedule store

      economy : P.Economy l e h
      economy = S.economy meter

      honest : P.Honest e h
      honest = record { search = answerTruth ; inspection = reportTruth }
        where
        answerTruth : ∀ t q r → P.arrives e h t q → P.Responded h t q r →
          P.Truth e h (readAt r) (selected q) (report r)
        answerTruth t q r issued observed with packetOf t q r observed
        ... | p , refl = S.accurate e h _ _ (S.Packet.check p)
        reportTruth : ∀ t c r → status t c ≡ just r → P.Truth e h t c r
        reportTruth t c r observed with Snapshot.reportAt (db t) c r observed
        ... | check , refl = S.accurate e h t c check
```

## From individual steps to every execution

Use an invariant supplied for the registered operations. It must hold at
initialization and survive each possible transition, including committed
prefixes. The initial and transition arguments must apply before deciding
whether the history has a successful ending. The proof below derives
the invariant for every prefix by induction. Actual measurements of a
benchmark are a separate input to the percentile calculation.

```agda
  record Induction : Set₂ where
    field
      Invariant : M.History → ℕ → Set₁
      start : ∀ path → path 0 ≡ D.System.initial system → Invariant path 0
      advance : ∀ path u → Invariant path u →
        D.Transition (D.System.registry system) (available u)
          (M.action path u) (path u) (path (suc u)) →
        Run.Tick path u × Invariant path (suc u)

  module Prefix (proof : Induction) (path : M.History) (raw : M.Raw path) where
    open Induction proof

    holds : ∀ u → Invariant path u
    holds zero = start path (proj₁ raw)
    holds (suc u) = proj₂ (advance path u (holds u) (proj₂ raw u))

    allTicks : ∀ u → Run.Tick path u
    allTicks u = proj₁ (advance path u (holds u) (proj₂ raw u))

    module A = Run.Assemble path allTicks
    h = M.trace path

    module Time = Clock.Count monitor

    lateRejects : ∀ t q → P.arrives e h t q →
      P.LiveThrough e h t q (P.deadline l (temperature t q)) →
      Run.Metric.limitAt path t q < activeTime t → M.Certified l → Data.Empty.⊥
    lateRejects t q issued live late cert =
      Data.Nat.Properties.≤⇒≯ (Run.Metric.bound path t q
        (P.Purpose.m7 (M.everyExecution cert path raw)) issued due) late
      where
      due : P.Due l e h t q
      due u _ within with Data.Nat.Properties.≤-total u t
      ... | inj₁ le = A.earlier u t (ticket q) le
        (live t ≤-refl (Data.Nat.Properties.m≤m+n _ _))
      ... | inj₂ le = ⊥-elim (Data.Nat.Properties.≤⇒≯ (≤-trans (Time.monotone le) within) late)

    record Sample : Set where
      field
        deadlines : ∀ t q → P.arrives e h t q → Run.Metric.passes path t q ≡ true
        warm : ∀ k t q → (t , q) ∈ P.cohortRows e h k →
          (temperature t q ≡ P.reused) × P.Healthy e h t (selected q)
        middle : ∀ k → S.Budget (50 * P.Latency.measured l e h (P.cohortRows e h k)) (100 * P.onTime e h median (P.cohortRows e h k))
        tail : ∀ k → S.Budget (95 * P.Latency.measured l e h (P.cohortRows e h k)) (100 * P.onTime e h p95 (P.cohortRows e h k))

    clients : Sample → S.Readers l e h
    clients measured = record
      { admission = λ u → Run.Queue.admitted (A.queue u)
      ; receipts = λ u → Run.Queue.intakeAt (A.queue u)
      ; irreversible = Removal.History.permanent e path
      ; cleared = A.erased
      ; firstLive = λ t q a _ received → proj₁ (Run.Delivery.initial (A.sends (returned a)) t q a refl received)
      ; lastLive = λ t q r issued done → proj₁ (Run.Delivery.final (A.sends (returned r)) t q r refl issued done)
      ; retainInitial = A.saved
      ; serve = A.serve (Sample.deadlines measured)
      ; completedPacket = A.completion
      ; retainQuery = A.retained
      ; continued = A.resume
      ; inspect = λ u → Run.Snapshot.reportAt (A.db u)
      ; warmInput = λ k t q member → P.cohortAdmitted e h k t q
          (Run.Queue.admitted (A.queue t)) member , Sample.warm measured k t q member
      ; middle = Sample.middle measured
      ; tail = Sample.tail measured }

    account : Sample → S.Execution l e h
    account measured = record
      { worker = A.schedule ; durable = A.store ; charges = A.meter ; clients = clients measured }

  construct : I.Binding sources e → (proof : Induction) →
    (∀ path raw → Prefix.Sample proof path raw) → M.Certified l
  construct inputs proof samples = record
    { inventory = inputs
    ; original = λ path raw t q r received → Prefix.A.emitted proof path raw t q r (inj₁ received)
    ; resumed = λ path raw t q r received → Prefix.A.emitted proof path raw t q r (inj₂ received)
    ; recorded = λ path raw → Prefix.A.logged proof path raw
    ; account = λ path raw → Prefix.account proof path raw (samples path raw) }
```

## Apply the construction to the local release workload

The lower-level proof must cover every transition of the particular
system being evaluated. The caller cannot supply a different inventory or
a different clock. In particular the certificate below is a conclusion,
not an input to the construction. A concrete program still owes the
initialization and preservation proof and the benchmark evidence.

```agda
module Local (facts : R.Evidence) (environment : P.Reference) (backlog : ℕ)
             readView observe registry initialWorld adapter where
  module W = B.Workload facts environment
  room : ∀ temp → Scheduler.Schedule.allowance W.Comparison.reference ≤ P.deadline (B.limits backlog) temp
  room temp = ≤-trans B.sweepFits (B.fits backlog temp)
  module Proof = Derive (R.Evidence.scans facts) W.Comparison.reference
    (B.limits backlog) readView observe registry initialWorld adapter room (room P.competing)
  module M = Proof.M
  module Apply (steps : Proof.Induction)
               (samples : ∀ path raw → Proof.Prefix.Sample steps path raw) where
    certificate : M.Certified (B.limits backlog)
    certificate = Proof.construct W.coverage steps samples

    allEight : ∀ path → M.Raw path →
      P.Purpose (B.limits backlog) W.Comparison.reference (M.trace path)
    allEight = M.everyExecution certificate
```

## Why the handler table alone cannot certify a system

Hold the entire handler table fixed. Even a table whose scripts recover
perfectly can be paired with a driver that never selects the accepted
request. A successful uninterrupted execution exists by construction.
If a still-live search was admitted, the certificate would have to exhibit
an actual search action for that ticket. This refutes every proposed
certificate for a driver that omits it, regardless of how its observer
reports success. This argument quantifies over every handler table and
every request. No particular test database is involved.

```agda
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≢_)

module Necessity sources e readView observe system where
  module M = D.Machine sources e readView observe system

  scheduled : ∀ {l} → M.Certified l → ∀ path → M.Raw path →
    ∀ t q → P.arrives e (M.trace path) t q → P.Due l e (M.trace path) t q →
    Σ ℕ λ u → M.action path u ≡ D.search t q
  scheduled cert path raw t q admitted due with M.delivered cert path raw t q admitted due
  ... | r , live , sent = P.Reply.returned r , identify sent
    where
    identify : ∀ {action w v} → D.Sent (D.System.registry system) t q r action w v →
      action ≡ D.search t q
    identify (D.searchReply _) = refl

  starvation : ∀ {l} path → M.Raw path → ∀ t q →
    P.arrives e (M.trace path) t q → P.Due l e (M.trace path) t q →
    (∀ u → M.action path u ≢ D.search t q) → M.Certified l → ⊥
  starvation path raw t q admitted due missed cert with scheduled cert path raw t q admitted due
  ... | u , action = missed u action

  initialRevision : ∀ {l} → M.Certified l → ∀ c v →
    P.View.published (readView (D.System.initial system) c) ≡ just v →
    P.Reference.revision e 0 c ≡ v
  initialRevision cert c v initial
    with P.Recovery.origin (P.Purpose.m5 (M.everyExecution cert M.path₀ M.nonempty)) 0 c v initial
  ... | zero , _ , found = found
```

The origin rule has a separate consequence for a running installation.
If the first observed database snapshot is generation 7 and the first
filesystem observation is generation 8, the current rule cannot justify
that database snapshot. An observation history starting at the creation
of the index can contain generation 7. A history beginning at restart
needs independent pre-restart provenance to justify it.

## A counterexample for every table of handlers

The dispatcher type admits a driver which always chooses idle. Keep the
registry, initial world and observer arbitrary. This is an execution of
the raw transition rules. A database that never changes cannot cancel
the request. Thus no table, even one with proven local recovery for every
entry, implies the whole-system theorem by itself.

```agda
module Silent (registry : D.Registry) (initial : D.World)
              sources e readView observe where
  idleSystem : D.System
  idleSystem = record { registry = registry ; initial = initial ; driver = λ _ _ → D.idle }
  module M = D.Machine sources e readView observe idleSystem
  module N = Necessity sources e readView observe idleSystem

  constant : M.History
  constant _ = initial

  permitted : M.Raw constant
  permitted = refl , λ _ → D.unchanged

  remains : ∀ u id → P.Trace.expired (M.trace constant) u id ≡ false
  remains zero id = refl
  remains (suc u) id = trans (Removal.History.failedRemoval e constant u id refl) (remains u id)

  impossible : ∀ {l} t q → P.arrives e (M.trace constant) t q → M.Certified l → ⊥
  impossible {l} t q issued = N.starvation {l} constant permitted t q issued
    (λ u _ _ → remains u (P.Query.ticket q)) (λ u ())
```

## What a cancelled cohort measures

A nonempty measured sample with no replies must still fail. An
entirely cancelled sample has zero measured rows, so it cannot serve
as release evidence. This distinction prevents deletion after timeout
from concealing a failed run.

```agda
module Unanswered (e : P.Reference) (h : P.Trace) where
  open import Data.List using (List; []; _∷_)
  open import Data.List.Relation.Unary.Any using (here; there)
  open P.Reference e

  Absent : List (P.Time × P.Query) → Set
  Absent rows = ∀ t q → (t , q) ∈ rows → P.Trace.answer h t q ≡ nothing

  none : ∀ d rows → Absent rows → P.onTime e h d rows ≡ zero
  none d [] missing = refl
  none d ((t , q) ∷ rows) missing rewrite missing t q (here refl) =
    none d rows (λ a b member → missing a b (there member))

  insufficient : ∀ n → n ≢ zero → 95 * n ≤ zero → ⊥
  insufficient zero present _ = present refl
  insufficient (suc _) _ ()

  conflict : ∀ {l} k → P.Latency.measured l e h (P.cohortRows e h k) ≢ zero →
    Absent (P.cohortRows e h k) → P.Responsive l e h → ⊥
  conflict {l} k present missing ok = insufficient (P.Latency.measured l e h (P.cohortRows e h k)) present
    (subst (λ n → 95 * P.Latency.measured l e h (P.cohortRows e h k) ≤ 100 * n)
      (none (P.Limits.p95 l) (P.cohortRows e h k) missing) (P.Responsive.p95Pass ok k))
```

## A percentage cannot exceed the measured population

The numerator is evaluated on the original admissions. Its use with
a smaller denominator is sound only if every counted success remains
in the measured population. Prove this for any time threshold, including
thresholds larger than the hard deadline. The proof inspects actual
delivery before consulting cancellation, exactly as the ledger does.

```agda
module Population (l : P.Limits) (e : P.Reference) (h : P.Trace) where
  open P.Latency l e h
  open import Data.List using ([]; _∷_)
  open import Data.Nat using (s≤s; z≤n; _≤?_)
  open import Relation.Nullary using (yes; no)
  open P.Reference e

  subset : ∀ d rows → P.onTime e h d rows ≤ measured rows
  subset d [] = z≤n
  subset d ((t , q) ∷ rows) with P.Trace.answer h t q
  ... | nothing with P.Trace.expired h (cutoff t q) (P.Query.ticket q)
  ...   | true = subset d rows
  ...   | false = m≤n⇒m≤1+n (subset d rows)
  subset d ((t , q) ∷ rows) | just r with activeTime (P.Reply.returned r) ≤? activeTime (P.Query.submitted q) + d
  ... | yes _ = s≤s (subset d rows)
  ... | no _ = m≤n⇒m≤1+n (subset d rows)
```

## Where does a newly committed ticket come from?

Consider the first request after startup. The client submits a fresh ID,
the queue has room, and PostgreSQL accepts the save. Reading the database
from before the save cannot show the new ticket. A later successful search
cannot fix the missing receipt at the decision point.

The following check works at any decision, including the first. If the
scheduler reserves space and the database reports no rejection, a system
whose observation at that decision lacks the ticket cannot be certified.
This distinguishes the state at submission from the committed state used
for admission. A driver cannot silently turn an absent row into a refusal.

```agda
module AdmissionBoundary sources e readView observe system where
  module M = D.Machine sources e readView observe system

  absent : ∀ {limits} path → M.Raw path → ∀ t q →
    q ∈ P.Gate.accepted (P.reservations e (M.trace path) t) →
    P.Reference.rejectedSave e t q ≡ nothing →
    P.Trace.committed (M.trace path) t q ≡ false →
    M.Certified limits → ⊥
  absent {limits} path raw t q reserved success missing certificate =
    conflict (trans (sym missing) (proj₂ admitted))
    where
    module A = Admission.Check e (M.trace path) limits
    rules = P.Responsive.admission (P.Purpose.m7
      (M.everyExecution certificate path raw)) t
    admitted = A.required t q rules reserved success
    conflict : false ≡ true → ⊥
    conflict ()
```
