# Which executions does the dispatcher permit?

Database termination does not imply useful retrieval. A script that immediately
finishes could preserve the database forever while the watcher misses every
edit. Keep local recovery proofs, but require the whole registry to refine
the [service rules](Service.lagda.md) for every raw execution. Include silence
and interruption at transaction boundaries. Requiring evidence only for a
chosen successful run would let the dispatcher ignore failures.

## Local script contracts

```agda
{-# OPTIONS --safe #-}
-- The total closed dispatcher: every executable request carries the
-- independently specified proof instance for its operation. There is no
-- constructor that accepts a raw Script, and local editing cannot execute.
module Muninn.Dispatcher where

import Muninn.Catalog as Catalog
import Muninn.CatalogInputs as I
import Muninn.OwnedState as O
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Muninn.Purpose as P
import Muninn.SearchRemoval as Removal
import Muninn.SearchContinuation as Reconnect
import Muninn.Service as S
import Muninn.ReleaseBudget as Targets
import Muninn.SearchQuality as Quality
import Muninn.SourceInventory as Inputs
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
module Execution = O.Execution
World = O.World

-- A local database contract alone does not authorize dispatch.
-- The system below fixes the registry before considering any run.
record Operation (Input : Set) : Set₂ where
  field Result : Set
        searchReply : P.Time → P.Query → P.Time → Result → Maybe P.Reply
        Goal : Input → World → World → Set
        Frame : Input → World → World → Set
        recoverable : Execution.Recoverable Input Result Goal Frame

-- Which requests are operations. Local editing cannot carry an arbitrary
-- database script; its effectful Save, Check, Start and Refresh actions use
-- their shared public intents instead.
data OperationRequest : Catalog.Request → Set where
  isUser : ∀ adapter input → OperationRequest (Catalog.user adapter input)
  isBackground : ∀ job input → OperationRequest (Catalog.background job input)
  isControl : ∀ event input → OperationRequest (Catalog.control event input)

-- Local editing has no operation instance of any kind.
data NoOperation : Set₂ where

OperationOf : Catalog.Request → Set₂
OperationOf (Catalog.user adapter input) = Operation (I.IntentInput (Catalog.canonicalIntent adapter))
OperationOf (Catalog.background job input) = Operation (I.JobInput job)
OperationOf (Catalog.control event input) = Operation (I.ControlInput event)
OperationOf (Catalog.localUi input) = NoOperation

-- The complete contract one accepted operation carries.
module Contract (Input Result : Set) (Goal Frame : Input → World → World → Set)
  (requirement : Execution.Recoverable Input Result Goal Frame) where

  script : Input → O.DB.Rows → Execution.Script Result
  script = Execution.Recoverable.script requirement

  preserves : ∀ input before after →
    Execution.Interrupted (script input before) before after → Frame input before after
  preserves = Execution.Recoverable.preserves requirement

  converges : ∀ input before interrupted final result →
    Execution.Interrupted (script input before) before interrupted →
    Execution.Completed (script input interrupted) interrupted result final →
    Goal input before final
  converges = Execution.Recoverable.converges requirement

  terminates : ∀ input before →
    Σ Result (λ result → Σ O.DB.Rows (λ final → Execution.Completed (script input before) before result final))
  terminates = Execution.Recoverable.terminates requirement

  -- The operation keeps its registered proof instance throughout execution.
  keepsRegistration : ∀ input before →
    Σ (Execution.Script Result) (λ selected →
      selected ≡ script input before ×
      (∀ after → Execution.Interrupted selected before after → Frame input before after))
  keepsRegistration input before =
    script input before , refl , preserves input before

```

## Resolve earlier attempts before allowing side effects

Two adapters can submit the same mutation. Normalize the full input through
the catalog and inspect the receipt before choosing a script. A replay of
a completed note must return its saved result. Reusing that operation ID
for another note must explain the conflict. Neither branch may execute a
write, even when delivery is interrupted. An active receipt instead requires
the handler to resume its own checkpoint. A job's parent ID is not a new
receipt ID. Only the scheduler can supply the identity of that job.

```agda
import Muninn.RequestIdentity as Identity
import Muninn.ReceiptTypes as Receipt
import Muninn.ReceiptLedger as Ledger

-- Even a complete interruption of a reply-only operation has an empty
-- write set. There are no transactions preceding the terminal result.
replyOnly : ∀ {A : Set} → Ledger.Reply → Operation A
replyOnly {A} answer = record
  { Result = Ledger.Reply
  ; searchReply = λ _ _ _ _ → nothing
  ; Goal = λ _ before after → after ≡ before
  ; Frame = λ _ before after → after ≡ before
  ; recoverable = record
    { script = λ _ _ → Execution.done answer
    ; preserves = λ where _ _ _ (_ , Execution.stop) → refl
    ; converges = λ where _ _ _ _ _ (_ , Execution.stop) Execution.stop → refl
    ; terminates = λ _ before → answer , before , Execution.stop } }

resolve : ∀ {A} → Ledger.Reply → Operation A → Operation A
resolve (Ledger.saved result) handler = replyOnly (Ledger.saved result)
resolve (Ledger.explain advice) handler = replyOnly (Ledger.explain advice)
resolve _ handler = handler

guard : ∀ {A} → Maybe Identity.Meaning → World → Operation A → Operation A
guard nothing w handler = handler
guard (just (Identity.durableJob j i)) w handler = handler
guard (just subject@(Identity.mutation k i)) w handler =
  resolve (Ledger.inspect (Receipt.mutationId k i) subject w) handler

replay : ∀ {A} k i (names : Receipt.Names (Receipt.mutationId k i) (Identity.mutation k i)) slot owner result w (handler : Operation A) →
  guard (Identity.userMeaning (Identity.intent k) i)
    (O.DB.write slot (Ledger.recordAt owner
      (Receipt.finished (Identity.mutation k i) names result)) w) handler
    ≡ replyOnly (Ledger.saved result)
replay k i names slot owner result w handler
  rewrite Identity.classifiedWithoutLoss k i
        | Ledger.sameRetryReplays (Receipt.mutationId k i) (Identity.mutation k i)
            names slot owner result w = refl
```

## Define the raw paths before asking whether they are good

Choose one handler per canonical intent, job or control. Two adapters for the
same intent share that handler, even when their inputs differ.
Search actions also carry the arrival and original ticket. Otherwise two
identical queries against an unchanged database could never have distinct
delivery identities. Only the handler selected by the query mode can emit
the reply. A coincidentally completed control or maintenance job cannot.
Instantiate a script with the input carried by the catalog request. A
different request with the same result type cannot be substituted. A
scheduled invocation either finishes or loses its position at a committed
prefix. An idle tick preserves storage. The driver and independent observer
are fixed before certification. Neither a bad reply nor a missed deadline
makes a path disappear.

```agda
record Registry : Set₂ where
  field
    intent : ∀ i → Operation (I.IntentInput i)
    job : ∀ j → Operation (I.JobInput j)
    event : ∀ c → Operation (I.ControlInput c)

  instanceFor : World → ∀ r → OperationRequest r → OperationOf r
  instanceFor w _ (isUser a input) =
    guard (Identity.normalize (Catalog.user a input)) w (intent (Catalog.canonicalIntent a))
  instanceFor w _ (isBackground j _) = job j
  instanceFor w _ (isControl c _) = event c

reader : Registry → (q : P.Query) → Operation (P.Input (P.Query.mode q))
reader registry q = Registry.intent registry (Catalog.mcpIntent (P.tool (P.Query.mode q)))

data Action : Set where
  search : P.Time → P.Query → Action
  idle : Action
  invoke : ∀ r → OperationRequest r → Action

label : Action → Maybe Catalog.Request
label idle = nothing
label (search _ q) = just (P.Query.request q)
label (invoke r _) = just r

Attempt : ∀ {A} → Bool → Operation A → A → World → World → Set₁
Attempt false op input before after =
  Execution.Interrupted
    (Execution.Recoverable.script (Operation.recoverable op) input before)
    before after
Attempt true op input before after =
  Σ (Operation.Result op) λ result → Execution.Completed
    (Execution.Recoverable.script (Operation.recoverable op) input before)
    before result after

advance : ∀ {A} live (op : Operation A) i w → Σ World (Attempt live op i w)
advance false op i w = w , _ , Execution.stop
advance true op i w with Execution.Recoverable.terminates (Operation.recoverable op) i w
... | result , after , finished = after , result , finished

data Transition (registry : Registry) (live : Bool) : Action → World → World → Set₁ where
  unchanged : ∀ {w} → Transition registry live idle w w
  readStep : ∀ {t q w v} →
    Attempt live (reader registry q) (P.Query.input q) w v →
    Transition registry live (search t q) w v
  userStep : ∀ {a i w v} →
    Attempt live (Registry.instanceFor registry w (Catalog.user a i) (isUser a i)) i w v →
    Transition registry live (invoke (Catalog.user a i) (isUser a i)) w v
  jobStep : ∀ {j i w v} →
    Attempt live (Registry.instanceFor registry w (Catalog.background j i) (isBackground j i)) i w v →
    Transition registry live (invoke (Catalog.background j i) (isBackground j i)) w v
  controlStep : ∀ {c i w v} →
    Attempt live (Registry.instanceFor registry w (Catalog.control c i) (isControl c i)) i w v →
    Transition registry live (invoke (Catalog.control c i) (isControl c i)) w v

-- A response is observable only when the actual script reached done.
-- Retain the original arrival and query even when a continuation sends it.
Output : ∀ {A} → Operation A → A → World → World → P.Time → P.Query → P.Reply → Set₁
Output op i w v t q r = Σ (Operation.Result op) λ answer →
  Execution.Completed (Execution.Recoverable.script (Operation.recoverable op) i w) w answer v ×
  (Operation.searchReply op t q (P.Reply.returned r) answer ≡ just r)

data Sent (registry : Registry) (t : P.Time) (q : P.Query) (r : P.Reply) :
          Action → World → World → Set₁ where
  searchReply : ∀ {w v} →
    Output (reader registry q) (P.Query.input q) w v t q r →
    Sent registry t q r (search t q) w v

sentRequest : ∀ {reg t q r a w v} → Sent reg t q r a w v →
  label a ≡ just (P.Query.request q)
sentRequest (searchReply _) = refl

record System : Set₂ where
  field
    registry : Registry
    initial : World
    driver : P.Time → World → Action


module Machine (sources : Inputs.Sources) (e : P.Reference) (readView : World → P.Checkout → P.View)
               (observe : (P.Time → World) → P.Trace) (system : System) where
  open System system
  History = P.Time → World

  action : History → P.Time → Action
  action path t = driver t (path t)

  Raw : History → Set₁
  Raw path = (path 0 ≡ initial) ×
    (∀ t → Transition registry (P.Reference.available e t) (action path t) (path t) (path (suc t)))

  trace : History → P.Trace
  trace path = record (observe path)
    { operation = λ t → label (action path t)
    ; expired = Removal.History.expired e path
    ; view = λ t → readView (path t) }

  -- Expiry follows actual world changes, independent of the observer.
  expires : ∀ path t u q → t Data.Nat.≤ u →
    P.arrives e (trace path) t q →
    Removal.removed (path u) (path (suc u)) q ≡ true →
    ∀ v → suc u Data.Nat.≤ v → P.Trace.expired (trace path) v (P.Query.ticket q) ≡ true
  expires path t u q before admitted gone v later =
    Removal.History.permanent e path _ v _ later
      (Removal.History.terminate e path t u q before (proj₁ (step q (proj₁ admitted))) gone)
    where
    module Slots = P.Gate.Stream (P.Reference.activeTime e) (P.Reference.pool e)
      (P.Reference.offers e) (P.released (trace path))
    step = Slots.Shift.admitted t (Slots.history t)

  successor : ∀ live a w → Σ World (Transition registry live a w)
  successor live idle w = w , unchanged
  successor live (search t q) w with advance live (reader registry q) (P.Query.input q) w
  ... | v , step = v , readStep step
  successor live (invoke _ (isUser a i)) w
    with advance live (Registry.instanceFor registry w _ (isUser a i)) i w
  ... | v , step = v , userStep step
  successor live (invoke _ (isBackground j i)) w
    with advance live (Registry.instanceFor registry w _ (isBackground j i)) i w
  ... | v , step = v , jobStep step
  successor live (invoke _ (isControl c i)) w
    with advance live (Registry.instanceFor registry w _ (isControl c i)) i w
  ... | v , step = v , controlStep step

  path₀ : History
  path₀ zero = initial
  path₀ (suc t) = proj₁ (successor (P.Reference.available e t)
    (driver t (path₀ t)) (path₀ t))

  nonempty : Raw path₀
  nonempty = refl , λ t → proj₂ (successor (P.Reference.available e t)
    (driver t (path₀ t)) (path₀ t))
```

## Admission belongs to the complete system

An available interval runs a scheduled script to completion. During an
external interruption every committed prefix, including zero commits, is
possible. The constructive path above exists independently of admission.
The observer is fixed outside the registry. It must include responses,
intermediate effects, and the full elapsed time and resource cost, including
when no durable row changes.

Read each snapshot directly from its durable world. Storage equality alone
cannot prove that a caller received a reply. Each recorded reply must be
the decoded result of a completed script at its delivery time and each
such delivery must be recorded against its original query. An interrupted
read may leave precisely the same rows as a completed read. Check the
live flag too. When the initial reply says indexing, the later result
uses the same ticket and must also have a real completion.

A system must account for **every** path before any operation can dispatch.
Checking only histories annotated as successful would make a dropped
response invisible. The theorem also covers a permanently idle driver.
If a stable source needs repair, permanent inactivity fails convergence.
Finite but slow progress is evaluated separately on the release workload.

```agda
  Emits : History → P.Time → P.Query → P.Reply → Set₁
  Emits path t q r = let u = P.Reply.returned r in
    (P.Reference.available e u ≡ true) ×
    Sent registry t q r (action path u) (path u) (path (suc u))

  -- Continuations share the dispatcher with fresh requests. A completed
  -- row alone is insufficient evidence of a returned result.
  Resumed : History → P.Time → P.Query → P.Reply → Set
  Resumed path t q r = Σ P.Reply λ a →
    P.Responded (trace path) t q a ×
    (P.Reply.delivery a ≡ P.indexing (P.Query.ticket q)) ×
    (P.Trace.completed (trace path) (P.Query.ticket q) ≡ just r) ×
    (P.Reply.delivery r ≡ P.results)

  record Certified (limits : P.Limits) : Set₁ where
    field
      inventory : Inputs.Binding sources e
      original : ∀ path → Raw path → ∀ t q r →
        P.Responded (trace path) t q r → Emits path t q r
      resumed : ∀ path → Raw path → ∀ t q r →
        Resumed path t q r → Emits path t q r
      recorded : ∀ path → Raw path → ∀ t q r → Emits path t q r →
        (P.arrives e (trace path) t q) × (P.Responded (trace path) t q r ⊎ Resumed path t q r)
      account : ∀ path → Raw path → S.Execution limits e (trace path)

  everyExecution : ∀ {limits} → Certified limits →
    ∀ path → Raw path → P.Purpose limits e (trace path)
  everyExecution accepted path raw = S.refines (Certified.account accepted path raw)

  delivered : ∀ {limits} → Certified limits →
    ∀ path → Raw path → ∀ t q → P.arrives e (trace path) t q →
    P.Survives (trace path) t q → Σ P.Reply λ r → Emits path t q r
  delivered cert path raw t q issued live
    with P.Responsive.delivers (P.Purpose.m7 (everyExecution cert path raw)) t q issued live
  ... | r , received , _ = r , Certified.original cert path raw t q r received

  resumedDelivery : ∀ {limits} → Certified limits →
    ∀ path → Raw path → ∀ t q a → P.arrives e (trace path) t q →
    P.Responded (trace path) t q a →
    P.Reply.delivery a ≡ P.indexing (P.Query.ticket q) →
    ∀ u v → P.Reply.returned a Data.Nat.≤ u →
    P.View.published (readView (path u) (P.Query.selected q)) ≡ just v →
    P.Survives (trace path) u q →
    Σ P.Reply λ r → Emits path t q r
  resumedDelivery cert path raw t q a issued received waiting u v later ready live
    with P.Resumption.resume (P.Purpose.continuation (everyExecution cert path raw))
      t q a issued received waiting u v later ready live
  ... | r , saved , _ , _ , result , _ =
    r , Certified.resumed cert path raw t q r (a , received , waiting , saved , result)

  data Dispatched (limits : P.Limits) (path : History) (t : P.Time) :
                  Catalog.Request → Set₁ where
    read : ∀ arrival q → Certified limits → Raw path →
      action path t ≡ search arrival q → Dispatched limits path t (P.Query.request q)
    run : ∀ {request} (registered : OperationRequest request) →
      Certified limits → Raw path → action path t ≡ invoke request registered →
      Dispatched limits path t request

  executesRegistered : ∀ {l h t} request → Dispatched l h t request →
    OperationRequest request × OperationOf request
  executesRegistered _ (read _ q _ _ _) =
    isUser (Catalog.mcpAdapter (P.tool (P.Query.mode q))) (P.Query.input q) , reader registry q
  executesRegistered {h = path} {t = u} request (run registered _ _ _) =
    registered , Registry.instanceFor registry (path u) request registered

  localUiCannotExecute : ∀ {l h t} input → Dispatched l h t (Catalog.localUi input) → ⊥
  localUiCannotExecute input (run () _ _ _)

  enforced : ∀ {l path t request} → Dispatched l path t request →
    P.Purpose l e (trace path)
  enforced {path = path} (read _ _ accepted raw _) = everyExecution accepted path raw
  enforced {path = path} (run _ accepted raw _) = everyExecution accepted path raw

  stepSafe : ∀ {l path t request} → Dispatched l path t request →
    P.Step e (trace path) t
  stepSafe dispatched = P.atStep (enforced dispatched) _
```

A raw machine is not a certified implementation. For a release, pin the
observer to independent source, database and process measurements and
exercise every mode on a populated workload. The witness must be on the
same machine. Reusing a search from a different branch would not establish
this condition. Fix the study independently of the release witness.
A complete latency ledger alone cannot authorize a release. The quality
evidence must use the same trace and the same independent rankings.

```agda
  record Release (study : Quality.Plan) (limits : P.Limits) : Set₁ where
    field
      accepted : Certified limits
      path : History
      raw : Raw path
      measured : Targets.Qualification study limits e (trace path)
      demonstrates : ∀ mode → P.Witness e (trace path) mode

    performance : P.Performance limits e (trace path)
    performance = Targets.Qualification.performance measured
      (S.Execution.clients (Certified.account accepted path raw))

    quality : Quality.Qualified study limits e (trace path)
    quality = Targets.Qualification.retrievalQuality measured

  witnessed : ∀ {study l} → Release study l → ∀ mode → Σ History λ path →
    Raw path × P.Purpose l e (trace path) × P.Witness e (trace path) mode
  witnessed release mode = Release.path release , Release.raw release ,
    everyExecution (Release.accepted release) _ (Release.raw release) ,
    Release.demonstrates release mode
```

## A committed removal wins over every outstanding search

Follow the actual family registration in the raw database history. The
old ID expires in the next visible state. It stays expired for every
later reconnect, even when the saved result predates removal. The queue
applies this decision before counting occupied positions. A late response
would need both a live operation ID and an expired one at delivery.

```agda
  module Removed (path : History) (t u : P.Time) (q : P.Query)
                 (before : t Data.Nat.≤ u) (issued : P.arrives e (trace path) t q)
                 (gone : Removal.removed (path u) (path (suc u)) q ≡ true) where
    h = trace path
    id = P.Query.ticket q

    invalid : ∀ v → suc u Data.Nat.≤ v → ∀ message →
      Reconnect.lookup h v (I.continueInput id message) ≡ Reconnect.expiredId
    invalid v later message = Reconnect.invalid h v id message (expires path t u q before issued gone v later)

    free : ∀ v → suc u Data.Nat.≤ v → P.released h v t q ≡ true
    free v later = P.releaseExpired h v t q (expires path t u q before issued gone v later)

    module Slots = P.Gate.Stream (P.Reference.activeTime e) (P.Reference.pool e)
      (P.Reference.offers e) (P.released h)
    open import Data.List using (_∷_)
    removedFromQueue : ∀ v → suc u Data.Nat.≤ v → ∀ rest →
      Slots.keep v ((t , q) ∷ rest) ≡ Slots.keep v rest
    removedFromQueue v later rest rewrite free v later = refl

    open import Data.List.Membership.Propositional using (_∈_)
    vacancy : ∀ v → suc u Data.Nat.≤ v →
      (t , q) ∈ Slots.State.waiting (Slots.history v) →
      P.Gate.finish (P.Reference.pool e) (P.Reference.activeTime e v)
        (Slots.Shift.cursor v (Slots.history v)) Data.Nat.≤
        P.Reference.activeTime e v Data.Nat.+ P.Gate.Pool.span (P.Reference.pool e)
    vacancy v later member = Slots.reusable v t q member (free v later)

    module Accounted {limits} (cert : Certified limits) (raw : Raw path) where
      rules = P.Responsive.removal (P.Purpose.m7 (everyExecution cert path raw))

      erased : ∀ v → suc u Data.Nat.≤ v → P.Trace.held h v id ≡ nothing
      erased v later = P.Removal.erase rules v id (expires path t u q before issued gone v later)

      contradiction : ∀ {b : Bool} → b ≡ false → b ≡ true → ⊥
      contradiction refl ()

      noLateReply : ∀ r → suc u Data.Nat.≤ P.Reply.returned r → Emits path t q r → ⊥
      noLateReply r later sent with Certified.recorded cert path raw t q r sent
      ... | _ , inj₁ answer = contradiction (P.Removal.initial rules t q r issued answer)
        (expires path t u q before issued gone _ later)
      ... | _ , inj₂ (a , received , indexing , stored , result) =
        contradiction (P.Removal.final rules t q r issued stored) (expires path t u q before issued gone _ later)
```
