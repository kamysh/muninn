# One stdio server, five MCP revisions

The same tool catalog serves two ways of identifying the client protocol.
The [legacy lifecycle](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle)
binds a revision to a connection. The [current protocol](https://modelcontextprotocol.io/specification/2026-07-28/basic/versioning)
binds it to each request. A hard-coded initialization answer loses negotiated
features. Guessing the revision from the tool name would make an ordinary
search ambiguous.

The four handshake revisions are 2024-11-05, 2025-03-26, 2025-06-18 and
2025-11-25. Echo a supported offer. For another string offer the newest
handshake revision and let the client decide whether to continue. An
initialize request needs object capabilities and a client name and version.
A second handshake cannot change an existing binding. Only the initialized
notification opens the gate. A legacy ping is harmless during the wait.

For 2026-07-28 require the namespaced protocolVersion and object
clientCapabilities in params._meta. Optional clientInfo needs a name and
version. Discovery is optional for the client. A valid tagged tools/list
can be its first request. Both list and discovery return complete results
with private cache scope and zero TTL. Discovery advertises all five
revisions and only tools. Each tagged call receives a complete result
without a cache directive. Modern ping and initialize are unknown methods.
Reject an unsupported tagged revision with -32022 and the requested and
supported versions. Never silently reinterpret it as a legacy call.

```agda
{-# OPTIONS --safe #-}
module Muninn.McpProtocol where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Legacy : Set where
  original march june november : Legacy

choose : Maybe Legacy → Legacy
choose nothing = november
choose (just v) = v

echo : ∀ v → choose (just v) ≡ v
echo v = refl

data Session : Set where
  fresh tagged : Session
  waiting ready : Legacy → Session

data Wire : Set where
  direct modern : Wire
  legacy : Legacy → Wire

data Input : Set where
  start : Maybe Legacy → Input
  initialized notification cancel ping bare current unsupported invalid : Input

data Action : Set where
  accept : Wire → Action
  handshake : Legacy → Action
  silent interrupt pong badRequest badParams wrongVersion : Action

mark : Session → Session
mark fresh = tagged
mark s = s

step : Session → Input → Session × Action
step s current = mark s , accept modern
step s unsupported = s , wrongVersion
step s invalid = s , badParams
step fresh (start offer) = waiting (choose offer) , handshake (choose offer)
step tagged (start offer) = waiting (choose offer) , handshake (choose offer)
step s (start _) = s , badRequest
step (waiting v) initialized = ready v , silent
step s initialized = s , silent
step s notification = s , silent
step s cancel = s , interrupt
step s ping = s , pong
step fresh bare = fresh , accept direct
step tagged bare = tagged , badParams
step (waiting v) bare = waiting v , badRequest
step (ready v) bare = ready v , accept (legacy v)


waitingBlocks : ∀ v → step (waiting v) bare ≡ (waiting v , badRequest)
waitingBlocks v = refl

opens : ∀ v → step (waiting v) initialized ≡ (ready v , silent)
opens v = refl

independent : ∀ s → step s current ≡ (mark s , accept modern)
independent s = refl

noDowngrade : ∀ s → step s unsupported ≡ (s , wrongVersion)
noDowngrade s = refl

preservesBinding : ∀ v → mark (ready v) ≡ ready v
preservesBinding v = refl
```

Muninn's existing scripts call tools directly without a handshake. Keep
that compatibility only on a fresh stream. A tagged client omitting metadata
on its next tool call gets a parameter error. A tagged discovery probe does
not prevent an explicit legacy handshake.

Read one UTF-8 JSON value per line. Parse errors use -32700. Malformed
envelopes and missing or invalid request IDs use -32600. A string or integer
ID is copied exactly. Notifications are silent and never dispatch tools.
Cancellation targets only a matching outstanding tool request. Abandoning
the reply cannot undo a committed operation. A JSON-RPC ID is independent
of the durable operation_id used to continue a search.

Only the [March revision](https://modelcontextprotocol.io/specification/2025-03-26/basic)
accepts a nonempty array after initialization. Keep responses together,
omit silent entries, and send nothing for an all-notification batch.
Reject other arrays before dispatch. The single-page catalog accepts no
cursor. A malformed call envelope or unknown tool yields -32602. Validate
arguments against the advertised schema before tool effects. From November
on, report incorrect tool inputs as isError content so the model can
correct them. Earlier clients receive invalid params. Execution failures
are tool errors, with legacy direct scripts retaining their JSON-RPC error
format. Database outages remain internal errors with reconnect guidance.

```agda
batch : Session → Bool → Bool
batch (ready march) nonempty = nonempty
batch _ _ = false

emptyRejected : ∀ s → batch s false ≡ false
emptyRejected fresh = refl
emptyRejected tagged = refl
emptyRejected (waiting _) = refl
emptyRejected (ready original) = refl
emptyRejected (ready march) = refl
emptyRejected (ready june) = refl
emptyRejected (ready november) = refl

onlyMarch : ∀ s b → batch s b ≡ true → (s ≡ ready march) × (b ≡ true)
onlyMarch (ready march) true refl = refl , refl

data Fault : Set where
  malformed unknown arguments execution database : Fault
data Reply : Set where
  invalidParams toolError internal : Reply

failure : Wire → Fault → Reply
failure _ database = internal
failure _ malformed = invalidParams
failure _ unknown = invalidParams
failure modern arguments = toolError
failure (legacy november) arguments = toolError
failure _ arguments = invalidParams
failure direct execution = internal
failure _ execution = toolError


unknownRejected : ∀ w → failure w unknown ≡ invalidParams
unknownRejected w = refl

outage : ∀ w → failure w database ≡ internal
outage w = refl

data Method : Set where
  discovery listing calling : Method
data Shape : Set where
  plain complete privatePage : Shape

shape : Wire → Method → Shape
shape modern calling = complete
shape modern _ = privatePage
shape _ _ = plain

legacyFormat : ∀ v m → shape (legacy v) m ≡ plain
legacyFormat v m = refl
```

## Dispatch and cancellation

Treat the ID as a tagged value. Cancelling integer 7 leaves string "7"
alone. An outstanding tool owns its ID until completion or cancellation.
Reject a duplicate instead of replacing the first cancellation handle.
A missing ID cannot authorize a tool, even for direct scripts. The wire
decision below precedes dispatch and database reconnection for the call.
The catalog is the single source of required properties, allowed values,
UUID formats and types, including nested objects, array members and unions.
For example, a local model may be null or a string. A number is neither.

```agda
open import Data.String using (String)
open import Data.Integer using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≢_)

data Id : Set where
  numeric : ℤ → Id
  textual : String → Id

distinct : ∀ n s → numeric n ≢ textual s
distinct n s ()

data Admission : Set where
  refuse dispatch : Admission

admit : Maybe Id → Bool → Bool → Admission
admit (just _) false true = dispatch
admit _ _ _ = refuse

requiresId : ∀ busy valid → admit nothing busy valid ≡ refuse
requiresId busy valid = refl

dispatchEvidence : ∀ id busy valid → admit id busy valid ≡ dispatch →
  (busy ≡ false) × (valid ≡ true)
dispatchEvidence (just _) false true refl = refl , refl

-- One outstanding operation, with the equality test supplied by the adapter.
keep : Bool → Bool → Bool
keep true pending = false
keep false pending = pending

otherSurvives : ∀ pending → keep false pending ≡ pending
otherSurvives pending = refl

cancelled : ∀ pending → keep true pending ≡ false
cancelled pending = refl
```
