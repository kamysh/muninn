# Losing a reply after commit

Suppose revision 7 becomes revision 8 and the connection closes before the
caller sees the result. Testing revision 7 first would reject a successful
request. The operation ID selects a receipt before the handler checks its
preconditions. Reusing that ID for a different request is an error, even
when both requests name the same checkout. Two deliberate identical changes
with different IDs are independent.

A request binds the action, its original locator and the supplied arguments.
The cancellation request has its own identity, distinct from the job to
cancel. Search and note tickets keep their existing IDs. All database IDs
share the installation ownership table so an administrative write cannot
borrow a search ID. Registration needs a public receipt because it can
start before a family schema exists. Removal needs the same placement
because it can delete the schema. Removing a family invalidates earlier
family receipts. A marker never grants permission to execute again.

Serialize attempts for the same ID. A single-transaction mutation stores
its result with its business change. A multi-transaction job can resume
from its committed checkpoints. Publication and registration already
survive interruption independently of the client. Do not hold a transaction
open across provider or filesystem work. The final reply is durable before
sending it. A retried completed job skips the body, including notification
and provider work. Current credentials and presentation are outside the
saved business result.

The laws below specialize the existing ledger to **every** mutation kind.
The world argument can include arbitrary previous writes. The replay result
is read from the world after the commit, even if the original guard no
longer holds. Replacing the comparison by a check of the ID alone fails
the different-input law.

```agda
{-# OPTIONS --safe #-}
module Muninn.MutationReplay where

import Muninn.ReceiptLedger as L
import Muninn.ReceiptTypes as R
import Muninn.RequestIdentity as I
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)

replay : ∀ kind input slot owner result world →
  L.inspect (R.mutationId kind input) (I.mutation kind input)
    (L.DB.write slot (L.recordAt owner (R.finished (I.mutation kind input) refl result)) world)
  ≡ L.saved result
replay kind input slot owner result world =
  L.sameRetryReplays (R.mutationId kind input) (I.mutation kind input) refl slot owner result world

recover : ∀ kind input slot owner work world →
  L.inspect (R.mutationId kind input) (I.mutation kind input)
    (L.DB.write slot (L.recordAt owner (R.active (I.mutation kind input) refl work)) world)
  ≡ L.resume slot work
recover kind input slot owner work world =
  L.sameRetryResumes (R.mutationId kind input) (I.mutation kind input) refl slot owner work world

conflict : ∀ kind input slot owner result world other → other ≢ I.mutation kind input →
  L.inspect (R.mutationId kind input) other
    (L.DB.write slot (L.recordAt owner (R.finished (I.mutation kind input) refl result)) world)
  ≡ L.explain L.differentRequest
conflict kind input slot owner result world other distinct
  rewrite L.writtenReceiptVisible (R.mutationId kind input) slot owner
    (R.finished (I.mutation kind input) refl result) world with I.sameRequest other (I.mutation kind input)
... | yes equal = ⊥-elim (distinct equal)
... | no _ = refl
```

## Interfaces

A command-line invocation starts a new request. Muninn generates its ID
internally. Two runs of pause can have identical arguments with a resume in
between. Reusing an ID based on the arguments alone would silently skip the
second pause. If a command loses its reply, inspect the current state before
running it again. A caller that manages retries across connections can use
MCP's optional `mutation_id` and repeat the same request with that ID.
MCP generates a fresh ID when omitted.

The editor retains the ID of an unsuccessful save or start while the submitted
intent is unchanged. Edits after a failure create a new intent. For notes,
an existing `operation_id` still identifies the write. Supplying two
different identifiers for one note is an error. For cancellation,
`operation_id` always identifies the target. Global settings are outside this
database adapter.

The client retains an identity only across retries of an unresolved request.
Here the input is the complete normalized meaning of a mutation. The internal allocator
supplies a fresh ID for a new attempt. A changed input cannot inherit the
previous identifier.

```agda
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Product using (_×_; _,_)
open import Muninn.CatalogInputs using (OperationId)

choose : Maybe (I.Meaning × OperationId) → I.Meaning → OperationId → OperationId
choose nothing next fresh = fresh
choose (just (original , id)) next fresh with I.sameRequest next original
... | yes _ = id
... | no _ = fresh

-- The CLI has no field for a caller-selected identifier or earlier attempt.
commandId : I.Meaning → OperationId → OperationId
commandId = choose nothing

command-uses-allocation : ∀ request fresh → commandId request fresh ≡ fresh
command-uses-allocation request fresh = refl

independent-runs : ∀ first second a b → a ≢ b →
  commandId first a ≢ commandId second b
independent-runs first second a b distinct = distinct

retry : ∀ request id fresh → choose (just (request , id)) request fresh ≡ id
retry request id fresh with I.sameRequest request request
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

changed : ∀ old new id fresh → new ≢ old → choose (just (old , id)) new fresh ≡ fresh
changed old new id fresh neq with I.sameRequest new old
... | yes equal = ⊥-elim (neq equal)
... | no _ = refl
```

## Continuing a job across several transactions

A registration can reserve family A and then lose its connection before
schema preparation finishes. If that path later belongs to B, replay must
never finish A's work on B. Pin the observed family at reservation or before
starting foreground indexing. A different family cannot replace that pin.
On removal, a surviving ownership marker prevents a fresh admission.

```agda
open import Data.Nat using (ℕ; _≟_)

pin : Maybe ℕ → ℕ → Maybe ℕ
pin nothing observed = just observed
pin (just saved) observed with saved ≟ observed
... | yes _ = just saved
... | no _ = nothing

stable : ∀ family → pin (just family) family ≡ just family
stable family with family ≟ family
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

replacement : ∀ original other → original ≢ other → pin (just original) other ≡ nothing
replacement original other different with original ≟ other
... | yes equal = ⊥-elim (different equal)
... | no _ = refl
```
