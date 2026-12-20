# What needs a directory watch?

An event is a hint. A complete audit is the authority. A recursive OS watch
can descend through a build environment link into an entire package tree.
Register physical directories individually instead. Watch the root and Git
administration so a new directory or branch can be discovered. Skip directory
links and generated trees such as .direnv, target and node_modules for event
delivery. This choice can delay discovery of explicitly included generated
files or changes through aliases. Keep those paths in the ordinary selection
and five-minute audit rules. Refresh registrations after topology changes and
on audits. A registration failure leaves the periodic audit available.

For example, changing a linked source without a notification must have the
same effect on membership as changing it under a watched directory. The
following law quantifies over every outcome of the complete inventory.

```agda
{-# OPTIONS --safe #-}
module Muninn.WatchResources where

open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Directory : Set where
  physical generated alias : Directory

register : Directory → Bool
register physical = true
register generated = false
register alias = false

reconcile : ∀ {A : Set} → Bool → Bool → A → A → A
reconcile true  _     old observed = observed
reconcile false true  old observed = observed
reconcile false false old observed = old

auditRecovers : ∀ {A : Set} d (old observed : A) →
  reconcile true (register d) old observed ≡ observed
auditRecovers d old observed = refl
```

## Comparing a cold checkout

Keeping every historical source for every matching path multiplies memory
by the number of versions. First compare bounded groups against the version
in the previous manifest. Release text only when identity, indexing attributes
and exact bytes agree. A hash match alone would accept a collision. Leave
all other inputs to the existing version search. For example, changing a
parser revision must still trigger preparation for identical text.

```agda
release : Bool → Bool → Bool
release true sameBytes = sameBytes
release false _ = false

exact : ∀ attributes bytes → release attributes bytes ≡ true → bytes ≡ true
exact true bytes proof = proof
exact false bytes ()

compatible : ∀ attributes bytes → release attributes bytes ≡ true → attributes ≡ true
compatible true bytes proof = refl
compatible false bytes ()
```

## What scales with the number of repositories?

A directory registration records where to send an event. It owns no database
session. A thousand quiet families therefore need a thousand routing entries
and zero family connections. Share the native event source across families.
When its queue overflows, request a complete reconciliation for the affected
families. When the source cannot identify them, reconcile every subscriber.
An independent audit deadline still applies when no hint arrives.

The database limit applies to the whole daemon. Count dispatch, notifications,
recovery, migrations, indexing and vector writes. A second pool for control
work would exceed the configured maximum. Count even a session which is
opening, sitting unused in the pool or closing. Reusing an open session
changes its owner without increasing this count. A permit becomes free only
when the session ends. At capacity, queue demand before opening a connection.
A cancelled waiter has no session to release.

The following machine counts occupied slots. Its indices rule out closing
an empty pool. Opening at the limit is refused. Induction over an arbitrary
history proves the bound even when a reconnect races a cancellation.

```agda
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; n≤1+n; <-irrefl)
open import Relation.Nullary using (¬_)

data Session (limit : ℕ) : ℕ → ℕ → Set where
  reserve : ∀ {n} → n < limit → Session limit n (suc n)
  closed : ∀ {n} → Session limit (suc n) n
  reuse wait : ∀ {n} → Session limit n n

data History (limit : ℕ) : ℕ → Set where
  start : History limit zero
  step : ∀ {n m} → History limit n → Session limit n m → History limit m

bounded : ∀ {limit n} → History limit n → n ≤ limit
bounded start = z≤n
bounded (step h (reserve room)) = room
bounded (step h closed) = ≤-trans (n≤1+n _) (bounded h)
bounded (step h reuse) = bounded h
bounded (step h wait) = bounded h

full : ∀ limit → ¬ Session limit limit (suc limit)
full limit (reserve room) = <-irrefl refl room
```

## Who can proceed after a failed upgrade?

Serialize family upgrades. Only the holder runs Kryzhen, once for the
complete template of the selected schema. Use serial maintenance on the
migration connection so a single index build does not recruit parallel
workers. Public schema preparation precedes all family work. Failure there
prevents dispatch because the registry itself may be unreadable. A family
failure leaves just that family pending for the next scan. For example,
if A fails and B is ready, B can still publish. Exiting the process would
repeatedly interrupt B and retry A on every restart.

```agda
open import Data.Nat using (_≟_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≢_)

data Gate : Set where
  free : Gate
  upgrading : ℕ → Gate

data Acquire : Gate → ℕ → Gate → Set where
  begin : ∀ {family} → Acquire free family (upgrading family)

exclusive : ∀ owner other next → ¬ Acquire (upgrading owner) other next
exclusive owner other next ()

finish : (ℕ → Bool) → ℕ → Bool → ℕ → Bool
finish ready family success query with family ≟ query
... | yes _ = success
... | no _ = ready query

isolated : ∀ ready family success other → family ≢ other →
  finish ready family success other ≡ ready other
isolated ready family success other different with family ≟ other
... | yes eq = ⊥-elim (different eq)
... | no _ = refl

outcome : ∀ ready family success →
  finish ready family success family ≡ success
outcome ready family success with family ≟ family
... | yes _ = refl
... | no impossible = ⊥-elim (impossible refl)
```

## When can another family use a session?

Only a completed operation with its transaction and locks released may
return a session. On cancellation, a failed statement or a lost connection,
discard the session. For instance, interrupting a job after acquiring a
session advisory lock must never hand that lock to the next job. A second
permit counter stays with the transport until its driver ends. This prevents
a reconnect from opening a replacement while the old driver is shutting down.
An idle, reusable connection counts against the limit but belongs to no
repository. The default ceiling is ten. Allocate on demand.

```agda
data Completion : Set where
  clean cancelled failed disconnected : Completion

reusable : Completion → Bool
reusable clean = true
reusable _ = false

cleanOnly : ∀ result → reusable result ≡ true → result ≡ clean
cleanOnly clean _ = refl
cleanOnly cancelled ()
cleanOnly failed ()
cleanOnly disconnected ()
```

## Sharing one session between phases

Use one Deadpool instance for the daemon. A positive maximum of one is
sufficient. Zero allows no work and must be reported before waiting for a
permit. Subscribe pooled sessions to registry changes and coalesce duplicate
wakeups. Listen through the driver while idle. A closed session wakes the
dispatcher and the periodic scan remains independent of notifications.

A job never queues for a second connection while using the first. The scan
prepares schemas before launching work and returns its session before waiting.
Vector workers yield between batches. A reindex acquires its advisory lock on
its writer and rechecks foreground priority before starting. During work
poll only when a spare connection is immediately available. Otherwise the
foreground waiter has priority at the next handoff. Holding two slots per
job would prevent a single-slot deployment from making progress.

Recovery releases its polling session before executing tickets. Use the
same advisory key as a connected client and hold it across the search
and final receipt transaction. Recheck the owner inside that transaction.
Discard a session if lock release is uncertain. When the holder dies the
ticket survives and the session lock ends. Never share a live ticket lock
with the next borrower. A shared external client, such as an independent
MCP process, has its own lifetime outside the daemon.

```agda
data Work : Set where
  scan upgrade batch vector index recover poll : Work

data Phase : Set where
  queued running returned : Phase

demand : Work → Phase → ℕ
demand _ running = 1
demand _ _ = 0

single : ∀ work phase → demand work phase ≤ 1
single work queued = z≤n
single work running = s≤s z≤n
single work returned = z≤n

quiet : ∀ work → demand work queued ≡ 0
quiet work = refl

canStart : ∀ work {limit} → 0 < limit → demand work running ≤ limit
canStart work room = room
```

## Interrupted registry scans

A scan yields its lease between families. Otherwise a thousand serial
upgrades could keep the only connection away from an accepted search
for the entire scan. Distinguish a rejected migration on a working
connection from loss of the transport. The former defers that family.
The latter ends the pass immediately and schedules fresh discovery.
Logging a separate failure per remaining family misidentifies a single
outage as hundreds of broken repositories. Shutdown can interrupt even
a migration wait. Discard its session and use the durable migration
history on the next start.

```agda
data Next : Set where
  advance reconnect stop : Next

next : (shutdown connected : Bool) → Next
next true _ = stop
next false true = advance
next false false = reconnect

liveOnly : ∀ shutdown connected → next shutdown connected ≡ advance → connected ≡ true
liveOnly true connected ()
liveOnly false true _ = refl
liveOnly false false ()

interrupt : ∀ connected → next true connected ≡ stop
interrupt connected = refl
```
