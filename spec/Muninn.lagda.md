# How the Muninn specification fits together

Start with [the eight application goals](Muninn/Purpose.lagda.md).
[Source inventory](Muninn/SourceInventory.lagda.md) sets the coverage
denominator. [Service](Muninn/Service.lagda.md) proves that the lower-level
rules imply all eight goals. [Dispatch](Muninn/Dispatcher.lagda.md) checks
whole histories, including interruption and idle time.

Checking this file checks the imported model. The imports bring together
contracts for repository identity, policy, file selection, indexing, search,
and recovery. The [reading guide](../SPEC-READING-GUIDE.md) starts from an
operation and points to its model, implementation, and verification.

A successful check establishes the stated Agda laws under their premises. The
runtime still has to supply evidence about Git, PostgreSQL, and the actual
request. See [the implementation boundary](README.md).

```agda
{-# OPTIONS --safe #-}
-- spec/Muninn.agda
-- Formal specification for the Muninn indexed code search MCP server.
-- This top-level module re-exports all sub-specifications so that importers
-- get the full specification in one open.
--
-- Sub-modules:
--   Muninn.Float        — postulated IEEE 754 Float operations
--   Muninn.AdvisoryLock — (--safe) the index mutex: advisory lock + preempt signal
--   Muninn.IndexFsm     — (--safe) index lifecycle FSM + configure decision
--   Muninn.Types        — core domain types (Chunk, Repo, …)
--   Muninn.Graph        — symbol kinds, structural edges, and per-repo graph
--   Muninn.Worktree     — immutable baselines, sparse overrides, file reuse
--   Muninn.FileMap      — file updates and minimal-overlay normalization laws
--   Muninn.Schema       — family pairs, application migrations and independent AGE readiness
--   Muninn.GraphMembership — explicit selected-edge membership and visibility
--   Muninn.Storage      — pair ownership, checkout isolation, artifact lifetime
--   Muninn.Index        — legacy/proposed daemon dispatch, validity (re-exports IndexFsm)
--   Muninn.Embeddings — EmbeddingBackend, EmbeddingDimension, RepoDimMatchesBackend
--   Muninn.Config     — bootstrap, database family policy, DimFrozen, resolution
--   Muninn.Cli        — CLI command AST, argument constraints, pre/postconditions
--   Muninn.Knowledge     — KnowledgeItem, validity invariants, family scoping
--   Muninn.Concurrency   — advisory-lock mutex (re-exports AdvisoryLock), watcher eviction
module Muninn where
import Muninn.Purpose
import Muninn.WatchResources

import Muninn.SymlinkTraversal
import Muninn.SymlinkSelection
import Muninn.Connection
import Muninn.ExclusionAcceptance
import Muninn.IndexFileLimits
import Muninn.Continuation
import Muninn.FirstSearch
import Muninn.StagedContent
import Muninn.ReusePolicy
import Muninn.IncrementalIdentity
import Muninn.IncrementalObservation
import Muninn.IncrementalStructure
import Muninn.IncrementalPublication
import Muninn.IncrementalWorktree
import Muninn.IncrementalEventual
import Muninn.AuditReuse
import Muninn.McpProtocol
import Muninn.IndexWorkControl
import Muninn.FairScheduling
import Muninn.StatusReport
import Muninn.LockOwnership
import Muninn.Retirement
import Muninn.RepositoryRegistration
import Muninn.RepositoryIdentity
import Muninn.RepositoryRemoval
import Muninn.SharedResultRemoval
import Muninn.RemovalOutcome
import Muninn.ApplicationWorld
import Muninn.KnowledgeState
import Muninn.ProfileRecreation
import Muninn.NoteRequests
import Muninn.RequestState
import Muninn.Dialogue
import Muninn.OperationCatalog
import Muninn.DatabaseResumption
import Muninn.DatabaseStartup
import Muninn.Database
import Muninn.Recovery
import Muninn.GeneralRecovery
import Muninn.Workset
import Muninn.PublicationVisibility
import Muninn.ViewPublication
import Muninn.CurrentReader
import Muninn.StoredPolicy
import Muninn.PolicyCleanupBatch
import Muninn.PolicyCleanupWorkerVerified
import Muninn.GlobMatching
import Muninn.GlobLexing
import Muninn.GlobRanges
import Muninn.GlobTokens
import Muninn.GlobBody
import Muninn.RulePatterns
import Muninn.RuleScope
import Muninn.OrderedSelection
import Muninn.StrictGlob
import Muninn.PolicyRuleAdmission
import Muninn.GitIgnore
import Muninn.GitDiscovery
import Muninn.InclusionTraversal
import Muninn.IndexSelection
import Muninn.AdmittedSelection
import Muninn.ViewReplacement
import Muninn.SnapshotPreparation
import Muninn.PublishedViews
import Muninn.OwnedState
import Muninn.Catalog
import Muninn.McpAnnotations
import Muninn.CatalogSources
import Muninn.CheckoutProjection
import Muninn.Dispatcher
import Muninn.IndexScope
import Muninn.SearchScheduler
import Muninn.SearchStore
import Muninn.SearchOwnership
import Muninn.NativeSearch
import Muninn.AdmissionProof
import Muninn.RegistryProof
import Muninn.ReferenceSearch
import Muninn.Capacity
import Muninn.SearchContinuation
import Muninn.SearchQuality
import Muninn.ReleaseBudget
import Data.Nat
import Muninn.CLIInterrupt
import Muninn.NoteRepair
import Muninn.FamilyStatus
import Muninn.MutationReplay
import Muninn.DaemonWake
import Muninn.PolicyCleanupFollowupRun
import Muninn.PolicyCleanupParentContinue
import Muninn.PolicyCleanupScheduledContext
import Muninn.PolicyCleanupScheduledRun
import Muninn.Dialogue
import Muninn.RequestIdentity
import Muninn.ReceiptLedger
import Muninn.RequestAdmission
import Muninn.CleanupAdmission
import Muninn.CleanupResumption
import Muninn.ReaderRelease
import Muninn.ReaderReleaseCleanup
import Muninn.CleanupLoop
import Muninn.ExclusionRecovery
import Muninn.CleanupFinalization
import Muninn.CleanupScheduling
import Muninn.RecordAllocation
import Muninn.CleanupAlignment
import Muninn.CleanupHistory
import Muninn.CleanupCompletion
import Muninn.CleanupProgress
import Muninn.CleanupEffects
import Muninn.ExclusionClassifier
```

## Which publication rules apply

The older design advanced a shared base and adjusted sibling overlays to keep
their visible files stable. Muninn 1.4.0 switched to an independently published
view for each checkout, with compatible immutable records shared underneath.
That choice lets one checkout publish without rewriting any sibling view.

The aggregate checks both models because some proofs still use the earlier
representation. For ordinary worktree admission, publication, and reads, use
[checkout publication](Muninn/CheckoutPublication.lagda.md). The
[moving-base model](Muninn/ContentPublication.lagda.md) and
[serialized maintenance model](Muninn/SerializedMaintenance.lagda.md)
describe the older obligations and explain which guarantees carry forward.

```agda
import Muninn.ContentPublication
import Muninn.CheckoutPublication
import Muninn.ContentViews
import Muninn.GenericFileMap
import Muninn.RetrievalNumerics
import Muninn.RetrievalText
import Muninn.RetrievalSelection
import Muninn.RetrievalCorpus
import Muninn.Retrieval
import Muninn.StructuralSearch
import Muninn.ExclusionOutcomes
import Muninn.SerializedMaintenance -- pre-1.4.0 admission model

open import Muninn.Float        public
open import Muninn.AdvisoryLock public
open import Muninn.IndexFsm     public
open import Muninn.Types        public
open import Muninn.Worktree     public
open import Muninn.FileMap      public
open import Muninn.Graph        public
open import Muninn.Schema       public
open import Muninn.GraphMembership public
open import Muninn.Storage      public
open import Muninn.Index        public
open import Muninn.Embeddings   public
open import Muninn.Config       public
open import Muninn.Policy       public
open import Muninn.Registration public
open import Muninn.Cli          public
open import Muninn.Knowledge    public
open import Muninn.Concurrency  public
```

## What every dispatch must establish

The theorem ranges over all registered requests, reference observations,
systems and raw paths. The caller supplies a dispatch, never a separate
claim that the eight goals hold. The dispatcher requires system-wide
evidence before constructing any dispatch.

```agda
module Guarantees sources reference readView observe system where
  module D = Muninn.Dispatcher.Machine sources reference readView observe system
  module P = Muninn.Purpose

  application : ∀ {limits path tick request} →
    D.Dispatched limits path tick request → P.Purpose limits reference (D.trace path)
  application = D.enforced

  includingSilence : ∀ {limits} → D.Certified limits →
    ∀ path → D.Raw path → P.Purpose limits reference (D.trace path)
  includingSilence = D.everyExecution
```

### One failing path is enough

A counterexample on any raw path rules out dispatch on **every** path of
the same system under the same contract. A successful retry cannot erase
an earlier violation. In particular, a vector for a continuously eligible
passage with available dependencies cannot remain missing forever.
The first theorem about vectors produces a finite recovery time on every
path. The second checks a fixed deadline on a measured path. The passage
is chosen from the source scan, including when its database row is missing.

```agda
  import Data.Empty as Empty
  import Data.Nat as N
  import Data.Maybe as M
  import Data.List.Membership.Propositional as Member
  import Relation.Binary.PropositionalEquality as Eq
  import Muninn.SourceInventory as I

  excludesDispatch : ∀ {limits bad} → D.Raw bad →
    (P.Purpose limits reference (D.trace bad) → Empty.⊥) →
    ∀ {path tick request} → D.Dispatched limits path tick request → Empty.⊥
  excludesDispatch {bad = bad} raw fails (D.read _ _ certified _ _) =
    fails (includingSilence certified bad raw)
  excludesDispatch {bad = bad} raw fails (D.run _ certified _ _) =
    fails (includingSilence certified bad raw)

  open import Data.Product using (Σ; _×_; _,_)

  vectorEventually : ∀ {l} → D.Certified l → ∀ path → D.Raw path →
    ∀ a c → Σ N.ℕ λ b → (a N.≤ b) × (∀ u f n → b N.≤ u →
      P.Stable reference c a u →
      I.Selected (sources c (P.Reference.revision reference u c)) f →
      n Member.∈ I.Source.passages f →
      P.During a u (λ x → P.Reference.obstacle reference x c (I.key P.vector n) Eq.≡ M.nothing) →
      P.View.item (readView (path u) c) (I.key P.vector n) Eq.≡ P.ready)
  vectorEventually certified path raw a c
    with P.Recovery.repairs (P.Purpose.m5 (includingSilence certified path raw)) a c
  ... | b , later , repaired = b , later , λ u f n elapsed stable selected occurrence clear →
    repaired u _ elapsed stable
      (I.Binding.includes (D.Certified.inventory certified) c _ _
        (I.vectorOf f n selected occurrence)) clear

  vectorDue : ∀ {l} → D.Certified l → ∀ path → D.Raw path →
    P.Performance l reference (D.trace path) →
    ∀ a b c f n →
    (a N.+ 300000 N.+ P.Limits.build l N.+ P.Limits.repair l) N.≤ b →
    P.Stable reference c a b →
    I.Selected (sources c (P.Reference.revision reference b c)) f →
    n Member.∈ I.Source.passages f →
    P.During a b (λ u → P.Reference.obstacle reference u c (I.key P.vector n) Eq.≡ M.nothing) →
    P.View.item (readView (path b) c) (I.key P.vector n) Eq.≡ P.ready
  vectorDue certified path raw score a b c f n due stable selected occurrence clear =
    P.Performance.repairs score
      a b c _ due stable
      (I.Binding.includes (D.Certified.inventory certified) c _ _
        (I.vectorOf f n selected occurrence)) clear
```

## Local release evaluation

Use the same evidence and limits for all queries, including those resumed
after publication. The admission proofs need no assumption that the
registry works. Construct the certificate from the [transition proof](Muninn/RegistryProof.lagda.md)
for the supplied system. Check the measured workload separately. An implementation cannot provide its own reference
page, vector denominator or queue length to this evaluation.

Check [admission and deadline accounting](Muninn/AdmissionProof.lagda.md)
against the [committed ticket](Muninn/SearchStore.lagda.md). Execution
does not depend on passing a benchmark. A search saved after the
deadline must still produce an answer unless removal intervenes. The
same execution fails release qualification. The result keeps the universal
guarantee available even when there is no passing measurement. The release
check requires a real path of this system with its own observations.

```agda
module LocalRelease (facts : Muninn.ReferenceSearch.Evidence)
                    (environment : Muninn.Purpose.Reference)
                    (backlog : Data.Nat.ℕ) readView external registry initialWorld adapter plan where
  module P = Muninn.Purpose
  module B = Muninn.ReleaseBudget
  module W = B.Workload facts environment
  module R = W.Comparison
  module Certification = Muninn.RegistryProof.Local facts environment backlog readView external registry initialWorld adapter plan
  system = Certification.Proof.system
  observe = Certification.Proof.observe
  module D = Muninn.Dispatcher.Machine (Muninn.ReferenceSearch.Evidence.scans facts)
    R.reference readView observe system
  module G = Guarantees (Muninn.ReferenceSearch.Evidence.scans facts)
    R.reference readView observe system

  -- Exercise the dispatcher even if the release score is a failure.
  module Execution (steps : Certification.Proof.Induction) (path : D.History) (raw : D.Raw path) where
    module Checked = Certification.Proof.Prefix steps path raw
    open Checked.A public using
      (complete; lateCommit; resume; isolation; coverage; retrieval; freshness; recovery; economy; honest)
    open Checked public using (lateRejects)

  module Result (steps : Certification.Proof.Induction) where
    module Verified = Certification.Apply steps
    guarantee : ∀ path → D.Raw path →
      P.Purpose (B.limits backlog) R.reference (D.trace path)
    guarantee = Verified.allEight

    qualify : ∀ (study : Muninn.SearchQuality.Plan) path → D.Raw path →
      B.Qualification study (B.limits backlog) R.reference (D.trace path) →
      (∀ mode → P.Witness R.reference (D.trace path) mode) → D.Release study (B.limits backlog)
    qualify study path raw score demos = record
      { accepted = Verified.certificate ; path = path ; raw = raw
      ; measured = score ; demonstrates = demos }
```
