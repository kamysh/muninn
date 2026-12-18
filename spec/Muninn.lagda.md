# How the Muninn specification fits together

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
import Muninn.CatalogSources
import Muninn.Dispatcher
import Muninn.CLIInterrupt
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
