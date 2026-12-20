# From an operation to the code that handles it

A source assignment names where to begin checking the operation. Several
operations can share a function. For example, a policy check and a policy
inspection both enter the read-only CLI handler, but only the check consumes
a proposed policy. Counting function names alone would lose that distinction.

The MCP session admits initialization, discovery and notifications before
tool dispatch. A saved search has two routes. A connected caller enters
through its tool and the watcher enters through request recovery. Assigning
recovery to family registration would miss a disconnected caller entirely.

Reclaiming excluded content follows publication. A version still referenced
by another checkout or prepared file must survive. Retirement of a missing
family is logical removal. It does not authorize erasing knowledge or dropping
a schema. These distinctions are why the jobs have separate entries.

```agda
{-# OPTIONS --safe #-}
-- Exhaustive source assignments are not implementation-correspondence proofs.
-- Missing entries stay explicit and cannot be mistaken for runnable handlers.
module Muninn.CatalogSources where

open import Muninn.CatalogInputs
open import Muninn.Catalog
open import Data.String using (String)
open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_,_)

data Source : Set where
  cliMain cliReadonly cliWrites cliRemoval tuiMain tuiBackend tuiGlobal mcpMain mcpRequests mcpProtocol mcpTools mcpAdmin indexerMain watcher diagnostics database familyStore familyPreparation resolver worktrees pipeline store knowledgeStore : Source

path : Source → String
path cliMain = "crates/cli/src/main.rs"
path cliReadonly = "crates/cli/src/readonly.rs"
path cliWrites = "crates/cli/src/writes.rs"
path cliRemoval = "crates/cli/src/removal.rs"
path tuiMain = "crates/cli/src/tui/mod.rs"
path tuiBackend = "crates/cli/src/tui/backend.rs"
path tuiGlobal = "crates/cli/src/tui/global.rs"
path mcpMain = "crates/mcp/src/main.rs"
path mcpRequests = "crates/mcp/src/requests.rs"
path mcpProtocol = "crates/mcp/src/protocol.rs"
path mcpTools = "crates/mcp/src/tools.rs"
path mcpAdmin = "crates/mcp/src/admin.rs"
path indexerMain = "crates/indexer/src/main.rs"
path watcher = "crates/indexer/src/watcher.rs"
path diagnostics = "crates/indexer/src/logging.rs"
path database = "crates/core/src/db.rs"
path familyStore = "crates/core/src/family_store/mod.rs"
path familyPreparation = "crates/core/src/family_store/preparation.rs"
path resolver = "crates/core/src/repo_resolver.rs"
path worktrees = "crates/core/src/worktrees/mod.rs"
path pipeline = "crates/core/src/pipeline.rs"
path store = "crates/core/src/store.rs"
path knowledgeStore = "crates/core/src/knowledge.rs"

record Site : Set where
  constructor site
  field source : Source
        symbol : String

data Coverage : Set where
  sourceRecorded : Site → Coverage


cliSite : CliLeaf → Site
cliSite initAssignments = site cliMain "handle_init"
cliSite globalGet = site cliMain "handle_global_config"
cliSite globalSet = site cliMain "handle_global_config"
cliSite globalUnset = site cliMain "handle_global_config"
cliSite policyInspect = site cliReadonly "run"
cliSite policyCheck = site cliReadonly "run"
cliSite policyApply = site cliWrites "apply"
cliSite preflightJson = site cliReadonly "run"
cliSite addJson = site cliWrites "add"
cliSite startHuman = site cliWrites "start"
cliSite startJson = site cliWrites "start"
cliSite reindexOne = site cliMain "run_foreground_index"
cliSite reindexAll = site cliMain "main"
cliSite reindexDetached = site cliMain "main"
cliSite pausePath = site cliMain "main"
cliSite resumePath = site cliMain "main"
cliSite removeConfirmed = site cliMain "main"
cliSite statusFleet = site cliMain "main"
cliSite statusPath = site cliMain "main"
cliSite usageDays = site cliMain "main"

mcpSite : McpTool → Site
mcpSite searchHybrid = site mcpTools "search_hybrid"
mcpSite searchFulltext = site mcpTools "search_fulltext"
mcpSite searchSemantic = site mcpTools "search_semantic"
mcpSite searchStructural = site mcpTools "search_structural"
mcpSite recordKnowledge = site mcpTools "record_knowledge"
mcpSite searchKnowledge = site mcpTools "search_knowledge"
mcpSite deleteKnowledge = site mcpTools "delete_knowledge"
mcpSite listKnowledge = site mcpTools "list_knowledge"

mcpAdminSite : McpAdministration → Site
mcpAdminSite inspect = site mcpAdmin "inspect_policy"
mcpAdminSite check = site mcpAdmin "check_policy"
mcpAdminSite apply = site mcpAdmin "apply_policy"
mcpAdminSite inventory = site mcpAdmin "preflight_family"
mcpAdminSite registerFamily = site mcpAdmin "register_family"
mcpAdminSite startFamily = site mcpAdmin "start_family"
mcpAdminSite reindexFamily = site mcpAdmin "reindex_family"
mcpAdminSite pauseFamily = site mcpAdmin "pause_family"
mcpAdminSite resumeFamily = site mcpAdmin "resume_family"
mcpAdminSite cancelWork = site mcpAdmin "cancel_work"
mcpAdminSite inspectStatus = site mcpAdmin "inspect_status"
mcpAdminSite unregisterFamily = site mcpAdmin "unregister_family"
mcpAdminSite forgetRepository = site mcpAdmin "forget_repository"
mcpAdminSite recreateDerived = site mcpAdmin "recreate_index"
mcpAdminSite convert = site mcpAdmin "convert_directory"

mcpContinuationSite : Site
mcpContinuationSite = site mcpAdmin "continue_request"

tuiSite : TuiEffect → Site
tuiSite inspectDraft = site tuiBackend "load"
tuiSite previewDraft = site tuiBackend "check"
tuiSite saveNewFamily = site tuiBackend "save"
tuiSite saveExistingPolicy = site tuiBackend "save"
tuiSite startSavedPolicy = site tuiBackend "start"
tuiSite refreshCurrent = site tuiBackend "load"
tuiSite saveGlobalSettings = site cliMain "persist_global"

userCoverage : UserAdapter → Coverage
userCoverage (cliAdapter leaf) = sourceRecorded (cliSite leaf)
userCoverage (mcpAdapter tool) = sourceRecorded (mcpSite tool)
userCoverage (tuiAdapter effect) = sourceRecorded (tuiSite effect)
userCoverage (plannedAdministration admin) = sourceRecorded (mcpAdminSite admin)
userCoverage conversationContinuation = sourceRecorded mcpContinuationSite

jobCoverage : Job → Coverage
jobCoverage preparePublic = sourceRecorded (site database "run_migrations")
jobCoverage prepareFamily = sourceRecorded (site familyPreparation "prepare_family")
jobCoverage prepareGraph = sourceRecorded (site store "ensure_graph")
jobCoverage fleetScan = sourceRecorded (site indexerMain "scan_and_dispatch")
jobCoverage discoverCheckouts = sourceRecorded (site resolver "list_git_worktrees")
jobCoverage observeCheckout = sourceRecorded (site familyStore "record_checkout_observation")
jobCoverage reconcileFamily = sourceRecorded (site worktrees "reconcile_family")
jobCoverage reconcileCheckout = sourceRecorded (site worktrees "reconcile_requested_checkout")
jobCoverage watchBatch = sourceRecorded (site watcher "watch_repo")
jobCoverage analyzeFile = sourceRecorded (site pipeline "index_file")
jobCoverage publishCheckout = sourceRecorded (site worktrees "reconcile_checkout_pass")
jobCoverage embedCode = sourceRecorded (site pipeline "backfill_once")
jobCoverage embedNote = sourceRecorded (site knowledgeStore "retry_note")
jobCoverage reclaimExcluded = sourceRecorded (site worktrees "garbage_collect")
jobCoverage reclaimRetired = sourceRecorded (site familyStore "retire_if_missing")
jobCoverage handoff = sourceRecorded (site store "unlock")
jobCoverage recoverOperation = sourceRecorded (site mcpRequests "recover")
jobCoverage recordUsage = sourceRecorded (site mcpMain "record_usage")
jobCoverage appendLog = sourceRecorded (site mcpMain "init_logging")
jobCoverage pruneLogs = sourceRecorded (site mcpMain "prune_log_dir")
jobCoverage flushDiagnostics = sourceRecorded (site diagnostics "flush_stderr")

mainSite : Binary → Site
mainSite cli = site cliMain "main"
mainSite mcp = site mcpMain "main"
mainSite indexer = site indexerMain "main"

editorSite : Editor → Site
editorSite globalEditor = site tuiGlobal "run"
editorSite familyEditor = site tuiMain "drive"

controlCoverage : (event : Control) → ControlInput event → Coverage
controlCoverage startup binary = sourceRecorded (mainSite binary)
controlCoverage shutdown binary = sourceRecorded (mainSite binary)
controlCoverage help (binary , args) = sourceRecorded (mainSite binary)
controlCoverage version binary = sourceRecorded (mainSite binary)
controlCoverage initializeMcp protocol = sourceRecorded (site mcpProtocol "admit")
controlCoverage listTools input = sourceRecorded (site mcpProtocol "admit")
controlCoverage notification input = sourceRecorded (site mcpProtocol "admit")
controlCoverage openEditor (editor , location) = sourceRecorded (editorSite editor)
controlCoverage interrupt input = sourceRecorded (site cliMain "run_foreground_index")

coverage : Request → Coverage
coverage (user adapter input) = userCoverage adapter
coverage (background job input) = jobCoverage job
coverage (control event input) = controlCoverage event input
coverage (localUi input) = sourceRecorded (editorSite (UiInput.editor input))

-- Owners name the independent contract work, not operation-supplied goals.
outcomeIssues : OutcomeOwner → List ℕ
outcomeIssues connection = 46 ∷ []
outcomeIssues configuration = 24 ∷ 26 ∷ []
outcomeIssues selection = 26 ∷ 27 ∷ 28 ∷ []
outcomeIssues registration = 32 ∷ []
outcomeIssues indexing = 35 ∷ []
outcomeIssues removal = 33 ∷ 34 ∷ []
outcomeIssues retrieval = 38 ∷ 39 ∷ 40 ∷ 41 ∷ []
outcomeIssues structure = 42 ∷ []
outcomeIssues knowledge = 43 ∷ []
outcomeIssues continuation = 20 ∷ 21 ∷ []
outcomeIssues publication = 30 ∷ 31 ∷ []
outcomeIssues artifacts = 29 ∷ 36 ∷ 37 ∷ []
outcomeIssues cleanup = 23 ∷ 24 ∷ 25 ∷ []
outcomeIssues concurrency = 44 ∷ 45 ∷ []
outcomeIssues observability = 47 ∷ []
outcomeIssues interface = 48 ∷ 49 ∷ 50 ∷ []
outcomeIssues metadata = 49 ∷ 50 ∷ []

```

## Every request has a source

The catalog includes local editor events as well as operations that can
persist state. A missing marker cannot inhabit Coverage. Deleting a case
makes Agda reject the corresponding total function. This checks the domain
of the mapping. The Rust source checks separately inspect the destinations.

```agda
open import Data.Product using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

located : ∀ request → Σ Site (λ s → coverage request ≡ sourceRecorded s)
located request with coverage request
... | sourceRecorded s = s , refl
```
