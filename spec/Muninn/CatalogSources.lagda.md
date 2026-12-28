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
mcpSite searchHybrid = site mcpTools "search_hybrid_on"
mcpSite searchFulltext = site mcpTools "search_fulltext_on"
mcpSite searchSemantic = site mcpTools "search_semantic_on"
mcpSite searchStructural = site mcpTools "search_structural_on"
mcpSite recordKnowledge = site mcpTools "record_knowledge"
mcpSite searchKnowledge = site mcpTools "search_knowledge_on"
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
controlCoverage manageReminder input = sourceRecorded (site cliMain "main")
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

## Explaining the configuration in use

`muninn config check` answers what this machine will use. It reads one
configuration file and works offline. With a checkout path it also reads
the registered family in one read-only transaction. Creation defaults would
be a misleading answer for an unregistered path, so that lookup fails.
Use preflight to preview registration. The existing JSON candidate check
is separate and still takes its proposed policy from standard input.

A value alone cannot explain a decision. An explicit connection limit of
10 and an omitted limit both allow ten watcher connections across all
families, but only the omitted one follows a future change to the default.
Each row therefore carries its source and an explanation of the units,
scope and conditions under which the value is ignored. For file selection,
show the ordered lists separately. A saved family keeps its captured base
rules even if the global patterns change tomorrow. A later family negation
can undo an earlier match. A merged, sorted list would lose that information.

Database, TLS, credential, cache and MCP settings belong to the machine.
The family owns its name, provider, model, batch size, debounce, size limits
and rules. A local provider fixes the model. Only a matching hosted provider
can use the global API key. Report the selected password source in precedence
order (configuration, nonempty environment, matching password file), never
the password, key, or connection string. Validation failures carry a safe
diagnostic without input text. Validation checks configuration and policy
constraints, not successful authentication to a provider.

```agda
module ConfigurationReport where
  open import Data.Maybe using (Maybe; nothing; just)
  open import Data.List using (_++_)

  data Origin : Set where
    builtIn configured environment passwordFile captured family : Origin

  data Scope : Set where
    machine registeredCheckout : Scope

  reads : Scope → List CliLeaf
  reads machine = globalGet ∷ []
  reads registeredCheckout = globalGet ∷ policyInspect ∷ []

  resolve : ∀ {A : Set} → A → Maybe A → Data.Product._×_ Origin A
  resolve base nothing = builtIn , base
  resolve base (just x) = configured , x

  explicit-even-when-equal : ∀ {A : Set} (x : A) →
    resolve x (just x) ≡ (configured , x)
  explicit-even-when-equal x = refl

  reportRules : Scope → List String → List String → List String → List String
  reportRules machine current saved edits = current
  reportRules registeredCheckout current saved edits = saved ++ edits

  stable-snapshot : ∀ old new saved edits →
    reportRules registeredCheckout old saved edits ≡
    reportRules registeredCheckout new saved edits
  stable-snapshot old new saved edits = refl

  passwordOrigin : ∀ {A : Set} → Maybe A → Maybe A → Maybe A → Maybe Origin
  passwordOrigin (just _) env file = just configured
  passwordOrigin nothing (just _) file = just environment
  passwordOrigin nothing nothing (just _) = just passwordFile
  passwordOrigin nothing nothing nothing = nothing

  data Display : Set where
    visible : String → Display
    protected : Maybe Origin → Display

  record Entry : Set where
    constructor row
    field key meaning : String
          value : Display

  credential : String → String → Maybe String → Maybe String → Maybe String → Entry
  credential k why literal env file =
    row k why (protected (passwordOrigin literal env file))

  literal-is-private : ∀ k why x y env file env′ file′ →
    credential k why (just x) env file ≡ credential k why (just y) env′ file′
  literal-is-private k why x y env file env′ file′ = refl

  data Result : Set where
    invalid : Result
    valid : List Entry → Result

  readReport : ∀ {State : Set} → State → Maybe (List Entry) → Data.Product._×_ Result State
  readReport s nothing = invalid , s
  readReport s (just rows) = valid rows , s

  unchanged : ∀ {State : Set} (s : State) result →
    Data.Product.proj₂ (readReport s result) ≡ s
  unchanged s nothing = refl
  unchanged s (just rows) = refl
```
