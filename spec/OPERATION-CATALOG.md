# Operation catalog

`OperationCatalog` is the closed logical inventory of public operations,
lifecycle controls and finite background jobs. Inputs are indexed by operation;
no catalog constructor takes an arbitrary execution script. A search request is
opaque here: matching and ranking are outside the state specification. Local
unsaved editor changes are not modeled as Muninn state.

Each entry maps to an outcome area. The [audit](AUDIT.md) describes which
connections are checked and where a refinement proof is still required.
The CLI generates a fresh UUID for each database change. The editor reuses
it for retries of the same unresolved request. MCP accepts an optional
`mutation_id` and generates one when omitted. For note writes the legacy
`operation_id` remains valid. For `cancel_work` it identifies the work being
cancelled, independently of the cancellation's own UUID. Keep the interface,
locator and arguments unchanged on retry. Global configuration file writes
are excluded. See [MutationReplay](Muninn/MutationReplay.lagda.md).

A mutation carries an internally resolved owner. Operations involving several families
carry all affected family identities. Repository removal needs these owners to
remove repository details while retaining content-free ID markers. Completeness
of the owner set and redaction of shared results remain obligations for the
shared world and each operation (#18, #34 and #51). Family policy inputs include the approved selected-file and
structural-analysis size settings, while global inputs include their defaults,
the interactive-worker reservation and the handoff polling interval. These
settings are not all configurable in the current runtime.

## Current MCP tools

The eight search and knowledge tools below are part of the 24 tools
advertised by the server. Their handlers are in `crates/mcp/src/tools.rs`.
The remaining tools are listed under administration and continuation.

| Catalog | Wire name | Handler |
| --- | --- | --- |
| `searchHybrid` | `search_hybrid` | `search_hybrid` |
| `searchFulltext` | `search_fulltext` | `search_fulltext` |
| `searchSemantic` | `search_semantic` | `search_semantic` |
| `searchStructural` | `search_structural` | `search_structural` |
| `recordKnowledge` | `record_knowledge` | `record_knowledge` |
| `searchKnowledge` | `search_knowledge` | `search_knowledge` |
| `deleteKnowledge` | `delete_knowledge` | `delete_knowledge` |
| `listKnowledge` | `list_knowledge` | `list_knowledge` |

## MCP administration and continuation

The current server advertises and dispatches these names. The administration
handlers are in [admin.rs](../crates/mcp/src/admin.rs).

| Catalog | Wire name |
| --- | --- |
| `inspect` | `inspect_policy` |
| `check` | `check_policy` |
| `apply` | `apply_policy` |
| `inventory` | `preflight_family` |
| `registerFamily` | `register_family` |
| `startFamily` | `start_family` |
| `reindexFamily` | `reindex_family` |
| `pauseFamily` | `pause_family` |
| `resumeFamily` | `resume_family` |
| `cancelWork` | `cancel_work` |
| `inspectStatus` | `inspect_status` |
| `unregisterFamily` | `unregister_family` |
| `forgetRepository` | `forget_repository` |
| `recreateDerived` | `recreate_index` |
| `convert` | `convert_directory` |
| Conversation continuation | `continue_request` (resumable searches and receipt inspection) |

## CLI, editor and background work

`CliLeaf` covers `init`, global `config get/set/unset`, family policy
inspect/check/apply, `preflight`, `add`, `start`, `reindex`, `pause`, `resume`,
`remove`, `status`, and `usage`. Their parser and dispatch are in
`crates/cli/src/main.rs`; family JSON operations are in `crates/cli/src/writes.rs`
and `crates/cli/src/readonly.rs`. Opening a configuration editor is a control;
effectful editor actions are in `TuiEffect`, implemented in `crates/cli/src/tui/`.

`Job` names finite work, including preparation, discovery, reconciliation,
indexing, embedding, cleanup and logging. The current daemon starts
and schedules work in `crates/indexer/src/main.rs` and `crates/indexer/src/watcher.rs`;
indexing is in `crates/core/src/pipeline.rs`. Recovery continues the original request rather than creating a new job identity.
Startup, shutdown, notifications, help, version, tool listing and interruption
are controls. The [source map](Muninn/CatalogSources.lagda.md) assigns
each job to its implementation. Shared workers handle several jobs.

| Work | Implementation |
| --- | --- |
| Preparation | Public migrations, family preparation and graph creation in the core crate |
| Fleet and filesystem | Registry scan in the indexer, watcher batches, Git discovery and checkout observations |
| Publication | Family and selected checkout reconciliation in `worktrees`, with file analysis in `pipeline` |
| Embedding | The vector worker alternates `knowledge::retry_note` and `pipeline::backfill_once`. A failed note stays pending while the cursor advances. |
| Reclamation | `garbage_collect` retains published and prepared versions. `retire_if_missing` handles logical retirement. |
| Handoff and recovery | `store::unlock` releases ownership. The watcher starts `requests::recover` for durable search tickets. |
| Observability | MCP usage recording, log setup and pruning, indexer diagnostic flush |

The catalog does not establish that the above mappings are complete or that
Rust handlers follow the modeled inputs and outcomes. Those checks remain the
existing coverage and correspondence issues.
