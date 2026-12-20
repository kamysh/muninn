# Operation and adapter source inventory

The user approved one semantic contract for equivalent CLI, MCP and TUI intents,
with resumable background jobs registered separately. `CatalogInputs` defines
structural input types; `Catalog` maps closed adapters to their shared intents;
`CatalogSources` assigns every request an independent outcome owner and an
explicit source record. Approved administration wire
names and the continuation entry are implemented as MCP adapters in
`crates/mcp/src/admin.rs`.

This is the closed inventory, not the proof-requiring execution dispatcher.
`sourceRecorded` means that a matching Rust declaration exists, not that its
behavior already satisfies the independent outcome. Semantic input
validation, complete operation proofs and enforced dispatch remain #20, the
individual outcome issues, and #51/#52. Unknown wire names produce no tool ID;
the admission conversation must help the agent select an available operation.

Inputs here use current domain types. Later contracts must refine native path
encoding, complete policy settings (including the agreed size limits), numeric
ranking validity and narrower note scope; this PR does not silently decide
those remaining details or claim their validation is complete. Raw CLI/TUI
settings are lowered to a complete typed replacement before the shared change
request, preserving unspecified settings through the adapter contract.

## Current MCP surface

[The server](../crates/mcp/src/main.rs) advertises 24 tools. The eight below
use the search and knowledge handlers. Five searches enter the admission
path in [requests.rs](../crates/mcp/src/requests.rs). A note outside a
registered family can use direct retrieval. Saved note changes also enter
the request handler, which finishes the change and its receipt together.

| Wire tool | Current implementation | Independent outcome area |
| --- | --- | --- |
| `search_hybrid` | `tools::search_hybrid` | Selected-checkout retrieval and hybrid ranking (#39, #40) |
| `search_fulltext` | `tools::search_fulltext` | Selected-checkout retrieval (#39) |
| `search_semantic` | `tools::search_semantic` | Selected-checkout retrieval and semantic coverage (#36, #39) |
| `search_structural` | `tools::search_structural` | Structural candidates and evidence (#42) |
| `record_knowledge` | `tools::record_knowledge` | Family-scoped knowledge writes (#43) |
| `search_knowledge` | `tools::search_knowledge` | Family-scoped knowledge retrieval (#43) |
| `delete_knowledge` | `tools::delete_knowledge` | Family-scoped knowledge deletion (#43) |
| `list_knowledge` | `tools::list_knowledge` | Family-scoped knowledge listing (#43) |

The transport also handles initialization, listing and calls. Input parsing,
unknown methods/tools, notifications, EOF and malformed requests are admission
or connection lifecycle inputs, not permission to execute an arbitrary script.
The session parser returns JSON-RPC error -32700 for malformed JSON.
Admission errors and errors from executing an admitted tool have separate
response paths in [protocol.rs](../crates/mcp/src/protocol.rs).

## Current CLI leaves

`crates/cli/src/main.rs` defines:

| Current command or variant | Effect implementation / outcome area |
| --- | --- |
| `init KEY=VALUE...`, bare `init` | Bootstrap persistence and database preparation; global TUI for the bare form (#46, #49) |
| `config --global get [KEY]` | Global read, including unset-key behavior (#46, #49) |
| `config --global set KEY=VALUE...`, `unset KEY`, `edit` | Validated global replacement, owner-only temporary file, save then database preparation (#46, #49) |
| `config PATH`, `add PATH` without JSON | Native family editor, separate save and start (#49) |
| `config PATH --json` | `readonly.rs`: current policy inspection (#26, #49) |
| `config PATH --json --check -` | `readonly.rs`: complete candidate validation/preview without saving (#26, #49) |
| `config PATH --json --apply -` | `writes.rs`: revision-guarded policy change and reconciliation (#24, #25, #49) |
| `preflight PATH --json` | `readonly.rs`: cheap inventory without registration, migration or start (#26, #49) |
| `add PATH --json [--input -]` | `writes.rs`: registration with frozen creation policy (#32, #49) |
| `start PATH [--json] [--input -]` | `writes.rs`: guarded explicit first-start authorization and indexing (#35, #49) |
| `reindex PATH`, `reindex --all`, `reindex PATH --detach` | Foreground work, fleet iteration or handoff to daemon; compatible work reuse (#29, #35) |
| `pause PATH`, `resume PATH` | Saved indexing authorization/control (#35) |
| `remove PATH [--yes]` | `removal.rs`, `store::delete_repo`: confirmation and removal scope (#34) |
| `status`, `status PATH` | Fleet/detail status and truthful progress (#47) |
| `usage [--days N]` | Saved MCP usage query (#47) |
| Help/version for all three binaries | Clap-owned metadata output; no index or configuration mutation (#49, #50) |

Raw arguments are not already-valid catalog inputs. Required identities, policy
revision guards, explicit removal intention, page bounds and continuation context
must be checked by admission before an executable request is constructed.

## Current TUI inputs and effects

The family editor separates `Action` from `Confirm`, `Modal` and draft changes
(`tui/mod.rs`; `tui/model.rs`). Its current action set is:
open view, edit field, advanced view, edit more, rules, defaults, select/add rule,
check, save, start, close, back, refresh current, load current and keep draft.
Confirmations cover save, discard, load current, keep draft and remove rule.
Draft actions include removing/reordering a rule, provider selection, text edits,
focus/scroll/help/modal navigation and conflict review.

`tui/backend.rs` exposes load, check, save, start and start-with-progress.
Saving an unregistered draft invokes registration; saving an existing one applies
policy and may associate a checkout. Start invokes guarded indexing separately.
UI cancel/discard does not undo an already committed save.

The global editor (`tui/global.rs`) has field, advanced, save,
cancel, back, add and rule actions, with text/provider/secret/docs/confirmation/
rule modals. It returns an optional draft; `main.rs` owns persistence and
database preparation. Terminal editing inputs and effectful save/start requests
must both be covered; a UI key is not automatically a database operation.

## Startup, background and maintenance work

| Entry point | Work and independent outcome area |
| --- | --- |
| CLI `main`, `handle_init`, global save | Load/create bootstrap, validate settings, prepare intended database (#46, #49) |
| MCP `main.rs` | Bootstrap/logging, connections, public migrations, embedding backend setup, input loop and EOF (#46, #48) |
| MCP `init_logging`, rolling writer, `prune_log_dir` | Owned file logging and periodic retention; preserve foreign files in the configured directory (owned-state inventory records current mismatch) |
| MCP `record_usage` | Optional usage persistence without replacing the successful user result (#47, #48) |
| Search `tools::resolve_worktree`, `worktrees::resolve` | Discover selected checkout, arrange first indexing and continue the request (#32, #38) |
| Daemon `main.rs` | Bootstrap, migration, LISTEN setup, initial scan, notification/poll dispatch and shutdown (#46, #50) |
| `scan_and_dispatch`, `main.rs` | Registry scan, confirmed absence/retirement, pause/authorization checks, watcher eviction/restart, reindex launch (#33, #35, #44, #50) |
| `watcher::watch_repo`, `watch_family` | Debounced filesystem changes, overflow recovery, discovery/Git observation, reconciliation and retry (#30, #31, #32, #50) |
| `pipeline`, `worktrees::reconcile_*` | Accepted file analysis, publication, graph work, pending embeddings and bounded reclamation (#29, #30, #36) |
| `family_store::PreparationConnection`, graph readiness | Family/public migration progress, registration recovery and AGE readiness (#32, #46) |
| `logging::RepeatedEvents` | Periodic summary and final diagnostic flush; no per-family index mutation (#47, #50) |
| Cleanup and continuation | Watcher recovery and MCP continuation use saved requests. The legacy fixed-workset cleanup helper has isolated tests and no production caller. See [audit](AUDIT.md). |

Long-lived service loops must be decomposed into finite catalog operations and
explicit waiting/scheduling; a proof of a tick must not be presented as a proof
that the whole daemon exits. Scheduling/environment assumptions remain explicit.

## Administration and continuation

[The catalog](OPERATION-CATALOG.md) lists the remaining sixteen wire names.
The watcher resumes saved searches. An explicit continuation can also
finish a pending note mutation. Dispatch never authorizes arbitrary SQL.
The [audit](AUDIT.md) distinguishes receipt coverage from source coverage.

## Mechanical MCP catalog check

`scripts/check_mcp_catalog.py` compares the literal advertised tools, dispatch
arms, formal wire names, decoder clauses, intent assignments and source-site
handler identities. It also checks the current initialization, tool-list and
tool-call transport routes. Unsupported source forms, duplicates and mismatches
are rejected. `tests/test_mcp_catalog.py` exercises missing, extra, duplicate,
misrouted and unsupported entries.

The checker validates every advertised and dispatched wire name, including the
administration and continuation adapters in `crates/mcp/src/admin.rs`.
As agreed for #48, proof-carrying operation enforcement and the mandatory gate
belong to #51; Rust effect correspondence remains #52. Matching names and
sites do not claim handler correctness.

## Mechanical CLI and TUI catalog check

`scripts/check_cli_catalog.py` compares the current command and editor enum
variants with the reviewed mappings in `CLI-TUI-COVERAGE.json` and the closed
formal catalog. It checks command arguments, parser attributes, global scope,
startup/help/version and foreground-interrupt routes, plus editor backend
sources and calls. The captured parser attributes are a drift baseline; they
do not prove branch behavior. `tests/test_cli_catalog.py` exercises missing,
extra, duplicate and misrouted entries.

Ctrl-C releases the foreground executor and preserves the obligation for
the watcher. Only explicit pause suspends updates. See
[CLI interruption](Muninn/CLIInterrupt.lagda.md).

## Mechanical daemon job and scheduling check

`scripts/check_daemon_catalog.py` compares all formal job source assignments
with `DAEMON-COVERAGE.json`, verifies recorded definitions, and inventories
startup, notification, polling, watching, discovery, retirement, backfill and
cleanup routes. `tests/test_daemon_catalog.py` exercises missing, extra,
duplicate and misrouted entries.

`DaemonWake` binds a notification or the polling fallback to the same fleet
scan job and states the finite scheduling rules; the listener close waits for
the next poll. Proof-carrying dispatch enforcement belongs to #51 and effect
correspondence to #52.
