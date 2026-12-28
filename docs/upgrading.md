# Upgrading Muninn

Application upgrades update the three Muninn binaries and apply schema changes
automatically during normal startup/preparation. PostgreSQL or extension upgrades
are a separate operation with their own compatibility requirements.

## Muninn 2.3.1 macOS file monitoring

The indexer now registers recursive worktree roots on macOS. Earlier
versions could exceed the FSEvents path limit by registering each directory
individually. Replace all three binaries, verify they report 2.3.1 and
restart the loaded agent. Check its output paths and [verify automatic
updates](get-started.md#verify-automatic-updates). Reconnect MCP clients.
Existing repository policies, indexes, embeddings and SessionStart
reminders carry over from 2.3.0. No schema migration or reindex is needed
for this patch.

## Muninn 2.3.0 native client reminders

Replace the three binaries together, restart the watcher and reconnect MCP
clients as described below. This release adds no schema, model or index format
changes over 2.2.0. Install the matching skill and follow
[SessionStart setup](claude-code-setup/INSTALL.md#install-the-startup-reminder).
Check each client's existing reminder before making changes. No separate
script or global guidance block is required.

## Muninn 2.2.0 search recovery and ranking

Replace all three binaries together, restart the watcher and reconnect MCP
clients. Allow time for automatic migrations. The public schema gains shared
search slots and mutation receipts. Each family gains vector revisions and
a generation for each chunk. Updating existing chunk tables can take time
and requires a write lock. These migrations preserve stored vectors.

The family migration builds a partial index of unusable vectors. It reads
the chunk table once and can block writes during the build. After startup,
the watcher checks enabled, unpaused families. It schedules missing or
zero-norm vectors marked embedded for repair alongside pending chunks.
When a provider returns no usable signal for a chunk, Muninn can record it
as absent. A provider error leaves work for a later attempt. Check provider
access and usage costs before starting a hosted installation. New or repaired
chunks may send source text to that provider.

The first audit under the new [content rules](configuration.md#searchable-content)
rechecks file metadata and reads files when previous observations cannot
be reused. Changed search text gets new chunks even on a clean checkout.
Allow every linked checkout to publish its view. Old shared versions can
remain until the last reference moves. Chunk counts can fall when large
payloads disappear. There is no manual reindex or SQL cleanup step.
Later restarts can reuse validated scan metadata. Periodic audits still
look for missed filesystem events.

A disconnected search can finish in the watcher. Keep the returned
continuation ID to retrieve the result. For database writes, send the same
mutation ID and arguments when retrying a lost reply. Global settings keep
their existing file format.

The watcher now retries missing knowledge embeddings for enabled, unpaused
families. With a hosted provider this sends the title and body of previously
saved notes that still lack a vector. Review the configured provider before
restarting. See the [audit](../spec/AUDIT.md) for measured performance limits.

## Muninn 2.1.0 stdio compatibility

Replace all three binaries and reconnect each MCP client to launch a new
server process. The [stdio protocol](../spec/Muninn/McpProtocol.lagda.md)
supports the four handshake revisions from 2024-11-05 through 2025-11-25
and the per-request 2026-07-28 revision, including server discovery.
Existing direct scripts can still call tools on a fresh connection.
The transport change requires no database migration or reindex.

## Muninn 2.0.1 watcher fixes

Upgrade all three binaries together and restart the watcher. The first Git
checkout scan rebuilds its in-memory cache. Subsequent five-minute audits
still check for missed changes and reuse unchanged file observations on Unix.
An oversized file stays visible in status and triggers a warning only when
it enters the published oversized set. Upgrading from 2.0.0 requires no
database migration or manual reindex.

## Muninn 2.0.0 structural search

Upgrade all three binaries together. Existing Git checkouts pick up the new
parsers at their next successful reconciliation, which rebuilds the chunks
used to anchor structural results. The previously published
snapshot remains available until the replacement is ready. Confirm the
upgrade by searching for a known symbol and its callers in the intended
checkout. Use the `definition` relation for an exact symbol lookup.

## Clean deployment of 1.4.0

Use an empty Muninn database for the new index. Before switching, record your
registered repositories and their selection policies. Keep any curated notes
you want to transfer. A clean deployment rebuilds code indexes from Git and
the working files.

Follow the database setup in [Getting started](get-started.md). Build the
three 1.4.0 binaries from the matching source with
`nix build .#muninn-static`. Stop the old watcher and reconnect MCP
clients after changing the database target. Re-register the repositories with
their saved policies and start indexing. Verify a full-text and a semantic
query in the intended checkout.

## Earlier upgrades

The worktree structural-snapshot migration adds a table to each prepared family
schema. New linked worktrees publish into it; existing linked AGE graphs remain
readable until those checkouts are reconciled. The first search of a new linked
worktree in an already indexed, enabled family can register and index it directly.

The missing-root migrations add a persisted 60-second absence timer for families
and Git-listed checkouts. The public registry's path constraint now applies only
to active families, so a replacement clone may use the path of a retired family.
Automatic retirement retains the old family's schema and index; explicit removal
is still required to delete them. Reconnect old MCP processes after this upgrade
because their registration SQL predates the changed path constraint.

Use source and binaries from the same release. `releases/latest` selects the
latest published release; use its versioned tag when consulting source or docs
for those binaries.

## Application upgrades

1. Read the target release notes. Record current versions, executable/service
   paths and the actual database target. Preserve the old binaries and take a
   database backup appropriate to the migration effects. Backups/config copies
   can contain private source or credentials; keep them outside the repository.
2. Build or download **all three** matching binaries to a staging directory and
   verify their versions before replacing the installed files. See
   [Building](development.md#building-and-testing).
3. For a coordinated runtime/schema upgrade, stop the indexer and disconnect old
   Muninn MCP processes through their clients. Stopping the indexer alone does
   not stop already-running MCP servers. Preserve the service definition.
4. Replace the binaries at their existing paths. Do not replace the database,
   global connection configuration or unrelated agent settings.
5. Start the new runtime. Public migrations run on normal CLI/daemon/MCP startup;
   family preparation applies pending family-template migrations. No recurring
   external migration script is required. `muninn init` with an existing config
   can explicitly apply public migrations; family preparation handles the
   application schemas.
6. Verify service logs, registered families, saved policies and known-term searches
   in both the primary checkout and a linked worktree. Reconnect the MCP clients
   and check tool availability. Update the [agent guidance](claude-code-setup/INSTALL.md)
   when interfaces or behavior changed. For unattended Codex use,
   reconcile the [Codex permissions for all Muninn tools](claude-code-setup/INSTALL.md#run-all-muninn-tools-without-codex-prompts)
   with the upgraded catalogue and test in a fresh session.

Read-only `config PATH --json`, check and preflight deliberately **do not migrate**;
`schema_not_ready` from them is not permission to edit migration history. Use the
normal preparation/startup route and investigate its error.

Kryzhen skips recorded migration blocks and verifies their identity. Application
migrations commit block by block; later failure can leave earlier blocks applied.
Index creation can take substantial time on existing data. There is no guarantee
that upgrades finish in a minute, that every migration is additive, or that an
older binary is safe against a newer schema.

## Service commands

Linux:

```sh
systemctl --user stop muninn-index
# Replace the binaries after preparation above.
systemctl --user start muninn-index
systemctl --user is-active muninn-index
journalctl --user -u muninn-index -n 50 --no-pager
```

On macOS, locate the loaded plist and check both log paths before stopping
the agent. Preserve existing working paths. If either output is missing or
points to `/dev/null`, follow the [launchd setup](get-started.md#macos-with-launchd)
to create a private log and set both output keys in the existing plist.

```sh
launchctl print "gui/$(id -u)/org.muninn.index" | grep -E 'path =|stdout|stderr'
plist="$HOME/Library/LaunchAgents/org.muninn.index.plist"  # use the actual loaded path
plutil -lint "$plist"
launchctl bootout "gui/$(id -u)/org.muninn.index"
# Replace binaries, then reload the validated plist.
launchctl bootstrap "gui/$(id -u)" "$plist"
launchctl print "gui/$(id -u)/org.muninn.index"
tail -n 30 "$(plutil -extract StandardErrorPath raw -o - "$plist")"
```

For an externally located home, the plist may instead be in `/Library/LaunchAgents`.
Do not remove an existing service definition just to restart it. A CLI-only fix
with no runtime/schema changes need not restart the indexer, but replacing files
does not update already-running processes.

After replacing the macOS binary, verify the daemon's access to protected
repositories as well as its process state. See
[macOS filesystem permissions](get-started.md#macos-access-to-documents-desktop-and-other-protected-locations)
and [automatic-update verification](get-started.md#verify-automatic-updates).
Terminal/MCP search success is not proof that the launchd watcher can read Documents.

## Verify search coverage

Use a freshly connected MCP client after installation or upgrade. Repeat
these checks for the main checkout and each linked checkout you use.
A running service alone cannot establish that the right files are visible.

1. Check `muninn status` and `muninn config /absolute/path/to/checkout --json`.
   Check that the family is enabled, unpaused and free of indexing errors.
   Review watcher logs for failed migrations, unreadable files and provider errors.
2. Call `search_fulltext` for a known identifier. Open the file at the
   returned lines and check the expected declaration. During a Git conflict
   the last published view can remain visible.
3. Call `search_semantic` with a description of that declaration. For
   example, in a checkout with a request validator, use these MCP arguments
   after replacing the path and query with your own.

```json
{"repo":"/absolute/path/to/checkout","query":"validate incoming requests","limit":3}
```

Inspect the returned matches and the completed response's `coverage` object.
If indexing is still in progress, follow the returned continuation first.

| Field | What to check |
| --- | --- |
| `total` | Visible search chunks in this view. Zero warrants a selection and indexing check if you expected code. |
| `usable` | Chunks with usable vectors. |
| `pending` | Chunks eligible for background work, including invalid embedded claims. Check again after the watcher runs. |
| `waiting` | Remaining chunks without a usable vector, including absent results. They count against coverage and are outside automatic backfill. |
| `complete` | True when usable equals total. Check for a nonempty view and relevant hits separately. |

For example, 97 usable chunks, two pending and one waiting give 100 total.
After two successful repairs, coverage is still incomplete at 99 of 100.
If pending work stalls, check watcher and provider errors. For waiting
chunks inspect the relevant text with full-text search and the original
file. A retry of the same search does not schedule absent rows. Do not
delete source files or exclude a file type to raise the percentage.

## Failure and recovery

On a migration/indexing failure, retain the logs and old/new version identities.
Do not edit an applied SQL block, drop the database, create a replacement graph
or relabel migration history to make startup succeed. Retry only after resolving
the actual problem; completed migration blocks remain recorded.

Restoring old binaries alone is a recovery option only when schema compatibility
has been established. Otherwise recovery needs the matching database backup and
configuration, with writers stopped and restoration explicitly planned.

## PostgreSQL or container upgrades

A newer image can change the PostgreSQL major version or AGE/pgvector binaries.
It is **not** a generic `docker pull` / container replacement procedure. Check
server/extension compatibility, the actual container and volume identities,
backup/restore or PostgreSQL upgrade requirements, and other applications sharing
the server. Plan this separately. Preserving a volume alone does not establish
that a new PostgreSQL version can read it safely.
