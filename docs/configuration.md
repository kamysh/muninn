# Configuration reference — 2.2.0

## Two scopes

| Location | Purpose | Interface |
| --- | --- | --- |
| `~/.config/muninn/config.toml` | Database connection, embedding credentials/cache, global knowledge embeddings, logging, defaults for new families and unbound registrations | `muninn init`, `muninn config get/set/edit/unset --global` |
| Family schema in PostgreSQL | Name, ordered file-selection rules, embedding profile/batch size and watcher debounce, shared across linked worktrees | `muninn config PATH` TUI or `--json` |

New repositories begin with a **snapshot of global settings**: embedding provider,
supported model and request size, watcher change delay, and global file-selection
rules. Shipped file rules run first, followed by the captured global rules, then
repository-specific rules. The TUI shows inherited global patterns alongside custom rules and marks edited
values. Existing saved snapshots are shown separately from the current global
patterns, which are a reference for new repositories. Older snapshots without
source labels show the full saved default list without guessing provenance.
The snapshot is captured when configuration opens and saved at registration;
later global edits do not change that draft or any already-saved repository.
Connection settings, credentials and machine-local cache paths remain global.
Inspect `policy`, `defaults`, `effective_policy`, `global_defaults` and
`capabilities` to see the selected values and current reference defaults.

Global changes do not rewrite existing family policies. Policy/default history
is stored in the database.

## Check the settings in use

Run `muninn config check` to validate the global file without connecting to
PostgreSQL. Run `muninn config check /path/to/checkout` to inspect a registered
family using one read-only database snapshot. Neither command runs migrations,
registers a directory, changes settings or contacts an embedding provider.

Each setting has a value, a source in brackets and a short explanation. For
example, `database.max_connections = 10  [built-in default]` means that one
watcher shares ten connections across all its repositories. Setting the value
explicitly to 10 changes the label to `[config.toml]`. Environment variables
and password files are identified when selected. Passwords, connection
strings, API keys and private key paths are hidden.

Read each rule list from top to bottom. For a registered checkout, the saved
defaults come first, then the family's additions. A later `!keep.rs` can
undo an earlier exclusion of that file. Use `muninn preflight PATH --json`
to preview a directory without a saved family. To validate a proposed policy
from stdin, keep using `muninn config PATH --json --check -`.

An invalid file, invalid policy or failed lookup returns a nonzero exit code.
A successful check does not establish provider access. A missing hosted API
key is reported separately because indexing can run without embeddings.

## Global bootstrap

```sh
muninn init database.host=localhost database.port=5432 \
  database.dbname=muninn database.user=muninn embeddings.backend=local
```

Use `muninn init`, `muninn config --global`, or `muninn config edit --global`
to create or edit global settings in the TUI. Focused-setting explanations stay in a labelled bottom region, separated from
the scrolling settings and above Save/Cancel. Press `?` for the complete focused
explanation; while editing a value, PgUp/PgDn scroll its help. Ordered rule editing
and masked API-key controls are built in. Save validates and writes the
file, then connects to prepare the configured database; a connection failure
leaves the saved file available for correction. Cancel leaves the file unchanged
and does not connect. Assignment-based init and global set/get/unset remain
available for automation. Global getters do not run migrations. The config file is written with mode `0600` because it can contain API keys.
Running daemon and MCP processes read global configuration at startup; restart
the daemon and reconnect MCP clients after changing connection, credential or
logging settings. Repository configuration reloads globals when opened or rescanned.

A complete minimal local config is:

```toml
[database]
host = "localhost"
port = 5432
dbname = "muninn"
user = "muninn"

[embeddings]
backend = "local"
batch_size = 64

[watcher]
debounce_ms = 300
```

`[database]`, `[embeddings]` and `[watcher]` are required when writing the file
manually. `[index]` and `[mcp]` are optional. Unknown keys are rejected.

### Database connection

Required fields are `host`, `port`, `dbname`, `user`; `host` may be a PostgreSQL
Unix-socket directory. Password precedence is optional `database.password`,
nonempty `PGPASSWORD`, then the first matching password-file entry.
The file is selected by optional `database.pgpassfile`, then `PGPASSFILE`, then
`~/.pgpass`. Files must be owner-only; escape colons and backslashes in every
field. Quotes and spaces are literal. See [credentials and TLS](database-connections.md)
for examples and the complete policy.

| Optional field | Current behavior |
| --- | --- |
| `connect_timeout` | Connection timeout in seconds; family preparation supplies 10 seconds when omitted |
| `application_name` | Regular connections use it unless a caller supplies its own name; listener/preparation use dedicated names |
| `password`, `pgpassfile` | Optional literal password and explicit password-file path |
| `ssl_mode` | Default `prefer`; `disable` uses plaintext; `allow` tries plaintext then TLS on server rejection; `require` requires encryption; `verify-ca` also verifies trust; `verify-full` also verifies hostname |
| `ssl_root_cert` | Optional PEM CA bundle replacing native system trust |
| `ssl_client_cert`, `ssl_client_key` | PEM certificate chain and matching unencrypted PKCS#8 private key; supply both |
| `max_connections` | Maximum number of PostgreSQL sessions for one `muninn-index` process. Defaults to 10. Use a positive integer. A limit of 1 serializes database work, including search recovery. Separate CLI and MCP processes use their own connections. |
| `dsn_override` | Accepted by the config type and ignored by the connection builder. |

`require`, `verify-ca` and `verify-full` refuse servers without TLS. All connection
paths, including listeners, preparation, locks and cancellation, share this policy.
Use `verify-full` with the appropriate CA for a remote database. The optional
[SSH tunnel recipe](own-database.md#remote-database-through-ssh) remains available.

### Embeddings and credentials

| Backend | Family model field | Dimensions | Credentials |
| --- | --- | --- | --- |
| `local` | `null` in JSON; runtime uses `minishlab/potion-base-32M` | 512 | None |
| `voyage` | `"voyage-code-3"` | 1024 | Global `embeddings.api_key` for Voyage |
| `openai` | `"text-embedding-3-small"` | 1536 | Global `embeddings.api_key` for OpenAI |

Global `embeddings` accepts `backend`, optional `model`, optional `api_key`,
optional local `cache_dir`, and required `batch_size`. The local model is fixed;
a global model string does not choose a different local model. First use downloads
weights if absent; cached local embeddings require no provider API.

For a hosted profile, set matching global backend/model and its API key in the
owner-only config, then select that family profile. The runtime reuses the global
API key only when its backend matches the family backend; there is no per-family
credential store or simultaneous multi-provider key map. Global embeddings also
serve curated knowledge. Hosted requests send source chunks and query text to
the provider.

### Changing an embedding profile

Ordinary policy changes cannot replace a registered family's backend, model
or vector dimensions. The guarded MCP tool `recreate_index` accepts a new
profile and clears derived index data, including old note vectors. Authored
notes survive. Review the family, new provider, data transfer and rebuild cost
before authorizing that operation. Routine upgrades and invalid-vector
recovery use the existing profile and require no recreation.

`muninn remove PATH` uses the registered path displayed by `muninn status`.
Its confirmation names the repository and includes all indexed worktrees in the
removal scope. An empty answer, No, or end of input cancels before waiting for
indexing or asking the indexer to yield. An unregistered path has nothing to remove.

## File selection

Metadata preflight does not consult Git ignore files. Runtime Git indexing
honors them and allows explicit Muninn inclusions to override them. Rules
classify paths as:

- **Excluded:** no chunks or embeddings.
- **Tier 1:** searchable text and eager embeddings.
- **Tier 2/vendor:** searchable text, initially deferred embeddings.

The shipped exclusions include `.git/`, minified JS/CSS, source maps, snapshots
and selected lockfiles. Vendor defaults include `node_modules`, vendor/virtualenv
paths and common build/cache directories. Build output is therefore not generally
excluded. The exact frozen lists are returned in `.data.defaults.index`.
`.git` metadata is excluded by the walker independently of configurable rules;
non-text and oversized files can also be skipped during indexing.

Family `index.exclude` and `index.vendor` arrays extend frozen defaults in order;
last matching rule wins within an axis, `!pattern` negates, and exclusion takes
precedence over vendor classification. Parent-directory pruning matters: to
reinclude a child, its parent must also be traversable. Check the effective rules
and preflight after editing.

Choose rules according to what you need searchable. Excluding dependencies can
be appropriate; keeping their source as vendor can also be useful. Do not assume
that all dependency/build files are valuable or that vendor classification makes
indexing free. Vendor text is available to full-text search while the
watcher fills pending vectors. Hybrid ranking scales vendor scores to 30%
of their original value. Semantic matches require a usable vector.

Global `[index].exclude` and `.vendor` are captured into a new family's frozen
default rules and remain runtime defaults for unbound registrations. Later global
edits do not replace an existing family's snapshot or saved policy.
Use the family TUI or JSON interface to change selection.

### Searchable content

Selection determines which files Muninn may read. The reader stops on a
NUL byte, invalid UTF-8 or a size limit violation. It reuses a 4 KiB buffer
and can read multiple blocks to decide. A binary file with a text-like
prefix can therefore require more than one read.

For accepted text, Muninn parses the original source and prepares a separate
view for full-text search and embeddings. The following rules apply to the
content regardless of filename or provider. They add no extension exclusions.

- Long, diverse Base64-like values in quotes, embedded data URIs and
  standalone encoded lines can be omitted starting at 2,048 characters.
  A short string or an ordinary hexadecimal digest stays searchable.
- In quoted values and certain delimited fields, a run of 4,096 or more
  copies of one ASCII letter or digit is omitted. A label beside it survives.
- A line containing only spaces, tabs and zero-width spaces loses the
  invisible padding. A zero-width space inside visible text remains.

Each omitted span becomes one space. Line numbers stay aligned with the
source. A payload-only file can have no search chunks. These rules are
heuristics. To inspect an encoded literal, open the original file. They
provide no protection against sending secrets to a hosted provider.
See the [exact predicates](../spec/Muninn/IndexFsm.lagda.md).

## Inspect, check, save, start

```sh
muninn config /path/to/checkout --json
muninn preflight /path/to/checkout --json
muninn config /path/to/checkout
```

For an unregistered path use preflight to obtain creation defaults; inspect
reports `not_registered`. Preflight is a bounded metadata scan (currently two
seconds or 100,000 entries). Counts may be lower bounds; it does not read file
contents, parse, embed, or guarantee runtime cost. Advice and candidate exclusions
are suggestions, not applied changes.

The [shared skill](claude-code-setup/skill/SKILL.md#configure-with-json) contains
complete JSON initial/check/apply/start requests. Requests are not configuration
files. Check validates without saving. Apply replaces a complete policy with
family/revision guards. Policy saves can reconcile an already-enabled family.
Registration or saving an unstarted family does not start it; `start` or the
TUI's explicit Start indexing action does. A first start can download a model and
perform substantial indexing.

`watcher.debounce_ms` is part of family policy. File selection and policy are
shared across linked worktrees; preflight inventories only the selected checkout.

## MCP settings

`[mcp].record_usage` defaults to `true`; `muninn usage --days N` reads aggregate
call counts. `[mcp.logging]` accepts:

| Key | Default |
| --- | --- |
| `enabled` | `true` |
| `dir` | `"~/.local/state/muninn/mcp"` |
| `retention_days` | `7` |
| `prune_interval_hours` | `24` |

The MCP process reads global settings at startup. Reconnect it to load changed
settings; restarting only the indexer does not reload existing MCP clients.
