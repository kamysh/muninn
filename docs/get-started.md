# Get started with Muninn 2.3.1

This is the human procedure for a **new installation**. For an existing install,
start with [Upgrading](upgrading.md); do not create a replacement database.
Agents use [AGENTS.md](../AGENTS.md) for the automation sequence and this guide
for the shared platform commands.

A working installation needs a database with the required extensions, all three
binaries, global connection configuration, an enabled family with a completed
index, a running watcher, and an MCP connection in your chosen client. A binary
on PATH or an MCP registration alone does not verify the whole installation.

## 1. Choose the database and client

You need Git, a shell, a PostgreSQL client (`psql`), and Codex, Claude Code or
another client that can launch a local stdio MCP process. The recommended database
is [postgres-ai](https://github.com/kamysh/postgres-ai), used through Docker in
this guide. It supplies compatible PostgreSQL, pgvector, AGE and pgcrypto together.
You can reuse an existing postgres-ai instance. Assembling those prerequisites
yourself is an [advanced, non-recommended alternative](own-database.md).

The examples use container `postgres-ai`, volume `muninn_data`, host `localhost`,
port `5432`, and database/role `muninn`. Check `docker ps -a` and local listening
ports before creating anything. Reuse a suitable existing container if desired,
but keep the Muninn database/role distinct from other applications such as Mimir.
Choose different names/ports when needed and carry them through every command.

## 2. Prepare a new database

Only for a new container:

```sh
docker run -d \
  --name postgres-ai --restart always \
  -p 127.0.0.1:5432:5432 \
  -v muninn_data:/var/lib/postgresql/data \
  kamysh/postgres-ai:latest
```

Wait for readiness, then verify:

```sh
docker exec postgres-ai psql -U postgres -d postgres -c 'SELECT 1'
```

This image initializes extensions in `template1` for new databases. Reusing an
old volume does not rerun initialization: check extensions in the actual Muninn
database after creation. The image's server configuration preloads AGE.

For a **new** Muninn role, choose a password and add its entry to `~/.pgpass`:

```text
localhost:5432:muninn:muninn:YOUR_PASSWORD
```

Generate a fresh password with `openssl rand -hex 32`, or use an existing password:
escape colons and backslashes in each `.pgpass` field; quotes and spaces are
literal. The setup helper also accepts `PGPASSWORD` and `PGPASSFILE`.
Edit the file without overwriting entries for other databases, and run:

```sh
chmod 600 "$HOME/.pgpass"
```

From a source checkout, use the setup files at its root. Once v2.3.1 is
published, you can also download the matching setup files.

```sh
mkdir -p "$HOME/.local/share/muninn"
curl -fL https://github.com/kamysh/muninn/archive/refs/tags/v2.3.1.tar.gz \
  | tar -xz -C "$HOME/.local/share/muninn"
cd "$HOME/.local/share/muninn/muninn-2.3.1"
```

From this directory, run the helper after reviewing
its arguments. It creates a missing role/database, sets the role password and
grants AGE access; it does not install missing extensions:

```sh
bash muninn-setup/create-db-user.sh \
  --container postgres-ai --host localhost --port 5432 \
  --user muninn --db muninn
```

For an existing role, verify its credentials/ownership before using a helper
that can reset its password. Verify the actual target as the application user:

```sh
psql -X -h localhost -p 5432 -U muninn -d muninn -c '\conninfo'
psql -X -h localhost -p 5432 -U muninn -d muninn \
  -c 'SELECT extname, extversion FROM pg_extension ORDER BY extname;'
```

`age`, `vector` and `pgcrypto` must be present. See [own database](own-database.md)
for missing extensions, preload and privilege setup.

## 3. Install matching binaries

For an existing installation, use [Upgrading](upgrading.md) before replacing
any files. For a new installation, [build this checkout](development.md#building-and-testing)
or use the release archive once v2.3.1 is published. Run the following in
a temporary directory. The checksum must pass before extraction.

```sh
(
  set -eu
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)  TARBALL=muninn-linux-amd64.tar.gz ;;
    Linux-aarch64) TARBALL=muninn-linux-arm64.tar.gz ;;
    Darwin-arm64)  TARBALL=muninn-darwin-arm64.tar.gz ;;
    *) echo "See the source-build instructions for this platform" >&2; exit 1 ;;
  esac
  url="https://github.com/kamysh/muninn/releases/download/v2.3.1"
  curl -fL "$url/$TARBALL" -o "$TARBALL"
  curl -fL "$url/$TARBALL.sha256" -o "$TARBALL.sha256"
  case "$(uname -s)" in
    Darwin) shasum -a 256 -c "$TARBALL.sha256" ;;
    Linux) sha256sum -c "$TARBALL.sha256" ;;
  esac
  mkdir -p "$HOME/.local/bin"
  tar -xzf "$TARBALL" -C "$HOME/.local/bin" muninn muninn-index muninn-mcp
  chmod +x "$HOME/.local/bin/muninn" "$HOME/.local/bin/muninn-index" "$HOME/.local/bin/muninn-mcp"
)
```

**macOS only — quarantine flag.** macOS adds a quarantine attribute to files downloaded via a *browser*, which blocks them from running. If you downloaded the archive with a browser, remove it:

```bash
xattr -d com.apple.quarantine ~/.local/bin/muninn ~/.local/bin/muninn-index ~/.local/bin/muninn-mcp
```

`curl` downloads do **not** set this attribute, so the command above is unnecessary if you used the `curl` snippet.

Put `~/.local/bin` on PATH in your shell startup file if necessary:

```sh
export PATH="$HOME/.local/bin:$PATH"
muninn --version
muninn-index --version
muninn-mcp --version
```

All three should report the intended version (2.3.1 for this tree).

## 4. Bootstrap the global configuration

This local-backend example needs no embedding API key:

```sh
muninn init database.host=localhost database.port=5432 \
  database.dbname=muninn database.user=muninn embeddings.backend=local
muninn status
```

`init` writes `~/.config/muninn/config.toml` with owner-only permissions and runs
public migrations after Save. With no assignments it opens the TUI for creation
or editing; `muninn config --global` opens the same form. Cancel preserves the
existing file and does not connect to the database. Credentials and runtime
settings belong here, while family policies are stored in the database.

For hosted embeddings, see [Configuration](configuration.md). Hosted embedding
requests include source chunks. The local model is downloaded on first use;
subsequent embedding work can run offline when cached.

## 5. Run the watcher

### Linux with systemd

Create the directory, then save the unit below as
`~/.config/systemd/user/muninn-index.service`:

```sh
mkdir -p "$HOME/.config/systemd/user"
```

```ini
[Unit]
Description=Muninn indexer daemon
After=network.target

[Service]
Type=simple
ExecStart=%h/.local/bin/muninn-index
Restart=on-failure
RestartSec=5
Environment=RUST_LOG=info

[Install]
WantedBy=default.target
```

Then:

```sh
systemctl --user daemon-reload
systemctl --user enable --now muninn-index
systemctl --user is-active muninn-index
journalctl --user -u muninn-index -n 30 --no-pager
```

This is a user service; whether it runs while logged out depends on the host's
user-service policy. No indexing starts for an unstarted family merely because
the daemon is active.

### macOS with launchd

Create a private log before loading the agent. Its diagnostics can contain
repository paths. Choose a persistent, writable directory available at login.

```sh
log_dir="$HOME/.local/state/muninn"
mkdir -p "$HOME/Library/LaunchAgents"
mkdir -p -m 700 "$log_dir"
(umask 077 && touch "$log_dir/muninn-index.log")
chmod 600 "$log_dir/muninn-index.log"
printf '%s\n' "$log_dir/muninn-index.log"
```

Create `~/Library/LaunchAgents/org.muninn.index.plist` with the following content.
Use the **absolute** binary path and the printed log path in both output keys.
launchd does not expand `~` or `$HOME`. Without the output keys, a background
agent can lose its diagnostics to `/dev/null`.

```xml
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>Label</key><string>org.muninn.index</string>
  <key>ProgramArguments</key><array><string>/ABSOLUTE/HOME/.local/bin/muninn-index</string></array>
  <key>RunAtLoad</key><true/>
  <key>KeepAlive</key><true/>
  <key>EnvironmentVariables</key><dict>
    <key>PATH</key><string>/usr/local/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin</string>
    <key>RUST_LOG</key><string>info</string>
  </dict>
  <key>StandardOutPath</key><string>/ABSOLUTE/HOME/.local/state/muninn/muninn-index.log</string>
  <key>StandardErrorPath</key><string>/ABSOLUTE/HOME/.local/state/muninn/muninn-index.log</string>
</dict></plist>
```

The watcher invokes Git. Confirm `command -v git` in your terminal and include
its directory in the plist's `PATH`; launchd does not inherit your shell setup.
For Nix/Home Manager, this can be `/etc/profiles/per-user/YOUR_USER/bin`.
Use literal absolute paths in the plist. Keep existing global database,
credentials, model-cache settings and repository policies.

Validate and load the agent.

```sh
chmod 600 "$HOME/Library/LaunchAgents/org.muninn.index.plist"
plutil -lint "$HOME/Library/LaunchAgents/org.muninn.index.plist"
launchctl bootstrap "gui/$(id -u)" "$HOME/Library/LaunchAgents/org.muninn.index.plist"
launchctl print "gui/$(id -u)/org.muninn.index"
tail -n 30 "$log_dir/muninn-index.log"
```

For a home on an external volume, this installation has required the plist in
`/Library/LaunchAgents/` on the internal system volume, with administrator-assisted
installation and appropriate ownership. Use the actual installed plist path for
bootstrap and future upgrades; do not assume the user-directory path applies.

Without a service manager, `muninn-index` can run in a foreground terminal for
manual use. Closing it stops automatic updates; foreground indexing can still run.

### macOS access to Documents, Desktop and other protected locations

A launchd process has its own macOS privacy permissions. Access granted to
Terminal, Codex or Claude does not prove that `muninn-index` can read the same
repository. This remains true when command sandboxing is disabled. After replacing
the binary, recheck the watcher's access.

If the daemon is running but logs `Git discovery timed out`, first compare a
terminal Git check with the daemon's recent log. Set `REPO` to the actual checkout:

```sh
REPO=/absolute/path/to/repo
git -C "$REPO" rev-parse --show-toplevel
git -C "$REPO" worktree list --porcelain
launchctl print "gui/$(id -u)/org.muninn.index"
tail -n 30 "$HOME/.local/state/muninn/muninn-index.log"
/usr/bin/log show --last 5m --style compact \
  --predicate 'process == "tccd" AND eventMessage CONTAINS "muninn-index"'
```

A timeout alone does not establish a privacy failure. If terminal Git succeeds
but macOS privacy diagnostics identify `muninn-index` as the responsible process
for blocked filesystem access, fix that access before changing repository policy
or increasing timeouts:

1. Open **System Settings → Privacy & Security → Files and Folders**. If
   `muninn-index` is listed, enable the required folder access.
2. If no applicable folder entry is available, use **Privacy & Security → Full
   Disk Access**, add the actual installed `muninn-index` executable and enable
   it. In the file picker, Command-Shift-G accepts its absolute path. This is a
   broader permission; it must be granted through macOS by the user.
3. Restart the loaded service to apply the permission:

   ```sh
   launchctl kickstart -k "gui/$(id -u)/org.muninn.index"
   launchctl print "gui/$(id -u)/org.muninn.index"
   tail -n 30 "$HOME/.local/state/muninn/muninn-index.log"
   ```

Do not edit the TCC privacy database, disable system protection, move the user's
repository, remove its registration or recreate its index to bypass this failure.
If privacy access is not the cause, retain the actual error and report the
unresolved problem; do not declare the watcher healthy merely because it has a PID.

### Verify automatic updates

On macOS, check the actual log paths in `launchctl print`. If edits appear
only after a restart or periodic audit, inspect the system log too.

```sh
/usr/bin/log show --last 10m --style compact --predicate \
  '(process == "muninn-index" AND eventMessage CONTAINS "FSEventStreamStart") OR (process == "fseventsd" AND eventMessage CONTAINS "MAX_NUM_PATHS")'
```

An error such as `num_paths(4097) > MAX_NUM_PATHS` means macOS rejected
the list of paths in a single FSEvents subscription. Older builds shared
one list of individual directories across repositories. Use a build with
recursive worktree watches and repeat the edit check. A full audit can
pick up a change even when live events are broken.

A successful search can read an older completed index. Verify the watcher
separately: make an authorized small edit in an already indexed file, observe a
successful reconciliation in the service log, and search for the new text in
that checkout. Restore a temporary verification edit and confirm reconciliation
again. Use a disposable file only when creating one is within the agreed scope.
Report any remaining errors or untested update checks explicitly.

## 6. Configure and start the first family

```sh
muninn add /absolute/path/to/repo
```

The TUI opens one configuration form with explanations beside the focused
setting. New repositories copy the global provider, request size, change delay
and file-selection defaults. For the local setup above, Local is already selected.
Review the visible defaults before saving; custom edits belong to this family.
Choose the embedding profile carefully. After registration, changing it
requires a separate [index recreation](configuration.md#changing-an-embedding-profile).
Hosted providers send selected text to their API and require matching global
provider/model/key settings. The form shows missing keys before saving or
starting; use `muninn config edit --global` in another terminal, then Rescan to
refresh availability. Local needs no hosted key and may download its model on
first use. Keys are never displayed by the form.

Review the frozen shipped/global defaults and your custom exclusion/vendor rules
in the form.
Indexing uses Git ignore defaults; explicit Muninn inclusions can override them.
A `.gitignore` or selection-policy change can temporarily make family searches
unavailable while reconciliation completes. `muninn status PATH` and JSON config
inspection report pending maintenance. Metadata preflight does not apply Git ignores. Vendor files remain available to text search without
initial embeddings. The file inventory recommends Start for a suitable selection
or refinement for large, incomplete, or dependency-heavy inventories; suggestions
are never applied automatically. Save registers the family without indexing it.
The same form then offers Start, Edit more, Ask an agent, or Leave unindexed.
Selecting Start is the explicit indexing authorization; progress and the final
result remain visible in the form. You can leave it unstarted and return with:

```sh
muninn config /absolute/path/to/repo
```

For a configured family, you can also start from the command line:

```sh
muninn start /absolute/path/to/repo
```

The command reports startup, a wait for another indexer when necessary, and
processed file counts and paths on stderr as work proceeds. Counts are per pass;
indexing can visit several worktrees or make another pass for relationships.
A file count reaching its total does not mean the whole command has finished.
The final result on stdout reports whether the pass completed and how many
checkouts or files were skipped. `--json` keeps its single result document on
stdout and emits no human progress messages.

Agents use the [JSON workflow](claude-code-setup/skill/SKILL.md#configure-with-json)
instead of driving the TUI. After first start, linked Git worktrees are discovered
automatically and share the policy. Non-Git directories are independent families.

## 7. Connect and verify the agent

For unattended use, configure [Codex permissions for all Muninn tools](claude-code-setup/INSTALL.md#run-all-muninn-tools-without-codex-prompts)
and verify them in a fresh session.

Follow [Agent setup](claude-code-setup/INSTALL.md) for **Codex or Claude Code**,
including MCP registration, the shared usage skill and the
[purpose-focused startup reminder](claude-code-setup/INSTALL.md#install-the-startup-reminder).
The reminder explains when search and stored knowledge can save investigation;
it helps the agent recover that guidance after resume or context compaction.
Choose the Muninn-only version unless Mimir is also installed. It guides tool
choice without enforcing a call before every read or edit.

Verify separately:

1. All three binary versions match.
2. `muninn status` reaches the configured database and lists the registration.
3. `muninn config /path/to/checkout --json` reports the intended policy and start state.
4. The watcher is active and its logs contain no unresolved indexing error.
5. The client lists Muninn and can call `search_fulltext` for a known indexed term,
   with `repo` set to the intended checkout. Inspect the returned source range.
6. Run [the semantic coverage check](upgrading.md#verify-search-coverage)
   on the same checkout. Choose a file containing actual code. A file made
   entirely of [filtered content](configuration.md#searchable-content) can
   be selected and still contribute zero chunks.
7. The skill and reminder reach the agent. Follow the client-specific delivery
   checks in [Agent setup](claude-code-setup/INSTALL.md#verify-what-actually-loaded),
   including hook review where required. Report untested lifecycle events.

For a linked worktree, use its path for search/config inspection. `status PATH`
is still a registered-locator lookup, not a per-worktree freshness report.
Search responses do not currently include a freshness field: if Git is in a
merge/rebase/conflict, results can be from the last completed index.
