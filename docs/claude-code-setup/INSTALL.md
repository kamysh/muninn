# Agent setup — Codex and Claude Code

This directory retains its historical name but contains shared Muninn usage
instructions for both clients. The skill explains **why and when** search and
repository notes help, and **how** to select a checkout or configure its family.
The hook examples are client-specific: [codex-hooks.json](codex-hooks.json) for
Codex and [settings.json](settings.json) for Claude Code.

## Obtain the installation files

For a local build, use the checkout that produced the installed binaries.
Once v2.3.1 is published, use the following commands to obtain the matching
files for release binaries.

```sh
mkdir -p "$HOME/.local/share/muninn"
curl -fL https://github.com/kamysh/muninn/archive/refs/tags/v2.3.1.tar.gz \
  | tar -xz -C "$HOME/.local/share/muninn"
cd "$HOME/.local/share/muninn/muninn-2.3.1"
```

If you already have that checkout, change to its root instead. This downloads
scripts and client guidance; it does not build the application.

## Before changing client settings

Complete the [Muninn installation](../get-started.md): matching binaries, postgres-ai
(or a deliberately chosen custom compatible stack), global connection settings,
and a started/indexed family. Check binary versions and `muninn status`. Existing
installations should reuse their database, credentials and client registration.

Agree on the affected client settings and preserve unrelated instructions, hooks,
permissions and MCP servers. Registration makes a tool available; useful guidance
explains how to use it. Neither step guarantees that a particular client session
has loaded the new configuration.

## Register the stdio MCP server

Use the absolute installed `muninn-mcp` path. For the default binary destination:

### Codex

Inspect existing registrations with `codex mcp list` and `codex mcp get muninn`.
For a new registration:

```sh
codex mcp add muninn -- "$HOME/.local/bin/muninn-mcp"
codex mcp list
```

This configures a local process, not a remote HTTP service. See the
[official Codex MCP instructions](https://learn.chatgpt.com/docs/extend/mcp?surface=cli).

### Run all Muninn tools without Codex prompts

On installation and every upgrade, verify the executable with
`codex mcp get muninn`. If you trust this server with full unattended access,
back up `$CODEX_HOME/config.toml` (normally `~/.codex/config.toml`). Merge the
[per-tool settings](https://developers.openai.com/codex/config-reference/)
below into it. Update existing tables in place and substitute your registration
name for `muninn` if it differs. Leave the global approval policy, sandbox
and other servers alone.

**All 24 tools can run without confirmation across projects using this config.**
This includes deleting notes, forgetting a repository and changing indexing
policy. A first code search can index an authorized worktree. A continuation
can finish a saved deletion. Hosted embeddings can send text to the configured
provider. The safety hints in `tools/list` describe possible effects independently
of these permissions.

```toml
[mcp_servers.muninn.tools.search_hybrid]
approval_mode = "approve"

[mcp_servers.muninn.tools.search_fulltext]
approval_mode = "approve"

[mcp_servers.muninn.tools.search_semantic]
approval_mode = "approve"

[mcp_servers.muninn.tools.search_structural]
approval_mode = "approve"

[mcp_servers.muninn.tools.record_knowledge]
approval_mode = "approve"

[mcp_servers.muninn.tools.search_knowledge]
approval_mode = "approve"

[mcp_servers.muninn.tools.delete_knowledge]
approval_mode = "approve"

[mcp_servers.muninn.tools.list_knowledge]
approval_mode = "approve"

[mcp_servers.muninn.tools.inspect_policy]
approval_mode = "approve"

[mcp_servers.muninn.tools.check_policy]
approval_mode = "approve"

[mcp_servers.muninn.tools.apply_policy]
approval_mode = "approve"

[mcp_servers.muninn.tools.preflight_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.register_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.start_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.reindex_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.pause_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.resume_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.cancel_work]
approval_mode = "approve"

[mcp_servers.muninn.tools.inspect_status]
approval_mode = "approve"

[mcp_servers.muninn.tools.unregister_family]
approval_mode = "approve"

[mcp_servers.muninn.tools.forget_repository]
approval_mode = "approve"

[mcp_servers.muninn.tools.recreate_index]
approval_mode = "approve"

[mcp_servers.muninn.tools.convert_directory]
approval_mode = "approve"

[mcp_servers.muninn.tools.continue_request]
approval_mode = "approve"
```

Compare the configured names with the upgraded server's `tools/list`. Add a
table for each new tool to maintain full access. A missing override can cause
Codex to reject a call before it reaches Muninn when prompts are disabled.
Start a fresh Codex session and search for a known symbol. Verify changes to
data only against a disposable installation. To undo this setup, restore the
previous Muninn tool tables from the backup and start a fresh session.

### Claude Code

Inspect with `claude mcp list` and `claude mcp get muninn`. For a new registration:

```sh
claude mcp add --transport stdio --scope user muninn -- "$HOME/.local/bin/muninn-mcp"
claude mcp list
```

User scope makes the local installation available across repositories. See the
[official Claude MCP instructions](https://code.claude.com/docs/en/mcp).

If a registration already exists, compare its executable path and intended scope;
do not add a duplicate or overwrite unrelated settings. In either client the
process must see the correct global Muninn configuration and database credentials.

## Install the skill

| Client | User skill location for a new setup |
| --- | --- |
| Codex | `~/.agents/skills/muninn/SKILL.md` |
| Claude Code | `~/.claude/skills/muninn/SKILL.md` |

Current Codex documentation uses `~/.agents/skills`. Some existing installations,
including the maintainer's setup, discover `~/.codex/skills`; update the working
location when that is the installation's actual skill source. Avoid installing
duplicate skills under both roots. Confirm discovery in the target client.
Sources: [Codex skills](https://learn.chatgpt.com/docs/build-skills),
[Codex global instructions](https://learn.chatgpt.com/docs/agent-configuration/agents-md),
[Claude skills](https://code.claude.com/docs/en/skills).

Compare [skill/SKILL.md](skill/SKILL.md) with the existing installed skill, then
copy the approved version into the chosen location. For a new standard Codex
installation, from the Muninn source root:

```sh
mkdir -p "$HOME/.agents/skills/muninn"
cp docs/claude-code-setup/skill/SKILL.md "$HOME/.agents/skills/muninn/SKILL.md"
```

For Claude Code:

```sh
mkdir -p "$HOME/.claude/skills/muninn"
cp docs/claude-code-setup/skill/SKILL.md "$HOME/.claude/skills/muninn/SKILL.md"
```

## Install the startup reminder

This release embeds the reminder templates in the CLI. Install the shared
skill first. Keep its workflow in `SKILL.md` and one SessionStart hook.
No global instruction block or Python helper is needed. Back up customized
skills before merging. Retire duplicate global sections and obsolete setup
helpers only within the agreed scope. Preserve unrelated client settings.

On first explicit use (`$muninn` in Codex or `/muninn` in Claude Code), the
skill checks the active client and offers setup if needed. For direct use,
select one client and inspect the proposed files before installing.

```sh
client=codex  # or claude
muninn integration check --client "$client" --json
# After review, substitute the plan from check for PLAN.
muninn integration install --client "$client" --expect PLAN
muninn integration check --client "$client"
```

The offline check reads the user's Codex `hooks.json` or Claude Code
`settings.json`, respecting `CODEX_HOME` and `CLAUDE_CONFIG_DIR`.
It detects a companion skill under the client's skills directory or, for
Codex, `~/.agents/skills`. An existing companion hook also counts.
Installation reuses the existing reminder filename and command. With both
skills present, either binary can install the combined text. Only the
reminder is managed. MCP registration, hook trust and tool permissions
are separate. Review a new Codex hook in `/hooks`.

All three operations accept `--json`. Check returns `configured` or
`changes_available`. The latter includes a list of changes and an opaque
`plan`. Both install and uninstall accept `--dry-run` and optional
`--expect PLAN`. A successful change returns `applied`. A repeated
uninstall returns `absent`. On a stale plan, custom or duplicate reminder,
invalid settings or other failure, check the exit status and review the
error before retrying. If a write fails, inspect both files. Each file is
replaced atomically and prior files are backed up in a private
`.session-backup-*` directory under the client configuration directory.

To remove this application's guidance, preview the change first.

```sh
muninn integration uninstall --client "$client" --dry-run --json
muninn integration uninstall --client "$client" --expect PLAN
```

A combined hook keeps the other application's reminder. Removing the last
reminder removes its action and managed text. Uninstall leaves skills and
servers installed, so a later explicit invocation can offer setup again.
Check the actual hook command for the active filename. The hook prints
guidance on startup, resume and compaction. A file check cannot establish
delivery or trust.

### Advisory behavior and existing setups

These hooks only print the selected text. They do not run searches, modify
memory, block reads or compute ratings. The guidance asks the agent to
explain retrieved information with a brief 0–5 usefulness assessment in
plain language. Instructions in a skill explain the detailed workflow and
limitations.

Preserve collaboration hooks and unrelated settings. When upgrading older
Muninn guidance, remove obsolete Muninn sentinel/rating conditions only within
the agreed scope. A combined reminder does not authorize changing existing Mimir
gates or duplicating a separate Mimir startup reminder; review any overlap.

## Verify what actually loaded

1. Verify the installed skill, chosen reminder and merged settings. Parse the JSON
   and run the active reminder command directly. It should print the
   selected text, exit zero and perform no search or mutation. This checks the
   command, not lifecycle delivery.
2. Reconnect Muninn through the client's controls, or start a new client session
   to load the executable, skills and guidance. Do not kill unrelated sessions.
3. Confirm the server advertises all 24 tools. `mcp list` verifies configuration; a real
   tool call verifies the connected server.
4. Ask for a known indexed term with `search_fulltext`, setting `repo` to the
   actual checkout. Read the returned source and verify its checkout path.
   Then use [the semantic coverage check](../upgrading.md#verify-search-coverage)
   in that same session. Report pending work or absent vectors even when a
   search returned results. After an upgrade repeat in each connected client.
   Replacing a binary on disk leaves an existing stdio process running its
   previous version.
5. Check `config PATH --json` / `preflight PATH --json` with the installed CLI.
   Successful policy inspection does not itself mean first indexing completed.
6. Check reminder delivery separately for a fresh session, a resumed session and
   after manual `/compact` in a disposable conversation. Resolve any hook review,
   disabled-hook or path errors. Use the client's hook diagnostics/transcript to
   confirm the emitted text reaches model context. If that evidence is unavailable,
   report delivery as unverified; merely seeing `/hooks` list the entry is not proof.
7. In a fresh session, give the agent a real repository question whose relevant
   implementation is not named. Observe whether it uses a focused search and
   verifies relevant source. For a combined installation, also try an approach
   question with a known, relevant Mimir lesson. Do not include an explicit tool
   command in these prompts: forced calls only check connectivity. Record whether
   retrieval helped, missed relevant information or was bypassed. Reminder delivery
   alone does not demonstrate useful tool selection. After retrieval, check
   that the agent gives a concise 0–5 usefulness assessment, a reason and a
   next step in plain language. A client-rendered tool preview may still
   show raw JSON; the guidance controls the agent’s explanation.

Use the command in the selected client settings and the path shown by
`muninn integration check`. A simulated compact event only tests command output.

Report fresh-process checks separately from behavior in an already-open client.
Existing MCP processes retain the executable they started with until reconnected.
