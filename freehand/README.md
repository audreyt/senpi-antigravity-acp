# FreeHand on the shared Antigravity ACP core

The optional companion to FreeHand 0.2.1 runs whole tasks with the official,
already signed-in `~/.local/bin/agy` (tested: 1.6.4 and 1.6.5). No API key or HTTP
inference service. No stock FreeHand files, settings, credentials or signed app
are patched. `--enable` opts in for the invocation. It is a command-line host,
not an entry in the native GUI's model picker.

## Build from the repository root

Use an updated system with the pinned package manager (`vp` and Bun 1.4.4),
Bend 2.0.41 and a uv installation of FreeHand 0.2.1. If needed, point
`FREEHAND_PYTHON` at the **interpreter** in that installation. The default is
`~/.local/share/uv/tools/freehand-ai/bin/python`. Build on the target architecture.
Do not copy a Linux executable onto a Mac.

```sh
vp install --frozen-lockfile
(cd test/host && vp install --ignore-scripts --frozen-lockfile)
vp run check:turn
vp run typecheck
vp run test --maxWorkers=2
vp run build:freehand
freehand/check
freehand/install-local
freehand/check-shipped
```

If Bun is installed only in vp's package-manager cache, expose that
pinned `bun/bin` in `PATH` for the `vp run` commands. `build:freehand` produces
one native `dist/agy-turn` using the shared TypeScript modules and embedded
Bend outputs, not a background daemon. Only the local Python adapter, the
one table it reads, launchers, license and executable are installed. Keep the
versioned directory private. For another install provide a **new version label**
as the first argument to both `install-local` and `check-shipped`; an existing
installation is never overwritten. To roll back, run an older launcher, e.g.
`freehand-agy-0.1.0/freehand-agy`. Move only the unwanted extension directory
to Trash to remove it. Keep the FreeHand sessions.

On macOS with the separately installed Python CLI, `FreeHand-agy.command`
opens the same terminal UI from Finder at `$HOME`. Build on macOS. If the
interpreter is outside the default location, launch from a terminal with `FREEHAND_PYTHON` set.

## Use

```sh
fh="${FREEHAND_HOME:-$HOME/.freehand}/extensions/freehand-agy-0.2.0/freehand-agy"
"$fh" --enable --models
"$fh" --enable --model gemini-4-neon --effort low
"$fh" --enable --model gemini-4-neon-low -p 'Use no tools. Reply OK.'
"$fh" --enable --model gemini-pro-orchestrator-neon -p 'Explain the term ACP.'
"$fh" --enable --resume SESSION_ID --fork
"$fh" --enable --resume SESSION_ID --rewind 1
```

Enter `/quit` to end a terminal session. `-p -` reads a single task from stdin.
`--verbose` shows bounded event metadata. ACP IDs need not include the CLI tier.
A conflicting suffix and explicit effort are refused. No thought-level control
means no thought-level RPC. Usage is context, not billing. Treat costs as unknown.

**Execution authority:** permitted shell commands run as the user, subject to
FreeHand's installed hooks. No extra human approval UI or OS sandbox is added.
An ACP allow-once decision permits a named MCP request; it never executes a
command. FreeHand alone invokes the tool. Do not open untrusted projects if
you would not run their commands. The official CLI may retain data.

## Common code and differences

`src/antigravity-acp-core/index.ts` is the common entry point, also exported as
`senpi-antigravity-acp/antigravity-acp-core`. Senpi's old private imports are
re-exports. The two hosts share `AcpClient`, creation of the official CLI,
`agyChildEnvironment`, live model-option parsing, the allow/deny classifier,
`Grants`, the authenticated loopback MCP server, and the original verified
budget/permissions/controls/lifecycle/protocol environment as appropriate.
There are no copies of Senpi's `filter_env_var` or `can_dispatch_prompt` in
`turn/`. `src/core` holds the generated tables. `scripts/check-turn` re-emits
all five; `vp run prove:turn` also runs b2r 0.6.0 AnTT, core-only read-back,
named mutations and the native, Wasm and Rust comparisons. Set `B2R_TURN` if
that verifier isn't at `~/.local/bin/b2r`. The existing seven lanes still use
their pinned b2r 0.3.0, Lean, Mathlib and LemmaScript gates. The new gate is
additive. A successful table check is not a full proof or binary equivalence.

- Senpi's API provider retains parked host tools. Before the first ACP
  permission in a prompt the legacy MCP-only flow is possible. Once permissions
  are requested, matched grants are consumed. Omitted arguments on legacy
  permissions remain compatible; explicit arguments must match. Senpi's
  opt-in official subscription delegation remains tool-free.
- FreeHand has **no model-call adapter**. One human prompt drives an entire
  official turn including multiple host tools. A strict grant is mandatory,
  including when arguments are empty. Python keeps the locks, hooks, file
  edits, shell child and transcript. The private stdio peer, agy and subprocesses
  share one dedicated process group. MCP request IDs are scoped to that session;
  duplicate IDs are refused even after a response. There is no automatic retry.
- An unchanged chat reuses agy. An edited transcript is read before merging
  a completed call/result pair, then restored at the next safe `end_turn`.
  `context_apply` can continue automatically once per user message. It cannot
  force agy to stop immediately, erase previously sent data, make shell effects
  crash-atomic, or protect simultaneous out-of-band writes. A fork, rewind or
  resume starts from one snapshot, never one inference call per old message.

See [Google Antigravity Terms, section 6](https://antigravity.google/terms).
This describes the client design, not a statement of approval from Google.
