# senpi-antigravity-acp

See the [FreeHand companion](freehand/README.md) for build and usage instructions. Senpi keeps its host loop. FreeHand delegates whole turns to the official CLI.

Standalone [Senpi](https://github.com/code-yeongyu/senpi) / OmO extension for Google Antigravity (`agy acp`), structured around a **Bend 2 + `bend2rattle` 0.3.0 + AnTT / Lean 4 Mathlib + LemmaScript** formally verified exoskeletal core.

Zero runtime npm dependencies (uses Senpi's virtualized peer modules `@code-yeongyu/senpi`, `@earendil-works/pi-ai`, and `typebox` with zero `zod`).

## Install

```bash
senpi install git:github.com/audreyt/senpi-antigravity-acp
```

Or add a local checkout / entrypoint directly to Senpi / OmO:

```jsonc
// ~/.senpi/settings.jsonc (or ~/.omo/agent/settings.jsonc)
{
  "packages": ["/path/to/senpi-ext-antigravity-acp"]
}
```

Or load the TypeScript ESM entrypoint directly with zero build step:

```bash
senpi -e ./src/index.ts
omo -e ./src/index.ts
```

> **Note:** Older hosts that still bundle a built-in `antigravity-acp` (such as `omo 5.1.164`, which lacks `gemini-helium` and shadows `-e ./src/index.ts`) need `"disabledBuiltinExtensions": ["antigravity-acp"]` in global settings. Newer builds may no longer bundle it (#3 reports this for omo 5.1.192); then remove the entry.

## Configuration (Strictly Global `<agentDir>`)

To prevent untrusted project directories from enabling the provider or overriding the executable (`senpi#6362`), configuration is read **only** from `<agentDir>/settings.jsonc` (dominating `settings.json`) plus explicit environment variables:

```jsonc
{
  "antigravityAcpProvider": {
    "enabled": true,
    "authMethod": "gemini-api-key", // "gemini-api-key" | "agent-platform" | "oauth-personal" | "oauth-business"
    "resumeMode": "auto",           // "auto" | "off"
    "executablePath": "/abs/path/to/agy",
    "subscription": {
      "enabled": false,             // Separate opt-in for antigravity_acp_models / antigravity_acp_task
      "timeoutMinutes": 10          // Time limit per delegated session, 1-120 (an invalid value refuses to run)
    }
  }
}
```

### Subscription-Only Setup (Delegation Tools Only)

If you only want the tool-free delegation tools (`antigravity_acp_models` and `antigravity_acp_task`) and want the API provider lane kept off:

```jsonc
{
  "antigravityAcpProvider": {
    "enabled": false, // keep the API provider lane off
    "executablePath": "/abs/path/to/agy",
    "subscription": {
      "enabled": true,
      "timeoutMinutes": 10 // optional, 1-120 (default 10)
    }
  }
}
```

With `"enabled": false`, every API provider operation is denied (`DenyDisabled`), even if a sentinel credential is present (`explicit_disable_dominates_sentinel` in `core/policy/LAWS.bend`). Only an explicit `SENPI_ANTIGRAVITY_ACP_ENABLED=true` overrides it. Under this setup, only the two delegation tools are registered, no `antigravity-acp` provider model is advertised, and no `agy` process starts when the extension loads.

### Environment Variables

| Variable | Effect |
| --- | --- |
| `SENPI_ANTIGRAVITY_ACP_ENABLED` | Provider enable flag (`true`/`false`; garbage fails closed) |
| `SENPI_ANTIGRAVITY_ACP_EXECUTABLE` | Explicit `agy` binary path (fails closed if missing or non-executable) |
| `SENPI_ANTIGRAVITY_ACP_AUTH_METHOD` | Strict 4-value allowlist: `gemini-api-key`, `agent-platform`, `oauth-personal`, or `oauth-business` |
| `SENPI_ANTIGRAVITY_ACP_RESUME` | `auto` or `off` |
| `SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED` | Opt-in for tool-free subscription delegation tools (decoupled from provider auth) |

## Two Decoupled Lanes

1. **API Provider Lane (`antigravity-acp`)**
   - Uses a strict **4-value verified `authMethod` allowlist**: `"gemini-api-key" | "agent-platform" | "oauth-personal" | "oauth-business"` (any other value maps to `AuthInvalid` and fails closed across all 8 `ProviderOp`s).
   - Supporting `"oauth-personal"` and `"oauth-business"` on the provider lane extends PR #7440's 2-value built-in scope for standalone external-package users while keeping **zero credential custody** (delegates to the existing local `agy` sign-in), strict 4-value Bend + LemmaScript verification, and **`LaneOauth` env isolation** (zero API-key or GCP env vars forwarded to `agy`).
   - **Terms note (`oauth-personal` / `oauth-business`):** Section 6 of the [Google Antigravity Terms of Service](https://antigravity.google/terms) and the [Antigravity FAQ](https://antigravity.google/docs/faq#can-i-use-third-party-software-such-as-hermes-openclaw-opencode-or-claude-code-with-my-antigravity-account) state what is not permitted (using Antigravity entitlements or credentials such as OAuth tokens directly within third-party software outside the official Antigravity runtime, modifying or bypassing the Antigravity runtime, repurposing the Antigravity harness as a raw model proxy for an external agent loop or inference backend, or sharing, pooling, or reselling individual entitlements across multiple users) and also state that running the unmodified Antigravity harness through its supported interfaces (such as wrapping it with a third-party user interface over the Agent Client Protocol, calling it as a tool or subagent from another harness, using the Antigravity CLI in headless mode, or configuring it through supported customization and extension mechanisms) is permitted. Read those pages directly to check how they apply to your setup.
   - Serves host tools through an authenticated `127.0.0.1:0` loopback MCP bridge (`senpi-host`) with strict `call_mcp_tool` bag allowlisting, active `tool_call`/`tool_call_update` guarding, lease-tracked shutdown, `agy 1.6.1+` CR-spinner model parsing (including `gemini-helium-{xhigh,high,medium,low}` and `gemini-pro-orchestrator-*`), and Bend-verified metadata-keyed `models.json` v2 cache invalidation across `agy` upgrades and `force` refreshes.
   - Reports `cost.unknown: true` because upstream ACP does not expose billing cost.
2. **Subscription Delegation Lane (`antigravity_acp_models`, `antigravity_acp_task`)**
   - Requires separate global `antigravityAcpProvider.subscription.enabled: true` (or `SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED=true`) opt-in, decoupled from the provider lane. An invalid opt-in value (such as `"true"` or `yes`) still fails closed and emits a one-time warning on `session_start`.
   - Runs a fresh, tool-free private `agy acp` session against the existing local account (never calls `authenticate`), cancels all permission requests, refuses all active `tool_call`/`tool_call_update` notifications, parses ONLY `configOptions[model].options`, checks model/`thought_level` readback and mid-turn drift, enforces a pre-concat 1 MB output cap and a configurable `subscription.timeoutMinutes` limit (1-120, default 10), and signals and reaps the child process group with isolated cleanup steps and bounded deadlines.

## Architecture: Verified Exoskeletal Core

All policy, environment isolation, permission, framing, control-state, lifecycle, and budget decisions live outside hand-written TypeScript branches in two formally verified layers:

- **7 Bend 2 Super-Lanes (`core/<lane>/{kernel,LAWS,PROOF}.bend` → `src/core/<lane>.{generated.mjs,generated.d.mts,ts}`):**
  - `policy`, `env`, `permissions` (+ `extra.antt`), `protocol`, `controls`, `lifecycle` (+ `extra.antt`), `budget` (+ `extra.antt`).
  - Verified with **`bend2rattle@0.3.0`** across **6 complementary verification layers**: Bend 2.0.41 (`--verdict`), `bend2rattle` 0.3.0 (`--structural --read-back`, `core=N, reader=0`), AnTT (`b2r prove` + Mathlib, `axioms=0; holes=0`), Lean 4.37.1 (`--json` + Mathlib clients, standard axioms only), **7/7 upstream `anthropics/rattle` `x86-64-v3` ELF machine-code proofs** (`proofs/rattle-x86_64-receipts.json`, `0` axioms, all executed under `qemu-x86_64-static`), and LemmaScript 0.6.24 (`--backend=dafny`).
- **6 Pure-TS LemmaScript (`0.6.24`, `--backend=dafny`) Marshalers:**
  - `src/{jsonc-strip,settings-marshal,permission-marshal,models-marshal,prompt-marshal,search-binding-marshal}.ts` (55 verified specs, 6/6 planted faults refuted).
- **Thin Imperative Shell (`src/*.ts`):**
  - Pure I/O, child-process plumbing, JSON-RPC transport, loopback HTTP bridge, MCP schema rendering, and Senpi registration — every decision routes through the verified adapters above.

See [UPSTREAM_API_GAPS.md](./UPSTREAM_API_GAPS.md) for the 4 upstream `code-yeongyu/senpi` extension API gaps and local workarounds.

## Verification

This repo follows the `vp` + `bun` house stack:

```bash
bun run verify:all          # Full pipeline: build/check core, b2r, AnTT/Mathlib, Lean 4, LemmaScript, faults, typecheck, tests, Rattle receipts
bun run build:core          # Compile Bend kernels to src/core/*.generated.mjs + core/core.lock.json
bun run check:core          # Verify lockfile and generated artifacts match core/
bun run prove:b2r           # Structural read-back verification via bend2rattle 0.3.0
bun run prove:mathlib       # AnTT Mathlib verification (override via ANTT_MATHLIB_DIR)
bun run prove:lean          # Lean 4.37.1 theorem verification
bun run verify:lemma        # LemmaScript 0.6.24 verification (+ --faults)
bun run verify:rattle:check # Verify committed x86-64-v3 Rattle receipts offline
bun scripts/verify-rattle-try.ts # Re-run upstream anthropics/rattle x86-64-v3 proofs on Try (RATTLE_TRY_HOST)
bun run test:faults         # Verify planted kernel faults are refuted
bun run typecheck           # tsc --noEmit
bun run test                # vitest run
```

When regenerating AnTT proofs on another host, override local dependency paths with `ANTT_MATHLIB_DIR`, `ANTT_RATTLE_DEPS_DIR`, and `ANTT_LIB_DIR`.
