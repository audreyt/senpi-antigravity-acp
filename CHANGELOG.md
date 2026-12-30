# Changelog

## Unreleased — shared ACP core

- Expose a single runtime to Senpi and an optional whole-turn FreeHand client. Keep prior internal imports working.
- Explicitly disabling the API provider now suppresses registration while keeping independent subscription delegation available.
- Check both argument bags and bind explicit approvals to one delivery. Reject duplicate MCP IDs per authenticated session.
- Add five Bend gates and a separate pinned official Senpi fixture. No profile, API credentials or global extension changes.

All notable changes to `senpi-antigravity-acp` are documented in this file.

## [0.1.2] - 2026-12-30

### Fixed

- **Model catalog cache invalidation & refresh source selection (`core/policy`, `src/core/policy.ts`, `src/models.ts`, `src/availability.ts`, `src/index.ts`):**
  - Modeled `model_cache_meta_matches`, `decide_model_cache_action`, `ModelRefreshSource`, and `decide_model_refresh_source` in `core/policy` (34/34 laws verified in Bend 2.0.41, `bend2rattle` 0.3.0 AnTT with `0 axioms / 0 holes`, Lean 4.37.1 Std, and upstream `anthropics/rattle` `x86-64-v3` ELF receipt with `axioms=0` / `qemu=0`), with kernel mutants `M2a`–`M2c` and adapter mutant `A3` in `scripts/core-faults.mjs`.
  - Upgraded on-disk `models.json` to schema v2 keyed by `{ schemaVersion: 2, executable, executableMtimeMs, authMethod, fetchedAt, entries }`, automatically invalidating legacy v1 payloads and stale caches when `agy` auto-updates (such as `1.6.4 -> 1.6.5`), switches executable paths, or changes `authMethod`.
  - Wired `RefreshModelsContext.force` through `decide_model_refresh_source` so explicit refreshes always run a live `agy models` probe instead of serving stale disk cache, and ensured newer matching in-memory probes beat older disk caches.
  - Persisted live catalogs atomically (temp file + rename) across `models.json` and `availability.json`, and synced catalogs discovered during `probeAgyAuthStatus` and ACP `session/new` (`availableModels`) back to disk without truncating concurrent readers.
  - Added `gemini-pro-orchestrator-neon`, `gemini-pro-orchestrator`, and `gemini-pro-orchestrator-argon` to `STATIC_AGY_MODELS` for cold-start fallback before the first live probe.
- **No-thought model control reconfiguration (`src/session.ts`):**
  - Passed `desiredThought` (rather than `desiredThought ?? reasoning`) to `planReconfig` in `sessionNeedsControlReconfiguration` and `configureSessionModel`, preventing models without a `thought_level` control (such as `gemini-pro-orchestrator-neon`) from falsely triggering control reconfiguration and cancelling parked tool-call turns when the host has a default thinking level configured.
  - Added adapter mutant `A4` in `scripts/core-faults.mjs` and end-to-end fake-ACP regression tests in `test/model-cache-refresh.test.ts` covering `agy` binary upgrade invalidation, `force` refresh, concurrent cache writes, Orchestrator parked tool calls, and switching between `gemini-pro-orchestrator-neon` and `gemini-helium`.

## [0.1.1] - 2026-12-27

### Fixed

- **Detached tool-result `turnActive` lifecycle (`core/lifecycle`, `src/session.ts`, `src/stream.ts`):**
  - Modeled `TurnTransitionEvent` and `step_turn_phase` in `core/lifecycle` (Bend 2.0.41, `bend2rattle` 0.3.0 AnTT, Lean 4.37.1 Std) with planted faults `T1b` and `T1c`.
  - Converged both `refreshed` and `!refreshed` detached follow-up prompt paths onto `beginSessionPromptTurn`, fixing spurious ACP permission denials after `tool_search -> refreshSessionConfig` and premature `PhaseActive` errors on respawn.
  - Cleared `turnActive` via `endSessionPromptTurn` in `cancelTurn`, `closeSession`, and `stream.ts` `finally`.
- **Multi-session RPC host isolation (`core/lifecycle`, `src/core/lifecycle.ts`, `src/index.ts`):**
  - Modeled `HostReg`, `HostEvent`, and `HostHistory` ownership, binding log routing, and shutdown isolation in `core/lifecycle` (35/35 laws verified in Bend 2.0.41, AnTT `0 axioms / 0 holes`, Lean 4.37.1 Std, and upstream `anthropics/rattle` `x86-64-v3` ELF receipt with `axioms=0` / `qemu=0`, plus arbitrary-history trace theorems in `PROOF.bend` and Lean 4 Mathlib `LifecycleTrace.lean`).
  - Added kernel mutants `M1`–`M3` and adapter mutants `A1`–`A2` in `scripts/core-faults.mjs`.
  - Hoisted per-session discovery and overlay maps to module scope keyed by session ID and routed ownership claims, binding log writes, discovered-tool lookups, and `session_shutdown` closures through the verified lifecycle adapter, preventing a closing session from terminating sibling sessions or hijacking their transcript bindings.
- **Subscription process-group cleanup (#4, thanks `@copycatcode`):**
  - Always signal and reap the detached `agy` process group on cleanup even when the leader exits early, isolate each cleanup step so failures never skip temp-directory removal or mask the original session error.
- **Invalid subscription opt-in visibility (#1, thanks `@copycatcode`):**
  - Report non-boolean `subscription.enabled` settings and invalid `SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED` values via a one-time `ctx.ui.notify(..., "warning")` on `session_start` while preserving fail-closed behavior.
- **Deduplicated executable error paths (#2, thanks `@copycatcode`):**
  - List each tried `agy` path once in `AgyNotInstalledError`.

### Added

- **Configurable subscription task timeout (#5, thanks `@copycatcode`):**
  - Added global `antigravityAcpProvider.subscription.timeoutMinutes` (1–120, default 10; invalid values fail closed) with a clear `SubscriptionDelegationError` reporting the limit, discarded character count, and setting name.
  - Cleared the timeout timer in `finally`, guarded non-positive/non-finite programmatic timeouts, and parsed `timeoutMinutes` in a single global settings read.

### Documentation

- Documented a minimal subscription-only setup (`enabled: false` + `subscription.enabled: true`), updated the `disabledBuiltinExtensions` note for builds that may no longer bundle `antigravity-acp`, and added a neutral summary of Section 6 of Google's public Antigravity Terms of Service and FAQ with direct links (#3, thanks `@copycatcode`).

## [0.1.0] - 2026-12-26

- Initial Bend-first formally verified standalone Senpi extension for Google Antigravity (`agy acp`), covering the API provider lane and the opt-in subscription delegation lane.
