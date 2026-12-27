# Changelog

All notable changes to `senpi-antigravity-acp` are documented in this file.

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
