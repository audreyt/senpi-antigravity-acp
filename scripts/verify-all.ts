#!/usr/bin/env bun
// not Bend: drive existing and shared release gates without bypassing any pinned check.
/**
 * Full end-to-end verification orchestrator for senpi-antigravity-acp.
 *
 * Runs every proof, read-back, LemmaScript, fault-injection, typecheck, and
 * test gate in strict fail-fast order:
 *   1. build:core --check   (Bend 2.0.41 proofs + byte-identical .generated.mjs + core.lock.json)
 *   2. prove:b2r --check    (b2r 0.3.0 read-back core=N/reader=0 + AnTT prove + Lean 4.37.1 Std)
 *   3. prove:mathlib        (AnTT Mathlib project with pinned --expect-sha256)
 *   4. prove:lean           (Lean 4.37.1 Mathlib clients via lake build)
 *   5. verify:lemma         (LemmaScript 0.6.24 Dafny checks on shipped pure TS shell modules)
 *   6. verify:lemma --faults (Planted 1-line TS-shell faults rejected by Dafny)
 *   7. test:faults          (Planted 1-line Bend kernel faults rejected by Bend + b2r prove)
 *   8. typecheck            (tsc --noEmit)
 *   9. test                 (vitest run)
 *  10. verify:rattle:check  (offline verification of x86-64-v3 Rattle ELF receipts)
 *  11. prove:turn           (Bend finite tables + b2r 0.6.0 AnTT release assurance)
 */
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = fileURLToPath(new URL("..", import.meta.url));

interface Step {
  readonly id: string;
  readonly label: string;
  readonly cmd: readonly string[];
  readonly requiredPath?: string;
}

const STEPS: readonly Step[] = [
  {
    id: "check:core",
    label: "Tier 1+5a: Bend 2.0.41 proofs + lock-verified .generated.mjs byte check",
    cmd: ["bun", "scripts/build-core.ts", "--check"],
    requiredPath: "scripts/build-core.ts",
  },
  {
    id: "prove:b2r",
    label: "Tier 2+3: b2r 0.3.0 read-back (100% core) + AnTT prove + Lean 4.37.1 Std",
    cmd: ["bun", "scripts/verify-b2r.ts", "--check"],
    requiredPath: "scripts/verify-b2r.ts",
  },
  {
    id: "prove:mathlib",
    label: "Tier 4a: AnTT Mathlib project (b2r mathlib --expect-sha256)",
    cmd: ["bun", "scripts/verify-mathlib.ts"],
    requiredPath: "scripts/verify-mathlib.ts",
  },
  {
    id: "prove:lean",
    label: "Tier 4b: Lean 4.37.1 Mathlib clients (lake build)",
    cmd: ["bun", "scripts/verify-lean.ts"],
    requiredPath: "scripts/verify-lean.ts",
  },
  {
    id: "verify:lemma",
    label: "Tier 5b: LemmaScript 0.6.24 (Dafny 4.11.0) shipped TS shell verification",
    cmd: ["bun", "scripts/verify-lemma.ts"],
    requiredPath: "scripts/verify-lemma.ts",
  },
  {
    id: "verify:lemma:faults",
    label: "Tier 5c: LemmaScript planted TS-shell fault rejection",
    cmd: ["bun", "scripts/verify-lemma.ts", "--faults"],
    requiredPath: "LemmaScript-faults.json",
  },
  {
    id: "test:faults",
    label: "Tier 5d: Bend + b2r prove planted kernel fault rejection",
    cmd: ["bun", "scripts/core-faults.mjs"],
    requiredPath: "scripts/core-faults.mjs",
  },
  {
    id: "typecheck",
    label: "TypeScript strict check (tsc --noEmit)",
    cmd: ["bun", "run", "typecheck"],
  },
  {
    id: "test",
    label: "Vitest suite (vitest run)",
    cmd: ["bun", "run", "test"],
  },
  {
    id: "verify:rattle:check",
    label: "Tier 6: Offline x86-64-v3 Rattle ELF receipt check (proofs/rattle-x86_64-receipts.json)",
    cmd: ["bun", "scripts/verify-rattle-try.ts", "--check"],
    requiredPath: "proofs/rattle-x86_64-receipts.json",
  },
  {
    id: "prove:turn",
    label: "Shared ACP: emitted tables + b2r 0.6.0 AnTT, named mutations and native/wasm/rust",
    cmd: ["bash", "scripts/check-turn", "--release"],
    requiredPath: "scripts/check-turn",
  },
];

function main(): void {
  const args = process.argv.slice(2);
  if (args.includes("-h") || args.includes("--help")) {
    console.log("usage: bun scripts/verify-all.ts [--list] [--help]");
    return;
  }
  if (args.includes("--list")) {
    for (const step of STEPS) console.log(`${step.id}\t${step.label}`);
    return;
  }
  if (args.length > 0) {
    throw new Error(`Unknown option(s): ${args.join(" ")}`);
  }

  const totalStart = performance.now();
  for (let i = 0; i < STEPS.length; i++) {
    const step = STEPS[i]!;
    console.log(`\n=== [${i + 1}/${STEPS.length}] ${step.id} — ${step.label} ===`);
    if (step.requiredPath && !existsSync(join(ROOT, step.requiredPath))) {
      throw new Error(
        `Missing required artifact '${step.requiredPath}' for step '${step.id}'. Complete all verification artifacts before running verify:all.`,
      );
    }
    const t0 = performance.now();
    const res = spawnSync(step.cmd[0]!, step.cmd.slice(1), {
      cwd: ROOT,
      stdio: "inherit",
      env: { ...process.env, BEND_NO_TELEMETRY: "1" },
    });
    const elapsedSec = ((performance.now() - t0) / 1000).toFixed(2);
    if (res.error) {
      throw new Error(`Step '${step.id}' failed to launch: ${res.error.message}`);
    }
    if (res.status !== 0) {
      throw new Error(`Step '${step.id}' failed with exit code ${res.status ?? 1} after ${elapsedSec}s`);
    }
    console.log(`--- PASS ${step.id} (${elapsedSec}s) ---`);
  }

  const totalSec = ((performance.now() - totalStart) / 1000).toFixed(2);
  console.log(`\nVERIFY:ALL PASSED (${STEPS.length}/${STEPS.length} steps in ${totalSec}s)`);
}

if (import.meta.main) {
  try {
    main();
  } catch (error: unknown) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
