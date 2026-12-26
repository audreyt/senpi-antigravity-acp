#!/usr/bin/env bun
/**
 * Lean 4.37.1 + Mathlib client verification gate.
 *
 * Iterates every sub-package directory under `proofs/lean-mathlib/` containing
 * a `lakefile.toml` (or `lakefile.lean`), runs `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build`,
 * and asserts:
 *   - exit code 0
 *   - zero `sorry` / `sorryAx` / `admit` / `native_decide` / `Lean.ofReduceBool`
 *   - every `#print axioms` line lists only `{propext, Classical.choice, Quot.sound}`
 *
 * Usage:
 *   bun scripts/verify-lean.ts [--pkg <dir-name>]... [--help]
 */
import { spawnSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const LEAN_MATHLIB_DIR = join(ROOT, "proofs/lean-mathlib");
const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

function usage(): string {
  return [
    "usage: bun scripts/verify-lean.ts [--pkg <name>]... [--help]",
    "",
    "Builds each Lean 4.37.1 Mathlib client sub-package under proofs/lean-mathlib/<name>/",
    "with MATHLIB_NO_CACHE_ON_UPDATE=1 lake build and verifies axiom hygiene.",
  ].join("\n");
}

function parseArgs(argv: string[]): { pkgs: string[]; help: boolean } {
  const pkgs: string[] = [];
  let help = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "-h" || arg === "--help") {
      help = true;
    } else if (arg === "--pkg") {
      const value = argv[++i];
      if (!value || value.startsWith("-")) throw new Error("--pkg requires a package directory name");
      pkgs.push(value);
    } else {
      throw new Error(`Unknown option: ${arg}\n${usage()}`);
    }
  }
  return { pkgs: [...new Set(pkgs)], help };
}

function discoverPackages(): string[] {
  if (!existsSync(LEAN_MATHLIB_DIR)) return [];
  return readdirSync(LEAN_MATHLIB_DIR, { withFileTypes: true })
    .filter(
      (entry) =>
        entry.isDirectory() &&
        (existsSync(join(LEAN_MATHLIB_DIR, entry.name, "lakefile.toml")) ||
          existsSync(join(LEAN_MATHLIB_DIR, entry.name, "lakefile.lean"))),
    )
    .map((entry) => entry.name)
    .sort();
}

function checkLeanSourcesForShortcuts(pkgDir: string, pkgName: string): void {
  const entries = readdirSync(pkgDir, { withFileTypes: true });
  for (const entry of entries) {
    if (!entry.isFile() || !entry.name.endsWith(".lean")) continue;
    const text = readFileSync(join(pkgDir, entry.name), "utf8");
    const stripped = text
      .replace(/\/-[\s\S]*?-\//g, "")
      .split(/\r?\n/)
      .map((line) => line.replace(/--.*$/, ""))
      .join("\n");
    const bad = /\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b/.exec(stripped);
    if (bad) {
      throw new Error(
        `Forbidden Lean keyword '${bad[1]}' found in proofs/lean-mathlib/${pkgName}/${entry.name}`,
      );
    }
  }
}

function checkPrintedAxioms(output: string, pkgName: string): { count: number; seen: string[] } {
  const regex = /depends on axioms:\s*\[([^\]]*)\]/g;
  const seen = new Set<string>();
  let count = 0;
  let match: RegExpExecArray | null;
  while ((match = regex.exec(output)) !== null) {
    count++;
    const items = match[1]!
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of items) {
      if (!ALLOWED_AXIOMS.has(ax)) {
        throw new Error(
          `Disallowed Lean axiom '${ax}' in package '${pkgName}' (allowed: ${[...ALLOWED_AXIOMS].join(", ")})`,
        );
      }
      seen.add(ax);
    }
  }
  if (/does not depend on any axioms/.test(output)) {
    count++;
  }
  if (/\bsorryAx\b/.test(output)) {
    throw new Error(`Package '${pkgName}' output references sorryAx`);
  }
  return { count, seen: [...seen].sort() };
}

function buildPackage(pkgName: string): void {
  const pkgDir = join(LEAN_MATHLIB_DIR, pkgName);
  if (!existsSync(pkgDir)) {
    throw new Error(`Lean Mathlib package directory not found: ${pkgDir}`);
  }
  checkLeanSourcesForShortcuts(pkgDir, pkgName);

  const t0 = performance.now();
  const res = spawnSync("lake", ["build"], {
    cwd: pkgDir,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    timeout: 300_000,
    env: { ...process.env, MATHLIB_NO_CACHE_ON_UPDATE: "1" },
  });
  const elapsedSec = ((performance.now() - t0) / 1000).toFixed(2);
  if (res.error) {
    throw new Error(`Failed to launch lake build for '${pkgName}': ${res.error.message}`);
  }
  const output = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  if (res.status !== 0) {
    throw new Error(`lake build failed for '${pkgName}' (exit=${res.status}, ${elapsedSec}s):\n${output}`);
  }
  const axioms = checkPrintedAxioms(output, pkgName);
  if (axioms.count === 0) {
    throw new Error(
      `Lean package '${pkgName}' printed no axiom checks (#print axioms required for auditability).`,
    );
  }
  console.log(
    `LEAN-ML OK  ${pkgName}: axiomChecks=${axioms.count} axioms=[${axioms.seen.join(",")}] (${elapsedSec}s)`,
  );
}

function main(): void {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log(usage());
    return;
  }
  const pkgs = args.pkgs.length > 0 ? args.pkgs : discoverPackages();
  if (pkgs.length === 0) {
    throw new Error(`No Lean Mathlib packages found under ${LEAN_MATHLIB_DIR}`);
  }
  for (const pkg of pkgs) buildPackage(pkg);
  console.log(`LEAN-MATHLIB VERIFIED ${pkgs.length} package(s)`);
}

if (import.meta.main) {
  try {
    main();
  } catch (error: unknown) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
