#!/usr/bin/env bun
/**
 * AnTT Mathlib verification gate using bend2rattle (b2r) 0.3.0.
 *
 * Checks `proofs/antt-mathlib/` against the local AnTT Mathlib installation
 * with `--allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,coded.Choice.eps`,
 * `--native-ext nat`, `--memory-limit 12GiB`, and pinned `--expect-sha256`
 * from `proofs/antt-mathlib/sha256.lock`.
 *
 * Usage:
 *   bun scripts/verify-mathlib.ts [--update-lock] [--mathlib <dir>] [--memory-limit <size>] [--help]
 */
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const PROJECT_DIR = join(ROOT, "proofs/antt-mathlib");
const PROJECT_JSON = join(PROJECT_DIR, "antt-project.json");
const LOCK_PATH = join(PROJECT_DIR, "sha256.lock");
const DEFAULT_MATHLIB_DIR = "/Volumes/w/b2r-030/polis-mac/rattle/antt/mathlib";
const DEFAULT_MEMORY_LIMIT = "12GiB";
const ALLOWED_AXIOMS = "Prim.Axiom.ac,Prim.Axiom.lem,coded.Choice.eps";
const NATIVE_EXT = "nat";

interface MathlibJson {
  verdict?: string;
  modules?: number;
  admitted?: number;
  dependencies?: number;
  mathlibModules?: number;
  projectSha256?: string;
  usedAxioms?: readonly string[];
  reachedAxioms?: readonly string[];
  allowedAxioms?: readonly string[];
  nativeExtensions?: readonly string[];
  statementPinChecked?: boolean;
  note?: string;
}

function resolveB2rCli(): string {
  const installed = join(ROOT, "node_modules/bend2rattle/src/cli.ts");
  if (existsSync(installed)) return installed;
  throw new Error("Missing node_modules/bend2rattle/src/cli.ts. Run `vp install` first.");
}

function usage(): string {
  return [
    "usage: bun scripts/verify-mathlib.ts [--update-lock] [--mathlib <dir>] [--memory-limit <size>] [--help]",
    "",
    "Environment:",
    `  ANTT_MATHLIB_DIR  Path to local AnTT Mathlib (default: ${DEFAULT_MATHLIB_DIR})`,
  ].join("\n");
}

function parseArgs(argv: string[]): {
  updateLock: boolean;
  mathlibDir: string;
  memoryLimit: string;
  help: boolean;
} {
  let updateLock = false;
  let mathlibDir = process.env.ANTT_MATHLIB_DIR || DEFAULT_MATHLIB_DIR;
  let memoryLimit = DEFAULT_MEMORY_LIMIT;
  let help = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "-h" || arg === "--help") {
      help = true;
    } else if (arg === "--update-lock") {
      updateLock = true;
    } else if (arg === "--mathlib") {
      const value = argv[++i];
      if (!value || value.startsWith("-")) throw new Error("--mathlib requires a directory path");
      mathlibDir = value;
    } else if (arg === "--memory-limit") {
      const value = argv[++i];
      if (!value || !/^[1-9]\d*(MiB|GiB)$/.test(value)) {
        throw new Error("--memory-limit must match <N>MiB or <N>GiB");
      }
      memoryLimit = value;
    } else {
      throw new Error(`Unknown option: ${arg}\n${usage()}`);
    }
  }
  return { updateLock, mathlibDir: resolve(mathlibDir), memoryLimit, help };
}

function discoverCrateArgs(): string[] {
  const cfg = JSON.parse(readFileSync(PROJECT_JSON, "utf8")) as {
    mounts?: Record<string, string>;
    "native-extensions"?: string[];
  };
  const mounts = cfg.mounts ?? {};
  const cratesDir = join(ROOT, "proofs/crates");
  const args: string[] = [];
  for (const [name, relPath] of Object.entries(mounts).sort(([a], [b]) => a.localeCompare(b))) {
    const mountedDir = resolve(PROJECT_DIR, relPath);
    if (!mountedDir.startsWith(cratesDir + "/")) continue;
    const lane = name.replace(/^senpi_/, "");
    const kernel = join(ROOT, "core", lane, "kernel.bend");
    const laws = join(ROOT, "core", lane, "LAWS.bend");
    if (!existsSync(join(mountedDir, "bend2rattle.manifest.json"))) {
      throw new Error(`Mounted crate '${name}' at ${mountedDir} is missing bend2rattle.manifest.json`);
    }
    if (!existsSync(kernel) || !existsSync(laws)) {
      throw new Error(`Cannot locate kernel.bend / LAWS.bend for mounted crate '${name}' (lane '${lane}')`);
    }
    args.push("--crate", mountedDir, "--kernel", kernel, "--laws", laws);
  }
  if (args.length === 0) {
    throw new Error(`No generated crate mounts found under proofs/crates/ in ${PROJECT_JSON}`);
  }
  return args;
}

function main(): void {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log(usage());
    return;
  }
  if (!existsSync(PROJECT_JSON)) {
    throw new Error(`Missing AnTT Mathlib project config: ${PROJECT_JSON}`);
  }
  if (!existsSync(args.mathlibDir)) {
    throw new Error(
      `Local AnTT Mathlib directory not found at ${args.mathlibDir}. Set ANTT_MATHLIB_DIR or pass --mathlib <dir>.`,
    );
  }

  let expectedSha: string | null = null;
  if (!args.updateLock) {
    if (!existsSync(LOCK_PATH)) {
      throw new Error(
        `Missing pinned SHA-256 lockfile ${LOCK_PATH}. Run \`bun scripts/verify-mathlib.ts --update-lock\` once after reviewing theorem statements.`,
      );
    }
    expectedSha = readFileSync(LOCK_PATH, "utf8").trim();
    if (!/^[0-9a-f]{64}$/.test(expectedSha)) {
      throw new Error(`Invalid 64-hex SHA-256 in ${LOCK_PATH}: '${expectedSha}'`);
    }
  }

  const cli = resolveB2rCli();
  const crateArgs = discoverCrateArgs();
  const b2rArgs = [
    "mathlib",
    PROJECT_DIR,
    "--mathlib",
    args.mathlibDir,
    ...crateArgs,
    "--allow-axioms",
    ALLOWED_AXIOMS,
    "--native-ext",
    NATIVE_EXT,
    "--memory-limit",
    args.memoryLimit,
    ...(expectedSha ? ["--expect-sha256", expectedSha] : []),
    "--json",
  ];

  const t0 = performance.now();
  const raw = execFileSync("bun", [cli, ...b2rArgs], {
    cwd: ROOT,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: { ...process.env, BEND_NO_TELEMETRY: "1" },
  });
  const elapsedSec = ((performance.now() - t0) / 1000).toFixed(2);
  const json = JSON.parse(raw) as MathlibJson;
  if (
    !json.verdict?.startsWith("accepted") ||
    typeof json.admitted !== "number" ||
    json.admitted <= 0 ||
    !json.projectSha256 ||
    !/^[0-9a-f]{64}$/.test(json.projectSha256)
  ) {
    throw new Error(`Unexpected b2r mathlib verdict: ${raw}`);
  }
  if (expectedSha && json.statementPinChecked !== true) {
    throw new Error(`b2r mathlib did not confirm statementPinChecked=true for ${expectedSha}`);
  }

  if (args.updateLock) {
    writeFileSync(LOCK_PATH, `${json.projectSha256}\n`, "utf8");
    console.log(`LOCKED      ${LOCK_PATH} = ${json.projectSha256}`);
  }
  console.log(
    `MATHLIB OK  verdict=${json.verdict} modules=${json.modules ?? 0} admitted=${json.admitted} mathlibModules=${json.mathlibModules ?? 0} usedAxioms=[${(json.usedAxioms ?? []).join(",")}] sha256=${json.projectSha256} (${elapsedSec}s)`,
  );
}

if (import.meta.main) {
  try {
    main();
  } catch (error: unknown) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
