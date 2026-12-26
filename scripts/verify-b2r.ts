#!/usr/bin/env bun
/**
 * Multi-backend verification harness using pinned bend2rattle (b2r) 0.3.0
 * (commit 1a7fcc71feb09e35c5906f7fab708d0363d8df65, tree f4a8917d7e43349de16f610475d01c4881a8cb86).
 *
 * For each selected lane under core/<lane>/:
 *   1. b2r --structural --read-back --laws-module --proof PROOF.bend -> proofs/crates/<lane>
 *      Asserts: reader=0, reader_laws=0, outside=0, unread=0, specs/Lib.antt < 100 KB
 *   2. b2r prove proofs/crates/<lane> --kernel K --laws L [--proof extra.antt] --json
 *      Asserts: spec=ok, laws=K/K proved, axioms=0, holes=0
 *   3. b2r lean --kernel K --laws L --proof P --out proofs/lean-gen/<lane> [--check] --json
 *      Asserts: ok=true, dependencyFreeStdOnly=true, checkedLaws === expectedLaws
 *
 * Usage:
 *   bun scripts/verify-b2r.ts [--lane <name>]... [--check] [--skip-lean] [--help]
 */
import { execFileSync } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

export const ALL_LANES = [
  "policy",
  "env",
  "controls",
  "permissions",
  "lifecycle",
  "budget",
  "protocol",
] as const;

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const CORE_DIR = join(ROOT, "core");
const CRATES_DIR = join(ROOT, "proofs/crates");
const LEAN_GEN_DIR = join(ROOT, "proofs/lean-gen");
const MAX_SPEC_BYTES = 100_000;
const DEFAULT_RATTLE_DEPS_DIR = "/Volumes/w/b2r-030/polis-mac/work/rattle-deps";
const DEFAULT_ANTT_LIB_DIR = "/Volumes/w/b2r-030/polis-mac/rattle/antt/lib";

function crateAnTTProjectJson(crateName: string): string {
  const rattleDeps = resolve(process.env.ANTT_RATTLE_DEPS_DIR || DEFAULT_RATTLE_DEPS_DIR);
  const anttLib = resolve(process.env.ANTT_LIB_DIR || DEFAULT_ANTT_LIB_DIR);
  const config = {
    name: crateName,
    src: "specs",
    mounts: {
      "Rattle.core.specs": join(rattleDeps, "rattlecore"),
      RattleGenerated: join(rattleDeps, "rattlegenerated"),
      RattleIeee: join(rattleDeps, "rattleieee"),
      RattleIntegers: join(rattleDeps, "rattleintegers"),
      native: join(anttLib, "native"),
      std: anttLib,
    },
    "native-extensions": ["nat"],
  };
  return `${JSON.stringify(config, null, 2)}\n`;
}

function syncCrateAnTTProject(crateDir: string, crateName: string, check: boolean): void {
  const target = join(crateDir, "antt-project.json");
  const expected = crateAnTTProjectJson(crateName);
  if (check) {
    if (!existsSync(target) || readFileSync(target, "utf8") !== expected) {
      throw new Error(
        `Missing or stale ${target}; run \`bun scripts/verify-b2r.ts\` without --check to regenerate.`,
      );
    }
    return;
  }
  writeFileSync(target, expected, { mode: 0o644 });
}

interface ProveJson {
  exitCode: number;
  spec?: { ok: boolean; declarations?: number; verdict?: string; error?: string };
  laws?: ReadonlyArray<{ name: string; status: string }>;
  theorems?: ReadonlyArray<{ name: string; status: string }>;
  trust?: {
    axioms?: readonly string[];
    holes?: number;
  };
}

interface LeanJson {
  ok: boolean;
  exitCode: number;
  check?: {
    ok: boolean;
    expectedLaws: number;
    checkedLaws: number;
    axioms: readonly string[];
    leanVersion: string;
  };
  claims?: {
    dependencyFreeStdOnly: boolean;
    leanElaborated: boolean;
    axiomsChecked: boolean;
  };
}

function resolveB2rCli(): string {
  const installed = join(ROOT, "node_modules/bend2rattle/src/cli.ts");
  if (existsSync(installed)) return installed;
  throw new Error(
    "Missing node_modules/bend2rattle/src/cli.ts. Run `vp install` (or `bun install`) first.",
  );
}

function usage(): string {
  return [
    "usage: bun scripts/verify-b2r.ts [--lane <name>]... [--check] [--skip-lean] [--help]",
    "",
    `lanes: ${ALL_LANES.join(", ")}`,
    "",
    "Runs b2r 0.3.0 read-back (100% core), AnTT prove (0 axioms, 0 holes, plus extra.antt),",
    "and Lean 4.37.1 Std-only verification for each selected lane.",
    "With --check: verifies existing proofs/crates/<lane> and proofs/lean-gen/<lane> byte-for-byte.",
  ].join("\n");
}

function parseArgs(argv: string[]): {
  lanes: string[];
  check: boolean;
  skipLean: boolean;
  help: boolean;
} {
  const lanes: string[] = [];
  let check = false;
  let skipLean = false;
  let help = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "-h" || arg === "--help") {
      help = true;
    } else if (arg === "--check") {
      check = true;
    } else if (arg === "--skip-lean") {
      skipLean = true;
    } else if (arg === "--lane") {
      const value = argv[++i];
      if (!value || value.startsWith("-")) {
        throw new Error("--lane requires a lane name");
      }
      if (!/^[a-z][a-z0-9_]*$/.test(value)) {
        throw new Error(`Invalid lane name: ${value}`);
      }
      lanes.push(value);
    } else {
      throw new Error(`Unknown option: ${arg}\n${usage()}`);
    }
  }
  if (help) return { lanes, check, skipLean, help };
  const selected = lanes.length > 0 ? [...new Set(lanes)] : discoverLanes();
  if (selected.length === 0) {
    throw new Error(`No Bend lanes found under ${CORE_DIR}`);
  }
  return { lanes: selected, check, skipLean, help };
}

function discoverLanes(): string[] {
  if (!existsSync(CORE_DIR)) return [];
  return readdirSync(CORE_DIR, { withFileTypes: true })
    .filter((entry) => entry.isDirectory() && existsSync(join(CORE_DIR, entry.name, "kernel.bend")))
    .map((entry) => entry.name)
    .sort();
}

function runB2r(cli: string, args: string[]): string {
  return execFileSync("bun", [cli, ...args], {
    cwd: ROOT,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: { ...process.env, BEND_NO_TELEMETRY: "1" },
  });
}

function parseRoundtripCounts(stdout: string, lane: string): {
  functions: number;
  equations: number;
  confirmed: number;
  core: number;
  reader: number;
  laws: number;
  coreLaws: number;
  readerLaws: number;
  outside: number;
  unread: number;
} {
  const match =
    /ROUNDTRIP\s+functions=(\d+)\s+equations=(\d+)\s+confirmed=(\d+)\s+core=(\d+)\s+reader=(\d+)\s+laws=(\d+)\s+core_laws=(\d+)\s+reader_laws=(\d+)\s+outside=(\d+)\s+unread=(\d+)/.exec(
      stdout,
    );
  if (!match) {
    throw new Error(`b2r read-back did not emit a ROUNDTRIP summary line for lane '${lane}':\n${stdout}`);
  }
  return {
    functions: Number(match[1]),
    equations: Number(match[2]),
    confirmed: Number(match[3]),
    core: Number(match[4]),
    reader: Number(match[5]),
    laws: Number(match[6]),
    coreLaws: Number(match[7]),
    readerLaws: Number(match[8]),
    outside: Number(match[9]),
    unread: Number(match[10]),
  };
}

function verifyLane(cli: string, lane: string, check: boolean, skipLean: boolean): void {
  const laneDir = join(CORE_DIR, lane);
  const kernel = join(laneDir, "kernel.bend");
  const laws = join(laneDir, "LAWS.bend");
  const proof = join(laneDir, "PROOF.bend");
  const extra = join(laneDir, "extra.antt");
  const crateName = `senpi_${lane}`;
  const crateDir = join(CRATES_DIR, lane);
  const leanDir = join(LEAN_GEN_DIR, lane);

  for (const file of [kernel, laws, proof]) {
    if (!existsSync(file)) throw new Error(`Missing required file for lane '${lane}': ${file}`);
  }

  // 1. b2r --structural --read-back --laws-module --proof
  const readbackArgs = [
    "--structural",
    "--read-back",
    "--laws-module",
    "--proof",
    proof,
    "--kernel",
    kernel,
    "--laws",
    laws,
    "--crate-name",
    crateName,
    "--out",
    crateDir,
    ...(check ? ["--check"] : []),
  ];
  const rbStdout = runB2r(cli, readbackArgs);
  const counts = parseRoundtripCounts(rbStdout, lane);
  if (
    counts.confirmed !== counts.equations ||
    counts.reader !== 0 ||
    counts.readerLaws !== 0 ||
    counts.outside !== 0 ||
    counts.unread !== 0 ||
    counts.laws === 0 ||
    counts.coreLaws !== counts.laws
  ) {
    throw new Error(
      `Lane '${lane}' failed strict 100% core read-back requirement: ${JSON.stringify(counts)}`,
    );
  }
  const specPath = join(crateDir, "specs/Lib.antt");
  const specBytes = statSync(specPath).size;
  if (specBytes >= MAX_SPEC_BYTES) {
    throw new Error(
      `Lane '${lane}' specs/Lib.antt is ${specBytes} bytes (must stay < ${MAX_SPEC_BYTES} bytes for semantic core)`,
    );
  }
  syncCrateAnTTProject(crateDir, crateName, check);
  console.log(
    `READBACK OK ${lane}: core=${counts.core}/${counts.equations} core_laws=${counts.coreLaws}/${counts.laws} spec=${specBytes}B`,
  );

  // 2. b2r prove (axiom-free, hole-free AnTT + optional extra.antt)
  const proveArgs = [
    "prove",
    crateDir,
    "--kernel",
    kernel,
    "--laws",
    laws,
    ...(existsSync(extra) ? ["--proof", extra] : []),
    "--json",
  ];
  const proveRaw = runB2r(cli, proveArgs);
  const proveJson = JSON.parse(proveRaw) as ProveJson;
  const lawList = proveJson.laws ?? [];
  const theoremList = proveJson.theorems ?? [];
  const failedLaws = lawList.filter((l) => l.status !== "proved");
  const failedTheorems = theoremList.filter((t) => t.status !== "proved");
  const axioms = proveJson.trust?.axioms ?? [];
  const holes = proveJson.trust?.holes ?? -1;
  if (
    proveJson.exitCode !== 0 ||
    proveJson.spec?.ok !== true ||
    failedLaws.length > 0 ||
    failedTheorems.length > 0 ||
    axioms.length > 0 ||
    holes !== 0
  ) {
    throw new Error(`Lane '${lane}' failed AnTT prove gate: ${JSON.stringify(proveJson)}`);
  }
  console.log(
    `PROVE OK    ${lane}: laws=${lawList.length}/${lawList.length} theorems=${theoremList.length}/${theoremList.length} axioms=0 holes=0`,
  );

  if (skipLean) return;

  // 3. b2r lean (dependency-free Lean 4.37.1 Std-only)
  let leanRaw: string;
  if (check) {
    leanRaw = runB2r(cli, [
      "lean",
      "--kernel",
      kernel,
      "--laws",
      laws,
      "--proof",
      proof,
      "--out",
      leanDir,
      "--check",
      "--json",
    ]);
  } else {
    const scratch = mkdtempSync(join(tmpdir(), `senpi-acp-lean-${lane}-`));
    try {
      const freshOut = join(scratch, lane);
      leanRaw = runB2r(cli, [
        "lean",
        "--kernel",
        kernel,
        "--laws",
        laws,
        "--proof",
        proof,
        "--out",
        freshOut,
        "--json",
      ]);
      mkdirSync(dirname(leanDir), { recursive: true });
      const swapDir = `${leanDir}.${process.pid}.tmp`;
      rmSync(swapDir, { recursive: true, force: true });
      cpSync(freshOut, swapDir, { recursive: true });
      rmSync(leanDir, { recursive: true, force: true });
      renameSync(swapDir, leanDir);
    } finally {
      if (!scratch.startsWith(resolve(tmpdir()) + sep)) {
        throw new Error(`Refusing unsafe scratch cleanup path: ${scratch}`);
      }
      rmSync(scratch, { recursive: true, force: true });
    }
  }
  const leanJson = JSON.parse(leanRaw) as LeanJson;
  if (
    !leanJson.ok ||
    leanJson.exitCode !== 0 ||
    !leanJson.check?.ok ||
    leanJson.check.checkedLaws !== leanJson.check.expectedLaws ||
    !leanJson.claims?.dependencyFreeStdOnly
  ) {
    throw new Error(`Lane '${lane}' failed Lean 4.37.1 gate: ${JSON.stringify(leanJson)}`);
  }
  console.log(
    `LEAN OK     ${lane}: laws=${leanJson.check.checkedLaws}/${leanJson.check.expectedLaws} stdOnly=true axioms=[${leanJson.check.axioms.join(",")}]`,
  );
}

function main(): void {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log(usage());
    return;
  }
  const cli = resolveB2rCli();
  for (const lane of args.lanes) {
    verifyLane(cli, lane, args.check, args.skipLean);
  }
  console.log(`B2R VERIFIED ${args.lanes.length} lane(s) (check=${args.check}, lean=${!args.skipLean})`);
}

if (import.meta.main) {
  try {
    main();
  } catch (error: unknown) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
