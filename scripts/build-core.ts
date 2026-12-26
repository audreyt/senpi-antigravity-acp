#!/usr/bin/env bun
/**
 * Build and lock-verify Bend 2.0.41 exoskeletal core lanes.
 *
 * Uses the lock-verified Bend compiler cache pinned by bend2rattle 0.3.0
 * (bend-compiler.lock.json, SHA-256 f9980ebf605852713f254bcccb91d940c60353cbcf688b428688f6acce98199c).
 *
 * Usage:
 *   bun scripts/build-core.ts [--lane <name>]... [--check] [--help]
 */
import { execFileSync } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

export const ALL_LANES = [
  "policy",
  "env",
  "controls",
  "permissions",
  "lifecycle",
  "budget",
  "protocol",
] as const;

export const EXPECTED_COMPILER_LOCK_SHA256 =
  "f9980ebf605852713f254bcccb91d940c60353cbcf688b428688f6acce98199c";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const CORE_DIR = join(ROOT, "core");
const OUT_DIR = join(ROOT, "src/core");
const LOCK_FILE = join(CORE_DIR, "core.lock.json");
const INPUTS = ["kernel.bend", "LAWS.bend", "PROOF.bend"] as const;

interface Definition {
  $: string;
  u?: boolean;
  b?: boolean;
  i?: unknown;
}
interface Book {
  tlds: Record<string, Definition>;
  hols: number;
}
interface Checker {
  book_nil(): Book;
  book_load(
    book: Book,
    file: string,
    namespace: string,
    seen: Map<string, string | null>,
  ): Promise<void>;
  book_valid(book: Book): void;
  err_show(error: unknown): string;
}
interface Loader {
  load(
    url: string,
    context: unknown,
    next: () => never,
  ): Promise<{ source: string }>;
}

interface CoreLock {
  bend: string;
  compiler_lock_sha256: string;
  files: Record<string, string>;
}

function resolveB2rRoot(): string {
  const installed = join(ROOT, "node_modules/bend2rattle");
  if (existsSync(join(installed, "src/loader.ts"))) return installed;
  throw new Error(
    "Missing node_modules/bend2rattle. Run `vp install` (or `bun install`) first.",
  );
}

function usage(): string {
  return [
    "usage: bun scripts/build-core.ts [--lane <name>]... [--check] [--help]",
    "",
    `lanes: ${ALL_LANES.join(", ")}`,
    "",
    "Without --check: proves each selected lane (book_load/book_valid, zero holes,",
    "zero @unsafe/foreign defs, strict import allowlist, and --verdict === 'ALL PROOFS CHECK'),",
    "emits src/core/<lane>.generated.mjs atomically, and updates core/core.lock.json.",
    "",
    "With --check: verifies proofs, fresh emitted bytes, and core/core.lock.json without writing.",
  ].join("\n");
}

function parseArgs(argv: string[]): { lanes: string[]; check: boolean; help: boolean } {
  const lanes: string[] = [];
  let check = false;
  let help = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "-h" || arg === "--help") {
      help = true;
    } else if (arg === "--check") {
      check = true;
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
  if (help) return { lanes, check, help };
  const selected = lanes.length > 0 ? [...new Set(lanes)] : discoverLanes();
  if (selected.length === 0) {
    throw new Error(`No Bend lanes found under ${CORE_DIR}`);
  }
  return { lanes: selected, check, help };
}

function discoverLanes(): string[] {
  if (!existsSync(CORE_DIR)) return [];
  const present = readdirSync(CORE_DIR, { withFileTypes: true })
    .filter((entry) => entry.isDirectory() && existsSync(join(CORE_DIR, entry.name, "kernel.bend")))
    .map((entry) => entry.name)
    .sort();
  return present;
}

function validateImports(file: string, bytes: Buffer, laneScratch: string): void {
  const text = bytes.toString("utf8");
  for (const line of text.split("\n")) {
    if (!/^\s*import\b/.test(line)) continue;
    if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
    const local = /^import (\.\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
    if (
      !local ||
      !INPUTS.some(
        (input) => resolve(laneScratch, input) === resolve(laneScratch, dirname(file), local[1]!),
      )
    ) {
      throw new Error(`Nonlocal or foreign Bend import in ${file}: ${line}`);
    }
  }
}

function runVerdictCli(compilerDir: string, laneScratch: string, lane: string): void {
  const defaultBend = join(homedir(), ".bend/bin/bend");
  const bendBin = process.env.BEND_BIN || (existsSync(defaultBend) ? defaultBend : "bend");
  const stdout = execFileSync(bendBin, ["PROOF.bend", "--verdict"], {
    cwd: laneScratch,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: { ...process.env, BEND_NO_TELEMETRY: "1" },
  }).trim();
  if (stdout !== "ALL PROOFS CHECK") {
    throw new Error(`core/${lane}: bend --verdict failed (bend cache ${compilerDir}):\n${stdout}`);
  }
}

function atomicWrite(target: string, content: string): void {
  mkdirSync(dirname(target), { recursive: true });
  const tmp = `${target}.${process.pid}.tmp`;
  try {
    writeFileSync(tmp, content, { mode: 0o644 });
    renameSync(tmp, target);
  } finally {
    rmSync(tmp, { force: true });
  }
}

function readExistingLock(): CoreLock | null {
  if (!existsSync(LOCK_FILE)) return null;
  const parsed = JSON.parse(readFileSync(LOCK_FILE, "utf8")) as Partial<CoreLock>;
  if (
    typeof parsed.bend !== "string" ||
    typeof parsed.compiler_lock_sha256 !== "string" ||
    typeof parsed.files !== "object" ||
    parsed.files === null
  ) {
    throw new Error(`Invalid lockfile format: ${LOCK_FILE}`);
  }
  return parsed as CoreLock;
}

async function buildLane(
  lane: string,
  ctx: {
    lock: { version: string; revision: string };
    lockSha256: string;
    compilerDir: string;
    checker: Checker;
    compiler: Loader;
    sha256Hex: (bytes: string | Uint8Array) => string;
  },
  check: boolean,
): Promise<{ hashes: Record<string, string> }> {
  const laneDir = join(CORE_DIR, lane);
  for (const name of INPUTS) {
    const p = join(laneDir, name);
    if (!existsSync(p)) {
      throw new Error(`Missing required lane file: ${p}`);
    }
  }
  const inputs = Object.fromEntries(
    INPUTS.map((name) => [name, readFileSync(join(laneDir, name))]),
  ) as Record<(typeof INPUTS)[number], Buffer>;

  const scratch = mkdtempSync(join(tmpdir(), `senpi-acp-core-${lane}-`));
  try {
    for (const [name, bytes] of Object.entries(inputs)) {
      validateImports(name, bytes, scratch);
      writeFileSync(join(scratch, name), bytes);
    }

    const book = ctx.checker.book_nil();
    const seen = new Map<string, string | null>();
    try {
      await ctx.checker.book_load(book, join(scratch, "PROOF.bend"), "", seen);
      ctx.checker.book_valid(book);
    } catch (error) {
      throw new Error(`core/${lane}: Bend proof rejected:\n${ctx.checker.err_show(error)}`, {
        cause: error,
      });
    }
    if (book.hols !== 0) {
      throw new Error(`core/${lane}: Bend proof incomplete (${book.hols} holes or unproved laws)`);
    }
    for (const [name, def] of Object.entries(book.tlds)) {
      if (def.$ === "Def" && !def.b && (def.u || def.i !== undefined)) {
        throw new Error(`core/${lane}: Bend proof contains unsafe/foreign definition: ${name}`);
      }
    }
    const allowed = new Set(
      [...INPUTS.map((name) => join(scratch, name)), join(ctx.compilerDir, "bend2/base.bend")].map(
        (p) => realpathSync(p),
      ),
    );
    if (seen.size !== allowed.size || [...seen.keys()].some((p) => !allowed.has(p))) {
      throw new Error(
        `core/${lane}: unexpected Bend import graph: ${JSON.stringify([...seen.keys()])}`,
      );
    }

    runVerdictCli(ctx.compilerDir, scratch, lane);

    const emitted = await ctx.compiler.load(
      pathToFileURL(join(scratch, "kernel.bend")).href,
      {},
      () => {
        throw new Error(`core/${lane}: Bend compiler unexpectedly delegated kernel import`);
      },
    );
    if (typeof emitted.source !== "string") {
      throw new Error(`core/${lane}: Bend compiler emitted no module source`);
    }

    const inputHashLines = INPUTS.map(
      (name) => ` * ${name}: ${ctx.sha256Hex(inputs[name])}`,
    ).join("\n");
    const license = readFileSync(join(ctx.compilerDir, "LICENSE"), "utf8");
    const generated = [
      "/** GENERATED by scripts/build-core.ts; do not edit.",
      ` * Bend ${ctx.lock.version} (${ctx.lock.revision})`,
      ` * Compiler lock: ${ctx.lockSha256}`,
      inputHashLines,
      ` * Decision source: core/${lane}/kernel.bend; JavaScript runtime emitted by Bend.`,
      " */",
      "/* Bend compiler runtime license (Apache-2.0):",
      license.replaceAll("*/", "* /"),
      " */",
      emitted.source,
    ].join("\n");

    for (const name of INPUTS) {
      if (!readFileSync(join(laneDir, name)).equals(inputs[name])) {
        throw new Error(`core/${lane}/${name} changed during build`);
      }
    }

    const outRel = `src/core/${lane}.generated.mjs`;
    const outPath = join(ROOT, outRel);
    if (check) {
      if (!existsSync(outPath) || readFileSync(outPath, "utf8") !== generated) {
        throw new Error(`${outRel} is missing or stale; run \`vp run build:core --lane ${lane}\``);
      }
    } else {
      atomicWrite(outPath, generated);
    }

    const hashes: Record<string, string> = {};
    for (const name of INPUTS) {
      hashes[`core/${lane}/${name}`] = ctx.sha256Hex(inputs[name]);
    }
    hashes[outRel] = ctx.sha256Hex(generated);
    return { hashes };
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) {
      throw new Error(`Refusing unsafe scratch cleanup path: ${scratch}`);
    }
    rmSync(scratch, { recursive: true, force: true });
  }
}

async function main(): Promise<void> {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log(usage());
    return;
  }

  const b2rRoot = resolveB2rRoot();
  const loaderMod = (await import(pathToFileURL(join(b2rRoot, "src/loader.ts")).href)) as {
    defaultLock: string;
    resolveCompilerCache: (lockPath: string) => {
      lock: { version: string; revision: string };
      lockSha256: string;
      compilerDir: string;
    };
    sha256Hex: (bytes: string | Uint8Array) => string;
  };
  const bendPathsMod = (await import(
    pathToFileURL(join(b2rRoot, "checker/bend-paths.ts")).href
  )) as {
    bendURL: (filename: string) => string;
  };

  const { lock, lockSha256, compilerDir } = loaderMod.resolveCompilerCache(loaderMod.defaultLock);
  if (lockSha256 !== EXPECTED_COMPILER_LOCK_SHA256) {
    throw new Error(
      `Unexpected Bend compiler lock SHA-256: got ${lockSha256}, expected ${EXPECTED_COMPILER_LOCK_SHA256}`,
    );
  }

  const checker = (await import(bendPathsMod.bendURL(join(compilerDir, "bend2/bend.ts")))) as Checker;
  const compiler = (await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href)) as Loader;

  const ctx = {
    lock,
    lockSha256,
    compilerDir,
    checker,
    compiler,
    sha256Hex: loaderMod.sha256Hex,
  };

  const allHashes: Record<string, string> = {};
  for (const lane of args.lanes) {
    const { hashes } = await buildLane(lane, ctx, args.check);
    Object.assign(allHashes, hashes);
    console.log(`${args.check ? "CHECKED" : "PROVED"} ${lane} (Bend ${lock.version}, zero holes, zero unsafe)`);
  }

  const existingLock = readExistingLock();
  if (args.check) {
    if (!existingLock) {
      throw new Error(`Missing ${LOCK_FILE}; run \`vp run build:core\``);
    }
    if (existingLock.bend !== `bend ${lock.version}`) {
      throw new Error(`core.lock.json Bend version mismatch: ${existingLock.bend} !== bend ${lock.version}`);
    }
    if (existingLock.compiler_lock_sha256 !== lockSha256) {
      throw new Error(`core.lock.json compiler_lock_sha256 mismatch`);
    }
    for (const [file, hash] of Object.entries(allHashes)) {
      if (existingLock.files[file] !== hash) {
        throw new Error(`${file} differs from core/core.lock.json; run \`vp run build:core\``);
      }
    }
    console.log(`LOCK OK (${args.lanes.length} lane(s) verified byte-identical)`);
  } else {
    const mergedFiles: Record<string, string> = {
      ...(existingLock?.compiler_lock_sha256 === lockSha256 ? existingLock.files : {}),
      ...allHashes,
    };
    const sortedFiles = Object.fromEntries(
      Object.entries(mergedFiles).sort(([a], [b]) => a.localeCompare(b)),
    );
    const nextLock: CoreLock = {
      bend: `bend ${lock.version}`,
      compiler_lock_sha256: lockSha256,
      files: sortedFiles,
    };
    atomicWrite(LOCK_FILE, `${JSON.stringify(nextLock, null, 2)}\n`);
    console.log(`LOCK WRITTEN core/core.lock.json (${Object.keys(sortedFiles).length} files)`);
  }
}

if (import.meta.main) {
  await main().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
