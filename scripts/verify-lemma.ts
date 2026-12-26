#!/usr/bin/env bun
/**
 * LemmaScript 0.6.24 (Dafny 4.11.0) verification gate for shipped pure TS shell modules.
 *
 * Reads LemmaScript-files.txt (one relative path per non-empty, non-comment line)
 * or explicit `--file <path>` arguments. Copies target files into a temporary scratch
 * directory so `.dfy`, `.dfy.gen`, and `.lemmascript/` artifacts never pollute `src/`.
 *
 * Usage:
 *   bun scripts/verify-lemma.ts [--file <path>]... [--faults] [--help]
 *
 * Environment:
 *   LEMMASCRIPT_BIN  Path to LemmaScript CLI (default: ~/.local/bin/lsc)
 */
import { spawnSync } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const MANIFEST_PATH = join(ROOT, "LemmaScript-files.txt");
const FAULTS_PATH = join(ROOT, "LemmaScript-faults.json");
const DEFAULT_LSC = join(homedir(), ".local/bin/lsc");

export interface LemmaFaultSpec {
  readonly file: string;
  readonly name: string;
  readonly from: string;
  readonly to: string;
  readonly expect?: string;
}

function usage(): string {
  return [
    "usage: bun scripts/verify-lemma.ts [--file <path>]... [--faults] [--help]",
    "",
    "Verifies listed pure TS shell modules with `lsc check --backend=dafny`.",
    "Rejects any `//@ extern` or `//@ assume` escape hatches and requires",
    "Dafny output matching `/\\b([1-9]\\d*) verified, 0 errors\\b/`.",
    "",
    "With --faults: plants 1-line mutations from LemmaScript-faults.json in scratch copies,",
    "verifies `//@` annotations remain byte-identical, and asserts Dafny rejects each fault.",
  ].join("\n");
}

function parseArgs(argv: string[]): { files: string[]; faults: boolean; help: boolean } {
  const files: string[] = [];
  let faults = false;
  let help = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "-h" || arg === "--help") {
      help = true;
    } else if (arg === "--faults") {
      faults = true;
    } else if (arg === "--file") {
      const value = argv[++i];
      if (!value || value.startsWith("-")) {
        throw new Error("--file requires a relative or absolute .ts file path");
      }
      files.push(value);
    } else {
      throw new Error(`Unknown option: ${arg}\n${usage()}`);
    }
  }
  return { files, faults, help };
}

function readManifestFiles(): string[] {
  if (!existsSync(MANIFEST_PATH)) {
    throw new Error(`Missing ${MANIFEST_PATH}`);
  }
  const lines = readFileSync(MANIFEST_PATH, "utf8").split(/\r?\n/);
  const entries: string[] = [];
  for (const raw of lines) {
    const trimmed = raw.trim();
    if (!trimmed || trimmed.startsWith("#")) continue;
    entries.push(trimmed);
  }
  return entries;
}

function resolveLsc(): string {
  const lsc = process.env.LEMMASCRIPT_BIN || DEFAULT_LSC;
  if (!existsSync(lsc)) {
    throw new Error(
      `LemmaScript CLI not found at ${lsc}. Install LemmaScript 0.6.24 or set LEMMASCRIPT_BIN.`,
    );
  }
  return lsc;
}

function assertNoForbiddenAnnotations(filePath: string, source: string): void {
  const lines = source.split(/\r?\n/);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]!;
    const match = /\/\/@\s*(extern|assume)\b/.exec(line);
    if (match) {
      throw new Error(
        `Forbidden LemmaScript escape hatch '//@ ${match[1]}' in ${filePath}:${i + 1}`,
      );
    }
  }
}

function extractAnnotations(source: string): string {
  return source
    .split(/\r?\n/)
    .filter((line) => line.includes("//@"))
    .join("\n");
}

function runLscCheck(
  lsc: string,
  targetPath: string,
  cwd: string,
): { status: number; output: string } {
  const result = spawnSync(lsc, ["check", "--backend=dafny", targetPath], {
    cwd,
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
    timeout: 90_000,
  });
  if (result.error) {
    throw new Error(`Failed to execute ${lsc}: ${result.error.message}`);
  }
  const status = result.status ?? 1;
  const output = `${result.stdout ?? ""}\n${result.stderr ?? ""}`.trim();
  return { status, output };
}

function copyIntoScratch(scratch: string, relOrAbs: string): string {
  const abs = resolve(ROOT, relOrAbs);
  if (!existsSync(abs)) {
    throw new Error(`LemmaScript target file not found: ${abs}`);
  }
  const srcRoot = join(ROOT, "src");
  if (abs.startsWith(srcRoot + sep)) {
    const scratchSrc = join(scratch, "src");
    cpSync(srcRoot, scratchSrc, { recursive: true });
    return join(scratchSrc, abs.slice(srcRoot.length + 1));
  }
  const base = abs.slice(dirname(abs).length + 1);
  const dest = join(scratch, base);
  cpSync(abs, dest);
  return dest;
}

function verifyFiles(lsc: string, files: readonly string[]): void {
  if (files.length === 0) {
    throw new Error(
      "No LemmaScript files listed in LemmaScript-files.txt (pass --file <path> or register shipped modules).",
    );
  }
  for (const file of files) {
    const abs = resolve(ROOT, file);
    if (!existsSync(abs)) {
      throw new Error(`LemmaScript target file not found: ${abs}`);
    }
    const source = readFileSync(abs, "utf8");
    assertNoForbiddenAnnotations(file, source);
    const scratch = mkdtempSync(join(tmpdir(), "senpi-acp-lemma-"));
    try {
      const staged = copyIntoScratch(scratch, file);
      const t0 = performance.now();
      const { status, output } = runLscCheck(lsc, staged, dirname(staged));
      const elapsedSec = ((performance.now() - t0) / 1000).toFixed(2);
      const verdict = /\b([1-9]\d*) verified, 0 errors\b/.exec(output);
      if (status !== 0 || !verdict) {
        throw new Error(
          `LemmaScript Dafny check failed for ${file} (exit=${status}, ${elapsedSec}s):\n${output}`,
        );
      }
      console.log(`LEMMA OK    ${file}: ${verdict[1]} verified, 0 errors (${elapsedSec}s)`);
    } finally {
      if (!scratch.startsWith(resolve(tmpdir()) + sep)) {
        throw new Error(`Refusing unsafe scratch cleanup path: ${scratch}`);
      }
      rmSync(scratch, { recursive: true, force: true });
    }
  }
}

function verifyFaults(lsc: string): void {
  if (!existsSync(FAULTS_PATH)) {
    throw new Error(`Missing ${FAULTS_PATH} required for --faults mode`);
  }
  const faults = JSON.parse(readFileSync(FAULTS_PATH, "utf8")) as LemmaFaultSpec[];
  if (!Array.isArray(faults) || faults.length === 0) {
    throw new Error(`${FAULTS_PATH} must be a non-empty JSON array of fault specs`);
  }
  for (const fault of faults) {
    const abs = resolve(ROOT, fault.file);
    if (!existsSync(abs)) {
      throw new Error(`Fault target file not found: ${fault.file}`);
    }
    const original = readFileSync(abs, "utf8");
    assertNoForbiddenAnnotations(fault.file, original);
    const parts = original.split(fault.from);
    if (parts.length !== 2) {
      throw new Error(
        `Fault '${fault.name}' in ${fault.file}: 'from' snippet must match exactly once (found ${parts.length - 1})`,
      );
    }
    const mutated = `${parts[0]}${fault.to}${parts[1]}`;
    if (extractAnnotations(original) !== extractAnnotations(mutated)) {
      throw new Error(
        `Fault '${fault.name}' in ${fault.file}: mutation altered //@ annotations`,
      );
    }
    const scratch = mkdtempSync(join(tmpdir(), "senpi-acp-lemma-fault-"));
    try {
      const staged = copyIntoScratch(scratch, fault.file);
      writeFileSync(staged, mutated, "utf8");
      const { status, output } = runLscCheck(lsc, staged, dirname(staged));
      if (status === 0) {
        throw new Error(
          `MISSED fault '${fault.name}' (${fault.file}): Dafny unexpectedly accepted mutated file!\n${output}`,
        );
      }
      const pattern = fault.expect
        ? new RegExp(fault.expect)
        : /could not be proved|assertion might not hold|postcondition|invariant/i;
      if (!pattern.test(output)) {
        throw new Error(
          `Fault '${fault.name}' (${fault.file}) exited ${status}, but without expected Dafny proof failure:\n${output}`,
        );
      }
      console.log(`CAUGHT      ${fault.file} :: ${fault.name} (exit=${status})`);
    } finally {
      if (!scratch.startsWith(resolve(tmpdir()) + sep)) {
        throw new Error(`Refusing unsafe scratch cleanup path: ${scratch}`);
      }
      rmSync(scratch, { recursive: true, force: true });
    }
  }
  console.log(`LEMMA FAULTS CAUGHT ${faults.length}/${faults.length}`);
}

function main(): void {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log(usage());
    return;
  }
  const lsc = resolveLsc();
  if (args.faults) {
    verifyFaults(lsc);
    return;
  }
  const files = args.files.length > 0 ? args.files : readManifestFiles();
  verifyFiles(lsc, files);
}

if (import.meta.main) {
  try {
    main();
  } catch (error: unknown) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
