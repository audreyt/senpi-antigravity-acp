import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { describe, expect, test } from "vitest";
import { assertBool, assertNat, assertTag } from "../src/core/host.ts";
import { decideProviderGate } from "../src/core/policy.ts";
import { filterEnvVar } from "../src/core/env.ts";
import { resolveBridgeTarget } from "../src/core/permissions.ts";
import { keepConversationOnError } from "../src/core/protocol.ts";
import { preferredTier } from "../src/core/controls.ts";
import { canDispatchPrompt } from "../src/core/lifecycle.ts";
import { shouldPreserveVerbatim } from "../src/core/budget.ts";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const LANES = [
  "budget",
  "controls",
  "env",
  "lifecycle",
  "permissions",
  "policy",
  "protocol",
] as const;

interface CoreLockFile {
  readonly bend: string;
  readonly compiler_lock_sha256: string;
  readonly files: Record<string, string>;
}

function sha256File(relPath: string): string {
  const bytes = readFileSync(join(ROOT, relPath));
  return createHash("sha256").update(bytes).digest("hex");
}

function readCoreLock(): CoreLockFile {
  return JSON.parse(readFileSync(join(ROOT, "core/core.lock.json"), "utf8")) as CoreLockFile;
}

describe("core.lock.json integrity & generated kernel headers", () => {
  test("pins Bend 2.0.41 and compiler lock SHA-256 f9980ebf...", () => {
    const lock = readCoreLock();
    expect(lock.bend).toBe("bend 2.0.41");
    expect(lock.compiler_lock_sha256).toMatch(/^f9980ebf[0-9a-f]{56}$/);
    expect(Object.keys(lock.files).sort()).toEqual(
      [
        ...LANES.flatMap((lane) => [
          `core/${lane}/kernel.bend`,
          `core/${lane}/LAWS.bend`,
          `core/${lane}/PROOF.bend`,
        ]),
        ...LANES.map((lane) => `src/core/${lane}.generated.mjs`),
      ].sort(),
    );
  });

  test.each(LANES)("lane %s matches core.lock.json SHA-256 and generated header pins", (lane) => {
    const lock = readCoreLock();
    for (const rel of [
      `core/${lane}/kernel.bend`,
      `core/${lane}/LAWS.bend`,
      `core/${lane}/PROOF.bend`,
      `src/core/${lane}.generated.mjs`,
    ]) {
      expect(existsSync(join(ROOT, rel)), `missing ${rel}`).toBe(true);
      expect(sha256File(rel), `hash mismatch for ${rel}`).toBe(lock.files[rel]);
    }

    const header = readFileSync(join(ROOT, `src/core/${lane}.generated.mjs`), "utf8")
      .split("\n")
      .slice(0, 10)
      .join("\n");
    expect(header).toContain(`Compiler lock: ${lock.compiler_lock_sha256}`);
    expect(header).toContain(`kernel.bend: ${lock.files[`core/${lane}/kernel.bend`]}`);
    expect(header).toContain(`LAWS.bend: ${lock.files[`core/${lane}/LAWS.bend`]}`);
    expect(header).toContain(`PROOF.bend: ${lock.files[`core/${lane}/PROOF.bend`]}`);
  });
});

describe("runtime boundary guards (host.ts + all 7 adapters)", () => {
  test("host.ts rejects malformed constructor tags, non-nats, and non-booleans loudly", () => {
    expect(() => assertTag(null, ["A", "B"] as const, "ctx")).toThrow(TypeError);
    expect(() => assertTag({ $: "C" }, ["A", "B"] as const, "ctx")).toThrow(TypeError);
    expect(assertTag({ $: "A" }, ["A", "B"] as const, "ctx")).toBe("A");
    expect(() => assertNat(-1, "ctx")).toThrow(TypeError);
    expect(() => assertNat(1.5, "ctx")).toThrow(TypeError);
    expect(() => assertNat(Number.NaN, "ctx")).toThrow(TypeError);
    expect(() => assertBool("true", "ctx")).toThrow(TypeError);
  });

  test("all 7 exoskeletal adapters fail loudly with TypeError on invalid input tags", () => {
    expect(() =>
      decideProviderGate("BogusOp" as never, { kind: "AuthUnset" }, "FlagOff", "EnvAbsent", false),
    ).toThrow(TypeError);
    expect(() => filterEnvVar("BogusLane" as never, "VarAllowlisted", "ValNonEmpty")).toThrow(
      TypeError,
    );
    expect(() =>
      resolveBridgeTarget(
        "BogusName" as never,
        "TitleNone",
        "KindOther",
        "BagAbsent",
        "BagAbsent",
        true,
        true,
      ),
    ).toThrow(TypeError);
    expect(() => keepConversationOnError("BogusErr" as never)).toThrow(TypeError);
    expect(() => preferredTier("BogusReq" as never)).toThrow(TypeError);
    expect(() => canDispatchPrompt("BogusPhase" as never)).toThrow(TypeError);
    expect(() => shouldPreserveVerbatim("BogusKw" as never)).toThrow(TypeError);
  });
});

describe("LemmaScript manifest & escape-hatch audit", () => {
  test("all 6 shipped pure-TS modules exist with zero //@ extern or //@ assume escapes", () => {
    const raw = readFileSync(join(ROOT, "LemmaScript-files.txt"), "utf8");
    const files = raw
      .split(/\r?\n/)
      .map((line) => line.trim())
      .filter((line) => line.length > 0 && !line.startsWith("#"));
    expect(files).toEqual([
      "src/jsonc-strip.ts",
      "src/settings-marshal.ts",
      "src/permission-marshal.ts",
      "src/models-marshal.ts",
      "src/prompt-marshal.ts",
      "src/search-binding-marshal.ts",
    ]);
    for (const rel of files) {
      const source = readFileSync(join(ROOT, rel), "utf8");
      expect(source, `forbidden //@ extern in ${rel}`).not.toMatch(/\/\/@\s*extern\b/);
      expect(source, `forbidden //@ assume in ${rel}`).not.toMatch(/\/\/@\s*assume\b/);
      expect(source, `missing //@ verify in ${rel}`).toContain("//@ verify");
    }
  });

  test("LemmaScript-faults.json contains 6 unique-match planted mutations", () => {
    const faults = JSON.parse(readFileSync(join(ROOT, "LemmaScript-faults.json"), "utf8")) as Array<{
      file: string;
      name: string;
      from: string;
      to: string;
      expect?: string;
    }>;
    expect(faults).toHaveLength(6);
    for (const fault of faults) {
      const source = readFileSync(join(ROOT, fault.file), "utf8");
      const first = source.indexOf(fault.from);
      expect(first, `fault ${fault.name} target not found in ${fault.file}`).toBeGreaterThanOrEqual(0);
      expect(
        source.indexOf(fault.from, first + 1),
        `fault ${fault.name} target not unique in ${fault.file}`,
      ).toBe(-1);
    }
  });
});
