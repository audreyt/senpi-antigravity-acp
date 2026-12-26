/**
 * Runs upstream `anthropics/rattle` x86-64-v3 ELF machine-code verification on the
 * offline `Try` Omarchy VM (`rattle-prove-upstream`, zero Bazel) and executes
 * every emitted ELF under `qemu-x86_64-static`.
 *
 * Usage:
 *   bun scripts/verify-rattle-try.ts                 # verify all 7 crates on Try
 *   bun scripts/verify-rattle-try.ts --lane env      # verify selected lane(s)
 *   bun scripts/verify-rattle-try.ts --write-receipts
 *   bun scripts/verify-rattle-try.ts --check         # offline SHA-256 freshness check
 *
 * Env overrides:
 *   RATTLE_TRY_HOST   SSH host alias (default: "Try")
 *   RATTLE_THREADS    Prover thread count (default: "6")
 */
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ALL_LANES = [
  "policy",
  "env",
  "permissions",
  "protocol",
  "controls",
  "lifecycle",
  "budget",
] as const;

type Lane = (typeof ALL_LANES)[number];

interface CrateReceipt {
  readonly lane: Lane;
  readonly crateName: string;
  readonly specSha256: string;
  readonly kernelRtSha256: string;
  readonly lawsRtSha256: string;
  readonly proofsLibSha256: string;
  readonly elfSha256: string;
  readonly elfBytes: number;
  readonly theoremBytes: number;
  readonly axioms: 0;
  readonly qemuExitCode: number;
  readonly wallSec: number;
  readonly target: "x86_64-linux";
  readonly processor: "x86-64-v3";
}

interface ReceiptFile {
  readonly schemaVersion: 1;
  readonly verifiedAt: string;
  readonly host: string;
  readonly driver: string;
  readonly rattleBinarySha256: string;
  readonly rattleBinaryBytes: number;
  readonly logicHashesSha256: string;
  readonly linuxLogicHashesSha256: string;
  readonly crates: readonly CrateReceipt[];
}

const ROOT = resolve(fileURLToPath(new URL("..", import.meta.url)));
const CRATES_DIR = join(ROOT, "proofs", "crates");
const RECEIPTS_PATH = join(ROOT, "proofs", "rattle-x86_64-receipts.json");
const REMOTE_WORK = "/tmp/senpi-rattle-verify";

function sha256File(path: string): string {
  return createHash("sha256").update(readFileSync(path)).digest("hex");
}

function parseArgs(argv: readonly string[]): {
  readonly lanes: Lane[];
  readonly writeReceipts: boolean;
  readonly check: boolean;
  readonly help: boolean;
} {
  const lanes: Lane[] = [];
  let writeReceipts = false;
  let check = false;
  let help = false;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i]!;
    if (arg === "--help" || arg === "-h") {
      help = true;
    } else if (arg === "--write-receipts") {
      writeReceipts = true;
    } else if (arg === "--check") {
      check = true;
    } else if (arg === "--lane") {
      const value = argv[++i];
      if (!value || !(ALL_LANES as readonly string[]).includes(value)) {
        throw new Error(`Invalid --lane value "${value ?? ""}"; expected one of [${ALL_LANES.join(", ")}]`);
      }
      lanes.push(value as Lane);
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }
  return { lanes: lanes.length > 0 ? lanes : [...ALL_LANES], writeReceipts, check, help };
}

function checkOffline(lanes: readonly Lane[]): void {
  if (!existsSync(RECEIPTS_PATH)) {
    throw new Error(`Missing receipts file: ${RECEIPTS_PATH}`);
  }
  const receipts = JSON.parse(readFileSync(RECEIPTS_PATH, "utf8")) as ReceiptFile;
  const byLane = new Map(receipts.crates.map((entry) => [entry.lane, entry]));
  for (const lane of lanes) {
    const entry = byLane.get(lane);
    if (!entry) throw new Error(`Missing Rattle receipt for lane "${lane}"`);
    const dir = join(CRATES_DIR, lane);
    const checks: readonly [string, string][] = [
      ["specs/Lib.antt", entry.specSha256],
      ["src/kernel.rt", entry.kernelRtSha256],
      ["src/laws.rt", entry.lawsRtSha256],
      ["proofs/Lib.antt", entry.proofsLibSha256],
    ];
    for (const [rel, expected] of checks) {
      const actual = sha256File(join(dir, rel));
      if (actual !== expected) {
        throw new Error(`Stale Rattle receipt for ${lane}/${rel}: expected ${expected}, got ${actual}`);
      }
    }
    if (entry.axioms !== 0 || entry.qemuExitCode !== 0) {
      throw new Error(`Invalid Rattle receipt for ${lane}: axioms=${entry.axioms}, qemuExitCode=${entry.qemuExitCode}`);
    }
    console.log(`RATTLE RECEIPT OK ${lane} elf=${entry.elfSha256.slice(0, 12)} axioms=0 qemu=0`);
  }
}

function verifyOnTry(lanes: readonly Lane[], writeReceipts: boolean): void {
  const host = process.env.RATTLE_TRY_HOST ?? "Try";
  const threadsRaw = Number.parseInt(process.env.RATTLE_THREADS ?? "6", 10);
  const threads = Number.isInteger(threadsRaw) && threadsRaw >= 1 ? threadsRaw : 6;

  const tarProc = spawnSync(
    "tar",
    ["--exclude=._*", "--exclude=.DS_Store", "-cf", "-", "-C", CRATES_DIR, ...lanes],
    {
      env: { ...process.env, COPYFILE_DISABLE: "1" },
      maxBuffer: 64 * 1024 * 1024,
    },
  );
  if (tarProc.status !== 0) {
    throw new Error(`Failed to pack crates: ${tarProc.stderr.toString("utf8")}`);
  }

  const laneList = lanes.join(" ");
  const remoteScript = [
    "set -euo pipefail",
    `rm -rf ${REMOTE_WORK}`,
    `mkdir -p ${REMOTE_WORK}/crates ${REMOTE_WORK}/out`,
    `tar -xf - -C ${REMOTE_WORK}/crates`,
    `find ${REMOTE_WORK}/crates -name '._*' -delete`,
    `echo "META rattle_sha=$(sha256sum ~/rattle-upstream/bin/rattle | awk '{print $1}') rattle_bytes=$(stat -c %s ~/rattle-upstream/bin/rattle) logic_sha=$(sha256sum ~/rattle-upstream/checked/logic.hashes | awk '{print $1}') linux_logic_sha=$(sha256sum ~/rattle-upstream/checked/linux_logic.hashes | awk '{print $1}')"`,
    `for l in ${laneList}; do`,
    `  printf '#![targets("x86_64-linux")]\\n\\npub mod kernel;\\npub mod laws;\\n\\nfn main() -> u8 {\\n    0\\n}\\n' > "${REMOTE_WORK}/crates/$l/src/main.rt"`,
    `  echo "=== PROVING senpi_$l ==="`,
    `  t0=$(date +%s)`,
    `  rattle-prove-upstream "${REMOTE_WORK}/crates/$l" "senpi_$l" "${REMOTE_WORK}/out/senpi_$l" --threads ${threads}`,
    `  test ! -e "${REMOTE_WORK}/out/senpi_$l.axioms"`,
    `  qemu-x86_64-static "${REMOTE_WORK}/out/senpi_$l"`,
    `  q=$?`,
    `  t1=$(date +%s)`,
    `  echo "RESULT lane=$l wall=$((t1-t0)) qemu_exit=$q elf_sha=$(sha256sum "${REMOTE_WORK}/out/senpi_$l" | awk '{print $1}') elf_bytes=$(stat -c %s "${REMOTE_WORK}/out/senpi_$l") thm_bytes=$(stat -c %s "${REMOTE_WORK}/out/senpi_$l.proofs/senpi_$l.theorem") axioms=0"`,
    `done`,
  ].join("\n");

  const sshProc = spawnSync("ssh", ["-o", "BatchMode=yes", host, remoteScript], {
    input: tarProc.stdout,
    maxBuffer: 64 * 1024 * 1024,
  });
  const stdout = sshProc.stdout.toString("utf8");
  const stderr = sshProc.stderr.toString("utf8");
  process.stdout.write(stdout);
  if (sshProc.status !== 0) {
    process.stderr.write(stderr);
    throw new Error(`Try Rattle verification failed with exit ${sshProc.status}`);
  }

  const metaMatch =
    /META rattle_sha=([0-9a-f]{64}) rattle_bytes=(\d+) logic_sha=([0-9a-f]{64}) linux_logic_sha=([0-9a-f]{64})/.exec(
      stdout,
    );
  if (!metaMatch) {
    throw new Error("Missing META line in Try verification output");
  }

  const crates: CrateReceipt[] = [];
  for (const lane of lanes) {
    const re = new RegExp(
      `RESULT lane=${lane} wall=(\\d+) qemu_exit=(\\d+) elf_sha=([0-9a-f]{64}) elf_bytes=(\\d+) thm_bytes=(\\d+) axioms=0`,
    );
    const match = re.exec(stdout);
    if (!match) throw new Error(`Missing RESULT line for lane "${lane}"`);
    const dir = join(CRATES_DIR, lane);
    crates.push({
      lane,
      crateName: `senpi_${lane}`,
      specSha256: sha256File(join(dir, "specs", "Lib.antt")),
      kernelRtSha256: sha256File(join(dir, "src", "kernel.rt")),
      lawsRtSha256: sha256File(join(dir, "src", "laws.rt")),
      proofsLibSha256: sha256File(join(dir, "proofs", "Lib.antt")),
      elfSha256: match[3]!,
      elfBytes: Number(match[4]!),
      theoremBytes: Number(match[5]!),
      axioms: 0,
      qemuExitCode: Number(match[2]!),
      wallSec: Number(match[1]!),
      target: "x86_64-linux",
      processor: "x86-64-v3",
    });
  }

  if (writeReceipts) {
    const mergedByLane = new Map<Lane, CrateReceipt>();
    if (existsSync(RECEIPTS_PATH) && lanes.length < ALL_LANES.length) {
      const existing = JSON.parse(readFileSync(RECEIPTS_PATH, "utf8")) as ReceiptFile;
      for (const entry of existing.crates) {
        mergedByLane.set(entry.lane, entry);
      }
    }
    for (const entry of crates) {
      mergedByLane.set(entry.lane, entry);
    }
    const mergedCrates = ALL_LANES.flatMap((lane) => {
      const entry = mergedByLane.get(lane);
      return entry ? [entry] : [];
    });
    const payload: ReceiptFile = {
      schemaVersion: 1,
      verifiedAt: new Date().toISOString(),
      host: "Try Omarchy (local offline kit ~/rattle-upstream)",
      driver: "rattle-prove-upstream (anthropics/rattle x86-64-v3 static-pie, no Bazel)",
      rattleBinarySha256: metaMatch[1]!,
      rattleBinaryBytes: Number(metaMatch[2]!),
      logicHashesSha256: metaMatch[3]!,
      linuxLogicHashesSha256: metaMatch[4]!,
      crates: mergedCrates,
    };
    const tmp = `${RECEIPTS_PATH}.tmp`;
    writeFileSync(tmp, `${JSON.stringify(payload, null, 2)}\n`, "utf8");
    renameSync(tmp, RECEIPTS_PATH);
    console.log(`WROTE ${RECEIPTS_PATH} (${mergedCrates.length} crates)`);
  }
}

const args = parseArgs(process.argv.slice(2));
if (args.help) {
  console.log(
    "usage: bun scripts/verify-rattle-try.ts [--lane <name>]... [--write-receipts] [--check]",
  );
  process.exit(0);
}
if (args.check) {
  checkOffline(args.lanes);
} else {
  verifyOnTry(args.lanes, args.writeReceipts);
}
