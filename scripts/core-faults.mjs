#!/usr/bin/env bun
/**
 * Planted-fault verification harness for the Bend exoskeletal core.
 *
 * Follows the 5-check Pocket Polis pattern, PLUS an independent AnTT `b2r prove`
 * refutation check on each broken kernel:
 *   1. Real kernel satisfies all hypotheses (`real/GIVEN.bend`)
 *   2. Real kernel satisfies the law at the witness (`real/PROMISE.bend`)
 *   3. Broken kernel still typechecks and satisfies hypotheses (`broken/GIVEN.bend`)
 *   4. Broken kernel VIOLATES the law at the witness (`broken/PROMISE.bend` fails)
 *   5. Broken kernel fails `PROOF.bend` (`broken/PROOF.bend` fails)
 *   6. `b2r 0.3.0` + AnTT `b2r prove` independently refuses the law on the broken kernel
 *      (`refuted` or `not found`, never `proved`)
 *
 * Usage:
 *   bun scripts/core-faults.mjs [LANE ...]
 */
import { execFile, spawnSync } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { availableParallelism, homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));
const defaultBend = join(homedir(), ".bend/bin/bend");
const bendBin = process.env.BEND_BIN || (existsSync(defaultBend) ? defaultBend : "bend");
const b2rCli = join(root, "node_modules/bend2rattle/src/cli.ts");

/** [lane, fault description, law name, witness map, exact unique from, replacement to] */
const FAULTS = [
  [
    "policy",
    "A4: invalid authMethod silently falls back to GeminiKey allow",
    "invalid_auth_always_denies",
    { op: "K.OpStream{}", gflag: "K.FlagOn{}", eflag: "K.EnvAbsent{}", sentinel: "False{}" },
    "    case AuthInvalid{}:\n      GateDeny{DenyInvalidAuth{}}",
    "    case AuthInvalid{}:\n      GateAllow{GeminiKey{}}",
  ],
  [
    "policy",
    "S3: unexecutable explicit env executable silently falls back to PATH",
    "explicit_exe_env_fails_closed",
    { s: "K.ExeMissing{}" },
    "    case ExeNotExecutable{}:\n      ExeFailClosed{}",
    "    case ExeNotExecutable{}:\n      ExeSearchPath{}",
  ],
  [
    "policy",
    "M2a: model_cache_meta_matches ignores executableMtimeMs mismatch across agy upgrades",
    "model_cache_mtime_mismatch_runs_probe",
    {
      forced: "False{}",
      has_entries: "True{}",
      schema_ok: "True{}",
      exe_known: "True{}",
      exe_matches: "True{}",
      mtime_known: "True{}",
      auth_known: "True{}",
      auth_matches: "True{}",
      now: "100n",
      fetched_at: "90n",
      ttl: "1000n",
    },
    "          Bool.and(mtime_matches,\n            Bool.and(auth_known, auth_matches))))))",
    "          Bool.and(True{},\n            Bool.and(auth_known, auth_matches))))))",
  ],
  [
    "policy",
    "M2b: decide_model_refresh_source ignores forced=True and returns stale disk cache",
    "refresh_forced_with_network_runs_probe",
    {
      disk_action: "K.UseCached{}",
      probed_ok: "False{}",
      probed_meta: "False{}",
      probed_at: "0n",
      disk_at: "10n",
    },
    "    case True{} True{}:\n      Bool.pick(ModelRefreshSource, Bool.and(allow_network, Bool.not(aborted)), RefreshRunProbe{}, RefreshUseStatic{})",
    "    case True{} True{}:\n      RefreshUseDisk{}",
  ],
  [
    "policy",
    "M2c: decide_model_refresh_source ignores newer matching in-memory probe over older disk cache",
    "refresh_probed_newer_beats_disk",
    {
      allow_network: "True{}",
      aborted: "False{}",
      disk_at: "10n",
      gap: "0n",
    },
    "        case UseCached{}:\n          Bool.pick(ModelRefreshSource, Bool.and(Bool.and(probed_ok, probed_meta_matches), Nat.is_lt(disk_at, probed_at)), RefreshUseProbed{}, RefreshUseDisk{})",
    "        case UseCached{}:\n          RefreshUseDisk{}",
  ],
  [
    "env",
    "Subscription lane leaks non-empty GEMINI_API_KEY",
    "sub_drops_gemini_key",
    { val: "K.ValNonEmpty{}" },
    "    case LaneGeminiKey{} VarGeminiKey{} ValNonEmpty{}:\n      KeepVar{}",
    "    case _ VarGeminiKey{} ValNonEmpty{}:\n      KeepVar{}",
  ],
  [
    "env",
    "E3: empty XDG_RUNTIME_DIR fails to fall back to /run/user/<uid>",
    "empty_xdg_uses_run_user",
    {},
    "        case ValEmpty{}:\n          match has_uid run_user_exists:\n            case True{} True{}:\n              UseRunUserUid{}",
    "        case ValEmpty{}:\n          match has_uid run_user_exists:\n            case True{} True{}:\n              LeaveRuntimeDirUnset{}",
  ],
  [
    "permissions",
    "Subscription lane approves a permission request instead of cancelling",
    "sub_always_cancels_permission",
    {
      s_ok: "True{}",
      turn_ok: "True{}",
      id_ok: "True{}",
      allow_ok: "True{}",
      nk: "K.NameBridgeCanonical{}",
      tk: "K.TitleNone{}",
      ck: "K.KindOther{}",
      rb: "K.BagAbsent{}",
      ab: "K.BagAbsent{}",
      agree: "True{}",
      tmatch: "True{}",
      opts: "K.MkOptionAvail{True{}, False{}, False{}, False{}}",
    },
    "    case PermSubscription{}:\n      MkPermDecision{False{}, PickCancel{}}",
    "    case PermSubscription{}:\n      MkPermDecision{True{}, PickAllowOnce{}}",
  ],
  [
    "permissions",
    "P1.3: active tool_call_update bypasses missing call_mcp_tool bag check",
    "tool_call_update_missing_bags_refused",
    {
      tk: "K.TitleNone{}",
      ck: "K.KindOther{}",
      agree: "False{}",
      tmatch: "False{}",
      allow_ok: "True{}",
    },
    "    case PermProvider{} _ StatActive{}:\n      guard_provider_by_name(StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist)",
    "    case PermProvider{} _ StatActive{}:\n      GuardAllow{}",
  ],
  [
    "protocol",
    "Bridge HTTP allows unauthenticated pre-body request instead of 401",
    "unauthed_pre_always_401",
    {
      m: "K.HttpPost{}",
      bs: "K.BodyOk{}",
      auth_post: "True{}",
      json_ok: "True{}",
      rpc_valid: "True{}",
      has_id: "True{}",
      mm: "K.McpToolsCall{}",
      tn_ok: "True{}",
    },
    "    case True{} False{} _:\n      Route401{}",
    "    case True{} False{} _:\n      Route204{}",
  ],
  [
    "protocol",
    "P1.7: JSON-RPC response matcher ignores strict safe-integer ID guard",
    "non_int_id_never_matches_response",
    { is_obj: "True{}", has_id: "True{}", matches: "True{}" },
    "        case True{} True{} True{}:\n          FrameMatchResponse{}",
    "        case True{} _ True{}:\n          FrameMatchResponse{}",
  ],
  [
    "controls",
    "SUB1: malformed config_option_update bypasses well-formed check",
    "malformed_config_update_drifts",
    {
      lane: "K.CtrlSubscription{}",
      hm: "True{}",
      m: "1n",
      ht: "False{}",
      t: "K.NoTier{}",
      seq: "1n",
      gap: "0n",
      hmo: "True{}",
      rm: "1n",
      hto: "False{}",
      rt: "K.NoTier{}",
    },
    "  base_ok = Bool.and(payload_well_formed, Bool.and(has_model_opt, Bool.and(has_model, Nat.is_eq(reported_model, model_id))))",
    "  base_ok = Bool.and(has_model_opt, Bool.and(has_model, Nat.is_eq(reported_model, model_id)))",
  ],
  [
    "lifecycle",
    "T1: can_dispatch_prompt permits prompt dispatch while session is non-idle (PhaseActive)",
    "active_never_dispatches",
    {},
    "    case PhaseDetachedReady{}:\n      True{}\n    case _:\n      False{}",
    "    case PhaseDetachedReady{}:\n      True{}\n    case _:\n      True{}",
  ],
  [
    "lifecycle",
    "T1b: TurnBeginDispatch from PhaseIdle leaves turn_active=False (detached refresh permission denial)",
    "dispatch_begin_sets_turn_active",
    { p: "K.PhaseIdle{}" },
    "        case PhaseIdle{}:\n          MkTurnTransition{True{}, PhaseActive{}, True{}}",
    "        case PhaseIdle{}:\n          MkTurnTransition{True{}, PhaseActive{}, False{}}",
  ],
  [
    "lifecycle",
    "T1c: TurnEndOrCancel from PhaseActive leaves turn_active=True after cancelled turn",
    "cancel_always_clears_turn_active",
    { p: "K.PhaseActive{}" },
    "        case PhaseActive{}:\n          MkTurnTransition{False{}, PhaseIdle{}, False{}}",
    "        case PhaseActive{}:\n          MkTurnTransition{False{}, PhaseIdle{}, True{}}",
  ],
  [
    "lifecycle",
    "T2: mixed parked+detached tool results reply parked instead of detaching first",
    "mixed_results_always_detach_first",
    { tc: "False{}", cc: "False{}", sc: "False{}" },
    "    case MixPartial{}:\n      ResDetachFirst{}",
    "    case MixPartial{}:\n      ResReplyParked{}",
  ],
  [
    "lifecycle",
    "H4: abort during detach immediately exposes CallAborted before FinishDetach",
    "abort_mid_detach_stays_private",
    { aborted: "False{}" },
    "        case CallDetaching{aborted}:\n          CallDetaching{True{}}",
    "        case CallDetaching{aborted}:\n          CallAborted{}",
  ],
  [
    "lifecycle",
    "T7: bridge stop ignores active lease count and stops live bridge",
    "active_lease_blocks_bridge_stop",
    { running: "True{}", rest: "0n", io: "False{}" },
    "    case True{} 1n+rest:\n      KeepBridge{}",
    "    case True{} 1n+rest:\n      StopBridge{}",
  ],
  [
    "lifecycle",
    "M1: host_session_closes_on_shutdown closes sibling sessions owned by another owner",
    "host_shutdown_never_closes_other_owner_gt",
    { reg: "K.RegCons{1n, 1n, K.RegNil{}}", sid: "1n", owner: "1n", gap: "0n" },
    "    case OwnerSome{owner}:\n      Bool.pick(ShutdownAction, Nat.is_eq(owner, closing_owner), CloseSession{}, KeepSession{})",
    "    case OwnerSome{owner}:\n      CloseSession{}",
  ],
  [
    "lifecycle",
    "M2: decide_host_binding_target writes sibling binding to caller log instead of owner log",
    "host_binding_never_writes_other_log",
    { reg: "K.RegCons{1n, 1n, K.RegNil{}}", sid: "1n", owner: "1n", caller: "2n" },
    "    case OwnerSome{owner}:\n      BindToOwner{owner}",
    "    case OwnerSome{owner}:\n      BindToOwner{caller}",
  ],
  [
    "lifecycle",
    "M3: host_allows_claim permits another owner to hijack an already-owned session",
    "host_claim_never_hijacks_owner_gt",
    { reg: "K.RegCons{1n, 1n, K.RegNil{}}", sid: "1n", owner: "1n", gap: "0n" },
    "    case OwnerSome{owner}:\n      Bool.pick(ClaimDecision, Nat.is_eq(owner, caller), ClaimAllow{}, ClaimDeny{})",
    "    case OwnerSome{owner}:\n      ClaimAllow{}",
  ],
  [
    "budget",
    "M6: schema compaction drops verbatim preservation for literal keywords",
    "literal_keywords_always_verbatim",
    {},
    "    case KwLiteral{}:\n      True{}",
    "    case KwLiteral{}:\n      False{}",
  ],
];

/** [lane, fault description, relative adapter file, test file, exact unique from, replacement to] */
const ADAPTER_FAULTS = [
  [
    "lifecycle",
    "A1 (adapter): decideHostBindingTarget passes constant empty registry instead of reg",
    "src/core/lifecycle.ts",
    "test/multi-session-isolation.test.ts",
    "  const raw = rawKernel.decide_host_binding_target(\n    toBendHostReg(reg),\n    nat(sessionId),\n    nat(callerOwner),\n  );",
    "  const raw = rawKernel.decide_host_binding_target(\n    toBendHostReg([]),\n    nat(sessionId),\n    nat(callerOwner),\n  );",
  ],
  [
    "lifecycle",
    "A2 (adapter): hostSessionClosesOnShutdown passes constant 1n instead of closingOwner",
    "src/core/lifecycle.ts",
    "test/multi-session-isolation.test.ts",
    "    rawKernel.host_session_closes_on_shutdown(toBendHostReg(reg), nat(closingOwner), nat(sessionId)),",
    "    rawKernel.host_session_closes_on_shutdown(toBendHostReg(reg), nat(1), nat(sessionId)),",
  ],
  [
    "policy",
    "A3 (adapter): decideModelCacheAction hardcodes mtimeMatches=true (replays v0.1.1 stale-binary bug)",
    "src/core/policy.ts",
    "test/model-cache-refresh.test.ts",
    "    policyKernel.decide_model_cache_action(\n      Boolean(forced),\n      Boolean(hasEntries),\n      Boolean(schemaOk),\n      Boolean(exeKnown),\n      Boolean(exeMatches),\n      Boolean(mtimeKnown),\n      Boolean(mtimeMatches),",
    "    policyKernel.decide_model_cache_action(\n      Boolean(forced),\n      Boolean(hasEntries),\n      Boolean(schemaOk),\n      Boolean(exeKnown),\n      Boolean(exeMatches),\n      Boolean(mtimeKnown),\n      true,",
  ],
  [
    "controls",
    "A4 (adapter): sessionNeedsControlReconfiguration falls back to raw reasoning on no-thought models",
    "src/session.ts",
    "test/model-cache-refresh.test.ts",
    "  const plan = planReconfig(\n    fields.controlState,\n    fields.internModelId(target.configModelId),\n    reasoningToEffortReq(desiredThought),\n    mask,\n    hasThoughtControl || desiredThought !== undefined,\n  );",
    "  const plan = planReconfig(\n    fields.controlState,\n    fields.internModelId(target.configModelId),\n    reasoningToEffortReq(desiredThought ?? reasoning),\n    mask,\n    hasThoughtControl || desiredThought !== undefined,\n  );",
  ],
];

function readLaws(source) {
  const laws = new Map();
  const words = source.replace(
    /^law (\w+):\n((?:[ \t]+.*\n?|\n(?=[ \t]))+)/gm,
    (_, name, body) => {
      laws.set(name, body);
      return "";
    },
  );
  return { laws, words };
}

function atExample(body, example) {
  const start = body.search(/^ {2}\{(?=[^\n]*)/m);
  if (start === -1) throw new Error(`Could not locate law conclusion in:\n${body}`);
  const binders = [...body.slice(0, start).matchAll(/^ {2}for \+?(\w+): (.+)$/gm)];
  const used = new Set();
  const fill = (text) =>
    binders.reduce((out, [, name, type]) => {
      if (type.startsWith("{")) return out;
      if (!Object.hasOwn(example, name)) throw new Error(`the example lacks ${name}`);
      used.add(name);
      const value = `(${example[name]} : ${type.replace(/^\+/, "")})`;
      return out.replace(new RegExp(`(?<![\\w.])${name}(?!\\w)`, "g"), () => value);
    }, text);
  const given = binders
    .filter(([, , type]) => type.startsWith("{"))
    .map(([, , type]) => fill(type));
  const promise = fill(body.slice(start).trim());
  for (const name of Object.keys(example)) {
    if (!used.has(name)) throw new Error(`the law has no ${name}`);
  }
  return { given, promise };
}

const claims = (words, statements) =>
  `${words}\n${statements
    .map((text, i) => `law claim_${i}:\n  ${text}\ndef claim_${i}():\n  {==}\n`)
    .join("\n")}`;

function holds(dir, file) {
  return new Promise((done, fail) => {
    execFile(
      bendBin,
      [file, "--verdict"],
      {
        cwd: dir,
        encoding: "utf8",
        maxBuffer: 64 * 1024 * 1024,
        env: { ...process.env, BEND_NO_TELEMETRY: "1" },
      },
      (error, stdout) => {
        if (error?.code === "ENOENT") return fail(new Error(`bend binary not found: ${bendBin}`));
        done({ ok: stdout.trim() === "ALL PROOFS CHECK", stdout });
      },
    );
  });
}

function b2rProveRefutes(brokenDir, crateOut, crateName, lawName) {
  const env = { ...process.env, BEND_NO_TELEMETRY: "1" };
  const emit = spawnSync(
    "bun",
    [
      b2rCli,
      "--structural",
      "--laws-module",
      "--allow-unproved-laws",
      "--kernel",
      join(brokenDir, "kernel.bend"),
      "--laws",
      join(brokenDir, "LAWS.bend"),
      "--crate-name",
      crateName,
      "--out",
      crateOut,
    ],
    { cwd: root, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, env },
  );
  if (emit.status !== 0) {
    throw new Error(`b2r emit failed on broken kernel:\n${emit.stdout}\n${emit.stderr}`);
  }
  const prove = spawnSync(
    "bun",
    [
      b2rCli,
      "prove",
      crateOut,
      "--kernel",
      join(brokenDir, "kernel.bend"),
      "--laws",
      join(brokenDir, "LAWS.bend"),
      "--json",
    ],
    { cwd: root, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, env },
  );
  let json;
  try {
    json = JSON.parse(prove.stdout);
  } catch {
    throw new Error(`b2r prove returned non-JSON (exit=${prove.status}):\n${prove.stdout}\n${prove.stderr}`);
  }
  const entry = (json.laws ?? []).find((l) => l.name === lawName);
  if (!entry) {
    throw new Error(`b2r prove JSON missing law '${lawName}'`);
  }
  if (entry.status !== "refuted" && entry.status !== "not found") {
    throw new Error(
      `b2r prove did not refute broken law '${lawName}' (status=${entry.status}, exit=${prove.status})`,
    );
  }
  return entry.status;
}

async function plant([lane, fault, law, example, from, to], scratch, index) {
  const source = (name) => readFileSync(join(root, "core", lane, name), "utf8");
  const kernel = source("kernel.bend");
  if (kernel.split(from).length !== 2) {
    throw new Error(`${lane}/${law}: the text to break must occur exactly once (found ${kernel.split(from).length - 1})`);
  }
  const { laws, words } = readLaws(source("LAWS.bend"));
  if (!laws.has(law)) throw new Error(`${lane}: no law ${law}`);
  const { given, promise } = atExample(laws.get(law), example);

  const real = join(scratch, `${index}-real`);
  const broken = join(scratch, `${index}-broken`);
  const crateOut = join(scratch, `${index}-crate`);
  for (const dir of [real, broken]) {
    mkdirSync(dir);
    cpSync(join(root, "core", lane), dir, { recursive: true });
    writeFileSync(join(dir, "GIVEN.bend"), claims(words, given));
    writeFileSync(join(dir, "PROMISE.bend"), claims(words, [promise]));
  }
  writeFileSync(join(broken, "kernel.bend"), kernel.replace(from, () => to));

  const [realGiven, realPromise, brokenGiven, brokenPromise, proofs] = await Promise.all([
    holds(real, "GIVEN.bend"),
    holds(real, "PROMISE.bend"),
    holds(broken, "GIVEN.bend"),
    holds(broken, "PROMISE.bend"),
    holds(broken, "PROOF.bend"),
  ]);
  const wrong =
    (!realGiven.ok && ["the example does not meet what the law assumes", realGiven]) ||
    (!realPromise.ok && ["the law does not hold on the real kernel", realPromise]) ||
    (!brokenGiven.ok && ["the broken kernel does not check, or the assumption changed too", brokenGiven]) ||
    (brokenPromise.ok && ["the promise still holds on the broken kernel", brokenPromise]) ||
    (proofs.ok && ["the proofs accept the broken kernel", proofs]);
  if (wrong) throw new Error(`${lane}/${law}: ${wrong[0]}\n${wrong[1].stdout.trim()}`);

  const anttStatus = b2rProveRefutes(broken, crateOut, `fault_${lane}_${index}`, law);
  return `CAUGHT ${lane.padEnd(11)} ${fault}\n                  by ${law} (Bend rejected + AnTT ${anttStatus})`;
}

const verifiedCleanAdapterTests = new Set();

function plantAdapter([lane, fault, relFile, testFile, from, to], scratch, index) {
  const source = readFileSync(join(root, relFile), "utf8");
  if (source.split(from).length !== 2) {
    throw new Error(`${lane}/${relFile}: adapter mutant target must occur exactly once (found ${source.split(from).length - 1})`);
  }
  const env = { ...process.env, BEND_NO_TELEMETRY: "1" };
  if (!verifiedCleanAdapterTests.has(testFile)) {
    const clean = spawnSync("bunx", ["vitest", "run", testFile], {
      cwd: root,
      encoding: "utf8",
      env,
      maxBuffer: 16 * 1024 * 1024,
    });
    if (clean.status !== 0) {
      throw new Error(`${lane}/${relFile}: baseline ${testFile} failed before adapter mutation:\n${clean.stdout}\n${clean.stderr}`);
    }
    verifiedCleanAdapterTests.add(testFile);
  }
  const work = join(scratch, `adapter-${index}`);
  mkdirSync(work, { recursive: true });
  for (const name of ["src", "test", "types", "core", "package.json", "tsconfig.json", "vitest.config.ts"]) {
    const srcPath = join(root, name);
    if (existsSync(srcPath)) {
      cpSync(srcPath, join(work, name), { recursive: true });
    }
  }
  symlinkSync(join(root, "node_modules"), join(work, "node_modules"));
  writeFileSync(join(work, relFile), source.replace(from, () => to));

  const tsc = spawnSync("bun", ["run", "typecheck"], { cwd: work, encoding: "utf8", env });
  if (tsc.status !== 0) {
    throw new Error(`${lane}/${relFile}: mutated adapter failed typecheck:\n${tsc.stdout}\n${tsc.stderr}`);
  }
  const vitest = spawnSync("bunx", ["vitest", "run", testFile], {
    cwd: work,
    encoding: "utf8",
    env,
    maxBuffer: 16 * 1024 * 1024,
  });
  if (vitest.status === 0) {
    throw new Error(`${lane}/${relFile}: ${testFile} STILL PASSED on mutated adapter (${fault})`);
  }
  return `CAUGHT ${lane.padEnd(11)} ${fault}\n                  by ${testFile} (baseline ok + tsc ok + vitest rejected)`;
}

if (!existsSync(b2rCli)) {
  console.error(`Missing ${b2rCli}. Run \`vp install\` first.`);
  process.exit(1);
}

const only = process.argv.slice(2);
const todo = FAULTS.filter(([lane]) => only.length === 0 || only.includes(lane));
const todoAdapter = ADAPTER_FAULTS.filter(
  ([lane]) => only.length === 0 || only.includes(lane) || only.includes("adapter"),
);
if (todo.length === 0 && todoAdapter.length === 0) {
  console.error(`no faults configured for: ${only.join(", ")}`);
  process.exit(2);
}

const scratch = mkdtempSync(join(tmpdir(), "senpi-acp-faults-"));
try {
  const results = new Array(todo.length);
  let next = 0;
  const worker = async () => {
    while (next < todo.length) {
      const i = next++;
      results[i] = await plant(todo[i], scratch, i).catch((error) => error);
    }
  };
  const concurrency = Math.max(1, Math.min(4, availableParallelism() >> 1));
  await Promise.all(Array.from({ length: concurrency }, worker));
  const adapterResults = todoAdapter.map((spec, i) => {
    try {
      return plantAdapter(spec, scratch, i);
    } catch (error) {
      return error;
    }
  });
  const allResults = [...results, ...adapterResults];
  const failures = allResults.filter((result) => result instanceof Error);
  for (const result of allResults) {
    console.log(result instanceof Error ? `MISSED ${result.message}` : result);
  }
  const lanes = new Set([...todo, ...todoAdapter].map(([lane]) => lane)).size;
  console.log(
    `${allResults.length - failures.length} of ${allResults.length} planted faults caught (${todo.length} kernel, ${todoAdapter.length} adapter), in ${lanes} lanes`,
  );
  if (failures.length > 0) process.exitCode = 1;
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
