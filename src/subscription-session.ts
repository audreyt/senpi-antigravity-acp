/**
 * Tool-free private subscription-delegation ACP session runner.
 * Zero `zod` dependency: uses pure zero-dep runtime input validators.
 * Every control, permission, tool-update, and output-cap decision routes strictly through:
 * - `src/core/controls.ts` (SUB1: rejects empty/malformed `configOptions`, verifies readback & drift for explicit & omitted `thought_level`)
 * - `src/core/permissions.ts` (SUB2: `PermSubscription` cancels permissions & refuses all active `tool_call`/`tool_call_update`)
 * - `src/core/protocol.ts` (SUB3: pre-concat 1 MB output cap via `checkSubOutputAppend`)
 * Model catalog parses ONLY `configOptions[model].options`, rejecting legacy tier-suffixed `availableModels`.
 */
import { type ChildProcessWithoutNullStreams, spawn } from "node:child_process";
import { mkdtemp, rm } from "node:fs/promises";
import { setTimeout as sleep } from "node:timers/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  AcpClient,
  type AcpConfigOption,
  type AcpPermissionRequest,
  AcpRpcError,
  classifyPermissionInputs,
  decidePermissionOutcome,
} from "./acp-client.ts";
import {
  AGY_ACP_LAUNCH_ARGS,
  BRIDGE_SERVER_NAME,
  BRIDGE_TOOL_PREFIX,
  SETTINGS_KEY,
} from "./constants.ts";
import {
  checkTurnConfigUpdate,
  type ControlState,
  initialControlState,
  type TierTag,
  verifyModelReadback,
  verifyThoughtReadback,
} from "./core/controls.ts";
import {
  guardToolUpdate,
  type ToolStatusTag,
  type UpdateKindTag,
} from "./core/permissions.ts";
import { checkSubOutputAppend } from "./core/protocol.ts";
import { agyChildEnvironment } from "./environment.ts";
import { SUBSCRIPTION_TIMEOUT_MINUTES, type SubscriptionSettings } from "./subscription-settings.ts";
import { prepareSessionWorkspace } from "./workspace.ts";

const TASK_INSTRUCTIONS =
  "Complete the supplied task using only the supplied context. No tools are available.";
const DEFAULT_CLEANUP_TIMEOUT_MS = 2_000;
const GROUP_POLL_MS = 25;
const MAX_SUB_OUTPUT_CHARS = 1_000_000;

export class SubscriptionDelegationError extends Error {
  readonly reason: string;

  constructor(reason: string) {
    super(`Antigravity subscription delegation: ${reason}`);
    this.name = "SubscriptionDelegationError";
    this.reason = reason;
  }
}

export type SubscriptionTask = {
  readonly task: string;
  readonly model: string;
  readonly thought_level?: string;
};

export type SubscriptionSessionInput = {
  readonly executable: string;
  readonly settings: SubscriptionSettings;
  readonly signal?: AbortSignal;
  readonly task?: SubscriptionTask;
  readonly cleanupTimeoutMs?: number;
};

export type SubscriptionCatalogResult = {
  readonly models: readonly { readonly id: string; readonly label: string }[];
  readonly model: { readonly currentValue?: string | undefined; readonly values: readonly string[] };
  readonly thought_level: {
    readonly currentValue?: string | undefined;
    readonly values: readonly string[];
  };
};

export type SubscriptionTaskResult = {
  readonly model: string;
  readonly thought_level?: string;
  readonly text: string;
  readonly stopReason: string;
};

type ValidatedChoice = { readonly value: string; readonly name?: string };
type ValidatedConfigOption = {
  readonly id: string;
  readonly category?: string;
  readonly currentValue?: string;
  readonly options?: readonly ValidatedChoice[];
};

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function parseConfigOptionsStrict(value: unknown): readonly ValidatedConfigOption[] | undefined {
  if (!Array.isArray(value)) return undefined;
  const parsed: ValidatedConfigOption[] = [];
  for (const item of value) {
    if (!isRecord(item) || typeof item.id !== "string") return undefined;
    if (item.category !== undefined && typeof item.category !== "string") return undefined;
    if (item.currentValue !== undefined && typeof item.currentValue !== "string") return undefined;
    let options: ValidatedChoice[] | undefined;
    if (item.options !== undefined) {
      if (!Array.isArray(item.options)) return undefined;
      options = [];
      for (const opt of item.options) {
        if (!isRecord(opt) || typeof opt.value !== "string") return undefined;
        if (opt.name !== undefined && typeof opt.name !== "string") return undefined;
        options.push({
          value: opt.value,
          ...(opt.name !== undefined ? { name: opt.name } : {}),
        });
      }
    }
    parsed.push({
      id: item.id,
      ...(item.category !== undefined ? { category: item.category } : {}),
      ...(item.currentValue !== undefined ? { currentValue: item.currentValue } : {}),
      ...(options !== undefined ? { options } : {}),
    });
  }
  return parsed;
}

function parseSessionPayload(value: unknown): {
  readonly sessionId: string;
  readonly configOptions: readonly ValidatedConfigOption[];
} {
  if (!isRecord(value) || typeof value.sessionId !== "string" || value.sessionId.length === 0) {
    throw new SubscriptionDelegationError("malformed session/new response: missing sessionId");
  }
  const configOptions = parseConfigOptionsStrict(value.configOptions);
  if (configOptions === undefined || configOptions.length === 0) {
    throw new SubscriptionDelegationError("malformed session/new response: empty configOptions");
  }
  return { sessionId: value.sessionId, configOptions };
}

function parseReadbackPayload(value: unknown): readonly ValidatedConfigOption[] {
  if (!isRecord(value)) {
    throw new SubscriptionDelegationError("malformed set_config_option response");
  }
  const configOptions = parseConfigOptionsStrict(value.configOptions);
  if (configOptions === undefined || configOptions.length === 0) {
    throw new SubscriptionDelegationError("malformed set_config_option response: empty configOptions");
  }
  return configOptions;
}

function parsePromptStopReason(value: unknown): string {
  if (!isRecord(value) || typeof value.stopReason !== "string") {
    throw new SubscriptionDelegationError("malformed session/prompt response: missing stopReason");
  }
  return value.stopReason;
}

export function validateSubscriptionTask(input: unknown): SubscriptionTask {
  if (!isRecord(input)) {
    throw new SubscriptionDelegationError("invalid task payload");
  }
  const allowedKeys = new Set(["task", "model", "thought_level"]);
  for (const key of Object.keys(input)) {
    if (!allowedKeys.has(key)) {
      throw new SubscriptionDelegationError(`unexpected task parameter: ${key}`);
    }
  }
  if (typeof input.task !== "string" || input.task.length === 0) {
    throw new SubscriptionDelegationError("task must be a non-empty string");
  }
  if (typeof input.model !== "string" || input.model.length === 0) {
    throw new SubscriptionDelegationError("model must be a non-empty string");
  }
  if (
    input.thought_level !== undefined &&
    (typeof input.thought_level !== "string" || input.thought_level.length === 0)
  ) {
    throw new SubscriptionDelegationError("thought_level must be a non-empty string when provided");
  }
  return {
    task: input.task,
    model: input.model,
    ...(input.thought_level !== undefined ? { thought_level: input.thought_level } : {}),
  };
}

/** Extract values solely from official ACP `configOptions` (never legacy `availableModels`). */
function extractConfigOptionValues(
  configOptions: readonly ValidatedConfigOption[],
  id: "model" | "thought_level",
): { readonly currentValue?: string | undefined; readonly values: readonly string[] } {
  const option = configOptions.find((entry) => entry.id === id || entry.category === id);
  if (option === undefined) return { values: [] };
  const values: string[] = [];
  const seen = new Set<string>();
  for (const choice of option.options ?? []) {
    if (choice.value.length === 0 || seen.has(choice.value)) continue;
    seen.add(choice.value);
    values.push(choice.value);
  }
  return {
    ...(option.currentValue !== undefined ? { currentValue: option.currentValue } : {}),
    values,
  };
}

/** Parse catalog strictly from `configOptions[model].options`, ignoring legacy tier-suffixed `availableModels`. */
function parseSubscriptionModels(
  configOptions: readonly ValidatedConfigOption[],
): readonly { readonly id: string; readonly label: string }[] {
  const option = configOptions.find((entry) => entry.id === "model" || entry.category === "model");
  const models: { id: string; label: string }[] = [];
  const seen = new Set<string>();
  for (const choice of option?.options ?? []) {
    if (choice.value.length === 0 || seen.has(choice.value)) continue;
    seen.add(choice.value);
    models.push({ id: choice.value, label: choice.name ?? choice.value });
  }
  return models;
}

function toToolStatusTag(status: unknown): ToolStatusTag {
  if (
    status === "failed" ||
    status === "error" ||
    status === "cancelled" ||
    status === "canceled"
  ) {
    return "StatTerminal";
  }
  if (status === "pending") {
    return "StatPending";
  }
  return "StatActive";
}

function mapTierToken(value: string | undefined): TierTag | undefined {
  if (value === "low") return "TierLow";
  if (value === "medium") return "TierMed";
  if (value === "high") return "TierHigh";
  if (value === "xhigh") return "TierXHigh";
  return undefined;
}

function createIdInterner(): (id: string) => number {
  const ids = new Map<string, number>();
  let next = 1;
  return (id) => {
    const existing = ids.get(id);
    if (existing !== undefined) return existing;
    const assigned = next++;
    ids.set(id, assigned);
    return assigned;
  };
}

function isNoSuchProcess(error: unknown): boolean {
  return (
    typeof error === "object" &&
    error !== null &&
    "code" in error &&
    (error as { code?: unknown }).code === "ESRCH"
  );
}

/**
 * Signals the whole process group of the detached child and waits, within `cleanupTimeoutMs`,
 * until both the leader has closed and the group is empty. The leader exiting proves nothing
 * about helpers it left in its group, so the group is signalled even after the leader closed.
 * The group ID stays reserved while any member lives; once a signal or probe reports ESRCH the
 * group is never signalled again, so a later process reusing that ID is not touched.
 * Errors other than ESRCH are collected in `errors` and never stop the remaining steps.
 */
async function stopChildGroup(
  child: ChildProcessWithoutNullStreams,
  isClosed: () => boolean,
  exited: Promise<void>,
  cleanupTimeoutMs: number,
  errors: unknown[],
): Promise<void> {
  const groupId = process.platform === "win32" ? undefined : child.pid;
  let groupGone = groupId === undefined;
  const signalGroup = (signal: NodeJS.Signals | 0) => {
    if (groupGone || groupId === undefined) return;
    try {
      process.kill(-groupId, signal);
    } catch (error) {
      if (isNoSuchProcess(error)) {
        groupGone = true;
      } else if (signal === 0) {
        // The group exists but cannot be probed; stop waiting on it.
        groupGone = true;
      } else {
        errors.push(error);
      }
    }
  };
  const killLeader = (signal: NodeJS.Signals) => {
    if (isClosed()) return;
    try {
      child.kill(signal);
    } catch (error) {
      errors.push(error);
    }
  };
  const done = () => isClosed() && groupGone;

  const startedAt = Date.now();
  const deadlineAt = startedAt + cleanupTimeoutMs;
  const sigkillAt = startedAt + Math.max(50, Math.min(1_000, Math.floor(cleanupTimeoutMs / 2)));
  try {
    child.stdin.end();
  } catch {
    // Best-effort EOF before signalling child process group.
  }
  signalGroup("SIGTERM");
  if (groupId === undefined) killLeader("SIGTERM");
  let sentSigkill = false;
  while (!done() && Date.now() < deadlineAt) {
    if (!sentSigkill && Date.now() >= sigkillAt) {
      sentSigkill = true;
      signalGroup("SIGKILL");
      killLeader("SIGKILL");
    }
    const pause = sleep(Math.min(GROUP_POLL_MS, Math.max(1, deadlineAt - Date.now())));
    await (isClosed() ? pause : Promise.race([exited, pause]));
    signalGroup(0);
  }
  if (!done()) {
    signalGroup("SIGKILL");
    killLeader("SIGKILL");
    child.stdin.destroy();
    child.stdout.destroy();
    child.stderr.destroy();
    child.unref();
  }
}

/** A fresh, tool-free official agent session; it never authenticates or proxies model traffic. */
export function runSubscriptionSession(
  input: SubscriptionSessionInput & { readonly task: SubscriptionTask },
): Promise<SubscriptionTaskResult>;
export function runSubscriptionSession(
  input: SubscriptionSessionInput & { readonly task?: undefined },
): Promise<SubscriptionCatalogResult>;
export function runSubscriptionSession(
  input: SubscriptionSessionInput,
): Promise<SubscriptionCatalogResult | SubscriptionTaskResult>;
export async function runSubscriptionSession(
  input: SubscriptionSessionInput,
): Promise<SubscriptionCatalogResult | SubscriptionTaskResult> {
  if (input.settings.enabled !== true) {
    throw new SubscriptionDelegationError("explicit global subscription opt-in is required");
  }
  const { min, max } = SUBSCRIPTION_TIMEOUT_MINUTES;
  const timeoutSetting = `${SETTINGS_KEY}.subscription.timeoutMinutes`;
  if (input.settings.invalidTimeoutMinutes !== undefined) {
    throw new SubscriptionDelegationError(
      `${timeoutSetting} must be a number of minutes from ${min} to ${max} (got ${input.settings.invalidTimeoutMinutes})`,
    );
  }
  const timeoutMinutes = input.settings.timeoutMinutes ?? SUBSCRIPTION_TIMEOUT_MINUTES.default;
  if (!Number.isFinite(timeoutMinutes) || timeoutMinutes <= 0) {
    throw new SubscriptionDelegationError(
      `${timeoutSetting} must be a number of minutes from ${min} to ${max} (got ${String(timeoutMinutes)})`,
    );
  }
  input.signal?.throwIfAborted();
  let text = "";
  const limit = new AbortController();
  const timeoutTimer = setTimeout(() => {
    limit.abort(
      new SubscriptionDelegationError(
        `time limit of ${timeoutMinutes} minute${timeoutMinutes === 1 ? "" : "s"} reached; ${text.length} characters of output had arrived and were discarded. Raise ${timeoutSetting} (${min}-${max}, default ${SUBSCRIPTION_TIMEOUT_MINUTES.default}) to allow longer tasks`,
      ),
    );
  }, timeoutMinutes * 60_000);
  timeoutTimer.unref?.();
  const signal = input.signal ? AbortSignal.any([input.signal, limit.signal]) : limit.signal;
  let root: string | undefined;
  let child: ChildProcessWithoutNullStreams | undefined;
  let closed = false;
  let failed = false;
  let exited: Promise<void> | undefined;
  let client: AcpClient | undefined;
  let sessionId: string | undefined;
  let activeThought: string | undefined;
  let ctrlState: ControlState = initialControlState(0);
  let ctrlSeq = 0;
  const internModelId = createIdInterner();
  const nextSeq = () => {
    ctrlSeq += 1;
    return ctrlSeq;
  };
  const activeTierTagFor = (thought: string | undefined): TierTag =>
    mapTierToken(thought) ?? "TierMed";

  try {
    root = await mkdtemp(join(tmpdir(), "senpi-agy-delegation-"));
    const workspace = prepareSessionWorkspace({
      rootDir: root,
      sessionKey: "delegation",
      systemPrompt: TASK_INSTRUCTIONS,
      projectCwd: root,
      tools: [],
    });
    const spawned = spawn(input.executable, [...AGY_ACP_LAUNCH_ARGS], {
      cwd: workspace.dir,
      env: agyChildEnvironment(process.env),
      stdio: ["pipe", "pipe", "pipe"],
      detached: process.platform !== "win32",
      windowsHide: true,
    });
    child = spawned;
    exited = new Promise<void>((resolve) => {
      spawned.once("close", () => {
        closed = true;
        resolve();
      });
    });

    let failureReason: string | undefined;
    let prompting = false;
    const recordFailure = (reason: string) => {
      if (failureReason === undefined) failureReason = reason;
    };
    const rpc = new AcpClient(spawned, {
      onUpdate: (notification) => {
        if (sessionId === undefined || notification.sessionId !== sessionId) return;
        const update = notification.update;
        if (update === undefined) return;

        // SUB2: refuse every active `tool_call` / `tool_call_update` via verified permissions kernel.
        if (
          update.sessionUpdate === "tool_call" ||
          update.sessionUpdate === "tool_call_update"
        ) {
          const updKind: UpdateKindTag =
            update.sessionUpdate === "tool_call" ? "UpdToolCall" : "UpdToolCallUpdate";
          const status = toToolStatusTag(update.status);
          const classified = classifyPermissionInputs(
            {
              sessionId: notification.sessionId,
              toolCall: {
                toolCallId: typeof update.toolCallId === "string" ? update.toolCallId : undefined,
                name: typeof update.name === "string" ? update.name : undefined,
                title: typeof update.title === "string" ? update.title : undefined,
                kind: typeof update.kind === "string" ? update.kind : undefined,
                args: update.args,
                rawInput: update.rawInput,
              },
            },
            BRIDGE_SERVER_NAME,
            BRIDGE_TOOL_PREFIX,
          );
          const verdict = guardToolUpdate(
            "PermSubscription",
            updKind,
            status,
            classified.nameKind,
            classified.titleKind,
            classified.callKind,
            classified.rawBag,
            classified.argsBag,
            classified.bagsAgree,
            classified.titleMatchesBag,
            false,
          );
          if (verdict === "GuardRefuseCancel" || verdict === "GuardRefuseCancelAndAbort") {
            recordFailure("unauthorized tool invocation refused in subscription lane");
            rpc.cancel(sessionId);
            return;
          }
        }

        // SUB1: validate mid-turn config updates (including omitted configOptions) through `core/controls.checkTurnConfigUpdate`.
        if (
          prompting &&
          (update.sessionUpdate === "config_option_update" ||
            update.configOptions !== undefined) &&
          input.task !== undefined
        ) {
          const config = parseConfigOptionsStrict(update.configOptions);
          if (config === undefined || config.length === 0) {
            const outcome = checkTurnConfigUpdate(
              "CtrlSubscription",
              ctrlState,
              ctrlSeq,
              false,
              false,
              0,
              false,
              undefined,
            );
            if (outcome.kind !== "DriftOk") {
              recordFailure("session controls changed or configOptions malformed during turn");
              rpc.cancel(sessionId);
            }
            return;
          }

          const hasModelOpt = config.some((opt) => opt.id === "model" || opt.category === "model");
          const hasThoughtOpt = config.some(
            (opt) => opt.id === "thought_level" || opt.category === "thought_level",
          );
          const hasFullModelSnapshot = config.some(
            (opt) => (opt.id === "model" || opt.category === "model") && opt.options !== undefined,
          );
          const reportedModelStr = extractConfigOptionValues(config, "model").currentValue;
          const reportedThoughtStr = extractConfigOptionValues(config, "thought_level").currentValue;
          const reportedModelId =
            reportedModelStr !== undefined ? internModelId(reportedModelStr) : 0;
          const exactThoughtMismatch =
            (hasThoughtOpt && reportedThoughtStr !== activeThought) ||
            (hasFullModelSnapshot && !hasThoughtOpt && activeThought !== undefined);
          const reportedThoughtTag = exactThoughtMismatch
            ? undefined
            : mapTierToken(reportedThoughtStr) ??
              (activeThought !== undefined && reportedThoughtStr === activeThought
                ? activeTierTagFor(activeThought)
                : undefined);
          const modelWellFormed = hasModelOpt || !hasFullModelSnapshot;
          const thoughtSnapshotOk = !(
            hasFullModelSnapshot &&
            !hasThoughtOpt &&
            activeThought !== undefined
          );
          const outcome = checkTurnConfigUpdate(
            "CtrlSubscription",
            ctrlState,
            ctrlSeq,
            modelWellFormed && thoughtSnapshotOk && !exactThoughtMismatch,
            hasModelOpt,
            hasModelOpt ? reportedModelId : ctrlState.modelId,
            hasThoughtOpt,
            reportedThoughtTag,
          );
          if (outcome.kind === "DriftOk") {
            ctrlState = outcome.state;
          } else {
            recordFailure("session controls changed or configOptions malformed during turn");
            rpc.cancel(sessionId);
            return;
          }
        }

        // SUB3: check output cap BEFORE string concatenation.
        if (update.sessionUpdate === "agent_message_chunk" && update.content?.type === "text") {
          const chunk = update.content.text ?? "";
          const verdict = checkSubOutputAppend(text.length, chunk.length, MAX_SUB_OUTPUT_CHARS);
          if (verdict === "SubOverflowCancel") {
            recordFailure("output limit exceeded (1 MB cap)");
            rpc.cancel(sessionId);
            return;
          }
          text += chunk;
        }
      },
      onServerRequest: (method, params) => {
        if (method === "session/request_permission") {
          return decidePermissionOutcome(params as AcpPermissionRequest, BRIDGE_TOOL_PREFIX, new Set(), {
            lane: "PermSubscription",
            expectedSessionId: sessionId,
            turnActive: prompting,
            requireToolCallId: true,
          }).response;
        }
        throw new AcpRpcError(`Unsupported delegation request: ${method}`, -32601);
      },
    });
    client = rpc;

    const options = { signal, timeoutMs: 30_000 };
    const initialized = await rpc.initialize(options);
    if (
      !initialized.authMethods?.some(
        (method) => method.id === "oauth-personal" || method.id === "oauth-business",
      )
    ) {
      throw new SubscriptionDelegationError("official ACP does not advertise account-backed access");
    }

    // session/new uses AGY's existing account. authenticate could initiate login and is never called.
    const rawSession = await rpc
      .newSession(
        {
          cwd: workspace.dir,
          mcpServers: [],
          systemPromptAppend: TASK_INSTRUCTIONS,
        },
        options,
      )
      .catch((error: unknown) => {
        if (!(error instanceof AcpRpcError)) throw error;
        const detail = error.message.trim();
        throw new SubscriptionDelegationError(
          detail.length > 0
            ? `existing AGY account session unavailable (${detail}); sign in locally with agy, then retry`
            : "existing AGY account session unavailable; sign in locally with agy, then retry",
        );
      });
    const session = parseSessionPayload(rawSession);
    sessionId = session.sessionId;

    // Config choices are the IDs accepted by set_config_option; legacy availableModels is rejected.
    const models = parseSubscriptionModels(session.configOptions);
    const modelOption = extractConfigOptionValues(session.configOptions, "model");
    const thoughtOption = extractConfigOptionValues(session.configOptions, "thought_level");
    const catalog: SubscriptionCatalogResult = {
      models,
      model: modelOption,
      thought_level: thoughtOption,
    };
    if (input.task === undefined) return catalog;

    const task = validateSubscriptionTask(input.task);
    if (!modelOption.values.includes(task.model)) {
      throw new SubscriptionDelegationError(`model is not account-eligible: ${task.model}`);
    }
    const targetModelId = internModelId(task.model);
    const modelReadbackOpts = parseReadbackPayload(
      await rpc.setConfigOption(sessionId, "model", task.model, options),
    );
    const rbModelStr = extractConfigOptionValues(modelReadbackOpts, "model").currentValue;
    const rbModelVerdict = verifyModelReadback(
      ctrlState,
      targetModelId,
      rbModelStr !== undefined,
      rbModelStr !== undefined ? internModelId(rbModelStr) : 0,
      nextSeq(),
    );
    if (rbModelVerdict.kind !== "RbOk") {
      throw new SubscriptionDelegationError("model readback mismatch");
    }
    ctrlState = rbModelVerdict.state;

    const rbThoughtOpt = extractConfigOptionValues(modelReadbackOpts, "thought_level");
    activeThought = rbThoughtOpt.currentValue;
    if (task.thought_level !== undefined) {
      if (!rbThoughtOpt.values.includes(task.thought_level)) {
        throw new SubscriptionDelegationError(`unsupported thought_level: ${task.thought_level}`);
      }
      const thoughtReadbackOpts = parseReadbackPayload(
        await rpc.setConfigOption(sessionId, "thought_level", task.thought_level, options),
      );
      const trModelStr = extractConfigOptionValues(thoughtReadbackOpts, "model").currentValue;
      const trThoughtStr = extractConfigOptionValues(
        thoughtReadbackOpts,
        "thought_level",
      ).currentValue;
      const expectedTier = activeTierTagFor(task.thought_level);
      const exactMatches =
        trModelStr === task.model && trThoughtStr === task.thought_level;
      const rbThoughtVerdict = verifyThoughtReadback(
        ctrlState,
        targetModelId,
        expectedTier,
        exactMatches && trModelStr !== undefined,
        trModelStr !== undefined ? internModelId(trModelStr) : 0,
        exactMatches && trThoughtStr !== undefined,
        expectedTier,
        nextSeq(),
      );
      if (rbThoughtVerdict.kind !== "RbOk") {
        throw new SubscriptionDelegationError("model/thought_level readback mismatch");
      }
      ctrlState = rbThoughtVerdict.state;
      activeThought = task.thought_level;
    } else if (activeThought !== undefined) {
      // Lock the default thought_level into verified control state so omitted-thought drift is caught (SUB1).
      const expectedTier = activeTierTagFor(activeThought);
      const rbThoughtVerdict = verifyThoughtReadback(
        ctrlState,
        targetModelId,
        expectedTier,
        true,
        targetModelId,
        true,
        expectedTier,
        nextSeq(),
      );
      if (rbThoughtVerdict.kind !== "RbOk") {
        throw new SubscriptionDelegationError("default thought_level readback mismatch");
      }
      ctrlState = rbThoughtVerdict.state;
    }

    prompting = true;
    const stopReason = parsePromptStopReason(
      await rpc.prompt(sessionId, [{ type: "text", text: task.task }], { signal }),
    );
    if (failureReason !== undefined) {
      throw new SubscriptionDelegationError(failureReason);
    }
    if (stopReason !== "end_turn") {
      throw new SubscriptionDelegationError(`task did not complete: ${stopReason}`);
    }
    return {
      model: task.model,
      ...(activeThought !== undefined ? { thought_level: activeThought } : {}),
      text,
      stopReason,
    };
  } catch (error) {
    failed = true;
    throw error;
  } finally {
    clearTimeout(timeoutTimer);
    // Every step runs even when an earlier one throws; the original error always wins.
    const cleanupErrors: unknown[] = [];
    if (sessionId !== undefined && client !== undefined && !client.closed) {
      try {
        client.cancel(sessionId);
      } catch (error) {
        cleanupErrors.push(error);
      }
    }
    if (child !== undefined && exited !== undefined) {
      const cleanupTimeoutMs = Math.max(100, input.cleanupTimeoutMs ?? DEFAULT_CLEANUP_TIMEOUT_MS);
      await stopChildGroup(child, () => closed, exited, cleanupTimeoutMs, cleanupErrors);
    }
    if (root !== undefined) {
      try {
        await rm(root, { recursive: true, force: true });
      } catch (error) {
        cleanupErrors.push(error);
      }
    }
    if (!failed && cleanupErrors.length > 0) {
      throw cleanupErrors[0];
    }
  }
}

export type { AcpConfigOption };
