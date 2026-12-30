// not Bend: host process and wire IO for the shared ACP runtime.
/**
 * ACP JSON-RPC 2.0 stdio client and permission decision adapter backed strictly by
 * LemmaScript-verified `src/permission-marshal.ts` and Bend-verified
 * `src/core/permissions.ts` + `src/core/protocol.ts`.
 * Fixes H1, P1.5 (allow never selects reject), P1.7 (strict safe-int response IDs),
 * P1.8 (stdin error closes transport), and P1.10 (preserve `AcpRpcError.code`).
 */
import { turn } from "./turn.ts";
import { isDeepStrictEqual } from "node:util";
import { type ChildProcessWithoutNullStreams, spawn } from "node:child_process";
import {
  ACP_CLIENT_INFO,
  AGY_ACP_LAUNCH_ARGS,
  BRIDGE_SERVER_NAME,
  BRIDGE_TOOL_PREFIX,
  MAX_LINE_CHARACTERS,
  STDERR_TAIL_BYTES,
} from "../constants.ts";
import {
  type BagValidityTag,
  type CallKindTag,
  decidePermission,
  type OptionAvailInput,
  type PermLaneTag,
  type PermOutcomeTag,
  resolveBridgeTarget,
  type TitleKindTag,
  type ToolNameKindTag,
} from "../core/permissions.ts";
import {
  classifyJsonRpcFrame,
  type ClientTransportStateTag,
  onStdinError,
} from "../core/protocol.ts";
import {
  allCallMcpKeysAllowed,
  extractMcpTitleTarget,
  isCanonicalBridgeName,
  isCanonicalToolId,
  resolveStrictBagPair,
  validateCallMcpBagFields,
} from "../permission-marshal.ts";

export type AcpContentBlock =
  | { readonly type: "text"; readonly text: string }
  | { readonly type: "image"; readonly data: string; readonly mimeType: string };

export type AcpMcpServerConfig = {
  readonly type: "http";
  readonly name: string;
  readonly url: string;
  readonly headers?: readonly { readonly name: string; readonly value: string }[];
};

export type AcpConfigSelectOption = {
  readonly value: string;
  readonly name?: string;
};

export type AcpConfigOption = {
  readonly id: string;
  readonly name?: string;
  readonly category?: string;
  readonly type?: string;
  readonly currentValue?: string;
  readonly options?: readonly AcpConfigSelectOption[];
};

export type AcpAvailableModel = {
  readonly modelId: string;
  readonly name?: string;
};

export type AcpInitializeResult = {
  readonly protocolVersion?: number;
  readonly agentCapabilities?: Record<string, unknown>;
  readonly agentInfo?: { readonly name?: string; readonly version?: string };
  readonly authMethods?: readonly { readonly id: string; readonly name?: string; readonly description?: string }[];
};

export type AcpSessionResult = {
  readonly sessionId: string;
  readonly models?: {
    readonly availableModels?: readonly AcpAvailableModel[];
    readonly currentModelId?: string;
  };
  readonly configOptions?: readonly AcpConfigOption[];
};

export type AcpSetConfigOptionResult = {
  readonly configOptions?: readonly AcpConfigOption[];
};

export type AcpPromptUsage = {
  readonly inputTokens?: number;
  readonly outputTokens?: number;
  readonly cachedReadTokens?: number;
  readonly cachedWriteTokens?: number;
  readonly thoughtTokens?: number;
  readonly totalTokens?: number;
};

export type AcpPromptResult = {
  readonly stopReason: string;
  readonly usage?: AcpPromptUsage;
};

export type AcpSessionUpdatePayload = {
  readonly sessionUpdate?: string;
  readonly content?: { readonly type?: string; readonly text?: string };
  readonly toolCallId?: string;
  readonly name?: string;
  readonly title?: string;
  readonly status?: string;
  readonly kind?: string;
  readonly used?: number;
  readonly size?: number;
  readonly configOptions?: readonly AcpConfigOption[];
  readonly [key: string]: unknown;
};

export type AcpSessionUpdateNotification = {
  readonly sessionId?: string;
  readonly update?: AcpSessionUpdatePayload;
};

export type AcpPermissionOption = {
  readonly optionId: string;
  readonly name?: string;
  readonly kind?: string;
};

export type AcpPermissionRequest = {
  readonly sessionId?: string;
  readonly toolCall?: {
    readonly toolCallId?: string;
    readonly name?: string;
    readonly title?: string;
    readonly kind?: string;
    readonly args?: unknown;
    readonly rawInput?: unknown;
  };
  readonly options?: readonly AcpPermissionOption[];
};

export type AcpPermissionDecision = {
  readonly allowed: boolean;
  readonly toolName: string;
  readonly response: {
    readonly outcome:
      | { readonly outcome: "selected"; readonly optionId: string }
      | { readonly outcome: "cancelled" };
  };
};

export class AcpRpcError extends Error {
  readonly code: number;
  readonly data: unknown;

  constructor(message: string, code: number, data?: unknown) {
    super(message);
    this.name = "AcpRpcError";
    this.code = code;
    this.data = data;
  }
}

type PendingRequest = {
  readonly method: string;
  readonly resolve: (value: unknown) => void;
  readonly reject: (error: Error) => void;
  readonly timer: ReturnType<typeof setTimeout> | undefined;
  readonly signal: AbortSignal | undefined;
  readonly onAbort: (() => void) | undefined;
};

export type AcpClientCallbacks = {
  readonly onUpdate?: (notification: AcpSessionUpdateNotification) => void;
  readonly onServerRequest?: (method: string, params: Record<string, unknown>) => Promise<unknown> | unknown;
  readonly onExit?: (code: number | null, stderrTail: string) => void;
};

export type AcpRequestOptions = {
  readonly timeoutMs?: number;
  readonly signal?: AbortSignal;
};

export type AcpPermissionContext = {
  readonly serverName?: string;
  readonly lane?: PermLaneTag;
  readonly expectedSessionId?: string;
  readonly turnActive?: boolean;
  readonly requireToolCallId?: boolean;
};

export function isCanonicalToolIdentifier(value: string): boolean {
  return isCanonicalToolId(value);
}

export function isCanonicalBridgeToolName(value: string, bridgePrefix = BRIDGE_TOOL_PREFIX): boolean {
  return isCanonicalBridgeName(value, bridgePrefix);
}

function classifySingleBag(bag: unknown, serverName: string): {
  readonly present: boolean;
  readonly validity: BagValidityTag;
  readonly target: string | undefined;
} {
  if (bag === undefined) {
    return { present: false, validity: "BagAbsent", target: undefined };
  }
  if (!isRecord(bag)) {
    return { present: true, validity: "BagInvalid", target: undefined };
  }
  const target = validateCallMcpBagFields(
    serverName,
    allCallMcpKeysAllowed(Object.keys(bag)),
    typeof bag.ServerName === "string" ? bag.ServerName : undefined,
    typeof bag.ToolName === "string" ? bag.ToolName : undefined,
    bag.Arguments === undefined || isRecord(bag.Arguments),
    bag.toolSummary === undefined || typeof bag.toolSummary === "string",
    bag.waitForPreviousTools === undefined || typeof bag.waitForPreviousTools === "boolean",
  );
  if (target === undefined) {
    return { present: true, validity: "BagInvalid", target: undefined };
  }
  return { present: true, validity: "BagValidHost", target };
}

export function classifyPermissionInputs(
  params: AcpPermissionRequest,
  serverName = BRIDGE_SERVER_NAME,
  bridgePrefix = BRIDGE_TOOL_PREFIX,
): {
  readonly nameKind: ToolNameKindTag;
  readonly titleKind: TitleKindTag;
  readonly callKind: CallKindTag;
  readonly rawBag: BagValidityTag;
  readonly argsBag: BagValidityTag;
  readonly bagsAgree: boolean;
  readonly titleMatchesBag: boolean;
  readonly resolvedBridgeTool: string | undefined;
} {
  const explicitName = params.toolCall?.name?.trim() ?? "";
  const title = params.toolCall?.title?.trim() ?? "";
  const nameKind: ToolNameKindTag =
    explicitName.length === 0
      ? "NameNone"
      : isCanonicalBridgeName(explicitName, bridgePrefix)
        ? "NameBridgeCanonical"
        : explicitName === "call_mcp_tool"
          ? "NameCallMcpTool"
          : "NameOther";

  const titleTarget = extractMcpTitleTarget(title);
  const titleKind: TitleKindTag =
    title.length === 0
      ? "TitleNone"
      : isCanonicalBridgeName(title, bridgePrefix)
        ? "TitleBridgeCanonical"
        : title === "call_mcp_tool"
          ? "TitleCallMcpTool"
          : titleTarget !== undefined
            ? "TitleMcpBridge"
            : "TitleOther";

  const callKind: CallKindTag = params.toolCall?.kind === "execute" ? "KindExecute" : "KindOther";
  const raw = classifySingleBag(params.toolCall?.rawInput, serverName);
  const args = classifySingleBag(params.toolCall?.args, serverName);

  const expectedTitleTool =
    nameKind === "NameNone" && titleKind === "TitleMcpBridge" ? titleTarget : undefined;
  const pair = resolveStrictBagPair(
    raw.present,
    raw.target,
    args.present,
    args.target,
    expectedTitleTool,
  );
  const bagsAgree = turn("agree", raw.present && args.present, raw.target !== undefined &&
    raw.target === args.target, isDeepStrictEqual(params.toolCall?.rawInput, params.toolCall?.args));
  const titleMatchesBag =
    nameKind !== "NameNone" ||
    titleKind !== "TitleMcpBridge" ||
    (pair.tag === "valid" && titleTarget !== undefined && pair.tool === titleTarget);

  const isTarget = resolveBridgeTarget(
    nameKind,
    titleKind,
    callKind,
    raw.validity,
    args.validity,
    bagsAgree,
    titleMatchesBag,
  );

  let resolvedBridgeTool: string | undefined;
  if (isTarget) {
    if (nameKind === "NameBridgeCanonical") resolvedBridgeTool = explicitName;
    else if (nameKind === "NameNone" && titleKind === "TitleBridgeCanonical") resolvedBridgeTool = title;
    else if (pair.tag === "valid") resolvedBridgeTool = `${bridgePrefix}${pair.tool}`;
  }

  return {
    nameKind,
    titleKind,
    callKind,
    rawBag: raw.validity,
    argsBag: args.validity,
    bagsAgree,
    titleMatchesBag,
    resolvedBridgeTool,
  };
}

export function senpiHostMcpToolName(
  params: AcpPermissionRequest,
  serverName = BRIDGE_SERVER_NAME,
  bridgePrefix = BRIDGE_TOOL_PREFIX,
): string | undefined {
  return classifyPermissionInputs(params, serverName, bridgePrefix).resolvedBridgeTool;
}

export function extractPermissionToolName(params: AcpPermissionRequest): string {
  const name = params.toolCall?.name?.trim();
  if (name) return name;
  const title = params.toolCall?.title?.trim() ?? "";
  return title || "unknown";
}

function selectOptionResponse(
  outcome: PermOutcomeTag,
  options: readonly AcpPermissionOption[],
): AcpPermissionDecision["response"] {
  if (outcome === "PickCancel") {
    return { outcome: { outcome: "cancelled" } };
  }
  const kind =
    outcome === "PickAllowOnce"
      ? "allow_once"
      : outcome === "PickAllowAlways"
        ? "allow_always"
        : outcome === "PickRejectOnce"
          ? "reject_once"
          : "reject_always";
  const match = options.find((o) => o.kind === kind);
  return match
    ? { outcome: { outcome: "selected", optionId: match.optionId } }
    : { outcome: { outcome: "cancelled" } };
}

export function decidePermissionOutcome(
  params: AcpPermissionRequest,
  bridgePrefix = BRIDGE_TOOL_PREFIX,
  allowedBridgeTools?: ReadonlySet<string>,
  context?: AcpPermissionContext,
): AcpPermissionDecision {
  const options = params.options ?? [];
  const classified = classifyPermissionInputs(params, context?.serverName ?? BRIDGE_SERVER_NAME, bridgePrefix);
  const sessionOk =
    context?.expectedSessionId === undefined ||
    (typeof params.sessionId === "string" &&
      params.sessionId.length > 0 &&
      params.sessionId === context.expectedSessionId);
  const turnOk = context?.turnActive !== false;
  const toolCallIdOk =
    context?.requireToolCallId !== true ||
    (typeof params.toolCall?.toolCallId === "string" && params.toolCall.toolCallId.trim().length > 0);
  const inAllowlist =
    classified.resolvedBridgeTool !== undefined &&
    (allowedBridgeTools === undefined || allowedBridgeTools.has(classified.resolvedBridgeTool));

  const opts: OptionAvailInput = {
    hasAllowOnce: options.some((o) => o.kind === "allow_once"),
    hasAllowAlways: options.some((o) => o.kind === "allow_always"),
    hasRejectOnce: options.some((o) => o.kind === "reject_once"),
    hasRejectAlways: options.some((o) => o.kind === "reject_always"),
  };

  const verdict = decidePermission(
    context?.lane ?? "PermProvider",
    sessionOk,
    turnOk,
    toolCallIdOk,
    inAllowlist,
    classified.nameKind,
    classified.titleKind,
    classified.callKind,
    classified.rawBag,
    classified.argsBag,
    classified.bagsAgree,
    classified.titleMatchesBag,
    opts,
  );

  const explicitName = params.toolCall?.name?.trim();
  const title = params.toolCall?.title?.trim() ?? "";
  const toolName = classified.resolvedBridgeTool ?? (explicitName || title || "unknown");

  return {
    allowed: verdict.allowed,
    toolName,
    response: selectOptionResponse(verdict.outcome, options),
  };
}

export function spawnAgyAcpProcess(
  executable: string,
  options: { readonly cwd: string; readonly env: Record<string, string>; readonly extraArgs?: readonly string[]; readonly args?: readonly string[]; readonly inHostGroup?: boolean },
): ChildProcessWithoutNullStreams {
  return spawn(executable, [...(options.args ?? AGY_ACP_LAUNCH_ARGS), ...(options.extraArgs ?? [])], {
    cwd: options.cwd,
    env: options.env,
    stdio: ["pipe", "pipe", "pipe"],
    windowsHide: true,
    detached: !options.inHostGroup && process.platform !== "win32",
  });
}

export function terminateAgyProcessGroup(
  child: Pick<ChildProcessWithoutNullStreams, "pid" | "kill">,
  signal: NodeJS.Signals = "SIGTERM",
): void {
  try {
    if (process.platform !== "win32" && typeof child.pid === "number" && child.pid > 0) {
      process.kill(-child.pid, signal);
      return;
    }
  } catch {
    // Fall back to direct child kill when not leading a process group.
  }
  try {
    child.kill(signal);
  } catch {
    // Already exited.
  }
}

export class AcpClient {
  readonly #child: ChildProcessWithoutNullStreams;
  readonly #callbacks: AcpClientCallbacks;
  readonly #pending = new Map<number, PendingRequest>();
  readonly #decoder = new TextDecoder();
  #nextId = 1;
  #lineBuffer = "";
  #discarding = false;
  #transportState: ClientTransportStateTag = "ConnOpen";
  #exitCode: number | null = null;
  #stderrTail = "";

  constructor(child: ChildProcessWithoutNullStreams, callbacks: AcpClientCallbacks = {}) {
    this.#child = child;
    this.#callbacks = callbacks;
    this.#wire();
  }

  get closed(): boolean {
    return this.#transportState === "ConnClosed";
  }

  get exitCode(): number | null {
    return this.#exitCode;
  }

  get stderrTail(): string {
    return this.#stderrTail;
  }

  kill(signal: NodeJS.Signals = "SIGTERM"): void {
    terminateAgyProcessGroup(this.#child, signal);
  }

  request<T>(
    method: string,
    params: Record<string, unknown> = {},
    options: AcpRequestOptions = {},
  ): Promise<T> {
    if (this.#transportState === "ConnClosed") {
      return Promise.reject(
        new Error(`ACP process already exited (code ${this.#exitCode ?? "null"}): ${this.#stderrTail}`),
      );
    }
    if (options.signal?.aborted) {
      return Promise.reject(abortError(options.signal));
    }

    const id = this.#nextId++;
    return new Promise<T>((resolve, reject) => {
      let settled = false;
      const cleanup = (entry: PendingRequest) => {
        if (entry.timer !== undefined) clearTimeout(entry.timer);
        if (entry.signal && entry.onAbort) entry.signal.removeEventListener("abort", entry.onAbort);
      };

      const timer =
        options.timeoutMs !== undefined && options.timeoutMs > 0
          ? setTimeout(() => {
              if (settled) return;
              settled = true;
              const entry = this.#pending.get(id);
              if (entry) {
                this.#pending.delete(id);
                cleanup(entry);
              }
              reject(new Error(`ACP request ${method} timed out after ${options.timeoutMs}ms`));
            }, options.timeoutMs)
          : undefined;
      timer?.unref?.();

      const onAbort = options.signal
        ? () => {
            if (settled) return;
            settled = true;
            const entry = this.#pending.get(id);
            if (entry) {
              this.#pending.delete(id);
              cleanup(entry);
            }
            reject(abortError(options.signal));
          }
        : undefined;

      const entry: PendingRequest = {
        method,
        resolve: (value) => {
          if (settled) return;
          settled = true;
          cleanup(entry);
          resolve(value as T);
        },
        reject: (error) => {
          if (settled) return;
          settled = true;
          cleanup(entry);
          reject(error);
        },
        timer,
        signal: options.signal,
        onAbort,
      };

      this.#pending.set(id, entry);
      if (options.signal && onAbort) {
        options.signal.addEventListener("abort", onAbort, { once: true });
      }

      const payload = `${JSON.stringify({ jsonrpc: "2.0", id, method, params })}\n`;
      try {
        this.#child.stdin.write(payload, (error) => {
          if (!error) return;
          if (this.#pending.delete(id)) entry.reject(error);
        });
      } catch (error) {
        if (this.#pending.delete(id)) {
          entry.reject(error instanceof Error ? error : new Error(String(error)));
        }
      }
    });
  }

  notify(method: string, params: Record<string, unknown> = {}): void {
    if (this.#transportState === "ConnClosed") return;
    const payload = `${JSON.stringify({ jsonrpc: "2.0", method, params })}\n`;
    try {
      this.#child.stdin.write(payload);
    } catch {
      // Best-effort notification on shutdown/cancel races.
    }
  }

  initialize(options: AcpRequestOptions = {}, clientInfo: { name: string; version: string } = ACP_CLIENT_INFO): Promise<AcpInitializeResult> {
    return this.request<AcpInitializeResult>(
      "initialize",
      {
        protocolVersion: 1,
        clientCapabilities: {
          fs: { readTextFile: false, writeTextFile: false },
          terminal: false,
        },
        clientInfo,
      },
      options,
    );
  }

  authenticate(methodId: string, options: AcpRequestOptions = {}): Promise<Record<string, unknown>> {
    return this.request<Record<string, unknown>>("authenticate", { methodId }, options);
  }

  newSession(
    params: {
      readonly cwd: string;
      readonly mcpServers: readonly AcpMcpServerConfig[];
      readonly systemPromptAppend: string;
    },
    options: AcpRequestOptions = {},
  ): Promise<AcpSessionResult> {
    return this.request<AcpSessionResult>(
      "session/new",
      {
        cwd: params.cwd,
        mcpServers: params.mcpServers,
        _meta: {
          antigravity: {
            systemPrompt: { append: params.systemPromptAppend },
          },
        },
      },
      options,
    );
  }

  resumeSession(
    params: {
      readonly sessionId: string;
      readonly cwd: string;
      readonly mcpServers: readonly AcpMcpServerConfig[];
      readonly systemPromptAppend: string;
    },
    options: AcpRequestOptions = {},
  ): Promise<AcpSessionResult> {
    return this.request<AcpSessionResult>(
      "session/resume",
      {
        sessionId: params.sessionId,
        cwd: params.cwd,
        mcpServers: params.mcpServers,
        _meta: {
          antigravity: {
            systemPrompt: { append: params.systemPromptAppend },
          },
        },
      },
      options,
    );
  }

  setConfigOption(
    sessionId: string,
    configId: string,
    value: string,
    options: AcpRequestOptions = {},
  ): Promise<AcpSetConfigOptionResult> {
    return this.request<AcpSetConfigOptionResult>(
      "session/set_config_option",
      { sessionId, configId, value },
      options,
    );
  }

  prompt(
    sessionId: string,
    prompt: readonly AcpContentBlock[],
    options: AcpRequestOptions = {},
  ): Promise<AcpPromptResult> {
    return this.request<AcpPromptResult>("session/prompt", { sessionId, prompt }, options);
  }

  cancel(sessionId: string): void {
    this.notify("session/cancel", { sessionId });
  }

  closeSession(sessionId: string, options: AcpRequestOptions = {}): Promise<Record<string, unknown>> {
    return this.request<Record<string, unknown>>("session/close", { sessionId }, options);
  }

  #wire(): void {
    this.#child.stdin.on("error", (error) => {
      this.#stderrTail = boundedTail(this.#stderrTail, Buffer.from(error.message, "utf8"));
      this.#transportState = onStdinError(this.#transportState);
      const stdinErr = new Error(`ACP stdin error: ${error.message}`);
      for (const entry of [...this.#pending.values()]) {
        entry.reject(stdinErr);
      }
      this.#pending.clear();
    });
    this.#child.stdout.on("data", (chunk: Buffer | string) => {
      const text = typeof chunk === "string" ? chunk : this.#decoder.decode(chunk, { stream: true });
      this.#pushText(text);
    });
    this.#child.stderr.on("data", (chunk: Buffer | string) => {
      const bytes = typeof chunk === "string" ? Buffer.from(chunk, "utf8") : chunk;
      this.#stderrTail = boundedTail(this.#stderrTail, bytes);
    });
    this.#child.once("error", (error) => {
      this.#stderrTail = boundedTail(this.#stderrTail, Buffer.from(error.message, "utf8"));
    });
    this.#child.once("close", (code) => {
      const tail = this.#decoder.decode();
      if (tail) this.#pushText(tail);
      if (!this.#discarding && this.#lineBuffer.trim()) {
        const line = this.#lineBuffer.endsWith("\r") ? this.#lineBuffer.slice(0, -1) : this.#lineBuffer;
        this.#lineBuffer = "";
        this.#handleLine(line);
      }
      this.#transportState = "ConnClosed";
      this.#exitCode = code;
      const exitErr = new Error(`agy acp exited unexpectedly (code ${code ?? "null"}): ${this.#stderrTail}`);
      for (const entry of [...this.#pending.values()]) {
        entry.reject(exitErr);
      }
      this.#pending.clear();
      this.#callbacks.onExit?.(code, this.#stderrTail);
    });
  }

  #pushText(text: string): void {
    const parts = text.split("\n");
    for (let i = 0; i < parts.length; i += 1) {
      const part = parts[i];
      if (part === undefined) continue;
      if (this.#discarding) {
        if (i < parts.length - 1) this.#discarding = false;
        continue;
      }
      if (this.#lineBuffer.length + part.length > MAX_LINE_CHARACTERS) {
        this.#lineBuffer = "";
        this.#discarding = i === parts.length - 1;
        continue;
      }
      this.#lineBuffer += part;
      if (i < parts.length - 1) {
        const line = this.#lineBuffer.endsWith("\r") ? this.#lineBuffer.slice(0, -1) : this.#lineBuffer;
        this.#lineBuffer = "";
        if (line.trim()) this.#handleLine(line);
      }
    }
  }

  #handleLine(line: string): void {
    let parsed: unknown;
    try {
      parsed = JSON.parse(line);
    } catch {
      return;
    }

    const rec = isRecord(parsed) ? parsed : undefined;
    const isObject = rec !== undefined;
    const hasMethod = rec !== undefined && typeof rec.method === "string";
    const hasId = rec !== undefined && Object.hasOwn(rec, "id") && rec.id !== null && rec.id !== undefined;
    const idIsSafeInt =
      rec !== undefined && hasId && typeof rec.id === "number" && Number.isSafeInteger(rec.id) && rec.id >= 0;
    const idMatchesPending =
      rec !== undefined && idIsSafeInt && this.#pending.has(rec.id as number);

    const frameKind = classifyJsonRpcFrame(isObject, hasMethod, hasId, idIsSafeInt, idMatchesPending);
    if (rec === undefined || frameKind === "FrameIgnore") {
      return;
    }

    if (frameKind === "FrameMatchResponse") {
      const id = rec.id as number;
      const entry = this.#pending.get(id);
      if (!entry) return;
      this.#pending.delete(id);
      if (isRecord(rec.error)) {
        const code = typeof rec.error.code === "number" ? rec.error.code : -32603;
        const message = typeof rec.error.message === "string" ? rec.error.message : "ACP RPC error";
        entry.reject(new AcpRpcError(message, code, rec.error.data));
        return;
      }
      entry.resolve(rec.result);
      return;
    }

    if (frameKind === "FrameServerRequest") {
      const method = rec.method as string;
      const params = isRecord(rec.params) ? rec.params : {};
      void this.#handleServerRequest(rec.id, method, params);
      return;
    }

    if (frameKind === "FrameNotification" && rec.method === "session/update") {
      const params = isRecord(rec.params) ? (rec.params as AcpSessionUpdateNotification) : undefined;
      if (params !== undefined) this.#callbacks.onUpdate?.(params);
    }
  }

  async #handleServerRequest(id: unknown, method: string, params: Record<string, unknown>): Promise<void> {
    if (!this.#callbacks.onServerRequest) {
      this.#writeJson({
        jsonrpc: "2.0",
        id,
        error: { code: -32601, message: `Unsupported request: ${method}` },
      });
      return;
    }
    try {
      const result = await this.#callbacks.onServerRequest(method, params);
      this.#writeJson({ jsonrpc: "2.0", id, result });
    } catch (error) {
      const message = error instanceof Error ? error.message : String(error);
      const code = error instanceof AcpRpcError ? error.code : -32603;
      const data = error instanceof AcpRpcError ? error.data : undefined;
      this.#writeJson({
        jsonrpc: "2.0",
        id,
        error: data !== undefined ? { code, message, data } : { code, message },
      });
    }
  }

  #writeJson(payload: unknown): void {
    if (this.#transportState === "ConnClosed") return;
    try {
      this.#child.stdin.write(`${JSON.stringify(payload)}\n`);
    } catch {
      // Ignore write errors during shutdown.
    }
  }
}

function boundedTail(current: string, chunk: Buffer): string {
  const bytes = Buffer.concat([Buffer.from(current, "utf8"), chunk]);
  return bytes.subarray(Math.max(0, bytes.length - STDERR_TAIL_BYTES)).toString("utf8");
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function abortError(signal: AbortSignal | undefined): Error {
  return signal?.reason instanceof Error
    ? signal.reason
    : new DOMException("The operation was aborted", "AbortError");
}
