/**
 * Antigravity ACP streaming adapter backed strictly by Bend-verified
 * `src/core/{lifecycle,controls,permissions,budget,protocol}.ts` and LemmaScript-verified
 * `src/prompt-marshal.ts` + `src/permission-marshal.ts`.
 * Fixes T2 (mixed parked+detached resolution), T4 (parked expectedControls thought),
 * T6 (post-detach abort + control invalidation & queue drain), P1.3 (tool_call AND
 * tool_call_update guarding), C1/C2/M6 (schema compaction & literal preservation),
 * and N2/M8 (bounded notice buffering & error/conversation retention classification).
 */
import { Buffer } from "node:buffer";
import { randomUUID } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import * as piAi from "@earendil-works/pi-ai";
import type {
  Api,
  AssistantMessage,
  AssistantMessageEventStream,
  Context,
  InputContent,
  JsonObject,
  Message,
  Model,
  SimpleStreamOptions,
  ToolCall,
  ToolDefinitionLike,
  ToolResultMessage,
  TranscriptContext,
} from "@earendil-works/pi-ai";
import {
  type AcpContentBlock,
  type AcpPromptUsage,
  AcpRpcError,
  classifyPermissionInputs,
} from "./acp-client.ts";
import type { BridgeCallResult, BridgeTool } from "./bridge-server.ts";
import {
  ANTIGRAVITY_ACP_PROVIDER_ID,
  BRIDGE_SERVER_NAME,
  BRIDGE_TOOL_PREFIX,
  DEFAULT_TOOL_BATCH_COALESCE_MS,
  ENV_ENABLED,
  MAX_BRIDGE_TOOLS_BYTES,
  SENTINEL_API_KEY,
} from "./constants.ts";
import {
  canCollapseConstUnion,
  canNarrowRootBranch,
  type SchemaKwClassTag,
  selectCompactionPass,
  shouldPreserveVerbatim,
} from "./core/budget.ts";
import {
  checkTurnConfigUpdate,
  expectedParkedThought,
  type TierTag,
} from "./core/controls.ts";
import {
  decideToolResolution,
  type PendingMixTag,
} from "./core/lifecycle.ts";
import {
  guardToolUpdate,
  type ToolNameKindTag,
  type ToolStatusTag,
  type UpdateKindTag,
} from "./core/permissions.ts";
import {
  classifyError as classifyErrorTag,
  keepConversationOnError,
  stepNotice,
} from "./core/protocol.ts";
import {
  type AgyModelEntry,
  agyTierToTierTag,
  extractConfigOptionValues,
  resolveAgyModelTarget,
  tierTagToAgyTier,
} from "./models.ts";
import { classifySchemaKeywordName } from "./prompt-marshal.ts";
import {
  isSyntheticReminderMessage,
  omittedMediaNotice,
  type PromptRenderOptions,
  renderBootstrapBlocks,
  renderLateToolResultBlocks,
  renderUserTurnBlocks,
} from "./prompt.ts";
import {
  type AgySession,
  type AgySessionBinding,
  type AgySessionEvent,
  applyConfigOptionUpdate,
  armHoldTimer,
  assistantMessageDigest,
  beginSessionPromptTurn,
  cancelTurn,
  clearHoldTimer,
  closeSession,
  configureSessionModel,
  decideContinuity,
  detachParkedTools,
  endSessionPromptTurn,
  findContinuationDeltaStart,
  getBinding,
  getSession,
  invalidateSessionControls,
  isSessionStarting,
  messageAnchorDigest,
  messagePrefixDigest,
  prepareAgySession,
  refreshSessionConfig,
  releaseSessionStart,
  rememberSessionBinding,
  resumeParkedSessionTurn,
  sendPrompt,
  sessionNeedsControlReconfiguration,
  sessionPhaseOf,
  startAgySession,
  tryAcquireSessionStart,
} from "./session.ts";
import {
  type AntigravityAcpSettings,
  type AntigravityAuthMethod,
  DEFAULT_ANTIGRAVITY_AUTH_METHOD,
  evaluateProviderGate,
} from "./settings.ts";

export { isSyntheticReminderMessage } from "./prompt.ts";
export { MAX_BRIDGE_TOOLS_BYTES } from "./constants.ts";

/**
 * agy keeps a few harmless internal bookkeeping/resource tools even when `tools: []` and
 * `excludeDefaultComponents: true` are configured. Every other non-bridge builtin is refused.
 */
const AGY_TOOLS_WITHOUT_HOST_EFFECT: ReadonlySet<string> = new Set([
  "manage_task",
  "finish",
  "list_resources",
  "read_resource",
]);

const AUTH_GUIDANCE =
  'Antigravity CLI authentication failed. Configure GEMINI_API_KEY (authMethod: "gemini-api-key"), GOOGLE_CLOUD_PROJECT (authMethod: "agent-platform"), or sign in locally with agy (authMethod: "oauth-personal" or "oauth-business"), then retry.';

const MAX_HELD_NOTICE_CHARS = 512;

type CompactionPass = {
  readonly topDescriptionMax: number;
  readonly nestedDescriptionMax: number;
  readonly dropNestedDescriptions: boolean;
};

const COMPACTION_PASSES: readonly CompactionPass[] = [
  { topDescriptionMax: 240, nestedDescriptionMax: 160, dropNestedDescriptions: false },
  { topDescriptionMax: 120, nestedDescriptionMax: 60, dropNestedDescriptions: false },
  { topDescriptionMax: 80, nestedDescriptionMax: 0, dropNestedDescriptions: true },
];

// agy streams quota retry notices as plain text/thinking lines before retrying itself.
const RETRY_NOTICE =
  /(?:^|\n)[^\S\n]*(?:⚠\uFE0F?[^\S\n]*)?API error \(attempt \d+\):[^\S\n]*([^\n]+)/;
const QUOTA_EXHAUSTED = /\bRESOURCE_EXHAUSTED\b|\bcode 429\b/;
const NOTICE_MARK = /^[^\S\n]*(?:⚠\uFE0F?[^\S\n]*)?/;
const NOTICE_HEAD = "API error (attempt ";
const NOTICE_ATTEMPT = /^\d*$|^\d+\)(?::.*)?$/;

export type AntigravityBinding = AgySessionBinding;

type ExtendedStreamOptions = SimpleStreamOptions & {
  readonly streamKind?: string;
  readonly toolChoice?: string;
};

type ExtendedAssistantMessage = AssistantMessage & {
  responseModel?: string;
  providerThinkingLevel?: string;
};

export type AntigravityStreamDeps = {
  readonly getCwd?: () => string;
  readonly resolveExecutable: (settings: AntigravityAcpSettings) => string;
  readonly loadSettings: (cwd: string) => AntigravityAcpSettings;
  readonly agentDir: string;
  readonly acpArgs?: readonly string[];
  readonly holdLimitMs?: number;
  readonly cancelTimeoutMs?: number;
  readonly toolBatchCoalesceMs?: number;
  readonly discoveredTools?: (key: string) => readonly ToolDefinitionLike[];
  readonly formatToolResultContent?: (
    key: string,
    message: ToolResultMessage,
  ) => readonly InputContent[];
  readonly onSessionKey?: (key: string) => void;
  readonly onBinding?: (key: string, binding: AntigravityBinding) => void;
  readonly onCatalog?: (
    entries: readonly AgyModelEntry[],
    info: { readonly executable: string; readonly authMethod: AntigravityAuthMethod },
  ) => void;
  readonly hasSentinel?: () => boolean;
};

export type AcpPromptPayload = {
  readonly sessionId: string;
  readonly prompt: readonly AcpContentBlock[];
};

type ExpectedTurnControls = {
  readonly configModelId: string;
  readonly thoughtLevel: string | undefined;
  readonly activeThoughtLevel: string | undefined;
  readonly thoughtControlPresent: boolean;
};

type ExtractedContext = {
  readonly systemPrompt: string;
  readonly messages: readonly Message[];
  readonly tools: readonly ToolDefinitionLike[];
};

function toSchemaKwClassTag(key: string): SchemaKwClassTag {
  const cls = classifySchemaKeywordName(key);
  if (cls === "literal") return "KwLiteral";
  if (cls === "schema_map") return "KwSchemaMap";
  if (cls === "schema_value") return "KwStructural";
  if (cls === "description" || cls === "title") return "KwAnnotation";
  return "KwOther";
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

function hasStoredSentinel(agentDir: string): boolean {
  const authPath = join(agentDir, "auth.json");
  if (!existsSync(authPath)) return false;
  try {
    const raw = JSON.parse(readFileSync(authPath, "utf8")) as Record<string, unknown>;
    const entry = raw[ANTIGRAVITY_ACP_PROVIDER_ID];
    return (
      isPlainRecord(entry) &&
      entry.type === "oauth" &&
      entry.access === SENTINEL_API_KEY
    );
  } catch {
    return false;
  }
}

function toTierTagOrUndefined(value: string | undefined): TierTag | undefined {
  if (value === "low" || value === "medium" || value === "high" || value === "xhigh") {
    return agyTierToTierTag(value);
  }
  return undefined;
}

function extractContext(input: TranscriptContext | Context): ExtractedContext {
  const rawMessages = input.messages ?? [];
  const hasSystem = rawMessages.some((m) => m.role === "system");
  if (
    hasSystem &&
    typeof piAi.collapseSystemMessages === "function" &&
    typeof piAi.getInitialSystemMessage === "function" &&
    typeof piAi.getCurrentSystemPrompt === "function" &&
    typeof piAi.getCurrentTools === "function"
  ) {
    const transcript = piAi.collapseSystemMessages(input as TranscriptContext);
    const head = piAi.getInitialSystemMessage(transcript.messages);
    const messages = transcript.messages.filter((m) => m.role !== "system");
    const systemPrompt = head ? piAi.getCurrentSystemPrompt(transcript.messages) : "";
    let tools = head ? piAi.getCurrentTools(transcript.messages) : [];
    if (input.activeToolNames !== undefined) {
      const allowed = new Set(input.activeToolNames);
      tools = tools.filter((t) => allowed.has(t.name));
    }
    return { systemPrompt, messages, tools };
  }
  const legacy = input as Context;
  let tools = legacy.tools ?? [];
  if (input.activeToolNames !== undefined) {
    const allowed = new Set(input.activeToolNames);
    tools = tools.filter((t) => allowed.has(t.name));
  }
  return {
    systemPrompt: legacy.systemPrompt ?? "",
    messages: rawMessages,
    tools,
  };
}

export function createAntigravityStream(
  deps: AntigravityStreamDeps,
): (
  model: Model<Api>,
  context: TranscriptContext,
  options?: SimpleStreamOptions,
) => AssistantMessageEventStream {
  return (model, context, options) => {
    const stream = piAi.createAssistantMessageEventStream();
    void runStream(stream, model, context, options as ExtendedStreamOptions | undefined, deps);
    return stream;
  };
}

type StreamState = {
  readonly stream: AssistantMessageEventStream;
  readonly output: ExtendedAssistantMessage;
  readonly model: Model<Api>;
  openTextIndex: number | undefined;
  openThinkingIndex: number | undefined;
  heldNotice: { kind: "text" | "thinking"; text: string } | undefined;
};

async function runStream(
  stream: AssistantMessageEventStream,
  model: Model<Api>,
  rawContext: TranscriptContext,
  options: ExtendedStreamOptions | undefined,
  deps: AntigravityStreamDeps,
): Promise<void> {
  const initialTarget = resolveAgyModelTarget(model.id, options?.reasoning);
  const output = emptyOutput(model, initialTarget.agyModelId, initialTarget.thinkingTier);
  const state: StreamState = {
    stream,
    output,
    model,
    openTextIndex: undefined,
    openThinkingIndex: undefined,
    heldNotice: undefined,
  };
  let session: AgySession | undefined;
  let preparedLeaseToRelease: (() => void) | undefined;
  let acquiredStartKey: string | undefined;
  let ephemeral = false;
  let completed = false;
  try {
    if (options?.signal?.aborted) throw abortError(options.signal);
    const projectCwd = options?.cwd ?? deps.getCwd?.() ?? process.cwd();
    const settings = deps.loadSettings(projectCwd);
    const hasSentinel = deps.hasSentinel ? deps.hasSentinel() : hasStoredSentinel(deps.agentDir);
    const streamGate = evaluateProviderGate("OpStream", settings, hasSentinel);
    if (!streamGate.allowed) {
      if (streamGate.code === "DenyInvalidAuth") {
        throw new Error(
          `Unsupported antigravity-acp authMethod "${settings.invalidAuthMethod ?? ""}". Supported values: "gemini-api-key", "agent-platform", "oauth-personal", "oauth-business".`,
        );
      }
      if (streamGate.code === "DenyEnvGarbage") {
        throw new Error(
          `Invalid ${ENV_ENABLED} value "${settings.invalidEnabledEnv ?? ""}". Expected boolean true/false/1/0.`,
        );
      }
      if (streamGate.code === "DenyDisabled") {
        throw new Error("Antigravity ACP provider is disabled in settings or environment.");
      }
      throw new Error(
        "Antigravity ACP provider requires explicit opt-in (enabled: true or sentinel credential).",
      );
    }
    const executable = deps.resolveExecutable(settings);
    const extracted = extractContext(rawContext);
    const requestedSessionId = options?.sessionId;
    ephemeral =
      options?.streamKind !== "main" ||
      requestedSessionId === undefined ||
      options.toolChoice === "none";

    const key = ephemeral ? `aux-${randomUUID()}` : requestedSessionId;
    if (key === undefined) throw new Error("Antigravity main streams require a session id.");
    // T1: atomically reserve non-ephemeral session key across prepare -> start -> turn so
    // concurrent overlapping prompts fail closed before touching or replacing the active session.
    if (!ephemeral) {
      if (isSessionStarting(key) || !tryAcquireSessionStart(key)) {
        throw new Error(
          "Antigravity ACP session is busy with an active prompt; concurrent prompts are not allowed.",
        );
      }
      acquiredStartKey = key;
    }
    deps.onSessionKey?.(key);
    const formatToolResult = deps.formatToolResultContent;
    const promptOptions: PromptRenderOptions | undefined =
      formatToolResult === undefined
        ? undefined
        : {
            formatToolResultContent: (message) => formatToolResult(key, message),
          };
    const tools = ephemeral ? [] : bridgeTools(extracted.tools, deps.discoveredTools?.(key) ?? []);
    const prepared = await prepareAgySession({
      key,
      agentDir: deps.agentDir,
      systemPrompt: extracted.systemPrompt,
      projectCwd,
      tools,
    });
    preparedLeaseToRelease = prepared.releaseBridgeLease;
    if (options?.signal?.aborted) throw abortError(options.signal);

    const inFlightDetach = getSession(key)?.detaching;
    if (inFlightDetach !== undefined) {
      await inFlightDetach;
      if (options?.signal?.aborted) throw abortError(options.signal);
    }

    const existing = getSession(key);
    const binding = getBinding(key);
    const syncedCount = existing?.syncedCount ?? binding?.syncedCount ?? 0;
    const pendingToolResultStart = findPendingToolResultStart(
      extracted.messages,
      existing,
      syncedCount,
    );
    const beginsWithPendingToolResult = pendingToolResultStart !== undefined;
    const trailingAfterSynced = extracted.messages.slice(
      Math.min(syncedCount, extracted.messages.length),
    );

    if (
      existing !== undefined &&
      (existing.queue.size > 0 || existing.queue.hasDetached()) &&
      !beginsWithPendingToolResult &&
      trailingAfterSynced.some(
        (message) => message.role === "user" && !isSyntheticReminderMessage(message),
      )
    ) {
      closeSession(key, "interrupted by the user", { keepConversation: true });
    }

    const live = getSession(key);
    const currentBinding = getBinding(key);
    const deltaStart = ephemeral
      ? undefined
      : findContinuationDeltaStart(extracted.messages, currentBinding);
    let decision = ephemeral
      ? "bootstrap"
      : decideContinuity({
          live: live !== undefined && !live.exited,
          conversationId: live?.conversationId ?? currentBinding?.conversationId,
          prefixMatches: deltaStart !== undefined,
          resumeMode: settings.resumeMode ?? "auto",
          hasPendingCalls:
            live !== undefined &&
            !live.exited &&
            (live.queue.size > 0 || live.queue.hasDetached()),
          beginsWithPendingToolResult,
          phase: sessionPhaseOf(live),
        });
    if (decision === "busy") {
      // Leave `session` undefined so the catch block does not disrupt the active in-flight turn (T1).
      throw new Error(
        "Antigravity ACP session is busy with an active prompt; concurrent prompts are not allowed.",
      );
    }

    let expectedPromptSeq: number;
    let expectedControls: ExpectedTurnControls;

    if (decision === "resolve-tools") {
      session = live;
      if (session === undefined) {
        throw new Error("Antigravity continuity selected a missing resident session.");
      }
      clearHoldTimer(session);
      const toolsChanged = session.toolsHash !== prepared.workspace.toolsHash;
      const systemPromptChanged = session.systemPromptHash !== prepared.workspace.systemPromptHash;
      const controlsChanged = sessionNeedsControlReconfiguration(
        session,
        model.id,
        options?.reasoning,
      );
      if (pendingToolResultStart === undefined) {
        throw new Error(
          "Antigravity continuity selected parked resolution without a pending tool result.",
        );
      }
      const pendingSlice = extracted.messages.slice(pendingToolResultStart);
      const { results, steering } = collectPendingToolMessages(session, pendingSlice);
      const mix = classifyPendingMix(session, results);
      // T2: every tool-resolution decision (incl. MixPartial) flows through `decideToolResolution`.
      const action = decideToolResolution(
        mix,
        toolsChanged,
        controlsChanged,
        systemPromptChanged,
      );

      let resolution: ToolResolution;
      let detachedDuringTransition = false;

      if (action === "ResDetachFirst") {
        if (session.queue.size > 0) {
          const detachedCleanly = await detachParkedTools(
            session,
            toolsChanged
              ? "Host tool list changed; refreshing session config and delivering tool results in the follow-up prompt."
              : mix === "MixPartial"
                ? "Mixed parked and detached host tool calls; cancelling active turn to deliver all results in a follow-up prompt."
                : "Model or reasoning settings changed; cancelling active turn to reconfigure controls and deliver tool results in the follow-up prompt.",
          );
          // T6: check abort immediately after awaiting detach before mutating/dispatching.
          if (options?.signal?.aborted) throw abortError(options.signal);
          if (!detachedCleanly) {
            detachedDuringTransition = true;
          }
        }
        for (const result of results) {
          if (session.queue.isDetached(result.toolCallId)) {
            session.queue.consumeDetached(result.toolCallId);
          }
        }
        resolution = { mode: "detached", results, steering };
      } else if (action === "ResReplyDetached") {
        for (const result of results) session.queue.consumeDetached(result.toolCallId);
        resolution = { mode: "detached", results, steering };
      } else if (action === "ResReplyParked") {
        session.tools = tools;
        session.lastUsedAt = Date.now();
        if (!resumeParkedSessionTurn(session)) {
          throw new Error("Antigravity ACP session is not ready to resume parked tool calls.");
        }
        resolveParkedResults(session, results, steering, promptOptions);
        resolution = { mode: "parked" };
      } else {
        throw new Error("Antigravity has no matching held tool calls to resolve.");
      }

      if (resolution.mode === "parked") {
        preparedLeaseToRelease();
        preparedLeaseToRelease = undefined;
        // T4: parked `expectedControls.thoughtLevel` strictly mirrors verified active thought.
        const parkedTier = expectedParkedThought(session.controlState);
        const parkedThought =
          parkedTier !== undefined ? tierTagToAgyTier(parkedTier) : session.activeThoughtLevel;
        output.responseModel = session.modelId;
        if (parkedThought !== undefined) output.providerThinkingLevel = parkedThought;
        else delete output.providerThinkingLevel;
        expectedPromptSeq = session.promptSeq;
        expectedControls = {
          configModelId: session.activeConfigModel ?? initialTarget.configModelId,
          thoughtLevel: parkedThought,
          activeThoughtLevel: parkedThought,
          thoughtControlPresent: session.thoughtControlPresent === true || parkedThought !== undefined,
        };
        stream.push({ type: "start", partial: output });
      } else {
        let fellBackToFreshSession = false;
        const refreshed = detachedDuringTransition
          ? false
          : await refreshSessionConfig(session, prepared.workspace, tools, options?.signal);
        if (options?.signal?.aborted) throw abortError(options.signal);
        if (!refreshed) {
          if (!detachedDuringTransition) {
            closeSession(key, "config_refresh_failed", { keepConversation: true });
          }
          const resumeConversationId =
            (settings.resumeMode ?? "auto") === "auto"
              ? currentBinding?.conversationId
              : undefined;
          preparedLeaseToRelease = undefined;
          session = await startAgySession({
            prepared,
            executable,
            acpArgs: deps.acpArgs,
            modelId: initialTarget.agyModelId,
            ...(resumeConversationId === undefined ? {} : { conversationId: resumeConversationId }),
            tools,
            authMethod: settings.authMethod ?? DEFAULT_ANTIGRAVITY_AUTH_METHOD,
            holdLimitMs: deps.holdLimitMs,
            cancelTimeoutMs: deps.cancelTimeoutMs,
            signal: options?.signal,
            ...(deps.onCatalog !== undefined ? { onCatalog: deps.onCatalog } : {}),
          });
          if (!session.resumedFromConversation) {
            fellBackToFreshSession = true;
            session.syncedCount = 0;
            session.prefixDigest = messagePrefixDigest([]);
            session.lastAssistantDigest = undefined;
            session.lastInputDigest = undefined;
          }
        } else {
          preparedLeaseToRelease();
          preparedLeaseToRelease = undefined;
        }
        if (!beginSessionPromptTurn(session)) {
          session = undefined;
          throw new Error(
            "Antigravity ACP session is not ready to dispatch a follow-up tool-result prompt.",
          );
        }
        const target = await configureSessionModel(
          session,
          model.id,
          options?.reasoning,
          options?.signal,
        );
        output.responseModel = target.agyModelId;
        if (target.thinkingTier !== undefined) output.providerThinkingLevel = target.thinkingTier;
        else delete output.providerThinkingLevel;
        expectedControls = {
          configModelId: target.configModelId,
          thoughtLevel: target.thoughtLevel,
          activeThoughtLevel: session.activeThoughtLevel,
          thoughtControlPresent: session.thoughtControlPresent === true,
        };
        const blocks = fellBackToFreshSession
          ? renderBootstrapBlocks(...splitBootstrapMessages(extracted.messages), promptOptions)
          : renderLateToolResultBlocks(resolution.results, resolution.steering, {
              reason: toolsChanged || systemPromptChanged ? "config-refresh" : "timeout",
              ...promptOptions,
            });
        expectedPromptSeq = await dispatchPrompt(session, blocks, model, options);
        stream.push({ type: "start", partial: output });
      }
    } else {
      if (decision === "delta" && live !== undefined) {
        const refreshed = await refreshSessionConfig(
          live,
          prepared.workspace,
          tools,
          options?.signal,
        );
        if (options?.signal?.aborted) throw abortError(options.signal);
        if (refreshed) {
          session = live;
          preparedLeaseToRelease();
          preparedLeaseToRelease = undefined;
        } else {
          closeSession(key, "config_refresh_failed", { keepConversation: true });
          decision =
            currentBinding?.conversationId !== undefined &&
            (settings.resumeMode ?? "auto") === "auto"
              ? "reattach"
              : "bootstrap";
        }
      }

      if (session === undefined) {
        if (live !== undefined) {
          closeSession(key, "continuity_restart", { keepConversation: true });
        }
        const conversationId = decision === "reattach" ? currentBinding?.conversationId : undefined;
        preparedLeaseToRelease = undefined;
        session = await startAgySession({
          prepared,
          executable,
          acpArgs: deps.acpArgs,
          modelId: initialTarget.agyModelId,
          ...(conversationId === undefined ? {} : { conversationId }),
          tools,
          authMethod: settings.authMethod ?? DEFAULT_ANTIGRAVITY_AUTH_METHOD,
          holdLimitMs: deps.holdLimitMs,
          cancelTimeoutMs: deps.cancelTimeoutMs,
          signal: options?.signal,
          ...(deps.onCatalog !== undefined ? { onCatalog: deps.onCatalog } : {}),
        });
        if (decision === "reattach" && !session.resumedFromConversation) {
          decision = "bootstrap";
        }
        if (decision === "bootstrap") {
          session.syncedCount = 0;
          session.prefixDigest = messagePrefixDigest([]);
          session.lastAssistantDigest = undefined;
          session.lastInputDigest = undefined;
        }
      }

      if (!beginSessionPromptTurn(session)) {
        // Detach our reference so we do not cancel an active turn belonging to another call (T1).
        const busyPhase = sessionPhaseOf(session);
        session = undefined;
        throw new Error(
          `Antigravity ACP session is busy (${busyPhase}); cannot dispatch concurrent prompt.`,
        );
      }
      const target = await configureSessionModel(
        session,
        model.id,
        options?.reasoning,
        options?.signal,
      );
      output.responseModel = target.agyModelId;
      if (target.thinkingTier !== undefined) output.providerThinkingLevel = target.thinkingTier;
      else delete output.providerThinkingLevel;
      expectedControls = {
        configModelId: target.configModelId,
        thoughtLevel: target.thoughtLevel,
        activeThoughtLevel: session.activeThoughtLevel,
        thoughtControlPresent: session.thoughtControlPresent === true,
      };

      const blocks =
        decision === "bootstrap" || deltaStart === undefined
          ? renderBootstrapBlocks(...splitBootstrapMessages(extracted.messages), promptOptions)
          : renderUserTurnBlocks(extracted.messages.slice(deltaStart), promptOptions);
      expectedPromptSeq = await dispatchPrompt(session, blocks, model, options);
      stream.push({ type: "start", partial: output });
    }

    await pumpTurn(
      state,
      session,
      expectedPromptSeq,
      expectedControls,
      options?.signal,
      deps.toolBatchCoalesceMs ?? DEFAULT_TOOL_BATCH_COALESCE_MS,
    );

    if (
      !ephemeral &&
      (output.stopReason === "stop" ||
        output.stopReason === "length" ||
        output.stopReason === "toolUse")
    ) {
      session.syncedCount = extracted.messages.length + 1;
      session.prefixDigest = messagePrefixDigest(extracted.messages);
      session.lastAssistantDigest = assistantMessageDigest(output);
      session.lastInputDigest = messageAnchorDigest(
        extracted.messages[extracted.messages.length - 1],
      );
      session.lastUsedAt = Date.now();
      const bindingResult = rememberSessionBinding(session);
      if (bindingResult !== undefined) deps.onBinding?.(session.key, bindingResult);
    }
    completed = true;
  } catch (error) {
    flushHeldNotice(state);
    closeOpenBlocks(state);
    const classifiedErr = classifyErrorInfo(error, options?.signal?.aborted === true);
    output.stopReason = classifiedErr.kind === "ErrAborted" ? "aborted" : "error";
    output.errorMessage = classifiedErr.message;
    if (session !== undefined) {
      if (classifiedErr.kind === "ErrAborted") {
        // T6: cancel turn, invalidate controls, drain stale events, and keep clean continuity when cancelled cleanly.
        const cancelledCleanly = await cancelTurn(session);
        invalidateSessionControls(session);
        session.events.drain();
        if (!cancelledCleanly || session.exited) {
          closeSession(session.key, "aborted", { keepConversation: true });
        }
      } else {
        const keepConversation = keepConversationOnError(classifiedErr.kind);
        if (keepConversation) {
          await cancelTurn(session);
        }
        closeSession(session.key, "turn_error", { keepConversation });
      }
    }
    stream.push({ type: "error", reason: output.stopReason, error: output });
  } finally {
    preparedLeaseToRelease?.();
    endSessionPromptTurn(session);
    if (ephemeral && session !== undefined) {
      closeSession(session.key, completed ? "one_shot_complete" : "one_shot_failed", {
        keepConversation: false,
      });
    }
    if (acquiredStartKey !== undefined) {
      releaseSessionStart(acquiredStartKey);
    }
    stream.end();
  }
}

export function bridgeTools(
  active: readonly ToolDefinitionLike[],
  discovered: readonly ToolDefinitionLike[],
): BridgeTool[] {
  const tools = new Map<string, ToolDefinitionLike>();
  for (const tool of active) tools.set(tool.name, tool);
  for (const tool of discovered) {
    if (!tools.has(tool.name)) tools.set(tool.name, tool);
  }
  const sorted = [...tools.values()].sort((left, right) =>
    left.name < right.name ? -1 : left.name > right.name ? 1 : 0,
  );
  const pass1 = sorted.map((tool) => compactBridgeTool(tool, COMPACTION_PASSES[0]!));
  const pass2 = sorted.map((tool) => compactBridgeTool(tool, COMPACTION_PASSES[1]!));
  const pass1Size = Buffer.byteLength(JSON.stringify(pass1), "utf8");
  const pass2Size = Buffer.byteLength(JSON.stringify(pass2), "utf8");
  const selected = selectCompactionPass(pass1Size, pass2Size, MAX_BRIDGE_TOOLS_BYTES);
  if (selected === "Pass1") return pass1;
  if (selected === "Pass2") return pass2;
  return sorted.map((tool) => compactBridgeTool(tool, COMPACTION_PASSES[2]!));
}

function compactBridgeTool(tool: ToolDefinitionLike, pass: CompactionPass): BridgeTool {
  const rawSchema = isPlainRecord(tool.parameters)
    ? tool.parameters
    : { type: "object", properties: {} };
  return {
    name: tool.name,
    description: truncateDescription(tool.description ?? "", pass.topDescriptionMax),
    inputSchema: compactToolSchema(rawSchema, pass, true),
  };
}

function compactToolSchema(
  schema: Record<string, unknown>,
  pass: CompactionPass,
  isRoot: boolean,
): Record<string, unknown> {
  const collapsedConst = tryCollapseConstUnion(schema, pass, isRoot);
  if (collapsedConst !== undefined) return collapsedConst;

  const out: Record<string, unknown> = {};
  let compactedRootProperties: Record<string, unknown> | undefined;
  if (isRoot && schema.type === "object" && isPlainRecord(schema.properties)) {
    const props: Record<string, unknown> = {};
    for (const [propName, propSchema] of Object.entries(schema.properties)) {
      props[propName] = compactSchemaValue(propSchema, pass);
    }
    compactedRootProperties = props;
  }

  for (const [key, value] of Object.entries(schema)) {
    const kwClass = toSchemaKwClassTag(key);
    // M6: preserve literal keywords (const/enum/default/examples) verbatim.
    if (shouldPreserveVerbatim(kwClass)) {
      out[key] = value;
      continue;
    }
    if (key === "description" && typeof value === "string") {
      if (!isRoot && pass.dropNestedDescriptions) continue;
      out[key] = truncateDescription(
        value,
        isRoot ? pass.topDescriptionMax : pass.nestedDescriptionMax,
      );
      continue;
    }
    if (kwClass === "KwSchemaMap" && isPlainRecord(value)) {
      if (key === "properties" && compactedRootProperties !== undefined) {
        out[key] = compactedRootProperties;
      } else {
        const map: Record<string, unknown> = {};
        for (const [entryKey, entrySchema] of Object.entries(value)) {
          map[entryKey] = compactSchemaValue(entrySchema, pass);
        }
        out[key] = map;
      }
      continue;
    }
    if (
      isRoot &&
      compactedRootProperties !== undefined &&
      (key === "anyOf" || key === "oneOf") &&
      Array.isArray(value)
    ) {
      out[key] = value.map((branch) =>
        compactRootUnionBranch(branch, compactedRootProperties, pass),
      );
      continue;
    }
    out[key] = compactSchemaValue(value, pass);
  }
  return out;
}

function hasKeywordRecursive(value: unknown, targetKey: string): boolean {
  if (Array.isArray(value)) {
    return value.some((item) => hasKeywordRecursive(item, targetKey));
  }
  if (!isPlainRecord(value)) return false;
  if (Object.hasOwn(value, targetKey)) return true;
  for (const [key, child] of Object.entries(value)) {
    if (shouldPreserveVerbatim(toSchemaKwClassTag(key))) continue;
    if (hasKeywordRecursive(child, targetKey)) return true;
  }
  return false;
}

function compactRootUnionBranch(
  branch: unknown,
  rootProperties: Record<string, unknown>,
  pass: CompactionPass,
): unknown {
  const compacted = compactSchemaValue(branch, pass);
  if (!isPlainRecord(compacted) || !isPlainRecord(compacted.properties)) return compacted;
  // C1/C2: narrow root union branch ONLY when kernel permits it.
  const additionalPropsIsTrue =
    compacted.additionalProperties === undefined || compacted.additionalProperties === true;
  const hasRecursiveUnevalProps = hasKeywordRecursive(compacted, "unevaluatedProperties");
  const hasIdKeyword = hasKeywordRecursive(compacted, "$id");
  if (!canNarrowRootBranch(additionalPropsIsTrue, hasRecursiveUnevalProps, hasIdKeyword)) {
    return compacted;
  }

  const narrowedProps: Record<string, unknown> = {};
  for (const [propName, propSchema] of Object.entries(compacted.properties)) {
    const rootProp = rootProperties[propName];
    if (rootProp !== undefined && schemasHaveSameConstraint(propSchema, rootProp)) {
      continue;
    }
    narrowedProps[propName] = propSchema;
  }
  const out: Record<string, unknown> = { ...compacted };
  if (Object.keys(narrowedProps).length > 0) out.properties = narrowedProps;
  else delete out.properties;
  return out;
}

function schemasHaveSameConstraint(left: unknown, right: unknown): boolean {
  return (
    JSON.stringify(stripSchemaAnnotations(left)) === JSON.stringify(stripSchemaAnnotations(right))
  );
}

// Drops `title`/`description` only where they annotate a schema. Inside literal keywords
// and property-name maps the same keys are data or names, so they are kept verbatim (M6).
function stripSchemaAnnotations(schema: unknown): unknown {
  if (Array.isArray(schema)) return schema.map(stripSchemaAnnotations);
  if (!isPlainRecord(schema)) return schema;
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(schema).sort()) {
    const kwClass = classifySchemaKeywordName(key);
    if (kwClass === "description" || kwClass === "title") continue;
    const value = schema[key];
    if (kwClass === "schema_map" && isPlainRecord(value)) {
      const map: Record<string, unknown> = {};
      for (const name of Object.keys(value).sort()) map[name] = stripSchemaAnnotations(value[name]);
      out[key] = map;
    } else if (kwClass === "schema_value") {
      out[key] = stripSchemaAnnotations(value);
    } else {
      out[key] = canonicalData(value);
    }
  }
  return out;
}

function canonicalData(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(canonicalData);
  if (!isPlainRecord(value)) return value;
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(value).sort()) out[key] = canonicalData(value[key]);
  return out;
}

function compactSchemaValue(value: unknown, pass: CompactionPass): unknown {
  if (Array.isArray(value)) {
    return value.map((item) => compactSchemaValue(item, pass));
  }
  if (isPlainRecord(value)) {
    return compactToolSchema(value, pass, false);
  }
  return value;
}

function tryCollapseConstUnion(
  schema: Record<string, unknown>,
  pass: CompactionPass,
  isRoot: boolean,
): Record<string, unknown> | undefined {
  const branches = Array.isArray(schema.anyOf)
    ? schema.anyOf
    : Array.isArray(schema.oneOf)
      ? schema.oneOf
      : undefined;
  if (branches === undefined) return undefined;
  if (
    isRoot &&
    schema.type === "object" &&
    isPlainRecord(schema.properties) &&
    Object.keys(schema.properties).length > 0
  ) {
    return undefined;
  }

  const hasExistingEnum = Object.hasOwn(schema, "enum");
  const hasDualUnion = Object.hasOwn(schema, "anyOf") && Object.hasOwn(schema, "oneOf");

  const literals: Array<string | number | boolean> = [];
  let literalType: "string" | "number" | "boolean" | undefined;
  let allConst = true;
  let hasDuplicates = false;
  for (const branch of branches) {
    if (!isPlainRecord(branch) || !Object.hasOwn(branch, "const")) {
      allConst = false;
      break;
    }
    for (const branchKey of Object.keys(branch)) {
      if (
        branchKey !== "const" &&
        branchKey !== "type" &&
        branchKey !== "description" &&
        branchKey !== "title"
      ) {
        allConst = false;
        break;
      }
    }
    if (!allConst) break;
    const val = branch.const;
    if (typeof val !== "string" && typeof val !== "number" && typeof val !== "boolean") {
      allConst = false;
      break;
    }
    if (typeof val === "number" && !Number.isFinite(val)) {
      allConst = false;
      break;
    }
    const valType: "string" | "number" | "boolean" =
      typeof val === "string" ? "string" : typeof val === "number" ? "number" : "boolean";
    if (
      branch.type !== undefined &&
      branch.type !== valType &&
      !(branch.type === "integer" && Number.isInteger(val))
    ) {
      allConst = false;
      break;
    }
    if (literals.includes(val)) hasDuplicates = true;
    if (literalType === undefined) literalType = valType;
    else if (literalType !== valType) {
      allConst = false;
      break;
    }
    literals.push(val);
  }

  if (
    !canCollapseConstUnion(branches.length, allConst, hasDuplicates, hasExistingEnum, hasDualUnion)
  ) {
    return undefined;
  }

  const out: Record<string, unknown> = {};
  for (const [key, value] of Object.entries(schema)) {
    if (key === "anyOf" || key === "oneOf") continue;
    if (shouldPreserveVerbatim(toSchemaKwClassTag(key))) {
      out[key] = value;
      continue;
    }
    if (key === "description" && typeof value === "string") {
      if (!isRoot && pass.dropNestedDescriptions) continue;
      out[key] = truncateDescription(
        value,
        isRoot ? pass.topDescriptionMax : pass.nestedDescriptionMax,
      );
      continue;
    }
    out[key] = compactSchemaValue(value, pass);
  }
  if (out.type === undefined && literalType !== undefined) {
    out.type = literalType;
  }
  out.enum = literals;
  return out;
}

function truncateDescription(text: string, maxChars: number): string {
  const collapsed = text.replace(/\s+/g, " ").trim();
  if (maxChars <= 0) return "";
  if (collapsed.length <= maxChars) return collapsed;
  if (maxChars <= 3) return collapsed.slice(0, maxChars);
  return `${collapsed.slice(0, maxChars - 3)}...`;
}

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function splitBootstrapMessages(
  messages: readonly Message[],
): [readonly Message[], readonly Message[]] {
  let lastUser = -1;
  for (let index = messages.length - 1; index >= 0; index -= 1) {
    if (messages[index]?.role === "user") {
      lastUser = index;
      break;
    }
  }
  if (lastUser < 0) return [[], messages];
  let turnStart = lastUser;
  while (turnStart > 0 && messages[turnStart - 1]?.role === "user") {
    turnStart -= 1;
  }
  return [messages.slice(0, turnStart), messages.slice(turnStart)];
}

function findPendingToolResultStart(
  messages: readonly Message[],
  existing: AgySession | undefined,
  _syncedCount: number,
): number | undefined {
  if (existing === undefined || (existing.queue.size === 0 && !existing.queue.hasDetached())) {
    return undefined;
  }
  let lastAssistant = -1;
  for (let index = messages.length - 1; index >= 0; index -= 1) {
    if (messages[index]?.role === "assistant") {
      lastAssistant = index;
      break;
    }
  }
  const start = lastAssistant + 1;
  for (let index = start; index < messages.length; index += 1) {
    const message = messages[index];
    if (message?.role === "toolResult" && existing.queue.hasCall(message.toolCallId)) {
      return start;
    }
  }
  return undefined;
}

type ToolResolution =
  | { readonly mode: "parked" }
  | {
      readonly mode: "detached";
      readonly results: readonly ToolResultMessage[];
      readonly steering: readonly Message[];
    };

function collectPendingToolMessages(
  session: AgySession,
  newMessages: readonly Message[],
): { readonly results: readonly ToolResultMessage[]; readonly steering: readonly Message[] } {
  const results: ToolResultMessage[] = [];
  const steering: Message[] = [];
  for (const message of newMessages) {
    if (message.role === "toolResult" && session.queue.hasCall(message.toolCallId)) {
      results.push(message);
    } else {
      steering.push(message);
    }
  }
  if (results.length === 0) {
    throw new Error("Antigravity has no matching held tool calls to resolve.");
  }
  return { results, steering };
}

function classifyPendingMix(
  session: AgySession,
  results: readonly ToolResultMessage[],
): PendingMixTag {
  if (results.length === 0) return "MixNone";
  let detachedCount = 0;
  for (const result of results) {
    if (session.queue.isDetached(result.toolCallId)) detachedCount += 1;
  }
  if (detachedCount === results.length) return "MixAllDetached";
  if (detachedCount > 0) return "MixPartial";
  return "MixAllParked";
}

function resolveParkedResults(
  session: AgySession,
  results: readonly ToolResultMessage[],
  steering: readonly Message[],
  promptOptions?: PromptRenderOptions,
): void {
  for (let resultIndex = 0; resultIndex < results.length; resultIndex += 1) {
    const message = results[resultIndex];
    if (message === undefined) continue;
    const result = bridgeResult(message, promptOptions);
    if (resultIndex === results.length - 1 && steering.length > 0) {
      const header = steering.every(isSyntheticReminderMessage)
        ? "[system notice while the tool ran]"
        : "[message from the user while the tool ran]";
      const steeringBlocks = renderUserTurnBlocks(steering, promptOptions);
      const first = steeringBlocks[0];
      if (first?.type === "text") {
        result.content.push({
          type: "text",
          text: `${header}\n${first.text}`,
        });
        for (const block of steeringBlocks.slice(1)) {
          result.content.push(block);
        }
      } else {
        result.content.push({
          type: "text",
          text: header,
        });
        for (const block of steeringBlocks) {
          result.content.push(block);
        }
      }
    }
    if (!session.queue.resolve(message.toolCallId, result)) {
      throw new Error(`Antigravity tool call ${message.toolCallId} is no longer pending.`);
    }
  }
}

function bridgeResult(
  message: ToolResultMessage,
  promptOptions?: PromptRenderOptions,
): BridgeCallResult {
  const content: BridgeCallResult["content"] = [];
  const blocks = promptOptions?.formatToolResultContent
    ? promptOptions.formatToolResultContent(message)
    : message.content;
  for (const block of blocks) {
    if (block.type === "text") {
      content.push({ type: "text", text: block.text });
    } else if (block.type === "image") {
      content.push({ type: "image", data: block.data, mimeType: block.mimeType });
    } else if (block.type === "audio" || block.type === "video") {
      content.push({ type: "text", text: omittedMediaNotice(block.type) });
    }
  }
  return { content, isError: message.isError };
}

async function dispatchPrompt(
  session: AgySession,
  blocks: readonly AcpContentBlock[],
  model: Model<Api>,
  options: SimpleStreamOptions | undefined,
): Promise<number> {
  if (session.conversationId === undefined) {
    throw new Error("Antigravity ACP session has no conversationId.");
  }
  const payload: { sessionId: string; prompt: AcpContentBlock[] } = {
    sessionId: session.conversationId,
    prompt: blocks.map((block) => ({ ...block })),
  };
  const replaced = await options?.onPayload?.(payload, model);
  if (options?.signal?.aborted) throw abortError(options.signal);
  const effective =
    replaced === undefined ? payload : normalizePromptPayload(replaced, payload.sessionId);
  return sendPrompt(session, effective.prompt, effective.sessionId);
}

function normalizePromptPayload(value: unknown, defaultSessionId: string): AcpPromptPayload {
  if (!isPlainRecord(value) || !Array.isArray(value.prompt)) {
    throw new Error("onPayload returned an invalid Antigravity ACP prompt payload.");
  }
  const sessionId =
    value.sessionId === undefined
      ? defaultSessionId
      : typeof value.sessionId === "string" && value.sessionId.length > 0
        ? value.sessionId
        : undefined;
  if (sessionId === undefined) {
    throw new Error("onPayload returned an invalid Antigravity ACP sessionId.");
  }
  const prompt: AcpContentBlock[] = [];
  for (const item of value.prompt) {
    if (!isPlainRecord(item) || typeof item.type !== "string") {
      throw new Error("onPayload returned an invalid Antigravity ACP content block.");
    }
    if (item.type === "text" && typeof item.text === "string") {
      prompt.push({ type: "text", text: item.text });
      continue;
    }
    if (
      item.type === "image" &&
      typeof item.data === "string" &&
      typeof item.mimeType === "string"
    ) {
      prompt.push({ type: "image", data: item.data, mimeType: item.mimeType });
      continue;
    }
    throw new Error("onPayload returned an unsupported Antigravity ACP content block.");
  }
  return { sessionId, prompt };
}

async function pumpTurn(
  state: StreamState,
  session: AgySession,
  expectedPromptSeq: number,
  expectedControls: ExpectedTurnControls,
  signal: AbortSignal | undefined,
  coalesceMs: number,
): Promise<void> {
  while (true) {
    if (signal?.aborted) throw abortError(signal);
    const event = session.events.shift();
    if (event !== undefined) {
      if (
        processSessionEvent(state, session, event, expectedPromptSeq, expectedControls) === "done"
      ) {
        return;
      }
      continue;
    }
    if (session.queue.hasUnclaimed()) {
      if (coalesceMs > 0) {
        await waitCoalesceWindow(coalesceMs, signal);
      }
      while (true) {
        const queued = session.events.shift();
        if (queued === undefined) break;
        if (
          processSessionEvent(state, session, queued, expectedPromptSeq, expectedControls) === "done"
        ) {
          return;
        }
      }
      if (session.queue.hasUnclaimed()) {
        emitToolCalls(state, session);
        return;
      }
      continue;
    }
    const readinessController = new AbortController();
    const readinessSignal = combinedSignal(signal, readinessController.signal);
    try {
      await Promise.race([
        session.queue.whenUnclaimed(readinessSignal),
        session.events.whenAvailable(readinessSignal),
      ]);
    } finally {
      readinessController.abort();
    }
  }
}

function processSessionEvent(
  state: StreamState,
  session: AgySession,
  event: AgySessionEvent,
  expectedPromptSeq: number,
  expectedControls: ExpectedTurnControls,
): "continue" | "done" {
  if (event.type === "exit") {
    throw new Error(
      `agy acp exited unexpectedly (code ${event.code ?? "null"}): ${session.client.stderrTail}`,
    );
  }
  if (event.promptSeq !== expectedPromptSeq) {
    if (event.type === "update") {
      const staleUpdate = event.notification.update;
      if (
        staleUpdate !== undefined &&
        (staleUpdate.sessionUpdate === "config_option_update" ||
          staleUpdate.configOptions !== undefined) &&
        event.controlSeq >= session.controlState.seq
      ) {
        invalidateSessionControls(session);
      }
    }
    return "continue";
  }
  if (event.type === "promptError") {
    throw event.error;
  }
  if (event.type === "promptDone") {
    flushHeldNotice(state);
    closeOpenBlocks(state);
    const stopReason = event.result.stopReason;
    if (stopReason === "cancelled") {
      throw new Error("Antigravity ACP cancelled the request");
    }
    applyUsage(state, event.result.usage);
    const mappedReason = stopReason === "max_tokens" ? "length" : "stop";
    state.output.stopReason = mappedReason;
    state.stream.push({ type: "done", reason: mappedReason, message: state.output });
    return "done";
  }
  if (event.type === "update") {
    const update = event.notification.update;
    if (!update) return "continue";
    const kind = update.sessionUpdate;
    if (kind === "config_option_update" || update.configOptions !== undefined) {
      if (!Array.isArray(update.configOptions) || update.configOptions.length === 0) {
        invalidateSessionControls(session);
        throw new Error(
          "Antigravity ACP received empty or malformed config_option_update during turn.",
        );
      }
      const hasModelOpt = update.configOptions.some(
        (opt) => opt.id === "model" || opt.category === "model",
      );
      const hasThoughtOpt = update.configOptions.some(
        (opt) => opt.id === "thought_level" || opt.category === "thought_level",
      );
      const hasFullModelSnapshot = update.configOptions.some(
        (opt) => (opt.id === "model" || opt.category === "model") && opt.options !== undefined,
      );
      const modelOpt = extractConfigOptionValues(update.configOptions, "model");
      const thoughtOpt = extractConfigOptionValues(update.configOptions, "thought_level");
      const expectedThought = expectedControls.thoughtLevel ?? expectedControls.activeThoughtLevel;
      const reportedModelId =
        modelOpt.currentValue !== undefined ? session.internModelId(modelOpt.currentValue) : 0;
      const snapshotDropsThought =
        hasFullModelSnapshot && !hasThoughtOpt && expectedThought !== undefined;
      const exactThoughtMismatch =
        hasThoughtOpt &&
        (expectedThought !== undefined
          ? thoughtOpt.currentValue !== expectedThought
          : thoughtOpt.currentValue !== undefined);
      const nextControlSeq = session.controlSeq + 1;
      const outcome = checkTurnConfigUpdate(
        "CtrlProvider",
        session.controlState,
        nextControlSeq,
        !snapshotDropsThought && !exactThoughtMismatch,
        hasModelOpt,
        hasModelOpt ? reportedModelId : session.controlState.modelId,
        hasThoughtOpt,
        toTierTagOrUndefined(thoughtOpt.currentValue),
      );
      if (outcome.kind === "StaleInvalidate") {
        invalidateSessionControls(session);
        return "continue";
      }
      if (outcome.kind === "DriftDetected") {
        invalidateSessionControls(session);
        throw new Error(
          `Antigravity ACP control drift during turn: expected model "${expectedControls.configModelId}"${expectedThought !== undefined ? ` / thought_level "${expectedThought}"` : ""}, server reported model "${modelOpt.currentValue ?? "missing"}"${hasThoughtOpt ? ` / thought_level "${thoughtOpt.currentValue ?? "missing"}"` : ""}.`,
        );
      }
      session.controlSeq = nextControlSeq;
      session.controlState = outcome.state;
      // Sync metadata fields directly without double-mutating `session.controlState` via `applyConfigOptionUpdate`.
      if (hasModelOpt) {
        session.advertisedConfigModels = modelOpt.values.length > 0 ? modelOpt.values : undefined;
        session.activeConfigModel = modelOpt.currentValue;
      }
      if (hasThoughtOpt) {
        session.advertisedThoughtLevels =
          thoughtOpt.values.length > 0 ? thoughtOpt.values : undefined;
        session.activeThoughtLevel = thoughtOpt.currentValue;
        session.thoughtControlPresent = true;
      } else if (hasFullModelSnapshot) {
        session.advertisedThoughtLevels = undefined;
        session.activeThoughtLevel = undefined;
        session.thoughtControlPresent = false;
      }
      return "continue";
    }
    if (
      kind === "agent_message_chunk" &&
      update.content?.type === "text" &&
      typeof update.content.text === "string"
    ) {
      streamNoticeAware(state, "text", update.content.text);
    } else if (
      kind === "agent_thought_chunk" &&
      update.content?.type === "text" &&
      typeof update.content.text === "string"
    ) {
      streamNoticeAware(state, "thinking", update.content.text);
    } else if (kind === "tool_call" || kind === "tool_call_update") {
      // P1.3: guard BOTH `tool_call` AND `tool_call_update` through `guardToolUpdate`.
      const updKind: UpdateKindTag = kind === "tool_call" ? "UpdToolCall" : "UpdToolCallUpdate";
      const statusTag = toToolStatusTag(update.status);
      const explicitName = typeof update.name === "string" ? update.name.trim() : "";
      const title = typeof update.title === "string" ? update.title.trim() : "";
      const classified = classifyPermissionInputs(
        {
          sessionId: event.notification.sessionId,
          toolCall: {
            toolCallId: typeof update.toolCallId === "string" ? update.toolCallId : undefined,
            name: explicitName || undefined,
            title: title || undefined,
            kind: typeof update.kind === "string" ? update.kind : undefined,
            rawInput: update.rawInput,
            args: update.args,
          },
        },
        BRIDGE_SERVER_NAME,
        BRIDGE_TOOL_PREFIX,
      );
      const nameKind: ToolNameKindTag =
        classified.nameKind === "NameOther" && AGY_TOOLS_WITHOUT_HOST_EFFECT.has(explicitName)
          ? "NameHarmlessBuiltin"
          : classified.nameKind === "NameNone" &&
              classified.callKind !== "KindExecute" &&
              AGY_TOOLS_WITHOUT_HOST_EFFECT.has(title)
            ? "NameHarmlessBuiltin"
            : classified.nameKind;
      const allowedBridgeTools = new Set(
        session.tools.map((tool) => `${BRIDGE_TOOL_PREFIX}${tool.name}`),
      );
      const inAllowlist =
        classified.resolvedBridgeTool !== undefined &&
        allowedBridgeTools.has(classified.resolvedBridgeTool);
      const verdict = guardToolUpdate(
        "PermProvider",
        updKind,
        statusTag,
        nameKind,
        classified.titleKind,
        classified.callKind,
        classified.rawBag,
        classified.argsBag,
        classified.bagsAgree,
        classified.titleMatchesBag,
        inAllowlist,
      );
      if (verdict === "GuardRefuseCancel" || verdict === "GuardRefuseCancelAndAbort") {
        const label = explicitName || title || "unknown";
        closeSession(session.key, "builtin_tool_refused", { keepConversation: false });
        throw new Error(
          `agy ran its builtin tool ${label}; the antigravity-acp lane refuses builtin tools.`,
        );
      }
    }
  }
  return "continue";
}

function streamNoticeAware(state: StreamState, kind: "text" | "thinking", chunk: string): void {
  if (!chunk) return;
  if (state.heldNotice !== undefined && state.heldNotice.kind !== kind) {
    flushHeldNotice(state);
  }
  const hasHeld = state.heldNotice !== undefined;
  const text = (state.heldNotice?.text ?? "") + chunk;
  state.heldNotice = undefined;

  const exhausted = quotaRetryNotice(text);
  const lineStart = text.lastIndexOf("\n") + 1;
  const tail = text.slice(lineStart);
  const isRetryPrefix = mayBecomeRetryNotice(tail);
  // N2: bounded retry-notice buffering routed strictly through `stepNotice`.
  const action = stepNotice(
    hasHeld,
    isRetryPrefix,
    exhausted !== undefined,
    tail.length,
    MAX_HELD_NOTICE_CHARS,
  );
  if (action === "NoticeTrigger429") {
    throw new Error(`${exhausted ?? "RESOURCE_EXHAUSTED"} (429 rate limit)`);
  }
  if (action === "NoticeHold") {
    const visible = text.slice(0, lineStart);
    if (visible.length > 0) {
      if (kind === "text") pushText(state, visible);
      else pushThinking(state, visible);
    }
    state.heldNotice = { kind, text: tail };
    return;
  }
  if (action === "NoticeFlush" || action === "NoticeIgnore") {
    if (kind === "text") pushText(state, text);
    else pushThinking(state, text);
  }
}

function flushHeldNotice(state: StreamState): void {
  const held = state.heldNotice;
  state.heldNotice = undefined;
  if (held === undefined || held.text.length === 0) return;
  if (held.kind === "text") pushText(state, held.text);
  else pushThinking(state, held.text);
}

function quotaRetryNotice(text: string): string | undefined {
  const detail = RETRY_NOTICE.exec(text)?.[1]?.trim();
  return detail && QUOTA_EXHAUSTED.test(detail) ? detail : undefined;
}

function mayBecomeRetryNotice(line: string): boolean {
  if (line.length === 0) return false;
  const rest = line.replace(NOTICE_MARK, "");
  if (rest.length < NOTICE_HEAD.length) return NOTICE_HEAD.startsWith(rest);
  return rest.startsWith(NOTICE_HEAD) && NOTICE_ATTEMPT.test(rest.slice(NOTICE_HEAD.length));
}

function emitToolCalls(state: StreamState, session: AgySession): void {
  flushHeldNotice(state);
  let call = session.queue.takeUnclaimed();
  while (call !== undefined) {
    emitToolCall(state, call);
    call = session.queue.takeUnclaimed();
  }
  armHoldTimer(session);
  finishWithTools(state);
}

function emitToolCall(
  state: StreamState,
  call: {
    readonly toolCallId: string;
    readonly name: string;
    readonly args: Record<string, unknown>;
  },
): void {
  closeOpenBlocks(state);
  const block: ToolCall = {
    type: "toolCall",
    id: call.toolCallId,
    name: call.name,
    arguments: call.args as JsonObject,
  };
  const contentIndex = state.output.content.length;
  state.output.content.push(block);
  state.stream.push({ type: "toolcall_start", contentIndex, partial: state.output });
  state.stream.push({
    type: "toolcall_delta",
    contentIndex,
    delta: JSON.stringify(call.args),
    partial: state.output,
  });
  state.stream.push({ type: "toolcall_end", contentIndex, toolCall: block, partial: state.output });
}

function finishWithTools(state: StreamState): void {
  closeOpenBlocks(state);
  applyUsage(state, undefined);
  state.output.stopReason = "toolUse";
  state.stream.push({ type: "done", reason: "toolUse", message: state.output });
}

function pushText(state: StreamState, delta: string): void {
  if (!delta) return;
  closeThinking(state);
  if (state.openTextIndex === undefined) {
    state.openTextIndex = state.output.content.length;
    state.output.content.push({ type: "text", text: "" });
    state.stream.push({
      type: "text_start",
      contentIndex: state.openTextIndex,
      partial: state.output,
    });
  }
  const block = state.output.content[state.openTextIndex];
  if (block?.type !== "text") throw new Error("Antigravity text stream lost its open block.");
  block.text += delta;
  state.stream.push({
    type: "text_delta",
    contentIndex: state.openTextIndex,
    delta,
    partial: state.output,
  });
}

function pushThinking(state: StreamState, delta: string): void {
  if (!delta) return;
  closeText(state);
  if (state.openThinkingIndex === undefined) {
    state.openThinkingIndex = state.output.content.length;
    state.output.content.push({ type: "thinking", thinking: "" });
    state.stream.push({
      type: "thinking_start",
      contentIndex: state.openThinkingIndex,
      partial: state.output,
    });
  }
  const block = state.output.content[state.openThinkingIndex];
  if (block?.type !== "thinking") {
    throw new Error("Antigravity thinking stream lost its open block.");
  }
  block.thinking += delta;
  state.stream.push({
    type: "thinking_delta",
    contentIndex: state.openThinkingIndex,
    delta,
    partial: state.output,
  });
}

function closeText(state: StreamState): void {
  if (state.openTextIndex === undefined) return;
  const contentIndex = state.openTextIndex;
  const block = state.output.content[contentIndex];
  state.openTextIndex = undefined;
  if (block?.type !== "text") return;
  state.stream.push({
    type: "text_end",
    contentIndex,
    content: block.text,
    partial: state.output,
  });
}

function closeThinking(state: StreamState): void {
  if (state.openThinkingIndex === undefined) return;
  const contentIndex = state.openThinkingIndex;
  const block = state.output.content[contentIndex];
  state.openThinkingIndex = undefined;
  if (block?.type !== "thinking") return;
  state.stream.push({
    type: "thinking_end",
    contentIndex,
    content: block.thinking,
    partial: state.output,
  });
}

function closeOpenBlocks(state: StreamState): void {
  closeThinking(state);
  closeText(state);
}

function applyUsage(state: StreamState, usage: AcpPromptUsage | undefined): void {
  state.output.usage.input = usage?.inputTokens ?? 0;
  state.output.usage.output = usage?.outputTokens ?? 0;
  state.output.usage.cacheRead = usage?.cachedReadTokens ?? 0;
  state.output.usage.cacheWrite = usage?.cachedWriteTokens ?? 0;
  if (usage?.thoughtTokens != null) {
    state.output.usage.reasoning = usage.thoughtTokens;
  }
  state.output.usage.totalTokens =
    state.output.usage.input +
    state.output.usage.output +
    state.output.usage.cacheRead +
    state.output.usage.cacheWrite;
  state.output.usage.cost = piAi.calculateCost(state.model, state.output.usage);
}

function emptyOutput(
  model: Model<Api>,
  responseModel: string,
  providerThinkingLevel: string | undefined,
): ExtendedAssistantMessage {
  return {
    role: "assistant",
    content: [],
    api: model.api,
    provider: model.provider,
    model: model.id,
    responseModel,
    ...(providerThinkingLevel !== undefined ? { providerThinkingLevel } : {}),
    usage: {
      input: 0,
      output: 0,
      cacheRead: 0,
      cacheWrite: 0,
      totalTokens: 0,
      cost: { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, total: 0 },
    },
    stopReason: "stop",
    timestamp: Date.now(),
  };
}

function classifyErrorInfo(
  error: unknown,
  signalAborted: boolean,
): { readonly kind: ReturnType<typeof classifyErrorTag>; readonly message: string } {
  const isAborted = signalAborted || isAbortError(error);
  const detail = error instanceof Error ? error.message : String(error);
  const isAuth =
    (error instanceof AcpRpcError && error.code === -32000) ||
    /\b(?:not logged in|unauthenticated|authentication required|sign[\s-]?in)\b/i.test(detail);
  const isRateLimit =
    /\bRESOURCE_EXHAUSTED\b|\bquota\b|\brate[\s-]?limit(?:ed|ing|s)?\b|(?:(?:http(?:\/[\d.]+)?|status|code|error)[\s:=/-]*429\b|\b429\s+(?:too\s+many\s+requests|rate[\s-]?limit|resource[\s_-]?exhausted)\b|\(429\s+rate\s+limit\))/i.test(
      detail,
    );
  const kind = classifyErrorTag(isAborted, isAuth, isRateLimit);
  if (kind === "ErrAborted") return { kind, message: "aborted" };
  if (kind === "ErrAuth") return { kind, message: AUTH_GUIDANCE };
  if (kind === "ErrRateLimit") {
    return {
      kind,
      message: detail.includes("(429 rate limit)") ? detail : `${detail} (429 rate limit)`,
    };
  }
  return { kind, message: detail };
}

export function classifyError(error: unknown): string {
  return classifyErrorInfo(error, false).message;
}

function combinedSignal(primary: AbortSignal | undefined, local: AbortSignal): AbortSignal {
  return primary === undefined ? local : AbortSignal.any([primary, local]);
}

function isAbortError(error: unknown): boolean {
  return error instanceof DOMException && error.name === "AbortError";
}

function abortError(signal: AbortSignal): Error {
  return signal.reason instanceof Error
    ? signal.reason
    : new DOMException("The operation was aborted", "AbortError");
}

function waitCoalesceWindow(ms: number, signal: AbortSignal | undefined): Promise<void> {
  if (signal === undefined) {
    return new Promise<void>((resolve) => {
      setTimeout(resolve, ms);
    });
  }
  if (signal.aborted) return Promise.reject(abortError(signal));
  return new Promise<void>((resolve, reject) => {
    const timer = setTimeout(() => {
      signal.removeEventListener("abort", onAbort);
      resolve();
    }, ms);
    const onAbort = () => {
      clearTimeout(timer);
      reject(abortError(signal));
    };
    signal.addEventListener("abort", onAbort, { once: true });
  });
}
