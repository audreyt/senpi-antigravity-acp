/**
 * Standalone Senpi extension entrypoint for Google Antigravity (`agy acp`).
 * Uses public `@code-yeongyu/senpi` imports ONLY (zero internal `../../` imports, zero `zod`).
 * Every provider gate (A5) and branch-binding scan (H3/I1) routes strictly through
 * Bend-verified `src/core/{policy,lifecycle}.ts` and LemmaScript-verified
 * `src/search-binding-marshal.ts`.
 */
import { existsSync, readFileSync } from "node:fs";
import { mkdir } from "node:fs/promises";
import { dirname, join } from "node:path";
import {
  type ExtensionAPI,
  getAgentDir,
  type ProviderConfig,
  type ToolResultEvent,
} from "@code-yeongyu/senpi";
import type { OAuthCredential } from "@earendil-works/pi-ai";
import { createAntigravityAuthConfig } from "./auth.ts";
import {
  createAgyAuthStatusReader,
  lastProbedModels,
  probeAgyAuthStatus,
  probeAgyModels,
} from "./availability.ts";
import { stopBridgeServerIfIdle } from "./bridge-server.ts";
import {
  ANTIGRAVITY_ACP_API_ID,
  ANTIGRAVITY_ACP_NAME,
  ANTIGRAVITY_ACP_PROVIDER_ID,
  SENTINEL_API_KEY,
} from "./constants.ts";
import {
  type BranchEntryTag,
  decideHostBindingTarget,
  hostAllowsClaim,
  type HostRegEntry,
  hostSessionClosesOnShutdown,
  lookupHostSessionOwner,
  scanNewestBinding,
  stepHostEvent,
} from "./core/lifecycle.ts";
import { agyChildEnvironment } from "./environment.ts";
import { resolveAgyExecutable } from "./executable.ts";
import {
  parseAgyModels,
  readCachedAgyModels,
  readCachedAgyModelsSync,
  rememberCatalogEntries,
  STATIC_AGY_MODELS,
  toProviderModels,
  writeCachedAgyModels,
} from "./models.ts";
import {
  type BranchEntryKind,
  scanBranchForNewestBinding,
  validateBindingSyncCount,
} from "./search-binding-marshal.ts";
import {
  activeSessionCount,
  closeOwnedSessions,
  closeSession,
  type SeedBindingInput,
  seedBinding,
} from "./session.ts";
import {
  type AntigravityAcpSettings,
  DEFAULT_ANTIGRAVITY_AUTH_METHOD,
  evaluateProviderGate,
  loadAntigravityAcpSettingsFromDisk,
} from "./settings.ts";
import { createAntigravityStream } from "./stream.ts";
import { registerSubscriptionTools } from "./subscription-tools.ts";
import {
  collectToolSearchMatchesForAntigravity,
  formatToolSearchContentForBridge,
  isBridgeDiscoverable,
  type ToolSearchBridgeOverlay,
} from "./tool-search.ts";

export {
  collectToolSearchMatchesForAntigravity,
  formatToolSearchContentForBridge,
} from "./tool-search.ts";

const BINDING_ENTRY_TYPE = "antigravity-acp-binding";
const MAX_OVERLAYS_PER_SESSION = 256;
const discoveredBySession = new Map<string, Set<string>>();
const toolSearchOverlaysBySession = new Map<string, Map<string, ToolSearchBridgeOverlay>>();
const apiByOwner = new Map<number, ExtensionAPI>();
const sessionIdByKey = new Map<string, number>();
const keyBySessionId = new Map<number, string>();
let nextOwnerId = 1;
let nextSessionId = 1;
let hostReg: HostRegEntry[] = [];

function internSessionKey(key: string): number {
  const existing = sessionIdByKey.get(key);
  if (existing !== undefined) return existing;
  const assigned = nextSessionId++;
  sessionIdByKey.set(key, assigned);
  keyBySessionId.set(assigned, key);
  return assigned;
}

type StoredBindingEntry = SeedBindingInput & {
  readonly schemaVersion: 1;
};

function readStoredCredential(agentDir: string): OAuthCredential | undefined {
  const authPath = join(agentDir, "auth.json");
  if (!existsSync(authPath)) return undefined;
  try {
    const raw = JSON.parse(readFileSync(authPath, "utf8")) as Record<string, unknown>;
    const entry = raw[ANTIGRAVITY_ACP_PROVIDER_ID];
    if (isRecord(entry) && entry.type === "oauth") return entry as unknown as OAuthCredential;
    return undefined;
  } catch {
    return undefined;
  }
}

function recordOverlayBounded(
  map: Map<string, Map<string, ToolSearchBridgeOverlay>>,
  sessionKey: string,
  toolCallId: string,
  overlay: ToolSearchBridgeOverlay,
): void {
  let overlays = map.get(sessionKey);
  if (overlays === undefined) {
    overlays = new Map<string, ToolSearchBridgeOverlay>();
    map.set(sessionKey, overlays);
  }
  if (overlays.has(toolCallId)) {
    overlays.delete(toolCallId);
  }
  overlays.set(toolCallId, overlay);
  while (overlays.size > MAX_OVERLAYS_PER_SESSION) {
    const oldest = overlays.keys().next().value;
    if (oldest === undefined) break;
    overlays.delete(oldest);
  }
}

export default function antigravityAcpExtension(pi: ExtensionAPI): void {
  const ownerId = nextOwnerId++;
  apiByOwner.set(ownerId, pi);
  let currentCwd = process.cwd();
  const agentDir = getAgentDir();
  let subscriptionWarning = registerSubscriptionTools(pi, agentDir);
  const cachePath = join(agentDir, "antigravity-acp", "models.json");
  const availabilityCachePath = join(agentDir, "antigravity-acp", "availability.json");
  const loadSettings = (cwd = currentCwd): AntigravityAcpSettings =>
    loadAntigravityAcpSettingsFromDisk(cwd, agentDir);
  const resolveExecutable = (settings: AntigravityAcpSettings): string =>
    resolveAgyExecutable(settings);
  const readCredential = async (): Promise<OAuthCredential | undefined> =>
    readStoredCredential(agentDir);
  const hasSentinel = (): boolean =>
    readStoredCredential(agentDir)?.access === SENTINEL_API_KEY;
  const readAuthStatus = createAgyAuthStatusReader((options) =>
    probeAgyAuthStatus({
      settings: loadSettings(),
      cachePath: availabilityCachePath,
      force: options?.force,
      signal: options?.signal,
    }),
  );

  const initialEntries = readCachedAgyModelsSync(cachePath, Date.now()) ?? STATIC_AGY_MODELS;
  rememberCatalogEntries(initialEntries);

  const streamSimple = createAntigravityStream({
    getCwd: () => currentCwd,
    resolveExecutable,
    loadSettings,
    agentDir,
    discoveredTools: (key) => {
      const names = discoveredBySession.get(key);
      if (names === undefined) return [];
      const sid = sessionIdByKey.get(key);
      const owner = sid !== undefined ? lookupHostSessionOwner(hostReg, sid) : undefined;
      const ownerApi = owner !== undefined ? (apiByOwner.get(owner) ?? pi) : pi;
      return ownerApi
        .getAllTools()
        .filter((tool) => names.has(tool.name) && isBridgeDiscoverable(tool))
        .map((tool) => ({
          name: tool.name,
          description: tool.description ?? "",
          parameters: tool.parameters ?? { type: "object", properties: {} },
        }));
    },
    formatToolResultContent: (key, message) => {
      if (message.toolName !== "tool_search" || message.isError) return message.content;
      const overlay = toolSearchOverlaysBySession.get(key)?.get(message.toolCallId);
      return overlay === undefined
        ? message.content
        : formatToolSearchContentForBridge(message.content, overlay);
    },
    onSessionKey: (key) => {
      const sid = internSessionKey(key);
      if (hostAllowsClaim(hostReg, sid, ownerId) === "ClaimAllow") {
        hostReg = stepHostEvent(hostReg, { kind: "HostClaim", session: sid, owner: ownerId });
      }
    },
    onBinding: (key, binding) => {
      const sid = internSessionKey(key);
      const target = decideHostBindingTarget(hostReg, sid, ownerId);
      if (target.kind === "BindToOwner") {
        apiByOwner.get(target.owner)?.appendEntry(BINDING_ENTRY_TYPE, {
          schemaVersion: 1,
          ...binding,
        } satisfies StoredBindingEntry);
      }
    },
  });

  const config: ProviderConfig = {
    name: ANTIGRAVITY_ACP_NAME,
    baseUrl: ANTIGRAVITY_ACP_API_ID,
    api: ANTIGRAVITY_ACP_API_ID,
    localOnly: true,
    models: toProviderModels(initialEntries),
    streamSimple,
    refreshModels: async (context) => {
      const now = Date.now();
      const cached = await readCachedAgyModels(cachePath, now);
      if (cached !== undefined && cached.length > 0) {
        rememberCatalogEntries(cached);
        return toProviderModels(cached);
      }
      if (context.signal.aborted || !context.allowNetwork) {
        return toProviderModels(STATIC_AGY_MODELS);
      }
      const settings = loadSettings();
      // A5: invalid auth or disabled/non-opted-in state denies refresh via `decideProviderGate`.
      const gate = evaluateProviderGate("OpRefreshModels", settings, hasSentinel());
      if (!gate.allowed) {
        return toProviderModels(STATIC_AGY_MODELS);
      }

      const remembered = lastProbedModels();
      if (remembered !== undefined && remembered.length > 0) {
        rememberCatalogEntries(remembered);
        await cacheModels(cachePath, remembered, now);
        return toProviderModels(remembered);
      }
      try {
        const executable = resolveExecutable(settings);
        const result = await probeAgyModels({
          executable,
          env: agyChildEnvironment(process.env, {
            authMethod: settings.authMethod ?? DEFAULT_ANTIGRAVITY_AUTH_METHOD,
          }),
          signal: context.signal,
        });
        if (!result.ok || context.signal.aborted) return toProviderModels(STATIC_AGY_MODELS);
        const entries = parseAgyModels(result.stdout);
        if (entries.length === 0) return toProviderModels(STATIC_AGY_MODELS);
        rememberCatalogEntries(entries);
        await cacheModels(cachePath, entries, now);
        return toProviderModels(entries);
      } catch {
        return toProviderModels(STATIC_AGY_MODELS);
      }
    },
    fallbackEligible: () => {
      try {
        // A5: route fallback eligibility strictly through `decideProviderGate`.
        return evaluateProviderGate("OpFallback", loadSettings(), hasSentinel()).allowed;
      } catch {
        return false;
      }
    },
    oauth: createAntigravityAuthConfig({
      readSettings: () => loadSettings(),
      readAuthStatus,
      resolveExecutable,
      readStoredCredential: readCredential,
    }),
  };

  pi.registerProvider(ANTIGRAVITY_ACP_PROVIDER_ID, config);

  pi.on("session_start", async (event: { readonly reason?: string }, ctx) => {
    if (ctx.cwd) currentCwd = ctx.cwd;
    if (subscriptionWarning !== undefined && ctx.ui !== undefined) {
      ctx.ui.notify(subscriptionWarning, "warning");
      subscriptionWarning = undefined;
    }
    const sessionId = ctx.sessionManager.getSessionId();
    apiByOwner.set(ownerId, pi);
    hostReg = stepHostEvent(hostReg, {
      kind: "HostRegister",
      session: internSessionKey(sessionId),
      owner: ownerId,
    });
    if (event.reason === "new" || event.reason === "fork") {
      discoveredBySession.delete(sessionId);
      toolSearchOverlaysBySession.delete(sessionId);
      return;
    }
    const binding = newestBinding(await ctx.sessionManager.getBranch());
    if (binding !== undefined) seedBinding(sessionId, binding);
    else {
      discoveredBySession.delete(sessionId);
      toolSearchOverlaysBySession.delete(sessionId);
    }
  });
  pi.on("session_compact", (_event, ctx) => {
    const sessionId = ctx.sessionManager.getSessionId();
    toolSearchOverlaysBySession.delete(sessionId);
    closeSession(sessionId, "session_compact", { keepConversation: false });
  });
  pi.on("session_tree", async (_event, ctx) => {
    const sessionId = ctx.sessionManager.getSessionId();
    toolSearchOverlaysBySession.delete(sessionId);
    closeSession(sessionId, "session_tree", { keepConversation: false });
    const binding = newestBinding(await ctx.sessionManager.getBranch());
    if (binding !== undefined) seedBinding(sessionId, binding);
  });
  pi.on("model_select", (event: { readonly model: { readonly provider: string } }, ctx) => {
    if (event.model.provider === ANTIGRAVITY_ACP_PROVIDER_ID) return;
    closeSession(ctx.sessionManager.getSessionId(), "model_selected", { keepConversation: true });
  });
  pi.on("tool_result", (event: ToolResultEvent, ctx) => {
    if (event.toolName !== "tool_search" || ctx.model?.provider !== ANTIGRAVITY_ACP_PROVIDER_ID) {
      return;
    }
    const key = ctx.sessionManager.getSessionId();
    apiByOwner.set(ownerId, pi);
    hostReg = stepHostEvent(hostReg, {
      kind: "HostRegister",
      session: internSessionKey(key),
      owner: ownerId,
    });
    let discovered = discoveredBySession.get(key);
    if (discovered === undefined) {
      discovered = new Set<string>();
      discoveredBySession.set(key, discovered);
    }
    const overlay = collectToolSearchMatchesForAntigravity(pi, event, ctx, discovered);
    if (overlay !== undefined) {
      recordOverlayBounded(toolSearchOverlaysBySession, key, event.toolCallId, overlay);
    }
  });
  pi.on("session_shutdown", async (_event, ctx) => {
    const currentId = ctx?.sessionManager?.getSessionId?.();
    if (typeof currentId === "string" && currentId.length > 0) {
      const currentSid = internSessionKey(currentId);
      if (hostAllowsClaim(hostReg, currentSid, ownerId) === "ClaimAllow") {
        hostReg = stepHostEvent(hostReg, {
          kind: "HostRegister",
          session: currentSid,
          owner: ownerId,
        });
      }
    }
    const keys = new Set<string>();
    for (const entry of hostReg) {
      if (hostSessionClosesOnShutdown(hostReg, ownerId, entry.session) === "CloseSession") {
        const key = keyBySessionId.get(entry.session);
        if (key !== undefined) keys.add(key);
      }
    }
    hostReg = stepHostEvent(hostReg, { kind: "HostShutdown", owner: ownerId });
    apiByOwner.delete(ownerId);
    for (const key of keys) {
      discoveredBySession.delete(key);
      toolSearchOverlaysBySession.delete(key);
      const sid = sessionIdByKey.get(key);
      if (sid !== undefined && lookupHostSessionOwner(hostReg, sid) === undefined) {
        sessionIdByKey.delete(key);
        keyBySessionId.delete(sid);
      }
    }
    await closeOwnedSessions(keys);
    if (activeSessionCount() === 0) await stopBridgeServerIfIdle();
  });
}

async function cacheModels(
  path: string,
  entries: Parameters<typeof toProviderModels>[0],
  now: number,
): Promise<void> {
  await mkdir(dirname(path), { recursive: true });
  await writeCachedAgyModels(path, entries, now);
}

function newestBinding(branch: readonly unknown[]): StoredBindingEntry | undefined {
  const kinds: BranchEntryKind[] = [];
  const parsed: (StoredBindingEntry | undefined)[] = [];

  for (const entry of branch) {
    if (!isRecord(entry)) {
      kinds.push("other");
      parsed.push(undefined);
      continue;
    }
    if (entry.type === "compaction") {
      kinds.push("compaction");
      parsed.push(undefined);
      continue;
    }
    if (entry.type !== "custom" || entry.customType !== BINDING_ENTRY_TYPE) {
      kinds.push("other");
      parsed.push(undefined);
      continue;
    }
    const binding = parseBinding(entry.data);
    if (binding !== undefined) {
      kinds.push("valid_binding");
      parsed.push(binding);
    } else {
      kinds.push("corrupt_binding");
      parsed.push(undefined);
    }
  }

  // H3/I1: both LemmaScript scan and Bend lifecycle scan halt on compaction and corrupt bindings.
  const entriesNewestFirst: BranchEntryTag[] = [...kinds].reverse().map((kind) => {
    if (kind === "compaction") return "BrCompaction";
    if (kind === "valid_binding") return "BrBindingValid";
    if (kind === "corrupt_binding") return "BrBindingCorrupt";
    return "BrNone";
  });
  if (scanNewestBinding(entriesNewestFirst) !== "BindFound") {
    return undefined;
  }
  const index = scanBranchForNewestBinding(kinds);
  return index >= 0 ? parsed[index] : undefined;
}

function parseBinding(value: unknown): StoredBindingEntry | undefined {
  if (!isRecord(value) || value.schemaVersion !== 1) return undefined;
  if (
    typeof value.conversationId !== "string" ||
    typeof value.syncedCount !== "number" ||
    !Number.isInteger(value.syncedCount) ||
    !validateBindingSyncCount(value.syncedCount) ||
    typeof value.prefixDigest !== "string" ||
    typeof value.modelId !== "string"
  ) {
    return undefined;
  }
  return {
    schemaVersion: 1,
    conversationId: value.conversationId,
    syncedCount: value.syncedCount,
    prefixDigest: value.prefixDigest,
    modelId: value.modelId,
    ...(typeof value.lastAssistantDigest === "string"
      ? { lastAssistantDigest: value.lastAssistantDigest }
      : {}),
    ...(typeof value.lastInputDigest === "string"
      ? { lastInputDigest: value.lastInputDigest }
      : {}),
  };
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}
