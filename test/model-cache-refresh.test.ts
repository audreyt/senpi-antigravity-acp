import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  statSync,
  utimesSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { ExtensionAPI, ProviderConfig } from "@code-yeongyu/senpi";
import type { AssistantMessage, Message, Model, ToolResultMessage } from "@earendil-works/pi-ai";
import { afterEach, beforeEach, describe, expect, test, vi } from "vitest";
import { stopBridgeServer } from "../src/bridge-server.ts";

vi.mock("@code-yeongyu/senpi", () => import("./mocks/senpi.ts"));
vi.mock("@earendil-works/pi-ai", () => import("./mocks/pi-ai.ts"));

const { default: antigravityAcpExtension } = await import("../src/index.ts");
const {
  probeAgyAuthStatus,
  resetAvailabilityCachesForTests,
  statExecutableMtimeMs,
} = await import("../src/availability.ts");
const {
  MODEL_CACHE_SCHEMA_VERSION,
  readCachedAgyModelCatalog,
  resetModelCatalogCacheForTests,
  writeCachedAgyModels,
} = await import("../src/models.ts");
const {
  closeSession,
  sessionNeedsControlReconfiguration,
} = await import("../src/session.ts");
const { createAntigravityStream } = await import("../src/stream.ts");

const tempDirs: string[] = [];

beforeEach(() => {
  resetAvailabilityCachesForTests();
  resetModelCatalogCacheForTests();
  vi.stubEnv("SENPI_ANTIGRAVITY_ACP_ENABLED", "");
  vi.stubEnv("SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED", "");
  vi.stubEnv("SENPI_ANTIGRAVITY_ACP_EXECUTABLE", "");
  vi.stubEnv("SENPI_ANTIGRAVITY_ACP_AUTH_METHOD", "");
  delete process.env.SENPI_ANTIGRAVITY_ACP_ENABLED;
  delete process.env.SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED;
  delete process.env.SENPI_ANTIGRAVITY_ACP_EXECUTABLE;
  delete process.env.SENPI_ANTIGRAVITY_ACP_AUTH_METHOD;
});

afterEach(async () => {
  for (const id of ["s-orch-parked", "s-orch-rollout"]) {
    closeSession(id, "cleanup", { keepConversation: false });
  }
  await stopBridgeServer();
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
  vi.unstubAllEnvs();
});

function makeDir(prefix = "agy-cache-"): string {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
}

const AGY_164_MODELS = [
  "gemini-helium-high            Gemini Helium (High)",
  "gemini-helium-low             Gemini Helium (Low)",
  "gemini-4-hydrogen-high        Gemini Hydrogen (High)",
  "gemini-4-hydrogen-low         Gemini Hydrogen (Low)",
].join("\n");

const AGY_165_MODELS = [
  "gemini-4-neon-xhigh           Gemini Neon (XHigh)",
  "gemini-4-neon-high            Gemini Neon (High)",
  "gemini-4-neon-medium          Gemini Neon (Medium)",
  "gemini-4-neon-low             Gemini Neon (Low)",
  "gemini-helium-xhigh           Gemini Helium (XHigh)",
  "gemini-helium-high            Gemini Helium (High)",
  "gemini-helium-medium          Gemini Helium (Medium)",
  "gemini-helium-low             Gemini Helium (Low)",
  "gemini-pro-orchestrator-neon  Orchestrator (Neon)",
  "gemini-pro-orchestrator       Orchestrator (Carbon)",
].join("\n");

function makeFakeModelsExe(dir: string, modelsOut: string, counterFile: string): string {
  const exe = join(dir, "fake-agy.cjs");
  writeFileSync(
    exe,
    `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
if (args[0] === "acp" && args[1] === "--help") {
  process.stdout.write("Usage: agy acp\\n");
  process.exit(0);
}
if (args[0] === "models") {
  const prev = fs.existsSync(${JSON.stringify(counterFile)}) ? Number(fs.readFileSync(${JSON.stringify(counterFile)}, "utf8")) : 0;
  fs.writeFileSync(${JSON.stringify(counterFile)}, String(prev + 1), "utf8");
  process.stdout.write(${JSON.stringify(modelsOut + "\n")});
  process.exit(0);
}
process.exit(1);
`,
  );
  chmodSync(exe, 0o755);
  return exe;
}

function registerWithAgentDir(agentDir: string): {
  registered: { id: string; config: ProviderConfig };
  cleanup: () => void;
} {
  const prevDir = process.env.SENPI_CODING_AGENT_DIR;
  process.env.SENPI_CODING_AGENT_DIR = agentDir;
  let registered: { id: string; config: ProviderConfig } | undefined;
  const api: ExtensionAPI = {
    registerProvider(id, config) {
      registered = { id, config };
    },
    registerTool() {},
    getAllTools: () => [],
    appendEntry() {},
    on() {
      return () => {};
    },
  };
  antigravityAcpExtension(api);
  if (registered === undefined) {
    throw new Error("Expected antigravityAcpExtension to register provider");
  }
  return {
    registered,
    cleanup: () => {
      if (prevDir === undefined) delete process.env.SENPI_CODING_AGENT_DIR;
      else process.env.SENPI_CODING_AGENT_DIR = prevDir;
    },
  };
}

describe("model catalog cache invalidation & refresh source policy (M2)", () => {
  test("invalidates stale models.json on agy binary upgrade (mtime change) and reflects neon + orchestrator immediately", async () => {
    const dir = makeDir();
    const agentDir = join(dir, "agent");
    mkdirSync(join(agentDir, "antigravity-acp"), { recursive: true });
    const counterFile = join(dir, "probe-count.txt");
    const exe = makeFakeModelsExe(dir, AGY_164_MODELS, counterFile);
    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: {
          enabled: true,
          authMethod: "oauth-personal",
          executablePath: exe,
        },
      }),
    );

    const oldMtimeMs = statSync(exe).mtimeMs;
    const cachePath = join(agentDir, "antigravity-acp", "models.json");
    await writeCachedAgyModels(
      cachePath,
      [
        { id: "gemini-helium-high", label: "Gemini Helium (High)" },
        { id: "gemini-helium-low", label: "Gemini Helium (Low)" },
      ],
      Date.now(),
      { executable: exe, executableMtimeMs: oldMtimeMs, authMethod: "oauth-personal" },
    );

    const r1 = registerWithAgentDir(agentDir);
    try {
      expect(r1.registered.config.models?.map((m) => m.id)).toContain("gemini-helium");
      expect(r1.registered.config.models?.map((m) => m.id)).not.toContain("gemini-4-neon");
      const warm = await r1.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(warm.map((m) => m.id)).not.toContain("gemini-4-neon");
      expect(existsSync(counterFile)).toBe(false);
    } finally {
      r1.cleanup();
    }

    makeFakeModelsExe(dir, AGY_165_MODELS, counterFile);
    const bumped = new Date(oldMtimeMs + 5_000);
    utimesSync(exe, bumped, bumped);
    const newMtimeMs = statSync(exe).mtimeMs;
    expect(newMtimeMs).not.toBe(oldMtimeMs);

    const r2 = registerWithAgentDir(agentDir);
    try {
      expect(r2.registered.config.models?.map((m) => m.id)).toContain("gemini-4-neon");
      expect(r2.registered.config.models?.map((m) => m.id)).toContain("gemini-pro-orchestrator-neon");
      const refreshed = await r2.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      const ids = refreshed.map((m) => m.id);
      expect(ids).toContain("gemini-4-neon");
      expect(ids).toContain("gemini-helium");
      expect(ids).toContain("gemini-pro-orchestrator-neon");
      expect(ids).toContain("gemini-pro-orchestrator");
      expect(readFileSync(counterFile, "utf8")).toBe("1");

      const persisted = JSON.parse(readFileSync(cachePath, "utf8")) as Record<string, unknown>;
      expect(persisted.schemaVersion).toBe(MODEL_CACHE_SCHEMA_VERSION);
      expect(persisted.executable).toBe(exe);
      expect(persisted.executableMtimeMs).toBe(newMtimeMs);
      expect(persisted.authMethod).toBe("oauth-personal");

      const warm2 = await r2.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(warm2.map((m) => m.id)).toContain("gemini-pro-orchestrator-neon");
      expect(readFileSync(counterFile, "utf8")).toBe("1");

      const forced = await r2.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
        force: true,
      });
      expect(forced.map((m) => m.id)).toContain("gemini-4-neon");
      expect(readFileSync(counterFile, "utf8")).toBe("2");
    } finally {
      r2.cleanup();
    }
  });

  test("rejects legacy v0.1.1 models.json and invalidates on authMethod change", async () => {
    const dir = makeDir();
    const agentDir = join(dir, "agent");
    mkdirSync(join(agentDir, "antigravity-acp"), { recursive: true });
    const counterFile = join(dir, "probe-count.txt");
    const exe = makeFakeModelsExe(dir, AGY_165_MODELS, counterFile);
    const cachePath = join(agentDir, "antigravity-acp", "models.json");

    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: {
          enabled: true,
          authMethod: "oauth-personal",
          executablePath: exe,
        },
      }),
    );
    writeFileSync(
      cachePath,
      JSON.stringify({
        fetchedAt: Date.now(),
        entries: [{ id: "gemini-helium-low", label: "Gemini Helium (Low)" }],
      }),
    );

    const r1 = registerWithAgentDir(agentDir);
    try {
      const refreshed = await r1.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(refreshed.map((m) => m.id)).toContain("gemini-pro-orchestrator-neon");
      expect(readFileSync(counterFile, "utf8")).toBe("1");
    } finally {
      r1.cleanup();
    }

    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: {
          enabled: true,
          authMethod: "oauth-business",
          executablePath: exe,
        },
      }),
    );
    const r2 = registerWithAgentDir(agentDir);
    try {
      await r2.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(readFileSync(counterFile, "utf8")).toBe("2");
      const persisted = JSON.parse(readFileSync(cachePath, "utf8")) as Record<string, unknown>;
      expect(persisted.authMethod).toBe("oauth-business");
    } finally {
      r2.cleanup();
    }
  });

  test("probeAgyAuthStatus persists fresh models via onModels and newer probe beats older valid disk cache", async () => {
    const dir = makeDir();
    const agentDir = join(dir, "agent");
    mkdirSync(join(agentDir, "antigravity-acp"), { recursive: true });
    const counterFile = join(dir, "probe-count.txt");
    const exe = makeFakeModelsExe(dir, AGY_165_MODELS, counterFile);
    const mtimeMs = statExecutableMtimeMs(exe)!;
    const cachePath = join(agentDir, "antigravity-acp", "models.json");
    const availPath = join(agentDir, "antigravity-acp", "availability.json");

    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: {
          enabled: true,
          authMethod: "oauth-personal",
          executablePath: exe,
        },
      }),
    );

    const now = Date.now();
    await writeCachedAgyModels(
      cachePath,
      [{ id: "gemini-helium-low", label: "Gemini Helium (Low)" }],
      now - 60_000,
      { executable: exe, executableMtimeMs: mtimeMs, authMethod: "oauth-personal" },
    );

    let callbackEntries = 0;
    const ok = await probeAgyAuthStatus({
      settings: { enabled: true, authMethod: "oauth-personal", executablePath: exe },
      cachePath: availPath,
      now: () => now,
      onModels: (entries) => {
        callbackEntries = entries.length;
      },
    });
    expect(ok).toBe(true);
    expect(callbackEntries).toBe(10);
    expect(readFileSync(counterFile, "utf8")).toBe("1");

    const r = registerWithAgentDir(agentDir);
    try {
      const refreshed = await r.registered.config.refreshModels!({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(refreshed.map((m) => m.id)).toContain("gemini-4-neon");
      expect(refreshed.map((m) => m.id)).toContain("gemini-pro-orchestrator-neon");
      expect(readFileSync(counterFile, "utf8")).toBe("1");
      const persisted = await readCachedAgyModelCatalog(cachePath, now + 1000, {
        expectedMeta: { executable: exe, executableMtimeMs: mtimeMs, authMethod: "oauth-personal" },
      });
      expect(persisted?.entries.some((e) => e.id === "gemini-pro-orchestrator-neon")).toBe(true);
    } finally {
      r.cleanup();
    }
  });

  test("concurrent atomic writes (8-worker helium swarm) never corrupt models.json", async () => {
    const dir = makeDir();
    const cachePath = join(dir, "models.json");
    const meta = {
      executable: "/usr/local/bin/agy",
      executableMtimeMs: 424242,
      authMethod: "oauth-personal" as const,
    };
    const entries = [
      { id: "gemini-4-neon-xhigh", label: "Gemini Neon (XHigh)" },
      { id: "gemini-helium-low", label: "Gemini Helium (Low)" },
      { id: "gemini-pro-orchestrator-neon", label: "Orchestrator (Neon)" },
    ];
    await Promise.all(
      Array.from({ length: 8 }, (_, idx) =>
        writeCachedAgyModels(cachePath, entries, 10_000 + idx, meta),
      ),
    );
    const catalog = await readCachedAgyModelCatalog(cachePath, 10_500, { expectedMeta: meta });
    expect(catalog?.entries).toEqual(entries);
  });
});

describe("Orchestrator (Neon) no-thought-control stability & live session/new catalog sync", () => {
  test("gemini-pro-orchestrator-neon with default reasoning keeps parked tool calls live without turn cancellation and syncs availableModels", async () => {
    const dir = makeDir();
    const agentDir = join(dir, "agent");
    const exe = join(dir, "fake-orch-agy.cjs");
    const cancelLog = join(dir, "cancels.txt");
    writeFileSync(
      exe,
      `#!/usr/bin/env node
const fs = require("node:fs");
const http = require("node:http");
const readline = require("node:readline");
let model = "gemini-4-neon";
let thought = "high";
let mcpUrl = "";
let mcpToken = "";
let promptCount = 0;
let pendingPromptId = null;
const send = (obj) => process.stdout.write(JSON.stringify(obj) + "\\n");
const cfg = () => [
  {
    id: "model",
    currentValue: model,
    options: [
      { value: "gemini-4-neon", name: "Gemini Neon" },
      { value: "gemini-helium", name: "Gemini Helium" },
      { value: "gemini-pro-orchestrator-neon", name: "Orchestrator (Neon)" },
    ],
  },
  ...(model === "gemini-pro-orchestrator-neon"
    ? []
    : [{ id: "thought_level", currentValue: thought, options: [{ value: "low" }, { value: "medium" }, { value: "high" }, { value: "xhigh" }] }]),
];
function postMcp(body) {
  return new Promise((resolve, reject) => {
    const u = new URL(mcpUrl);
    const data = JSON.stringify(body);
    const req = http.request({
      hostname: u.hostname,
      port: u.port,
      path: u.pathname,
      method: "POST",
      headers: {
        authorization: "Bearer " + mcpToken,
        "content-type": "application/json",
        "content-length": Buffer.byteLength(data),
      },
    }, (res) => {
      let buf = "";
      res.on("data", (c) => (buf += c));
      res.on("end", () => resolve(JSON.parse(buf)));
    });
    req.on("error", reject);
    req.write(data);
    req.end();
  });
}
readline.createInterface({ input: process.stdin }).on("line", (line) => {
  const msg = JSON.parse(line);
  if (!msg.method) return;
  const { id, method, params } = msg;
  const reply = (result) => send({ jsonrpc: "2.0", id, result });
  if (method === "initialize") return reply({ protocolVersion: 1, agentCapabilities: {} });
  if (method === "authenticate") return reply({});
  if (method === "session/new") {
    const srv = params.mcpServers?.[0];
    if (srv) {
      mcpUrl = srv.url;
      mcpToken = (srv.headers?.find((h) => h.name.toLowerCase() === "authorization")?.value || "").replace(/^Bearer\\s+/, "");
    }
    return reply({
      sessionId: "conv-orch",
      models: {
        availableModels: [
          { modelId: "gemini-4-neon-xhigh", name: "Gemini Neon (XHigh)" },
          { modelId: "gemini-4-neon-high", name: "Gemini Neon (High)" },
          { modelId: "gemini-helium-low", name: "Gemini Helium (Low)" },
          { modelId: "gemini-helium-high", name: "Gemini Helium (High)" },
          { modelId: "gemini-pro-orchestrator-neon", name: "Orchestrator (Neon)" },
        ],
      },
      configOptions: cfg(),
    });
  }
  if (method === "session/set_config_option") {
    if (params.configId === "model") model = params.value;
    if (params.configId === "thought_level") {
      if (model === "gemini-pro-orchestrator-neon") {
        return send({ jsonrpc: "2.0", id, error: { code: -32602, message: "thought_level unsupported" } });
      }
      thought = params.value;
    }
    return reply({ configOptions: cfg() });
  }
  if (method === "session/cancel") {
    fs.appendFileSync(${JSON.stringify(cancelLog)}, "cancel\\n");
    if (pendingPromptId !== null) {
      send({ jsonrpc: "2.0", id: pendingPromptId, result: { stopReason: "cancelled" } });
      pendingPromptId = null;
    }
    return;
  }
  if (method === "session/close") return reply({});
  if (method === "session/prompt") {
    promptCount += 1;
    if (promptCount === 1) {
      pendingPromptId = id;
      postMcp({
        jsonrpc: "2.0",
        id: 1,
        method: "tools/call",
        params: { name: "spawn_helium", arguments: { count: 4 } },
      }).then((res) => {
        const txt = res?.result?.content?.[0]?.text || "";
        send({
          jsonrpc: "2.0",
          method: "session/update",
          params: {
            sessionId: "conv-orch",
            update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "SWARM:" + model + ":" + txt } },
          },
        });
        if (pendingPromptId !== null) {
          const pid = pendingPromptId;
          pendingPromptId = null;
          send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
        }
      }).catch(() => {});
      return;
    }
    send({
      jsonrpc: "2.0",
      method: "session/update",
      params: {
        sessionId: "conv-orch",
        update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "FOLLOWUP:" + model + ":" + thought } },
      },
    });
    return reply({ stopReason: "end_turn" });
  }
});
`,
    );
    chmodSync(exe, 0o755);

    const syncedCatalogs: number[] = [];
    const streamSimple = createAntigravityStream({
      getCwd: () => dir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "oauth-personal", executablePath: exe }),
      agentDir,
      toolBatchCoalesceMs: 0,
      onCatalog: (entries) => {
        syncedCatalogs.push(entries.length);
      },
    });

    const orchModel: Model<string> = {
      id: "gemini-pro-orchestrator-neon",
      name: "Orchestrator (Neon) via Antigravity",
      api: "antigravity-acp",
      provider: "antigravity-acp",
      baseUrl: "antigravity-acp",
      reasoning: false,
      input: ["text", "image"],
      cost: { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, unknown: true },
      contextWindow: 1_048_576,
      maxTokens: 65_536,
    };
    const tools = [
      {
        name: "spawn_helium",
        description: "Launch helium workers",
        parameters: { type: "object", properties: { count: { type: "number" } } },
      },
    ];
    const collect = async (
      model: Model<string>,
      messages: Message[],
      reasoning: "xhigh" | "low" | undefined,
    ): Promise<AssistantMessage> => {
      const s = streamSimple(model, { messages, tools }, {
        sessionId: "s-orch-parked",
        streamKind: "main",
        reasoning,
      } as never);
      let finalMsg: AssistantMessage | undefined;
      for await (const ev of s as AsyncIterable<{ type: string; message?: AssistantMessage; error?: AssistantMessage }>) {
        if (ev.type === "done") finalMsg = ev.message;
        if (ev.type === "error") finalMsg = ev.error;
      }
      if (!finalMsg) throw new Error("Missing final assistant message");
      return finalMsg;
    };

    const userMsg: Message = { role: "user", content: "launch swarm", timestamp: 1 };
    const turn1 = await collect(orchModel, [userMsg], "xhigh");
    expect(turn1.stopReason).toBe("toolUse");
    const call = turn1.content.find((c) => c.type === "toolCall");
    expect(call?.type).toBe("toolCall");
    expect(syncedCatalogs).toEqual([5]);

    const toolRes: ToolResultMessage = {
      role: "toolResult",
      toolCallId: call!.type === "toolCall" ? call!.id : "",
      toolName: "spawn_helium",
      content: [{ type: "text", text: "4_HELIUMS_OK" }],
      isError: false,
      timestamp: 2,
    };
    const turn2 = await collect(orchModel, [userMsg, turn1, toolRes], "xhigh");
    expect(turn2.stopReason).toBe("stop");
    expect(turn2.content.find((c) => c.type === "text")).toEqual({
      type: "text",
      text: "SWARM:gemini-pro-orchestrator-neon:4_HELIUMS_OK",
    });
    expect(existsSync(cancelLog)).toBe(false);

    const { getSession } = await import("../src/session.ts");
    const live = getSession("s-orch-parked")!;
    expect(sessionNeedsControlReconfiguration(live, "gemini-pro-orchestrator-neon", "xhigh")).toBe(false);
    expect(sessionNeedsControlReconfiguration(live, "gemini-helium", "low")).toBe(true);

    const heliumModel: Model<string> = {
      ...orchModel,
      id: "gemini-helium",
      name: "Gemini Helium via Antigravity",
      reasoning: true,
    };
    const turn3 = await collect(
      heliumModel,
      [userMsg, turn1, toolRes, turn2, { role: "user", content: "now helium", timestamp: 3 }],
      "low",
    );
    expect(turn3.stopReason).toBe("stop");
    expect(turn3.content.find((c) => c.type === "text")).toEqual({
      type: "text",
      text: "FOLLOWUP:gemini-helium:low",
    });
  });
});
