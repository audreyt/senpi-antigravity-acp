import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { ExtensionAPI, ProviderConfig, ToolInfo } from "@code-yeongyu/senpi";
import type { AssistantMessage, Model } from "@earendil-works/pi-ai";
import { afterEach, beforeEach, describe, expect, test, vi } from "vitest";
import { stopBridgeServer } from "../src/bridge-server.ts";

vi.mock("@code-yeongyu/senpi", () => import("./mocks/senpi.ts"));
vi.mock("@earendil-works/pi-ai", () => import("./mocks/pi-ai.ts"));

const { default: antigravityAcpExtension } = await import("../src/index.ts");
const { closeSession, getSession } = await import("../src/session.ts");
const {
  decideHostBindingTarget,
  hostAllowsClaim,
  hostSessionClosesOnShutdown,
  lookupHostSessionOwner,
  replayHostHistory,
  replayHostHistoryOn,
  stepHostEvent,
} = await import("../src/core/lifecycle.ts");

const tempDirs: string[] = [];
const testSessionKeys = [
  "sess-alpha",
  "sess-beta",
  "sess-gamma",
  "sess-h-a",
  "sess-h-b",
  "sess-h-c",
];

beforeEach(() => {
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
  for (const id of testSessionKeys) {
    closeSession(id, "cleanup", { keepConversation: false });
  }
  await stopBridgeServer();
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
  vi.unstubAllEnvs();
});

function makeDir(prefix = "agy-multi-"): string {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
}

function makeModel(id = "gemini-4-neon"): Model<string> {
  return {
    id,
    name: `${id} via Antigravity`,
    api: "antigravity-acp",
    provider: "antigravity-acp",
    baseUrl: "antigravity-acp",
    reasoning: true,
    input: ["text", "image"],
    cost: { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, unknown: true },
    contextWindow: 1_048_576,
    maxTokens: 65_536,
  };
}

function makeFakeEchoAgy(): string {
  const dir = makeDir();
  const exe = join(dir, "fake-agy-multi.cjs");
  writeFileSync(
    exe,
    `#!/usr/bin/env node
const readline = require("node:readline");
let convSeq = 0;
let convId = "";
let turnCount = 0;
const send = (obj) => process.stdout.write(JSON.stringify(obj) + "\\n");
const cfg = () => [
  { id: "model", currentValue: "gemini-4-neon", options: [{ value: "gemini-4-neon" }] },
  { id: "thought_level", currentValue: "high", options: [{ value: "high" }] },
];

readline.createInterface({ input: process.stdin }).on("line", (line) => {
  if (!line.trim()) return;
  const msg = JSON.parse(line);
  const { id, method, params } = msg;
  const reply = (result) => send({ jsonrpc: "2.0", id, result });
  if (method === "initialize") return reply({ authMethods: [{ id: "gemini-api-key" }] });
  if (method === "authenticate") return reply({});
  if (method === "session/new") {
    convId = "conv-" + process.pid + "-" + (++convSeq);
    return reply({ sessionId: convId, configOptions: cfg() });
  }
  if (method === "session/resume") {
    convId = params.sessionId;
    return reply({ sessionId: convId, configOptions: cfg() });
  }
  if (method === "session/set_config_option") return reply({ configOptions: cfg() });
  if (method === "session/close") return reply({});
  if (method === "session/prompt") {
    turnCount += 1;
    send({
      jsonrpc: "2.0",
      method: "session/update",
      params: {
        sessionId: convId,
        update: {
          sessionUpdate: "agent_message_chunk",
          content: { type: "text", text: "reply:" + convId + ":turn" + turnCount },
        },
      },
    });
    return reply({ stopReason: "end_turn" });
  }
});
`,
    "utf8",
  );
  chmodSync(exe, 0o755);
  return exe;
}

interface HostSessionHarness {
  readonly sessionId: string;
  readonly entries: Array<{ readonly type: string; readonly data: unknown }>;
  readonly start: () => Promise<void>;
  readonly emitToolSearch: (discoveredToolName: string) => void;
  readonly shutdown: () => Promise<void>;
}

function createMultiSessionHost(agentDir: string, executable: string) {
  writeFileSync(
    join(agentDir, "settings.json"),
    JSON.stringify({
      antigravityAcpProvider: {
        enabled: true,
        authMethod: "gemini-api-key",
        executablePath: executable,
      },
    }),
  );

  let activeProvider: ProviderConfig | undefined;

  const openSession = (sessionId: string, tools: readonly ToolInfo[] = []): HostSessionHarness => {
    const handlers = new Map<string, (event: unknown, ctx: unknown) => unknown>();
    const entries: Array<{ readonly type: string; readonly data: unknown }> = [];
    const api: ExtensionAPI = {
      registerProvider(_id, config) {
        activeProvider = config;
      },
      registerTool() {},
      getAllTools: () => [...tools],
      appendEntry(customType, data) {
        entries.push({ type: customType, data });
      },
      on(event, handler) {
        handlers.set(event, handler as (event: unknown, ctx: unknown) => unknown);
        return () => {};
      },
    };
    antigravityAcpExtension(api);
    const ctx = {
      cwd: agentDir,
      agentDir,
      model: { provider: "antigravity-acp", id: "gemini-4-neon" },
      sessionManager: {
        getSessionId: () => sessionId,
        getBranch: async () => [],
      },
    };
    return {
      sessionId,
      entries,
      start: async () => {
        await handlers.get("session_start")?.({ reason: "new" }, ctx);
      },
      emitToolSearch: (discoveredToolName: string) => {
        handlers.get("tool_result")?.(
          {
            toolName: "tool_search",
            toolCallId: `ts-${sessionId}-${discoveredToolName}`,
            isError: false,
            content: [{ type: "text", text: `Activated: ${discoveredToolName}` }],
            details: { matched: [discoveredToolName] },
          },
          ctx,
        );
      },
      shutdown: async () => {
        await handlers.get("session_shutdown")?.({}, ctx);
      },
    };
  };

  const runTurn = async (
    sessionId: string,
    text: string,
    priorMessages: AssistantMessage[] = [],
  ): Promise<AssistantMessage> => {
    const streamSimple = activeProvider?.streamSimple;
    if (!streamSimple) throw new Error("No provider streamSimple registered");
    const messages = [
      { role: "system" as const, content: "Test system prompt.", tools: [], timestamp: 0 },
      ...priorMessages.flatMap((m, i) => [
        { role: "user" as const, content: `prior-${i}`, timestamp: i * 2 + 1 },
        m,
      ]),
      { role: "user" as const, content: text, timestamp: priorMessages.length * 2 + 1 },
    ];
    const stream = streamSimple(
      makeModel(),
      { messages },
      { sessionId, streamKind: "main" } as Parameters<typeof streamSimple>[2],
    );
    let finalMessage: AssistantMessage | undefined;
    for await (const ev of stream as AsyncIterable<{ type?: string; message?: AssistantMessage; error?: AssistantMessage }>) {
      if (ev.type === "done" && ev.message) finalMessage = ev.message;
      if (ev.type === "error" && ev.error) finalMessage = ev.error;
    }
    if (!finalMessage) throw new Error(`Stream for ${sessionId} ended without terminal message`);
    return finalMessage;
  };

  return { openSession, runTurn };
}

describe("multi-session RPC host isolation", () => {
  test("last-opened session shutdown never closes siblings, steals binding logs, or hides discovered tools", async () => {
    const agentDir = makeDir("agy-host-");
    const exe = makeFakeEchoAgy();
    const prevDir = process.env.SENPI_CODING_AGENT_DIR;
    const prevKey = process.env.GEMINI_API_KEY;
    process.env.SENPI_CODING_AGENT_DIR = agentDir;
    process.env.GEMINI_API_KEY = "test-key";

    const host = createMultiSessionHost(agentDir, exe);
    const alphaTools: ToolInfo[] = [
      {
        name: "edit",
        description: "Edit a file",
        parameters: { type: "object", properties: { path: { type: "string" } } },
        exposure: "search",
        allowLazyActivation: true,
      },
    ];
    const sessA = host.openSession("sess-alpha", alphaTools);
    const sessB = host.openSession("sess-beta", []);

    try {
      await sessA.start();
      await sessB.start();
      sessA.emitToolSearch("edit");

      const [msgA1, msgB1] = await Promise.all([
        host.runTurn("sess-alpha", "hello alpha"),
        host.runTurn("sess-beta", "hello beta"),
      ]);
      expect(msgA1.stopReason).toBe("stop");
      expect(msgB1.stopReason).toBe("stop");

      expect(sessA.entries).toHaveLength(1);
      expect(sessB.entries).toHaveLength(1);
      const convA = (sessA.entries[0]!.data as { conversationId: string }).conversationId;
      const convB = (sessB.entries[0]!.data as { conversationId: string }).conversationId;
      expect(convA).not.toBe(convB);

      const liveA = getSession("sess-alpha");
      expect(liveA).toBeDefined();
      expect(liveA!.tools.map((t) => t.name)).toContain("edit");

      await sessB.shutdown();
      expect(getSession("sess-beta")).toBeUndefined();
      expect(getSession("sess-alpha")).toBeDefined();
      expect(getSession("sess-alpha")!.exited).toBe(false);

      const msgA2 = await host.runTurn("sess-alpha", "follow-up alpha", [msgA1]);
      expect(msgA2.stopReason).toBe("stop");
      expect(sessA.entries).toHaveLength(2);
      expect(sessB.entries).toHaveLength(1);

      await sessA.shutdown();
      expect(getSession("sess-alpha")).toBeUndefined();
    } finally {
      await sessB.shutdown();
      await sessA.shutdown();
      if (prevDir === undefined) delete process.env.SENPI_CODING_AGENT_DIR;
      else process.env.SENPI_CODING_AGENT_DIR = prevDir;
      if (prevKey === undefined) delete process.env.GEMINI_API_KEY;
      else process.env.GEMINI_API_KEY = prevKey;
    }
  });

  test("three-session interleaved history preserves remaining sessions across out-of-order shutdowns", async () => {
    const agentDir = makeDir("agy-host3-");
    const exe = makeFakeEchoAgy();
    const prevDir = process.env.SENPI_CODING_AGENT_DIR;
    const prevKey = process.env.GEMINI_API_KEY;
    process.env.SENPI_CODING_AGENT_DIR = agentDir;
    process.env.GEMINI_API_KEY = "test-key";

    const host = createMultiSessionHost(agentDir, exe);
    const sessA = host.openSession("sess-h-a");
    const sessB = host.openSession("sess-h-b");
    const sessC = host.openSession("sess-h-c");

    try {
      await sessA.start();
      await sessB.start();
      await sessC.start();

      const [a1, b1, c1] = await Promise.all([
        host.runTurn("sess-h-a", "a1"),
        host.runTurn("sess-h-b", "b1"),
        host.runTurn("sess-h-c", "c1"),
      ]);
      expect([a1.stopReason, b1.stopReason, c1.stopReason]).toEqual(["stop", "stop", "stop"]);
      expect(sessA.entries).toHaveLength(1);
      expect(sessB.entries).toHaveLength(1);
      expect(sessC.entries).toHaveLength(1);

      await sessC.shutdown();
      expect(getSession("sess-h-c")).toBeUndefined();
      expect(getSession("sess-h-a")?.exited).toBe(false);
      expect(getSession("sess-h-b")?.exited).toBe(false);

      await sessB.shutdown();
      expect(getSession("sess-h-b")).toBeUndefined();
      expect(getSession("sess-h-a")?.exited).toBe(false);

      const a2 = await host.runTurn("sess-h-a", "a2", [a1]);
      expect(a2.stopReason).toBe("stop");
      expect(sessA.entries).toHaveLength(2);
      expect(sessB.entries).toHaveLength(1);
      expect(sessC.entries).toHaveLength(1);

      await sessA.shutdown();
      expect(getSession("sess-h-a")).toBeUndefined();
    } finally {
      await sessC.shutdown();
      await sessB.shutdown();
      await sessA.shutdown();
      if (prevDir === undefined) delete process.env.SENPI_CODING_AGENT_DIR;
      else process.env.SENPI_CODING_AGENT_DIR = prevDir;
      if (prevKey === undefined) delete process.env.GEMINI_API_KEY;
      else process.env.GEMINI_API_KEY = prevKey;
    }
  });

  test("Bend lifecycle host adapter enforces ownership, non-hijacking, binding routing, and shutdown isolation over arbitrary histories", () => {
    const eventsOldestFirst = [
      { kind: "HostRegister" as const, session: 10, owner: 1 },
      { kind: "HostRegister" as const, session: 20, owner: 2 },
      { kind: "HostClaim" as const, session: 10, owner: 2 },
      { kind: "HostRegister" as const, session: 30, owner: 3 },
      { kind: "HostClaim" as const, session: 10, owner: 3 },
      { kind: "HostShutdown" as const, owner: 2 },
      { kind: "HostShutdown" as const, owner: 3 },
    ];
    let stepped: Array<{ readonly session: number; readonly owner: number }> = [];
    for (const ev of eventsOldestFirst) {
      stepped = stepHostEvent(stepped, ev);
    }
    const replayed = replayHostHistory([...eventsOldestFirst].reverse());
    expect(stepped).toEqual(replayed);
    expect(lookupHostSessionOwner(replayed, 10)).toBe(1);
    expect(lookupHostSessionOwner(replayed, 20)).toBeUndefined();
    expect(lookupHostSessionOwner(replayed, 30)).toBeUndefined();
    expect(hostAllowsClaim(replayed, 10, 2)).toBe("ClaimDeny");
    expect(hostAllowsClaim(replayed, 10, 1)).toBe("ClaimAllow");
    expect(hostSessionClosesOnShutdown(replayed, 2, 10)).toBe("KeepSession");
    expect(hostSessionClosesOnShutdown(replayed, 1, 10)).toBe("CloseSession");
    expect(decideHostBindingTarget(replayed, 10, 99)).toEqual({ kind: "BindToOwner", owner: 1 });
    expect(decideHostBindingTarget(replayed, 999, 2)).toEqual({ kind: "BindDrop" });
    expect(decideHostBindingTarget([], 999, 2)).toEqual({ kind: "BindToOwner", owner: 2 });

    const base = stepHostEvent([], { kind: "HostRegister", session: 42, owner: 7 });
    const suffixNewestFirst = [
      { kind: "HostShutdown" as const, owner: 9 },
      { kind: "HostClaim" as const, session: 42, owner: 9 },
      { kind: "HostRegister" as const, session: 43, owner: 9 },
    ];
    const afterSuffix = replayHostHistoryOn(suffixNewestFirst, base);
    expect(lookupHostSessionOwner(afterSuffix, 42)).toBe(7);
    expect(hostSessionClosesOnShutdown(afterSuffix, 9, 42)).toBe("KeepSession");
    expect(decideHostBindingTarget(afterSuffix, 42, 9)).toEqual({ kind: "BindToOwner", owner: 7 });
  });
});
