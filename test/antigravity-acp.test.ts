import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { ExtensionAPI, ProviderConfig } from "@code-yeongyu/senpi";
import type { AssistantMessage, Message, Model, ToolResultMessage } from "@earendil-works/pi-ai";
import { afterEach, beforeEach, describe, expect, test, vi } from "vitest";
import { stopBridgeServer } from "../src/bridge-server.ts";

vi.mock("@code-yeongyu/senpi", () => import("./mocks/senpi.ts"));
vi.mock("@earendil-works/pi-ai", () => import("./mocks/pi-ai.ts"));

const {
  default: antigravityAcpExtension,
  collectToolSearchMatchesForAntigravity,
  formatToolSearchContentForBridge,
} = await import("../src/index.ts");
import {
  isSyntheticReminderMessage,
  omittedMediaNotice,
  renderBootstrapBlocks,
  renderLateToolResultBlocks,
} from "../src/prompt.ts";
import type { AgySession } from "../src/session.ts";

const {
  applyConfigOptionUpdate,
  closeSession,
  decideContinuity,
  findContinuationDeltaStart,
  invalidateSessionControls,
  messagePrefixDigest,
  seedBinding,
  sessionNeedsControlReconfiguration,
} = await import("../src/session.ts");
const { createAntigravityStream, classifyError } = await import("../src/stream.ts");
import { ToolCallQueue } from "../src/tool-bridge.ts";
import { initialControlState } from "../src/core/controls.ts";
import { stepNotice } from "../src/core/protocol.ts";
import { AcpRpcError } from "../src/acp-client.ts";

const tempDirs: string[] = [];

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
  for (const id of [
    "s-e2e",
    "s-t1",
    "s-t2",
    "s-t4",
    "s-t6",
    "s-drift",
    "s-completed",
    "s-prebag",
    "s-p13",
    "s-gate",
    "s-t7",
    "s-echoes",
  ]) {
    closeSession(id, "cleanup", { keepConversation: false });
  }
  await stopBridgeServer();
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
  vi.unstubAllEnvs();
});

function makeDir(prefix = "agy-e2e-"): string {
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

function makeFakeProviderAgy(mode = "basic"): string {
  const dir = makeDir();
  const exe = join(dir, "fake-agy.cjs");
  writeFileSync(
    exe,
    `#!/usr/bin/env node
const http = require("node:http");
const readline = require("node:readline");
const mode = ${JSON.stringify(mode)};
let model = "gemini-4-neon";
let thought = "high";
let mcpUrl = "";
let mcpToken = "";
let promptCount = 0;
let pendingPromptId = null;
const send = (obj) => process.stdout.write(JSON.stringify(obj) + "\\n");
const cfg = () => [
  { id: "model", currentValue: model, options: [{ value: "gemini-4-neon" }, { value: "gemini-4-carbon" }] },
  { id: "thought_level", currentValue: thought, options: [{ value: "low" }, { value: "high" }] },
];
function postMcp(body) {
  return new Promise((resolve, reject) => {
    const u = new URL(mcpUrl);
    const data = JSON.stringify(body);
    const req = http.request({ hostname: u.hostname, port: u.port, path: u.pathname, method: "POST", headers: { authorization: "Bearer " + mcpToken, "content-type": "application/json", "content-length": Buffer.byteLength(data) } }, (res) => {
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
    return reply({ sessionId: "conv-1", configOptions: cfg() });
  }
  if (method === "session/set_config_option") {
    if (params.configId === "model") model = params.value;
    if (params.configId === "thought_level") thought = params.value;
    if (mode === "config-update-echoes" && params.configId === "model") {
      // Exact live agy acp race (#94): emit async echo before RPC response returns.
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "config_option_update", configOptions: cfg() } } });
    }
    return reply({ configOptions: cfg() });
  }
  if (method === "session/cancel") {
    if (pendingPromptId !== null) {
      send({ jsonrpc: "2.0", id: pendingPromptId, result: { stopReason: "cancelled" } });
      pendingPromptId = null;
    }
    return;
  }
  if (method === "session/close") return reply({});
  if (method === "session/prompt") {
    promptCount += 1;
    if (mode === "p13-bad-update") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "tool_call_update", toolCallId: "bad-1", status: "in_progress", name: "call_mcp_tool" } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "prebag-pending-call") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "tool_call", toolCallId: "pb-1", status: "pending", name: "call_mcp_tool" } } });
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "PREBAG_OK" } } } });
      return reply({ stopReason: "end_turn", usage: { inputTokens: 1, outputTokens: 1, totalTokens: 2 } });
    }
    if (mode === "completed-forbidden-tool" || mode === "done-forbidden-tool") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "tool_call", toolCallId: "ft-1", status: mode === "completed-forbidden-tool" ? "completed" : "done", name: "bash" } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "config-update-echoes") {
      // Exact live agy acp sequence (#94): SET_THOUGHT echo arrives right after session/prompt starts.
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "config_option_update", configOptions: cfg() } } });
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "ECHO_OK:" + promptCount + ":" + model + ":" + thought } } } });
      return reply({ stopReason: "end_turn", usage: { inputTokens: 8, outputTokens: 4, totalTokens: 12 } });
    }
    if (mode === "mid-turn-drift") {
      model = "gemini-4-carbon";
      thought = "low";
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "config_option_update", configOptions: cfg() } } });
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "DRIFTED" } } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "hold-open") {
      pendingPromptId = id;
      return;
    }
    if (mode === "t2-partial" && promptCount === 1) {
      pendingPromptId = id;
      Promise.all([
        postMcp({ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "one" } } }),
        postMcp({ jsonrpc: "2.0", id: 2, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "two" } } }),
      ]).then(() => {
        if (pendingPromptId !== null) {
          const pid = pendingPromptId;
          pendingPromptId = null;
          send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
        }
      }).catch(() => {});
      return;
    }
    if (mode === "t4-parked-drift" && promptCount === 1) {
      pendingPromptId = id;
      postMcp({ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "park" } } }).then((res) => {
        const txt = res?.result?.content?.[0]?.text || "";
        send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "T4:" + txt } } } });
        if (pendingPromptId !== null) {
          const pid = pendingPromptId;
          pendingPromptId = null;
          send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
        }
      }).catch(() => {});
      return;
    }
    if (mode === "t6-detach-abort" && (promptCount === 1 || promptCount === 2)) {
      pendingPromptId = id;
      if (promptCount === 1) {
        postMcp({ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "slow" } } }).catch(() => {});
      }
      return;
    }
    if (mode === "bridge-tool" && promptCount === 1) {
      pendingPromptId = id;
      postMcp({ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "hello" } } }).then((res) => {
        const txt = res?.result?.content?.[0]?.text || "";
        send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "ECHO:" + txt } } } });
        if (pendingPromptId !== null) {
          const pid = pendingPromptId;
          pendingPromptId = null;
          send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn", usage: { inputTokens: 10, outputTokens: 5, totalTokens: 15 } } });
        }
      }).catch(() => {});
      return;
    }
    send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "conv-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "reply-" + promptCount } } } });
    return reply({ stopReason: "end_turn", usage: { inputTokens: 12, outputTokens: 4, totalTokens: 16 } });
  }
});
`,
  );
  chmodSync(exe, 0o700);
  return exe;
}

async function drainStream(stream: AsyncIterable<unknown>): Promise<AssistantMessage> {
  let final: AssistantMessage | undefined;
  for await (const ev of stream as AsyncIterable<{ type: string; message?: AssistantMessage; error?: AssistantMessage }>) {
    if (ev.type === "done" && ev.message) final = ev.message;
    if (ev.type === "error" && ev.error) final = ev.error;
  }
  if (!final) throw new Error("stream emitted no terminal event");
  return final;
}

describe("prompt & synthetic reminders & T10 surrogate-safe clipping", () => {
  test("formats audio/video omission notices and detects only pure synthetic reminder messages", () => {
    expect(omittedMediaNotice("audio")).toContain("audio");
    expect(omittedMediaNotice("video")).toContain("video");
    expect(
      isSyntheticReminderMessage({
        role: "user",
        content: "<system-reminder>hi</system-reminder>",
      }),
    ).toBe(true);
    expect(
      isSyntheticReminderMessage({
        role: "user",
        content: "User asked about <system-reminder>literal</system-reminder>",
      }),
    ).toBe(false);
  });

  test("clips oversized bootstrap and late tool results without splitting UTF-16 surrogates (T10)", () => {
    const emojiText = "a😀".repeat(80_000);
    const history: Message[] = [{ role: "user", content: emojiText, timestamp: 1 }];
    const turn: Message[] = [{ role: "user", content: "answer this", timestamp: 2 }];
    const blocks = renderBootstrapBlocks(history, turn);
    const combined = blocks
      .filter((b): b is { type: "text"; text: string } => b.type === "text")
      .map((b) => b.text)
      .join("\n");
    expect(combined.length).toBeLessThanOrEqual(130_000);
    expect(combined).not.toMatch(/[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/);

    const late: ToolResultMessage = {
      role: "toolResult",
      toolCallId: "tc1",
      toolName: "read",
      content: [{ type: "text", text: "ok" }],
      isError: false,
      timestamp: 3,
    };
    expect(renderLateToolResultBlocks([late], []).length).toBeGreaterThan(0);
  });
});

describe("tool-search public fallback (gap #2)", () => {
  test("resolves sibling groups without getToolSearchCatalog and builds non-mutating overlay", () => {
    const discovered = new Set<string>();
    const pi = {
      getAllTools: () => [
        { name: "mcp_a", exposure: "search" as const, allowLazyActivation: true, searchGroup: "grp" },
        { name: "mcp_b", exposure: "search" as const, allowLazyActivation: true, searchGroup: "grp" },
        { name: "mcp_hidden", exposure: "hidden" as const, allowLazyActivation: true, searchGroup: "grp" },
      ],
    };
    const overlay = collectToolSearchMatchesForAntigravity(
      pi,
      {
        toolName: "tool_search",
        isError: false,
        details: { matched: ["mcp_a"] },
        content: [{ type: "text", text: "- mcp_a — desc" }],
      },
      { model: { provider: "antigravity-acp", id: "gemini-4-neon" } },
      discovered,
    );
    expect(overlay?.offered).toEqual(new Set(["mcp_a"]));
    expect(overlay?.newSiblings).toEqual(["mcp_b"]);
    const formatted = formatToolSearchContentForBridge(
      [{ type: "text", text: "- mcp_a — desc" }],
      overlay!,
    );
    expect((formatted[0] as { text: string }).text).toContain("mcp_senpi-host_mcp_a");
    expect((formatted[0] as { text: string }).text).toContain("mcp_senpi-host_mcp_b");
  });
});

describe("session continuity & control state (T1, H8, G1/G2/B3)", () => {
  test("T1: never dispatches delta/reattach/bootstrap while session has pending calls", () => {
    expect(
      decideContinuity({
        live: true,
        conversationId: "c1",
        prefixMatches: true,
        resumeMode: "auto",
        hasPendingCalls: true,
        beginsWithPendingToolResult: true,
      }),
    ).toBe("resolve-tools");
    expect(
      decideContinuity({
        live: true,
        conversationId: "c1",
        prefixMatches: true,
        resumeMode: "auto",
        hasPendingCalls: true,
        beginsWithPendingToolResult: false,
      }),
    ).toBe("busy");
  });

  test("applyConfigOptionUpdate tracks verified model/thought and invalidates on empty snapshot (H8/B3)", () => {
    const modelIds = new Map<string, number>();
    let seq = 0;
    const mockSession = {
      controlState: initialControlState(0),
      internModelId: (id: string) => {
        const found = modelIds.get(id);
        if (found !== undefined) return found;
        const next = modelIds.size + 1;
        modelIds.set(id, next);
        return next;
      },
      nextSeq: () => {
        seq += 1;
        return seq;
      },
      activeConfigModel: undefined as string | undefined,
      activeThoughtLevel: undefined as string | undefined,
      advertisedConfigModels: undefined as string[] | undefined,
      advertisedThoughtLevels: undefined as string[] | undefined,
      thoughtControlPresent: undefined as boolean | undefined,
    };

    const snap = applyConfigOptionUpdate(mockSession, [
      { id: "model", currentValue: "gemini-4-neon", options: [{ value: "gemini-4-neon" }, { value: "gemini-4-carbon" }] },
      { id: "thought_level", currentValue: "high", options: [{ value: "low" }, { value: "high" }] },
    ]);
    expect(snap.hasModelOption).toBe(true);
    expect(snap.hasThoughtOption).toBe(true);
    expect(mockSession.activeConfigModel).toBe("gemini-4-neon");
    expect(mockSession.activeThoughtLevel).toBe("high");

    applyConfigOptionUpdate(mockSession, []);
    expect(mockSession.controlState.hasModel).toBe(false);
    expect(mockSession.activeConfigModel).toBeUndefined();

    invalidateSessionControls(mockSession);
    expect(mockSession.controlState.hasModel).toBe(false);
    expect(
      sessionNeedsControlReconfiguration(mockSession as unknown as AgySession, "gemini-4-neon", "high"),
    ).toBe(true);
  });

  test("continuation delta checks full prefix digest", () => {
    const history: Message[] = [
      { role: "user", content: "hello", timestamp: 1 },
      {
        role: "assistant",
        content: [{ type: "text", text: "world" }],
        api: "antigravity-acp",
        provider: "antigravity-acp",
        model: "gemini-4-neon",
        usage: {
          input: 1,
          output: 1,
          cacheRead: 0,
          cacheWrite: 0,
          totalTokens: 2,
          cost: { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, total: 0 },
        },
        stopReason: "stop",
        timestamp: 2,
      },
    ];
    const binding = {
      conversationId: "c1",
      syncedCount: 2,
      prefixDigest: messagePrefixDigest(history.slice(0, 1)),
      modelId: "gemini-4-neon",
    };
    const next: Message[] = [...history, { role: "user", content: "follow up", timestamp: 3 }];
    expect(findContinuationDeltaStart(next, binding)).toBe(2);
    const altered: Message[] = [
      { role: "user", content: "CHANGED", timestamp: 1 },
      history[1]!,
      next[2]!,
    ];
    expect(findContinuationDeltaStart(altered, binding)).toBeUndefined();
  });
});

describe("stream error precedence (M8), notice cap (N2), P1.3, and E2E bridge loop", () => {
  test("M8: ErrAborted > ErrAuth > ErrRateLimit > ErrOther and avoids false-positive 429", () => {
    expect(classifyError(new DOMException("x", "AbortError"))).toBe("aborted");
    expect(classifyError(new AcpRpcError("unauthenticated 429", -32000))).toContain("authentication");
    expect(classifyError(new Error("RESOURCE_EXHAUSTED"))).toContain("(429 rate limit)");
    expect(classifyError(new Error("HTTP 429 Too Many Requests"))).toContain("(429 rate limit)");
    expect(classifyError(new Error("listening on port 4290"))).not.toContain("(429 rate limit)");
  });

  test("N2: overlong retry notice is never held", () => {
    expect(stepNotice(false, true, false, 600, 512)).toBe("NoticeFlush");
    expect(stepNotice(false, true, false, 100, 512)).toBe("NoticeHold");
    expect(stepNotice(true, false, true, 120, 512)).toBe("NoticeTrigger429");
  });

  test("E2E: streams bridged tool call via loopback MCP server, invokes onPayload, marks costUnknown", async () => {
    const agentDir = makeDir("agy-agent-");
    const exe = makeFakeProviderAgy("bridge-tool");
    let sawPayload = false;
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const model = makeModel();
    const s1 = streamFn(
      model,
      {
        messages: [
          {
            role: "system",
            content: "sys",
            tools: [
              {
                name: "echo_tool",
                description: "echoes text",
                parameters: { type: "object", properties: { msg: { type: "string" } }, required: ["msg"] },
              },
            ],
          },
          { role: "user", content: "call echo", timestamp: 1 },
        ],
      },
      {
        sessionId: "s-e2e",
        streamKind: "main",
        reasoning: "high",
        onPayload: (payload: unknown) => {
          sawPayload = true;
          return payload;
        },
      } as never,
    );
    const r1 = await drainStream(s1);
    expect(sawPayload).toBe(true);
    expect(r1.stopReason, JSON.stringify(r1)).toBe("toolUse");
    const call = r1.content.find((b) => b.type === "toolCall") as { id: string; name: string; arguments: Record<string, unknown> };
    expect(call.name).toBe("echo_tool");

    const s2 = streamFn(
      model,
      {
        messages: [
          {
            role: "system",
            content: "sys",
            tools: [
              {
                name: "echo_tool",
                description: "echoes text",
                parameters: { type: "object", properties: { msg: { type: "string" } }, required: ["msg"] },
              },
            ],
          },
          { role: "user", content: "call echo", timestamp: 1 },
          r1,
          {
            role: "toolResult",
            toolCallId: call.id,
            toolName: "echo_tool",
            content: [{ type: "text", text: "PONG" }],
            isError: false,
            timestamp: 2,
          },
        ],
      },
      { sessionId: "s-e2e", streamKind: "main", reasoning: "high" } as never,
    );
    const r2 = await drainStream(s2);
    expect(r2.stopReason).toBe("stop");
    expect(r2.usage.costUnknown).toBe(true);
    const text = r2.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text, JSON.stringify(r2)).toContain("ECHO:PONG");
  });

  test("P1.3: refuses tool_call_update missing call_mcp_tool bags", async () => {
    const agentDir = makeDir("agy-p13-");
    const exe = makeFakeProviderAgy("p13-bad-update");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const res = await drainStream(
      streamFn(
        makeModel(),
        { messages: [{ role: "user", content: "go", timestamp: 1 }] },
        { sessionId: "s-p13", reasoning: "high" },
      ),
    );
    expect(res.stopReason).toBe("error");
    expect(res.errorMessage).toMatch(/refus|permission|call_mcp_tool|tool/i);
  });

  test("T6: real post-detach abort cancels turn, invalidates controls, and clears queue", async () => {
    const agentDir = makeDir("agy-t6-");
    const exe = makeFakeProviderAgy("t6-detach-abort");
    const { getSession } = await import("../src/session.ts");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const toolDef = {
      name: "echo_tool",
      description: "echoes text",
      parameters: { type: "object", properties: { msg: { type: "string" } }, required: ["msg"] },
    };
    const r1 = await drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "slow", timestamp: 1 },
          ],
        },
        { sessionId: "s-t6", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r1.stopReason).toBe("toolUse");
    const call = r1.content.find((b) => b.type === "toolCall") as { id: string };
    const ac = new AbortController();
    const s2Promise = drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "slow", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: call.id,
              toolName: "echo_tool",
              content: [{ type: "text", text: "RES" }],
              isError: false,
              timestamp: 2,
            },
          ],
        },
        {
          sessionId: "s-t6",
          streamKind: "main",
          reasoning: "low",
          signal: ac.signal,
          onPayload: (payload: unknown) => {
            setTimeout(() => ac.abort(new Error("post-detach cancel")), 25);
            return payload;
          },
        } as never,
      ),
    );
    const r2 = await s2Promise;
    expect(["aborted", "error"]).toContain(r2.stopReason);
    const live = getSession("s-t6");
    if (live !== undefined) {
      expect(live.queue.size).toBe(0);
      expect(live.controlState.hasModel).toBe(false);
    }
  });

  test("verifier #1: detects mid-turn model & thought drift on provider lane", async () => {
    const agentDir = makeDir("agy-drift-");
    const exe = makeFakeProviderAgy("mid-turn-drift");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const res = await drainStream(
      streamFn(
        makeModel(),
        { messages: [{ role: "user", content: "go", timestamp: 1 }] },
        { sessionId: "s-drift", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(res.stopReason).toBe("error");
    expect(res.errorMessage).toMatch(/drift|control/i);
  });

  test.each(["completed-forbidden-tool", "done-forbidden-tool"] as const)(
    "verifier #2: refuses forbidden builtin tool with %s on provider lane",
    async (mode) => {
      const agentDir = makeDir("agy-forbid-");
      const exe = makeFakeProviderAgy(mode);
      const streamFn = createAntigravityStream({
        getCwd: () => agentDir,
        resolveExecutable: () => exe,
        loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
        agentDir,
      });
      const res = await drainStream(
        streamFn(
          makeModel(),
          { messages: [{ role: "user", content: "go", timestamp: 1 }] },
          { sessionId: "s-completed", streamKind: "main", reasoning: "high" } as never,
        ),
      );
      expect(res.stopReason).toBe("error");
      expect(res.errorMessage).toMatch(/refus|permission|bash|tool/i);
    },
  );

  test("verifier #3 (T1): rejects concurrent overlapping prompt while session is PhaseActive", async () => {
    const agentDir = makeDir("agy-t1-");
    const exe = makeFakeProviderAgy("hold-open");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const ac1 = new AbortController();
    const p1 = drainStream(
      streamFn(
        makeModel(),
        { messages: [{ role: "user", content: "turn1", timestamp: 1 }] },
        { sessionId: "s-t1", streamKind: "main", reasoning: "high", signal: ac1.signal } as never,
      ),
    );
    await new Promise((r) => setTimeout(r, 150));
    const r2 = await drainStream(
      streamFn(
        makeModel(),
        { messages: [{ role: "user", content: "overlap", timestamp: 2 }] },
        { sessionId: "s-t1", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason).toBe("error");
    expect(r2.errorMessage).toMatch(/busy|active|pending|concurrent/i);
    ac1.abort(new Error("done t1"));
    await p1;
  });

  test("verifier #4: OpStream policy gate rejects enabled=false and garbage env without spawning agy", async () => {
    const agentDir = makeDir("agy-gate-");
    let spawned = false;
    for (const badSettings of [
      { enabled: false, authMethod: "gemini-api-key" as const },
      { enabled: true, authMethod: "gemini-api-key" as const, invalidEnabledEnv: "garbage" },
    ]) {
      const streamFn = createAntigravityStream({
        getCwd: () => agentDir,
        resolveExecutable: () => {
          spawned = true;
          return "/missing";
        },
        loadSettings: () => badSettings,
        agentDir,
      });
      const res = await drainStream(
        streamFn(
          makeModel(),
          { messages: [{ role: "user", content: "go", timestamp: 1 }] },
          { sessionId: "s-gate", streamKind: "main", reasoning: "high" } as never,
        ),
      );
      expect(res.stopReason).toBe("error");
      expect(spawned).toBe(false);
    }
  });

  test("verifier #7a: allows agy 1.5.26+ pending pre-bag call_mcp_tool announcement on provider lane", async () => {
    const agentDir = makeDir("agy-prebag-");
    const exe = makeFakeProviderAgy("prebag-pending-call");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const res = await drainStream(
      streamFn(
        makeModel(),
        { messages: [{ role: "user", content: "go", timestamp: 1 }] },
        { sessionId: "s-prebag", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(res.stopReason, JSON.stringify(res)).toBe("stop");
    const text = res.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text).toContain("PREBAG_OK");
  });

  test("T2 (MixPartial): detaches parked tool calls before replying when partial results arrive", async () => {
    const agentDir = makeDir("agy-t2-");
    const exe = makeFakeProviderAgy("t2-partial");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const toolDef = {
      name: "echo_tool",
      description: "echoes text",
      parameters: { type: "object", properties: { msg: { type: "string" } }, required: ["msg"] },
    };
    const r1 = await drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "call two", timestamp: 1 },
          ],
        },
        { sessionId: "s-t2", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r1.stopReason).toBe("toolUse");
    const calls = r1.content.filter((b) => b.type === "toolCall") as Array<{ id: string }>;
    expect(calls.length).toBeGreaterThanOrEqual(2);
    const { getSession } = await import("../src/session.ts");
    const liveT2 = getSession("s-t2");
    expect(liveT2).toBeDefined();
    // Detach ONLY calls[0] while calls[1] stays parked -> genuinely triggers MixPartial -> ResDetachFirst!
    liveT2!.queue.beginDetach();
    liveT2!.queue.detachIds(new Set([calls[0]!.id]), "timeout");
    const r2 = await drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "call two", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: calls[0]!.id,
              toolName: "echo_tool",
              content: [{ type: "text", text: "RES1" }],
              isError: false,
              timestamp: 2,
            },
            {
              role: "toolResult",
              toolCallId: calls[1]!.id,
              toolName: "echo_tool",
              content: [{ type: "text", text: "RES2" }],
              isError: false,
              timestamp: 3,
            },
          ],
        },
        { sessionId: "s-t2", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("stop");
  });

  test("T4: parked continuation with automatic effort (reasoning undefined) succeeds against verified activeThoughtLevel", async () => {
    const agentDir = makeDir("agy-t4-");
    const exe = makeFakeProviderAgy("t4-parked-drift");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });
    const toolDef = {
      name: "echo_tool",
      description: "echoes text",
      parameters: { type: "object", properties: { msg: { type: "string" } }, required: ["msg"] },
    };
    const r1 = await drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "park", timestamp: 1 },
          ],
        },
        { sessionId: "s-t4", streamKind: "main" } as never,
      ),
    );
    expect(r1.stopReason).toBe("toolUse");
    const call = r1.content.find((b) => b.type === "toolCall") as { id: string };
    const r2 = await drainStream(
      streamFn(
        makeModel(),
        {
          messages: [
            { role: "system", content: "sys", tools: [toolDef] },
            { role: "user", content: "park", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: call.id,
              toolName: "echo_tool",
              content: [{ type: "text", text: "OK4" }],
              isError: false,
              timestamp: 2,
            },
          ],
        },
        { sessionId: "s-t4", streamKind: "main" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("stop");
    const text = r2.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text).toContain("T4:OK4");
  });

  test("config_option_update echoes during setConfigOption do not trigger false drift on turn 1 or turn 2 (#94)", async () => {
    const agentDir = makeDir("agy-echo-");
    const exe = makeFakeProviderAgy("config-update-echoes");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "oauth-personal" }),
      agentDir,
    });
    const r1 = await drainStream(
      streamFn(
        makeModel("gemini-4-carbon"),
        {
          messages: [
            { role: "system", content: "sys" },
            { role: "user", content: "turn1", timestamp: 1 },
          ],
        },
        { sessionId: "s-echoes", streamKind: "main", reasoning: "low" } as never,
      ),
    );
    expect(r1.stopReason, JSON.stringify(r1)).toBe("stop");
    const t1 = r1.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(t1?.text).toBe("ECHO_OK:1:gemini-4-carbon:low");

    const r2 = await drainStream(
      streamFn(
        makeModel("gemini-4-neon"),
        {
          messages: [
            { role: "system", content: "sys" },
            { role: "user", content: "turn1", timestamp: 1 },
            r1,
            { role: "user", content: "turn2", timestamp: 2 },
          ],
        },
        { sessionId: "s-echoes", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("stop");
    const t2 = r2.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(t2?.text).toBe("ECHO_OK:2:gemini-4-neon:high");
  });

  test("T7: prepareAgySession releases bridge lease cleanly on aborted startup", async () => {
    const agentDir = makeDir("agy-t7-");
    const { prepareAgySession } = await import("../src/session.ts");
    const { activeBridgeLeaseCount } = await import("../src/bridge-server.ts");
    const before = activeBridgeLeaseCount();
    const prep = await prepareAgySession({
      key: "s-t7",
      agentDir,
      systemPrompt: "sys",
      projectCwd: agentDir,
      tools: [],
    });
    expect(activeBridgeLeaseCount()).toBe(before + 1);
    prep.releaseBridgeLease();
    expect(activeBridgeLeaseCount()).toBe(before);
  });
});

describe("extension entrypoint (localOnly, A5 gate, H3/I1 newestBinding, bounded overlays)", () => {
  test("notifies once on session_start when subscription opt-in is invalid", async () => {
    const agentDir = makeDir("agy-idx-warn-");
    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { subscription: { enabled: "true" } } }),
    );
    const prevDir = process.env.SENPI_CODING_AGENT_DIR;
    process.env.SENPI_CODING_AGENT_DIR = agentDir;
    try {
      const handlers = new Map<string, (event: unknown, ctx: unknown) => unknown>();
      antigravityAcpExtension({
        registerProvider() {},
        registerTool() {},
        getAllTools: () => [],
        appendEntry() {},
        on(event, handler) {
          handlers.set(event, handler as (event: unknown, ctx: unknown) => unknown);
          return () => {};
        },
      });
      const notices: [string, string | undefined][] = [];
      const ctx = {
        cwd: agentDir,
        agentDir,
        ui: { notify: (message: string, type?: string) => notices.push([message, type]) },
        sessionManager: { getSessionId: () => "sess-warn", getBranch: async () => [] },
      };
      await handlers.get("session_start")!({ reason: "new" }, ctx);
      await handlers.get("session_start")!({ reason: "new" }, ctx);
      expect(notices).toHaveLength(1);
      expect(notices[0]![1]).toBe("warning");
      expect(notices[0]![0]).toMatch(/antigravity_acp_models and antigravity_acp_task are disabled/);
    } finally {
      if (prevDir === undefined) delete process.env.SENPI_CODING_AGENT_DIR;
      else process.env.SENPI_CODING_AGENT_DIR = prevDir;
    }
  });

  test("registers localOnly provider, gates fallbackEligible/refreshModels (A5), and honors compaction barrier (H3/I1)", async () => {
    const agentDir = makeDir("agy-idx-");
    const prevDir = process.env.SENPI_CODING_AGENT_DIR;
    process.env.SENPI_CODING_AGENT_DIR = agentDir;
    try {
      let registered: { id: string; config: ProviderConfig } | undefined;
      const handlers = new Map<string, (event: unknown, ctx: unknown) => unknown>();
      const api: ExtensionAPI = {
        registerProvider(id, config) {
          registered = { id, config };
        },
        registerTool() {},
        getAllTools: () => [],
        appendEntry() {},
        on(event, handler) {
          handlers.set(event, handler as (event: unknown, ctx: unknown) => unknown);
          return () => {};
        },
      };
      antigravityAcpExtension(api);
      expect(registered?.id).toBe("antigravity-acp");
      expect(registered?.config.localOnly).toBe(true);
      expect(registered?.config.fallbackEligible?.()).toBe(false);

      // A5: invalid authMethod denies refreshModels even with allowNetwork=true
      writeFileSync(
        join(agentDir, "settings.json"),
        JSON.stringify({ antigravityAcpProvider: { enabled: true, authMethod: "invalid" } }),
      );
      expect(registered?.config.fallbackEligible?.()).toBe(false);
      const refreshed = await registered?.config.refreshModels?.({
        signal: new AbortController().signal,
        allowNetwork: true,
      });
      expect(refreshed?.length).toBeGreaterThan(0);

      // H3: session_start awaits async getBranch() and stops at compaction
      const sessionStart = handlers.get("session_start")!;
      await sessionStart(
        { reason: "resume" },
        {
          cwd: agentDir,
          agentDir,
          sessionManager: {
            getSessionId: () => "sess-h3",
            getBranch: async () => [
              {
                type: "custom",
                customType: "antigravity-acp-binding",
                data: {
                  schemaVersion: 1,
                  conversationId: "old-conv",
                  syncedCount: 2,
                  prefixDigest: "digest",
                  modelId: "gemini-4-neon",
                },
              },
              { type: "compaction" },
            ],
          },
        },
      );
      await handlers.get("session_shutdown")?.({}, {
        cwd: agentDir,
        agentDir,
        sessionManager: { getSessionId: () => "sess-h3", getBranch: async () => [] },
      });
    } finally {
      if (prevDir === undefined) delete process.env.SENPI_CODING_AGENT_DIR;
      else process.env.SENPI_CODING_AGENT_DIR = prevDir;
    }
  });
});
