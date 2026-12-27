import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { AssistantMessage, Model } from "@earendil-works/pi-ai";
import { afterEach, beforeEach, describe, expect, test, vi } from "vitest";
import { stopBridgeServer } from "../src/bridge-server.ts";

vi.mock("@code-yeongyu/senpi", () => import("./mocks/senpi.ts"));
vi.mock("@earendil-works/pi-ai", () => import("./mocks/pi-ai.ts"));

const {
  canDispatchSessionPrompt,
  cancelTurn,
  closeSession,
  getSession,
} = await import("../src/session.ts");
const { stepTurnPhase } = await import("../src/core/lifecycle.ts");
const { createAntigravityStream } = await import("../src/stream.ts");

const tempDirs: string[] = [];
const sessionIds = ["s-refresh-edit", "s-no-refresh-edit", "s-cancel-turn", "s-direct-cancel"];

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
  for (const id of sessionIds) {
    closeSession(id, "cleanup", { keepConversation: false });
  }
  await stopBridgeServer();
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
  vi.unstubAllEnvs();
});

function makeDir(prefix = "agy-turnactive-"): string {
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

function makePermissionFakeAgy(mode: "refresh-edit" | "no-refresh-edit" | "cancel-turn"): string {
  const dir = makeDir();
  const exe = join(dir, "fake-agy-perm.cjs");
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
let resumeCount = 0;
let pendingPromptId = null;
let nextServerReqId = 500;
const serverWaiters = new Map();

const send = (obj) => process.stdout.write(JSON.stringify(obj) + "\\n");
const cfg = () => [
  { id: "model", currentValue: model, options: [{ value: "gemini-4-neon" }] },
  { id: "thought_level", currentValue: thought, options: [{ value: "high" }] },
];

function sendServerRequest(method, params) {
  const id = nextServerReqId++;
  return new Promise((resolve, reject) => {
    serverWaiters.set(id, { resolve, reject });
    send({ jsonrpc: "2.0", id, method, params });
  });
}

function postMcp(body) {
  return new Promise((resolve, reject) => {
    const u = new URL(mcpUrl);
    const data = JSON.stringify(body);
    const req = http.request(
      {
        hostname: u.hostname,
        port: u.port,
        path: u.pathname,
        method: "POST",
        headers: {
          authorization: "Bearer " + mcpToken,
          "content-type": "application/json",
          "content-length": Buffer.byteLength(data),
        },
      },
      (res) => {
        let buf = "";
        res.on("data", (c) => (buf += c));
        res.on("end", () => resolve(JSON.parse(buf)));
      },
    );
    req.on("error", reject);
    req.write(data);
    req.end();
  });
}

function updateMcp(params) {
  const srv = params?.mcpServers?.[0];
  if (srv) {
    mcpUrl = srv.url;
    mcpToken = (
      srv.headers?.find((h) => h.name.toLowerCase() === "authorization")?.value || ""
    ).replace(/^Bearer\\s+/, "");
  }
}

readline.createInterface({ input: process.stdin }).on("line", (line) => {
  if (!line.trim()) return;
  const msg = JSON.parse(line);
  if (!msg.method && msg.id !== undefined) {
    const waiter = serverWaiters.get(msg.id);
    if (waiter) {
      serverWaiters.delete(msg.id);
      if (msg.error) waiter.reject(new Error(msg.error.message || "rpc error"));
      else waiter.resolve(msg.result);
    }
    return;
  }
  const { id, method, params } = msg;
  const reply = (result) => send({ jsonrpc: "2.0", id, result });
  const fail = (code, message) => send({ jsonrpc: "2.0", id, error: { code, message } });

  if (method === "initialize") return reply({ protocolVersion: 1, agentCapabilities: {} });
  if (method === "authenticate") return reply({});
  if (method === "session/new") {
    updateMcp(params);
    return reply({ sessionId: "conv-1", configOptions: cfg() });
  }
  if (method === "session/resume") {
    if (mode === "no-refresh-edit") {
      return fail(-32001, "resume disabled for no-refresh-edit test");
    }
    resumeCount += 1;
    updateMcp(params);
    return reply({ sessionId: params.sessionId || "conv-1", configOptions: cfg() });
  }
  if (method === "session/set_config_option") {
    if (params.configId === "model") model = params.value;
    if (params.configId === "thought_level") thought = params.value;
    return reply({ configOptions: cfg() });
  }
  if (method === "session/cancel") {
    if (pendingPromptId !== null) {
      const pid = pendingPromptId;
      pendingPromptId = null;
      send({ jsonrpc: "2.0", id: pid, result: { stopReason: "cancelled" } });
    }
    return;
  }
  if (method === "session/close") return reply({});
  if (method === "session/prompt") {
    promptCount += 1;
    const promptText = (params.prompt || []).map((b) => b.text || "").join("\\n");

    if (mode === "cancel-turn") {
      if (promptText.includes("start and cancel")) {
        pendingPromptId = id;
        send({
          jsonrpc: "2.0",
          method: "session/update",
          params: {
            sessionId: params.sessionId || "conv-1",
            update: {
              sessionUpdate: "agent_message_chunk",
              content: { type: "text", text: "READY_TO_CANCEL" },
            },
          },
        });
        return;
      }
      send({
        jsonrpc: "2.0",
        method: "session/update",
        params: {
          sessionId: params.sessionId || "conv-1",
          update: {
            sessionUpdate: "agent_message_chunk",
            content: { type: "text", text: "POST_CANCEL_OK:" + promptCount },
          },
        },
      });
      return reply({ stopReason: "end_turn", usage: { inputTokens: 4, outputTokens: 2, totalTokens: 6 } });
    }

    // Step 1 (initial prompt): call tool_search via MCP bridge after permission check.
    if (promptCount === 1 && !promptText.includes("TOOL_SEARCH_FOUND_EDIT")) {
      pendingPromptId = id;
      sendServerRequest("session/request_permission", {
        sessionId: params.sessionId || "conv-1",
        toolCall: {
          toolCallId: "perm-search-1",
          name: "call_mcp_tool",
          rawInput: { ServerName: "senpi-host", ToolName: "tool_search" },
        },
        options: [
          { optionId: "allow-once", kind: "allow_once" },
          { optionId: "reject-once", kind: "reject_once" },
        ],
      })
        .then((perm) => {
          const picked = perm?.outcome?.optionId || perm?.outcome?.outcome || "unknown";
          if (picked !== "allow-once") {
            send({
              jsonrpc: "2.0",
              method: "session/update",
              params: {
                sessionId: params.sessionId || "conv-1",
                update: {
                  sessionUpdate: "agent_message_chunk",
                  content: { type: "text", text: "SEARCH_DENIED:" + picked },
                },
              },
            });
            if (pendingPromptId !== null) {
              const pid = pendingPromptId;
              pendingPromptId = null;
              send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
            }
            return;
          }
          return postMcp({
            jsonrpc: "2.0",
            id: 1,
            method: "tools/call",
            params: { name: "tool_search", arguments: { query: "edit" } },
          });
        })
        .catch(() => {});
      return;
    }

    // Step 2 (follow-up prompt after refresh or fresh spawn): request permission for edit, then call edit via MCP bridge.
    pendingPromptId = id;
    sendServerRequest("session/request_permission", {
      sessionId: params.sessionId || "conv-1",
      toolCall: {
        toolCallId: "perm-edit-1",
        name: "call_mcp_tool",
        rawInput: { ServerName: "senpi-host", ToolName: "edit" },
      },
      options: [
        { optionId: "allow-once", kind: "allow_once" },
        { optionId: "reject-once", kind: "reject_once" },
      ],
    })
      .then((perm) => {
        const picked = perm?.outcome?.optionId || perm?.outcome?.outcome || "unknown";
        if (picked !== "allow-once") {
          send({
            jsonrpc: "2.0",
            method: "session/update",
            params: {
              sessionId: params.sessionId || "conv-1",
              update: {
                sessionUpdate: "agent_message_chunk",
                content: {
                  type: "text",
                  text: "EDIT_PERMISSION_DENIED:" + picked + ":resumes=" + resumeCount,
                },
              },
            },
          });
          if (pendingPromptId !== null) {
            const pid = pendingPromptId;
            pendingPromptId = null;
            send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
          }
          return;
        }
        return postMcp({
          jsonrpc: "2.0",
          id: 2,
          method: "tools/call",
          params: { name: "edit", arguments: { path: "math.js" } },
        }).then((res) => {
          const txt = res?.result?.content?.[0]?.text || "";
          send({
            jsonrpc: "2.0",
            method: "session/update",
            params: {
              sessionId: params.sessionId || "conv-1",
              update: {
                sessionUpdate: "agent_message_chunk",
                content: {
                  type: "text",
                  text: "EDIT_APPROVED:" + picked + ":resumes=" + resumeCount + ":" + txt,
                },
              },
            },
          });
          if (pendingPromptId !== null) {
            const pid = pendingPromptId;
            pendingPromptId = null;
            send({ jsonrpc: "2.0", id: pid, result: { stopReason: "end_turn" } });
          }
        });
      })
      .catch(() => {});
  }
});
`,
  );
  chmodSync(exe, 0o700);
  return exe;
}

async function drainStream(stream: AsyncIterable<unknown>): Promise<AssistantMessage> {
  let final: AssistantMessage | undefined;
  for await (const ev of stream as AsyncIterable<{
    type: string;
    message?: AssistantMessage;
    error?: AssistantMessage;
  }>) {
    if (ev.type === "done" && ev.message) final = ev.message;
    if (ev.type === "error" && ev.error) final = ev.error;
  }
  if (!final) throw new Error("stream emitted no terminal event");
  return final;
}

const TOOL_SEARCH_DEF = {
  name: "tool_search",
  description: "search deferred tools",
  parameters: { type: "object", properties: { query: { type: "string" } }, required: ["query"] },
};

const EDIT_DEF = {
  name: "edit",
  description: "edit a file",
  parameters: { type: "object", properties: { path: { type: "string" } }, required: ["path"] },
};

describe("detached follow-up turnActive lifecycle (refresh, no-refresh, cancel)", () => {
  test("tool_search -> refreshSessionConfig -> edit approves session/request_permission", async () => {
    const agentDir = makeDir("agy-refresh-edit-");
    const exe = makePermissionFakeAgy("refresh-edit");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });

    const r1 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF],
          messages: [{ role: "user", content: "fix math.js", timestamp: 1 }],
        } as never,
        { sessionId: "s-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r1.stopReason, JSON.stringify(r1)).toBe("toolUse");
    const searchCall = r1.content.find((b) => b.type === "toolCall") as {
      id: string;
      name: string;
    };
    expect(searchCall.name).toBe("tool_search");

    const r2 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF, EDIT_DEF],
          messages: [
            { role: "user", content: "fix math.js", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: searchCall.id,
              toolName: "tool_search",
              content: [{ type: "text", text: "TOOL_SEARCH_FOUND_EDIT" }],
              isError: false,
              timestamp: 2,
            },
          ],
        } as never,
        { sessionId: "s-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("toolUse");
    const editCall = r2.content.find((b) => b.type === "toolCall") as { id: string; name: string };
    expect(editCall.name).toBe("edit");

    const r3 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF, EDIT_DEF],
          messages: [
            { role: "user", content: "fix math.js", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: searchCall.id,
              toolName: "tool_search",
              content: [{ type: "text", text: "TOOL_SEARCH_FOUND_EDIT" }],
              isError: false,
              timestamp: 2,
            },
            r2,
            {
              role: "toolResult",
              toolCallId: editCall.id,
              toolName: "edit",
              content: [{ type: "text", text: "EDITED_OK" }],
              isError: false,
              timestamp: 3,
            },
          ],
        } as never,
        { sessionId: "s-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r3.stopReason, JSON.stringify(r3)).toBe("stop");
    const text = r3.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text).toBe("EDIT_APPROVED:allow-once:resumes=1:EDITED_OK");
    expect(getSession("s-refresh-edit")?.turnActive).toBe(false);
  });

  test("detached follow-up without refresh (!refreshed respawn) passes dispatch gate and approves edit", async () => {
    const agentDir = makeDir("agy-norefresh-edit-");
    const exe = makePermissionFakeAgy("no-refresh-edit");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });

    const r1 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF],
          messages: [{ role: "user", content: "fix math.js", timestamp: 1 }],
        } as never,
        { sessionId: "s-no-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r1.stopReason, JSON.stringify(r1)).toBe("toolUse");
    const searchCall = r1.content.find((b) => b.type === "toolCall") as {
      id: string;
      name: string;
    };

    const r2 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF, EDIT_DEF],
          messages: [
            { role: "user", content: "fix math.js", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: searchCall.id,
              toolName: "tool_search",
              content: [{ type: "text", text: "TOOL_SEARCH_FOUND_EDIT" }],
              isError: false,
              timestamp: 2,
            },
          ],
        } as never,
        { sessionId: "s-no-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("toolUse");
    const editCall = r2.content.find((b) => b.type === "toolCall") as { id: string; name: string };
    expect(editCall.name).toBe("edit");

    const r3 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          tools: [TOOL_SEARCH_DEF, EDIT_DEF],
          messages: [
            { role: "user", content: "fix math.js", timestamp: 1 },
            r1,
            {
              role: "toolResult",
              toolCallId: searchCall.id,
              toolName: "tool_search",
              content: [{ type: "text", text: "TOOL_SEARCH_FOUND_EDIT" }],
              isError: false,
              timestamp: 2,
            },
            r2,
            {
              role: "toolResult",
              toolCallId: editCall.id,
              toolName: "edit",
              content: [{ type: "text", text: "EDITED_FRESH" }],
              isError: false,
              timestamp: 3,
            },
          ],
        } as never,
        { sessionId: "s-no-refresh-edit", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r3.stopReason, JSON.stringify(r3)).toBe("stop");
    const text = r3.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text).toBe("EDIT_APPROVED:allow-once:resumes=0:EDITED_FRESH");
    expect(getSession("s-no-refresh-edit")?.turnActive).toBe(false);
  });

  test("cancelled turn clears turnActive to false (both AbortSignal and direct cancelTurn) and allows next turn", async () => {
    const agentDir = makeDir("agy-cancel-turn-");
    const exe = makePermissionFakeAgy("cancel-turn");
    const streamFn = createAntigravityStream({
      getCwd: () => agentDir,
      resolveExecutable: () => exe,
      loadSettings: () => ({ enabled: true, authMethod: "gemini-api-key" }),
      agentDir,
    });

    const ac = new AbortController();
    const s1 = streamFn(
      makeModel(),
      {
        systemPrompt: "sys",
        messages: [{ role: "user", content: "start and cancel", timestamp: 1 }],
      } as never,
      { sessionId: "s-cancel-turn", streamKind: "main", reasoning: "high", signal: ac.signal } as never,
    );

    let r1: AssistantMessage | undefined;
    for await (const ev of s1 as AsyncIterable<{
      type: string;
      delta?: string;
      message?: AssistantMessage;
      error?: AssistantMessage;
    }>) {
      if (ev.type === "text_delta" && ev.delta?.includes("READY_TO_CANCEL")) {
        expect(getSession("s-cancel-turn")?.turnActive).toBe(true);
        ac.abort(new Error("user cancelled"));
      }
      if (ev.type === "done" && ev.message) r1 = ev.message;
      if (ev.type === "error" && ev.error) r1 = ev.error;
    }
    expect(r1?.stopReason).toBe("aborted");

    const live = getSession("s-cancel-turn");
    expect(live).toBeDefined();
    expect(live!.turnActive).toBe(false);
    expect(canDispatchSessionPrompt(live)).toBe(true);

    live!.turnActive = true;
    const cancelled = await cancelTurn(live!);
    expect(cancelled).toBe(true);
    expect(live!.turnActive).toBe(false);
    expect(canDispatchSessionPrompt(live)).toBe(true);

    const r2 = await drainStream(
      streamFn(
        makeModel(),
        {
          systemPrompt: "sys",
          messages: [{ role: "user", content: "after cancel", timestamp: 2 }],
        } as never,
        { sessionId: "s-cancel-turn", streamKind: "main", reasoning: "high" } as never,
      ),
    );
    expect(r2.stopReason, JSON.stringify(r2)).toBe("stop");
    const text = r2.content.find((b) => b.type === "text") as { text: string } | undefined;
    expect(text?.text).toMatch(/^POST_CANCEL_OK:/);
    expect(getSession("s-cancel-turn")?.turnActive).toBe(false);
  });

  test("Bend lifecycle kernel stepTurnPhase enforces dispatch activation and cancel clearing", () => {
    expect(stepTurnPhase("PhaseIdle", "TurnBeginDispatch")).toEqual({
      allowed: true,
      nextPhase: "PhaseActive",
      turnActive: true,
    });
    expect(stepTurnPhase("PhaseDetachedReady", "TurnBeginDispatch")).toEqual({
      allowed: true,
      nextPhase: "PhaseActive",
      turnActive: true,
    });
    expect(stepTurnPhase("PhaseActive", "TurnBeginDispatch")).toEqual({
      allowed: false,
      nextPhase: "PhaseActive",
      turnActive: false,
    });
    expect(stepTurnPhase("PhaseParked", "TurnResumeParked")).toEqual({
      allowed: true,
      nextPhase: "PhaseParked",
      turnActive: true,
    });
    for (const phase of [
      "PhaseIdle",
      "PhaseStarting",
      "PhaseActive",
      "PhaseParked",
      "PhaseDetaching",
      "PhaseDetachedReady",
      "PhaseClosed",
    ] as const) {
      expect(stepTurnPhase(phase, "TurnEndOrCancel").turnActive).toBe(false);
    }
    expect(() => stepTurnPhase("PhaseIdle", "BogusEvent" as never)).toThrow(TypeError);
  });
});
