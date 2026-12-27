import { chmodSync, existsSync, mkdtempSync, readFileSync, rmSync, watch, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { afterEach, beforeEach, describe, expect, test, vi } from "vitest";
import type { ExtensionAPI, ToolDefinition } from "@code-yeongyu/senpi";
import { AcpClient } from "../src/acp-client.ts";
import {
  runSubscriptionSession,
  validateSubscriptionTask,
} from "../src/subscription-session.ts";
import { registerSubscriptionTools } from "../src/subscription-tools.ts";

const roots: string[] = [];
const spawnedHelperPids: number[] = [];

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

afterEach(() => {
  for (const pid of spawnedHelperPids.splice(0)) {
    try {
      process.kill(pid, "SIGKILL");
    } catch {
      // Helper already exited.
    }
  }
  for (const root of roots.splice(0)) rmSync(root, { recursive: true, force: true });
  vi.unstubAllEnvs();
});

function directory(): string {
  const root = mkdtempSync(join(tmpdir(), "agy-sub-deleg-"));
  roots.push(root);
  return root;
}

function makeFakeAgy(mode = "ok"): string {
  const root = directory();
  const path = join(root, "agy.cjs");
  writeFileSync(
    path,
    `#!/usr/bin/env node
const fs = require("node:fs");
const readline = require("node:readline");
const { spawn } = require("node:child_process");
const mode = ${JSON.stringify(mode)};
const cwd = process.cwd();
fs.writeFileSync(${JSON.stringify(join(root, "cwd"))}, cwd);
let model = "eligible";
let thought = "low";
let pending;
const send = (value) => process.stdout.write(JSON.stringify(value) + "\\n");
const config = () => [
  { id: "model", currentValue: model, options: [{value:"eligible",name:"Eligible"}, {value:"orchestrator",name:"Orchestrator"}, {value:"carbon",name:"Carbon"}] },
  ...(mode === "no-thought" || model === "orchestrator" ? [] : [{ id: "thought_level", currentValue: thought, options: [{value:"low"}, {value:"medium"}, {value:"xhigh"}] }]),
];
readline.createInterface({ input: process.stdin }).on("line", (line) => {
  const msg = JSON.parse(line);
  if (!msg.method) {
    if (msg.result?.outcome?.outcome !== "cancelled") process.exit(9);
    send({ jsonrpc: "2.0", id: pending, result: { stopReason: "end_turn" } });
    return;
  }
  const { id, method, params } = msg;
  const reply = (result) => send({ jsonrpc: "2.0", id, result });
  if (method === "authenticate") process.exit(8);
  if (method === "initialize") return reply({ authMethods: [{ id: "oauth-personal" }, { id: "oauth-business" }] });
  if (method === "session/new") {
    if (mode === "early-exit-helper") {
      const helper = spawn(process.execPath, ["-e", "setTimeout(() => {}, 30000)"], { stdio: "ignore" });
      fs.writeFileSync(${JSON.stringify(join(root, "helper.pid"))}, String(helper.pid));
      process.exit(3);
    }
    if (mode === "signed-out") return send({ jsonrpc: "2.0", id, error: { code: -32000, message: "unauthenticated" } });
    const agent = fs.readFileSync(cwd + "/.agents/agents/senpi-host/agent.md", "utf8");
    if (!agent.includes("tools: []") || !agent.includes('commandExecutionPolicy: "off"')) process.exit(7);
    if (mode === "empty-config") {
      return reply({
        sessionId: "sub-1",
        models: { availableModels: [{ modelId: "legacy-tier-high", name: "Legacy" }] },
        configOptions: [],
      });
    }
    return reply({
      sessionId: "sub-1",
      models: { availableModels: [{ modelId: "legacy-tier-high", name: "Legacy" }] },
      configOptions: config(),
    });
  }
  if (method === "session/set_config_option") {
    if (params.configId === "model") model = mode === "model-mismatch" ? "carbon" : params.value;
    if (params.configId === "thought_level") {
      thought = mode === "thought-mismatch" ? "low" : params.value;
      if (mode === "model-drift-at-thought") model = "carbon";
    }
    if (mode === "missing-readback") return reply({ configOptions: [] });
    return reply({ configOptions: config() });
  }
  if (method === "session/prompt") {
    fs.writeFileSync(${JSON.stringify(join(root, "prompted"))}, "yes");
    if (mode === "abort") return;
    if (mode === "partial-then-hang") {
      return send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "partial" } } } });
    }
    if (mode === "leaked-pipe-helper") {
      const helper = spawn(process.execPath, ["-e", "setTimeout(() => {}, 30000)"], { stdio: ["ignore", "inherit", "inherit"], detached: true });
      fs.writeFileSync(${JSON.stringify(join(root, "helper.pid"))}, String(helper.pid));
      helper.unref();
      return;
    }
    if (mode === "permission") {
      pending = id;
      return send({ jsonrpc: "2.0", id: 99, method: "session/request_permission", params: { sessionId: "sub-1", toolCall: { name: "mcp_senpi-host_read" }, options: [{ optionId: "a1", kind: "allow_once" }] } });
    }
    if (mode === "active-tool-call" || mode === "active-tool-update") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: mode === "active-tool-call" ? "tool_call" : "tool_call_update", toolCallId: "t1", status: "in_progress", name: "bash" } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "overflow") {
      const big = "x".repeat(600000);
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: big } } } });
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: big } } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "malformed-turn-config") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "config_option_update", configOptions: [] } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "omitted-turn-config") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "config_option_update" } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "orchestrator-added-thought") {
      send({
        jsonrpc: "2.0",
        method: "session/update",
        params: {
          sessionId: "sub-1",
          update: {
            sessionUpdate: "config_option_update",
            configOptions: [
              { id: "model", currentValue: "orchestrator", options: [{ value: "eligible" }, { value: "orchestrator" }, { value: "carbon" }] },
              { id: "thought_level", currentValue: "high", options: [{ value: "low" }, { value: "high" }] },
            ],
          },
        },
      });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "active-tool-completed" || mode === "active-tool-done") {
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "tool_call", toolCallId: "t-done", status: mode === "active-tool-completed" ? "completed" : "done", name: "bash" } } });
      return reply({ stopReason: "end_turn" });
    }
    if (mode === "turn-drift") {
      thought = "low";
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "config_option_update", configOptions: config() } } });
    }
    if (mode === "omitted-thought-drift") {
      thought = "medium";
      send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "config_option_update", configOptions: config() } } });
    }
    if (mode === "cancelled") {
      return reply({ stopReason: "cancelled" });
    }
    send({ jsonrpc: "2.0", method: "session/update", params: { sessionId: "sub-1", update: { sessionUpdate: "agent_message_chunk", content: { type: "text", text: "finished" } } } });
    return reply({ stopReason: "end_turn" });
  }
});
`,
  );
  chmodSync(path, 0o700);
  return path;
}

describe("subscription delegation tools & runtime validator (zero zod)", () => {
  test("default-off when env is scrubbed and global setting is unset", () => {
    const root = directory();
    const names: string[] = [];
    const host: Pick<ExtensionAPI, "registerTool"> = {
      registerTool(tool) {
        names.push(tool.name);
      },
    };
    registerSubscriptionTools(host, root);
    expect(names).toEqual([]);
  });

  test("registers tools on opt-in and returns structured JSON result", async () => {
    const root = directory();
    const exe = makeFakeAgy("ok");
    writeFileSync(
      join(root, "settings.jsonc"),
      `{ "antigravityAcpProvider": { "executablePath": ${JSON.stringify(exe)}, "subscription": { "enabled": true, }, }, }`,
    );
    const tools = new Map<string, ToolDefinition>();
    registerSubscriptionTools(
      {
        registerTool(tool) {
          tools.set(tool.name, tool);
        },
      },
      root,
    );
    expect([...tools.keys()]).toEqual(["antigravity_acp_models", "antigravity_acp_task"]);
    const res = await tools.get("antigravity_acp_task")!.execute(
      "call-1",
      { task: "Do work", model: "carbon", thought_level: "medium" },
      undefined,
      undefined,
      { cwd: root } as never,
    );
    expect(JSON.parse((res.content[0] as { text: string }).text)).toEqual({
      model: "carbon",
      thought_level: "medium",
      text: "finished",
      stopReason: "end_turn",
    });
  });

  test.each([
    [{}, { SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED: "yes" }, /SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED="yes"/],
    [{ subscription: { enabled: "true" } }, {}, /subscription\.enabled must be true or false \(got "true"\)/],
  ])("returns a warning instead of silently hiding tools for invalid opt-in %#", (aacp, env, message) => {
    const root = directory();
    writeFileSync(join(root, "settings.json"), JSON.stringify({ antigravityAcpProvider: aacp }));
    for (const [key, value] of Object.entries(env)) vi.stubEnv(key, value);
    const names: string[] = [];
    const warning = registerSubscriptionTools({ registerTool: (tool) => names.push(tool.name) }, root);
    expect(names).toEqual([]);
    expect(warning).toMatch(message);
  });

  test("returns no warning when opt-in is simply unset", () => {
    expect(registerSubscriptionTools({ registerTool() {} }, directory())).toBeUndefined();
  });

  test("validateSubscriptionTask enforces strict zero-zod schema", () => {
    expect(validateSubscriptionTask({ task: "hi", model: "m" })).toEqual({
      task: "hi",
      model: "m",
    });
    expect(() => validateSubscriptionTask({ task: "", model: "m" })).toThrow();
    expect(() => validateSubscriptionTask({ task: "hi", model: "m", extra: 1 })).toThrow();
    expect(() => validateSubscriptionTask(null)).toThrow();
  });
});

describe("subscription session security & SUB1/SUB2/SUB3 regressions", () => {
  test("parses ONLY configOptions[model].options (ignores legacy availableModels)", async () => {
    const catalog = await runSubscriptionSession({
      executable: makeFakeAgy("ok"),
      settings: { enabled: true },
    });
    expect(catalog.models.map((m) => m.id)).toEqual(["eligible", "orchestrator", "carbon"]);
    expect(catalog.models.some((m) => m.id === "legacy-tier-high")).toBe(false);
  });

  test("rejects empty configOptions (SUB1) and malformed mid-turn config_option_update", async () => {
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("empty-config"),
        settings: { enabled: true },
      }),
    ).rejects.toThrow(/empty configOptions|configOptions/);

    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("malformed-turn-config"),
        settings: { enabled: true },
        task: { task: "task", model: "eligible", thought_level: "xhigh" },
      }),
    ).rejects.toThrow(/configOptions|control|drift|malformed/i);

    // Verifier #6: omitted configOptions on config_option_update must fail closed as SUB1
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("omitted-turn-config"),
        settings: { enabled: true },
        task: { task: "task", model: "eligible", thought_level: "xhigh" },
      }),
    ).rejects.toThrow(/configOptions|control|drift|malformed/i);

    // Verifier #6: unexpected mid-turn thought_level on no-thought orchestrator model must fail closed
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("orchestrator-added-thought"),
        settings: { enabled: true },
        task: { task: "task", model: "orchestrator" },
      }),
    ).rejects.toThrow(/control|drift|thought/i);
  });

  test.each(["model-mismatch", "thought-mismatch", "missing-readback", "model-drift-at-thought"])(
    "refuses to prompt after %s",
    async (mode) => {
      const path = makeFakeAgy(mode);
      await expect(
        runSubscriptionSession({
          executable: path,
          settings: { enabled: true },
          task: { task: "task", model: "eligible", thought_level: "xhigh" },
        }),
      ).rejects.toThrow(/readback mismatch|configOptions|malformed/i);
      expect(() => readFileSync(join(path, "..", "prompted"))).toThrow();
    },
  );

  test.each(["turn-drift", "omitted-thought-drift", "cancelled"])(
    "fails closed after %s",
    async (mode) => {
      await expect(
        runSubscriptionSession({
          executable: makeFakeAgy(mode),
          settings: { enabled: true },
          task: {
            task: "task",
            model: mode === "omitted-thought-drift" ? "carbon" : "eligible",
            ...(mode === "omitted-thought-drift" ? {} : { thought_level: "xhigh" }),
          },
        }),
      ).rejects.toThrow(mode === "cancelled" ? /did not complete/i : /controls changed/i);
    },
  );

  test("cancels permissions and refuses active tool_call & tool_call_update (SUB2)", async () => {
    const permRes = await runSubscriptionSession({
      executable: makeFakeAgy("permission"),
      settings: { enabled: true },
      task: { task: "task", model: "eligible", thought_level: "medium" },
    });
    expect(permRes.stopReason).toBe("end_turn");

    for (const mode of ["active-tool-call", "active-tool-update", "active-tool-completed", "active-tool-done"]) {
      await expect(
        runSubscriptionSession({
          executable: makeFakeAgy(mode),
          settings: { enabled: true },
          task: { task: "task", model: "eligible", thought_level: "medium" },
        }),
      ).rejects.toThrow(/unauthorized tool invocation refused in subscription lane/i);
    }
  });

  test("enforces pre-concat 1 MB output cap with distinct SUB3 error (verifier #9)", async () => {
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("overflow"),
        settings: { enabled: true },
        task: { task: "task", model: "eligible", thought_level: "medium" },
      }),
    ).rejects.toThrow(/output limit exceeded \(1 MB cap\)/i);
  });

  test("names the time limit, the setting and the discarded output when the task runs out of time", async () => {
    const run = runSubscriptionSession({
      executable: makeFakeAgy("partial-then-hang"),
      settings: { enabled: true, timeoutMinutes: 0.03 },
      task: { task: "task", model: "eligible" },
    });
    await expect(run).rejects.toThrow(
      "time limit of 0.03 minutes reached; 7 characters of output had arrived and were discarded. Raise antigravityAcpProvider.subscription.timeoutMinutes (1-120, default 10) to allow longer tasks",
    );
  });

  test("refuses to start with an invalid timeoutMinutes setting", async () => {
    await expect(
      runSubscriptionSession({
        executable: "/missing",
        settings: { enabled: true, invalidTimeoutMinutes: "0" },
        task: { task: "task", model: "eligible" },
      }),
    ).rejects.toThrow(
      "antigravityAcpProvider.subscription.timeoutMinutes must be a number of minutes from 1 to 120 (got 0)",
    );
    for (const bad of [0, -1, Number.NaN, Number.POSITIVE_INFINITY]) {
      await expect(
        runSubscriptionSession({
          executable: "/missing",
          settings: { enabled: true, timeoutMinutes: bad },
          task: { task: "task", model: "eligible" },
        }),
      ).rejects.toThrow(/timeoutMinutes must be a number of minutes from 1 to 120/);
    }
  });

  test("clears the task timeout timer when a subscription session completes", async () => {
    const clearSpy = vi.spyOn(globalThis, "clearTimeout");
    try {
      const res = await runSubscriptionSession({
        executable: makeFakeAgy("ok"),
        settings: { enabled: true, timeoutMinutes: 30 },
        task: { task: "task", model: "eligible", thought_level: "medium" },
      });
      expect(res.stopReason).toBe("end_turn");
      expect(clearSpy).toHaveBeenCalled();
    } finally {
      clearSpy.mockRestore();
    }
  });

  test("rejects unadvertised model/thought, reports signed-out hint, and handles pre-abort", async () => {
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("ok"),
        settings: { enabled: true },
        task: { task: "task", model: "other" },
      }),
    ).rejects.toThrow(/account-eligible/);
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("no-thought"),
        settings: { enabled: true },
        task: { task: "task", model: "eligible", thought_level: "xhigh" },
      }),
    ).rejects.toThrow(/unsupported thought_level/);
    await expect(
      runSubscriptionSession({
        executable: makeFakeAgy("signed-out"),
        settings: { enabled: true },
      }),
    ).rejects.toThrow(/unauthenticated.*sign in locally with agy/i);

    const ac = new AbortController();
    ac.abort(new Error("caller cancelled"));
    await expect(
      runSubscriptionSession({
        executable: "/missing",
        settings: { enabled: true },
        signal: ac.signal,
      }),
    ).rejects.toThrow("caller cancelled");
  });

  test("bounds child cleanup on leaked stdio pipe and removes temp workspace on abort", async () => {
    const pipePath = makeFakeAgy("leaked-pipe-helper");
    const pidFile = join(pipePath, "..", "helper.pid");
    const ac1 = new AbortController();
    const w1 = watch(join(pipePath, ".."), (_e, name) => {
      if (name === "helper.pid") ac1.abort(new Error("abort with leaked pipe"));
    });
    const t0 = Date.now();
    try {
      await expect(
        runSubscriptionSession({
          executable: pipePath,
          settings: { enabled: true },
          signal: ac1.signal,
          cleanupTimeoutMs: 250,
          task: { task: "task", model: "eligible", thought_level: "xhigh" },
        }),
      ).rejects.toThrow("abort with leaked pipe");
      expect(Date.now() - t0).toBeLessThan(5_000);
    } finally {
      w1.close();
      try {
        const helperPid = Number(readFileSync(pidFile, "utf8").trim());
        if (Number.isInteger(helperPid) && helperPid > 0) spawnedHelperPids.push(helperPid);
      } catch {
        // Not written.
      }
    }

    const abortPath = makeFakeAgy("abort");
    const ac2 = new AbortController();
    const w2 = watch(join(abortPath, ".."), (_e, name) => {
      if (name === "prompted") ac2.abort(new Error("active cancellation"));
    });
    try {
      await expect(
        runSubscriptionSession({
          executable: abortPath,
          settings: { enabled: true },
          signal: AbortSignal.any([ac2.signal, AbortSignal.timeout(3_000)]),
          task: { task: "task", model: "eligible", thought_level: "xhigh" },
        }),
      ).rejects.toThrow("active cancellation");
      const cwd = readFileSync(join(abortPath, "..", "cwd"), "utf8");
      expect(() => readFileSync(join(cwd, ".agents", "agents", "senpi-host", "agent.md"))).toThrow();
    } finally {
      w2.close();
    }
  });
});

describe("subscription session process-group cleanup", () => {
  const isAlive = (pid: number): boolean => {
    try {
      process.kill(pid, 0);
      return true;
    } catch {
      return false;
    }
  };

  test("kills a helper left in the agy process group after agy exits early", async () => {
    const path = makeFakeAgy("early-exit-helper");
    try {
      await expect(
        runSubscriptionSession({
          executable: path,
          settings: { enabled: true },
          cleanupTimeoutMs: 1_000,
          task: { task: "task", model: "eligible" },
        }),
      ).rejects.toThrow();
    } finally {
      const helperPid = Number(readFileSync(join(path, "..", "helper.pid"), "utf8").trim());
      spawnedHelperPids.push(helperPid);
      expect(isAlive(helperPid)).toBe(false);
    }
  });

  test("a failing cleanup step neither skips the others nor hides the original error", async () => {
    const cancel = vi.spyOn(AcpClient.prototype, "cancel").mockImplementation(() => {
      throw new Error("cancel failed");
    });
    const realKill = process.kill.bind(process);
    const kill = vi.spyOn(process, "kill").mockImplementation((pid, signal) => {
      if (pid < 0 && signal === "SIGTERM") {
        throw Object.assign(new Error("kill EPERM"), { code: "EPERM" });
      }
      return realKill(pid, signal);
    });
    try {
      const failing = makeFakeAgy("abort");
      await expect(
        runSubscriptionSession({
          executable: failing,
          settings: { enabled: true },
          cleanupTimeoutMs: 500,
          task: { task: "task", model: "other" },
        }),
      ).rejects.toThrow(/account-eligible/);
      const failingCwd = readFileSync(join(failing, "..", "cwd"), "utf8");
      expect(existsSync(failingCwd)).toBe(false);
      expect(kill.mock.calls.some(([pid, signal]) => pid < 0 && signal !== "SIGTERM")).toBe(true);

      const succeeding = makeFakeAgy("ok");
      await expect(
        runSubscriptionSession({
          executable: succeeding,
          settings: { enabled: true },
          cleanupTimeoutMs: 500,
        }),
      ).rejects.toThrow("cancel failed");
      const succeedingCwd = readFileSync(join(succeeding, "..", "cwd"), "utf8");
      expect(existsSync(succeedingCwd)).toBe(false);
    } finally {
      cancel.mockRestore();
      kill.mockRestore();
    }
  });
});
