// not Bend: bind FreeHand's private stdio pipe to the common ACP/MCP runtime.
// No user-selected RPC names and no model-call or credential endpoint.
import { createInterface } from "node:readline";
import {
  AcpClient, AcpRpcError, agyChildEnvironment, canDispatchPrompt,
  classifyPermissionInputs, createBridgeServer, decidePermissionOutcome,
  extractConfigOptionValues, Grants, parseConfigOptionsStrict, spawnAgyAcpProcess,
  checkSubOutputAppend, splitModelTierSuffix, turn, type AcpPermissionRequest, type AcpSessionUpdatePayload,
  type BridgeCallResult, type BridgeTool, type ValidatedConfigOption,
} from "../antigravity-acp-core/index.ts";
import phase from "../core/phase.json" with { type: "json" };

const serverName = "freehand";
const prefix = `mcp_${serverName}_`;
const frame = turn("cap", true);
const limit = turn("cap", false);
const grants = new Grants("explicit-only");
let promptSeq = 0;
const updates = new Set<string>();
let state = 0;
let sid = "";
let client: AcpClient;
let options: readonly ValidatedConfigOption[] = [];
let expected: Record<string, string> = {};
let tools: BridgeTool[] = [];
let chunks: string[] = [];
let size = 0;
let stopped = false;
let awaiting: { id: number; resolve: (result: BridgeCallResult) => void } | undefined;
let seq = 0;
const bridge = createBridgeServer({ serverName, maxBytes: frame,
  onRefusal: () => fail("FreeHand: invalid or duplicate MCP call") });
const token = bridge.newBridgeToken();
const signal = new AbortController();
const rpc = {signal: signal.signal};

function emit(kind: string, data: object = {}) {
  if (!stopped) process.stdout.write(JSON.stringify({kind, ...data}) + "\n");
}
function fail(message: string) {
  if (stopped) return;
  state = phase[state]![4]!;
  if (sid) client.cancel(sid);
  emit("failure", {message});
  stopped = true;
  signal.abort();
  bridge.unregisterBridgeSession(token);
  void bridge.stopBridgeServer();
}
function fault(error: unknown) {
  if (stopped) return;
  const text = error instanceof AcpRpcError ? `${error.code} ${error.message}` : String(error);
  const idx = turn("fault", /quota|resource.exhausted|rate.limit|\b429\b/i.test(text),
    /authenticat|login|sign.in|unauthorized|\b401\b|-32000\b|invalid.grant/i.test(text),
    /context.length|context.window|too (?:large|long)|token limit/i.test(text));
  fail(["agy: ACP request failed (details suppressed)", "agy: quota exhausted; wait for reset",
    "agy: sign-in required or expired; stop and check the official CLI",
    "agy: context too large; shorten the transcript"][idx]!);
}
function step(event: number) {
  const next = phase[state]?.[event];
  if (next === undefined || next === 4) throw new Error("phase");
  state = next;
}
function flush() {
  if (chunks.length) emit("assistant", {text: chunks.join("")});
  chunks = [];
}
function controls(raw: unknown) {
  const config = parseConfigOptionsStrict(raw);
  if (!config || !config.some(o => o.id === 'model') || new Set(config.map(o => o.id)).size !== config.length) {
    fail("agy: missing or ambiguous model controls");
    throw new Error("controls");
  }
  for (const [id, value] of Object.entries(expected)) {
    if (config.find(o => o.id === id)?.currentValue !== value) {
      fail("agy: model or effort readback changed");
      throw new Error("readback");
    }
  }
  return config;
}
async function configure(model: string, effort?: string) {
  const ids = extractConfigOptionValues(options, "model").values;
  const suffix = splitModelTierSuffix(model);
  if (!ids.includes(model) && suffix.tag === "tiered" && ids.includes(suffix.baseId)) {
    if (effort && effort !== suffix.tier) return fail("agy: conflicting effort and model suffix");
    [model, effort] = [suffix.baseId, suffix.tier];
  }
  expected = {};
  for (const [id,value] of [["model", model], ["thought_level", effort]] as const) {
    const present = options.some(o => o.id === id);
    const {values, currentValue} = extractConfigOptionValues(options, id);
    const action = turn("plan", id === "model" || (present && !!value),
      !!value && values.includes(value), currentValue === value);
    if (action === 2) return fail(`agy: unsupported ${id}; inspect live controls`);
    if (present && value) expected[id] = value;
    options = controls(action === 1 ? (await client.setConfigOption(sid, id, value!, rpc)).configOptions : options);
  }
  emit("configured", {expected});
}
function permission(request: AcpPermissionRequest) {
  const call = request.toolCall;
  const cid = call?.toolCallId;
  const context = {serverName, expectedSessionId: sid, turnActive: state === 1, requireToolCallId: true};
  const decision = decidePermissionOutcome(request, prefix, new Set(tools.map(t => prefix + t.name)), context);
  const {nameKind, titleKind, resolvedBridgeTool, callKind} = classifyPermissionInputs(request, serverName, prefix);
  const lazy = nameKind === "NameCallMcpTool" || (nameKind === "NameNone" &&
    (titleKind === "TitleCallMcpTool" || titleKind === "TitleMcpBridge"));
  const direct = nameKind === "NameBridgeCanonical" || (nameKind === "NameNone" && titleKind === "TitleBridgeCanonical");
  const once = request.options?.filter(o => o.kind === "allow_once") ?? [];
  const target = turn("bridge", lazy, !!resolvedBridgeTool, direct, callKind === "KindExecute");
  const name = resolvedBridgeTool?.slice(prefix.length) ?? "";
  const allowed = turn("route", target && decision.allowed, request.sessionId === sid && state === 1,
    once.length === 1 && !!once[0]?.optionId, !!cid);
  if (!grants.record(promptSeq, request, name, allowed)) {
    fail("agy: permission denied (not a fresh host tool with allow_once)");
    return {outcome: {outcome: "cancelled"}};
  }
  emit("permission", {tool: name});
  return decision.response;
}
function update(part: AcpSessionUpdatePayload) {
  const kind = part.sessionUpdate;
  if (!kind) return;
  updates.add(kind);
  if (kind === "usage_update") emit("usage", {used: part.used, size: part.size});
  if (kind === "config_option_update" || part.configOptions !== undefined) controls(part.configOptions);
  if (kind === "tool_call" || kind === "tool_call_update") {
    const name = part.name;
    if (name && !["manage_task", "finish", "call_mcp_tool"].includes(name) && !tools.some(t => prefix+t.name === name))
      return fail("agy: non-host tool notification refused");
  }
  if (kind === "agent_message_chunk" || kind === "agent_thought_chunk") {
    const text = part.content?.text ?? "";
    if (/API error \(attempt \d+\):/.test(text)) return fault(text);
    if (kind === "agent_message_chunk") {
      const bytes = Buffer.byteLength(text);
      if (checkSubOutputAppend(size, bytes, limit) === "SubOverflowCancel") return fail("agy: assistant text exceeds 1 MiB");
      size += bytes;
      chunks.push(text);
    }
  }
}
async function open(msg: Record<string, unknown>) {
  if (client || typeof msg.executable !== "string" || typeof msg.instructions !== "string" || !Array.isArray(msg.tools))
    throw new Error("handshake");
  tools = msg.tools as BridgeTool[];
  const {url} = await bridge.startBridgeServer();
  bridge.registerBridgeSession(token, {
    listTools: () => tools,
    callTool: (name, args, abort) => {
      if (!grants.take(promptSeq, state === 1 && !awaiting, name, args)) {
        fail("FreeHand: unapproved, stale or duplicate MCP call");
        throw new Error("refused");
      }
      step(1);
      flush();
      return new Promise(resolve => {
        const id = ++seq;
        awaiting = {id, resolve};
        abort.addEventListener("abort", () => fail("FreeHand: disconnected while waiting for tool"), {once:true});
        emit("tool", {id, name, args});
      });
    },
  });
  // Python owns one session process group. Include agy and its children in it.
  const child = spawnAgyAcpProcess(msg.executable, {cwd: process.cwd(), inHostGroup:true,
    env: {...agyChildEnvironment(), GOMAXPROCS:"4"}, args:["acp", "--agent", serverName,
      "--process-per-session", "--include-default-customizations=false", "--disable-telemetry", "--log-file", "/dev/null"]});
  client = new AcpClient(child, {
    onExit: () => fail("agy: process stopped before replying"),
    onUpdate: notice => {
      if (stopped || !state) return;
      if (notice.sessionId !== sid || !notice.update) return fail("agy: wrong session update");
      try { update(notice.update); } catch (e) { fault(e); }
    },
    onServerRequest: (method, params) => {
      if (method === "session/request_permission") {
        try { return permission(params as AcpPermissionRequest); } catch (e) { fault(e); }
      } else fail("agy: unsupported client capability");
      throw new Error("refused");
    },
  });
  const init = await client.initialize(rpc, {name: serverName, version: "0.2.1"});
  if (init.protocolVersion !== 1) return fail("agy: unsupported ACP version");
  const session = await client.newSession({cwd: process.cwd(), systemPromptAppend:msg.instructions,
    mcpServers:[{type:"http", name:serverName, url, headers:[{name:"Authorization", value:`Bearer ${token}`}]}]}, rpc);
  sid = session.sessionId;
  if (!sid || typeof sid !== "string") return fail("agy: missing session ID");
  options = controls(session.configOptions);
  emit("opened", {options});
}
async function receive(line: string) {
  if (stopped) return;
  const msg = JSON.parse(line);
  if (msg.kind === "cancel") return fail("agy: cancelled");
  if (msg.kind === "open") return open(msg);
  if (!sid) throw new Error("not open");
  if (msg.kind === "configure" && !state) return configure(msg.model, msg.effort);
  if (msg.kind === "result" && awaiting && msg.id === awaiting.id && typeof msg.text === "string") {
    step(2);
    const {resolve} = awaiting;
    awaiting = undefined;
    resolve({content:[{type:"text",text:msg.text}], isError:false});
    return;
  }
  if (msg.kind !== "prompt" || !expected.model || !canDispatchPrompt(state === 0 ? "PhaseIdle" : "PhaseActive"))
    throw new Error("busy");
  step(0);
  promptSeq++;
  size = 0;
  updates.clear();
  const result = await client.prompt(sid, msg.blocks, rpc);
  if (!turn("accept", !grants.pending && !awaiting, result.stopReason === "end_turn", state === 1))
    return fail("agy: cancelled or unfinished turn; not retried");
  step(3);
  flush();
  emit("done", {updates: [...updates].sort()});
}
const reader = createInterface({input: process.stdin});
reader.on("line", line => { void receive(line).catch(fault); });
reader.on("close", () => {
  if (sid) client.cancel(sid);
  // Python normally kills this entire dedicated group. EOF also covers parent death.
  try { process.kill(-process.pid, "SIGKILL"); } catch { process.exit(1); }
});
