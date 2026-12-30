// not Bend: host contract, live HTTP and planted fault tests for the shipped decision tables.
import { expect, test } from "vitest";
import { AcpClient, Grants, createBridgeServer, decidePermissionOutcome, turn } from "../src/antigravity-acp-core/index.ts";
import { AcpClient as legacy } from "../src/acp-client.ts";
import binding from "../src/core/binding.json" with {type: "json"};
import cases from "../turn/binding/cases.json" with {type: "json"};

const args = {command: "pwd"};
const other = {command: "id"};
const bag = {ToolName:"bash", ServerName:"senpi-host", Arguments:args};
const call = {toolCallId:"one", name:"call_mcp_tool", kind:"execute", rawInput:bag, args:bag};
const request = {sessionId:"s", toolCall:call, options:[{optionId:"ok", kind:"allow_once"}]};

test("both import paths share one implementation and generated dispatch tables", () => {
  expect(legacy).toBe(AcpClient);
  for (const c of cases) expect(turn(c.fn as keyof typeof binding, ...c.args)).toBe(c.expected);
});
test("1.6.4 permission rejects changing arguments while preserving both names", () => {
  expect(decidePermissionOutcome(request).allowed).toBe(true);
  const bad = {...request,toolCall:{...call,args:{...bag,Arguments:other}}};
  expect(decidePermissionOutcome(bad).allowed).toBe(false);
  const prior = binding.agree[6]!;
  try {
    binding.agree[6] = true;
    expect(decidePermissionOutcome(bad).allowed).toBe(true);
  } finally { binding.agree[6] = prior; }
});
for (const mode of ["legacy-host","explicit-only"] as const) {
  test(`${mode}: bind arguments, reject late results, do not consume twice`, () => {
    const g = new Grants(mode);
    expect(g.take(1,true,"bash",args)).toBe(mode === "legacy-host");
    expect(g.record(1, request, "bash", true)).toBe(true);
    expect(g.record(1, request, "bash", true)).toBe(false);
    expect(g.take(1,true,"bash",other)).toBe(false);
    expect(g.take(1,false,"bash",args)).toBe(false);
    expect(g.take(1,true,"bash",{...args})).toBe(true);
    expect(g.take(1,true,"bash",args)).toBe(false);
    expect(g.take(2,false,"bash",args)).toBe(false);
    expect(g.take(2,true,"bash",args)).toBe(mode === "legacy-host");
  });
}
test("one ID cannot be raced twice but is independent across two host sessions", async () => {
  const bridge = createBridgeServer();
  const counts = [0,0];
  try {
    const {url} = await bridge.startBridgeServer();
    const send = [0,1].map(i => {
      const token = bridge.newBridgeToken();
      bridge.registerBridgeSession(token, { listTools: () => [], callTool: async () => {
        counts[i] = counts[i]! + 1;
        return {content:[], isError:false};
      }});
      return async () => {
        const response = await fetch(url, {method:"POST",headers:{authorization:`Bearer ${token}`},
          body: JSON.stringify({jsonrpc:"2.0", id:42,method:"tools/call",params:{name:"t",arguments:{}}})});
        await response.text();
        return response.status;
      };
    });
    expect((await Promise.all([send[0]!(),send[0]!(),send[1]!()])).sort()).toEqual([200,200,400]);
    expect(counts).toEqual([1,1]);
  } finally { await bridge.stopBridgeServer(); }
});
