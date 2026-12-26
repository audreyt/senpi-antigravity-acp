/**
 * Pure ACP permission identifier and `call_mcp_tool` bag marshaling guards verified
 * with LemmaScript 0.6.24 (--backend=dafny). Closes the H1 TS-to-Bend boundary.
 */

export function isCanonicalToolCharCode(code: number): boolean {
  //@ verify
  //@ pure
  return (
    (code >= 65 && code <= 90) ||
    (code >= 97 && code <= 122) ||
    (code >= 48 && code <= 57) ||
    code === 95 ||
    code === 46 ||
    code === 58 ||
    code === 45
  );
}

export function isCanonicalToolId(value: string): boolean {
  //@ verify
  //@ ensures \result <==> (value.length > 0 && forall(k: nat, k < value.length ==> isCanonicalToolCharCode(value.charCodeAt(k))))
  if (value.length === 0) {
    return false;
  }
  let i = 0;
  const n = value.length;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ invariant forall(k: nat, k < i ==> isCanonicalToolCharCode(value.charCodeAt(k)))
    //@ decreases n - i
    if (!isCanonicalToolCharCode(value.charCodeAt(i))) {
      return false;
    }
    i = i + 1;
  }
  return true;
}

export function isCanonicalBridgeName(value: string, bridgePrefix: string): boolean {
  //@ verify
  //@ ensures \result <==> (value.startsWith(bridgePrefix) && value.length > bridgePrefix.length && value.length > 0 && forall(k: nat, k < value.length ==> isCanonicalToolCharCode(value.charCodeAt(k))))
  return value.startsWith(bridgePrefix) && value.length > bridgePrefix.length && isCanonicalToolId(value);
}

export function extractMcpTitleTarget(title: string): string | undefined {
  //@ verify
  //@ ensures \result !== undefined ==> (title.startsWith("MCP Tool ") && \result.length > 0 && forall(k: nat, k < \result.length ==> isCanonicalToolCharCode(\result.charCodeAt(k))) && title === "MCP Tool " + \result)
  const prefix = "MCP Tool ";
  if (!title.startsWith(prefix)) {
    return undefined;
  }
  const rest = title.slice(prefix.length);
  if (!isCanonicalToolId(rest)) {
    return undefined;
  }
  return rest;
}

export function isAllowedCallMcpKey(key: string): boolean {
  //@ verify
  //@ pure
  return (
    key === "ServerName" ||
    key === "ToolName" ||
    key === "Arguments" ||
    key === "toolSummary" ||
    key === "waitForPreviousTools"
  );
}

export function allCallMcpKeysAllowed(keys: readonly string[]): boolean {
  //@ verify
  //@ ensures \result <==> forall(k: nat, k < keys.length ==> isAllowedCallMcpKey(keys[k]))
  let i = 0;
  const n = keys.length;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ invariant forall(k: nat, k < i ==> isAllowedCallMcpKey(keys[k]))
    //@ decreases n - i
    const key = keys[i];
    if (key === undefined || !isAllowedCallMcpKey(key)) {
      return false;
    }
    i = i + 1;
  }
  return true;
}

export function validateCallMcpBagFields(
  expectedServer: string,
  allKeysAllowed: boolean,
  serverName: string | undefined,
  toolName: string | undefined,
  argumentsValid: boolean,
  toolSummaryValid: boolean,
  waitFlagValid: boolean,
): string | undefined {
  //@ verify
  //@ ensures \result !== undefined ==> (allKeysAllowed && serverName !== undefined && serverName.trim() === expectedServer && toolName !== undefined && \result === toolName.trim() && \result.length > 0 && forall(k: nat, k < \result.length ==> isCanonicalToolCharCode(\result.charCodeAt(k))) && argumentsValid && toolSummaryValid && waitFlagValid)
  if (!allKeysAllowed) {
    return undefined;
  }
  if (serverName === undefined || toolName === undefined) {
    return undefined;
  }
  const server = serverName.trim();
  const tool = toolName.trim();
  if (server !== expectedServer || !isCanonicalToolId(tool)) {
    return undefined;
  }
  if (!argumentsValid || !toolSummaryValid || !waitFlagValid) {
    return undefined;
  }
  return tool;
}

export type StrictBagPairResult =
  | { readonly tag: "invalid" }
  | { readonly tag: "valid"; readonly tool: string };

export function resolveStrictBagPair(
  rawBagPresent: boolean,
  rawTarget: string | undefined,
  argsBagPresent: boolean,
  argsTarget: string | undefined,
  expectedTitleTool: string | undefined,
): StrictBagPairResult {
  //@ verify
  //@ ensures \result.tag === "valid" ==> (rawBagPresent || argsBagPresent)
  //@ ensures \result.tag === "valid" ==> (!rawBagPresent || rawTarget === \result.tool)
  //@ ensures \result.tag === "valid" ==> (!argsBagPresent || argsTarget === \result.tool)
  //@ ensures \result.tag === "valid" ==> (expectedTitleTool === undefined || expectedTitleTool === \result.tool)
  //@ ensures (rawBagPresent && argsBagPresent && rawTarget !== argsTarget) ==> \result.tag === "invalid"
  if (!rawBagPresent && !argsBagPresent) {
    return { tag: "invalid" };
  }
  let resolved: string | undefined = undefined;
  if (rawBagPresent) {
    if (rawTarget === undefined) {
      return { tag: "invalid" };
    }
    resolved = rawTarget;
  }
  if (argsBagPresent) {
    if (argsTarget === undefined) {
      return { tag: "invalid" };
    }
    if (resolved !== undefined && resolved !== argsTarget) {
      return { tag: "invalid" };
    }
    resolved = argsTarget;
  }
  if (resolved === undefined) {
    return { tag: "invalid" };
  }
  if (expectedTitleTool !== undefined && resolved !== expectedTitleTool) {
    return { tag: "invalid" };
  }
  return { tag: "valid", tool: resolved };
}
