// not Bend: host process and wire IO for the shared ACP runtime.
/**
 * Loopback bearer-authenticated HTTP MCP bridge server (`senpi-host`) backed by
 * LemmaScript-verified `src/settings-marshal.ts` and Bend-verified
 * `routeBridgeHttp` (`src/core/protocol.ts`) + `decideBridgeStopIfIdle` (`src/core/lifecycle.ts`).
 *
 * Fixes T7: explicit lease counter prevents `stopBridgeServerIfIdle()` from closing the server
 * while `prepareAgySession` / startup holds an active lease.
 */
import { turn } from "./turn.ts";
import { Buffer } from "node:buffer";
import { randomBytes, timingSafeEqual } from "node:crypto";
import { createServer, type IncomingMessage, type Server, type ServerResponse } from "node:http";
import type { Socket } from "node:net";
import { BRIDGE_SERVER_NAME, MAX_BRIDGE_BODY_BYTES } from "../constants.ts";
import { decideBridgeStopIfIdle } from "../core/lifecycle.ts";
import {
  type BodyReadStatusTag,
  type HttpMethodTag,
  type McpMethodTag,
  routeBridgeHttp,
} from "../core/protocol.ts";
import {
  classifyBridgeHttpMethod,
  isExactBridgePath,
} from "../settings-marshal.ts";

export type BridgeTool = {
  name: string;
  description: string;
  inputSchema: Record<string, unknown>;
};

export type BridgeCallResult = {
  content: Array<
    | { type: "text"; text: string }
    | { type: "image"; data: string; mimeType: string }
  >;
  isError: boolean;
};

export type BridgeSessionHandlers = {
  listTools(): readonly BridgeTool[];
  callTool(name: string, args: Record<string, unknown>, signal: AbortSignal): Promise<BridgeCallResult>;
};

type BridgeSession = {
  handlers: BridgeSessionHandlers;
  controllers: Set<AbortController>;
  seen: Set<unknown>;
};

type AuthorizedSession = {
  token: string;
  session: BridgeSession;
};

type BodyResult =
  | { kind: "ok"; body: string }
  | { kind: "too-large" }
  | { kind: "aborted" };

export interface BridgeServerController {
  newBridgeToken(): string;
  registerBridgeSession(token: string, handlers: BridgeSessionHandlers): void;
  unregisterBridgeSession(token: string): void;
  acquireBridgeLease(): () => void;
  releaseBridgeLease(): void;
  activeLeaseCount(): number;
  startBridgeServer(): Promise<{ url: string }>;
  stopBridgeServerIfIdle(): Promise<boolean>;
  stopBridgeServer(): Promise<void>;
}

const HOST = "127.0.0.1";
const PATH = "/mcp";
const LARGE_HEADERS_TIMEOUT_MS = 2_147_483_647;

function toHttpMethodTag(method: string | undefined): HttpMethodTag {
  const cls = classifyBridgeHttpMethod(method);
  if (cls === "get") return "HttpGet";
  if (cls === "post") return "HttpPost";
  if (cls === "delete") return "HttpDelete";
  return "HttpOther";
}

function toMcpMethodTag(method: string | undefined): McpMethodTag {
  if (method === "initialize") return "McpInit";
  if (method === "ping" || method === "server/discover") return "McpPingOrDiscover";
  if (method === "tools/list") return "McpToolsList";
  if (method === "tools/call") return "McpToolsCall";
  return "McpUnknown";
}

function secureEqual(actual: string, expected: string): boolean {
  const actualBuffer = Buffer.from(actual);
  const expectedBuffer = Buffer.from(expected);
  return (
    actualBuffer.length === expectedBuffer.length &&
    timingSafeEqual(actualBuffer, expectedBuffer)
  );
}

function readBody(request: IncomingMessage, maxBytes: number): Promise<BodyResult> {
  const contentLength = Number(request.headers["content-length"]);
  if (Number.isFinite(contentLength) && contentLength > maxBytes) {
    request.resume();
    return Promise.resolve({ kind: "too-large" });
  }

  request.setEncoding("utf8");
  return new Promise((resolve) => {
    let body = "";
    let bytes = 0;
    let settled = false;
    const finish = (result: BodyResult): void => {
      if (settled) return;
      settled = true;
      request.off("data", onData);
      request.off("end", onEnd);
      request.off("aborted", onAborted);
      request.off("error", onAborted);
      resolve(result);
    };
    const onData = (chunk: string): void => {
      bytes += Buffer.byteLength(chunk);
      if (bytes > maxBytes) {
        request.resume();
        finish({ kind: "too-large" });
        return;
      }
      body += chunk;
    };
    const onEnd = (): void => finish({ kind: "ok", body });
    const onAborted = (): void => finish({ kind: "aborted" });
    request.on("data", onData);
    request.once("end", onEnd);
    request.once("aborted", onAborted);
    request.once("error", onAborted);
  });
}

function writeResult(response: ServerResponse, id: unknown, result: unknown): void {
  writeJson(response, 200, { jsonrpc: "2.0", id, result });
}

function jsonRpcError(id: unknown, code: number, message: string): Record<string, unknown> {
  return { jsonrpc: "2.0", id, error: { code, message } };
}

function writeJson(response: ServerResponse, statusCode: number, payload: unknown): void {
  response
    .writeHead(statusCode, { "content-type": "application/json" })
    .end(JSON.stringify(payload));
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

export function createBridgeServer(options: {
  readonly serverName?: string;
  readonly onRefusal?: () => void;
  readonly maxBytes?: number;
} = {}): BridgeServerController {
  const sessions = new Map<string, BridgeSession>();
  const sockets = new Set<Socket>();
  let server: Server | undefined;
  let serverUrl: string | undefined;
  let startPromise: Promise<{ url: string }> | undefined;
  let explicitLeases = 0;
  let activeRequests = 0;

  const authorizedSession = (authorization: string | undefined): AuthorizedSession | undefined => {
    if (authorization === undefined) return undefined;
    for (const [token, session] of sessions) {
      if (secureEqual(authorization, `Bearer ${token}`)) return { token, session };
    }
    return undefined;
  };

  const unregisterBridgeSession = (token: string): void => {
    const session = sessions.get(token);
    if (session === undefined) return;
    sessions.delete(token);
    for (const controller of session.controllers) controller.abort();
    session.controllers.clear();
  };

  const registerBridgeSession = (token: string, handlers: BridgeSessionHandlers): void => {
    unregisterBridgeSession(token);
    sessions.set(token, { handlers, controllers: new Set(), seen: new Set() });
  };

  const releaseBridgeLease = (): void => {
    explicitLeases = Math.max(0, explicitLeases - 1);
  };

  const acquireBridgeLease = (): (() => void) => {
    explicitLeases += 1;
    let released = false;
    return () => {
      if (released) return;
      released = true;
      releaseBridgeLease();
    };
  };

  const handleToolCall = async (
    request: IncomingMessage,
    response: ServerResponse,
    id: unknown,
    session: BridgeSession,
    name: string,
    args: Record<string, unknown>,
  ): Promise<void> => {
    const controller = new AbortController();
    session.controllers.add(controller);
    let disconnected = false;
    const onDisconnect = (): void => {
      if (response.writableEnded) return;
      disconnected = true;
      controller.abort();
    };
    request.once("aborted", onDisconnect);
    response.once("close", onDisconnect);

    let result: BridgeCallResult;
    try {
      result = await session.handlers.callTool(name, args, controller.signal);
    } catch (error: unknown) {
      result = {
        content: [{ type: "text", text: error instanceof Error ? error.message : String(error) }],
        isError: true,
      };
    } finally {
      session.controllers.delete(controller);
      request.off("aborted", onDisconnect);
      response.off("close", onDisconnect);
    }

    if (disconnected || response.destroyed || response.writableEnded) return;
    writeResult(response, id, result);
  };

  const handleRequest = async (request: IncomingMessage, response: ServerResponse): Promise<void> => {
    activeRequests += 1;
    try {
      if (request.headers.origin !== undefined) {
        writeJson(response, 403, jsonRpcError(null, -32001, "Origin not allowed"));
        return;
      }
      const url = new URL(request.url ?? "/", `http://${HOST}`);
      const pathOk = isExactBridgePath(url.pathname);
      const methodTag = toHttpMethodTag(request.method);
      const authorizedPre = authorizedSession(request.headers.authorization);
      const authOkPre = authorizedPre !== undefined;

      const preRoute = routeBridgeHttp(
        pathOk,
        authOkPre,
        methodTag,
        "BodyNotRead",
        false,
        false,
        false,
        false,
        "McpUnknown",
        false,
      );
      if (preRoute === "Route404") {
        writeJson(response, 404, jsonRpcError(null, -32601, "Not found"));
        return;
      }
      if (preRoute === "Route401") {
        writeJson(response, 401, jsonRpcError(null, -32001, "Unauthorized"));
        return;
      }
      if (preRoute === "Route405") {
        writeJson(response, 405, jsonRpcError(null, -32600, "Method not allowed"));
        return;
      }
      if (preRoute === "Route204") {
        response.writeHead(204).end();
        return;
      }

      const body = await readBody(request, options.maxBytes ?? MAX_BRIDGE_BODY_BYTES);
      const bodyStatus: BodyReadStatusTag =
        body.kind === "ok"
          ? "BodyOk"
          : body.kind === "too-large"
            ? "BodyTooLarge"
            : "BodyAborted";
      const authOkPost =
        authorizedPre !== undefined && sessions.get(authorizedPre.token) === authorizedPre.session;

      let jsonOk = false;
      let payload: unknown;
      if (body.kind === "ok") {
        try {
          payload = JSON.parse(body.body);
          jsonOk = true;
        } catch (error: unknown) {
          if (!(error instanceof SyntaxError)) throw error;
          jsonOk = false;
        }
      }

      const payloadRec = isRecord(payload) ? payload : undefined;
      const rpcValid = payloadRec !== undefined && typeof payloadRec.method === "string";
      const hasId = payloadRec !== undefined && Object.hasOwn(payloadRec, "id");
      const mcpMethod = toMcpMethodTag(
        rpcValid && payloadRec !== undefined ? (payloadRec.method as string) : undefined,
      );
      const params = payloadRec !== undefined && isRecord(payloadRec.params) ? payloadRec.params : {};
      const toolNameOk = typeof params.name === "string";

      const route = routeBridgeHttp(
        pathOk,
        authOkPre,
        methodTag,
        bodyStatus,
        authOkPost,
        jsonOk,
        rpcValid,
        hasId,
        mcpMethod,
        toolNameOk,
      );

      if (route === "RouteSilentDrop") return;
      if (route === "Route413") {
        writeJson(response, 413, jsonRpcError(null, -32600, "Request body too large"));
        return;
      }
      if (route === "Route401") {
        writeJson(response, 401, jsonRpcError(null, -32001, "Unauthorized"));
        return;
      }
      if (route === "Route400Parse") {
        writeJson(response, 400, jsonRpcError(null, -32700, "Parse error"));
        return;
      }
      if (route === "Route400Invalid") {
        const errId = hasId && payloadRec !== undefined ? payloadRec.id : null;
        writeJson(
          response,
          400,
          jsonRpcError(errId, mcpMethod === "McpToolsCall" ? -32602 : -32600, mcpMethod === "McpToolsCall" ? "Invalid params" : "Invalid Request"),
        );
        return;
      }
      if (route === "Route202Notify") {
        response.writeHead(202).end();
        return;
      }

      const id = payloadRec?.id;
      if (route === "RouteRpcResult" && mcpMethod === "McpPingOrDiscover") {
        writeResult(response, id, {});
        return;
      }
      if (route === "RouteRpcResult" && mcpMethod === "McpInit") {
        writeResult(response, id, {
          protocolVersion:
            typeof params.protocolVersion === "string" ? params.protocolVersion : "2025-06-18",
          capabilities: { tools: { listChanged: false } },
          serverInfo: { name: options.serverName ?? BRIDGE_SERVER_NAME, version: "1" },
        });
        return;
      }
      if (route === "RouteRpcResult" && mcpMethod === "McpToolsList" && authorizedPre !== undefined) {
        writeResult(response, id, { tools: authorizedPre.session.handlers.listTools() });
        return;
      }
      if (route === "RouteRpcToolsCall" && authorizedPre !== undefined) {
        const { session } = authorizedPre;
        // Consume before awaiting host IO. Sessions (not tool names) scope request IDs.
        if (!turn("claim", authOkPost, payloadRec?.jsonrpc === "2.0", !session.seen.has(id),
          (typeof id === "string" || Number.isSafeInteger(id)) &&
          (params.arguments === undefined || isRecord(params.arguments)))) {
          writeJson(response, 400, jsonRpcError(null, -32600, "Invalid or duplicate MCP request"));
          options.onRefusal?.();
          return;
        }
        session.seen.add(id);
        await handleToolCall(
          request,
          response,
          id,
          authorizedPre.session,
          params.name as string,
          isRecord(params.arguments) ? params.arguments : {},
        );
        return;
      }
      writeJson(response, 200, jsonRpcError(id, -32601, "Method not found"));
    } finally {
      activeRequests = Math.max(0, activeRequests - 1);
    }
  };

  const startServer = async (): Promise<{ url: string }> => {
    const candidate = createServer((request, response) => {
      void handleRequest(request, response).catch((error: unknown) => {
        const normalized = error instanceof Error ? error : new Error(String(error));
        if (!response.headersSent && !response.destroyed) {
          writeJson(response, 500, jsonRpcError(null, -32603, normalized.message));
          return;
        }
        response.destroy(normalized);
      });
    });
    candidate.requestTimeout = 0;
    candidate.headersTimeout = LARGE_HEADERS_TIMEOUT_MS;
    candidate.timeout = 0;
    candidate.keepAliveTimeout = 0;
    candidate.on("connection", (socket) => {
      sockets.add(socket);
      socket.once("close", () => sockets.delete(socket));
    });

    await new Promise<void>((resolve, reject) => {
      candidate.once("error", reject);
      candidate.listen(0, HOST, () => {
        candidate.off("error", reject);
        resolve();
      });
    });
    const address = candidate.address();
    if (address === null || typeof address === "string") {
      await new Promise<void>((resolve) => candidate.close(() => resolve()));
      throw new Error("Antigravity bridge server did not bind to a TCP address.");
    }

    candidate.unref();
    server = candidate;
    serverUrl = `http://${HOST}:${address.port}${PATH}`;
    return { url: serverUrl };
  };

  const startBridgeServer = async (): Promise<{ url: string }> => {
    if (server !== undefined && serverUrl !== undefined) return { url: serverUrl };
    if (startPromise !== undefined) return startPromise;
    const pending = startServer();
    startPromise = pending;
    try {
      return await pending;
    } finally {
      if (startPromise === pending) startPromise = undefined;
    }
  };

  const stopBridgeServer = async (): Promise<void> => {
    if (startPromise !== undefined) await startPromise;
    const current = server;
    server = undefined;
    serverUrl = undefined;

    for (const token of [...sessions.keys()]) unregisterBridgeSession(token);
    for (const socket of sockets) socket.destroy();
    sockets.clear();
    if (current === undefined) return;

    await new Promise<void>((resolve, reject) => {
      current.close((error) => {
        if (error !== undefined) {
          reject(error);
          return;
        }
        resolve();
      });
    });
  };

  const stopBridgeServerIfIdle = async (): Promise<boolean> => {
    const decision = decideBridgeStopIfIdle({
      isRunning: server !== undefined,
      activeLeases: sessions.size + explicitLeases,
      hasPendingIo: startPromise !== undefined || activeRequests > 0,
    });
    if (decision !== "StopBridge") return false;
    await stopBridgeServer();
    return true;
  };

  return {
    newBridgeToken: () => randomBytes(32).toString("hex"),
    registerBridgeSession,
    unregisterBridgeSession,
    acquireBridgeLease,
    releaseBridgeLease,
    activeLeaseCount: () => sessions.size + explicitLeases,
    startBridgeServer,
    stopBridgeServerIfIdle,
    stopBridgeServer,
  };
}

const defaultBridge = createBridgeServer();

export function newBridgeToken(): string {
  return defaultBridge.newBridgeToken();
}

export function registerBridgeSession(token: string, handlers: BridgeSessionHandlers): void {
  defaultBridge.registerBridgeSession(token, handlers);
}

export function unregisterBridgeSession(token: string): void {
  defaultBridge.unregisterBridgeSession(token);
}

export function acquireBridgeLease(): () => void {
  return defaultBridge.acquireBridgeLease();
}

export function releaseBridgeLease(): void {
  defaultBridge.releaseBridgeLease();
}

export function activeBridgeLeaseCount(): number {
  return defaultBridge.activeLeaseCount();
}

export function startBridgeServer(): Promise<{ url: string }> {
  return defaultBridge.startBridgeServer();
}

export function stopBridgeServerIfIdle(): Promise<boolean> {
  return defaultBridge.stopBridgeServerIfIdle();
}

export function stopBridgeServer(): Promise<void> {
  return defaultBridge.stopBridgeServer();
}
