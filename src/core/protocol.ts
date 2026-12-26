import { assertBool, assertTag, nat } from "./host.ts";
import protocolKernel, {
  type BodyReadStatus,
  type ClientTransportState,
  type ErrClass,
  type HttpMethod,
  type McpMethod,
} from "./protocol.generated.mjs";

export { protocolKernel };

const ERR_CLASSES = ["ErrAborted", "ErrAuth", "ErrRateLimit", "ErrOther"] as const;
const NOTICE_ACTIONS = ["NoticeIgnore", "NoticeHold", "NoticeFlush", "NoticeTrigger429"] as const;
const HTTP_METHODS = ["HttpGet", "HttpPost", "HttpDelete", "HttpOther"] as const;
const BODY_READ_STATUSES = ["BodyNotRead", "BodyOk", "BodyTooLarge", "BodyAborted"] as const;
const MCP_METHODS = [
  "McpInit",
  "McpPingOrDiscover",
  "McpToolsList",
  "McpToolsCall",
  "McpUnknown",
] as const;
const HTTP_ROUTES = [
  "Route404",
  "Route401",
  "Route405",
  "Route204",
  "Route413",
  "RouteSilentDrop",
  "Route400Parse",
  "Route400Invalid",
  "Route202Notify",
  "RouteRpcResult",
  "RouteRpcToolsCall",
  "RouteRpcMethodNotFound",
] as const;
const RPC_FRAME_KINDS = [
  "FrameIgnore",
  "FrameMatchResponse",
  "FrameServerRequest",
  "FrameNotification",
] as const;
const CLIENT_TRANSPORT_STATES = ["ConnOpen", "ConnClosed"] as const;
const SUB_APPEND_VERDICTS = ["SubAccept", "SubOverflowCancel"] as const;

export type ErrClassTag = (typeof ERR_CLASSES)[number];
export type NoticeActionTag = (typeof NOTICE_ACTIONS)[number];
export type HttpMethodTag = (typeof HTTP_METHODS)[number];
export type BodyReadStatusTag = (typeof BODY_READ_STATUSES)[number];
export type McpMethodTag = (typeof MCP_METHODS)[number];
export type HttpRouteTag = (typeof HTTP_ROUTES)[number];
export type RpcFrameKindTag = (typeof RPC_FRAME_KINDS)[number];
export type ClientTransportStateTag = (typeof CLIENT_TRANSPORT_STATES)[number];
export type SubAppendVerdictTag = (typeof SUB_APPEND_VERDICTS)[number];

function toErrClass(tag: ErrClassTag): ErrClass {
  return { $: assertTag({ $: tag }, ERR_CLASSES, "protocol.errClass") };
}

function toHttpMethod(tag: HttpMethodTag): HttpMethod {
  return { $: assertTag({ $: tag }, HTTP_METHODS, "protocol.httpMethod") };
}

function toBodyReadStatus(tag: BodyReadStatusTag): BodyReadStatus {
  return { $: assertTag({ $: tag }, BODY_READ_STATUSES, "protocol.bodyReadStatus") };
}

function toMcpMethod(tag: McpMethodTag): McpMethod {
  return { $: assertTag({ $: tag }, MCP_METHODS, "protocol.mcpMethod") };
}

function toTransportState(tag: ClientTransportStateTag): ClientTransportState {
  return { $: assertTag({ $: tag }, CLIENT_TRANSPORT_STATES, "protocol.transportState") };
}

export function classifyError(
  isAborted: boolean,
  isAuth: boolean,
  isRateLimit: boolean,
): ErrClassTag {
  return assertTag(
    protocolKernel.classify_error(Boolean(isAborted), Boolean(isAuth), Boolean(isRateLimit)),
    ERR_CLASSES,
    "protocol.classifyError",
  );
}

export function keepConversationOnError(cls: ErrClassTag): boolean {
  return assertBool(
    protocolKernel.keep_conversation_on_error(toErrClass(cls)),
    "protocol.keepConversationOnError",
  );
}

export function stepNotice(
  hasHeld: boolean,
  isRetryPrefix: boolean,
  isQuotaHit: boolean,
  nextLen: number,
  maxLen: number,
): NoticeActionTag {
  return assertTag(
    protocolKernel.step_notice(
      Boolean(hasHeld),
      Boolean(isRetryPrefix),
      Boolean(isQuotaHit),
      nat(nextLen),
      nat(maxLen),
    ),
    NOTICE_ACTIONS,
    "protocol.stepNotice",
  );
}

export function routeBridgeHttp(
  pathOk: boolean,
  authOkPre: boolean,
  method: HttpMethodTag,
  bodyStatus: BodyReadStatusTag,
  authOkPost: boolean,
  jsonOk: boolean,
  rpcValid: boolean,
  hasId: boolean,
  mcpMethod: McpMethodTag,
  toolNameOk: boolean,
): HttpRouteTag {
  return assertTag(
    protocolKernel.route_bridge_http(
      Boolean(pathOk),
      Boolean(authOkPre),
      toHttpMethod(method),
      toBodyReadStatus(bodyStatus),
      Boolean(authOkPost),
      Boolean(jsonOk),
      Boolean(rpcValid),
      Boolean(hasId),
      toMcpMethod(mcpMethod),
      Boolean(toolNameOk),
    ),
    HTTP_ROUTES,
    "protocol.routeBridgeHttp",
  );
}

export function classifyJsonRpcFrame(
  isObject: boolean,
  hasMethod: boolean,
  hasId: boolean,
  idIsSafeInt: boolean,
  idMatchesPending: boolean,
): RpcFrameKindTag {
  return assertTag(
    protocolKernel.classify_jsonrpc_frame(
      Boolean(isObject),
      Boolean(hasMethod),
      Boolean(hasId),
      Boolean(idIsSafeInt),
      Boolean(idMatchesPending),
    ),
    RPC_FRAME_KINDS,
    "protocol.classifyJsonRpcFrame",
  );
}

export function onStdinError(state: ClientTransportStateTag): ClientTransportStateTag {
  return assertTag(
    protocolKernel.on_stdin_error(toTransportState(state)),
    CLIENT_TRANSPORT_STATES,
    "protocol.onStdinError",
  );
}

export function checkSubOutputAppend(
  curLen: number,
  addLen: number,
  maxLen: number,
): SubAppendVerdictTag {
  return assertTag(
    protocolKernel.check_sub_output_append(nat(curLen), nat(addLen), nat(maxLen)),
    SUB_APPEND_VERDICTS,
    "protocol.checkSubOutputAppend",
  );
}
