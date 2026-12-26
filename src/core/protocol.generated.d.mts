/** Runtime interface of core/protocol/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type ErrClass = Tag<"ErrAborted" | "ErrAuth" | "ErrRateLimit" | "ErrOther">;
export type NoticeKind = Tag<"NoticeNone" | "NoticeText" | "NoticeThinking">;
export type NoticeAction = Tag<"NoticeIgnore" | "NoticeHold" | "NoticeFlush" | "NoticeTrigger429">;
export type HttpMethod = Tag<"HttpGet" | "HttpPost" | "HttpDelete" | "HttpOther">;
export type BodyReadStatus = Tag<"BodyNotRead" | "BodyOk" | "BodyTooLarge" | "BodyAborted">;
export type McpMethod = Tag<
  "McpInit" | "McpPingOrDiscover" | "McpToolsList" | "McpToolsCall" | "McpUnknown"
>;
export type HttpRoute = Tag<
  | "Route404"
  | "Route401"
  | "Route405"
  | "Route204"
  | "Route413"
  | "RouteSilentDrop"
  | "Route400Parse"
  | "Route400Invalid"
  | "Route202Notify"
  | "RouteRpcResult"
  | "RouteRpcToolsCall"
  | "RouteRpcMethodNotFound"
>;
export type RpcFrameKind = Tag<
  "FrameIgnore" | "FrameMatchResponse" | "FrameServerRequest" | "FrameNotification"
>;
export type ClientTransportState = Tag<"ConnOpen" | "ConnClosed">;
export type SubAppendVerdict = Tag<"SubAccept" | "SubOverflowCancel">;

declare const kernel: {
  readonly classify_error: (
    is_aborted: boolean,
    is_auth: boolean,
    is_rate_limit: boolean,
  ) => ErrClass;
  readonly keep_conversation_on_error: (cls: ErrClass) => boolean;
  readonly notice_step_eval: (
    has_held: boolean,
    is_retry_prefix: boolean,
    is_quota_hit: boolean,
    fits_len: boolean,
  ) => NoticeAction;
  readonly step_notice: (
    has_held: boolean,
    is_retry_prefix: boolean,
    is_quota_hit: boolean,
    next_len: number,
    max_len: number,
  ) => NoticeAction;
  readonly route_bridge_rpc: (mcp_method: McpMethod, tool_name_ok: boolean) => HttpRoute;
  readonly route_bridge_body_ok: (
    auth_ok_post: boolean,
    json_ok: boolean,
    rpc_valid: boolean,
    has_id: boolean,
    mcp_method: McpMethod,
    tool_name_ok: boolean,
  ) => HttpRoute;
  readonly route_bridge_post: (
    body_status: BodyReadStatus,
    auth_ok_post: boolean,
    json_ok: boolean,
    rpc_valid: boolean,
    has_id: boolean,
    mcp_method: McpMethod,
    tool_name_ok: boolean,
  ) => HttpRoute;
  readonly route_bridge_http: (
    path_ok: boolean,
    auth_ok_pre: boolean,
    method: HttpMethod,
    body_status: BodyReadStatus,
    auth_ok_post: boolean,
    json_ok: boolean,
    rpc_valid: boolean,
    has_id: boolean,
    mcp_method: McpMethod,
    tool_name_ok: boolean,
  ) => HttpRoute;
  readonly classify_jsonrpc_frame: (
    is_object: boolean,
    has_method: boolean,
    has_id: boolean,
    id_is_safe_int: boolean,
    id_matches_pending: boolean,
  ) => RpcFrameKind;
  readonly on_stdin_error: (state: ClientTransportState) => ClientTransportState;
  readonly sub_verdict_of: (fits: boolean) => SubAppendVerdict;
  readonly check_sub_output_append: (
    cur_len: number,
    add_len: number,
    max_len: number,
  ) => SubAppendVerdict;
};

export default kernel;
