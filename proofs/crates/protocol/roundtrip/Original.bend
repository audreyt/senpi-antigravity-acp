import Base

# Error classification, retry notices, HTTP bridge routing, JSON-RPC framing, and subscription output cap.
type ErrClass is Data:
  ErrAborted{}
  ErrAuth{}
  ErrRateLimit{}
  ErrOther{}

type NoticeKind is Data:
  NoticeNone{}
  NoticeText{}
  NoticeThinking{}

type NoticeAction is Data:
  NoticeIgnore{}
  NoticeHold{}
  NoticeFlush{}
  NoticeTrigger429{}

type HttpMethod is Data:
  HttpGet{}
  HttpPost{}
  HttpDelete{}
  HttpOther{}

type BodyReadStatus is Data:
  BodyNotRead{}
  BodyOk{}
  BodyTooLarge{}
  BodyAborted{}

type McpMethod is Data:
  McpInit{}
  McpPingOrDiscover{}
  McpToolsList{}
  McpToolsCall{}
  McpUnknown{}

type HttpRoute is Data:
  Route404{}
  Route401{}
  Route405{}
  Route204{}
  Route413{}
  RouteSilentDrop{}
  Route400Parse{}
  Route400Invalid{}
  Route202Notify{}
  RouteRpcResult{}
  RouteRpcToolsCall{}
  RouteRpcMethodNotFound{}

type RpcFrameKind is Data:
  FrameIgnore{}
  FrameMatchResponse{}
  FrameServerRequest{}
  FrameNotification{}

type ClientTransportState is Data:
  ConnOpen{}
  ConnClosed{}

type SubAppendVerdict is Data:
  SubAccept{}
  SubOverflowCancel{}

# M8: strict precedence ErrAborted > ErrAuth > ErrRateLimit > ErrOther.
def classify_error(is_aborted: Bool, is_auth: Bool, is_rate_limit: Bool) -> ErrClass:
  match is_aborted is_auth is_rate_limit:
    case True{} _ _:
      ErrAborted{}
    case False{} True{} _:
      ErrAuth{}
    case False{} False{} True{}:
      ErrRateLimit{}
    case False{} False{} False{}:
      ErrOther{}

def keep_conversation_on_error(cls: ErrClass) -> Bool:
  match cls:
    case ErrAborted{}:
      True{}
    case ErrRateLimit{}:
      True{}
    case ErrAuth{}:
      False{}
    case ErrOther{}:
      False{}

def notice_step_eval(has_held: Bool, is_retry_prefix: Bool, is_quota_hit: Bool, fits_len: Bool) -> NoticeAction:
  match has_held is_retry_prefix is_quota_hit fits_len:
    case _ _ True{} _:
      NoticeTrigger429{}
    case _ True{} False{} True{}:
      NoticeHold{}
    case _ True{} False{} False{}:
      NoticeFlush{}
    case True{} False{} False{} _:
      NoticeFlush{}
    case False{} False{} False{} _:
      NoticeIgnore{}

# N2: bounded retry-notice buffering; quota exhaustion always triggers 429 immediately.
def step_notice(has_held: Bool, is_retry_prefix: Bool, is_quota_hit: Bool, next_len: Nat, max_len: Nat) -> NoticeAction:
  notice_step_eval(has_held, is_retry_prefix, is_quota_hit, Nat.is_le(next_len, max_len))

def route_bridge_rpc(mcp_method: McpMethod, tool_name_ok: Bool) -> HttpRoute:
  match mcp_method:
    case McpInit{}:
      RouteRpcResult{}
    case McpPingOrDiscover{}:
      RouteRpcResult{}
    case McpToolsList{}:
      RouteRpcResult{}
    case McpToolsCall{}:
      match tool_name_ok:
        case True{}:
          RouteRpcToolsCall{}
        case False{}:
          Route400Invalid{}
    case McpUnknown{}:
      RouteRpcMethodNotFound{}

def route_bridge_body_ok(auth_ok_post: Bool, json_ok: Bool, rpc_valid: Bool, has_id: Bool, mcp_method: McpMethod, tool_name_ok: Bool) -> HttpRoute:
  match auth_ok_post json_ok rpc_valid has_id:
    case False{} _ _ _:
      Route401{}
    case True{} False{} _ _:
      Route400Parse{}
    case True{} True{} False{} _:
      Route400Invalid{}
    case True{} True{} True{} False{}:
      Route202Notify{}
    case True{} True{} True{} True{}:
      route_bridge_rpc(mcp_method, tool_name_ok)

def route_bridge_post(body_status: BodyReadStatus, auth_ok_post: Bool, json_ok: Bool, rpc_valid: Bool, has_id: Bool, mcp_method: McpMethod, tool_name_ok: Bool) -> HttpRoute:
  match body_status:
    case BodyNotRead{}:
      Route400Invalid{}
    case BodyAborted{}:
      RouteSilentDrop{}
    case BodyTooLarge{}:
      Route413{}
    case BodyOk{}:
      route_bridge_body_ok(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok)

# Bridge HTTP route order: 404 > 401 (pre-body) > 405/204 > body > 413/drop > 401 (post-body) > 400 > 202 > RPC.
def route_bridge_http(path_ok: Bool, auth_ok_pre: Bool, method: HttpMethod, body_status: BodyReadStatus, auth_ok_post: Bool, json_ok: Bool, rpc_valid: Bool, has_id: Bool, mcp_method: McpMethod, tool_name_ok: Bool) -> HttpRoute:
  match path_ok auth_ok_pre method:
    case False{} _ _:
      Route404{}
    case True{} False{} _:
      Route401{}
    case True{} True{} HttpGet{}:
      Route405{}
    case True{} True{} HttpDelete{}:
      Route204{}
    case True{} True{} HttpOther{}:
      Route405{}
    case True{} True{} HttpPost{}:
      route_bridge_post(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok)

# P1.7: response IDs must be strict safe integers matching a pending request.
def classify_jsonrpc_frame(is_object: Bool, has_method: Bool, has_id: Bool, id_is_safe_int: Bool, id_matches_pending: Bool) -> RpcFrameKind:
  match is_object has_method:
    case False{} _:
      FrameIgnore{}
    case True{} True{}:
      match has_id:
        case True{}:
          FrameServerRequest{}
        case False{}:
          FrameNotification{}
    case True{} False{}:
      match has_id id_is_safe_int id_matches_pending:
        case True{} True{} True{}:
          FrameMatchResponse{}
        case _ _ _:
          FrameIgnore{}

# P1.8: stdin errors always close the transport.
def on_stdin_error(state: ClientTransportState) -> ClientTransportState:
  ConnClosed{}

def sub_verdict_of(fits: Bool) -> SubAppendVerdict:
  match fits:
    case True{}:
      SubAccept{}
    case False{}:
      SubOverflowCancel{}

# SUB3: pre-concat output cap prevents unbounded buffering.
def check_sub_output_append(cur_len: Nat, add_len: Nat, max_len: Nat) -> SubAppendVerdict:
  sub_verdict_of(Nat.is_le(Nat.add(cur_len, add_len), max_len))
