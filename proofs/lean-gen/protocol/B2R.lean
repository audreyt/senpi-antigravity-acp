import Std

namespace B2R

inductive ErrClass where
  | ErrAborted : ErrClass
  | ErrAuth : ErrClass
  | ErrRateLimit : ErrClass
  | ErrOther : ErrClass

inductive NoticeAction where
  | NoticeIgnore : NoticeAction
  | NoticeHold : NoticeAction
  | NoticeFlush : NoticeAction
  | NoticeTrigger429 : NoticeAction

inductive McpMethod where
  | McpInit : McpMethod
  | McpPingOrDiscover : McpMethod
  | McpToolsList : McpMethod
  | McpToolsCall : McpMethod
  | McpUnknown : McpMethod

inductive HttpRoute where
  | Route404 : HttpRoute
  | Route401 : HttpRoute
  | Route405 : HttpRoute
  | Route204 : HttpRoute
  | Route413 : HttpRoute
  | RouteSilentDrop : HttpRoute
  | Route400Parse : HttpRoute
  | Route400Invalid : HttpRoute
  | Route202Notify : HttpRoute
  | RouteRpcResult : HttpRoute
  | RouteRpcToolsCall : HttpRoute
  | RouteRpcMethodNotFound : HttpRoute

inductive BodyReadStatus where
  | BodyNotRead : BodyReadStatus
  | BodyOk : BodyReadStatus
  | BodyTooLarge : BodyReadStatus
  | BodyAborted : BodyReadStatus

inductive HttpMethod where
  | HttpGet : HttpMethod
  | HttpPost : HttpMethod
  | HttpDelete : HttpMethod
  | HttpOther : HttpMethod

inductive RpcFrameKind where
  | FrameIgnore : RpcFrameKind
  | FrameMatchResponse : RpcFrameKind
  | FrameServerRequest : RpcFrameKind
  | FrameNotification : RpcFrameKind

inductive ClientTransportState where
  | ConnOpen : ClientTransportState
  | ConnClosed : ClientTransportState

inductive SubAppendVerdict where
  | SubAccept : SubAppendVerdict
  | SubOverflowCancel : SubAppendVerdict

def classify_error (is_aborted : Bool) (is_auth : Bool) (is_rate_limit : Bool) : ErrClass :=
  (match is_aborted with | true => ErrClass.ErrAborted | false => (match is_auth with | true => ErrClass.ErrAuth | false => (match is_rate_limit with | true => ErrClass.ErrRateLimit | false => ErrClass.ErrOther)))

def keep_conversation_on_error (cls : ErrClass) : Bool :=
  (match cls with | ErrClass.ErrAborted => true | ErrClass.ErrRateLimit => true | ErrClass.ErrAuth => false | ErrClass.ErrOther => false)

def notice_step_eval (has_held : Bool) (is_retry_prefix : Bool) (is_quota_hit : Bool) (fits_len : Bool) : NoticeAction :=
  (match has_held with | true => (match is_retry_prefix with | true => (match is_quota_hit with | true => NoticeAction.NoticeTrigger429 | false => (match fits_len with | true => NoticeAction.NoticeHold | false => NoticeAction.NoticeFlush)) | false => (match is_quota_hit with | true => NoticeAction.NoticeTrigger429 | false => NoticeAction.NoticeFlush)) | false => (match is_retry_prefix with | true => (match is_quota_hit with | true => NoticeAction.NoticeTrigger429 | false => (match fits_len with | true => NoticeAction.NoticeHold | false => NoticeAction.NoticeFlush)) | false => (match is_quota_hit with | true => NoticeAction.NoticeTrigger429 | false => NoticeAction.NoticeIgnore)))

def step_notice (has_held : Bool) (is_retry_prefix : Bool) (is_quota_hit : Bool) (next_len : Nat) (max_len : Nat) : NoticeAction :=
  (notice_step_eval has_held is_retry_prefix is_quota_hit (Nat.ble next_len max_len))

def route_bridge_rpc (mcp_method : McpMethod) (tool_name_ok : Bool) : HttpRoute :=
  (match mcp_method with | McpMethod.McpInit => HttpRoute.RouteRpcResult | McpMethod.McpPingOrDiscover => HttpRoute.RouteRpcResult | McpMethod.McpToolsList => HttpRoute.RouteRpcResult | McpMethod.McpToolsCall => (match tool_name_ok with | true => HttpRoute.RouteRpcToolsCall | false => HttpRoute.Route400Invalid) | McpMethod.McpUnknown => HttpRoute.RouteRpcMethodNotFound)

def route_bridge_body_ok (auth_ok_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mcp_method : McpMethod) (tool_name_ok : Bool) : HttpRoute :=
  (match auth_ok_post with | false => HttpRoute.Route401 | true => (match json_ok with | false => HttpRoute.Route400Parse | true => (match rpc_valid with | false => HttpRoute.Route400Invalid | true => (match has_id with | false => HttpRoute.Route202Notify | true => (route_bridge_rpc mcp_method tool_name_ok)))))

def route_bridge_post (body_status : BodyReadStatus) (auth_ok_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mcp_method : McpMethod) (tool_name_ok : Bool) : HttpRoute :=
  (match body_status with | BodyReadStatus.BodyNotRead => HttpRoute.Route400Invalid | BodyReadStatus.BodyAborted => HttpRoute.RouteSilentDrop | BodyReadStatus.BodyTooLarge => HttpRoute.Route413 | BodyReadStatus.BodyOk => (route_bridge_body_ok auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok))

def route_bridge_http (path_ok : Bool) (auth_ok_pre : Bool) (method : HttpMethod) (body_status : BodyReadStatus) (auth_ok_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mcp_method : McpMethod) (tool_name_ok : Bool) : HttpRoute :=
  (match path_ok with | false => HttpRoute.Route404 | true => (match auth_ok_pre with | false => HttpRoute.Route401 | true => (match method with | HttpMethod.HttpGet => HttpRoute.Route405 | HttpMethod.HttpDelete => HttpRoute.Route204 | HttpMethod.HttpOther => HttpRoute.Route405 | HttpMethod.HttpPost => (route_bridge_post body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok))))

def classify_jsonrpc_frame (is_object : Bool) (has_method : Bool) (has_id : Bool) (id_is_safe_int : Bool) (id_matches_pending : Bool) : RpcFrameKind :=
  (match is_object with | false => RpcFrameKind.FrameIgnore | true => (match has_method with | true => (match has_id with | true => RpcFrameKind.FrameServerRequest | false => RpcFrameKind.FrameNotification) | false => (match has_id with | true => (match id_is_safe_int with | true => (match id_matches_pending with | true => RpcFrameKind.FrameMatchResponse | _ => RpcFrameKind.FrameIgnore) | _ => RpcFrameKind.FrameIgnore) | _ => RpcFrameKind.FrameIgnore)))

def on_stdin_error (state : ClientTransportState) : ClientTransportState :=
  ClientTransportState.ConnClosed

def sub_verdict_of (fits : Bool) : SubAppendVerdict :=
  (match fits with | true => SubAppendVerdict.SubAccept | false => SubAppendVerdict.SubOverflowCancel)

def check_sub_output_append (cur_len : Nat) (add_len : Nat) (max_len : Nat) : SubAppendVerdict :=
  (sub_verdict_of (Nat.ble (cur_len + add_len) max_len))

theorem law_aborted_dominates_all_errors (is_auth : Bool) (is_rl : Bool) :
    (((classify_error true is_auth is_rl) : ErrClass) = ErrClass.ErrAborted) := by
  cases is_auth
  all_goals cases is_rl
  all_goals try simp [classify_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_auth_dominates_rate_limit_and_other (is_rl : Bool) :
    (((classify_error false true is_rl) : ErrClass) = ErrClass.ErrAuth) := by
  cases is_rl
  all_goals try simp [classify_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_rate_limit_when_no_abort_or_auth :
    (((classify_error false false true) : ErrClass) = ErrClass.ErrRateLimit) := by
  try simp [classify_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_other_when_no_flags :
    (((classify_error false false false) : ErrClass) = ErrClass.ErrOther) := by
  try simp [classify_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_auth_never_keeps_conversation :
    (((keep_conversation_on_error ErrClass.ErrAuth) : Bool) = false) := by
  try simp [keep_conversation_on_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_other_never_keeps_conversation :
    (((keep_conversation_on_error ErrClass.ErrOther) : Bool) = false) := by
  try simp [keep_conversation_on_error]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_quota_hit_always_triggers_429 (has_held : Bool) (is_prefix : Bool) (next_len : Nat) (max_len : Nat) :
    (((step_notice has_held is_prefix true next_len max_len) : NoticeAction) = NoticeAction.NoticeTrigger429) := by
  cases has_held
  all_goals cases is_prefix
  all_goals try simp [notice_step_eval, step_notice]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_overlong_notice_never_held (has_held : Bool) (is_prefix : Bool) (max_len : Nat) (excess : Nat) :
    (((step_notice has_held is_prefix false (max_len + ((1 : Nat) + excess)) max_len) : NoticeAction) ≠ NoticeAction.NoticeHold) := by
  cases has_held
  all_goals cases is_prefix
  all_goals try simp [notice_step_eval, step_notice, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_wrong_path_always_404 (auth_pre : Bool) (m : HttpMethod) (bs : BodyReadStatus) (auth_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mm : McpMethod) (tn_ok : Bool) :
    (((route_bridge_http false auth_pre m bs auth_post json_ok rpc_valid has_id mm tn_ok) : HttpRoute) = HttpRoute.Route404) := by
  cases auth_pre
  all_goals cases m
  all_goals cases bs
  all_goals cases auth_post
  all_goals try simp [route_bridge_rpc, route_bridge_body_ok, route_bridge_post, route_bridge_http]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_unauthed_pre_always_401 (m : HttpMethod) (bs : BodyReadStatus) (auth_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mm : McpMethod) (tn_ok : Bool) :
    (((route_bridge_http true false m bs auth_post json_ok rpc_valid has_id mm tn_ok) : HttpRoute) = HttpRoute.Route401) := by
  cases m
  all_goals cases bs
  all_goals cases auth_post
  all_goals cases json_ok
  all_goals try simp [route_bridge_rpc, route_bridge_body_ok, route_bridge_post, route_bridge_http]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_unauthed_post_always_401 (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mm : McpMethod) (tn_ok : Bool) :
    (((route_bridge_http true true HttpMethod.HttpPost BodyReadStatus.BodyOk false json_ok rpc_valid has_id mm tn_ok) : HttpRoute) = HttpRoute.Route401) := by
  cases json_ok
  all_goals cases rpc_valid
  all_goals cases has_id
  all_goals cases mm
  all_goals try simp [route_bridge_rpc, route_bridge_body_ok, route_bridge_post, route_bridge_http]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_body_too_large_returns_413 (auth_post : Bool) (json_ok : Bool) (rpc_valid : Bool) (has_id : Bool) (mm : McpMethod) (tn_ok : Bool) :
    (((route_bridge_http true true HttpMethod.HttpPost BodyReadStatus.BodyTooLarge auth_post json_ok rpc_valid has_id mm tn_ok) : HttpRoute) = HttpRoute.Route413) := by
  cases auth_post
  all_goals cases json_ok
  all_goals cases rpc_valid
  all_goals cases has_id
  all_goals cases tn_ok
  all_goals try simp [route_bridge_rpc, route_bridge_body_ok, route_bridge_post, route_bridge_http]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_non_int_id_never_matches_response (is_obj : Bool) (has_id : Bool) (v : Bool) :
    (((classify_jsonrpc_frame is_obj false has_id false v) : RpcFrameKind) = RpcFrameKind.FrameIgnore) := by
  cases is_obj
  all_goals cases has_id
  all_goals cases v
  all_goals try simp [classify_jsonrpc_frame]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_unmatched_id_never_matches_response (is_obj : Bool) (has_id : Bool) (safe_int : Bool) :
    (((classify_jsonrpc_frame is_obj false has_id safe_int false) : RpcFrameKind) = RpcFrameKind.FrameIgnore) := by
  cases is_obj
  all_goals cases has_id
  all_goals cases safe_int
  all_goals try simp [classify_jsonrpc_frame]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_stdin_error_always_closes (st : ClientTransportState) :
    (((on_stdin_error st) : ClientTransportState) = ClientTransportState.ConnClosed) := by
  try simp [on_stdin_error]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_sub_append_never_exceeds_max (cur_len : Nat) (add_len : Nat) (max_len : Nat) (excess : Nat) (h_0 : (((cur_len + add_len) : Nat) = (max_len + ((1 : Nat) + excess)))) :
    (((check_sub_output_append cur_len add_len max_len) : SubAppendVerdict) = SubAppendVerdict.SubOverflowCancel) := by
  try simp [sub_verdict_of, check_sub_output_append] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_aborted_dominates_all_errors
#print axioms B2R.law_auth_dominates_rate_limit_and_other
#print axioms B2R.law_rate_limit_when_no_abort_or_auth
#print axioms B2R.law_other_when_no_flags
#print axioms B2R.law_auth_never_keeps_conversation
#print axioms B2R.law_other_never_keeps_conversation
#print axioms B2R.law_quota_hit_always_triggers_429
#print axioms B2R.law_overlong_notice_never_held
#print axioms B2R.law_wrong_path_always_404
#print axioms B2R.law_unauthed_pre_always_401
#print axioms B2R.law_unauthed_post_always_401
#print axioms B2R.law_body_too_large_returns_413
#print axioms B2R.law_non_int_id_never_matches_response
#print axioms B2R.law_unmatched_id_never_matches_response
#print axioms B2R.law_stdin_error_always_closes
#print axioms B2R.law_sub_append_never_exceeds_max
