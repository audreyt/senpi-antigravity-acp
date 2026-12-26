import Base
import ./kernel.bend as K

law aborted_dominates_all_errors:
  for is_auth: Bool
  for is_rl: Bool
  {K.classify_error(True{}, is_auth, is_rl) == K.ErrAborted{} : K.ErrClass}

law auth_dominates_rate_limit_and_other:
  for is_rl: Bool
  {K.classify_error(False{}, True{}, is_rl) == K.ErrAuth{} : K.ErrClass}

law rate_limit_when_no_abort_or_auth:
  {K.classify_error(False{}, False{}, True{}) == K.ErrRateLimit{} : K.ErrClass}

law other_when_no_flags:
  {K.classify_error(False{}, False{}, False{}) == K.ErrOther{} : K.ErrClass}

law auth_never_keeps_conversation:
  {K.keep_conversation_on_error(K.ErrAuth{}) == False{} : Bool}

law other_never_keeps_conversation:
  {K.keep_conversation_on_error(K.ErrOther{}) == False{} : Bool}

law quota_hit_always_triggers_429:
  for has_held: Bool
  for is_prefix: Bool
  for next_len: Nat
  for max_len: Nat
  {K.step_notice(has_held, is_prefix, True{}, next_len, max_len) == K.NoticeTrigger429{} : K.NoticeAction}

law overlong_notice_never_held:
  for has_held: Bool
  for is_prefix: Bool
  for +max_len: Nat
  for excess: Nat
  {K.step_notice(has_held, is_prefix, False{}, Nat.add(max_len, Nat.add(1n, excess)), max_len) != K.NoticeHold{} : K.NoticeAction}

law wrong_path_always_404:
  for auth_pre: Bool
  for m: K.HttpMethod
  for bs: K.BodyReadStatus
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(False{}, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route404{} : K.HttpRoute}

law unauthed_pre_always_401:
  for m: K.HttpMethod
  for bs: K.BodyReadStatus
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, False{}, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}

law unauthed_post_always_401:
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyOk{}, False{}, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}

law body_too_large_returns_413:
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyTooLarge{}, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route413{} : K.HttpRoute}

law non_int_id_never_matches_response:
  for is_obj: Bool
  for has_id: Bool
  for matches: Bool
  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, False{}, matches) == K.FrameIgnore{} : K.RpcFrameKind}

law unmatched_id_never_matches_response:
  for is_obj: Bool
  for has_id: Bool
  for safe_int: Bool
  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, safe_int, False{}) == K.FrameIgnore{} : K.RpcFrameKind}

law stdin_error_always_closes:
  for st: K.ClientTransportState
  {K.on_stdin_error(st) == K.ConnClosed{} : K.ClientTransportState}

law sub_append_never_exceeds_max:
  for cur_len: Nat
  for add_len: Nat
  for +max_len: Nat
  for excess: Nat
  for e: {Nat.add(cur_len, add_len) == Nat.add(max_len, Nat.add(1n, excess)) : Nat}
  {K.check_sub_output_append(cur_len, add_len, max_len) == K.SubOverflowCancel{} : K.SubAppendVerdict}
