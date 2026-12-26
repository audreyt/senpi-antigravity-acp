import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def is_le_add_succ_false(m: Nat, excess: Nat) -> {Nat.is_le(Nat.add(m, Nat.add(1n, excess)), m) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      is_le_add_succ_false(p, excess)

def L.aborted_dominates_all_errors(is_auth, is_rl):
  {==}

def L.auth_dominates_rate_limit_and_other(is_rl):
  {==}

def L.rate_limit_when_no_abort_or_auth():
  {==}

def L.other_when_no_flags():
  {==}

def L.auth_never_keeps_conversation():
  {==}

def L.other_never_keeps_conversation():
  {==}

def L.quota_hit_always_triggers_429(has_held, is_prefix, next_len, max_len):
  match has_held is_prefix:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def notice_is_hold(a: K.NoticeAction) -> Type:
  match a:
    case K.NoticeHold{}:
      Unit
    case _:
      Empty

def flush_not_hold(e: {K.NoticeFlush{} == K.NoticeHold{} : K.NoticeAction}) -> Empty:
  %Equal.sym(K.NoticeAction, K.NoticeFlush{}, K.NoticeHold{}, e) : {notice_is_hold(_) : Type}
  Unit{}

def ignore_not_hold(e: {K.NoticeIgnore{} == K.NoticeHold{} : K.NoticeAction}) -> Empty:
  %Equal.sym(K.NoticeAction, K.NoticeIgnore{}, K.NoticeHold{}, e) : {notice_is_hold(_) : Type}
  Unit{}

def L.overlong_notice_never_held(has_held, is_prefix, max_len, excess):
  match has_held is_prefix:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(max_len, Nat.add(1n, excess)), max_len), False{}, is_le_add_succ_false(max_len, excess)) : ({K.notice_step_eval(True{}, True{}, False{}, _) == K.NoticeHold{} : K.NoticeAction} -> Empty)
      e => flush_not_hold(e)
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(max_len, Nat.add(1n, excess)), max_len), False{}, is_le_add_succ_false(max_len, excess)) : ({K.notice_step_eval(False{}, True{}, False{}, _) == K.NoticeHold{} : K.NoticeAction} -> Empty)
      e => flush_not_hold(e)
    case True{} False{}:
      e => flush_not_hold(e)
    case False{} False{}:
      e => ignore_not_hold(e)

def L.wrong_path_always_404(auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  {==}

def L.unauthed_pre_always_401(m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  {==}

def L.unauthed_post_always_401(json_ok, rpc_valid, has_id, mm, tn_ok):
  {==}

def L.body_too_large_returns_413(auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  {==}

def L.non_int_id_never_matches_response(is_obj, has_id, matches):
  match is_obj has_id:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def L.unmatched_id_never_matches_response(is_obj, has_id, safe_int):
  match is_obj has_id safe_int:
    case False{} _ _:
      {==}
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}

def L.stdin_error_always_closes(st):
  {==}

def L.sub_append_never_exceeds_max(cur_len, add_len, max_len, excess, eq_sum):
  %Equal.sym(Nat, Nat.add(cur_len, add_len), Nat.add(max_len, Nat.add(1n, excess)), eq_sum) : {K.sub_verdict_of(Nat.is_le(_, max_len)) == K.SubOverflowCancel{} : K.SubAppendVerdict}
  %Equal.sym(Bool, Nat.is_le(Nat.add(max_len, Nat.add(1n, excess)), max_len), False{}, is_le_add_succ_false(max_len, excess)) : {K.sub_verdict_of(_) == K.SubOverflowCancel{} : K.SubAppendVerdict}
  {==}
