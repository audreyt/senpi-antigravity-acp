import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.sub_always_cancels_permission(s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  {==}

def L.sub_refuses_all_active_tools(upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  match upd:
    case K.UpdToolCall{}:
      {==}
    case K.UpdToolCallUpdate{}:
      {==}

def L.sub_refuses_all_pending_tools(upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  match upd:
    case K.UpdToolCall{}:
      {==}
    case K.UpdToolCallUpdate{}:
      {==}

def L.terminal_status_always_ignored(lane, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  match lane upd:
    case K.PermSubscription{} K.UpdToolCall{}:
      {==}
    case K.PermSubscription{} K.UpdToolCallUpdate{}:
      {==}
    case K.PermProvider{} K.UpdToolCall{}:
      {==}
    case K.PermProvider{} K.UpdToolCallUpdate{}:
      {==}

def outcome_is_reject_once(o: K.PermOutcome) -> Type:
  match o:
    case K.PickRejectOnce{}:
      Unit
    case _:
      Empty

def outcome_is_reject_always(o: K.PermOutcome) -> Type:
  match o:
    case K.PickRejectAlways{}:
      Unit
    case _:
      Empty

def outcome_is_allow_once(o: K.PermOutcome) -> Type:
  match o:
    case K.PickAllowOnce{}:
      Unit
    case _:
      Empty

def outcome_is_allow_always(o: K.PermOutcome) -> Type:
  match o:
    case K.PickAllowAlways{}:
      Unit
    case _:
      Empty

def not_eq_ro_ao(e: {K.PickAllowOnce{} == K.PickRejectOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickAllowOnce{}, K.PickRejectOnce{}, e) : {outcome_is_reject_once(_) : Type}
  Unit{}

def not_eq_ro_aa(e: {K.PickAllowAlways{} == K.PickRejectOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickAllowAlways{}, K.PickRejectOnce{}, e) : {outcome_is_reject_once(_) : Type}
  Unit{}

def not_eq_ro_cn(e: {K.PickCancel{} == K.PickRejectOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickCancel{}, K.PickRejectOnce{}, e) : {outcome_is_reject_once(_) : Type}
  Unit{}

def not_eq_ra_ao(e: {K.PickAllowOnce{} == K.PickRejectAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickAllowOnce{}, K.PickRejectAlways{}, e) : {outcome_is_reject_always(_) : Type}
  Unit{}

def not_eq_ra_aa(e: {K.PickAllowAlways{} == K.PickRejectAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickAllowAlways{}, K.PickRejectAlways{}, e) : {outcome_is_reject_always(_) : Type}
  Unit{}

def not_eq_ra_cn(e: {K.PickCancel{} == K.PickRejectAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickCancel{}, K.PickRejectAlways{}, e) : {outcome_is_reject_always(_) : Type}
  Unit{}

def not_eq_ao_ro(e: {K.PickRejectOnce{} == K.PickAllowOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickRejectOnce{}, K.PickAllowOnce{}, e) : {outcome_is_allow_once(_) : Type}
  Unit{}

def not_eq_ao_ra(e: {K.PickRejectAlways{} == K.PickAllowOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickRejectAlways{}, K.PickAllowOnce{}, e) : {outcome_is_allow_once(_) : Type}
  Unit{}

def not_eq_ao_cn(e: {K.PickCancel{} == K.PickAllowOnce{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickCancel{}, K.PickAllowOnce{}, e) : {outcome_is_allow_once(_) : Type}
  Unit{}

def not_eq_aa_ro(e: {K.PickRejectOnce{} == K.PickAllowAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickRejectOnce{}, K.PickAllowAlways{}, e) : {outcome_is_allow_always(_) : Type}
  Unit{}

def not_eq_aa_ra(e: {K.PickRejectAlways{} == K.PickAllowAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickRejectAlways{}, K.PickAllowAlways{}, e) : {outcome_is_allow_always(_) : Type}
  Unit{}

def not_eq_aa_cn(e: {K.PickCancel{} == K.PickAllowAlways{} : K.PermOutcome}) -> Empty:
  %Equal.sym(K.PermOutcome, K.PickCancel{}, K.PickAllowAlways{}, e) : {outcome_is_allow_always(_) : Type}
  Unit{}

def L.allow_never_picks_reject(a1, a2, r1, r2):
  match a1 a2:
    case True{} True{}:
      e => not_eq_ro_ao(e)
    case True{} False{}:
      e => not_eq_ro_ao(e)
    case False{} True{}:
      e => not_eq_ro_aa(e)
    case False{} False{}:
      e => not_eq_ro_cn(e)

def L.allow_never_picks_reject_always(a1, a2, r1, r2):
  match a1 a2:
    case True{} True{}:
      e => not_eq_ra_ao(e)
    case True{} False{}:
      e => not_eq_ra_ao(e)
    case False{} True{}:
      e => not_eq_ra_aa(e)
    case False{} False{}:
      e => not_eq_ra_cn(e)

def L.deny_never_picks_allow(a1, a2, r1, r2):
  match a1 a2 r1 r2:
    case _ _ True{} True{}:
      e => not_eq_ao_ro(e)
    case _ _ True{} False{}:
      e => not_eq_ao_ro(e)
    case _ _ False{} True{}:
      e => not_eq_ao_ra(e)
    case _ _ False{} False{}:
      e => not_eq_ao_cn(e)

def L.deny_never_picks_allow_always(a1, a2, r1, r2):
  match a1 a2 r1 r2:
    case _ _ True{} True{}:
      e => not_eq_aa_ro(e)
    case _ _ True{} False{}:
      e => not_eq_aa_ro(e)
    case _ _ False{} True{}:
      e => not_eq_aa_ra(e)
    case _ _ False{} False{}:
      e => not_eq_aa_cn(e)

def L.missing_session_denies(turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  {==}

def L.inactive_turn_denies(s_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  match s_ok:
    case True{}:
      {==}
    case False{}:
      {==}

def L.missing_tool_call_id_denies(s_ok, turn_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  match s_ok turn_ok:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.unlisted_bridge_tool_denies(s_ok, turn_ok, id_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  match s_ok turn_ok id_ok:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.nameless_execute_rejected(rb, ab, agree, tmatch):
  {==}

def L.invalid_raw_bag_rejected(tk, ck, ab, agree, tmatch):
  {==}

def L.disagreeing_bags_rejected(tk, ck, tmatch):
  {==}

def L.tool_call_update_missing_bags_refused(tk, ck, agree, tmatch, allow_ok):
  match allow_ok:
    case True{}:
      {==}
    case False{}:
      {==}

def L.provider_pending_call_mcp_tool_pre_bag_ignored(tk, ck, agree, tmatch, allow_ok):
  {==}

def L.provider_pending_update_call_mcp_tool_missing_bags_refused(tk, ck, agree, tmatch, allow_ok):
  match allow_ok:
    case True{}:
      {==}
    case False{}:
      {==}

def L.non_bridge_other_builtin_refused(upd, tk, ck, rb, ab, agree, tmatch, allow_ok):
  match upd allow_ok:
    case K.UpdToolCall{} True{}:
      {==}
    case K.UpdToolCall{} False{}:
      {==}
    case K.UpdToolCallUpdate{} True{}:
      {==}
    case K.UpdToolCallUpdate{} False{}:
      {==}

def L.harmless_builtin_allowed_in_provider(upd, tk, ck, rb, ab, agree, tmatch, allow_ok):
  match upd:
    case K.UpdToolCall{}:
      {==}
    case K.UpdToolCallUpdate{}:
      {==}
