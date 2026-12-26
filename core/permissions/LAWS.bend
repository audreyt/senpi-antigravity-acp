import Base
import ./kernel.bend as K

def is_reject_outcome(o: K.PermOutcome) -> Bool:
  match o:
    case K.PickRejectOnce{}:
      True{}
    case K.PickRejectAlways{}:
      True{}
    case _:
      False{}

def is_allow_outcome(o: K.PermOutcome) -> Bool:
  match o:
    case K.PickAllowOnce{}:
      True{}
    case K.PickAllowAlways{}:
      True{}
    case _:
      False{}

def decision_allowed(d: K.PermDecision) -> Bool:
  match d:
    case K.MkPermDecision{a, _}:
      a

def decision_outcome(d: K.PermDecision) -> K.PermOutcome:
  match d:
    case K.MkPermDecision{_, o}:
      o

law sub_always_cancels_permission:
  for s_ok: Bool
  for turn_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {K.decide_permission(K.PermSubscription{}, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts) == K.MkPermDecision{False{}, K.PickCancel{}} : K.PermDecision}

law sub_refuses_all_active_tools:
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatActive{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}

law sub_refuses_all_pending_tools:
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatPending{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}

law terminal_status_always_ignored:
  for lane: K.PermLane
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(lane, upd, K.StatTerminal{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}

law allow_never_picks_reject:
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectOnce{} : K.PermOutcome}

law allow_never_picks_reject_always:
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectAlways{} : K.PermOutcome}

law deny_never_picks_allow:
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowOnce{} : K.PermOutcome}

law deny_never_picks_allow_always:
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowAlways{} : K.PermOutcome}

law missing_session_denies:
  for turn_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {decision_allowed(K.decide_permission(K.PermProvider{}, False{}, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}

law inactive_turn_denies:
  for s_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, False{}, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}

law missing_tool_call_id_denies:
  for s_ok: Bool
  for turn_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, False{}, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}

law unlisted_bridge_tool_denies:
  for s_ok: Bool
  for turn_ok: Bool
  for id_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, id_ok, False{}, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}

law nameless_execute_rejected:
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameNone{}, K.TitleBridgeCanonical{}, K.KindExecute{}, rb, ab, agree, tmatch) == False{} : Bool}

law invalid_raw_bag_rejected:
  for tk: K.TitleKind
  for ck: K.CallKind
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagInvalid{}, ab, agree, tmatch) == False{} : Bool}

law disagreeing_bags_rejected:
  for tk: K.TitleKind
  for ck: K.CallKind
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagValidHost{}, K.BagValidHost{}, False{}, tmatch) == False{} : Bool}

law tool_call_update_missing_bags_refused:
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatActive{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}

law provider_pending_call_mcp_tool_pre_bag_ignored:
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}

law provider_pending_update_call_mcp_tool_missing_bags_refused:
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancel{} : K.GuardVerdict}

law non_bridge_other_builtin_refused:
  for upd: K.UpdateKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameOther{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}

law harmless_builtin_allowed_in_provider:
  for upd: K.UpdateKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameHarmlessBuiltin{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardAllow{} : K.GuardVerdict}
