import Base
import ./kernel.bend as K

def is_delta_decision(d: K.ContDecision) -> Bool:
  match d:
    case K.ContDeltaIdle{}:
      True{}
    case _:
      False{}

def is_idle_phase(p: K.SessPhase) -> Bool:
  match p:
    case K.PhaseIdle{}:
      True{}
    case _:
      False{}

law delta_implies_idle_phase:
  for +p: K.SessPhase
  for hb: Bool
  for hm: Bool
  for nb: Bool
  for h: {is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}
  {is_idle_phase(p) == True{} : Bool}

law delta_implies_dispatchable:
  for +p: K.SessPhase
  for hb: Bool
  for hm: Bool
  for nb: Bool
  for h: {is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}
  {K.can_dispatch_prompt(p) == True{} : Bool}

law active_never_dispatches:
  {K.can_dispatch_prompt(K.PhaseActive{}) == False{} : Bool}

law parked_never_dispatches:
  {K.can_dispatch_prompt(K.PhaseParked{}) == False{} : Bool}

law detaching_never_dispatches:
  {K.can_dispatch_prompt(K.PhaseDetaching{}) == False{} : Bool}

law dispatch_begin_matches_can_dispatch:
  for +p: K.SessPhase
  {K.turn_transition_allowed(K.step_turn_phase(p, K.TurnBeginDispatch{})) == K.can_dispatch_prompt(p) : Bool}

law dispatch_begin_sets_turn_active:
  for +p: K.SessPhase
  for h: {K.can_dispatch_prompt(p) == True{} : Bool}
  {K.turn_transition_active(K.step_turn_phase(p, K.TurnBeginDispatch{})) == True{} : Bool}

law dispatch_begin_active_refused:
  {K.turn_transition_allowed(K.step_turn_phase(K.PhaseActive{}, K.TurnBeginDispatch{})) == False{} : Bool}

law cancel_always_clears_turn_active:
  for +p: K.SessPhase
  {K.turn_transition_active(K.step_turn_phase(p, K.TurnEndOrCancel{})) == False{} : Bool}

law mixed_results_always_detach_first:
  for tc: Bool
  for cc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixPartial{}, tc, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}

law tools_change_detaches_parked:
  for cc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, True{}, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}

law controls_change_detaches_parked:
  for tc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, tc, True{}, sc) == K.ResDetachFirst{} : K.ToolResAction}

law system_prompt_alone_keeps_parked:
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, False{}, False{}, sc) == K.ResReplyParked{} : K.ToolResAction}

law abort_mid_detach_stays_private:
  for aborted: Bool
  {K.call_is_detached_visible(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{})) == False{} : Bool}

law finish_detach_publishes_aborted:
  for aborted: Bool
  {K.step_call_state(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{}), K.EvFinishDetach{}) == K.CallAborted{} : K.CallState}

law finish_detach_publishes_detached:
  {K.step_call_state(K.CallDetaching{False{}}, K.EvFinishDetach{}) == K.CallDetached{} : K.CallState}

law compaction_blocks_binding:
  for rest: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrCompaction{}, rest}) == K.BindNone{} : K.BindLookup}

law corrupt_binding_fails_closed:
  for rest: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrBindingCorrupt{}, rest}) == K.BindNone{} : K.BindLookup}

law non_idle_never_evicted:
  for +p: K.SessPhase
  for pending: Bool
  for h: {is_idle_phase(p) == False{} : Bool}
  {K.is_evictable(p, pending) == False{} : Bool}

law remove_gen_mismatch_preserves:
  for +exp: Nat
  for gap: Nat
  for live: Bool
  for in_use: Bool
  {K.decide_workspace_remove(exp, Nat.add(exp, Nat.add(1n, gap)), live, in_use) == K.PreserveGenMismatch{} : K.CleanupDecision}

law remove_live_owner_preserves:
  for +gen: Nat
  for in_use: Bool
  {K.decide_workspace_remove(gen, gen, True{}, in_use) == K.PreserveLiveOwner{} : K.CleanupDecision}

law prune_gen_mismatch_preserves:
  for +exp: Nat
  for gap: Nat
  for live: Bool
  for expired: Bool
  {K.decide_workspace_prune(exp, Nat.add(exp, Nat.add(1n, gap)), live, expired) == K.PreserveGenMismatch{} : K.CleanupDecision}

law prune_live_owner_preserves:
  for +gen: Nat
  for expired: Bool
  {K.decide_workspace_prune(gen, gen, True{}, expired) == K.PreserveLiveOwner{} : K.CleanupDecision}

law active_lease_blocks_bridge_stop:
  for running: Bool
  for rest: Nat
  for io: Bool
  {K.decide_bridge_stop_if_idle(K.MkBridgeState{running, Nat.add(1n, rest), io}) == K.KeepBridge{} : K.BridgeStopDecision}

law idle_bridge_with_zero_leases_stops:
  {K.decide_bridge_stop_if_idle(K.MkBridgeState{True{}, 0n, False{}}) == K.StopBridge{} : K.BridgeStopDecision}

law host_shutdown_never_closes_other_owner_gt:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, Nat.add(owner, Nat.add(1n, gap)), sid) == K.KeepSession{} : K.ShutdownAction}

law host_shutdown_never_closes_other_owner_lt:
  for +reg: K.HostReg
  for +sid: Nat
  for +other: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, other, sid) == K.KeepSession{} : K.ShutdownAction}

law host_shutdown_never_closes_unowned:
  for +reg: K.HostReg
  for +sid: Nat
  for closing: Nat
  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, closing, sid) == K.KeepSession{} : K.ShutdownAction}

law host_own_shutdown_closes_own_session:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, owner, sid) == K.CloseSession{} : K.ShutdownAction}

law host_binding_never_writes_other_log:
  for +reg: K.HostReg
  for +sid: Nat
  for owner: Nat
  for caller: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.decide_host_binding_target(reg, sid, caller) == K.BindToOwner{owner} : K.BindingTarget}

law host_unowned_in_populated_drops_binding:
  for s0: Nat
  for o0: Nat
  for tail: K.HostReg
  for +sid: Nat
  for caller: Nat
  for h_none: {K.lookup_session_owner(K.RegCons{s0, o0, tail}, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.decide_host_binding_target(K.RegCons{s0, o0, tail}, sid, caller) == K.BindDrop{} : K.BindingTarget}

law host_claim_never_hijacks_owner_gt:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, Nat.add(owner, Nat.add(1n, gap))) == K.ClaimDeny{} : K.ClaimDecision}

law host_claim_never_hijacks_owner_lt:
  for +reg: K.HostReg
  for +sid: Nat
  for +other: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, other) == K.ClaimDeny{} : K.ClaimDecision}

law host_own_claim_allowed:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, owner) == K.ClaimAllow{} : K.ClaimDecision}

law host_unowned_claim_allowed:
  for +reg: K.HostReg
  for +sid: Nat
  for caller: Nat
  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, caller) == K.ClaimAllow{} : K.ClaimDecision}
