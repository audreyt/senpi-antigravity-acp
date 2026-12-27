import Base

# Session continuity, tool-call detachment, branch binding, workspace cleanup, and bridge leases (H3, H4, H5, H10, I1, T1, T2, T7).

type SessPhase is Data:
  PhaseIdle{}
  PhaseStarting{}
  PhaseActive{}
  PhaseParked{}
  PhaseDetaching{}
  PhaseDetachedReady{}
  PhaseClosed{}

type ContDecision is Data:
  ContResume{}
  ContDeltaIdle{}
  ContFreshSpawn{}
  ContBusyError{}

type PendingMix is Data:
  MixNone{}
  MixAllParked{}
  MixAllDetached{}
  MixPartial{}

type ToolResAction is Data:
  ResNoOp{}
  ResReplyParked{}
  ResDetachFirst{}
  ResReplyDetached{}

type CallState is Data:
  CallQueued{}
  CallActive{}
  CallParked{}
  CallDetaching{aborted: Bool}
  CallDetached{}
  CallAborted{}

type CallEvent is Data:
  EvClaim{}
  EvPark{}
  EvBeginDetach{}
  EvAbort{}
  EvFinishDetach{}
  EvComplete{}
  EvReset{}

type BranchEntryKind is Data:
  BrNone{}
  BrBindingValid{}
  BrBindingCorrupt{}
  BrCompaction{}

type BranchList is Data:
  BranchNil{}
  BranchCons{head: BranchEntryKind, tail: BranchList}

type BindLookup is Data:
  BindNone{}
  BindFound{}

type BridgeState is Data:
  MkBridgeState{is_running: Bool, active_leases: Nat, has_pending_io: Bool}

type BridgeStopDecision is Data:
  KeepBridge{}
  StopBridge{}

type CleanupDecision is Data:
  RemoveNow{}
  PreserveLiveOwner{}
  PreserveGenMismatch{}
  PreserveInUse{}

# Only idle or detached-ready sessions can dispatch a prompt (T1); active/parked never dispatch.
def can_dispatch_prompt(phase: SessPhase) -> Bool:
  match phase:
    case PhaseIdle{}:
      True{}
    case PhaseDetachedReady{}:
      True{}
    case _:
      False{}

type TurnTransitionEvent is Data:
  TurnBeginDispatch{}
  TurnResumeParked{}
  TurnEndOrCancel{}

type TurnTransitionResult is Data:
  MkTurnTransition{allowed: Bool, next_phase: SessPhase, turn_active: Bool}

def turn_transition_allowed(res: TurnTransitionResult) -> Bool:
  match res:
    case MkTurnTransition{allowed, _, _}:
      allowed

def turn_transition_active(res: TurnTransitionResult) -> Bool:
  match res:
    case MkTurnTransition{_, _, turn_active}:
      turn_active

def step_turn_ev(ev: TurnTransitionEvent, phase: SessPhase) -> TurnTransitionResult:
  match ev:
    case TurnBeginDispatch{}:
      match phase:
        case PhaseIdle{}:
          MkTurnTransition{True{}, PhaseActive{}, True{}}
        case PhaseDetachedReady{}:
          MkTurnTransition{True{}, PhaseActive{}, True{}}
        case other:
          MkTurnTransition{False{}, other, False{}}
    case TurnResumeParked{}:
      match phase:
        case PhaseParked{}:
          MkTurnTransition{True{}, PhaseParked{}, True{}}
        case other:
          MkTurnTransition{False{}, other, False{}}
    case TurnEndOrCancel{}:
      match phase:
        case PhaseActive{}:
          MkTurnTransition{False{}, PhaseIdle{}, False{}}
        case PhaseParked{}:
          MkTurnTransition{False{}, PhaseIdle{}, False{}}
        case other:
          MkTurnTransition{False{}, other, False{}}

def step_turn_phase(phase: SessPhase, ev: TurnTransitionEvent) -> TurnTransitionResult:
  step_turn_ev(ev, phase)

def decide_continuity(phase: SessPhase, has_binding: Bool, history_matches: Bool, is_new_branch: Bool) -> ContDecision:
  match phase:
    case PhaseIdle{}:
      reuse = Bool.and(has_binding, Bool.and(history_matches, Bool.not(is_new_branch)))
      Bool.pick(ContDecision, reuse, ContDeltaIdle{}, ContFreshSpawn{})
    case PhaseDetachedReady{}:
      ContResume{}
    case PhaseClosed{}:
      ContFreshSpawn{}
    case _:
      ContBusyError{}

# Mixed parked+detached always detaches first (T2). System prompt changes do not force detach.
def decide_tool_resolution(mix: PendingMix, tools_changed: Bool, controls_changed: Bool, system_prompt_changed: Bool) -> ToolResAction:
  match mix:
    case MixNone{}:
      ResNoOp{}
    case MixAllDetached{}:
      ResReplyDetached{}
    case MixPartial{}:
      ResDetachFirst{}
    case MixAllParked{}:
      Bool.pick(ToolResAction, Bool.or(tools_changed, controls_changed), ResDetachFirst{}, ResReplyParked{})

def step_call_ev(ev: CallEvent, st: CallState) -> CallState:
  match ev:
    case EvReset{}:
      CallQueued{}
    case EvClaim{}:
      match st:
        case CallQueued{}:
          CallActive{}
        case other:
          other
    case EvPark{}:
      match st:
        case CallActive{}:
          CallParked{}
        case other:
          other
    case EvBeginDetach{}:
      match st:
        case CallQueued{}:
          CallDetaching{False{}}
        case CallActive{}:
          CallDetaching{False{}}
        case CallParked{}:
          CallDetaching{False{}}
        case other:
          other
    case EvAbort{}:
      match st:
        case CallDetaching{aborted}:
          CallDetaching{True{}}
        case CallDetached{}:
          CallDetached{}
        case other:
          CallAborted{}
    case EvFinishDetach{}:
      match st:
        case CallDetaching{aborted}:
          Bool.pick(CallState, aborted, CallAborted{}, CallDetached{})
        case other:
          other
    case EvComplete{}:
      match st:
        case CallActive{}:
          CallDetached{}
        case CallParked{}:
          CallDetached{}
        case other:
          other

# Abort during detach marks aborted=True while keeping the call private until FinishDetach (H4).
def step_call_state(st: CallState, ev: CallEvent) -> CallState:
  step_call_ev(ev, st)

def call_is_detached_visible(st: CallState) -> Bool:
  match st:
    case CallDetached{}:
      True{}
    case CallAborted{}:
      True{}
    case _:
      False{}

# Branch entries are newest-first. Compaction (H3) and corrupt bindings (I1) halt lookup immediately.
def scan_newest_binding(entries: BranchList) -> BindLookup:
  match entries:
    case BranchNil{}:
      BindNone{}
    case BranchCons{head, tail}:
      match head:
        case BrBindingValid{}:
          BindFound{}
        case BrBindingCorrupt{}:
          BindNone{}
        case BrCompaction{}:
          BindNone{}
        case BrNone{}:
          scan_newest_binding(tail)

def is_evictable(phase: SessPhase, has_pending_tools: Bool) -> Bool:
  match phase:
    case PhaseIdle{}:
      Bool.not(has_pending_tools)
    case _:
      False{}

# Generation mismatch (H5) and live owner (H10) always preserve workspaces.
def decide_workspace_remove(expected_gen: Nat, current_gen: Nat, has_live_owner: Bool, in_use: Bool) -> CleanupDecision:
  Bool.pick(CleanupDecision, Nat.is_eq(expected_gen, current_gen),
    Bool.pick(CleanupDecision, has_live_owner,
      PreserveLiveOwner{},
      Bool.pick(CleanupDecision, in_use, PreserveInUse{}, RemoveNow{})),
    PreserveGenMismatch{})

def decide_workspace_prune(expected_gen: Nat, current_gen: Nat, has_live_owner: Bool, is_expired: Bool) -> CleanupDecision:
  Bool.pick(CleanupDecision, Nat.is_eq(expected_gen, current_gen),
    Bool.pick(CleanupDecision, has_live_owner,
      PreserveLiveOwner{},
      Bool.pick(CleanupDecision, is_expired, RemoveNow{}, PreserveInUse{})),
    PreserveGenMismatch{})

def bridge_stop_check(is_running: Bool, active_leases: Nat, has_pending_io: Bool) -> BridgeStopDecision:
  match is_running active_leases:
    case False{} _:
      KeepBridge{}
    case True{} 0n:
      Bool.pick(BridgeStopDecision, has_pending_io, KeepBridge{}, StopBridge{})
    case True{} 1n+rest:
      KeepBridge{}

# Active leases block bridge stop (T7).
def decide_bridge_stop_if_idle(st: BridgeState) -> BridgeStopDecision:
  match st:
    case MkBridgeState{is_running, active_leases, has_pending_io}:
      bridge_stop_check(is_running, active_leases, has_pending_io)

# Multi-session RPC host ownership registry, binding routing, and shutdown isolation.
type OwnerLookup is Data:
  OwnerNone{}
  OwnerSome{owner: Nat}

type HostReg is Data:
  RegNil{}
  RegCons{session: Nat, owner: Nat, tail: HostReg}

type HostEvent is Data:
  HostRegister{session: Nat, owner: Nat}
  HostClaim{session: Nat, owner: Nat}
  HostShutdown{owner: Nat}

type HostHistory is Data:
  HistNil{}
  HistCons{ev: HostEvent, tail: HostHistory}

type BindingTarget is Data:
  BindDrop{}
  BindToOwner{owner: Nat}

type ShutdownAction is Data:
  KeepSession{}
  CloseSession{}

type ClaimDecision is Data:
  ClaimAllow{}
  ClaimDeny{}

def lookup_session_owner(reg: HostReg, +sid: Nat) -> OwnerLookup:
  match reg:
    case RegNil{}:
      OwnerNone{}
    case RegCons{session, owner, tail}:
      Bool.pick(OwnerLookup, Nat.is_eq(session, sid), OwnerSome{owner}, lookup_session_owner(tail, sid))

def remove_owner_step(eq: Bool, session: Nat, owner: Nat, rest: HostReg) -> HostReg:
  match eq:
    case True{}:
      rest
    case False{}:
      RegCons{session, owner, rest}

def remove_owner_sessions(reg: HostReg, +closing_owner: Nat) -> HostReg:
  match reg:
    case RegNil{}:
      RegNil{}
    case RegCons{session, +owner, tail}:
      remove_owner_step(Nat.is_eq(owner, closing_owner), session, owner, remove_owner_sessions(tail, closing_owner))

def register_with_lookup(lk: OwnerLookup, reg: HostReg, sid: Nat, owner: Nat) -> HostReg:
  match lk:
    case OwnerNone{}:
      RegCons{sid, owner, reg}
    case OwnerSome{_}:
      reg

def register_if_unowned(+reg: HostReg, +sid: Nat, owner: Nat) -> HostReg:
  register_with_lookup(lookup_session_owner(reg, sid), reg, sid, owner)

def step_host_event(reg: HostReg, ev: HostEvent) -> HostReg:
  match ev:
    case HostRegister{sid, owner}:
      register_if_unowned(reg, sid, owner)
    case HostClaim{sid, owner}:
      register_if_unowned(reg, sid, owner)
    case HostShutdown{owner}:
      remove_owner_sessions(reg, owner)

# History is stored newest-first (head is newest event, tail is prior history).
def replay_host_history_on(hist: HostHistory, base: HostReg) -> HostReg:
  match hist:
    case HistNil{}:
      base
    case HistCons{ev, tail}:
      step_host_event(replay_host_history_on(tail, base), ev)

def replay_host_history(hist: HostHistory) -> HostReg:
  replay_host_history_on(hist, RegNil{})

def allows_claim_for_lookup(lk: OwnerLookup, caller: Nat) -> ClaimDecision:
  match lk:
    case OwnerNone{}:
      ClaimAllow{}
    case OwnerSome{owner}:
      Bool.pick(ClaimDecision, Nat.is_eq(owner, caller), ClaimAllow{}, ClaimDeny{})

def host_allows_claim(reg: HostReg, +sid: Nat, caller: Nat) -> ClaimDecision:
  allows_claim_for_lookup(lookup_session_owner(reg, sid), caller)

def closes_for_lookup(lk: OwnerLookup, closing_owner: Nat) -> ShutdownAction:
  match lk:
    case OwnerNone{}:
      KeepSession{}
    case OwnerSome{owner}:
      Bool.pick(ShutdownAction, Nat.is_eq(owner, closing_owner), CloseSession{}, KeepSession{})

def host_session_closes_on_shutdown(reg: HostReg, closing_owner: Nat, +sid: Nat) -> ShutdownAction:
  closes_for_lookup(lookup_session_owner(reg, sid), closing_owner)

def binding_target_for_unowned(reg: HostReg, caller: Nat) -> BindingTarget:
  match reg:
    case RegNil{}:
      BindToOwner{caller}
    case RegCons{_, _, _}:
      BindDrop{}

def binding_target_for_lookup(lk: OwnerLookup, reg: HostReg, caller: Nat) -> BindingTarget:
  match lk:
    case OwnerSome{owner}:
      BindToOwner{owner}
    case OwnerNone{}:
      binding_target_for_unowned(reg, caller)

def decide_host_binding_target(+reg: HostReg, +sid: Nat, caller: Nat) -> BindingTarget:
  binding_target_for_lookup(lookup_session_owner(reg, sid), reg, caller)

def host_event_is_shutdown_of(ev: HostEvent, target_owner: Nat) -> Bool:
  match ev:
    case HostRegister{_, _}:
      False{}
    case HostClaim{_, _}:
      False{}
    case HostShutdown{owner}:
      Nat.is_eq(owner, target_owner)

def host_history_avoids_shutdown(hist: HostHistory, +target_owner: Nat) -> Bool:
  match hist:
    case HistNil{}:
      True{}
    case HistCons{ev, tail}:
      Bool.and(Bool.not(host_event_is_shutdown_of(ev, target_owner)), host_history_avoids_shutdown(tail, target_owner))
