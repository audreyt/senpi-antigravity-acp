import Std

namespace B2R

inductive SessPhase where
  | PhaseIdle : SessPhase
  | PhaseStarting : SessPhase
  | PhaseActive : SessPhase
  | PhaseParked : SessPhase
  | PhaseDetaching : SessPhase
  | PhaseDetachedReady : SessPhase
  | PhaseClosed : SessPhase

inductive TurnTransitionResult where
  | MkTurnTransition : Bool → SessPhase → Bool → TurnTransitionResult

inductive TurnTransitionEvent where
  | TurnBeginDispatch : TurnTransitionEvent
  | TurnResumeParked : TurnTransitionEvent
  | TurnEndOrCancel : TurnTransitionEvent

inductive ContDecision where
  | ContResume : ContDecision
  | ContDeltaIdle : ContDecision
  | ContFreshSpawn : ContDecision
  | ContBusyError : ContDecision

inductive PendingMix where
  | MixNone : PendingMix
  | MixAllParked : PendingMix
  | MixAllDetached : PendingMix
  | MixPartial : PendingMix

inductive ToolResAction where
  | ResNoOp : ToolResAction
  | ResReplyParked : ToolResAction
  | ResDetachFirst : ToolResAction
  | ResReplyDetached : ToolResAction

inductive CallEvent where
  | EvClaim : CallEvent
  | EvPark : CallEvent
  | EvBeginDetach : CallEvent
  | EvAbort : CallEvent
  | EvFinishDetach : CallEvent
  | EvComplete : CallEvent
  | EvReset : CallEvent

inductive CallState where
  | CallQueued : CallState
  | CallActive : CallState
  | CallParked : CallState
  | CallDetaching : Bool → CallState
  | CallDetached : CallState
  | CallAborted : CallState

inductive BranchEntryKind where
  | BrNone : BranchEntryKind
  | BrBindingValid : BranchEntryKind
  | BrBindingCorrupt : BranchEntryKind
  | BrCompaction : BranchEntryKind

inductive BranchList where
  | BranchNil : BranchList
  | BranchCons : BranchEntryKind → BranchList → BranchList

inductive BindLookup where
  | BindNone : BindLookup
  | BindFound : BindLookup

inductive CleanupDecision where
  | RemoveNow : CleanupDecision
  | PreserveLiveOwner : CleanupDecision
  | PreserveGenMismatch : CleanupDecision
  | PreserveInUse : CleanupDecision

inductive BridgeStopDecision where
  | KeepBridge : BridgeStopDecision
  | StopBridge : BridgeStopDecision

inductive BridgeState where
  | MkBridgeState : Bool → Nat → Bool → BridgeState

def can_dispatch_prompt (phase : SessPhase) : Bool :=
  (match phase with | SessPhase.PhaseIdle => true | SessPhase.PhaseDetachedReady => true | _ => false)

def turn_transition_allowed (res : TurnTransitionResult) : Bool :=
  (match res with | TurnTransitionResult.MkTurnTransition b2r_local1 _ _ => b2r_local1)

def turn_transition_active (res : TurnTransitionResult) : Bool :=
  (match res with | TurnTransitionResult.MkTurnTransition _ _ b2r_local6 => b2r_local6)

def step_turn_ev (ev : TurnTransitionEvent) (phase : SessPhase) : TurnTransitionResult :=
  (match ev with | TurnTransitionEvent.TurnBeginDispatch => (match phase with | SessPhase.PhaseIdle => (TurnTransitionResult.MkTurnTransition true SessPhase.PhaseActive true) | SessPhase.PhaseDetachedReady => (TurnTransitionResult.MkTurnTransition true SessPhase.PhaseActive true) | b2r_local7 => (TurnTransitionResult.MkTurnTransition false b2r_local7 false)) | TurnTransitionEvent.TurnResumeParked => (match phase with | SessPhase.PhaseParked => (TurnTransitionResult.MkTurnTransition true SessPhase.PhaseParked true) | b2r_local8 => (TurnTransitionResult.MkTurnTransition false b2r_local8 false)) | TurnTransitionEvent.TurnEndOrCancel => (match phase with | SessPhase.PhaseActive => (TurnTransitionResult.MkTurnTransition false SessPhase.PhaseIdle false) | SessPhase.PhaseParked => (TurnTransitionResult.MkTurnTransition false SessPhase.PhaseIdle false) | b2r_local9 => (TurnTransitionResult.MkTurnTransition false b2r_local9 false)))

def step_turn_phase (phase : SessPhase) (ev : TurnTransitionEvent) : TurnTransitionResult :=
  (step_turn_ev ev phase)

def decide_continuity (phase : SessPhase) (has_binding : Bool) (history_matches : Bool) (is_new_branch : Bool) : ContDecision :=
  (match phase with | SessPhase.PhaseIdle => (let b2r_local10 := (has_binding && (history_matches && (!is_new_branch))); (if b2r_local10 then ContDecision.ContDeltaIdle else ContDecision.ContFreshSpawn)) | SessPhase.PhaseDetachedReady => ContDecision.ContResume | SessPhase.PhaseClosed => ContDecision.ContFreshSpawn | _ => ContDecision.ContBusyError)

def decide_tool_resolution (mix : PendingMix) (tools_changed : Bool) (controls_changed : Bool) (system_prompt_changed : Bool) : ToolResAction :=
  (match mix with | PendingMix.MixNone => ToolResAction.ResNoOp | PendingMix.MixAllDetached => ToolResAction.ResReplyDetached | PendingMix.MixPartial => ToolResAction.ResDetachFirst | PendingMix.MixAllParked => (if (tools_changed || controls_changed) then ToolResAction.ResDetachFirst else ToolResAction.ResReplyParked))

def step_call_ev (ev : CallEvent) (st : CallState) : CallState :=
  (match ev with | CallEvent.EvReset => CallState.CallQueued | CallEvent.EvClaim => (match st with | CallState.CallQueued => CallState.CallActive | b2r_local12 => b2r_local12) | CallEvent.EvPark => (match st with | CallState.CallActive => CallState.CallParked | b2r_local13 => b2r_local13) | CallEvent.EvBeginDetach => (match st with | CallState.CallQueued => (CallState.CallDetaching false) | CallState.CallActive => (CallState.CallDetaching false) | CallState.CallParked => (CallState.CallDetaching false) | b2r_local14 => b2r_local14) | CallEvent.EvAbort => (match st with | CallState.CallDetaching _ => (CallState.CallDetaching true) | CallState.CallDetached => CallState.CallDetached | _ => CallState.CallAborted) | CallEvent.EvFinishDetach => (match st with | CallState.CallDetaching b2r_local17 => (if b2r_local17 then CallState.CallAborted else CallState.CallDetached) | b2r_local18 => b2r_local18) | CallEvent.EvComplete => (match st with | CallState.CallActive => CallState.CallDetached | CallState.CallParked => CallState.CallDetached | b2r_local19 => b2r_local19))

def step_call_state (st : CallState) (ev : CallEvent) : CallState :=
  (step_call_ev ev st)

def call_is_detached_visible (st : CallState) : Bool :=
  (match st with | CallState.CallDetached => true | CallState.CallAborted => true | _ => false)

def scan_newest_binding (entries : BranchList) : BindLookup :=
  (match entries with | BranchList.BranchNil => BindLookup.BindNone | BranchList.BranchCons b2r_local21 b2r_local22 => (match b2r_local21 with | BranchEntryKind.BrBindingValid => BindLookup.BindFound | BranchEntryKind.BrBindingCorrupt => BindLookup.BindNone | BranchEntryKind.BrCompaction => BindLookup.BindNone | BranchEntryKind.BrNone => (scan_newest_binding b2r_local22)))

def is_evictable (phase : SessPhase) (has_pending_tools : Bool) : Bool :=
  (match phase with | SessPhase.PhaseIdle => (!has_pending_tools) | _ => false)

def decide_workspace_remove (expected_gen : Nat) (current_gen : Nat) (has_live_owner : Bool) (in_use : Bool) : CleanupDecision :=
  (if ((expected_gen : Nat) == current_gen) then (if has_live_owner then CleanupDecision.PreserveLiveOwner else (if in_use then CleanupDecision.PreserveInUse else CleanupDecision.RemoveNow)) else CleanupDecision.PreserveGenMismatch)

def decide_workspace_prune (expected_gen : Nat) (current_gen : Nat) (has_live_owner : Bool) (is_expired : Bool) : CleanupDecision :=
  (if ((expected_gen : Nat) == current_gen) then (if has_live_owner then CleanupDecision.PreserveLiveOwner else (if is_expired then CleanupDecision.RemoveNow else CleanupDecision.PreserveInUse)) else CleanupDecision.PreserveGenMismatch)

def bridge_stop_check (is_running : Bool) (active_leases : Nat) (has_pending_io : Bool) : BridgeStopDecision :=
  (match is_running with | false => BridgeStopDecision.KeepBridge | true => (match active_leases with | 0 => (if has_pending_io then BridgeStopDecision.KeepBridge else BridgeStopDecision.StopBridge) | Nat.succ _ => BridgeStopDecision.KeepBridge))

def decide_bridge_stop_if_idle (st : BridgeState) : BridgeStopDecision :=
  (match st with | BridgeState.MkBridgeState b2r_local25 b2r_local26 b2r_local27 => (bridge_stop_check b2r_local25 b2r_local26 b2r_local27))

def is_delta_decision (d : ContDecision) : Bool :=
  (match d with | ContDecision.ContDeltaIdle => true | _ => false)

def is_idle_phase (p : SessPhase) : Bool :=
  (match p with | SessPhase.PhaseIdle => true | _ => false)

theorem law_delta_implies_idle_phase (p : SessPhase) (hb : Bool) (hm : Bool) (nb : Bool) (h_0 : (((is_delta_decision (decide_continuity p hb hm nb)) : Bool) = true)) :
    (((is_idle_phase p) : Bool) = true) := by
  cases p
  all_goals cases hb
  all_goals cases hm
  all_goals cases nb
  all_goals try simp [decide_continuity, is_delta_decision, is_idle_phase] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_delta_implies_dispatchable (p : SessPhase) (hb : Bool) (hm : Bool) (nb : Bool) (h_0 : (((is_delta_decision (decide_continuity p hb hm nb)) : Bool) = true)) :
    (((can_dispatch_prompt p) : Bool) = true) := by
  cases p
  all_goals cases hb
  all_goals cases hm
  all_goals cases nb
  all_goals try simp [can_dispatch_prompt, decide_continuity, is_delta_decision] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_active_never_dispatches :
    (((can_dispatch_prompt SessPhase.PhaseActive) : Bool) = false) := by
  try simp [can_dispatch_prompt]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_parked_never_dispatches :
    (((can_dispatch_prompt SessPhase.PhaseParked) : Bool) = false) := by
  try simp [can_dispatch_prompt]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_detaching_never_dispatches :
    (((can_dispatch_prompt SessPhase.PhaseDetaching) : Bool) = false) := by
  try simp [can_dispatch_prompt]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_dispatch_begin_matches_can_dispatch (p : SessPhase) :
    (((turn_transition_allowed (step_turn_phase p TurnTransitionEvent.TurnBeginDispatch)) : Bool) = (can_dispatch_prompt p)) := by
  cases p
  all_goals try simp [can_dispatch_prompt, turn_transition_allowed, step_turn_ev, step_turn_phase]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (apply Bool.eq_iff_iff.mpr; try simp at *; omega) | (apply Bool.eq_iff_iff.mpr; try simp [Bool.eq_false_iff] at *; omega)

theorem law_dispatch_begin_sets_turn_active (p : SessPhase) (h_0 : (((can_dispatch_prompt p) : Bool) = true)) :
    (((turn_transition_active (step_turn_phase p TurnTransitionEvent.TurnBeginDispatch)) : Bool) = true) := by
  cases p
  all_goals try simp [can_dispatch_prompt, turn_transition_active, step_turn_ev, step_turn_phase] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_dispatch_begin_active_refused :
    (((turn_transition_allowed (step_turn_phase SessPhase.PhaseActive TurnTransitionEvent.TurnBeginDispatch)) : Bool) = false) := by
  try simp [turn_transition_allowed, step_turn_ev, step_turn_phase]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cancel_always_clears_turn_active (p : SessPhase) :
    (((turn_transition_active (step_turn_phase p TurnTransitionEvent.TurnEndOrCancel)) : Bool) = false) := by
  cases p
  all_goals try simp [turn_transition_active, step_turn_ev, step_turn_phase]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_mixed_results_always_detach_first (tc : Bool) (cc : Bool) (sc : Bool) :
    (((decide_tool_resolution PendingMix.MixPartial tc cc sc) : ToolResAction) = ToolResAction.ResDetachFirst) := by
  cases tc
  all_goals cases cc
  all_goals try simp [decide_tool_resolution]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_tools_change_detaches_parked (cc : Bool) (sc : Bool) :
    (((decide_tool_resolution PendingMix.MixAllParked true cc sc) : ToolResAction) = ToolResAction.ResDetachFirst) := by
  cases cc
  all_goals try simp [decide_tool_resolution]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_controls_change_detaches_parked (tc : Bool) (sc : Bool) :
    (((decide_tool_resolution PendingMix.MixAllParked tc true sc) : ToolResAction) = ToolResAction.ResDetachFirst) := by
  cases tc
  all_goals try simp [decide_tool_resolution]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_system_prompt_alone_keeps_parked (sc : Bool) :
    (((decide_tool_resolution PendingMix.MixAllParked false false sc) : ToolResAction) = ToolResAction.ResReplyParked) := by
  try simp [decide_tool_resolution]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_abort_mid_detach_stays_private (aborted : Bool) :
    (((call_is_detached_visible (step_call_state (CallState.CallDetaching aborted) CallEvent.EvAbort)) : Bool) = false) := by
  try simp [step_call_ev, step_call_state, call_is_detached_visible]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_finish_detach_publishes_aborted (aborted : Bool) :
    (((step_call_state (step_call_state (CallState.CallDetaching aborted) CallEvent.EvAbort) CallEvent.EvFinishDetach) : CallState) = CallState.CallAborted) := by
  try simp [step_call_ev, step_call_state]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_finish_detach_publishes_detached :
    (((step_call_state (CallState.CallDetaching false) CallEvent.EvFinishDetach) : CallState) = CallState.CallDetached) := by
  try simp [step_call_ev, step_call_state]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_compaction_blocks_binding (rest : BranchList) :
    (((scan_newest_binding (BranchList.BranchCons BranchEntryKind.BrCompaction rest)) : BindLookup) = BindLookup.BindNone) := by
  try simp [scan_newest_binding]
  repeat (any_goals split)
  all_goals try simp [scan_newest_binding]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_corrupt_binding_fails_closed (rest : BranchList) :
    (((scan_newest_binding (BranchList.BranchCons BranchEntryKind.BrBindingCorrupt rest)) : BindLookup) = BindLookup.BindNone) := by
  try simp [scan_newest_binding]
  repeat (any_goals split)
  all_goals try simp [scan_newest_binding]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_non_idle_never_evicted (p : SessPhase) (pending : Bool) (h_0 : (((is_idle_phase p) : Bool) = false)) :
    (((is_evictable p pending) : Bool) = false) := by
  cases p
  all_goals cases pending
  all_goals try simp [is_evictable, is_idle_phase] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_remove_gen_mismatch_preserves (exp : Nat) (gap : Nat) (live : Bool) (in_use : Bool) :
    (((decide_workspace_remove exp (exp + ((1 : Nat) + gap)) live in_use) : CleanupDecision) = CleanupDecision.PreserveGenMismatch) := by
  cases live
  all_goals cases in_use
  all_goals try simp [decide_workspace_remove]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_remove_live_owner_preserves (gen : Nat) (in_use : Bool) :
    (((decide_workspace_remove gen gen true in_use) : CleanupDecision) = CleanupDecision.PreserveLiveOwner) := by
  cases in_use
  all_goals try simp [decide_workspace_remove]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_prune_gen_mismatch_preserves (exp : Nat) (gap : Nat) (live : Bool) (expired : Bool) :
    (((decide_workspace_prune exp (exp + ((1 : Nat) + gap)) live expired) : CleanupDecision) = CleanupDecision.PreserveGenMismatch) := by
  cases live
  all_goals cases expired
  all_goals try simp [decide_workspace_prune]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_prune_live_owner_preserves (gen : Nat) (expired : Bool) :
    (((decide_workspace_prune gen gen true expired) : CleanupDecision) = CleanupDecision.PreserveLiveOwner) := by
  cases expired
  all_goals try simp [decide_workspace_prune]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_active_lease_blocks_bridge_stop (running : Bool) (rest : Nat) (io : Bool) :
    (((decide_bridge_stop_if_idle (BridgeState.MkBridgeState running ((1 : Nat) + rest) io)) : BridgeStopDecision) = BridgeStopDecision.KeepBridge) := by
  try simp [bridge_stop_check, decide_bridge_stop_if_idle]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_idle_bridge_with_zero_leases_stops :
    (((decide_bridge_stop_if_idle (BridgeState.MkBridgeState true (0 : Nat) false)) : BridgeStopDecision) = BridgeStopDecision.StopBridge) := by
  try simp [bridge_stop_check, decide_bridge_stop_if_idle]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_delta_implies_idle_phase
#print axioms B2R.law_delta_implies_dispatchable
#print axioms B2R.law_active_never_dispatches
#print axioms B2R.law_parked_never_dispatches
#print axioms B2R.law_detaching_never_dispatches
#print axioms B2R.law_dispatch_begin_matches_can_dispatch
#print axioms B2R.law_dispatch_begin_sets_turn_active
#print axioms B2R.law_dispatch_begin_active_refused
#print axioms B2R.law_cancel_always_clears_turn_active
#print axioms B2R.law_mixed_results_always_detach_first
#print axioms B2R.law_tools_change_detaches_parked
#print axioms B2R.law_controls_change_detaches_parked
#print axioms B2R.law_system_prompt_alone_keeps_parked
#print axioms B2R.law_abort_mid_detach_stays_private
#print axioms B2R.law_finish_detach_publishes_aborted
#print axioms B2R.law_finish_detach_publishes_detached
#print axioms B2R.law_compaction_blocks_binding
#print axioms B2R.law_corrupt_binding_fails_closed
#print axioms B2R.law_non_idle_never_evicted
#print axioms B2R.law_remove_gen_mismatch_preserves
#print axioms B2R.law_remove_live_owner_preserves
#print axioms B2R.law_prune_gen_mismatch_preserves
#print axioms B2R.law_prune_live_owner_preserves
#print axioms B2R.law_active_lease_blocks_bridge_stop
#print axioms B2R.law_idle_bridge_with_zero_leases_stops
