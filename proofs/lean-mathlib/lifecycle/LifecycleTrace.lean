import B2R
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card

open B2R

namespace SenpiLifecycleMathlib

/-- Events that can arrive while a call is in `CallDetaching` before `EvFinishDetach` (no reset/finish). -/
def isMidDetachEvent : CallEvent → Prop
  | CallEvent.EvAbort => True
  | CallEvent.EvClaim => True
  | CallEvent.EvPark => True
  | CallEvent.EvBeginDetach => True
  | CallEvent.EvComplete => True
  | CallEvent.EvFinishDetach => False
  | CallEvent.EvReset => False

def eventSetsAbort : CallEvent → Bool
  | CallEvent.EvAbort => true
  | _ => false

def traceAborted (initAborted : Bool) (evs : List CallEvent) : Bool :=
  evs.foldl (fun acc e => acc || eventSetsAbort e) initAborted

/-- Exact `List.foldl` state invariant while detaching (H4): every mid-detach event preserves `CallDetaching` and latches `aborted`. -/
theorem h4_foldl_detaching_invariant (ab : Bool) (evs : List CallEvent)
    (hMid : List.Forall isMidDetachEvent evs) :
    List.foldl step_call_state (CallState.CallDetaching ab) evs =
      CallState.CallDetaching (traceAborted ab evs) := by
  induction evs generalizing ab with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_cons] at hMid
    rcases hMid with ⟨he, hes⟩
    simp only [List.foldl, traceAborted]
    cases e with
    | EvAbort =>
      have hStep : step_call_state (CallState.CallDetaching ab) CallEvent.EvAbort = CallState.CallDetaching true := rfl
      rw [hStep]
      simpa [traceAborted, eventSetsAbort] using ih true hes
    | EvClaim =>
      have hStep : step_call_state (CallState.CallDetaching ab) CallEvent.EvClaim = CallState.CallDetaching ab := rfl
      rw [hStep]
      simpa [traceAborted, eventSetsAbort] using ih ab hes
    | EvPark =>
      have hStep : step_call_state (CallState.CallDetaching ab) CallEvent.EvPark = CallState.CallDetaching ab := rfl
      rw [hStep]
      simpa [traceAborted, eventSetsAbort] using ih ab hes
    | EvBeginDetach =>
      have hStep : step_call_state (CallState.CallDetaching ab) CallEvent.EvBeginDetach = CallState.CallDetaching ab := rfl
      rw [hStep]
      simpa [traceAborted, eventSetsAbort] using ih ab hes
    | EvComplete =>
      have hStep : step_call_state (CallState.CallDetaching ab) CallEvent.EvComplete = CallState.CallDetaching ab := rfl
      rw [hStep]
      simpa [traceAborted, eventSetsAbort] using ih ab hes
    | EvFinishDetach => exact False.elim he
    | EvReset => exact False.elim he

/-- H4 Detach Privacy: throughout ANY mid-detach event trace, the call remains invisible to detached readers. -/
theorem h4_detach_trace_stays_private (ab : Bool) (evs : List CallEvent)
    (hMid : List.Forall isMidDetachEvent evs) :
    call_is_detached_visible (List.foldl step_call_state (CallState.CallDetaching ab) evs) = false := by
  rw [h4_foldl_detaching_invariant ab evs hMid]
  rfl

private theorem traceAborted_true (evs : List CallEvent) :
    traceAborted true evs = true := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    simp only [traceAborted, List.foldl, Bool.true_or]
    exact ih

private theorem traceAborted_of_mem_abort (ab : Bool) (evs : List CallEvent)
    (hMem : CallEvent.EvAbort ∈ evs) :
    traceAborted ab evs = true := by
  induction evs generalizing ab with
  | nil => cases hMem
  | cons e es ih =>
    simp only [traceAborted, List.foldl]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · simp only [eventSetsAbort, Bool.or_true]
      exact traceAborted_true es
    · exact ih (ab || eventSetsAbort e) hTail

/-- H4 Abort Publication: if `EvAbort` occurs anywhere in a mid-detach trace, `EvFinishDetach` publishes `CallAborted`. -/
theorem h4_detach_trace_with_abort_finishes_aborted (ab : Bool) (evs : List CallEvent)
    (hMid : List.Forall isMidDetachEvent evs)
    (hAbort : CallEvent.EvAbort ∈ evs) :
    step_call_state (List.foldl step_call_state (CallState.CallDetaching ab) evs) CallEvent.EvFinishDetach =
      CallState.CallAborted := by
  rw [h4_foldl_detaching_invariant ab evs hMid, traceAborted_of_mem_abort ab evs hAbort]
  rfl

/-- Bridge lease operations (`Acquire` increments, `Release` decrements saturating at `0`). -/
inductive LeaseOp where
  | Acquire : LeaseOp
  | Release : LeaseOp

def stepLease (leases : Nat) : LeaseOp → Nat
  | LeaseOp.Acquire => leases + 1
  | LeaseOp.Release => leases - 1

def runLeases (init : Nat) (ops : List LeaseOp) : Nat :=
  ops.foldl stepLease init

theorem runLeases_replicate_acquire (init n : Nat) :
    runLeases init (List.replicate n LeaseOp.Acquire) = init + n := by
  induction n generalizing init with
  | zero => simp [runLeases]
  | succ k ih =>
    simp only [List.replicate_succ, runLeases, List.foldl, stepLease]
    have h := ih (init + 1)
    unfold runLeases at h
    omega

theorem runLeases_replicate_release (init n : Nat) :
    runLeases init (List.replicate n LeaseOp.Release) = init - n := by
  induction n generalizing init with
  | zero => simp [runLeases]
  | succ k ih =>
    simp only [List.replicate_succ, runLeases, List.foldl, stepLease]
    have h := ih (init - 1)
    unfold runLeases at h
    omega

/-- T7 Bridge Lease Safety: whenever `runLeases init ops > 0`, the bridge is strictly kept alive. -/
theorem t7_positive_leases_keep_bridge (running io : Bool) (init : Nat) (ops : List LeaseOp)
    (hPos : 0 < runLeases init ops) :
    decide_bridge_stop_if_idle (BridgeState.MkBridgeState running (runLeases init ops) io) =
      BridgeStopDecision.KeepBridge := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
  rw [hk]
  have h1 : k.succ = 1 + k := by omega
  rw [h1]
  exact law_active_lease_blocks_bridge_stop running k io

/-- T7 Bridge Lease Liveness: releasing all `n` active leases stops an idle running bridge. -/
theorem t7_release_all_leases_stops_bridge (n : Nat) :
    decide_bridge_stop_if_idle
      (BridgeState.MkBridgeState true (runLeases n (List.replicate n LeaseOp.Release)) false) =
      BridgeStopDecision.StopBridge := by
  rw [runLeases_replicate_release, Nat.sub_self]
  exact law_idle_bridge_with_zero_leases_stops

/-- T7 Balanced Acquire/Release Liveness: acquiring `k` leases then releasing `k` leases restores idle stop. -/
theorem t7_balanced_acquire_release_stops_bridge (k : Nat) :
    decide_bridge_stop_if_idle
      (BridgeState.MkBridgeState true
        (runLeases 0 (List.replicate k LeaseOp.Acquire ++ List.replicate k LeaseOp.Release))
        false) =
      BridgeStopDecision.StopBridge := by
  simp only [runLeases, List.foldl_append]
  change decide_bridge_stop_if_idle
    (BridgeState.MkBridgeState true
      (runLeases (runLeases 0 (List.replicate k LeaseOp.Acquire)) (List.replicate k LeaseOp.Release))
      false) = BridgeStopDecision.StopBridge
  rw [runLeases_replicate_acquire, Nat.zero_add, runLeases_replicate_release, Nat.sub_self]
  exact law_idle_bridge_with_zero_leases_stops

/-- Helper: prepend `n` `BrNone` entries before a `BranchList`. -/
def prependNones : Nat → BranchList → BranchList
  | 0, rest => rest
  | n + 1, rest => BranchList.BranchCons BranchEntryKind.BrNone (prependNones n rest)

/-- H3 Compaction Barrier: `BrCompaction` after any prefix of `BrNone` blocks all older bindings. -/
theorem h3_compaction_blocks_older_bindings (n : Nat) (older : BranchList) :
    scan_newest_binding (prependNones n (BranchList.BranchCons BranchEntryKind.BrCompaction older)) =
      BindLookup.BindNone := by
  induction n with
  | zero => exact law_compaction_blocks_binding older
  | succ k ih =>
    simp only [prependNones, scan_newest_binding]
    exact ih

/-- I1 Corrupt Binding Barrier: `BrBindingCorrupt` after any prefix of `BrNone` fails closed. -/
theorem i1_corrupt_binding_blocks_older_bindings (n : Nat) (older : BranchList) :
    scan_newest_binding (prependNones n (BranchList.BranchCons BranchEntryKind.BrBindingCorrupt older)) =
      BindLookup.BindNone := by
  induction n with
  | zero => exact law_corrupt_binding_fails_closed older
  | succ k ih =>
    simp only [prependNones, scan_newest_binding]
    exact ih

/-- T1 Eviction Safety over any finite batch of sessions: zero non-idle sessions are evictable. -/
theorem t1_non_idle_batch_zero_evictable {ι : Type*}
    (s : Finset ι) (phase : ι → SessPhase) (pending : ι → Bool)
    (hNonIdle : ∀ i ∈ s, is_idle_phase (phase i) = false) :
    (s.filter (fun i => is_evictable (phase i) (pending i) = true)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [law_non_idle_never_evicted (phase i) (pending i) (hNonIdle i hi)]
  decide

end SenpiLifecycleMathlib

#print axioms SenpiLifecycleMathlib.h4_foldl_detaching_invariant
#print axioms SenpiLifecycleMathlib.h4_detach_trace_stays_private
#print axioms SenpiLifecycleMathlib.h4_detach_trace_with_abort_finishes_aborted
#print axioms SenpiLifecycleMathlib.t7_positive_leases_keep_bridge
#print axioms SenpiLifecycleMathlib.t7_release_all_leases_stops_bridge
#print axioms SenpiLifecycleMathlib.t7_balanced_acquire_release_stops_bridge
#print axioms SenpiLifecycleMathlib.h3_compaction_blocks_older_bindings
#print axioms SenpiLifecycleMathlib.i1_corrupt_binding_blocks_older_bindings
#print axioms SenpiLifecycleMathlib.t1_non_idle_batch_zero_evictable
