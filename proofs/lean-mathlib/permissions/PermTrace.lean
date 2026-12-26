import B2R
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

open B2R

namespace SenpiPermissionsMathlib

instance : DecidableEq GuardVerdict := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance : DecidableEq ToolStatus := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- Packaged ACP permission-request payload. -/
structure PermReq where
  sessionOk : Bool
  turnActive : Bool
  toolCallIdOk : Bool
  inAllowlist : Bool
  nameKind : ToolNameKind
  titleKind : TitleKind
  callKind : CallKind
  rawBag : BagValidity
  argsBag : BagValidity
  bagsAgree : Bool
  titleMatchesBag : Bool
  opts : OptionAvail

/-- Packaged ACP `tool_call` / `tool_call_update` event payload. -/
structure ToolUpdateEvent where
  updKind : UpdateKind
  status : ToolStatus
  nameKind : ToolNameKind
  titleKind : TitleKind
  callKind : CallKind
  rawBag : BagValidity
  argsBag : BagValidity
  bagsAgree : Bool
  titleMatchesBag : Bool
  inAllowlist : Bool

def evalPerm (lane : PermLane) (r : PermReq) : PermDecision :=
  decide_permission lane r.sessionOk r.turnActive r.toolCallIdOk r.inAllowlist
    r.nameKind r.titleKind r.callKind r.rawBag r.argsBag r.bagsAgree r.titleMatchesBag r.opts

def evalGuard (lane : PermLane) (e : ToolUpdateEvent) : GuardVerdict :=
  guard_tool_update lane e.updKind e.status e.nameKind e.titleKind e.callKind
    e.rawBag e.argsBag e.bagsAgree e.titleMatchesBag e.inAllowlist

/-- Over any finite set of permission requests, `PermSubscription` approves zero requests. -/
theorem sub_finset_zero_approvals {ι : Type*}
    (s : Finset ι) (req : ι → PermReq) :
    (s.filter (fun i => decision_allowed (evalPerm PermLane.PermSubscription (req i)) = true)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have h := law_sub_always_cancels_permission
    (req i).sessionOk (req i).turnActive (req i).toolCallIdOk (req i).inAllowlist
    (req i).nameKind (req i).titleKind (req i).callKind
    (req i).rawBag (req i).argsBag (req i).bagsAgree (req i).titleMatchesBag (req i).opts
  change decision_allowed (evalPerm PermLane.PermSubscription (req i)) ≠ true
  rw [evalPerm, h]
  decide

/-- Over any multi-step request trace, `PermSubscription` cancels every single request. -/
theorem sub_trace_all_cancelled (trace : List PermReq) :
    List.Forall (fun r => evalPerm PermLane.PermSubscription r = PermDecision.MkPermDecision false PermOutcome.PickCancel) trace := by
  rw [List.forall_iff_forall_mem]
  intro r _
  exact law_sub_always_cancels_permission
    r.sessionOk r.turnActive r.toolCallIdOk r.inAllowlist
    r.nameKind r.titleKind r.callKind r.rawBag r.argsBag r.bagsAgree r.titleMatchesBag r.opts

/-- Filtering a subscription permission trace for allowed decisions yields the empty list. -/
theorem sub_trace_filter_allowed_nil (trace : List PermReq) :
    trace.filter (fun r => decision_allowed (evalPerm PermLane.PermSubscription r)) = [] := by
  induction trace with
  | nil => rfl
  | cons r rs ih =>
    have h := law_sub_always_cancels_permission
      r.sessionOk r.turnActive r.toolCallIdOk r.inAllowlist
      r.nameKind r.titleKind r.callKind r.rawBag r.argsBag r.bagsAgree r.titleMatchesBag r.opts
    have hf : decision_allowed (evalPerm PermLane.PermSubscription r) = false := by
      rw [evalPerm, h]; rfl
    simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Over any finite set of tool updates, `PermSubscription` allows zero tool calls. -/
theorem sub_finset_zero_allowed_tools {ι : Type*}
    (s : Finset ι) (ev : ι → ToolUpdateEvent) :
    (s.filter (fun i => evalGuard PermLane.PermSubscription (ev i) = GuardVerdict.GuardAllow)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  cases hs : (ev i).status with
  | StatTerminal =>
    have h := law_terminal_status_always_ignored PermLane.PermSubscription (ev i).updKind
      (ev i).nameKind (ev i).titleKind (ev i).callKind
      (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
    simp only [evalGuard, hs, h]
    intro hEq; cases hEq
  | StatPending =>
    have h := law_sub_refuses_all_pending_tools (ev i).updKind
      (ev i).nameKind (ev i).titleKind (ev i).callKind
      (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
    simp only [evalGuard, hs, h]
    intro hEq; cases hEq
  | StatActive =>
    have h := law_sub_refuses_all_active_tools (ev i).updKind
      (ev i).nameKind (ev i).titleKind (ev i).callKind
      (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
    simp only [evalGuard, hs, h]
    intro hEq; cases hEq

/-- Exact partition of any tool-update batch under `PermSubscription`: every event is either ignored (terminal) or refused+aborted (pending/active). -/
theorem sub_finset_partition_ignore_or_abort {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ev : ι → ToolUpdateEvent) :
    s.card =
      (s.filter (fun i => evalGuard PermLane.PermSubscription (ev i) = GuardVerdict.GuardIgnore)).card +
      (s.filter (fun i => evalGuard PermLane.PermSubscription (ev i) = GuardVerdict.GuardRefuseCancelAndAbort)).card := by
  have hdisj :
      Disjoint
        (s.filter (fun i => evalGuard PermLane.PermSubscription (ev i) = GuardVerdict.GuardIgnore))
        (s.filter (fun i => evalGuard PermLane.PermSubscription (ev i) = GuardVerdict.GuardRefuseCancelAndAbort)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    have hEq : GuardVerdict.GuardIgnore = GuardVerdict.GuardRefuseCancelAndAbort := hi₁.2.symm.trans hi₂.2
    cases hEq
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hi
    cases hs : (ev i).status with
    | StatTerminal =>
      left
      refine ⟨hi, ?_⟩
      simp only [evalGuard, hs]
      exact law_terminal_status_always_ignored PermLane.PermSubscription (ev i).updKind
        (ev i).nameKind (ev i).titleKind (ev i).callKind
        (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
    | StatPending =>
      right
      refine ⟨hi, ?_⟩
      simp only [evalGuard, hs]
      exact law_sub_refuses_all_pending_tools (ev i).updKind
        (ev i).nameKind (ev i).titleKind (ev i).callKind
        (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
    | StatActive =>
      right
      refine ⟨hi, ?_⟩
      simp only [evalGuard, hs]
      exact law_sub_refuses_all_active_tools (ev i).updKind
        (ev i).nameKind (ev i).titleKind (ev i).callKind
        (ev i).rawBag (ev i).argsBag (ev i).bagsAgree (ev i).titleMatchesBag (ev i).inAllowlist
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi

/-- Over any trace of tool updates, `PermSubscription` never returns `GuardAllow`. -/
theorem sub_trace_never_allows_tool (trace : List ToolUpdateEvent) :
    List.Forall (fun e => evalGuard PermLane.PermSubscription e ≠ GuardVerdict.GuardAllow) trace := by
  rw [List.forall_iff_forall_mem]
  intro e _
  cases hs : e.status with
  | StatTerminal =>
    simp only [evalGuard, hs,
      law_terminal_status_always_ignored PermLane.PermSubscription e.updKind
        e.nameKind e.titleKind e.callKind e.rawBag e.argsBag e.bagsAgree e.titleMatchesBag e.inAllowlist]
    intro hEq; cases hEq
  | StatPending =>
    simp only [evalGuard, hs,
      law_sub_refuses_all_pending_tools e.updKind
        e.nameKind e.titleKind e.callKind e.rawBag e.argsBag e.bagsAgree e.titleMatchesBag e.inAllowlist]
    intro hEq; cases hEq
  | StatActive =>
    simp only [evalGuard, hs,
      law_sub_refuses_all_active_tools e.updKind
        e.nameKind e.titleKind e.callKind e.rawBag e.argsBag e.bagsAgree e.titleMatchesBag e.inAllowlist]
    intro hEq; cases hEq

/-- In the provider lane, approved requests are bounded by those passing all four prerequisite checks. -/
theorem provider_approvals_le_all_prereqs {ι : Type*}
    (s : Finset ι) (req : ι → PermReq) :
    (s.filter (fun i => decision_allowed (evalPerm PermLane.PermProvider (req i)) = true)).card ≤
      (s.filter (fun i =>
        ((req i).sessionOk && (req i).turnActive && (req i).toolCallIdOk && (req i).inAllowlist) = true)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have hallow := hi.2
  cases hS : (req i).sessionOk with
  | false =>
    have hd := law_missing_session_denies (req i).turnActive (req i).toolCallIdOk (req i).inAllowlist
      (req i).nameKind (req i).titleKind (req i).callKind
      (req i).rawBag (req i).argsBag (req i).bagsAgree (req i).titleMatchesBag (req i).opts
    simp only [evalPerm, hS, hd] at hallow
    cases hallow
  | true =>
    cases hT : (req i).turnActive with
    | false =>
      have hd := law_inactive_turn_denies true (req i).toolCallIdOk (req i).inAllowlist
        (req i).nameKind (req i).titleKind (req i).callKind
        (req i).rawBag (req i).argsBag (req i).bagsAgree (req i).titleMatchesBag (req i).opts
      simp only [evalPerm, hS, hT, hd] at hallow
      cases hallow
    | true =>
      cases hId : (req i).toolCallIdOk with
      | false =>
        have hd := law_missing_tool_call_id_denies true true (req i).inAllowlist
          (req i).nameKind (req i).titleKind (req i).callKind
          (req i).rawBag (req i).argsBag (req i).bagsAgree (req i).titleMatchesBag (req i).opts
        simp only [evalPerm, hS, hT, hId, hd] at hallow
        cases hallow
      | true =>
        cases hAl : (req i).inAllowlist with
        | false =>
          have hd := law_unlisted_bridge_tool_denies true true true
            (req i).nameKind (req i).titleKind (req i).callKind
            (req i).rawBag (req i).argsBag (req i).bagsAgree (req i).titleMatchesBag (req i).opts
          simp only [evalPerm, hS, hT, hId, hAl, hd] at hallow
          cases hallow
        | true =>
          rfl

/-- Regression P1.3 over arbitrary traces: active `tool_call_update` for `call_mcp_tool` with missing bags always triggers cancel+abort. -/
theorem provider_missing_bags_trace_refused (trace : List ToolUpdateEvent)
    (hTrace : List.Forall (fun e =>
      e.updKind = UpdateKind.UpdToolCallUpdate ∧
      e.status = ToolStatus.StatActive ∧
      e.nameKind = ToolNameKind.NameCallMcpTool ∧
      e.rawBag = BagValidity.BagAbsent ∧
      e.argsBag = BagValidity.BagAbsent) trace) :
    List.Forall (fun e => evalGuard PermLane.PermProvider e = GuardVerdict.GuardRefuseCancelAndAbort) trace := by
  rw [List.forall_iff_forall_mem] at hTrace ⊢
  intro e he
  rcases hTrace e he with ⟨hUpd, hStat, hName, hRaw, hArgs⟩
  simp only [evalGuard, hUpd, hStat, hName, hRaw, hArgs]
  exact law_tool_call_update_missing_bags_refused e.titleKind e.callKind e.bagsAgree e.titleMatchesBag e.inAllowlist

/-- Regression #7(a) (`agy 1.5.26+`): pending pre-bag `tool_call` announcements for `call_mcp_tool` are ignored in provider lane, never aborted. -/
theorem provider_pre_bag_pending_trace_ignored (trace : List ToolUpdateEvent)
    (hTrace : List.Forall (fun e =>
      e.updKind = UpdateKind.UpdToolCall ∧
      e.status = ToolStatus.StatPending ∧
      e.nameKind = ToolNameKind.NameCallMcpTool ∧
      e.rawBag = BagValidity.BagAbsent ∧
      e.argsBag = BagValidity.BagAbsent) trace) :
    List.Forall (fun e => evalGuard PermLane.PermProvider e = GuardVerdict.GuardIgnore) trace := by
  rw [List.forall_iff_forall_mem] at hTrace ⊢
  intro e he
  rcases hTrace e he with ⟨hUpd, hStat, hName, hRaw, hArgs⟩
  simp only [evalGuard, hUpd, hStat, hName, hRaw, hArgs]
  exact law_provider_pending_call_mcp_tool_pre_bag_ignored e.titleKind e.callKind e.bagsAgree e.titleMatchesBag e.inAllowlist

/-- Pending `tool_call_update` with missing bags still fails closed (`GuardRefuseCancel`) in provider lane. -/
theorem provider_pending_update_missing_bags_trace_refused (trace : List ToolUpdateEvent)
    (hTrace : List.Forall (fun e =>
      e.updKind = UpdateKind.UpdToolCallUpdate ∧
      e.status = ToolStatus.StatPending ∧
      e.nameKind = ToolNameKind.NameCallMcpTool ∧
      e.rawBag = BagValidity.BagAbsent ∧
      e.argsBag = BagValidity.BagAbsent) trace) :
    List.Forall (fun e => evalGuard PermLane.PermProvider e = GuardVerdict.GuardRefuseCancel) trace := by
  rw [List.forall_iff_forall_mem] at hTrace ⊢
  intro e he
  rcases hTrace e he with ⟨hUpd, hStat, hName, hRaw, hArgs⟩
  simp only [evalGuard, hUpd, hStat, hName, hRaw, hArgs]
  exact law_provider_pending_update_call_mcp_tool_missing_bags_refused e.titleKind e.callKind e.bagsAgree e.titleMatchesBag e.inAllowlist

end SenpiPermissionsMathlib

#print axioms SenpiPermissionsMathlib.sub_finset_zero_approvals
#print axioms SenpiPermissionsMathlib.sub_trace_all_cancelled
#print axioms SenpiPermissionsMathlib.sub_trace_filter_allowed_nil
#print axioms SenpiPermissionsMathlib.sub_finset_zero_allowed_tools
#print axioms SenpiPermissionsMathlib.sub_finset_partition_ignore_or_abort
#print axioms SenpiPermissionsMathlib.sub_trace_never_allows_tool
#print axioms SenpiPermissionsMathlib.provider_approvals_le_all_prereqs
#print axioms SenpiPermissionsMathlib.provider_missing_bags_trace_refused
#print axioms SenpiPermissionsMathlib.provider_pre_bag_pending_trace_ignored
#print axioms SenpiPermissionsMathlib.provider_pending_update_missing_bags_trace_refused
