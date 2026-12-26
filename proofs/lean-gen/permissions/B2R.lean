import Std

namespace B2R

inductive BagValidity where
  | BagAbsent : BagValidity
  | BagValidHost : BagValidity
  | BagInvalid : BagValidity

inductive TitleKind where
  | TitleNone : TitleKind
  | TitleBridgeCanonical : TitleKind
  | TitleCallMcpTool : TitleKind
  | TitleMcpBridge : TitleKind
  | TitleMcpOther : TitleKind
  | TitleOther : TitleKind

inductive CallKind where
  | KindExecute : CallKind
  | KindOther : CallKind

inductive ToolNameKind where
  | NameNone : ToolNameKind
  | NameBridgeCanonical : ToolNameKind
  | NameCallMcpTool : ToolNameKind
  | NameHarmlessBuiltin : ToolNameKind
  | NameOther : ToolNameKind

inductive OptionAvail where
  | MkOptionAvail : Bool → Bool → Bool → Bool → OptionAvail

inductive PermOutcome where
  | PickAllowOnce : PermOutcome
  | PickAllowAlways : PermOutcome
  | PickRejectOnce : PermOutcome
  | PickRejectAlways : PermOutcome
  | PickCancel : PermOutcome

inductive PermDecision where
  | MkPermDecision : Bool → PermOutcome → PermDecision

inductive PermLane where
  | PermProvider : PermLane
  | PermSubscription : PermLane

inductive ToolStatus where
  | StatPending : ToolStatus
  | StatActive : ToolStatus
  | StatTerminal : ToolStatus

inductive GuardVerdict where
  | GuardAllow : GuardVerdict
  | GuardIgnore : GuardVerdict
  | GuardRefuseCancel : GuardVerdict
  | GuardRefuseCancelAndAbort : GuardVerdict

inductive UpdateKind where
  | UpdToolCall : UpdateKind
  | UpdToolCallUpdate : UpdateKind

def bags_valid_host (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) : Bool :=
  (match raw_bag with | BagValidity.BagValidHost => (match args_bag with | BagValidity.BagAbsent => true | BagValidity.BagValidHost => bags_agree | _ => false) | BagValidity.BagAbsent => (match args_bag with | BagValidity.BagValidHost => true | _ => false) | _ => false)

def both_true (a : Bool) (b : Bool) : Bool :=
  (match a with | true => (match b with | true => true | _ => false) | _ => false)

def resolve_bridge_from_title (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) : Bool :=
  (match title_kind with | TitleKind.TitleBridgeCanonical => (match call_kind with | CallKind.KindExecute => false | CallKind.KindOther => true) | TitleKind.TitleCallMcpTool => (bags_valid_host raw_bag args_bag bags_agree) | TitleKind.TitleMcpBridge => (both_true (bags_valid_host raw_bag args_bag bags_agree) title_matches_bag) | TitleKind.TitleMcpOther => false | TitleKind.TitleNone => false | TitleKind.TitleOther => false)

def resolve_bridge_target (name_kind : ToolNameKind) (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) : Bool :=
  (match name_kind with | ToolNameKind.NameBridgeCanonical => true | ToolNameKind.NameCallMcpTool => (bags_valid_host raw_bag args_bag bags_agree) | ToolNameKind.NameHarmlessBuiltin => false | ToolNameKind.NameOther => false | ToolNameKind.NameNone => (resolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag))

def pick_allow_outcome (opts : OptionAvail) : PermOutcome :=
  (match opts with | OptionAvail.MkOptionAvail b2r_local5 b2r_local6 _ _ => (match b2r_local5 with | true => PermOutcome.PickAllowOnce | false => (match b2r_local6 with | true => PermOutcome.PickAllowAlways | false => PermOutcome.PickCancel)))

def pick_reject_outcome (opts : OptionAvail) : PermOutcome :=
  (match opts with | OptionAvail.MkOptionAvail _ _ b2r_local11 b2r_local12 => (match b2r_local11 with | true => PermOutcome.PickRejectOnce | false => (match b2r_local12 with | true => PermOutcome.PickRejectAlways | false => PermOutcome.PickCancel)))

def finalize_permission (session_ok : Bool) (turn_active : Bool) (tool_call_id_ok : Bool) (in_allowlist : Bool) (bridge_ok : Bool) (opts : OptionAvail) : PermDecision :=
  (match session_ok with | true => (match turn_active with | true => (match tool_call_id_ok with | true => (match in_allowlist with | true => (match bridge_ok with | true => (PermDecision.MkPermDecision true (pick_allow_outcome opts)) | _ => (PermDecision.MkPermDecision false (pick_reject_outcome opts))) | _ => (PermDecision.MkPermDecision false (pick_reject_outcome opts))) | _ => (PermDecision.MkPermDecision false (pick_reject_outcome opts))) | _ => (PermDecision.MkPermDecision false (pick_reject_outcome opts))) | _ => (PermDecision.MkPermDecision false (pick_reject_outcome opts)))

def decide_permission (lane : PermLane) (session_ok : Bool) (turn_active : Bool) (tool_call_id_ok : Bool) (in_allowlist : Bool) (name_kind : ToolNameKind) (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) (opts : OptionAvail) : PermDecision :=
  (match lane with | PermLane.PermSubscription => (PermDecision.MkPermDecision false PermOutcome.PickCancel) | PermLane.PermProvider => (finalize_permission session_ok turn_active tool_call_id_ok in_allowlist (resolve_bridge_target name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag) opts))

def guard_provider_verdict (status : ToolStatus) (in_allowlist : Bool) (bridge_ok : Bool) : GuardVerdict :=
  (match status with | ToolStatus.StatTerminal => (match in_allowlist with | true => (match bridge_ok with | true => GuardVerdict.GuardIgnore | _ => GuardVerdict.GuardIgnore) | _ => GuardVerdict.GuardIgnore) | ToolStatus.StatPending => (match in_allowlist with | true => (match bridge_ok with | true => GuardVerdict.GuardAllow | _ => GuardVerdict.GuardRefuseCancel) | _ => GuardVerdict.GuardRefuseCancel) | ToolStatus.StatActive => (match in_allowlist with | true => (match bridge_ok with | true => GuardVerdict.GuardAllow | _ => GuardVerdict.GuardRefuseCancelAndAbort) | _ => GuardVerdict.GuardRefuseCancelAndAbort))

def guard_provider_by_name (status : ToolStatus) (name_kind : ToolNameKind) (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) (in_allowlist : Bool) : GuardVerdict :=
  (match name_kind with | ToolNameKind.NameHarmlessBuiltin => GuardVerdict.GuardAllow | b2r_local24 => (guard_provider_verdict status in_allowlist (resolve_bridge_target b2r_local24 title_kind call_kind raw_bag args_bag bags_agree title_matches_bag)))

def guard_pending_mcp_bags (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (in_allowlist : Bool) : GuardVerdict :=
  (match raw_bag with | BagValidity.BagAbsent => (match args_bag with | BagValidity.BagAbsent => GuardVerdict.GuardIgnore | BagValidity.BagValidHost => (guard_provider_verdict ToolStatus.StatPending in_allowlist true) | BagValidity.BagInvalid => GuardVerdict.GuardRefuseCancel) | BagValidity.BagValidHost => (match args_bag with | BagValidity.BagAbsent => (guard_provider_verdict ToolStatus.StatPending in_allowlist true) | BagValidity.BagValidHost => (guard_provider_verdict ToolStatus.StatPending in_allowlist bags_agree) | BagValidity.BagInvalid => GuardVerdict.GuardRefuseCancel) | BagValidity.BagInvalid => GuardVerdict.GuardRefuseCancel)

def guard_provider_pending_call (name_kind : ToolNameKind) (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) (in_allowlist : Bool) : GuardVerdict :=
  (match name_kind with | ToolNameKind.NameHarmlessBuiltin => GuardVerdict.GuardAllow | ToolNameKind.NameCallMcpTool => (guard_pending_mcp_bags raw_bag args_bag bags_agree in_allowlist) | ToolNameKind.NameBridgeCanonical => (guard_provider_verdict ToolStatus.StatPending in_allowlist true) | ToolNameKind.NameOther => GuardVerdict.GuardRefuseCancel | ToolNameKind.NameNone => (guard_provider_verdict ToolStatus.StatPending in_allowlist (resolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag)))

def guard_tool_update (lane : PermLane) (upd_kind : UpdateKind) (status : ToolStatus) (name_kind : ToolNameKind) (title_kind : TitleKind) (call_kind : CallKind) (raw_bag : BagValidity) (args_bag : BagValidity) (bags_agree : Bool) (title_matches_bag : Bool) (in_allowlist : Bool) : GuardVerdict :=
  (match lane with | PermLane.PermSubscription => (match status with | ToolStatus.StatTerminal => GuardVerdict.GuardIgnore | ToolStatus.StatPending => GuardVerdict.GuardRefuseCancelAndAbort | ToolStatus.StatActive => GuardVerdict.GuardRefuseCancelAndAbort) | PermLane.PermProvider => (match upd_kind with | UpdateKind.UpdToolCall => (match status with | ToolStatus.StatTerminal => GuardVerdict.GuardIgnore | ToolStatus.StatPending => (guard_provider_pending_call name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist) | ToolStatus.StatActive => (guard_provider_by_name ToolStatus.StatActive name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist)) | UpdateKind.UpdToolCallUpdate => (match status with | ToolStatus.StatTerminal => GuardVerdict.GuardIgnore | ToolStatus.StatPending => (guard_provider_by_name ToolStatus.StatPending name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist) | ToolStatus.StatActive => (guard_provider_by_name ToolStatus.StatActive name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist))))

def decision_allowed (d : PermDecision) : Bool :=
  (match d with | PermDecision.MkPermDecision b2r_local172 _ => b2r_local172)

theorem law_sub_always_cancels_permission (s_ok : Bool) (turn_ok : Bool) (id_ok : Bool) (allow_ok : Bool) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (opts : OptionAvail) :
    (((decide_permission PermLane.PermSubscription s_ok turn_ok id_ok allow_ok nk tk ck rb ab agree tmatch opts) : PermDecision) = (PermDecision.MkPermDecision false PermOutcome.PickCancel)) := by
  cases opts
  cases s_ok
  all_goals cases turn_ok
  all_goals cases id_ok
  all_goals cases allow_ok
  all_goals cases ck
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, pick_allow_outcome, pick_reject_outcome, finalize_permission, decide_permission]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_sub_refuses_all_active_tools (upd : UpdateKind) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermSubscription upd ToolStatus.StatActive nk tk ck rb ab agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardRefuseCancelAndAbort) := by
  cases upd
  all_goals cases nk
  all_goals cases tk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_sub_refuses_all_pending_tools (upd : UpdateKind) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermSubscription upd ToolStatus.StatPending nk tk ck rb ab agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardRefuseCancelAndAbort) := by
  cases upd
  all_goals cases nk
  all_goals cases tk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_terminal_status_always_ignored (lane : PermLane) (upd : UpdateKind) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update lane upd ToolStatus.StatTerminal nk tk ck rb ab agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardIgnore) := by
  cases lane
  all_goals cases upd
  all_goals cases nk
  all_goals cases ck
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_allow_never_picks_reject (a1 : Bool) (a2 : Bool) (r1 : Bool) (r2 : Bool) :
    (((pick_allow_outcome (OptionAvail.MkOptionAvail a1 a2 r1 r2)) : PermOutcome) ≠ PermOutcome.PickRejectOnce) := by
  try simp [pick_allow_outcome]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_allow_never_picks_reject_always (a1 : Bool) (a2 : Bool) (r1 : Bool) (r2 : Bool) :
    (((pick_allow_outcome (OptionAvail.MkOptionAvail a1 a2 r1 r2)) : PermOutcome) ≠ PermOutcome.PickRejectAlways) := by
  try simp [pick_allow_outcome]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_deny_never_picks_allow (a1 : Bool) (a2 : Bool) (r1 : Bool) (r2 : Bool) :
    (((pick_reject_outcome (OptionAvail.MkOptionAvail a1 a2 r1 r2)) : PermOutcome) ≠ PermOutcome.PickAllowOnce) := by
  try simp [pick_reject_outcome]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_deny_never_picks_allow_always (a1 : Bool) (a2 : Bool) (r1 : Bool) (r2 : Bool) :
    (((pick_reject_outcome (OptionAvail.MkOptionAvail a1 a2 r1 r2)) : PermOutcome) ≠ PermOutcome.PickAllowAlways) := by
  try simp [pick_reject_outcome]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_missing_session_denies (turn_ok : Bool) (id_ok : Bool) (allow_ok : Bool) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (opts : OptionAvail) :
    (((decision_allowed (decide_permission PermLane.PermProvider false turn_ok id_ok allow_ok nk tk ck rb ab agree tmatch opts)) : Bool) = false) := by
  cases opts
  cases turn_ok
  all_goals cases id_ok
  all_goals cases allow_ok
  all_goals cases nk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, pick_allow_outcome, pick_reject_outcome, finalize_permission, decide_permission, decision_allowed]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_inactive_turn_denies (s_ok : Bool) (id_ok : Bool) (allow_ok : Bool) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (opts : OptionAvail) :
    (((decision_allowed (decide_permission PermLane.PermProvider s_ok false id_ok allow_ok nk tk ck rb ab agree tmatch opts)) : Bool) = false) := by
  cases opts
  cases s_ok
  all_goals cases id_ok
  all_goals cases allow_ok
  all_goals cases nk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, pick_allow_outcome, pick_reject_outcome, finalize_permission, decide_permission, decision_allowed]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_missing_tool_call_id_denies (s_ok : Bool) (turn_ok : Bool) (allow_ok : Bool) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (opts : OptionAvail) :
    (((decision_allowed (decide_permission PermLane.PermProvider s_ok turn_ok false allow_ok nk tk ck rb ab agree tmatch opts)) : Bool) = false) := by
  cases opts
  cases s_ok
  all_goals cases turn_ok
  all_goals cases allow_ok
  all_goals cases nk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, pick_allow_outcome, pick_reject_outcome, finalize_permission, decide_permission, decision_allowed]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_unlisted_bridge_tool_denies (s_ok : Bool) (turn_ok : Bool) (id_ok : Bool) (nk : ToolNameKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (opts : OptionAvail) :
    (((decision_allowed (decide_permission PermLane.PermProvider s_ok turn_ok id_ok false nk tk ck rb ab agree tmatch opts)) : Bool) = false) := by
  cases opts
  cases s_ok
  all_goals cases turn_ok
  all_goals cases id_ok
  all_goals cases nk
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, pick_allow_outcome, pick_reject_outcome, finalize_permission, decide_permission, decision_allowed]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_nameless_execute_rejected (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) :
    (((resolve_bridge_target ToolNameKind.NameNone TitleKind.TitleBridgeCanonical CallKind.KindExecute rb ab agree tmatch) : Bool) = false) := by
  cases rb
  all_goals cases ab
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_invalid_raw_bag_rejected (tk : TitleKind) (ck : CallKind) (ab : BagValidity) (agree : Bool) (tmatch : Bool) :
    (((resolve_bridge_target ToolNameKind.NameCallMcpTool tk ck BagValidity.BagInvalid ab agree tmatch) : Bool) = false) := by
  cases tk
  all_goals cases ck
  all_goals cases ab
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_disagreeing_bags_rejected (tk : TitleKind) (ck : CallKind) (tmatch : Bool) :
    (((resolve_bridge_target ToolNameKind.NameCallMcpTool tk ck BagValidity.BagValidHost BagValidity.BagValidHost false tmatch) : Bool) = false) := by
  cases tk
  all_goals cases ck
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_tool_call_update_missing_bags_refused (tk : TitleKind) (ck : CallKind) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermProvider UpdateKind.UpdToolCallUpdate ToolStatus.StatActive ToolNameKind.NameCallMcpTool tk ck BagValidity.BagAbsent BagValidity.BagAbsent agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardRefuseCancelAndAbort) := by
  cases tk
  all_goals cases ck
  all_goals cases agree
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_provider_pending_call_mcp_tool_pre_bag_ignored (tk : TitleKind) (ck : CallKind) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermProvider UpdateKind.UpdToolCall ToolStatus.StatPending ToolNameKind.NameCallMcpTool tk ck BagValidity.BagAbsent BagValidity.BagAbsent agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardIgnore) := by
  cases tk
  all_goals cases ck
  all_goals cases agree
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_provider_pending_update_call_mcp_tool_missing_bags_refused (tk : TitleKind) (ck : CallKind) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermProvider UpdateKind.UpdToolCallUpdate ToolStatus.StatPending ToolNameKind.NameCallMcpTool tk ck BagValidity.BagAbsent BagValidity.BagAbsent agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardRefuseCancel) := by
  cases tk
  all_goals cases ck
  all_goals cases agree
  all_goals cases tmatch
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_non_bridge_other_builtin_refused (upd : UpdateKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermProvider upd ToolStatus.StatActive ToolNameKind.NameOther tk ck rb ab agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardRefuseCancelAndAbort) := by
  cases upd
  all_goals cases tk
  all_goals cases ck
  all_goals cases agree
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_harmless_builtin_allowed_in_provider (upd : UpdateKind) (tk : TitleKind) (ck : CallKind) (rb : BagValidity) (ab : BagValidity) (agree : Bool) (tmatch : Bool) (allow_ok : Bool) :
    (((guard_tool_update PermLane.PermProvider upd ToolStatus.StatActive ToolNameKind.NameHarmlessBuiltin tk ck rb ab agree tmatch allow_ok) : GuardVerdict) = GuardVerdict.GuardAllow) := by
  cases upd
  all_goals cases tk
  all_goals cases ck
  all_goals cases agree
  all_goals try simp [bags_valid_host, both_true, resolve_bridge_from_title, resolve_bridge_target, guard_provider_verdict, guard_provider_by_name, guard_pending_mcp_bags, guard_provider_pending_call, guard_tool_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_sub_always_cancels_permission
#print axioms B2R.law_sub_refuses_all_active_tools
#print axioms B2R.law_sub_refuses_all_pending_tools
#print axioms B2R.law_terminal_status_always_ignored
#print axioms B2R.law_allow_never_picks_reject
#print axioms B2R.law_allow_never_picks_reject_always
#print axioms B2R.law_deny_never_picks_allow
#print axioms B2R.law_deny_never_picks_allow_always
#print axioms B2R.law_missing_session_denies
#print axioms B2R.law_inactive_turn_denies
#print axioms B2R.law_missing_tool_call_id_denies
#print axioms B2R.law_unlisted_bridge_tool_denies
#print axioms B2R.law_nameless_execute_rejected
#print axioms B2R.law_invalid_raw_bag_rejected
#print axioms B2R.law_disagreeing_bags_rejected
#print axioms B2R.law_tool_call_update_missing_bags_refused
#print axioms B2R.law_provider_pending_call_mcp_tool_pre_bag_ignored
#print axioms B2R.law_provider_pending_update_call_mcp_tool_missing_bags_refused
#print axioms B2R.law_non_bridge_other_builtin_refused
#print axioms B2R.law_harmless_builtin_allowed_in_provider
