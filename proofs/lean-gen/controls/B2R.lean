import Std

namespace B2R

inductive Tier where
  | TierLow : Tier
  | TierMed : Tier
  | TierHigh : Tier
  | TierXHigh : Tier

inductive OptTier where
  | NoTier : OptTier
  | SomeTier : Tier → OptTier

inductive TierMask where
  | MkTierMask : Bool → Bool → Bool → Bool → TierMask

inductive FamilyPolicy where
  | EmitNothing : FamilyPolicy
  | EmitBareOnly : FamilyPolicy
  | EmitTiersNoBare : FamilyPolicy

inductive EffortReq where
  | EffNone : EffortReq
  | EffOff : EffortReq
  | EffMinimal : EffortReq
  | EffLow : EffortReq
  | EffMed : EffortReq
  | EffHigh : EffortReq
  | EffXHigh : EffortReq
  | EffUnknown : EffortReq

inductive ReconfigPlan where
  | CtrlReady : ReconfigPlan
  | NeedSetModel : Nat → ReconfigPlan
  | NeedSetThought : Tier → ReconfigPlan
  | RejectUnsupportedThought : Tier → ReconfigPlan

inductive CtrlState where
  | MkCtrlState : Bool → Nat → Bool → OptTier → Nat → CtrlState

inductive ReadbackVerdict where
  | RbOk : CtrlState → ReadbackVerdict
  | RbRejectModel : ReadbackVerdict
  | RbRejectThought : ReadbackVerdict

inductive DriftOutcome where
  | DriftOk : CtrlState → DriftOutcome
  | DriftDetected : DriftOutcome
  | StaleInvalidate : DriftOutcome

inductive ControlLane where
  | CtrlProvider : ControlLane
  | CtrlSubscription : ControlLane

def tier_to_nat (t : Tier) : Nat :=
  (match t with | Tier.TierLow => (0 : Nat) | Tier.TierMed => (1 : Nat) | Tier.TierHigh => (2 : Nat) | Tier.TierXHigh => (3 : Nat))

def tier_eq (a : Tier) (b : Tier) : Bool :=
  (((tier_to_nat a) : Nat) == (tier_to_nat b))

def opt_tier_to_nat (t : OptTier) : Nat :=
  (match t with | OptTier.NoTier => (0 : Nat) | OptTier.SomeTier b2r_local0 => ((tier_to_nat b2r_local0) + (1 : Nat)))

def opt_tier_eq (a : OptTier) (b : OptTier) : Bool :=
  (((opt_tier_to_nat a) : Nat) == (opt_tier_to_nat b))

def bool_to_nat (b : Bool) : Nat :=
  (match b with | true => (1 : Nat) | false => (0 : Nat))

def tier_mask_has (mask : TierMask) (tier : Tier) : Bool :=
  (match mask with | TierMask.MkTierMask b2r_local1 b2r_local2 b2r_local3 b2r_local4 => (match tier with | Tier.TierLow => b2r_local1 | Tier.TierMed => b2r_local2 | Tier.TierHigh => b2r_local3 | Tier.TierXHigh => b2r_local4))

def tier_mask_count (mask : TierMask) : Nat :=
  (match mask with | TierMask.MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 => (((bool_to_nat b2r_local5) + (bool_to_nat b2r_local6)) + ((bool_to_nat b2r_local7) + (bool_to_nat b2r_local8))))

def family_emit_policy (tier_count : Nat) : FamilyPolicy :=
  (match tier_count with | 0 => FamilyPolicy.EmitNothing | Nat.succ b2r_local9 => (match b2r_local9 with | 0 => FamilyPolicy.EmitBareOnly | Nat.succ _ => FamilyPolicy.EmitTiersNoBare))

def preferred_tier (req : EffortReq) : OptTier :=
  (match req with | EffortReq.EffNone => OptTier.NoTier | EffortReq.EffOff => OptTier.NoTier | EffortReq.EffMinimal => (OptTier.SomeTier Tier.TierLow) | EffortReq.EffLow => (OptTier.SomeTier Tier.TierLow) | EffortReq.EffMed => (OptTier.SomeTier Tier.TierMed) | EffortReq.EffHigh => (OptTier.SomeTier Tier.TierHigh) | EffortReq.EffXHigh => (OptTier.SomeTier Tier.TierXHigh) | EffortReq.EffUnknown => OptTier.NoTier)

def pick_first_tier (mask : TierMask) (t1 : Tier) (t2 : Tier) (t3 : Tier) (t4 : Tier) : OptTier :=
  (if (tier_mask_has mask t1) then (OptTier.SomeTier t1) else (if (tier_mask_has mask t2) then (OptTier.SomeTier t2) else (if (tier_mask_has mask t3) then (OptTier.SomeTier t3) else (if (tier_mask_has mask t4) then (OptTier.SomeTier t4) else OptTier.NoTier))))

def clamp_tier (mask : TierMask) (desired : Tier) : OptTier :=
  (match desired with | Tier.TierLow => (pick_first_tier mask Tier.TierLow Tier.TierMed Tier.TierHigh Tier.TierXHigh) | Tier.TierMed => (pick_first_tier mask Tier.TierMed Tier.TierLow Tier.TierHigh Tier.TierXHigh) | Tier.TierHigh => (pick_first_tier mask Tier.TierHigh Tier.TierMed Tier.TierLow Tier.TierXHigh) | Tier.TierXHigh => (pick_first_tier mask Tier.TierXHigh Tier.TierHigh Tier.TierMed Tier.TierLow))

def check_want (want : OptTier) (model_ok : Bool) (target_model : Nat) (has_thought : Bool) (thought : OptTier) : ReconfigPlan :=
  (match want with | OptTier.NoTier => (if model_ok then ReconfigPlan.CtrlReady else (ReconfigPlan.NeedSetModel target_model)) | OptTier.SomeTier b2r_local11 => (let b2r_local12 := (has_thought && (opt_tier_eq thought (OptTier.SomeTier b2r_local11))); (if model_ok then (if b2r_local12 then ReconfigPlan.CtrlReady else (ReconfigPlan.NeedSetThought b2r_local11)) else (ReconfigPlan.NeedSetModel target_model))))

def check_model_then_thought (st : CtrlState) (target_model : Nat) (want : OptTier) : ReconfigPlan :=
  (match st with | CtrlState.MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 _ => (let b2r_local18 := (b2r_local13 && ((b2r_local14 : Nat) == target_model)); (check_want want b2r_local18 target_model b2r_local15 b2r_local16)))

def plan_reconfig_pref (pref : OptTier) (st : CtrlState) (target_model : Nat) (mask : TierMask) (supports_thought : Bool) : ReconfigPlan :=
  (match pref with | OptTier.NoTier => (check_model_then_thought st target_model OptTier.NoTier) | OptTier.SomeTier b2r_local19 => (let b2r_local20 := (supports_thought && (tier_mask_has mask b2r_local19)); (if b2r_local20 then (check_model_then_thought st target_model (OptTier.SomeTier b2r_local19)) else (ReconfigPlan.RejectUnsupportedThought b2r_local19))))

def plan_reconfig (st : CtrlState) (target_model : Nat) (req : EffortReq) (mask : TierMask) (supports_thought : Bool) : ReconfigPlan :=
  (plan_reconfig_pref (preferred_tier req) st target_model mask supports_thought)

def verify_model_readback (st : CtrlState) (expected_model : Nat) (readback_ok : Bool) (readback_model : Nat) (new_seq : Nat) : ReadbackVerdict :=
  (match st with | CtrlState.MkCtrlState _ _ _ _ _ => (let b2r_local26 := (readback_ok && ((readback_model : Nat) == expected_model)); (if b2r_local26 then (ReadbackVerdict.RbOk (CtrlState.MkCtrlState true expected_model false OptTier.NoTier new_seq)) else ReadbackVerdict.RbRejectModel)))

def verify_thought_readback (st : CtrlState) (expected_model : Nat) (expected_tier : Tier) (readback_ok : Bool) (readback_model : Nat) (readback_has_thought : Bool) (readback_tier : Tier) (new_seq : Nat) : ReadbackVerdict :=
  (match st with | CtrlState.MkCtrlState _ _ _ _ _ => (let b2r_local32 := (readback_ok && ((readback_model : Nat) == expected_model)); (let b2r_local33 := (readback_has_thought && (tier_eq readback_tier expected_tier)); (if b2r_local32 then (if b2r_local33 then (ReadbackVerdict.RbOk (CtrlState.MkCtrlState true expected_model true (OptTier.SomeTier expected_tier) new_seq)) else ReadbackVerdict.RbRejectThought) else ReadbackVerdict.RbRejectModel))))

def expected_parked_thought (st : CtrlState) : OptTier :=
  (match st with | CtrlState.MkCtrlState _ _ b2r_local36 b2r_local37 _ => (if b2r_local36 then b2r_local37 else OptTier.NoTier))

def check_update_body (has_model : Bool) (model_id : Nat) (has_thought : Bool) (thought : OptTier) (update_seq : Nat) (payload_well_formed : Bool) (has_model_opt : Bool) (reported_model : Nat) (has_thought_opt : Bool) (reported_thought : OptTier) : DriftOutcome :=
  (let b2r_local39 := (payload_well_formed && (has_model_opt && (has_model && ((reported_model : Nat) == model_id)))); (let b2r_local40 := (if has_thought then (has_thought_opt && (opt_tier_eq reported_thought thought)) else true); (if (b2r_local39 && b2r_local40) then (DriftOutcome.DriftOk (CtrlState.MkCtrlState true model_id has_thought thought update_seq)) else DriftOutcome.DriftDetected)))

def check_lane_update (lane : ControlLane) (has_model : Bool) (model_id : Nat) (has_thought : Bool) (thought : OptTier) (update_seq : Nat) (payload_well_formed : Bool) (has_model_opt : Bool) (reported_model : Nat) (has_thought_opt : Bool) (reported_thought : OptTier) : DriftOutcome :=
  (match lane with | ControlLane.CtrlProvider => (check_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought) | ControlLane.CtrlSubscription => (check_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought))

def check_turn_config_update (lane : ControlLane) (st : CtrlState) (update_seq : Nat) (payload_well_formed : Bool) (has_model_opt : Bool) (reported_model : Nat) (has_thought_opt : Bool) (reported_thought : OptTier) : DriftOutcome :=
  (match st with | CtrlState.MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 => (if (Nat.blt update_seq b2r_local45) then DriftOutcome.StaleInvalidate else (check_lane_update lane b2r_local41 b2r_local42 b2r_local43 b2r_local44 update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought)))

def invalidate_controls (st : CtrlState) (next_seq : Nat) : CtrlState :=
  (match st with | CtrlState.MkCtrlState _ _ _ _ _ => (CtrlState.MkCtrlState false (0 : Nat) false OptTier.NoTier next_seq))

def provider_cost_is_unknown (lane : ControlLane) : Bool :=
  (match lane with | ControlLane.CtrlProvider => true | ControlLane.CtrlSubscription => true)

def rb_thought_cleared (v : ReadbackVerdict) : Bool :=
  (match v with | ReadbackVerdict.RbOk b2r_local143 => (match b2r_local143 with | CtrlState.MkCtrlState _ _ b2r_local146 b2r_local147 _ => ((!b2r_local146) && (opt_tier_eq b2r_local147 OptTier.NoTier))) | _ => false)

theorem law_family_zero_emits_nothing :
    (((family_emit_policy (0 : Nat)) : FamilyPolicy) = FamilyPolicy.EmitNothing) := by
  try simp [family_emit_policy]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_family_one_emits_bare_only :
    (((family_emit_policy (1 : Nat)) : FamilyPolicy) = FamilyPolicy.EmitBareOnly) := by
  try simp [family_emit_policy]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_family_two_plus_emits_tiers_no_bare (rest : Nat) :
    (((family_emit_policy ((2 : Nat) + rest)) : FamilyPolicy) = FamilyPolicy.EmitTiersNoBare) := by
  try simp [family_emit_policy]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_clamp_tier_keeps_supported (mask : TierMask) (t : Tier) (h_0 : (((tier_mask_has mask t) : Bool) = true)) :
    (((clamp_tier mask t) : OptTier) = (OptTier.SomeTier t)) := by
  cases mask
  cases t
  all_goals try simp [tier_mask_has, pick_first_tier, clamp_tier] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_plan_reconfig_rejects_unsupported_thought (st : CtrlState) (target_model : Nat) (mask : TierMask) :
    (((plan_reconfig st target_model EffortReq.EffHigh mask false) : ReconfigPlan) = (ReconfigPlan.RejectUnsupportedThought Tier.TierHigh)) := by
  cases st
  cases mask
  try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, tier_mask_has, preferred_tier, check_want, check_model_then_thought, plan_reconfig_pref, plan_reconfig, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_plan_reconfig_rejects_unmasked_tier (st : CtrlState) (target_model : Nat) (supports : Bool) :
    (((plan_reconfig st target_model EffortReq.EffXHigh (TierMask.MkTierMask true true true false) supports) : ReconfigPlan) = (ReconfigPlan.RejectUnsupportedThought Tier.TierXHigh)) := by
  cases st
  cases supports
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, tier_mask_has, preferred_tier, check_want, check_model_then_thought, plan_reconfig_pref, plan_reconfig, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_model_readback_mismatch_rejected (st : CtrlState) (expected : Nat) (gap : Nat) (new_seq : Nat) :
    (((verify_model_readback st expected true (expected + ((1 : Nat) + gap)) new_seq) : ReadbackVerdict) = ReadbackVerdict.RbRejectModel) := by
  cases st
  try simp [verify_model_readback, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_model_readback_clears_stale_thought (st : CtrlState) (expected : Nat) (new_seq : Nat) :
    (((rb_thought_cleared (verify_model_readback st expected true expected new_seq)) : Bool) = true) := by
  cases st
  try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, verify_model_readback, rb_thought_cleared, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_thought_readback_checks_model (st : CtrlState) (expected_model : Nat) (gap : Nat) (expected_tier : Tier) (has_t : Bool) (rb_tier : Tier) (new_seq : Nat) :
    (((verify_thought_readback st expected_model expected_tier true (expected_model + ((1 : Nat) + gap)) has_t rb_tier new_seq) : ReadbackVerdict) = ReadbackVerdict.RbRejectModel) := by
  cases st
  cases expected_tier
  all_goals cases has_t
  all_goals cases rb_tier
  all_goals try simp [tier_to_nat, tier_eq, verify_thought_readback]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_thought_readback_checks_thought (st : CtrlState) (expected_model : Nat) (expected_tier : Tier) (rb_tier : Tier) (new_seq : Nat) :
    (((verify_thought_readback st expected_model expected_tier true expected_model false rb_tier new_seq) : ReadbackVerdict) = ReadbackVerdict.RbRejectThought) := by
  cases st
  cases expected_tier
  all_goals cases rb_tier
  all_goals try simp [tier_to_nat, tier_eq, verify_thought_readback, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_parked_thought_equals_verified_active (hm : Bool) (m : Nat) (t : OptTier) (s : Nat) :
    (((expected_parked_thought (CtrlState.MkCtrlState hm m true t s)) : OptTier) = t) := by
  try simp [expected_parked_thought]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_parked_thought_none_when_unverified (hm : Bool) (m : Nat) (t : OptTier) (s : Nat) :
    (((expected_parked_thought (CtrlState.MkCtrlState hm m false t s)) : OptTier) = OptTier.NoTier) := by
  try simp [expected_parked_thought]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_stale_seq_never_overwrites_controls (lane : ControlLane) (hm : Bool) (m : Nat) (ht : Bool) (t : OptTier) (update_seq : Nat) (gap : Nat) (wf : Bool) (hmo : Bool) (rm : Nat) (hto : Bool) (rt : OptTier) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState hm m ht t (update_seq + ((1 : Nat) + gap))) update_seq wf hmo rm hto rt) : DriftOutcome) = DriftOutcome.StaleInvalidate) := by
  cases lane
  all_goals cases wf
  all_goals cases hmo
  all_goals cases hto
  all_goals cases rt
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_malformed_config_update_drifts (lane : ControlLane) (hm : Bool) (m : Nat) (ht : Bool) (t : OptTier) (seq : Nat) (gap : Nat) (hmo : Bool) (rm : Nat) (hto : Bool) (rt : OptTier) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState hm m ht t seq) (seq + gap) false hmo rm hto rt) : DriftOutcome) = DriftOutcome.DriftDetected) := by
  cases lane
  all_goals cases hmo
  all_goals cases hto
  all_goals cases rt
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_empty_model_config_update_drifts (lane : ControlLane) (hm : Bool) (m : Nat) (ht : Bool) (t : OptTier) (seq : Nat) (gap : Nat) (rm : Nat) (hto : Bool) (rt : OptTier) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState hm m ht t seq) (seq + gap) true false rm hto rt) : DriftOutcome) = DriftOutcome.DriftDetected) := by
  cases lane
  all_goals cases hto
  all_goals cases rt
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_model_drift_detected_both_lanes (lane : ControlLane) (m : Nat) (gap : Nat) (ht : Bool) (t : OptTier) (seq : Nat) (sgap : Nat) (hto : Bool) (rt : OptTier) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState true m ht t seq) (seq + sgap) true true (m + ((1 : Nat) + gap)) hto rt) : DriftOutcome) = DriftOutcome.DriftDetected) := by
  cases lane
  all_goals cases hto
  all_goals cases rt
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_omitted_thought_drifts_both_lanes (lane : ControlLane) (m : Nat) (t : OptTier) (seq : Nat) (sgap : Nat) (rt : OptTier) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState true m true t seq) (seq + sgap) true true m false rt) : DriftOutcome) = DriftOutcome.DriftDetected) := by
  cases lane
  all_goals cases rt
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_thought_drift_detected_both_lanes (lane : ControlLane) (m : Nat) (seq : Nat) (sgap : Nat) :
    (((check_turn_config_update lane (CtrlState.MkCtrlState true m true (OptTier.SomeTier Tier.TierHigh) seq) (seq + sgap) true true m true (OptTier.SomeTier Tier.TierLow)) : DriftOutcome) = DriftOutcome.DriftDetected) := by
  cases lane
  all_goals try simp [tier_to_nat, opt_tier_to_nat, opt_tier_eq, check_update_body, check_lane_update, check_turn_config_update]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_invalidate_clears_verified_controls (st : CtrlState) (next_seq : Nat) :
    (((invalidate_controls st next_seq) : CtrlState) = (CtrlState.MkCtrlState false (0 : Nat) false OptTier.NoTier next_seq)) := by
  cases st
  try simp [invalidate_controls]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cost_unknown (lane : ControlLane) :
    (((provider_cost_is_unknown lane) : Bool) = true) := by
  cases lane
  all_goals try simp [provider_cost_is_unknown]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_family_zero_emits_nothing
#print axioms B2R.law_family_one_emits_bare_only
#print axioms B2R.law_family_two_plus_emits_tiers_no_bare
#print axioms B2R.law_clamp_tier_keeps_supported
#print axioms B2R.law_plan_reconfig_rejects_unsupported_thought
#print axioms B2R.law_plan_reconfig_rejects_unmasked_tier
#print axioms B2R.law_model_readback_mismatch_rejected
#print axioms B2R.law_model_readback_clears_stale_thought
#print axioms B2R.law_thought_readback_checks_model
#print axioms B2R.law_thought_readback_checks_thought
#print axioms B2R.law_parked_thought_equals_verified_active
#print axioms B2R.law_parked_thought_none_when_unverified
#print axioms B2R.law_stale_seq_never_overwrites_controls
#print axioms B2R.law_malformed_config_update_drifts
#print axioms B2R.law_empty_model_config_update_drifts
#print axioms B2R.law_model_drift_detected_both_lanes
#print axioms B2R.law_omitted_thought_drifts_both_lanes
#print axioms B2R.law_thought_drift_detected_both_lanes
#print axioms B2R.law_invalidate_clears_verified_controls
#print axioms B2R.law_cost_unknown
