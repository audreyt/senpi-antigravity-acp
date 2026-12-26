import Base
import ./kernel.bend as K

def rb_thought_cleared(v: K.ReadbackVerdict) -> Bool:
  match v:
    case K.RbOk{st}:
      match st:
        case K.MkCtrlState{hm, m, ht, t, s}:
          Bool.and(Bool.not(ht), K.opt_tier_eq(t, K.NoTier{}))
    case _:
      False{}

law family_zero_emits_nothing:
  {K.family_emit_policy(0n) == K.EmitNothing{} : K.FamilyPolicy}

law family_one_emits_bare_only:
  {K.family_emit_policy(1n) == K.EmitBareOnly{} : K.FamilyPolicy}

law family_two_plus_emits_tiers_no_bare:
  for rest: Nat
  {K.family_emit_policy(Nat.add(2n, rest)) == K.EmitTiersNoBare{} : K.FamilyPolicy}

law clamp_tier_keeps_supported:
  for +mask: K.TierMask
  for +t: K.Tier
  for h: {K.tier_mask_has(mask, t) == True{} : Bool}
  {K.clamp_tier(mask, t) == K.SomeTier{t} : K.OptTier}

law plan_reconfig_rejects_unsupported_thought:
  for st: K.CtrlState
  for target_model: Nat
  for mask: K.TierMask
  {K.plan_reconfig(st, target_model, K.EffHigh{}, mask, False{}) == K.RejectUnsupportedThought{K.TierHigh{}} : K.ReconfigPlan}

law plan_reconfig_rejects_unmasked_tier:
  for st: K.CtrlState
  for target_model: Nat
  for supports: Bool
  {K.plan_reconfig(st, target_model, K.EffXHigh{}, K.MkTierMask{True{}, True{}, True{}, False{}}, supports) == K.RejectUnsupportedThought{K.TierXHigh{}} : K.ReconfigPlan}

law model_readback_mismatch_rejected:
  for st: K.CtrlState
  for +expected: Nat
  for gap: Nat
  for new_seq: Nat
  {K.verify_model_readback(st, expected, True{}, Nat.add(expected, Nat.add(1n, gap)), new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}

law model_readback_clears_stale_thought:
  for st: K.CtrlState
  for +expected: Nat
  for new_seq: Nat
  {rb_thought_cleared(K.verify_model_readback(st, expected, True{}, expected, new_seq)) == True{} : Bool}

law thought_readback_checks_model:
  for st: K.CtrlState
  for +expected_model: Nat
  for gap: Nat
  for expected_tier: K.Tier
  for has_t: Bool
  for rb_tier: K.Tier
  for new_seq: Nat
  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, Nat.add(expected_model, Nat.add(1n, gap)), has_t, rb_tier, new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}

law thought_readback_checks_thought:
  for st: K.CtrlState
  for +expected_model: Nat
  for expected_tier: K.Tier
  for rb_tier: K.Tier
  for new_seq: Nat
  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, expected_model, False{}, rb_tier, new_seq) == K.RbRejectThought{} : K.ReadbackVerdict}

law parked_thought_equals_verified_active:
  for hm: Bool
  for m: Nat
  for t: K.OptTier
  for s: Nat
  {K.expected_parked_thought(K.MkCtrlState{hm, m, True{}, t, s}) == t : K.OptTier}

law parked_thought_none_when_unverified:
  for hm: Bool
  for m: Nat
  for t: K.OptTier
  for s: Nat
  {K.expected_parked_thought(K.MkCtrlState{hm, m, False{}, t, s}) == K.NoTier{} : K.OptTier}

law stale_seq_never_overwrites_controls:
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +update_seq: Nat
  for gap: Nat
  for wf: Bool
  for hmo: Bool
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, Nat.add(update_seq, Nat.add(1n, gap))}, update_seq, wf, hmo, rm, hto, rt) == K.StaleInvalidate{} : K.DriftOutcome}

law malformed_config_update_drifts:
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for gap: Nat
  for hmo: Bool
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), False{}, hmo, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}

law empty_model_config_update_drifts:
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for gap: Nat
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), True{}, False{}, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}

law model_drift_detected_both_lanes:
  for lane: K.ControlLane
  for +m: Nat
  for gap: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for sgap: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, ht, t, seq}, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, Nat.add(1n, gap)), hto, rt) == K.DriftDetected{} : K.DriftOutcome}

law omitted_thought_drifts_both_lanes:
  for lane: K.ControlLane
  for +m: Nat
  for t: K.OptTier
  for +seq: Nat
  for sgap: Nat
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, t, seq}, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt) == K.DriftDetected{} : K.DriftOutcome}

law thought_drift_detected_both_lanes:
  for lane: K.ControlLane
  for +m: Nat
  for +seq: Nat
  for sgap: Nat
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, seq}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}}) == K.DriftDetected{} : K.DriftOutcome}

law invalidate_clears_verified_controls:
  for st: K.CtrlState
  for +next_seq: Nat
  {K.invalidate_controls(st, next_seq) == K.MkCtrlState{False{}, 0n, False{}, K.NoTier{}, next_seq} : K.CtrlState}

law cost_unknown:
  for lane: K.ControlLane
  {K.provider_cost_is_unknown(lane) == True{} : Bool}
