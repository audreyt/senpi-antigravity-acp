import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def Off(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def clash(p: {False{} == True{} : Bool}) -> Empty:
  %p : Off(_)
  Unit{}

def clamp_pick_true(b: Bool, rest: K.OptTier, t: K.Tier, h: {b == True{} : Bool}) -> {Bool.pick(K.OptTier, b, K.SomeTier{t}, rest) == K.SomeTier{t} : K.OptTier}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({rest == K.SomeTier{t} : K.OptTier}, clash(h))

law nat_is_eq_refl_l:
  for +n: Nat
  {True{} == Nat.is_eq(n, n) : Bool}
def nat_is_eq_refl_l(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq_refl_l(p)

law nat_is_eq_add_succ_l:
  for +a: Nat
  for gap: Nat
  {False{} == Nat.is_eq(Nat.add(a, 1n+gap), a) : Bool}
def nat_is_eq_add_succ_l(a, gap):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq_add_succ_l(p, gap)

law nat_is_lt_add_succ_l:
  for +a: Nat
  for gap: Nat
  {True{} == Nat.is_lt(a, Nat.add(a, 1n+gap)) : Bool}
def nat_is_lt_add_succ_l(a, gap):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_is_lt_add_succ_l(p, gap)

law nat_is_lt_add_ge_l:
  for +a: Nat
  for gap: Nat
  {False{} == Nat.is_lt(Nat.add(a, gap), a) : Bool}
def nat_is_lt_add_ge_l(a, gap):
  match a:
    case 0n:
      match gap:
        case 0n:
          {==}
        case 1n+g:
          {==}
    case 1n+p:
      nat_is_lt_add_ge_l(p, gap)

law bool_and_false_r_l:
  for b: Bool
  {False{} == Bool.and(b, False{}) : Bool}
def bool_and_false_r_l(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def L.family_zero_emits_nothing():
  {==}

def L.family_one_emits_bare_only():
  {==}

def L.family_two_plus_emits_tiers_no_bare(rest):
  {==}

def L.clamp_tier_keeps_supported(mask, t, h):
  match mask t:
    case K.MkTierMask{l, m, hi, x} K.TierLow{}:
      clamp_pick_true(l, Bool.pick(K.OptTier, m, K.SomeTier{K.TierMed{}}, Bool.pick(K.OptTier, hi, K.SomeTier{K.TierHigh{}}, Bool.pick(K.OptTier, x, K.SomeTier{K.TierXHigh{}}, K.NoTier{}))), K.TierLow{}, h)
    case K.MkTierMask{l, m, hi, x} K.TierMed{}:
      clamp_pick_true(m, Bool.pick(K.OptTier, l, K.SomeTier{K.TierLow{}}, Bool.pick(K.OptTier, hi, K.SomeTier{K.TierHigh{}}, Bool.pick(K.OptTier, x, K.SomeTier{K.TierXHigh{}}, K.NoTier{}))), K.TierMed{}, h)
    case K.MkTierMask{l, m, hi, x} K.TierHigh{}:
      clamp_pick_true(hi, Bool.pick(K.OptTier, m, K.SomeTier{K.TierMed{}}, Bool.pick(K.OptTier, l, K.SomeTier{K.TierLow{}}, Bool.pick(K.OptTier, x, K.SomeTier{K.TierXHigh{}}, K.NoTier{}))), K.TierHigh{}, h)
    case K.MkTierMask{l, m, hi, x} K.TierXHigh{}:
      clamp_pick_true(x, Bool.pick(K.OptTier, hi, K.SomeTier{K.TierHigh{}}, Bool.pick(K.OptTier, m, K.SomeTier{K.TierMed{}}, Bool.pick(K.OptTier, l, K.SomeTier{K.TierLow{}}, K.NoTier{}))), K.TierXHigh{}, h)

def L.plan_reconfig_rejects_unsupported_thought(st, target_model, mask):
  {==}

def L.plan_reconfig_rejects_unmasked_tier(st, target_model, supports):
  match supports:
    case True{}:
      {==}
    case False{}:
      {==}

def L.model_readback_mismatch_rejected(st, expected, gap, new_seq):
  match st:
    case K.MkCtrlState{hm, m, ht, t, s}:
      %nat_is_eq_add_succ_l(expected, gap) : {Bool.pick(K.ReadbackVerdict, _, K.RbOk{K.MkCtrlState{True{}, expected, False{}, K.NoTier{}, new_seq}}, K.RbRejectModel{}) == K.RbRejectModel{} : K.ReadbackVerdict}
      {==}

def L.model_readback_clears_stale_thought(st, expected, new_seq):
  match st:
    case K.MkCtrlState{hm, m, ht, t, s}:
      %nat_is_eq_refl_l(expected) : {L.rb_thought_cleared(Bool.pick(K.ReadbackVerdict, _, K.RbOk{K.MkCtrlState{True{}, expected, False{}, K.NoTier{}, new_seq}}, K.RbRejectModel{})) == True{} : Bool}
      {==}

def L.thought_readback_checks_model(st, expected_model, gap, expected_tier, has_t, rb_tier, new_seq):
  match st:
    case K.MkCtrlState{hm, m, ht, t, s}:
      %nat_is_eq_add_succ_l(expected_model, gap) : {Bool.pick(K.ReadbackVerdict, _, Bool.pick(K.ReadbackVerdict, Bool.and(has_t, K.tier_eq(rb_tier, expected_tier)), K.RbOk{K.MkCtrlState{True{}, expected_model, True{}, K.SomeTier{expected_tier}, new_seq}}, K.RbRejectThought{}), K.RbRejectModel{}) == K.RbRejectModel{} : K.ReadbackVerdict}
      {==}

def L.thought_readback_checks_thought(st, expected_model, expected_tier, rb_tier, new_seq):
  match st:
    case K.MkCtrlState{hm, m, ht, t, s}:
      %nat_is_eq_refl_l(expected_model) : {Bool.pick(K.ReadbackVerdict, _, K.RbRejectThought{}, K.RbRejectModel{}) == K.RbRejectThought{} : K.ReadbackVerdict}
      {==}

def L.parked_thought_equals_verified_active(hm, m, t, s):
  {==}

def L.parked_thought_none_when_unverified(hm, m, t, s):
  {==}

def L.stale_seq_never_overwrites_controls(lane, hm, m, ht, t, update_seq, gap, wf, hmo, rm, hto, rt):
  %nat_is_lt_add_succ_l(update_seq, gap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_lane_update(lane, hm, m, ht, t, update_seq, wf, hmo, rm, hto, rt)) == K.StaleInvalidate{} : K.DriftOutcome}
  {==}

def L.malformed_config_update_drifts(lane, hm, m, ht, t, seq, gap, hmo, rm, hto, rt):
  match lane:
    case K.CtrlProvider{}:
      %nat_is_lt_add_ge_l(seq, gap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}
    case K.CtrlSubscription{}:
      %nat_is_lt_add_ge_l(seq, gap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}

def L.empty_model_config_update_drifts(lane, hm, m, ht, t, seq, gap, rm, hto, rt):
  match lane:
    case K.CtrlProvider{}:
      %nat_is_lt_add_ge_l(seq, gap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}
    case K.CtrlSubscription{}:
      %nat_is_lt_add_ge_l(seq, gap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}

def L.model_drift_detected_both_lanes(lane, m, gap, ht, t, seq, sgap, hto, rt):
  match lane:
    case K.CtrlProvider{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, ht, t, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, 1n+gap), hto, rt)) == K.DriftDetected{} : K.DriftOutcome}
      %nat_is_eq_add_succ_l(m, gap) : {Bool.pick(K.DriftOutcome, Bool.and(_, Bool.pick(Bool, ht, Bool.and(hto, K.opt_tier_eq(rt, t)), True{})), K.DriftOk{K.MkCtrlState{True{}, m, ht, t, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}
    case K.CtrlSubscription{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, ht, t, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, 1n+gap), hto, rt)) == K.DriftDetected{} : K.DriftOutcome}
      %nat_is_eq_add_succ_l(m, gap) : {Bool.pick(K.DriftOutcome, Bool.and(_, Bool.pick(Bool, ht, Bool.and(hto, K.opt_tier_eq(rt, t)), True{})), K.DriftOk{K.MkCtrlState{True{}, m, ht, t, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}

def L.omitted_thought_drifts_both_lanes(lane, m, t, seq, sgap, rt):
  match lane:
    case K.CtrlProvider{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, True{}, t, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt)) == K.DriftDetected{} : K.DriftOutcome}
      %bool_and_false_r_l(Nat.is_eq(m, m)) : {Bool.pick(K.DriftOutcome, _, K.DriftOk{K.MkCtrlState{True{}, m, True{}, t, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}
    case K.CtrlSubscription{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, True{}, t, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt)) == K.DriftDetected{} : K.DriftOutcome}
      %bool_and_false_r_l(Nat.is_eq(m, m)) : {Bool.pick(K.DriftOutcome, _, K.DriftOk{K.MkCtrlState{True{}, m, True{}, t, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}

def L.thought_drift_detected_both_lanes(lane, m, seq, sgap):
  match lane:
    case K.CtrlProvider{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, True{}, K.SomeTier{K.TierHigh{}}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}})) == K.DriftDetected{} : K.DriftOutcome}
      %bool_and_false_r_l(Nat.is_eq(m, m)) : {Bool.pick(K.DriftOutcome, _, K.DriftOk{K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}
    case K.CtrlSubscription{}:
      %nat_is_lt_add_ge_l(seq, sgap) : {Bool.pick(K.DriftOutcome, _, K.StaleInvalidate{}, K.check_update_body(True{}, m, True{}, K.SomeTier{K.TierHigh{}}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}})) == K.DriftDetected{} : K.DriftOutcome}
      %bool_and_false_r_l(Nat.is_eq(m, m)) : {Bool.pick(K.DriftOutcome, _, K.DriftOk{K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, Nat.add(seq, sgap)}}, K.DriftDetected{}) == K.DriftDetected{} : K.DriftOutcome}
      {==}

def L.invalidate_clears_verified_controls(st, next_seq):
  match st:
    case K.MkCtrlState{hm, m, ht, t, s}:
      {==}

def L.cost_unknown(lane):
  match lane:
    case K.CtrlProvider{}:
      {==}
    case K.CtrlSubscription{}:
      {==}
