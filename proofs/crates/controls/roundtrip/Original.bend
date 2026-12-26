import Base

# Model thinking tiers and control-state transitions (G2, H8, M1, SUB1, T4).

type Tier is Data:
  TierLow{}
  TierMed{}
  TierHigh{}
  TierXHigh{}

type OptTier is Data:
  NoTier{}
  SomeTier{tier: Tier}

type EffortReq is Data:
  EffNone{}
  EffOff{}
  EffMinimal{}
  EffLow{}
  EffMed{}
  EffHigh{}
  EffXHigh{}
  EffUnknown{}

type TierMask is Data:
  MkTierMask{has_low: Bool, has_med: Bool, has_high: Bool, has_xhigh: Bool}

type ControlLane is Data:
  CtrlProvider{}
  CtrlSubscription{}

type CtrlState is Data:
  MkCtrlState{has_model: Bool, model_id: Nat, has_thought: Bool, thought: OptTier, seq: Nat}

type ReconfigPlan is Data:
  CtrlReady{}
  NeedSetModel{target_model: Nat}
  NeedSetThought{target_thought: Tier}
  RejectUnsupportedThought{requested: Tier}

type ReadbackVerdict is Data:
  RbOk{state: CtrlState}
  RbRejectModel{}
  RbRejectThought{}

type DriftOutcome is Data:
  DriftOk{state: CtrlState}
  DriftDetected{}
  StaleInvalidate{}

type FamilyPolicy is Data:
  EmitNothing{}
  EmitBareOnly{}
  EmitTiersNoBare{}

def tier_to_nat(t: Tier) -> Nat:
  match t:
    case TierLow{}:
      0n
    case TierMed{}:
      1n
    case TierHigh{}:
      2n
    case TierXHigh{}:
      3n

def tier_eq(a: Tier, b: Tier) -> Bool:
  Nat.is_eq(tier_to_nat(a), tier_to_nat(b))

def opt_tier_to_nat(t: OptTier) -> Nat:
  match t:
    case NoTier{}:
      0n
    case SomeTier{x}:
      1n+tier_to_nat(x)

def opt_tier_eq(a: OptTier, b: OptTier) -> Bool:
  Nat.is_eq(opt_tier_to_nat(a), opt_tier_to_nat(b))

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def tier_mask_has(mask: TierMask, tier: Tier) -> Bool:
  match mask tier:
    case MkTierMask{l, m, h, x} TierLow{}:
      l
    case MkTierMask{l, m, h, x} TierMed{}:
      m
    case MkTierMask{l, m, h, x} TierHigh{}:
      h
    case MkTierMask{l, m, h, x} TierXHigh{}:
      x

def tier_mask_count(mask: TierMask) -> Nat:
  match mask:
    case MkTierMask{l, m, h, x}:
      Nat.add(Nat.add(bool_to_nat(l), bool_to_nat(m)), Nat.add(bool_to_nat(h), bool_to_nat(x)))

# Families with 2+ tiers emit only tiered entries and never a bare baseId.
def family_emit_policy(tier_count: Nat) -> FamilyPolicy:
  match tier_count:
    case 0n:
      EmitNothing{}
    case 1n:
      EmitBareOnly{}
    case 2n+rest:
      EmitTiersNoBare{}

def preferred_tier(req: EffortReq) -> OptTier:
  match req:
    case EffNone{}:
      NoTier{}
    case EffOff{}:
      NoTier{}
    case EffMinimal{}:
      SomeTier{TierLow{}}
    case EffLow{}:
      SomeTier{TierLow{}}
    case EffMed{}:
      SomeTier{TierMed{}}
    case EffHigh{}:
      SomeTier{TierHigh{}}
    case EffXHigh{}:
      SomeTier{TierXHigh{}}
    case EffUnknown{}:
      NoTier{}

def pick_first_tier(+mask: TierMask, +t1: Tier, +t2: Tier, +t3: Tier, +t4: Tier) -> OptTier:
  Bool.pick(OptTier, tier_mask_has(mask, t1), SomeTier{t1},
    Bool.pick(OptTier, tier_mask_has(mask, t2), SomeTier{t2},
      Bool.pick(OptTier, tier_mask_has(mask, t3), SomeTier{t3},
        Bool.pick(OptTier, tier_mask_has(mask, t4), SomeTier{t4}, NoTier{}))))

def clamp_tier(mask: TierMask, desired: Tier) -> OptTier:
  match desired:
    case TierLow{}:
      pick_first_tier(mask, TierLow{}, TierMed{}, TierHigh{}, TierXHigh{})
    case TierMed{}:
      pick_first_tier(mask, TierMed{}, TierLow{}, TierHigh{}, TierXHigh{})
    case TierHigh{}:
      pick_first_tier(mask, TierHigh{}, TierMed{}, TierLow{}, TierXHigh{})
    case TierXHigh{}:
      pick_first_tier(mask, TierXHigh{}, TierHigh{}, TierMed{}, TierLow{})

def check_want(want: OptTier, model_ok: Bool, +target_model: Nat, has_thought: Bool, thought: OptTier) -> ReconfigPlan:
  match want:
    case NoTier{}:
      Bool.pick(ReconfigPlan, model_ok, CtrlReady{}, NeedSetModel{target_model})
    case SomeTier{+desired}:
      thought_ok = Bool.and(has_thought, opt_tier_eq(thought, SomeTier{desired}))
      Bool.pick(ReconfigPlan, model_ok,
        Bool.pick(ReconfigPlan, thought_ok, CtrlReady{}, NeedSetThought{desired}),
        NeedSetModel{target_model})

def check_model_then_thought(st: CtrlState, +target_model: Nat, want: OptTier) -> ReconfigPlan:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      model_ok = Bool.and(has_model, Nat.is_eq(model_id, target_model))
      check_want(want, model_ok, target_model, has_thought, thought)

def plan_reconfig_pref(pref: OptTier, st: CtrlState, target_model: Nat, mask: TierMask, supports_thought: Bool) -> ReconfigPlan:
  match pref:
    case NoTier{}:
      check_model_then_thought(st, target_model, NoTier{})
    case SomeTier{+desired}:
      supported = Bool.and(supports_thought, tier_mask_has(mask, desired))
      Bool.pick(ReconfigPlan, supported,
        check_model_then_thought(st, target_model, SomeTier{desired}),
        RejectUnsupportedThought{desired})

def plan_reconfig(st: CtrlState, target_model: Nat, req: EffortReq, mask: TierMask, supports_thought: Bool) -> ReconfigPlan:
  plan_reconfig_pref(preferred_tier(req), st, target_model, mask, supports_thought)

# Switching or verifying the model always clears stale thought (G2).
def verify_model_readback(st: CtrlState, +expected_model: Nat, readback_ok: Bool, readback_model: Nat, new_seq: Nat) -> ReadbackVerdict:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      ok = Bool.and(readback_ok, Nat.is_eq(readback_model, expected_model))
      Bool.pick(ReadbackVerdict, ok,
        RbOk{MkCtrlState{True{}, expected_model, False{}, NoTier{}, new_seq}},
        RbRejectModel{})

# Thought readback verifies both model and thought tier.
def verify_thought_readback(st: CtrlState, +expected_model: Nat, +expected_tier: Tier, readback_ok: Bool, readback_model: Nat, readback_has_thought: Bool, readback_tier: Tier, new_seq: Nat) -> ReadbackVerdict:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      model_ok = Bool.and(readback_ok, Nat.is_eq(readback_model, expected_model))
      thought_ok = Bool.and(readback_has_thought, tier_eq(readback_tier, expected_tier))
      Bool.pick(ReadbackVerdict, model_ok,
        Bool.pick(ReadbackVerdict, thought_ok,
          RbOk{MkCtrlState{True{}, expected_model, True{}, SomeTier{expected_tier}, new_seq}},
          RbRejectThought{}),
        RbRejectModel{})

# Parked expectedControls.thought equals verified active thought (T4).
def expected_parked_thought(st: CtrlState) -> OptTier:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      Bool.pick(OptTier, has_thought, thought, NoTier{})

def check_update_body(has_model: Bool, +model_id: Nat, +has_thought: Bool, +thought: OptTier, update_seq: Nat, payload_well_formed: Bool, has_model_opt: Bool, reported_model: Nat, has_thought_opt: Bool, reported_thought: OptTier) -> DriftOutcome:
  base_ok = Bool.and(payload_well_formed, Bool.and(has_model_opt, Bool.and(has_model, Nat.is_eq(reported_model, model_id))))
  thought_ok = Bool.pick(Bool, has_thought, Bool.and(has_thought_opt, opt_tier_eq(reported_thought, thought)), True{})
  Bool.pick(DriftOutcome, Bool.and(base_ok, thought_ok),
    DriftOk{MkCtrlState{True{}, model_id, has_thought, thought, update_seq}},
    DriftDetected{})

def check_lane_update(lane: ControlLane, has_model: Bool, model_id: Nat, has_thought: Bool, thought: OptTier, update_seq: Nat, payload_well_formed: Bool, has_model_opt: Bool, reported_model: Nat, has_thought_opt: Bool, reported_thought: OptTier) -> DriftOutcome:
  match lane:
    case CtrlProvider{}:
      check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)
    case CtrlSubscription{}:
      check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)

# Enforces monotonic seq (H8), payload completeness (SUB1), and drift checks in both lanes.
def check_turn_config_update(lane: ControlLane, st: CtrlState, +update_seq: Nat, payload_well_formed: Bool, has_model_opt: Bool, reported_model: Nat, has_thought_opt: Bool, reported_thought: OptTier) -> DriftOutcome:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      Bool.pick(DriftOutcome, Nat.is_lt(update_seq, seq),
        StaleInvalidate{},
        check_lane_update(lane, has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought))

def invalidate_controls(st: CtrlState, next_seq: Nat) -> CtrlState:
  match st:
    case MkCtrlState{has_model, model_id, has_thought, thought, seq}:
      MkCtrlState{False{}, 0n, False{}, NoTier{}, next_seq}

# Upstream ACP does not expose billing cost; never report synthetic zero cost (M1).
def provider_cost_is_unknown(lane: ControlLane) -> Bool:
  match lane:
    case CtrlProvider{}:
      True{}
    case CtrlSubscription{}:
      True{}
