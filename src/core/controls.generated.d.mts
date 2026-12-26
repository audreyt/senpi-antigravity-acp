/** Runtime interface of core/controls/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type Tier = Tag<"TierLow" | "TierMed" | "TierHigh" | "TierXHigh">;
export type OptTier = Tag<"NoTier"> | (Tag<"SomeTier"> & { readonly tier: Tier });
export type EffortReq = Tag<
  | "EffNone"
  | "EffOff"
  | "EffMinimal"
  | "EffLow"
  | "EffMed"
  | "EffHigh"
  | "EffXHigh"
  | "EffUnknown"
>;
export type TierMask = Tag<"MkTierMask"> & {
  readonly has_low: boolean;
  readonly has_med: boolean;
  readonly has_high: boolean;
  readonly has_xhigh: boolean;
};
export type ControlLane = Tag<"CtrlProvider" | "CtrlSubscription">;
export type CtrlState = Tag<"MkCtrlState"> & {
  readonly has_model: boolean;
  readonly model_id: number;
  readonly has_thought: boolean;
  readonly thought: OptTier;
  readonly seq: number;
};
export type ReconfigPlan =
  | Tag<"CtrlReady">
  | (Tag<"NeedSetModel"> & { readonly target_model: number })
  | (Tag<"NeedSetThought"> & { readonly target_thought: Tier })
  | (Tag<"RejectUnsupportedThought"> & { readonly requested: Tier });
export type ReadbackVerdict =
  | (Tag<"RbOk"> & { readonly state: CtrlState })
  | Tag<"RbRejectModel" | "RbRejectThought">;
export type DriftOutcome =
  | (Tag<"DriftOk"> & { readonly state: CtrlState })
  | Tag<"DriftDetected" | "StaleInvalidate">;
export type FamilyPolicy = Tag<"EmitNothing" | "EmitBareOnly" | "EmitTiersNoBare">;

declare const kernel: {
  readonly tier_eq: (a: Tier, b: Tier) => boolean;
  readonly opt_tier_eq: (a: OptTier, b: OptTier) => boolean;
  readonly tier_mask_has: (mask: TierMask, tier: Tier) => boolean;
  readonly tier_mask_count: (mask: TierMask) => number;
  readonly family_emit_policy: (tier_count: number) => FamilyPolicy;
  readonly preferred_tier: (req: EffortReq) => OptTier;
  readonly clamp_tier: (mask: TierMask, desired: Tier) => OptTier;
  readonly plan_reconfig: (
    st: CtrlState,
    target_model: number,
    req: EffortReq,
    mask: TierMask,
    supports_thought: boolean,
  ) => ReconfigPlan;
  readonly verify_model_readback: (
    st: CtrlState,
    expected_model: number,
    readback_ok: boolean,
    readback_model: number,
    new_seq: number,
  ) => ReadbackVerdict;
  readonly verify_thought_readback: (
    st: CtrlState,
    expected_model: number,
    expected_tier: Tier,
    readback_ok: boolean,
    readback_model: number,
    readback_has_thought: boolean,
    readback_tier: Tier,
    new_seq: number,
  ) => ReadbackVerdict;
  readonly expected_parked_thought: (st: CtrlState) => OptTier;
  readonly check_turn_config_update: (
    lane: ControlLane,
    st: CtrlState,
    update_seq: number,
    payload_well_formed: boolean,
    has_model_opt: boolean,
    reported_model: number,
    has_thought_opt: boolean,
    reported_thought: OptTier,
  ) => DriftOutcome;
  readonly invalidate_controls: (st: CtrlState, next_seq: number) => CtrlState;
  readonly provider_cost_is_unknown: (lane: ControlLane) => boolean;
};

export default kernel;
