/** Thin typed adapter over core/controls/kernel.bend. */
import rawKernel from "./controls.generated.mjs";
import type {
  ControlLane as BendControlLane,
  CtrlState as BendCtrlState,
  EffortReq as BendEffortReq,
  OptTier as BendOptTier,
  Tier as BendTier,
  TierMask as BendTierMask,
} from "./controls.generated.mjs";
import { assertBool, assertNat, assertTag, expectRecord, nat } from "./host.ts";

const TIER_TAGS = ["TierLow", "TierMed", "TierHigh", "TierXHigh"] as const;
const OPT_TIER_TAGS = ["NoTier", "SomeTier"] as const;
const EFFORT_TAGS = [
  "EffNone",
  "EffOff",
  "EffMinimal",
  "EffLow",
  "EffMed",
  "EffHigh",
  "EffXHigh",
  "EffUnknown",
] as const;
const LANE_TAGS = ["CtrlProvider", "CtrlSubscription"] as const;
const FAMILY_TAGS = ["EmitNothing", "EmitBareOnly", "EmitTiersNoBare"] as const;
const RECONFIG_TAGS = [
  "CtrlReady",
  "NeedSetModel",
  "NeedSetThought",
  "RejectUnsupportedThought",
] as const;
const READBACK_TAGS = ["RbOk", "RbRejectModel", "RbRejectThought"] as const;
const DRIFT_TAGS = ["DriftOk", "DriftDetected", "StaleInvalidate"] as const;

export type TierTag = (typeof TIER_TAGS)[number];
export type EffortReqTag = (typeof EFFORT_TAGS)[number];
export type ControlLaneTag = (typeof LANE_TAGS)[number];
export type FamilyPolicyTag = (typeof FAMILY_TAGS)[number];

export interface TierMaskInput {
  readonly hasLow: boolean;
  readonly hasMed: boolean;
  readonly hasHigh: boolean;
  readonly hasXHigh: boolean;
}

export interface ControlState {
  readonly hasModel: boolean;
  readonly modelId: number;
  readonly hasThought: boolean;
  readonly thought: TierTag | undefined;
  readonly seq: number;
}

export type ReconfigPlanResult =
  | { readonly kind: "CtrlReady" }
  | { readonly kind: "NeedSetModel"; readonly targetModel: number }
  | { readonly kind: "NeedSetThought"; readonly targetThought: TierTag }
  | { readonly kind: "RejectUnsupportedThought"; readonly requested: TierTag };

export type ReadbackVerdictResult =
  | { readonly kind: "RbOk"; readonly state: ControlState }
  | { readonly kind: "RbRejectModel" }
  | { readonly kind: "RbRejectThought" };

export type DriftOutcomeResult =
  | { readonly kind: "DriftOk"; readonly state: ControlState }
  | { readonly kind: "DriftDetected" }
  | { readonly kind: "StaleInvalidate" };

function assertInputTag<T extends string>(
  value: unknown,
  allowed: readonly T[],
  context: string,
): T {
  if (typeof value !== "string" || !(allowed as readonly string[]).includes(value)) {
    throw new TypeError(`${context}: unexpected tag ${JSON.stringify(value)}; expected one of [${allowed.join(", ")}]`);
  }
  return value as T;
}

function toBendTier(tier: TierTag): BendTier {
  return { $: assertInputTag(tier, TIER_TAGS, "controls.toBendTier") };
}

function toBendOptTier(thought: TierTag | undefined): BendOptTier {
  if (thought === undefined) return { $: "NoTier" };
  return { $: "SomeTier", tier: toBendTier(thought) };
}

function readOptTier(value: unknown, context: string): TierTag | undefined {
  const tag = assertTag(value, OPT_TIER_TAGS, context);
  if (tag === "NoTier") return undefined;
  const rec = expectRecord(value, context);
  return assertTag(rec["tier"], TIER_TAGS, `${context}.tier`);
}

function toBendMask(mask: TierMaskInput): BendTierMask {
  return {
    $: "MkTierMask",
    has_low: assertBool(mask.hasLow, "controls.mask.hasLow"),
    has_med: assertBool(mask.hasMed, "controls.mask.hasMed"),
    has_high: assertBool(mask.hasHigh, "controls.mask.hasHigh"),
    has_xhigh: assertBool(mask.hasXHigh, "controls.mask.hasXHigh"),
  };
}

function toBendLane(lane: ControlLaneTag): BendControlLane {
  return { $: assertInputTag(lane, LANE_TAGS, "controls.toBendLane") };
}

function toBendEffort(req: EffortReqTag): BendEffortReq {
  return { $: assertInputTag(req, EFFORT_TAGS, "controls.toBendEffort") };
}

function toBendState(st: ControlState): BendCtrlState {
  return {
    $: "MkCtrlState",
    has_model: assertBool(st.hasModel, "controls.state.hasModel"),
    model_id: nat(st.modelId),
    has_thought: assertBool(st.hasThought, "controls.state.hasThought"),
    thought: toBendOptTier(st.thought),
    seq: nat(st.seq),
  };
}

function readCtrlState(value: unknown, context: string): ControlState {
  assertTag(value, ["MkCtrlState"] as const, context);
  const rec = expectRecord(value, context);
  return {
    hasModel: assertBool(rec["has_model"], `${context}.has_model`),
    modelId: assertNat(rec["model_id"], `${context}.model_id`),
    hasThought: assertBool(rec["has_thought"], `${context}.has_thought`),
    thought: readOptTier(rec["thought"], `${context}.thought`),
    seq: assertNat(rec["seq"], `${context}.seq`),
  };
}

export function initialControlState(seq = 0): ControlState {
  return {
    hasModel: false,
    modelId: 0,
    hasThought: false,
    thought: undefined,
    seq: nat(seq),
  };
}

export function tierMaskHas(mask: TierMaskInput, tier: TierTag): boolean {
  return assertBool(rawKernel.tier_mask_has(toBendMask(mask), toBendTier(tier)), "controls.tierMaskHas");
}

export function tierMaskCount(mask: TierMaskInput): number {
  return assertNat(rawKernel.tier_mask_count(toBendMask(mask)), "controls.tierMaskCount");
}

export function familyEmitPolicy(tierCount: number): FamilyPolicyTag {
  return assertTag(rawKernel.family_emit_policy(nat(tierCount)), FAMILY_TAGS, "controls.familyEmitPolicy");
}

export function preferredTier(req: EffortReqTag): TierTag | undefined {
  return readOptTier(rawKernel.preferred_tier(toBendEffort(req)), "controls.preferredTier");
}

export function clampTier(mask: TierMaskInput, desired: TierTag): TierTag | undefined {
  return readOptTier(rawKernel.clamp_tier(toBendMask(mask), toBendTier(desired)), "controls.clampTier");
}

export function planReconfig(
  state: ControlState,
  targetModel: number,
  req: EffortReqTag,
  mask: TierMaskInput,
  supportsThought: boolean,
): ReconfigPlanResult {
  const out = rawKernel.plan_reconfig(
    toBendState(state),
    nat(targetModel),
    toBendEffort(req),
    toBendMask(mask),
    assertBool(supportsThought, "controls.planReconfig.supportsThought"),
  );
  const tag = assertTag(out, RECONFIG_TAGS, "controls.planReconfig");
  if (tag === "CtrlReady") return { kind: "CtrlReady" };
  const rec = expectRecord(out, "controls.planReconfig");
  if (tag === "NeedSetModel") {
    return { kind: "NeedSetModel", targetModel: assertNat(rec["target_model"], "controls.planReconfig.target_model") };
  }
  if (tag === "NeedSetThought") {
    return {
      kind: "NeedSetThought",
      targetThought: assertTag(rec["target_thought"], TIER_TAGS, "controls.planReconfig.target_thought"),
    };
  }
  return {
    kind: "RejectUnsupportedThought",
    requested: assertTag(rec["requested"], TIER_TAGS, "controls.planReconfig.requested"),
  };
}

export function verifyModelReadback(
  state: ControlState,
  expectedModel: number,
  readbackOk: boolean,
  readbackModel: number,
  newSeq: number,
): ReadbackVerdictResult {
  const out = rawKernel.verify_model_readback(
    toBendState(state),
    nat(expectedModel),
    assertBool(readbackOk, "controls.verifyModelReadback.readbackOk"),
    nat(readbackModel),
    nat(newSeq),
  );
  const tag = assertTag(out, READBACK_TAGS, "controls.verifyModelReadback");
  if (tag === "RbOk") {
    const rec = expectRecord(out, "controls.verifyModelReadback");
    return { kind: "RbOk", state: readCtrlState(rec["state"], "controls.verifyModelReadback.state") };
  }
  return { kind: tag };
}

export function verifyThoughtReadback(
  state: ControlState,
  expectedModel: number,
  expectedTier: TierTag,
  readbackOk: boolean,
  readbackModel: number,
  readbackHasThought: boolean,
  readbackTier: TierTag,
  newSeq: number,
): ReadbackVerdictResult {
  const out = rawKernel.verify_thought_readback(
    toBendState(state),
    nat(expectedModel),
    toBendTier(expectedTier),
    assertBool(readbackOk, "controls.verifyThoughtReadback.readbackOk"),
    nat(readbackModel),
    assertBool(readbackHasThought, "controls.verifyThoughtReadback.readbackHasThought"),
    toBendTier(readbackTier),
    nat(newSeq),
  );
  const tag = assertTag(out, READBACK_TAGS, "controls.verifyThoughtReadback");
  if (tag === "RbOk") {
    const rec = expectRecord(out, "controls.verifyThoughtReadback");
    return { kind: "RbOk", state: readCtrlState(rec["state"], "controls.verifyThoughtReadback.state") };
  }
  return { kind: tag };
}

export function expectedParkedThought(state: ControlState): TierTag | undefined {
  return readOptTier(rawKernel.expected_parked_thought(toBendState(state)), "controls.expectedParkedThought");
}

export function checkTurnConfigUpdate(
  lane: ControlLaneTag,
  state: ControlState,
  updateSeq: number,
  payloadWellFormed: boolean,
  hasModelOpt: boolean,
  reportedModel: number,
  hasThoughtOpt: boolean,
  reportedThought: TierTag | undefined,
): DriftOutcomeResult {
  const out = rawKernel.check_turn_config_update(
    toBendLane(lane),
    toBendState(state),
    nat(updateSeq),
    assertBool(payloadWellFormed, "controls.checkTurnConfigUpdate.payloadWellFormed"),
    assertBool(hasModelOpt, "controls.checkTurnConfigUpdate.hasModelOpt"),
    nat(reportedModel),
    assertBool(hasThoughtOpt, "controls.checkTurnConfigUpdate.hasThoughtOpt"),
    toBendOptTier(reportedThought),
  );
  const tag = assertTag(out, DRIFT_TAGS, "controls.checkTurnConfigUpdate");
  if (tag === "DriftOk") {
    const rec = expectRecord(out, "controls.checkTurnConfigUpdate");
    return { kind: "DriftOk", state: readCtrlState(rec["state"], "controls.checkTurnConfigUpdate.state") };
  }
  return { kind: tag };
}

export function invalidateControls(state: ControlState, nextSeq: number): ControlState {
  return readCtrlState(rawKernel.invalidate_controls(toBendState(state), nat(nextSeq)), "controls.invalidateControls");
}

export function providerCostIsUnknown(lane: ControlLaneTag): boolean {
  return assertBool(rawKernel.provider_cost_is_unknown(toBendLane(lane)), "controls.providerCostIsUnknown");
}
