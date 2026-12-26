/** Thin typed adapter over core/budget/kernel.bend. */
import rawKernel from "./budget.generated.mjs";
import type { NatList as BendNatList } from "./budget.generated.mjs";
import { assertBool, assertNat, assertTag, expectRecord, nat, toMonomorphicList } from "./host.ts";

const PASS_TAGS = ["Pass1", "Pass2", "Pass3"] as const;
const SCHEMA_KW_TAGS = [
  "KwStructural",
  "KwSchemaMap",
  "KwLiteral",
  "KwConstraint",
  "KwAnnotation",
  "KwOther",
] as const;
const EXPOSURE_TAGS = ["ExpDirect", "ExpSearch", "ExpHidden"] as const;
const CLIP_TAGS = ["ClipUnchanged", "ClipSlices"] as const;

export type PassIdTag = (typeof PASS_TAGS)[number];
export type SchemaKwClassTag = (typeof SCHEMA_KW_TAGS)[number];
export type ToolExposureTag = (typeof EXPOSURE_TAGS)[number];

export interface SuffixPlanResult {
  readonly keptCount: number;
  readonly keptCost: number;
  readonly droppedCount: number;
}

export interface ImgKeepPlanResult {
  readonly keptCount: number;
  readonly keptBytes: number;
  readonly droppedCount: number;
}

export type ClipPlanResult =
  | { readonly kind: "ClipUnchanged" }
  | { readonly kind: "ClipSlices"; readonly headLen: number; readonly tailLen: number; readonly markerLen: number };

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

function toBendNatList(items: readonly number[]): BendNatList {
  return toMonomorphicList<number, BendNatList>(
    items.map((v) => nat(v)),
    () => ({ $: "NatNil" }),
    (head, tail) => ({ $: "NatCons", head, tail }),
  );
}

export function selectCompactionPass(pass1Size: number, pass2Size: number, maxSize: number): PassIdTag {
  return assertTag(
    rawKernel.select_compaction_pass(nat(pass1Size), nat(pass2Size), nat(maxSize)),
    PASS_TAGS,
    "budget.selectCompactionPass",
  );
}

export function canCollapseConstUnion(
  branchCount: number,
  allConst: boolean,
  hasDuplicates: boolean,
  hasExistingEnum: boolean,
  hasDualUnion: boolean,
): boolean {
  return assertBool(
    rawKernel.can_collapse_const_union(
      nat(branchCount),
      assertBool(allConst, "budget.canCollapseConstUnion.allConst"),
      assertBool(hasDuplicates, "budget.canCollapseConstUnion.hasDuplicates"),
      assertBool(hasExistingEnum, "budget.canCollapseConstUnion.hasExistingEnum"),
      assertBool(hasDualUnion, "budget.canCollapseConstUnion.hasDualUnion"),
    ),
    "budget.canCollapseConstUnion",
  );
}

export function canNarrowRootBranch(
  additionalPropsIsTrue: boolean,
  hasRecursiveUnevalProps: boolean,
  hasIdKeyword: boolean,
): boolean {
  return assertBool(
    rawKernel.can_narrow_root_branch(
      assertBool(additionalPropsIsTrue, "budget.canNarrowRootBranch.additionalPropsIsTrue"),
      assertBool(hasRecursiveUnevalProps, "budget.canNarrowRootBranch.hasRecursiveUnevalProps"),
      assertBool(hasIdKeyword, "budget.canNarrowRootBranch.hasIdKeyword"),
    ),
    "budget.canNarrowRootBranch",
  );
}

export function shouldPreserveVerbatim(kw: SchemaKwClassTag): boolean {
  return assertBool(
    rawKernel.should_preserve_verbatim({ $: assertInputTag(kw, SCHEMA_KW_TAGS, "budget.shouldPreserveVerbatim") }),
    "budget.shouldPreserveVerbatim",
  );
}

export function computeHistoryBudget(totalCap: number, reservedOverhead: number, floorCap: number): number {
  return assertNat(
    rawKernel.compute_history_budget(nat(totalCap), nat(reservedOverhead), nat(floorCap)),
    "budget.computeHistoryBudget",
  );
}

/** Plan newest-first suffix retention within `budget` (reverse chronological costs before calling). */
export function planSuffixFit(costsNewestFirst: readonly number[], budget: number): SuffixPlanResult {
  const out = rawKernel.plan_suffix_fit(toBendNatList(costsNewestFirst), nat(budget));
  assertTag(out, ["MkSuffixPlan"] as const, "budget.planSuffixFit");
  const rec = expectRecord(out, "budget.planSuffixFit");
  return {
    keptCount: assertNat(rec["kept_count"], "budget.planSuffixFit.kept_count"),
    keptCost: assertNat(rec["kept_cost"], "budget.planSuffixFit.kept_cost"),
    droppedCount: assertNat(rec["dropped_count"], "budget.planSuffixFit.dropped_count"),
  };
}

/** Plan newest-first image retention within `maxCount` and `maxBytes` (reverse chronological sizes before calling). */
export function planImageKeep(
  sizesNewestFirst: readonly number[],
  maxCount: number,
  maxBytes: number,
): ImgKeepPlanResult {
  const out = rawKernel.plan_image_keep(toBendNatList(sizesNewestFirst), nat(maxCount), nat(maxBytes));
  assertTag(out, ["MkImgKeepPlan"] as const, "budget.planImageKeep");
  const rec = expectRecord(out, "budget.planImageKeep");
  return {
    keptCount: assertNat(rec["kept_count"], "budget.planImageKeep.kept_count"),
    keptBytes: assertNat(rec["kept_bytes"], "budget.planImageKeep.kept_bytes"),
    droppedCount: assertNat(rec["dropped_count"], "budget.planImageKeep.dropped_count"),
  };
}

export function planToolRefCount(itemCount: number, maxTotal: number, footerReserve: number): number {
  return assertNat(
    rawKernel.plan_tool_ref_count(nat(itemCount), nat(maxTotal), nat(footerReserve)),
    "budget.planToolRefCount",
  );
}

export function planClip(textLen: number, maxLen: number, markerLen: number): ClipPlanResult {
  const out = rawKernel.plan_clip(nat(textLen), nat(maxLen), nat(markerLen));
  const tag = assertTag(out, CLIP_TAGS, "budget.planClip");
  if (tag === "ClipUnchanged") return { kind: "ClipUnchanged" };
  const rec = expectRecord(out, "budget.planClip");
  return {
    kind: "ClipSlices",
    headLen: assertNat(rec["head_len"], "budget.planClip.head_len"),
    tailLen: assertNat(rec["tail_len"], "budget.planClip.tail_len"),
    markerLen: assertNat(rec["marker_len"], "budget.planClip.marker_len"),
  };
}

export function isBridgeDiscoverable(exposure: ToolExposureTag): boolean {
  return assertBool(
    rawKernel.is_bridge_discoverable({ $: assertInputTag(exposure, EXPOSURE_TAGS, "budget.isBridgeDiscoverable") }),
    "budget.isBridgeDiscoverable",
  );
}

export function capSiblings(count: number, cap: number): number {
  return assertNat(rawKernel.cap_siblings(nat(count), nat(cap)), "budget.capSiblings");
}
