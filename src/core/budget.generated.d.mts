/** Runtime interface of core/budget/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type NatList =
  | Tag<"NatNil">
  | (Tag<"NatCons"> & { readonly head: number; readonly tail: NatList });
export type PassId = Tag<"Pass1" | "Pass2" | "Pass3">;
export type SchemaKwClass = Tag<
  | "KwStructural"
  | "KwSchemaMap"
  | "KwLiteral"
  | "KwConstraint"
  | "KwAnnotation"
  | "KwOther"
>;
export type ToolExposure = Tag<"ExpDirect" | "ExpSearch" | "ExpHidden">;
export type SuffixPlan = Tag<"MkSuffixPlan"> & {
  readonly kept_count: number;
  readonly kept_cost: number;
  readonly dropped_count: number;
};
export type ImgKeepPlan = Tag<"MkImgKeepPlan"> & {
  readonly kept_count: number;
  readonly kept_bytes: number;
  readonly dropped_count: number;
};
export type ClipPlan =
  | Tag<"ClipUnchanged">
  | (Tag<"ClipSlices"> & {
      readonly head_len: number;
      readonly tail_len: number;
      readonly marker_len: number;
    });

declare const kernel: {
  readonly nat_list_len: (xs: NatList) => number;
  readonly pass_rank: (p: PassId) => number;
  readonly select_compaction_pass: (pass1_size: number, pass2_size: number, max_size: number) => PassId;
  readonly can_collapse_const_union: (
    branch_count: number,
    all_const: boolean,
    has_duplicates: boolean,
    has_existing_enum: boolean,
    has_dual_union: boolean,
  ) => boolean;
  readonly can_narrow_root_branch: (
    additional_props_is_true: boolean,
    has_recursive_uneval_props: boolean,
    has_id_keyword: boolean,
  ) => boolean;
  readonly should_preserve_verbatim: (kw: SchemaKwClass) => boolean;
  readonly compute_history_budget: (total_cap: number, reserved_overhead: number, floor_cap: number) => number;
  readonly plan_suffix_fit: (costs: NatList, budget: number) => SuffixPlan;
  readonly plan_image_keep: (sizes: NatList, max_count: number, max_bytes: number) => ImgKeepPlan;
  readonly plan_tool_ref_count: (item_count: number, max_total: number, footer_reserve: number) => number;
  readonly plan_clip: (text_len: number, max_len: number, marker_len: number) => ClipPlan;
  readonly clip_plan_len: (plan: ClipPlan, text_len: number) => number;
  readonly is_bridge_discoverable: (exp: ToolExposure) => boolean;
  readonly cap_siblings: (count: number, cap: number) => number;
};

export default kernel;
