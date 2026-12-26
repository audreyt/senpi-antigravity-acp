/** Runtime interface of core/permissions/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type PermLane = Tag<"PermProvider" | "PermSubscription">;
export type ToolNameKind = Tag<
  "NameNone" | "NameBridgeCanonical" | "NameCallMcpTool" | "NameHarmlessBuiltin" | "NameOther"
>;
export type TitleKind = Tag<
  | "TitleNone"
  | "TitleBridgeCanonical"
  | "TitleCallMcpTool"
  | "TitleMcpBridge"
  | "TitleMcpOther"
  | "TitleOther"
>;
export type CallKind = Tag<"KindExecute" | "KindOther">;
export type BagValidity = Tag<"BagAbsent" | "BagValidHost" | "BagInvalid">;
export type OptionAvail = Tag<"MkOptionAvail"> & {
  readonly has_allow_once: boolean;
  readonly has_allow_always: boolean;
  readonly has_reject_once: boolean;
  readonly has_reject_always: boolean;
};
export type PermOutcome = Tag<
  "PickAllowOnce" | "PickAllowAlways" | "PickRejectOnce" | "PickRejectAlways" | "PickCancel"
>;
export type PermDecision = Tag<"MkPermDecision"> & {
  readonly allowed: boolean;
  readonly outcome: PermOutcome;
};
export type UpdateKind = Tag<"UpdToolCall" | "UpdToolCallUpdate">;
export type ToolStatus = Tag<"StatPending" | "StatActive" | "StatTerminal">;
export type GuardVerdict = Tag<
  "GuardAllow" | "GuardIgnore" | "GuardRefuseCancel" | "GuardRefuseCancelAndAbort"
>;

declare const kernel: {
  readonly bags_valid_host: (
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
  ) => boolean;
  readonly both_true: (a: boolean, b: boolean) => boolean;
  readonly resolve_bridge_from_title: (
    title_kind: TitleKind,
    call_kind: CallKind,
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
    title_matches_bag: boolean,
  ) => boolean;
  readonly resolve_bridge_target: (
    name_kind: ToolNameKind,
    title_kind: TitleKind,
    call_kind: CallKind,
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
    title_matches_bag: boolean,
  ) => boolean;
  readonly pick_allow_outcome: (opts: OptionAvail) => PermOutcome;
  readonly pick_reject_outcome: (opts: OptionAvail) => PermOutcome;
  readonly finalize_permission: (
    session_ok: boolean,
    turn_active: boolean,
    tool_call_id_ok: boolean,
    in_allowlist: boolean,
    bridge_ok: boolean,
    opts: OptionAvail,
  ) => PermDecision;
  readonly decide_permission: (
    lane: PermLane,
    session_ok: boolean,
    turn_active: boolean,
    tool_call_id_ok: boolean,
    in_allowlist: boolean,
    name_kind: ToolNameKind,
    title_kind: TitleKind,
    call_kind: CallKind,
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
    title_matches_bag: boolean,
    opts: OptionAvail,
  ) => PermDecision;
  readonly guard_provider_verdict: (
    status: ToolStatus,
    in_allowlist: boolean,
    bridge_ok: boolean,
  ) => GuardVerdict;
  readonly guard_provider_by_name: (
    status: ToolStatus,
    name_kind: ToolNameKind,
    title_kind: TitleKind,
    call_kind: CallKind,
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
    title_matches_bag: boolean,
    in_allowlist: boolean,
  ) => GuardVerdict;
  readonly guard_tool_update: (
    lane: PermLane,
    upd_kind: UpdateKind,
    status: ToolStatus,
    name_kind: ToolNameKind,
    title_kind: TitleKind,
    call_kind: CallKind,
    raw_bag: BagValidity,
    args_bag: BagValidity,
    bags_agree: boolean,
    title_matches_bag: boolean,
    in_allowlist: boolean,
  ) => GuardVerdict;
};

export default kernel;
