import { assertBool, assertTag, expectRecord } from "./host.ts";
import permissionsKernel, {
  type BagValidity,
  type CallKind,
  type OptionAvail,
  type PermLane,
  type TitleKind,
  type ToolNameKind,
  type ToolStatus,
  type UpdateKind,
} from "./permissions.generated.mjs";

export { permissionsKernel };

const PERM_LANES = ["PermProvider", "PermSubscription"] as const;
const TOOL_NAME_KINDS = [
  "NameNone",
  "NameBridgeCanonical",
  "NameCallMcpTool",
  "NameHarmlessBuiltin",
  "NameOther",
] as const;
const TITLE_KINDS = [
  "TitleNone",
  "TitleBridgeCanonical",
  "TitleCallMcpTool",
  "TitleMcpBridge",
  "TitleMcpOther",
  "TitleOther",
] as const;
const CALL_KINDS = ["KindExecute", "KindOther"] as const;
const BAG_VALIDITIES = ["BagAbsent", "BagValidHost", "BagInvalid"] as const;
const PERM_OUTCOMES = [
  "PickAllowOnce",
  "PickAllowAlways",
  "PickRejectOnce",
  "PickRejectAlways",
  "PickCancel",
] as const;
const UPDATE_KINDS = ["UpdToolCall", "UpdToolCallUpdate"] as const;
const TOOL_STATUSES = ["StatPending", "StatActive", "StatTerminal"] as const;
const GUARD_VERDICTS = [
  "GuardAllow",
  "GuardIgnore",
  "GuardRefuseCancel",
  "GuardRefuseCancelAndAbort",
] as const;

export type PermLaneTag = (typeof PERM_LANES)[number];
export type ToolNameKindTag = (typeof TOOL_NAME_KINDS)[number];
export type TitleKindTag = (typeof TITLE_KINDS)[number];
export type CallKindTag = (typeof CALL_KINDS)[number];
export type BagValidityTag = (typeof BAG_VALIDITIES)[number];
export type PermOutcomeTag = (typeof PERM_OUTCOMES)[number];
export type UpdateKindTag = (typeof UPDATE_KINDS)[number];
export type ToolStatusTag = (typeof TOOL_STATUSES)[number];
export type GuardVerdictTag = (typeof GUARD_VERDICTS)[number];

export interface OptionAvailInput {
  readonly hasAllowOnce: boolean;
  readonly hasAllowAlways: boolean;
  readonly hasRejectOnce: boolean;
  readonly hasRejectAlways: boolean;
}

export interface PermDecisionResult {
  readonly allowed: boolean;
  readonly outcome: PermOutcomeTag;
}

function toPermLane(tag: PermLaneTag): PermLane {
  return { $: assertTag({ $: tag }, PERM_LANES, "permissions.lane") };
}

function toToolNameKind(tag: ToolNameKindTag): ToolNameKind {
  return { $: assertTag({ $: tag }, TOOL_NAME_KINDS, "permissions.toolNameKind") };
}

function toTitleKind(tag: TitleKindTag): TitleKind {
  return { $: assertTag({ $: tag }, TITLE_KINDS, "permissions.titleKind") };
}

function toCallKind(tag: CallKindTag): CallKind {
  return { $: assertTag({ $: tag }, CALL_KINDS, "permissions.callKind") };
}

function toBagValidity(tag: BagValidityTag): BagValidity {
  return { $: assertTag({ $: tag }, BAG_VALIDITIES, "permissions.bagValidity") };
}

function toOptionAvail(opts: OptionAvailInput): OptionAvail {
  return {
    $: "MkOptionAvail",
    has_allow_once: Boolean(opts.hasAllowOnce),
    has_allow_always: Boolean(opts.hasAllowAlways),
    has_reject_once: Boolean(opts.hasRejectOnce),
    has_reject_always: Boolean(opts.hasRejectAlways),
  };
}

function toUpdateKind(tag: UpdateKindTag): UpdateKind {
  return { $: assertTag({ $: tag }, UPDATE_KINDS, "permissions.updateKind") };
}

function toToolStatus(tag: ToolStatusTag): ToolStatus {
  return { $: assertTag({ $: tag }, TOOL_STATUSES, "permissions.toolStatus") };
}

export function resolveBridgeTarget(
  nameKind: ToolNameKindTag,
  titleKind: TitleKindTag,
  callKind: CallKindTag,
  rawBag: BagValidityTag,
  argsBag: BagValidityTag,
  bagsAgree: boolean,
  titleMatchesBag: boolean,
): boolean {
  return assertBool(
    permissionsKernel.resolve_bridge_target(
      toToolNameKind(nameKind),
      toTitleKind(titleKind),
      toCallKind(callKind),
      toBagValidity(rawBag),
      toBagValidity(argsBag),
      Boolean(bagsAgree),
      Boolean(titleMatchesBag),
    ),
    "permissions.resolveBridgeTarget",
  );
}

export function decidePermission(
  lane: PermLaneTag,
  sessionOk: boolean,
  turnActive: boolean,
  toolCallIdOk: boolean,
  inAllowlist: boolean,
  nameKind: ToolNameKindTag,
  titleKind: TitleKindTag,
  callKind: CallKindTag,
  rawBag: BagValidityTag,
  argsBag: BagValidityTag,
  bagsAgree: boolean,
  titleMatchesBag: boolean,
  opts: OptionAvailInput,
): PermDecisionResult {
  const decision = permissionsKernel.decide_permission(
    toPermLane(lane),
    Boolean(sessionOk),
    Boolean(turnActive),
    Boolean(toolCallIdOk),
    Boolean(inAllowlist),
    toToolNameKind(nameKind),
    toTitleKind(titleKind),
    toCallKind(callKind),
    toBagValidity(rawBag),
    toBagValidity(argsBag),
    Boolean(bagsAgree),
    Boolean(titleMatchesBag),
    toOptionAvail(opts),
  );
  assertTag(decision, ["MkPermDecision"] as const, "permissions.decidePermission");
  const rec = expectRecord(decision, "permissions.decidePermission");
  return {
    allowed: assertBool(rec.allowed, "permissions.decidePermission.allowed"),
    outcome: assertTag(rec.outcome, PERM_OUTCOMES, "permissions.decidePermission.outcome"),
  };
}

export function guardToolUpdate(
  lane: PermLaneTag,
  updKind: UpdateKindTag,
  status: ToolStatusTag,
  nameKind: ToolNameKindTag,
  titleKind: TitleKindTag,
  callKind: CallKindTag,
  rawBag: BagValidityTag,
  argsBag: BagValidityTag,
  bagsAgree: boolean,
  titleMatchesBag: boolean,
  inAllowlist: boolean,
): GuardVerdictTag {
  return assertTag(
    permissionsKernel.guard_tool_update(
      toPermLane(lane),
      toUpdateKind(updKind),
      toToolStatus(status),
      toToolNameKind(nameKind),
      toTitleKind(titleKind),
      toCallKind(callKind),
      toBagValidity(rawBag),
      toBagValidity(argsBag),
      Boolean(bagsAgree),
      Boolean(titleMatchesBag),
      Boolean(inAllowlist),
    ),
    GUARD_VERDICTS,
    "permissions.guardToolUpdate",
  );
}
