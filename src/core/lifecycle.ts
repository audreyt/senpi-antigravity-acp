/** Thin typed adapter over core/lifecycle/kernel.bend. */
import rawKernel from "./lifecycle.generated.mjs";
import type {
  BranchList as BendBranchList,
  BridgeState as BendBridgeState,
  CallState as BendCallState,
} from "./lifecycle.generated.mjs";
import { assertBool, assertTag, expectRecord, nat, toMonomorphicList } from "./host.ts";

const SESS_PHASE_TAGS = [
  "PhaseIdle",
  "PhaseStarting",
  "PhaseActive",
  "PhaseParked",
  "PhaseDetaching",
  "PhaseDetachedReady",
  "PhaseClosed",
] as const;
const CONT_DECISION_TAGS = [
  "ContResume",
  "ContDeltaIdle",
  "ContFreshSpawn",
  "ContBusyError",
] as const;
const PENDING_MIX_TAGS = [
  "MixNone",
  "MixAllParked",
  "MixAllDetached",
  "MixPartial",
] as const;
const TOOL_RES_TAGS = [
  "ResNoOp",
  "ResReplyParked",
  "ResDetachFirst",
  "ResReplyDetached",
] as const;
const CALL_STATE_TAGS = [
  "CallQueued",
  "CallActive",
  "CallParked",
  "CallDetaching",
  "CallDetached",
  "CallAborted",
] as const;
const CALL_EVENT_TAGS = [
  "EvClaim",
  "EvPark",
  "EvBeginDetach",
  "EvAbort",
  "EvFinishDetach",
  "EvComplete",
  "EvReset",
] as const;
const BRANCH_ENTRY_TAGS = [
  "BrNone",
  "BrBindingValid",
  "BrBindingCorrupt",
  "BrCompaction",
] as const;
const BIND_LOOKUP_TAGS = ["BindNone", "BindFound"] as const;
const BRIDGE_STOP_TAGS = ["KeepBridge", "StopBridge"] as const;
const CLEANUP_TAGS = [
  "RemoveNow",
  "PreserveLiveOwner",
  "PreserveGenMismatch",
  "PreserveInUse",
] as const;
const TURN_TRANSITION_EVENT_TAGS = [
  "TurnBeginDispatch",
  "TurnResumeParked",
  "TurnEndOrCancel",
] as const;
const TURN_TRANSITION_RESULT_TAGS = ["MkTurnTransition"] as const;

export type SessPhaseTag = (typeof SESS_PHASE_TAGS)[number];
export type ContDecisionTag = (typeof CONT_DECISION_TAGS)[number];
export type PendingMixTag = (typeof PENDING_MIX_TAGS)[number];
export type ToolResActionTag = (typeof TOOL_RES_TAGS)[number];
export type CallEventTag = (typeof CALL_EVENT_TAGS)[number];
export type BranchEntryTag = (typeof BRANCH_ENTRY_TAGS)[number];
export type BindLookupTag = (typeof BIND_LOOKUP_TAGS)[number];
export type BridgeStopTag = (typeof BRIDGE_STOP_TAGS)[number];
export type CleanupDecisionTag = (typeof CLEANUP_TAGS)[number];
export type TurnTransitionEventTag = (typeof TURN_TRANSITION_EVENT_TAGS)[number];

export interface TurnTransitionResult {
  readonly allowed: boolean;
  readonly nextPhase: SessPhaseTag;
  readonly turnActive: boolean;
}

export type CallStateValue =
  | { readonly kind: "CallQueued" | "CallActive" | "CallParked" | "CallDetached" | "CallAborted" }
  | { readonly kind: "CallDetaching"; readonly aborted: boolean };

export interface BridgeStateInput {
  readonly isRunning: boolean;
  readonly activeLeases: number;
  readonly hasPendingIo: boolean;
}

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

function toBendCallState(st: CallStateValue): BendCallState {
  const kind = assertInputTag(st.kind, CALL_STATE_TAGS, "lifecycle.toBendCallState");
  if (kind === "CallDetaching") {
    const det = st as { readonly kind: "CallDetaching"; readonly aborted: boolean };
    return { $: "CallDetaching", aborted: assertBool(det.aborted, "lifecycle.callState.aborted") };
  }
  return { $: kind };
}

function readCallState(value: unknown, context: string): CallStateValue {
  const tag = assertTag(value, CALL_STATE_TAGS, context);
  if (tag === "CallDetaching") {
    const rec = expectRecord(value, context);
    return { kind: "CallDetaching", aborted: assertBool(rec["aborted"], `${context}.aborted`) };
  }
  return { kind: tag };
}

function toBendBranchList(entriesNewestFirst: readonly BranchEntryTag[]): BendBranchList {
  return toMonomorphicList<BranchEntryTag, BendBranchList>(
    entriesNewestFirst,
    () => ({ $: "BranchNil" }),
    (head, tail) => ({
      $: "BranchCons",
      head: { $: assertInputTag(head, BRANCH_ENTRY_TAGS, "lifecycle.branchEntry") },
      tail,
    }),
  );
}

function toBendBridgeState(st: BridgeStateInput): BendBridgeState {
  return {
    $: "MkBridgeState",
    is_running: assertBool(st.isRunning, "lifecycle.bridge.isRunning"),
    active_leases: nat(st.activeLeases),
    has_pending_io: assertBool(st.hasPendingIo, "lifecycle.bridge.hasPendingIo"),
  };
}

export function canDispatchPrompt(phase: SessPhaseTag): boolean {
  return assertBool(
    rawKernel.can_dispatch_prompt({ $: assertInputTag(phase, SESS_PHASE_TAGS, "lifecycle.canDispatchPrompt") }),
    "lifecycle.canDispatchPrompt",
  );
}

export function stepTurnPhase(
  phase: SessPhaseTag,
  event: TurnTransitionEventTag,
): TurnTransitionResult {
  const raw = rawKernel.step_turn_phase(
    { $: assertInputTag(phase, SESS_PHASE_TAGS, "lifecycle.stepTurnPhase.phase") },
    { $: assertInputTag(event, TURN_TRANSITION_EVENT_TAGS, "lifecycle.stepTurnPhase.event") },
  );
  assertTag(raw, TURN_TRANSITION_RESULT_TAGS, "lifecycle.stepTurnPhase");
  const rec = expectRecord(raw, "lifecycle.stepTurnPhase");
  return {
    allowed: assertBool(rec["allowed"], "lifecycle.stepTurnPhase.allowed"),
    nextPhase: assertTag(rec["next_phase"], SESS_PHASE_TAGS, "lifecycle.stepTurnPhase.nextPhase"),
    turnActive: assertBool(rec["turn_active"], "lifecycle.stepTurnPhase.turnActive"),
  };
}

export function decideContinuity(
  phase: SessPhaseTag,
  hasBinding: boolean,
  historyMatches: boolean,
  isNewBranch: boolean,
): ContDecisionTag {
  return assertTag(
    rawKernel.decide_continuity(
      { $: assertInputTag(phase, SESS_PHASE_TAGS, "lifecycle.decideContinuity.phase") },
      assertBool(hasBinding, "lifecycle.decideContinuity.hasBinding"),
      assertBool(historyMatches, "lifecycle.decideContinuity.historyMatches"),
      assertBool(isNewBranch, "lifecycle.decideContinuity.isNewBranch"),
    ),
    CONT_DECISION_TAGS,
    "lifecycle.decideContinuity",
  );
}

export function decideToolResolution(
  mix: PendingMixTag,
  toolsChanged: boolean,
  controlsChanged: boolean,
  systemPromptChanged: boolean,
): ToolResActionTag {
  return assertTag(
    rawKernel.decide_tool_resolution(
      { $: assertInputTag(mix, PENDING_MIX_TAGS, "lifecycle.decideToolResolution.mix") },
      assertBool(toolsChanged, "lifecycle.decideToolResolution.toolsChanged"),
      assertBool(controlsChanged, "lifecycle.decideToolResolution.controlsChanged"),
      assertBool(systemPromptChanged, "lifecycle.decideToolResolution.systemPromptChanged"),
    ),
    TOOL_RES_TAGS,
    "lifecycle.decideToolResolution",
  );
}

export function stepCallState(state: CallStateValue, event: CallEventTag): CallStateValue {
  return readCallState(
    rawKernel.step_call_state(
      toBendCallState(state),
      { $: assertInputTag(event, CALL_EVENT_TAGS, "lifecycle.stepCallState.event") },
    ),
    "lifecycle.stepCallState",
  );
}

export function callIsDetachedVisible(state: CallStateValue): boolean {
  return assertBool(
    rawKernel.call_is_detached_visible(toBendCallState(state)),
    "lifecycle.callIsDetachedVisible",
  );
}

/** Scan branch entries ordered newest-first; compaction (H3) and corrupt entries (I1) halt lookup. */
export function scanNewestBinding(entriesNewestFirst: readonly BranchEntryTag[]): BindLookupTag {
  return assertTag(
    rawKernel.scan_newest_binding(toBendBranchList(entriesNewestFirst)),
    BIND_LOOKUP_TAGS,
    "lifecycle.scanNewestBinding",
  );
}

export function isEvictable(phase: SessPhaseTag, hasPendingTools: boolean): boolean {
  return assertBool(
    rawKernel.is_evictable(
      { $: assertInputTag(phase, SESS_PHASE_TAGS, "lifecycle.isEvictable.phase") },
      assertBool(hasPendingTools, "lifecycle.isEvictable.hasPendingTools"),
    ),
    "lifecycle.isEvictable",
  );
}

export function decideWorkspaceRemove(
  expectedGen: number,
  currentGen: number,
  hasLiveOwner: boolean,
  inUse: boolean,
): CleanupDecisionTag {
  return assertTag(
    rawKernel.decide_workspace_remove(
      nat(expectedGen),
      nat(currentGen),
      assertBool(hasLiveOwner, "lifecycle.decideWorkspaceRemove.hasLiveOwner"),
      assertBool(inUse, "lifecycle.decideWorkspaceRemove.inUse"),
    ),
    CLEANUP_TAGS,
    "lifecycle.decideWorkspaceRemove",
  );
}

export function decideWorkspacePrune(
  expectedGen: number,
  currentGen: number,
  hasLiveOwner: boolean,
  isExpired: boolean,
): CleanupDecisionTag {
  return assertTag(
    rawKernel.decide_workspace_prune(
      nat(expectedGen),
      nat(currentGen),
      assertBool(hasLiveOwner, "lifecycle.decideWorkspacePrune.hasLiveOwner"),
      assertBool(isExpired, "lifecycle.decideWorkspacePrune.isExpired"),
    ),
    CLEANUP_TAGS,
    "lifecycle.decideWorkspacePrune",
  );
}

export function decideBridgeStopIfIdle(state: BridgeStateInput): BridgeStopTag {
  return assertTag(
    rawKernel.decide_bridge_stop_if_idle(toBendBridgeState(state)),
    BRIDGE_STOP_TAGS,
    "lifecycle.decideBridgeStopIfIdle",
  );
}
