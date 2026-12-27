/** Runtime interface of core/lifecycle/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type SessPhase = Tag<
  | "PhaseIdle"
  | "PhaseStarting"
  | "PhaseActive"
  | "PhaseParked"
  | "PhaseDetaching"
  | "PhaseDetachedReady"
  | "PhaseClosed"
>;
export type ContDecision = Tag<
  "ContResume" | "ContDeltaIdle" | "ContFreshSpawn" | "ContBusyError"
>;
export type PendingMix = Tag<
  "MixNone" | "MixAllParked" | "MixAllDetached" | "MixPartial"
>;
export type ToolResAction = Tag<
  "ResNoOp" | "ResReplyParked" | "ResDetachFirst" | "ResReplyDetached"
>;
export type CallState =
  | Tag<"CallQueued" | "CallActive" | "CallParked" | "CallDetached" | "CallAborted">
  | (Tag<"CallDetaching"> & { readonly aborted: boolean });
export type CallEvent = Tag<
  | "EvClaim"
  | "EvPark"
  | "EvBeginDetach"
  | "EvAbort"
  | "EvFinishDetach"
  | "EvComplete"
  | "EvReset"
>;
export type BranchEntryKind = Tag<
  "BrNone" | "BrBindingValid" | "BrBindingCorrupt" | "BrCompaction"
>;
export type BranchList =
  | Tag<"BranchNil">
  | (Tag<"BranchCons"> & { readonly head: BranchEntryKind; readonly tail: BranchList });
export type BindLookup = Tag<"BindNone" | "BindFound">;
export type BridgeState = Tag<"MkBridgeState"> & {
  readonly is_running: boolean;
  readonly active_leases: number;
  readonly has_pending_io: boolean;
};
export type BridgeStopDecision = Tag<"KeepBridge" | "StopBridge">;
export type CleanupDecision = Tag<
  "RemoveNow" | "PreserveLiveOwner" | "PreserveGenMismatch" | "PreserveInUse"
>;
export type TurnTransitionEvent = Tag<
  "TurnBeginDispatch" | "TurnResumeParked" | "TurnEndOrCancel"
>;
export type TurnTransitionResult = Tag<"MkTurnTransition"> & {
  readonly allowed: boolean;
  readonly next_phase: SessPhase;
  readonly turn_active: boolean;
};

declare const kernel: {
  readonly can_dispatch_prompt: (phase: SessPhase) => boolean;
  readonly step_turn_phase: (
    phase: SessPhase,
    ev: TurnTransitionEvent,
  ) => TurnTransitionResult;
  readonly decide_continuity: (
    phase: SessPhase,
    has_binding: boolean,
    history_matches: boolean,
    is_new_branch: boolean,
  ) => ContDecision;
  readonly decide_tool_resolution: (
    mix: PendingMix,
    tools_changed: boolean,
    controls_changed: boolean,
    system_prompt_changed: boolean,
  ) => ToolResAction;
  readonly step_call_state: (st: CallState, ev: CallEvent) => CallState;
  readonly call_is_detached_visible: (st: CallState) => boolean;
  readonly scan_newest_binding: (entries: BranchList) => BindLookup;
  readonly is_evictable: (phase: SessPhase, has_pending_tools: boolean) => boolean;
  readonly decide_workspace_remove: (
    expected_gen: number,
    current_gen: number,
    has_live_owner: boolean,
    in_use: boolean,
  ) => CleanupDecision;
  readonly decide_workspace_prune: (
    expected_gen: number,
    current_gen: number,
    has_live_owner: boolean,
    is_expired: boolean,
  ) => CleanupDecision;
  readonly decide_bridge_stop_if_idle: (st: BridgeState) => BridgeStopDecision;
};

export default kernel;
