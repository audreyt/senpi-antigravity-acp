import Base

# Permission and active tool_call / tool_call_update security policy.
type PermLane is Data:
  PermProvider{}
  PermSubscription{}

type ToolNameKind is Data:
  NameNone{}
  NameBridgeCanonical{}
  NameCallMcpTool{}
  NameHarmlessBuiltin{}
  NameOther{}

type TitleKind is Data:
  TitleNone{}
  TitleBridgeCanonical{}
  TitleCallMcpTool{}
  TitleMcpBridge{}
  TitleMcpOther{}
  TitleOther{}

type CallKind is Data:
  KindExecute{}
  KindOther{}

type BagValidity is Data:
  BagAbsent{}
  BagValidHost{}
  BagInvalid{}

type OptionAvail is Data:
  MkOptionAvail{has_allow_once: Bool, has_allow_always: Bool, has_reject_once: Bool, has_reject_always: Bool}

type PermOutcome is Data:
  PickAllowOnce{}
  PickAllowAlways{}
  PickRejectOnce{}
  PickRejectAlways{}
  PickCancel{}

type PermDecision is Data:
  MkPermDecision{allowed: Bool, outcome: PermOutcome}

type UpdateKind is Data:
  UpdToolCall{}
  UpdToolCallUpdate{}

type ToolStatus is Data:
  StatPending{}
  StatActive{}
  StatTerminal{}

type GuardVerdict is Data:
  GuardAllow{}
  GuardIgnore{}
  GuardRefuseCancel{}
  GuardRefuseCancelAndAbort{}

def bags_valid_host(raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool) -> Bool:
  match raw_bag args_bag:
    case BagValidHost{} BagAbsent{}:
      True{}
    case BagAbsent{} BagValidHost{}:
      True{}
    case BagValidHost{} BagValidHost{}:
      bags_agree
    case _ _:
      False{}

def both_true(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case _ _:
      False{}

def resolve_bridge_from_title(title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool) -> Bool:
  match title_kind:
    case TitleBridgeCanonical{}:
      match call_kind:
        case KindExecute{}:
          False{}
        case KindOther{}:
          True{}
    case TitleCallMcpTool{}:
      bags_valid_host(raw_bag, args_bag, bags_agree)
    case TitleMcpBridge{}:
      both_true(bags_valid_host(raw_bag, args_bag, bags_agree), title_matches_bag)
    case TitleMcpOther{}:
      False{}
    case TitleNone{}:
      False{}
    case TitleOther{}:
      False{}

# Resolves canonical bridge target with strict H1 allowlisting for call_mcp_tool bags.
def resolve_bridge_target(name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool) -> Bool:
  match name_kind:
    case NameBridgeCanonical{}:
      True{}
    case NameCallMcpTool{}:
      bags_valid_host(raw_bag, args_bag, bags_agree)
    case NameHarmlessBuiltin{}:
      False{}
    case NameOther{}:
      False{}
    case NameNone{}:
      resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)

def pick_allow_outcome(opts: OptionAvail) -> PermOutcome:
  match opts:
    case MkOptionAvail{True{}, _, _, _}:
      PickAllowOnce{}
    case MkOptionAvail{False{}, True{}, _, _}:
      PickAllowAlways{}
    case MkOptionAvail{False{}, False{}, _, _}:
      PickCancel{}

def pick_reject_outcome(opts: OptionAvail) -> PermOutcome:
  match opts:
    case MkOptionAvail{_, _, True{}, _}:
      PickRejectOnce{}
    case MkOptionAvail{_, _, False{}, True{}}:
      PickRejectAlways{}
    case MkOptionAvail{_, _, False{}, False{}}:
      PickCancel{}

def finalize_permission(session_ok: Bool, turn_active: Bool, tool_call_id_ok: Bool, in_allowlist: Bool, bridge_ok: Bool, opts: OptionAvail) -> PermDecision:
  match session_ok turn_active tool_call_id_ok in_allowlist bridge_ok:
    case True{} True{} True{} True{} True{}:
      MkPermDecision{True{}, pick_allow_outcome(opts)}
    case _ _ _ _ _:
      MkPermDecision{False{}, pick_reject_outcome(opts)}

# SUB2 & P1.5: subscription always cancels; allow never falls back to a reject option.
def decide_permission(lane: PermLane, session_ok: Bool, turn_active: Bool, tool_call_id_ok: Bool, in_allowlist: Bool, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool, opts: OptionAvail) -> PermDecision:
  match lane:
    case PermSubscription{}:
      MkPermDecision{False{}, PickCancel{}}
    case PermProvider{}:
      finalize_permission(session_ok, turn_active, tool_call_id_ok, in_allowlist, resolve_bridge_target(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag), opts)

def guard_provider_verdict(status: ToolStatus, in_allowlist: Bool, bridge_ok: Bool) -> GuardVerdict:
  match status in_allowlist bridge_ok:
    case StatTerminal{} _ _:
      GuardIgnore{}
    case _ True{} True{}:
      GuardAllow{}
    case StatPending{} _ _:
      GuardRefuseCancel{}
    case StatActive{} _ _:
      GuardRefuseCancelAndAbort{}

def guard_provider_by_name(status: ToolStatus, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool, in_allowlist: Bool) -> GuardVerdict:
  match name_kind:
    case NameHarmlessBuiltin{}:
      GuardAllow{}
    case _:
      guard_provider_verdict(status, in_allowlist, resolve_bridge_target(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag))

def guard_pending_mcp_bags(raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, in_allowlist: Bool) -> GuardVerdict:
  match raw_bag args_bag:
    case BagAbsent{} BagAbsent{}:
      GuardIgnore{}
    case BagValidHost{} BagAbsent{}:
      guard_provider_verdict(StatPending{}, in_allowlist, True{})
    case BagAbsent{} BagValidHost{}:
      guard_provider_verdict(StatPending{}, in_allowlist, True{})
    case BagValidHost{} BagValidHost{}:
      guard_provider_verdict(StatPending{}, in_allowlist, bags_agree)
    case BagInvalid{} _:
      GuardRefuseCancel{}
    case BagAbsent{} BagInvalid{}:
      GuardRefuseCancel{}
    case BagValidHost{} BagInvalid{}:
      GuardRefuseCancel{}

# agy 1.5.26+ emits an initial pending tool_call for call_mcp_tool before populating bags
# in request_permission / tool_call_update; only UpdToolCall + StatPending + both absent ignores.
def guard_provider_pending_call(name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool, in_allowlist: Bool) -> GuardVerdict:
  match name_kind:
    case NameHarmlessBuiltin{}:
      GuardAllow{}
    case NameCallMcpTool{}:
      guard_pending_mcp_bags(raw_bag, args_bag, bags_agree, in_allowlist)
    case NameBridgeCanonical{}:
      guard_provider_verdict(StatPending{}, in_allowlist, True{})
    case NameOther{}:
      GuardRefuseCancel{}
    case NameNone{}:
      guard_provider_verdict(StatPending{}, in_allowlist, resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag))

# Guards both tool_call and tool_call_update notifications (SUB2, P1.3, H1).
def guard_tool_update(lane: PermLane, upd_kind: UpdateKind, status: ToolStatus, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: Bool, title_matches_bag: Bool, in_allowlist: Bool) -> GuardVerdict:
  match lane upd_kind status:
    case _ _ StatTerminal{}:
      GuardIgnore{}
    case PermSubscription{} _ StatPending{}:
      GuardRefuseCancelAndAbort{}
    case PermSubscription{} _ StatActive{}:
      GuardRefuseCancelAndAbort{}
    case PermProvider{} UpdToolCall{} StatPending{}:
      guard_provider_pending_call(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist)
    case PermProvider{} UpdToolCallUpdate{} StatPending{}:
      guard_provider_by_name(StatPending{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist)
    case PermProvider{} _ StatActive{}:
      guard_provider_by_name(StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist)
