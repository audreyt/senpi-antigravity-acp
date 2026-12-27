import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def Off(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def clash(p: {False{} == True{} : Bool}) -> Empty:
  %p : Off(_)
  Unit{}

def clash_tf(p: {True{} == False{} : Bool}) -> Empty:
  clash(Equal.sym(Bool, True{}, False{}, p))

law nat_is_eq_refl_l:
  for +n: Nat
  {True{} == Nat.is_eq(n, n) : Bool}
def nat_is_eq_refl_l(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq_refl_l(p)

law nat_is_eq_add_succ_l:
  for +a: Nat
  for gap: Nat
  {False{} == Nat.is_eq(a, Nat.add(a, 1n+gap)) : Bool}
def nat_is_eq_add_succ_l(a, gap):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq_add_succ_l(p, gap)

def L.delta_implies_idle_phase(p, hb, hm, nb, h):
  match p:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseActive{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseParked{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetaching{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetachedReady{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseClosed{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))

def L.delta_implies_dispatchable(p, hb, hm, nb, h):
  match p:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseActive{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseParked{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetaching{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetachedReady{}:
      Empty.absurd({True{} == True{} : Bool}, clash(h))
    case K.PhaseClosed{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))

def L.active_never_dispatches():
  {==}

def L.parked_never_dispatches():
  {==}

def L.detaching_never_dispatches():
  {==}

def L.dispatch_begin_matches_can_dispatch(p):
  match p:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      {==}
    case K.PhaseActive{}:
      {==}
    case K.PhaseParked{}:
      {==}
    case K.PhaseDetaching{}:
      {==}
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseClosed{}:
      {==}

def L.dispatch_begin_sets_turn_active(p, h):
  match p:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseActive{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseParked{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetaching{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseClosed{}:
      Empty.absurd({False{} == True{} : Bool}, clash(h))

def L.dispatch_begin_active_refused():
  {==}

def L.cancel_always_clears_turn_active(p):
  match p:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      {==}
    case K.PhaseActive{}:
      {==}
    case K.PhaseParked{}:
      {==}
    case K.PhaseDetaching{}:
      {==}
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseClosed{}:
      {==}

def L.mixed_results_always_detach_first(tc, cc, sc):
  {==}

def L.tools_change_detaches_parked(cc, sc):
  {==}

def L.controls_change_detaches_parked(tc, sc):
  match tc:
    case True{}:
      {==}
    case False{}:
      {==}

def L.system_prompt_alone_keeps_parked(sc):
  {==}

def L.abort_mid_detach_stays_private(aborted):
  {==}

def L.finish_detach_publishes_aborted(aborted):
  {==}

def L.finish_detach_publishes_detached():
  {==}

def L.compaction_blocks_binding(rest):
  {==}

def L.corrupt_binding_fails_closed(rest):
  {==}

def L.non_idle_never_evicted(p, pending, h):
  match p:
    case K.PhaseIdle{}:
      Empty.absurd({Bool.not(pending) == False{} : Bool}, clash_tf(h))
    case K.PhaseStarting{}:
      {==}
    case K.PhaseActive{}:
      {==}
    case K.PhaseParked{}:
      {==}
    case K.PhaseDetaching{}:
      {==}
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseClosed{}:
      {==}

def L.remove_gen_mismatch_preserves(exp, gap, live, in_use):
  %nat_is_eq_add_succ_l(exp, gap) : {Bool.pick(K.CleanupDecision, _, Bool.pick(K.CleanupDecision, live, K.PreserveLiveOwner{}, Bool.pick(K.CleanupDecision, in_use, K.PreserveInUse{}, K.RemoveNow{})), K.PreserveGenMismatch{}) == K.PreserveGenMismatch{} : K.CleanupDecision}
  {==}

def L.remove_live_owner_preserves(gen, in_use):
  %nat_is_eq_refl_l(gen) : {Bool.pick(K.CleanupDecision, _, K.PreserveLiveOwner{}, K.PreserveGenMismatch{}) == K.PreserveLiveOwner{} : K.CleanupDecision}
  {==}

def L.prune_gen_mismatch_preserves(exp, gap, live, expired):
  %nat_is_eq_add_succ_l(exp, gap) : {Bool.pick(K.CleanupDecision, _, Bool.pick(K.CleanupDecision, live, K.PreserveLiveOwner{}, Bool.pick(K.CleanupDecision, expired, K.RemoveNow{}, K.PreserveInUse{})), K.PreserveGenMismatch{}) == K.PreserveGenMismatch{} : K.CleanupDecision}
  {==}

def L.prune_live_owner_preserves(gen, expired):
  %nat_is_eq_refl_l(gen) : {Bool.pick(K.CleanupDecision, _, K.PreserveLiveOwner{}, K.PreserveGenMismatch{}) == K.PreserveLiveOwner{} : K.CleanupDecision}
  {==}

def L.active_lease_blocks_bridge_stop(running, rest, io):
  match running:
    case False{}:
      {==}
    case True{}:
      {==}

def L.idle_bridge_with_zero_leases_stops():
  {==}

def OwnerNoneOff(o: K.OwnerLookup) -> Type:
  match o:
    case K.OwnerNone{}:
      Unit
    case K.OwnerSome{_}:
      Empty

def clash_owner_none_some(owner: Nat, p: {K.OwnerNone{} == K.OwnerSome{owner} : K.OwnerLookup}) -> Empty:
  %p : OwnerNoneOff(_)
  Unit{}

def owner_some_val(o: K.OwnerLookup) -> Nat:
  match o:
    case K.OwnerNone{}:
      0n
    case K.OwnerSome{owner}:
      owner

law owner_some_inj:
  for a: Nat
  for b: Nat
  for p: {K.OwnerSome{a} == K.OwnerSome{b} : K.OwnerLookup}
  {a == b : Nat}
def owner_some_inj(a, b, p):
  %p : {a == owner_some_val(_) : Nat}
  {==}

law nat_is_eq_sound:
  for +a: Nat
  for +b: Nat
  for p: {Nat.is_eq(a, b) == True{} : Bool}
  {a == b : Nat}
def nat_is_eq_sound(a, b, p):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, clash(p))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, clash(p))
    case 1n+ap 1n+bp:
      ih = nat_is_eq_sound(ap, bp, p)
      %ih : {1n+ap == 1n+_ : Nat}
      {==}

law nat_is_eq_sym:
  for +a: Nat
  for +b: Nat
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}
def nat_is_eq_sym(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_is_eq_sym(ap, bp)

law bool_and_left_true:
  for +a: Bool
  for b: Bool
  for p: {Bool.and(a, b) == True{} : Bool}
  {a == True{} : Bool}
def bool_and_left_true(a, b, p):
  match a:
    case True{}:
      {==}
    case False{}:
      p

law bool_and_right_true:
  for +a: Bool
  for b: Bool
  for p: {Bool.and(a, b) == True{} : Bool}
  {b == True{} : Bool}
def bool_and_right_true(a, b, p):
  match a:
    case True{}:
      p
    case False{}:
      Empty.absurd({b == True{} : Bool}, clash(p))

law bool_not_true_is_false:
  for +a: Bool
  for p: {Bool.not(a) == True{} : Bool}
  {a == False{} : Bool}
def bool_not_true_is_false(a, p):
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, clash(p))
    case False{}:
      {==}

law nat_is_eq_add_succ_r:
  for +a: Nat
  for gap: Nat
  {False{} == Nat.is_eq(Nat.add(a, 1n+gap), a) : Bool}
def nat_is_eq_add_succ_r(a, gap):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq_add_succ_r(p, gap)

def L.host_shutdown_never_closes_other_owner_gt(reg, sid, owner, gap, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, h_own) : {K.closes_for_lookup(_, Nat.add(owner, 1n+gap)) == K.KeepSession{} : K.ShutdownAction}
  %nat_is_eq_add_succ_l(owner, gap) : {Bool.pick(K.ShutdownAction, _, K.CloseSession{}, K.KeepSession{}) == K.KeepSession{} : K.ShutdownAction}
  {==}

def L.host_shutdown_never_closes_other_owner_lt(reg, sid, other, gap, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{Nat.add(other, 1n+gap)}, h_own) : {K.closes_for_lookup(_, other) == K.KeepSession{} : K.ShutdownAction}
  %nat_is_eq_add_succ_r(other, gap) : {Bool.pick(K.ShutdownAction, _, K.CloseSession{}, K.KeepSession{}) == K.KeepSession{} : K.ShutdownAction}
  {==}

def L.host_shutdown_never_closes_unowned(reg, sid, closing, h_none):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerNone{}, h_none) : {K.closes_for_lookup(_, closing) == K.KeepSession{} : K.ShutdownAction}
  {==}

def L.host_own_shutdown_closes_own_session(reg, sid, owner, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, h_own) : {K.closes_for_lookup(_, owner) == K.CloseSession{} : K.ShutdownAction}
  %nat_is_eq_refl_l(owner) : {Bool.pick(K.ShutdownAction, _, K.CloseSession{}, K.KeepSession{}) == K.CloseSession{} : K.ShutdownAction}
  {==}

def L.host_binding_never_writes_other_log(reg, sid, owner, caller, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, h_own) : {K.binding_target_for_lookup(_, reg, caller) == K.BindToOwner{owner} : K.BindingTarget}
  {==}

def L.host_unowned_in_populated_drops_binding(s0, o0, tail, sid, caller, h_none):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(K.RegCons{s0, o0, tail}, sid), K.OwnerNone{}, h_none) : {K.binding_target_for_lookup(_, K.RegCons{s0, o0, tail}, caller) == K.BindDrop{} : K.BindingTarget}
  {==}

def L.host_claim_never_hijacks_owner_gt(reg, sid, owner, gap, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, h_own) : {K.allows_claim_for_lookup(_, Nat.add(owner, 1n+gap)) == K.ClaimDeny{} : K.ClaimDecision}
  %nat_is_eq_add_succ_l(owner, gap) : {Bool.pick(K.ClaimDecision, _, K.ClaimAllow{}, K.ClaimDeny{}) == K.ClaimDeny{} : K.ClaimDecision}
  {==}

def L.host_claim_never_hijacks_owner_lt(reg, sid, other, gap, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{Nat.add(other, 1n+gap)}, h_own) : {K.allows_claim_for_lookup(_, other) == K.ClaimDeny{} : K.ClaimDecision}
  %nat_is_eq_add_succ_r(other, gap) : {Bool.pick(K.ClaimDecision, _, K.ClaimAllow{}, K.ClaimDeny{}) == K.ClaimDeny{} : K.ClaimDecision}
  {==}

def L.host_own_claim_allowed(reg, sid, owner, h_own):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, h_own) : {K.allows_claim_for_lookup(_, owner) == K.ClaimAllow{} : K.ClaimDecision}
  %nat_is_eq_refl_l(owner) : {Bool.pick(K.ClaimDecision, _, K.ClaimAllow{}, K.ClaimDeny{}) == K.ClaimAllow{} : K.ClaimDecision}
  {==}

def L.host_unowned_claim_allowed(reg, sid, caller, h_none):
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerNone{}, h_none) : {K.allows_claim_for_lookup(_, caller) == K.ClaimAllow{} : K.ClaimDecision}
  {==}

law rewrite_nat_eq_true:
  for a: Nat
  for b: Nat
  for other: Nat
  for eq: {a == b : Nat}
  for h: {Nat.is_eq(a, other) == True{} : Bool}
  {Nat.is_eq(b, other) == True{} : Bool}
def rewrite_nat_eq_true(a, b, other, eq, h):
  %eq : {Nat.is_eq(_, other) == True{} : Bool}
  h

law remove_preserves_head_eq:
  for +b_s: Bool
  for +b_o: Bool
  for +s: Nat
  for +o: Nat
  for +tail: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for +other: Nat
  for hs: {Nat.is_eq(s, sid) == b_s : Bool}
  for ho: {Nat.is_eq(o, other) == b_o : Bool}
  for h_own: {Bool.pick(K.OwnerLookup, b_s, K.OwnerSome{o}, K.lookup_session_owner(tail, sid)) == K.OwnerSome{owner} : K.OwnerLookup}
  for h_neq: {Nat.is_eq(owner, other) == False{} : Bool}
  for ih: {K.lookup_session_owner(tail, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.lookup_session_owner(K.remove_owner_sessions(tail, other), sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.lookup_session_owner(K.remove_owner_step(b_o, s, o, K.remove_owner_sessions(tail, other)), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def remove_preserves_head_eq(b_s, b_o, s, o, tail, sid, owner, other, hs, ho, h_own, h_neq, ih):
  match b_s b_o:
    case True{} True{}:
      eq_o = owner_some_inj(o, owner, h_own)
      h_owner_true = rewrite_nat_eq_true(o, owner, other, eq_o, ho)
      h_ft = Equal.trans(Bool, False{}, Nat.is_eq(owner, other), True{}, Equal.sym(Bool, Nat.is_eq(owner, other), False{}, h_neq), h_owner_true)
      Empty.absurd({K.lookup_session_owner(K.remove_owner_sessions(tail, other), sid) == K.OwnerSome{owner} : K.OwnerLookup}, clash(h_ft))
    case True{} False{}:
      %Equal.sym(Bool, Nat.is_eq(s, sid), True{}, hs) : {Bool.pick(K.OwnerLookup, _, K.OwnerSome{o}, K.lookup_session_owner(K.remove_owner_sessions(tail, other), sid)) == K.OwnerSome{owner} : K.OwnerLookup}
      h_own
    case False{} True{}:
      ih(h_own)
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_eq(s, sid), False{}, hs) : {Bool.pick(K.OwnerLookup, _, K.OwnerSome{o}, K.lookup_session_owner(K.remove_owner_sessions(tail, other), sid)) == K.OwnerSome{owner} : K.OwnerLookup}
      ih(h_own)

law remove_owner_preserves_other:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for +other: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for +h_neq: {Nat.is_eq(owner, other) == False{} : Bool}
  {K.lookup_session_owner(K.remove_owner_sessions(reg, other), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def remove_owner_preserves_other(reg, sid, owner, other, h_own, h_neq):
  match reg:
    case K.RegNil{}:
      Empty.absurd({K.OwnerNone{} == K.OwnerSome{owner} : K.OwnerLookup}, clash_owner_none_some(owner, h_own))
    case K.RegCons{+s, +o, +tail}:
      remove_preserves_head_eq(
        Nat.is_eq(s, sid),
        Nat.is_eq(o, other),
        s, o, tail, sid, owner, other,
        {==}, {==}, h_own, h_neq,
        (h_t) => remove_owner_preserves_other(tail, sid, owner, other, h_t, h_neq),
      )

law host_shutdown_step_preserves_other_owner_bend:
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for +other: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for +h_neq: {Nat.is_eq(owner, other) == False{} : Bool}
  {K.lookup_session_owner(K.step_host_event(reg, K.HostShutdown{other}), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def host_shutdown_step_preserves_other_owner_bend(reg, sid, owner, other, h_own, h_neq):
  remove_owner_preserves_other(reg, sid, owner, other, h_own, h_neq)

law rewrite_lookup_none:
  for +reg: K.HostReg
  for +a: Nat
  for +b: Nat
  for eq: {a == b : Nat}
  for h: {K.lookup_session_owner(reg, a) == K.OwnerNone{} : K.OwnerLookup}
  {K.lookup_session_owner(reg, b) == K.OwnerNone{} : K.OwnerLookup}
def rewrite_lookup_none(reg, a, b, eq, h):
  %eq : {K.lookup_session_owner(reg, _) == K.OwnerNone{} : K.OwnerLookup}
  h

law register_if_unowned_preserves_step:
  for +lk: K.OwnerLookup
  for +eq_s: Bool
  for +reg: K.HostReg
  for +s2: Nat
  for +o2: Nat
  for +sid: Nat
  for +owner: Nat
  for h_lk: {K.lookup_session_owner(reg, s2) == lk : K.OwnerLookup}
  for h_eq: {Nat.is_eq(s2, sid) == eq_s : Bool}
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.lookup_session_owner(K.register_with_lookup(lk, reg, s2, o2), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def register_if_unowned_preserves_step(lk, eq_s, reg, s2, o2, sid, owner, h_lk, h_eq, h_own):
  match lk eq_s:
    case K.OwnerSome{_} _:
      h_own
    case K.OwnerNone{} False{}:
      %Equal.sym(Bool, Nat.is_eq(s2, sid), False{}, h_eq) : {Bool.pick(K.OwnerLookup, _, K.OwnerSome{o2}, K.lookup_session_owner(reg, sid)) == K.OwnerSome{owner} : K.OwnerLookup}
      h_own
    case K.OwnerNone{} True{}:
      s_eq = nat_is_eq_sound(s2, sid, h_eq)
      h_sid_none = rewrite_lookup_none(reg, s2, sid, s_eq, h_lk)
      h_none_some = Equal.trans(K.OwnerLookup, K.OwnerNone{}, K.lookup_session_owner(reg, sid), K.OwnerSome{owner}, Equal.sym(K.OwnerLookup, K.lookup_session_owner(reg, sid), K.OwnerNone{}, h_sid_none), h_own)
      Empty.absurd({K.lookup_session_owner(K.RegCons{s2, o2, reg}, sid) == K.OwnerSome{owner} : K.OwnerLookup}, clash_owner_none_some(owner, h_none_some))

law register_if_unowned_preserves_owner:
  for +reg: K.HostReg
  for +s2: Nat
  for +o2: Nat
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.lookup_session_owner(K.register_if_unowned(reg, s2, o2), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def register_if_unowned_preserves_owner(reg, s2, o2, sid, owner, h_own):
  register_if_unowned_preserves_step(
    K.lookup_session_owner(reg, s2),
    Nat.is_eq(s2, sid),
    reg, s2, o2, sid, owner,
    {==}, {==}, h_own,
  )

law step_event_preserves_owner:
  for +ev: K.HostEvent
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for h_not_ev: {K.host_event_is_shutdown_of(ev, owner) == False{} : Bool}
  {K.lookup_session_owner(K.step_host_event(reg, ev), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def step_event_preserves_owner(ev, reg, sid, owner, h_own, h_not_ev):
  match ev:
    case K.HostRegister{+s2, +o2}:
      register_if_unowned_preserves_owner(reg, s2, o2, sid, owner, h_own)
    case K.HostClaim{+s2, +o2}:
      register_if_unowned_preserves_owner(reg, s2, o2, sid, owner, h_own)
    case K.HostShutdown{+other}:
      h_neq = Equal.trans(Bool, Nat.is_eq(owner, other), Nat.is_eq(other, owner), False{}, nat_is_eq_sym(owner, other), h_not_ev)
      remove_owner_preserves_other(reg, sid, owner, other, h_own, h_neq)

law host_history_preserves_owner_without_own_shutdown_bend:
  for +hist: K.HostHistory
  for +base: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(base, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for +h_avoid: {K.host_history_avoids_shutdown(hist, owner) == True{} : Bool}
  {K.lookup_session_owner(K.replay_host_history_on(hist, base), sid) == K.OwnerSome{owner} : K.OwnerLookup}
def host_history_preserves_owner_without_own_shutdown_bend(hist, base, sid, owner, h_own, h_avoid):
  match hist:
    case K.HistNil{}:
      h_own
    case K.HistCons{+ev, +tail}:
      h_not_ev = bool_and_left_true(Bool.not(K.host_event_is_shutdown_of(ev, owner)), K.host_history_avoids_shutdown(tail, owner), h_avoid)
      h_tail = bool_and_right_true(Bool.not(K.host_event_is_shutdown_of(ev, owner)), K.host_history_avoids_shutdown(tail, owner), h_avoid)
      h_ev_false = bool_not_true_is_false(K.host_event_is_shutdown_of(ev, owner), h_not_ev)
      ih_own = host_history_preserves_owner_without_own_shutdown_bend(tail, base, sid, owner, h_own, h_tail)
      step_event_preserves_owner(ev, K.replay_host_history_on(tail, base), sid, owner, ih_own, h_ev_false)

law host_history_end_of_one_never_closes_another_bend:
  for +hist: K.HostHistory
  for +base: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for +other: Nat
  for h_own: {K.lookup_session_owner(base, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for +h_avoid: {K.host_history_avoids_shutdown(hist, owner) == True{} : Bool}
  for +h_neq: {Nat.is_eq(owner, other) == False{} : Bool}
  {K.host_session_closes_on_shutdown(K.replay_host_history_on(hist, base), other, sid) == K.KeepSession{} : K.ShutdownAction}
def host_history_end_of_one_never_closes_another_bend(hist, base, sid, owner, other, h_own, h_avoid, h_neq):
  h_after = host_history_preserves_owner_without_own_shutdown_bend(hist, base, sid, owner, h_own, h_avoid)
  %Equal.sym(K.OwnerLookup, K.lookup_session_owner(K.replay_host_history_on(hist, base), sid), K.OwnerSome{owner}, h_after) : {K.closes_for_lookup(_, other) == K.KeepSession{} : K.ShutdownAction}
  %Equal.sym(Bool, Nat.is_eq(owner, other), False{}, h_neq) : {Bool.pick(K.ShutdownAction, _, K.CloseSession{}, K.KeepSession{}) == K.KeepSession{} : K.ShutdownAction}
  {==}

law host_history_never_writes_other_log_bend:
  for +hist: K.HostHistory
  for +base: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for caller: Nat
  for h_own: {K.lookup_session_owner(base, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  for +h_avoid: {K.host_history_avoids_shutdown(hist, owner) == True{} : Bool}
  {K.decide_host_binding_target(K.replay_host_history_on(hist, base), sid, caller) == K.BindToOwner{owner} : K.BindingTarget}
def host_history_never_writes_other_log_bend(hist, base, sid, owner, caller, h_own, h_avoid):
  h_after = host_history_preserves_owner_without_own_shutdown_bend(hist, base, sid, owner, h_own, h_avoid)
  L.host_binding_never_writes_other_log(K.replay_host_history_on(hist, base), sid, owner, caller, h_after)
