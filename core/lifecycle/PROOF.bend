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
