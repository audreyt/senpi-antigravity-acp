import Base
import ./kernel.bend as K

law host_request:
  {K.route(True{}, True{}, True{}, True{}) == True{} : Bool}
law no_native:
  for bound: Bool
  for offered: Bool
  for valid: Bool
  {K.route(False{}, bound, offered, valid) == False{} : Bool}
law no_replay:
  for offered: Bool
  for valid: Bool
  {K.route(True{}, False{}, offered, valid) == False{} : Bool}
law no_unlisted:
  for valid: Bool
  {K.route(True{}, True{}, False{}, valid) == False{} : Bool}
law no_malformed:
  {K.route(True{}, True{}, True{}, False{}) == False{} : Bool}

law no_control:
  for offered: Bool
  for current: Bool
  {K.plan(False{}, offered, current) == 0n : Nat}
law unsupported:
  for current: Bool
  {K.plan(True{}, False{}, current) == 2n : Nat}
law no_reset:
  {K.plan(True{}, True{}, True{}) == 0n : Nat}
law set_changed:
  {K.plan(True{}, True{}, False{}) == 1n : Nat}

law stable:
  {K.accept(True{}, True{}, True{}) == True{} : Bool}
law no_drift:
  for ended: Bool
  for active: Bool
  {K.accept(False{}, ended, active) == False{} : Bool}
law no_partial:
  for active: Bool
  {K.accept(True{}, False{}, active) == False{} : Bool}
law cancelled:
  {K.accept(True{}, True{}, False{}) == False{} : Bool}

law quota:
  for auth: Bool
  for overflow: Bool
  {K.fault(True{}, auth, overflow) == 1n : Nat}
law expired:
  for overflow: Bool
  {K.fault(False{}, True{}, overflow) == 2n : Nat}
law too_large:
  {K.fault(False{}, False{}, True{}) == 3n : Nat}
law unknown:
  {K.fault(False{}, False{}, False{}) == 0n : Nat}

law unchanged_reuses:
  for requested: Bool
  for used: Bool
  {K.boundary(True{}, False{}, requested, used) == 0n : Nat}
law edited_replaces:
  for used: Bool
  {K.boundary(True{}, True{}, False{}, used) == 1n : Nat}
law apply_once:
  {K.boundary(True{}, True{}, True{}, False{}) == 2n : Nat}
law never_loop:
  {K.boundary(True{}, True{}, True{}, True{}) == 1n : Nat}
law parked_blocks:
  for edited: Bool
  for requested: Bool
  for used: Bool
  {K.boundary(False{}, edited, requested, used) == 3n : Nat}

law once:
  {K.claim(True{}, True{}, True{}, True{}) == True{} : Bool}
law not_twice:
  for active: Bool
  for ours: Bool
  for valid: Bool
  {K.claim(active, ours, False{}, valid) == False{} : Bool}
law not_sibling:
  for fresh: Bool
  {K.claim(True{}, False{}, fresh, True{}) == False{} : Bool}
law no_late:
  {K.claim(False{}, True{}, True{}, True{}) == False{} : Bool}
law invalid_call:
  {K.claim(True{}, True{}, True{}, False{}) == False{} : Bool}

law append_result:
  {K.merge(False{}, True{}) == 1n : Nat}
law same_result:
  {K.merge(True{}, True{}) == 0n : Nat}
law conflict:
  for seen: Bool
  {K.merge(seen, False{}) == 2n : Nat}

law utf8_limit:
  {K.cap(False{}) == 1024n : Nat}
law frame_limit:
  {K.cap(True{}) == 4096n : Nat}
