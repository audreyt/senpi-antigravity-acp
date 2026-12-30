import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def is_lt_add_succ(a: Nat, gap: Nat) -> {Nat.is_lt(a, Nat.add(a, Nat.add(1n, gap))) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      is_lt_add_succ(p, gap)

def is_lt_add_right(c: Nat, r: Nat) -> {Nat.is_lt(Nat.add(c, r), c) == False{} : Bool}:
  match c:
    case 0n:
      match r:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      is_lt_add_right(p, r)

def sub_add_left(c: Nat, r: Nat) -> {Nat.sub(Nat.add(c, r), c) == r : Nat}:
  match c:
    case 0n:
      match r:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      sub_add_left(p, r)

def is_lt_add_extra(t: Nat, extra: Nat) -> {Nat.is_lt(Nat.add(t, extra), t) == False{} : Bool}:
  match t:
    case 0n:
      match extra:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      is_lt_add_extra(p, extra)

def L.jsonc_dominates_json(has_json):
  match has_json:
    case True{}:
      {==}
    case False{}:
      {==}

def L.json_when_no_jsonc():
  {==}

def L.no_config_when_neither():
  {==}

def L.invalid_auth_always_denies(op, gflag, eflag, sentinel):
  {==}

def L.env_garbage_fails_closed_provider(op, auth, gflag, sentinel):
  match auth:
    case K.AuthInvalid{}:
      {==}
    case K.AuthUnset{}:
      {==}
    case K.AuthValid{kind}:
      {==}

def L.env_garbage_fails_closed_sub(pflag, penv, pauth, sentinel, sflag):
  match sflag:
    case K.FlagUnset{}:
      {==}
    case K.FlagOn{}:
      {==}
    case K.FlagOff{}:
      {==}

def L.explicit_disable_dominates_sentinel(op, auth, sentinel):
  match auth:
    case K.AuthInvalid{}:
      {==}
    case K.AuthUnset{}:
      {==}
    case K.AuthValid{kind}:
      {==}

def L.env_false_dominates_global_on(op, auth, sentinel):
  match auth:
    case K.AuthInvalid{}:
      {==}
    case K.AuthUnset{}:
      {==}
    case K.AuthValid{kind}:
      {==}

def L.default_off_without_sentinel(op, auth):
  match auth:
    case K.AuthInvalid{}:
      {==}
    case K.AuthUnset{}:
      {==}
    case K.AuthValid{kind}:
      {==}

def L.subscription_non_interference(pflag1, pflag2, penv1, penv2, pauth1, pauth2, s1, s2, sflag, senv):
  match sflag senv:
    case K.FlagUnset{} K.EnvAbsent{}:
      {==}
    case K.FlagUnset{} K.EnvTrue{}:
      {==}
    case K.FlagUnset{} K.EnvFalse{}:
      {==}
    case K.FlagUnset{} K.EnvGarbage{}:
      {==}
    case K.FlagOn{} K.EnvAbsent{}:
      {==}
    case K.FlagOn{} K.EnvTrue{}:
      {==}
    case K.FlagOn{} K.EnvFalse{}:
      {==}
    case K.FlagOn{} K.EnvGarbage{}:
      {==}
    case K.FlagOff{} K.EnvAbsent{}:
      {==}
    case K.FlagOff{} K.EnvTrue{}:
      {==}
    case K.FlagOff{} K.EnvFalse{}:
      {==}
    case K.FlagOff{} K.EnvGarbage{}:
      {==}

def L.sub_default_off(pflag, penv, pauth, sentinel):
  {==}

def L.cache_forced_runs_probe(ok, meta, now, checked, ttl):
  {==}

def L.cache_meta_mismatch_runs_probe(forced, ok, now, checked, ttl):
  match forced ok:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.cache_clock_skew_runs_probe(forced, ok, meta, now, gap, ttl):
  match forced ok meta:
    case False{} True{} True{}:
      %Equal.sym(Bool, Nat.is_lt(now, Nat.add(now, Nat.add(1n, gap))), True{}, is_lt_add_succ(now, gap)) : {Bool.pick(K.CacheAction, _, K.RunProbe{}, Bool.pick(K.CacheAction, Nat.is_lt(Nat.sub(now, Nat.add(now, Nat.add(1n, gap))), ttl), K.UseCached{}, K.RunProbe{})) == K.RunProbe{} : K.CacheAction}
      {==}
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.cache_expired_runs_probe(forced, ok, meta, checked, ttl, extra):
  match forced ok meta:
    case False{} True{} True{}:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(checked, Nat.add(ttl, extra)), checked), False{}, is_lt_add_right(checked, Nat.add(ttl, extra))) : {Bool.pick(K.CacheAction, _, K.RunProbe{}, Bool.pick(K.CacheAction, Nat.is_lt(Nat.sub(Nat.add(checked, Nat.add(ttl, extra)), checked), ttl), K.UseCached{}, K.RunProbe{})) == K.RunProbe{} : K.CacheAction}
      %Equal.sym(Nat, Nat.sub(Nat.add(checked, Nat.add(ttl, extra)), checked), Nat.add(ttl, extra), sub_add_left(checked, Nat.add(ttl, extra))) : {Bool.pick(K.CacheAction, Nat.is_lt(_, ttl), K.UseCached{}, K.RunProbe{}) == K.RunProbe{} : K.CacheAction}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(ttl, extra), ttl), False{}, is_lt_add_extra(ttl, extra)) : {Bool.pick(K.CacheAction, _, K.UseCached{}, K.RunProbe{}) == K.RunProbe{} : K.CacheAction}
      {==}
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.explicit_exe_env_fails_closed(s):
  {==}

def L.explicit_exe_setting_fails_closed():
  {==}

def L.oauth_personal_allowed_when_enabled(op, sentinel):
  {==}

def L.oauth_business_allowed_when_enabled(op, sentinel):
  {==}

def L.oauth_personal_denied_when_disabled(op, sentinel):
  {==}

def bool_and_false_right(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cache_meta_false(forced: Bool, ok: Bool, now: Nat, checked: Nat, ttl: Nat) -> {K.decide_cache_action(forced, ok, False{}, now, checked, ttl) == K.RunProbe{} : K.CacheAction}:
  match forced ok:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.oauth_business_denied_when_disabled(op, sentinel):
  {==}

def L.model_cache_mtime_mismatch_runs_probe(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, auth_known, auth_matches, now, fetched_at, ttl):
  %Equal.sym(Bool, Bool.and(mtime_known, Bool.and(False{}, Bool.and(auth_known, auth_matches))), False{}, bool_and_false_right(mtime_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, Bool.and(exe_matches, _))), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(exe_matches, False{}), False{}, bool_and_false_right(exe_matches)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, _)), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(exe_known, False{}), False{}, bool_and_false_right(exe_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, _), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(schema_ok, False{}), False{}, bool_and_false_right(schema_ok)) : {K.decide_cache_action(forced, has_entries, _, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  cache_meta_false(forced, has_entries, now, fetched_at, ttl)

def L.model_cache_exe_mismatch_runs_probe(forced, has_entries, schema_ok, exe_known, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  %Equal.sym(Bool, Bool.and(exe_known, Bool.and(False{}, Bool.and(mtime_known, Bool.and(mtime_matches, Bool.and(auth_known, auth_matches))))), False{}, bool_and_false_right(exe_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, _), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(schema_ok, False{}), False{}, bool_and_false_right(schema_ok)) : {K.decide_cache_action(forced, has_entries, _, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  cache_meta_false(forced, has_entries, now, fetched_at, ttl)

def L.model_cache_auth_mismatch_runs_probe(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, now, fetched_at, ttl):
  %Equal.sym(Bool, Bool.and(auth_known, False{}), False{}, bool_and_false_right(auth_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, Bool.and(exe_matches, Bool.and(mtime_known, Bool.and(mtime_matches, _))))), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(mtime_matches, False{}), False{}, bool_and_false_right(mtime_matches)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, Bool.and(exe_matches, Bool.and(mtime_known, _)))), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(mtime_known, False{}), False{}, bool_and_false_right(mtime_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, Bool.and(exe_matches, _))), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(exe_matches, False{}), False{}, bool_and_false_right(exe_matches)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, _)), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(exe_known, False{}), False{}, bool_and_false_right(exe_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, _), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(schema_ok, False{}), False{}, bool_and_false_right(schema_ok)) : {K.decide_cache_action(forced, has_entries, _, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  cache_meta_false(forced, has_entries, now, fetched_at, ttl)

def L.model_cache_legacy_schema_runs_probe(forced, has_entries, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  cache_meta_false(forced, has_entries, now, fetched_at, ttl)

def L.model_cache_unknown_mtime_runs_probe(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  %Equal.sym(Bool, Bool.and(exe_matches, False{}), False{}, bool_and_false_right(exe_matches)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, Bool.and(exe_known, _)), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(exe_known, False{}), False{}, bool_and_false_right(exe_known)) : {K.decide_cache_action(forced, has_entries, Bool.and(schema_ok, _), now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  %Equal.sym(Bool, Bool.and(schema_ok, False{}), False{}, bool_and_false_right(schema_ok)) : {K.decide_cache_action(forced, has_entries, _, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  cache_meta_false(forced, has_entries, now, fetched_at, ttl)

def L.model_cache_valid_within_ttl_uses_cached(fetched_at, elapsed, rem):
  %Equal.sym(Bool, Nat.is_lt(Nat.add(fetched_at, elapsed), fetched_at), False{}, is_lt_add_right(fetched_at, elapsed)) : {Bool.pick(K.CacheAction, _, K.RunProbe{}, Bool.pick(K.CacheAction, Nat.is_lt(Nat.sub(Nat.add(fetched_at, elapsed), fetched_at), Nat.add(elapsed, Nat.add(1n, rem))), K.UseCached{}, K.RunProbe{})) == K.UseCached{} : K.CacheAction}
  %Equal.sym(Nat, Nat.sub(Nat.add(fetched_at, elapsed), fetched_at), elapsed, sub_add_left(fetched_at, elapsed)) : {Bool.pick(K.CacheAction, Nat.is_lt(_, Nat.add(elapsed, Nat.add(1n, rem))), K.UseCached{}, K.RunProbe{}) == K.UseCached{} : K.CacheAction}
  %Equal.sym(Bool, Nat.is_lt(elapsed, Nat.add(elapsed, Nat.add(1n, rem))), True{}, is_lt_add_succ(elapsed, rem)) : {Bool.pick(K.CacheAction, _, K.UseCached{}, K.RunProbe{}) == K.UseCached{} : K.CacheAction}
  {==}

def L.refresh_denied_gate_uses_static(forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at):
  {==}

def L.refresh_forced_with_network_runs_probe(disk_action, probed_ok, probed_meta, probed_at, disk_at):
  {==}

def L.refresh_forced_aborted_never_probes(allow_network, disk_action, probed_ok, probed_meta, probed_at, disk_at):
  %Equal.sym(Bool, Bool.and(allow_network, False{}), False{}, bool_and_false_right(allow_network)) : {Bool.pick(K.ModelRefreshSource, _, K.RefreshRunProbe{}, K.RefreshUseStatic{}) == K.RefreshUseStatic{} : K.ModelRefreshSource}
  {==}

def L.refresh_probed_newer_beats_disk(allow_network, aborted, disk_at, gap):
  %Equal.sym(Bool, Nat.is_lt(disk_at, Nat.add(disk_at, Nat.add(1n, gap))), True{}, is_lt_add_succ(disk_at, gap)) : {Bool.pick(K.ModelRefreshSource, _, K.RefreshUseProbed{}, K.RefreshUseDisk{}) == K.RefreshUseProbed{} : K.ModelRefreshSource}
  {==}

def L.refresh_stale_disk_uses_matching_probed(allow_network, aborted, probed_at, disk_at):
  {==}

def L.refresh_valid_disk_without_probed_uses_disk(allow_network, aborted, probed_meta, probed_at, disk_at):
  {==}

def L.refresh_stale_disk_mismatched_probe_runs_probe(probed_ok, probed_at, disk_at):
  %Equal.sym(Bool, Bool.and(probed_ok, False{}), False{}, bool_and_false_right(probed_ok)) : {Bool.pick(K.ModelRefreshSource, _, K.RefreshUseProbed{}, K.RefreshRunProbe{}) == K.RefreshRunProbe{} : K.ModelRefreshSource}
  {==}
