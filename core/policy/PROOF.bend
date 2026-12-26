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

def L.oauth_business_denied_when_disabled(op, sentinel):
  {==}
