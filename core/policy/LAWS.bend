import Base
import ./kernel.bend as K

def is_gate_allow(v: K.GateVerdict) -> Bool:
  match v:
    case K.GateAllow{_}:
      True{}
    case K.GateDeny{_}:
      False{}

law jsonc_dominates_json:
  for has_json: Bool
  {K.resolve_global_source(True{}, has_json) == K.JsoncConfig{} : K.ConfigSource}

law json_when_no_jsonc:
  {K.resolve_global_source(False{}, True{}) == K.JsonConfig{} : K.ConfigSource}

law no_config_when_neither:
  {K.resolve_global_source(False{}, False{}) == K.NoConfig{} : K.ConfigSource}

law invalid_auth_always_denies:
  for op: K.ProviderOp
  for gflag: K.TriFlag
  for eflag: K.EnvBoolParse
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthInvalid{}, gflag, eflag, sentinel) == K.GateDeny{K.DenyInvalidAuth{}} : K.GateVerdict}

law env_garbage_fails_closed_provider:
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for gflag: K.TriFlag
  for sentinel: Bool
  {is_gate_allow(K.decide_provider_gate(op, auth, gflag, K.EnvGarbage{}, sentinel)) == False{} : Bool}

law env_garbage_fails_closed_sub:
  for pflag: K.TriFlag
  for penv: K.EnvBoolParse
  for pauth: K.AuthSetting
  for sentinel: Bool
  for sflag: K.TriFlag
  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, sflag, K.EnvGarbage{}) == False{} : Bool}

law explicit_disable_dominates_sentinel:
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for sentinel: Bool
  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOff{}, K.EnvAbsent{}, sentinel)) == False{} : Bool}

law env_false_dominates_global_on:
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for sentinel: Bool
  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOn{}, K.EnvFalse{}, sentinel)) == False{} : Bool}

law default_off_without_sentinel:
  for op: K.ProviderOp
  for auth: K.AuthSetting
  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagUnset{}, K.EnvAbsent{}, False{})) == False{} : Bool}

law subscription_non_interference:
  for pflag1: K.TriFlag
  for pflag2: K.TriFlag
  for penv1: K.EnvBoolParse
  for penv2: K.EnvBoolParse
  for pauth1: K.AuthSetting
  for pauth2: K.AuthSetting
  for s1: Bool
  for s2: Bool
  for sflag: K.TriFlag
  for senv: K.EnvBoolParse
  {K.decide_subscription_enabled(pflag1, penv1, pauth1, s1, sflag, senv) == K.decide_subscription_enabled(pflag2, penv2, pauth2, s2, sflag, senv) : Bool}

law sub_default_off:
  for pflag: K.TriFlag
  for penv: K.EnvBoolParse
  for pauth: K.AuthSetting
  for sentinel: Bool
  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, K.FlagUnset{}, K.EnvAbsent{}) == False{} : Bool}

law cache_forced_runs_probe:
  for ok: Bool
  for meta: Bool
  for now: Nat
  for checked: Nat
  for ttl: Nat
  {K.decide_cache_action(True{}, ok, meta, now, checked, ttl) == K.RunProbe{} : K.CacheAction}

law cache_meta_mismatch_runs_probe:
  for forced: Bool
  for ok: Bool
  for now: Nat
  for checked: Nat
  for ttl: Nat
  {K.decide_cache_action(forced, ok, False{}, now, checked, ttl) == K.RunProbe{} : K.CacheAction}

law cache_clock_skew_runs_probe:
  for forced: Bool
  for ok: Bool
  for meta: Bool
  for +now: Nat
  for gap: Nat
  for ttl: Nat
  {K.decide_cache_action(forced, ok, meta, now, Nat.add(now, Nat.add(1n, gap)), ttl) == K.RunProbe{} : K.CacheAction}

law cache_expired_runs_probe:
  for forced: Bool
  for ok: Bool
  for meta: Bool
  for +checked: Nat
  for +ttl: Nat
  for +extra: Nat
  {K.decide_cache_action(forced, ok, meta, Nat.add(checked, Nat.add(ttl, extra)), checked, ttl) == K.RunProbe{} : K.CacheAction}

law explicit_exe_env_fails_closed:
  for s: K.ExeSlot
  {K.decide_executable(K.ExeNotExecutable{}, s) == K.ExeFailClosed{} : K.ExeDecision}

law explicit_exe_setting_fails_closed:
  {K.decide_executable(K.ExeMissing{}, K.ExeNotExecutable{}) == K.ExeFailClosed{} : K.ExeDecision}

law oauth_personal_allowed_when_enabled:
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthPersonal{}} : K.GateVerdict}

law oauth_business_allowed_when_enabled:
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthBusiness{}} : K.GateVerdict}

law oauth_personal_denied_when_disabled:
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}

law oauth_business_denied_when_disabled:
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}

law model_cache_mtime_mismatch_runs_probe:
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, False{}, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}

law model_cache_exe_mismatch_runs_probe:
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, False{}, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}

law model_cache_auth_mismatch_runs_probe:
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, False{}, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}

law model_cache_legacy_schema_runs_probe:
  for forced: Bool
  for has_entries: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, False{}, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}

law model_cache_unknown_mtime_runs_probe:
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, False{}, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}

law model_cache_valid_within_ttl_uses_cached:
  for +fetched_at: Nat
  for +elapsed: Nat
  for rem: Nat
  {K.decide_model_cache_action(False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, Nat.add(fetched_at, elapsed), fetched_at, Nat.add(elapsed, Nat.add(1n, rem))) == K.UseCached{} : K.CacheAction}

law refresh_denied_gate_uses_static:
  for forced: Bool
  for allow_network: Bool
  for aborted: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(False{}, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}

law refresh_forced_with_network_runs_probe:
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, True{}, True{}, False{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}

law refresh_forced_aborted_never_probes:
  for allow_network: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, True{}, allow_network, True{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}

law refresh_probed_newer_beats_disk:
  for allow_network: Bool
  for aborted: Bool
  for +disk_at: Nat
  for gap: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, True{}, True{}, Nat.add(disk_at, Nat.add(1n, gap)), disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}

law refresh_stale_disk_uses_matching_probed:
  for allow_network: Bool
  for aborted: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.RunProbe{}, True{}, True{}, probed_at, disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}

law refresh_valid_disk_without_probed_uses_disk:
  for allow_network: Bool
  for aborted: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, False{}, probed_meta, probed_at, disk_at) == K.RefreshUseDisk{} : K.ModelRefreshSource}

law refresh_stale_disk_mismatched_probe_runs_probe:
  for probed_ok: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, True{}, False{}, K.RunProbe{}, probed_ok, False{}, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}
