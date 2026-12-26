import Std

namespace B2R

inductive ConfigSource where
  | NoConfig : ConfigSource
  | JsoncConfig : ConfigSource
  | JsonConfig : ConfigSource

inductive TriFlag where
  | FlagUnset : TriFlag
  | FlagOn : TriFlag
  | FlagOff : TriFlag

inductive EnvBoolParse where
  | EnvAbsent : EnvBoolParse
  | EnvTrue : EnvBoolParse
  | EnvFalse : EnvBoolParse
  | EnvGarbage : EnvBoolParse

inductive AuthKind where
  | GeminiKey : AuthKind
  | AgentPlatform : AuthKind
  | OauthPersonal : AuthKind
  | OauthBusiness : AuthKind

inductive AuthSetting where
  | AuthUnset : AuthSetting
  | AuthValid : AuthKind → AuthSetting
  | AuthInvalid : AuthSetting

inductive DenyCode where
  | DenyNone : DenyCode
  | DenyInvalidAuth : DenyCode
  | DenyDisabled : DenyCode
  | DenyNotOptedIn : DenyCode
  | DenyEnvGarbage : DenyCode

inductive GateVerdict where
  | GateAllow : AuthKind → GateVerdict
  | GateDeny : DenyCode → GateVerdict

inductive ProviderOp where
  | OpAvailability : ProviderOp
  | OpAuthCheck : ProviderOp
  | OpResolveAmbient : ProviderOp
  | OpLogin : ProviderOp
  | OpRefreshToken : ProviderOp
  | OpRefreshModels : ProviderOp
  | OpFallback : ProviderOp
  | OpStream : ProviderOp

inductive CacheAction where
  | UseCached : CacheAction
  | RunProbe : CacheAction

inductive ExeSlot where
  | ExeMissing : ExeSlot
  | ExePresent : ExeSlot
  | ExeNotExecutable : ExeSlot

inductive ExeDecision where
  | ExeUseEnv : ExeDecision
  | ExeUseSetting : ExeDecision
  | ExeSearchPath : ExeDecision
  | ExeFailClosed : ExeDecision

inductive ResumeSetting where
  | ResumeAuto : ResumeSetting
  | ResumeOff : ResumeSetting

def resolve_global_source (has_jsonc : Bool) (has_json : Bool) : ConfigSource :=
  (match has_jsonc with | true => ConfigSource.JsoncConfig | false => (match has_json with | true => ConfigSource.JsonConfig | false => ConfigSource.NoConfig))

def merge_env_enabled (global_flag : TriFlag) (env_flag : EnvBoolParse) : TriFlag :=
  (match env_flag with | EnvBoolParse.EnvTrue => TriFlag.FlagOn | EnvBoolParse.EnvFalse => TriFlag.FlagOff | EnvBoolParse.EnvGarbage => TriFlag.FlagOff | EnvBoolParse.EnvAbsent => global_flag)

def merge_auth_setting (global_auth : AuthSetting) (env_auth : AuthSetting) : AuthSetting :=
  (match env_auth with | AuthSetting.AuthUnset => global_auth | AuthSetting.AuthValid b2r_local0 => (AuthSetting.AuthValid b2r_local0) | AuthSetting.AuthInvalid => AuthSetting.AuthInvalid)

def effective_auth_kind (setting : AuthSetting) : AuthKind :=
  (match setting with | AuthSetting.AuthValid b2r_local1 => b2r_local1 | AuthSetting.AuthUnset => AuthKind.GeminiKey | AuthSetting.AuthInvalid => AuthKind.GeminiKey)

def gate_with_kind (kind : AuthKind) (env_flag : EnvBoolParse) (global_flag : TriFlag) (has_sentinel : Bool) : GateVerdict :=
  (match env_flag with | EnvBoolParse.EnvGarbage => (GateVerdict.GateDeny DenyCode.DenyEnvGarbage) | EnvBoolParse.EnvFalse => (GateVerdict.GateDeny DenyCode.DenyDisabled) | EnvBoolParse.EnvTrue => (GateVerdict.GateAllow kind) | EnvBoolParse.EnvAbsent => (match global_flag with | TriFlag.FlagOff => (GateVerdict.GateDeny DenyCode.DenyDisabled) | TriFlag.FlagOn => (GateVerdict.GateAllow kind) | TriFlag.FlagUnset => (match has_sentinel with | true => (GateVerdict.GateAllow kind) | false => (GateVerdict.GateDeny DenyCode.DenyNotOptedIn))))

def decide_provider_gate (op : ProviderOp) (auth : AuthSetting) (global_flag : TriFlag) (env_flag : EnvBoolParse) (has_sentinel : Bool) : GateVerdict :=
  (match auth with | AuthSetting.AuthInvalid => (GateVerdict.GateDeny DenyCode.DenyInvalidAuth) | AuthSetting.AuthUnset => (gate_with_kind AuthKind.GeminiKey env_flag global_flag has_sentinel) | AuthSetting.AuthValid b2r_local2 => (gate_with_kind b2r_local2 env_flag global_flag has_sentinel))

def decide_subscription_enabled (provider_flag : TriFlag) (provider_env : EnvBoolParse) (provider_auth : AuthSetting) (has_sentinel : Bool) (sub_flag : TriFlag) (sub_env : EnvBoolParse) : Bool :=
  (match sub_flag with | TriFlag.FlagOn => (match sub_env with | EnvBoolParse.EnvTrue => true | EnvBoolParse.EnvFalse => false | EnvBoolParse.EnvGarbage => false | EnvBoolParse.EnvAbsent => true) | TriFlag.FlagOff => (match sub_env with | EnvBoolParse.EnvTrue => true | EnvBoolParse.EnvFalse => false | EnvBoolParse.EnvGarbage => false | EnvBoolParse.EnvAbsent => false) | TriFlag.FlagUnset => (match sub_env with | EnvBoolParse.EnvTrue => true | EnvBoolParse.EnvFalse => false | EnvBoolParse.EnvGarbage => false | EnvBoolParse.EnvAbsent => false))

def decide_cache_action (forced : Bool) (cached_ok : Bool) (meta_matches : Bool) (now : Nat) (checked_at : Nat) (ttl : Nat) : CacheAction :=
  (match forced with | false => (match cached_ok with | true => (match meta_matches with | true => (if (Nat.blt now checked_at) then CacheAction.RunProbe else (if (Nat.blt (now - checked_at) ttl) then CacheAction.UseCached else CacheAction.RunProbe)) | _ => CacheAction.RunProbe) | _ => CacheAction.RunProbe) | _ => CacheAction.RunProbe)

def decide_executable (env_slot : ExeSlot) (setting_slot : ExeSlot) : ExeDecision :=
  (match env_slot with | ExeSlot.ExePresent => ExeDecision.ExeUseEnv | ExeSlot.ExeNotExecutable => ExeDecision.ExeFailClosed | ExeSlot.ExeMissing => (match setting_slot with | ExeSlot.ExePresent => ExeDecision.ExeUseSetting | ExeSlot.ExeNotExecutable => ExeDecision.ExeFailClosed | ExeSlot.ExeMissing => ExeDecision.ExeSearchPath))

def should_resume_conversation (mode : ResumeSetting) (has_conversation : Bool) : Bool :=
  (match mode with | ResumeSetting.ResumeAuto => (match has_conversation with | true => true | _ => false) | _ => false)

def is_gate_allow (v : GateVerdict) : Bool :=
  (match v with | GateVerdict.GateAllow _ => true | GateVerdict.GateDeny _ => false)

theorem law_jsonc_dominates_json (has_json : Bool) :
    (((resolve_global_source true has_json) : ConfigSource) = ConfigSource.JsoncConfig) := by
  cases has_json
  all_goals try simp [resolve_global_source]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_json_when_no_jsonc :
    (((resolve_global_source false true) : ConfigSource) = ConfigSource.JsonConfig) := by
  try simp [resolve_global_source]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_no_config_when_neither :
    (((resolve_global_source false false) : ConfigSource) = ConfigSource.NoConfig) := by
  try simp [resolve_global_source]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_invalid_auth_always_denies (op : ProviderOp) (gflag : TriFlag) (eflag : EnvBoolParse) (sentinel : Bool) :
    (((decide_provider_gate op AuthSetting.AuthInvalid gflag eflag sentinel) : GateVerdict) = (GateVerdict.GateDeny DenyCode.DenyInvalidAuth)) := by
  cases gflag
  all_goals cases eflag
  all_goals cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_env_garbage_fails_closed_provider (op : ProviderOp) (auth : AuthSetting) (gflag : TriFlag) (sentinel : Bool) :
    (((is_gate_allow (decide_provider_gate op auth gflag EnvBoolParse.EnvGarbage sentinel)) : Bool) = false) := by
  cases auth
  all_goals cases gflag
  all_goals cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate, is_gate_allow]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_env_garbage_fails_closed_sub (pflag : TriFlag) (penv : EnvBoolParse) (pauth : AuthSetting) (sentinel : Bool) (sflag : TriFlag) :
    (((decide_subscription_enabled pflag penv pauth sentinel sflag EnvBoolParse.EnvGarbage) : Bool) = false) := by
  cases sflag
  all_goals try simp [decide_subscription_enabled]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_explicit_disable_dominates_sentinel (op : ProviderOp) (auth : AuthSetting) (sentinel : Bool) :
    (((is_gate_allow (decide_provider_gate op auth TriFlag.FlagOff EnvBoolParse.EnvAbsent sentinel)) : Bool) = false) := by
  cases auth
  all_goals cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate, is_gate_allow]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_env_false_dominates_global_on (op : ProviderOp) (auth : AuthSetting) (sentinel : Bool) :
    (((is_gate_allow (decide_provider_gate op auth TriFlag.FlagOn EnvBoolParse.EnvFalse sentinel)) : Bool) = false) := by
  cases auth
  all_goals cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate, is_gate_allow]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_default_off_without_sentinel (op : ProviderOp) (auth : AuthSetting) :
    (((is_gate_allow (decide_provider_gate op auth TriFlag.FlagUnset EnvBoolParse.EnvAbsent false)) : Bool) = false) := by
  cases auth
  all_goals try simp [gate_with_kind, decide_provider_gate, is_gate_allow]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_subscription_non_interference (pflag1 : TriFlag) (pflag2 : TriFlag) (penv1 : EnvBoolParse) (penv2 : EnvBoolParse) (pauth1 : AuthSetting) (pauth2 : AuthSetting) (s1 : Bool) (s2 : Bool) (sflag : TriFlag) (senv : EnvBoolParse) :
    (((decide_subscription_enabled pflag1 penv1 pauth1 s1 sflag senv) : Bool) = (decide_subscription_enabled pflag2 penv2 pauth2 s2 sflag senv)) := by
  cases pflag1
  all_goals cases pflag2
  all_goals cases penv1
  all_goals try simp [decide_subscription_enabled]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (apply Bool.eq_iff_iff.mpr; try simp at *; omega) | (apply Bool.eq_iff_iff.mpr; try simp [Bool.eq_false_iff] at *; omega)

theorem law_sub_default_off (pflag : TriFlag) (penv : EnvBoolParse) (pauth : AuthSetting) (sentinel : Bool) :
    (((decide_subscription_enabled pflag penv pauth sentinel TriFlag.FlagUnset EnvBoolParse.EnvAbsent) : Bool) = false) := by
  try simp [decide_subscription_enabled]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cache_forced_runs_probe (ok : Bool) (v : Bool) (now : Nat) (checked : Nat) (ttl : Nat) :
    (((decide_cache_action true ok v now checked ttl) : CacheAction) = CacheAction.RunProbe) := by
  cases ok
  all_goals cases v
  all_goals try simp [decide_cache_action]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cache_meta_mismatch_runs_probe (forced : Bool) (ok : Bool) (now : Nat) (checked : Nat) (ttl : Nat) :
    (((decide_cache_action forced ok false now checked ttl) : CacheAction) = CacheAction.RunProbe) := by
  cases forced
  all_goals cases ok
  all_goals try simp [decide_cache_action, Bool.eq_false_iff]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cache_clock_skew_runs_probe (forced : Bool) (ok : Bool) (v : Bool) (now : Nat) (gap : Nat) (ttl : Nat) :
    (((decide_cache_action forced ok v now (now + ((1 : Nat) + gap)) ttl) : CacheAction) = CacheAction.RunProbe) := by
  cases forced
  all_goals cases ok
  all_goals cases v
  all_goals try simp [decide_cache_action]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_cache_expired_runs_probe (forced : Bool) (ok : Bool) (v : Bool) (checked : Nat) (ttl : Nat) (extra : Nat) :
    (((decide_cache_action forced ok v (checked + (ttl + extra)) checked ttl) : CacheAction) = CacheAction.RunProbe) := by
  cases forced
  all_goals cases ok
  all_goals cases v
  all_goals try simp [decide_cache_action]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_explicit_exe_env_fails_closed (s : ExeSlot) :
    (((decide_executable ExeSlot.ExeNotExecutable s) : ExeDecision) = ExeDecision.ExeFailClosed) := by
  cases s
  all_goals try simp [decide_executable]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_explicit_exe_setting_fails_closed :
    (((decide_executable ExeSlot.ExeMissing ExeSlot.ExeNotExecutable) : ExeDecision) = ExeDecision.ExeFailClosed) := by
  try simp [decide_executable]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_personal_allowed_when_enabled (op : ProviderOp) (sentinel : Bool) :
    (((decide_provider_gate op (AuthSetting.AuthValid AuthKind.OauthPersonal) TriFlag.FlagOn EnvBoolParse.EnvAbsent sentinel) : GateVerdict) = (GateVerdict.GateAllow AuthKind.OauthPersonal)) := by
  cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_business_allowed_when_enabled (op : ProviderOp) (sentinel : Bool) :
    (((decide_provider_gate op (AuthSetting.AuthValid AuthKind.OauthBusiness) TriFlag.FlagOn EnvBoolParse.EnvAbsent sentinel) : GateVerdict) = (GateVerdict.GateAllow AuthKind.OauthBusiness)) := by
  cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_personal_denied_when_disabled (op : ProviderOp) (sentinel : Bool) :
    (((decide_provider_gate op (AuthSetting.AuthValid AuthKind.OauthPersonal) TriFlag.FlagOff EnvBoolParse.EnvAbsent sentinel) : GateVerdict) = (GateVerdict.GateDeny DenyCode.DenyDisabled)) := by
  cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_business_denied_when_disabled (op : ProviderOp) (sentinel : Bool) :
    (((decide_provider_gate op (AuthSetting.AuthValid AuthKind.OauthBusiness) TriFlag.FlagOff EnvBoolParse.EnvAbsent sentinel) : GateVerdict) = (GateVerdict.GateDeny DenyCode.DenyDisabled)) := by
  cases sentinel
  all_goals try simp [gate_with_kind, decide_provider_gate]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_jsonc_dominates_json
#print axioms B2R.law_json_when_no_jsonc
#print axioms B2R.law_no_config_when_neither
#print axioms B2R.law_invalid_auth_always_denies
#print axioms B2R.law_env_garbage_fails_closed_provider
#print axioms B2R.law_env_garbage_fails_closed_sub
#print axioms B2R.law_explicit_disable_dominates_sentinel
#print axioms B2R.law_env_false_dominates_global_on
#print axioms B2R.law_default_off_without_sentinel
#print axioms B2R.law_subscription_non_interference
#print axioms B2R.law_sub_default_off
#print axioms B2R.law_cache_forced_runs_probe
#print axioms B2R.law_cache_meta_mismatch_runs_probe
#print axioms B2R.law_cache_clock_skew_runs_probe
#print axioms B2R.law_cache_expired_runs_probe
#print axioms B2R.law_explicit_exe_env_fails_closed
#print axioms B2R.law_explicit_exe_setting_fails_closed
#print axioms B2R.law_oauth_personal_allowed_when_enabled
#print axioms B2R.law_oauth_business_allowed_when_enabled
#print axioms B2R.law_oauth_personal_denied_when_disabled
#print axioms B2R.law_oauth_business_denied_when_disabled
