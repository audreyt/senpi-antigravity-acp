import Base

# Global-only config source precedence (project settings are absent by type).
type ConfigSource is Data:
  NoConfig{}
  JsoncConfig{}
  JsonConfig{}

# Strict 4-value verified provider authMethod allowlist.
type AuthKind is Data:
  GeminiKey{}
  AgentPlatform{}
  OauthPersonal{}
  OauthBusiness{}

type AuthSetting is Data:
  AuthUnset{}
  AuthValid{kind: AuthKind}
  AuthInvalid{}

type TriFlag is Data:
  FlagUnset{}
  FlagOn{}
  FlagOff{}

# S1: malformed environment boolean strings fail closed as EnvGarbage.
type EnvBoolParse is Data:
  EnvAbsent{}
  EnvTrue{}
  EnvFalse{}
  EnvGarbage{}

type ResumeSetting is Data:
  ResumeAuto{}
  ResumeOff{}

# All 8 provider operations gated by decide_provider_gate (A4/A5).
type ProviderOp is Data:
  OpAvailability{}
  OpAuthCheck{}
  OpResolveAmbient{}
  OpLogin{}
  OpRefreshToken{}
  OpRefreshModels{}
  OpFallback{}
  OpStream{}

type DenyCode is Data:
  DenyNone{}
  DenyInvalidAuth{}
  DenyDisabled{}
  DenyNotOptedIn{}
  DenyEnvGarbage{}

type GateVerdict is Data:
  GateAllow{auth: AuthKind}
  GateDeny{code: DenyCode}

type CacheAction is Data:
  UseCached{}
  RunProbe{}

# ExeMissing means not configured; ExeNotExecutable means configured path is missing or not X_OK (S3).
type ExeSlot is Data:
  ExeMissing{}
  ExePresent{}
  ExeNotExecutable{}

type ExeDecision is Data:
  ExeUseEnv{}
  ExeUseSetting{}
  ExeSearchPath{}
  ExeFailClosed{}

def resolve_global_source(has_jsonc: Bool, has_json: Bool) -> ConfigSource:
  match has_jsonc has_json:
    case True{} _:
      JsoncConfig{}
    case False{} True{}:
      JsonConfig{}
    case False{} False{}:
      NoConfig{}

def merge_env_enabled(global_flag: TriFlag, env_flag: EnvBoolParse) -> TriFlag:
  match env_flag:
    case EnvTrue{}:
      FlagOn{}
    case EnvFalse{}:
      FlagOff{}
    case EnvGarbage{}:
      FlagOff{}
    case EnvAbsent{}:
      global_flag

def merge_auth_setting(global_auth: AuthSetting, env_auth: AuthSetting) -> AuthSetting:
  match env_auth:
    case AuthUnset{}:
      global_auth
    case AuthValid{kind}:
      AuthValid{kind}
    case AuthInvalid{}:
      AuthInvalid{}

def effective_auth_kind(setting: AuthSetting) -> AuthKind:
  match setting:
    case AuthValid{kind}:
      kind
    case AuthUnset{}:
      GeminiKey{}
    case AuthInvalid{}:
      GeminiKey{}

def gate_with_kind(kind: AuthKind, env_flag: EnvBoolParse, global_flag: TriFlag, has_sentinel: Bool) -> GateVerdict:
  match env_flag:
    case EnvGarbage{}:
      GateDeny{DenyEnvGarbage{}}
    case EnvFalse{}:
      GateDeny{DenyDisabled{}}
    case EnvTrue{}:
      GateAllow{kind}
    case EnvAbsent{}:
      match global_flag:
        case FlagOff{}:
          GateDeny{DenyDisabled{}}
        case FlagOn{}:
          GateAllow{kind}
        case FlagUnset{}:
          match has_sentinel:
            case True{}:
              GateAllow{kind}
            case False{}:
              GateDeny{DenyNotOptedIn{}}

def decide_provider_gate(op: ProviderOp, auth: AuthSetting, global_flag: TriFlag, env_flag: EnvBoolParse, has_sentinel: Bool) -> GateVerdict:
  match auth:
    case AuthInvalid{}:
      GateDeny{DenyInvalidAuth{}}
    case AuthUnset{}:
      gate_with_kind(GeminiKey{}, env_flag, global_flag, has_sentinel)
    case AuthValid{kind}:
      gate_with_kind(kind, env_flag, global_flag, has_sentinel)

# Subscription delegation is strictly independent of provider flags, auth, and sentinel.
def decide_subscription_enabled(provider_flag: TriFlag, provider_env: EnvBoolParse, provider_auth: AuthSetting, has_sentinel: Bool, sub_flag: TriFlag, sub_env: EnvBoolParse) -> Bool:
  match sub_flag sub_env:
    case _ EnvTrue{}:
      True{}
    case _ EnvFalse{}:
      False{}
    case _ EnvGarbage{}:
      False{}
    case FlagOn{} EnvAbsent{}:
      True{}
    case FlagOff{} EnvAbsent{}:
      False{}
    case FlagUnset{} EnvAbsent{}:
      False{}

# Cache check invalidates on forced probe, failed cache, metadata mismatch, clock skew (now < checked_at), or expiry (A1/A2).
def decide_cache_action(forced: Bool, cached_ok: Bool, meta_matches: Bool, +now: Nat, +checked_at: Nat, ttl: Nat) -> CacheAction:
  match forced cached_ok meta_matches:
    case False{} True{} True{}:
      Bool.pick(CacheAction, Nat.is_lt(now, checked_at), RunProbe{},
        Bool.pick(CacheAction, Nat.is_lt(Nat.sub(now, checked_at), ttl), UseCached{}, RunProbe{}))
    case _ _ _:
      RunProbe{}

# Explicit env/setting executable paths fail closed instead of silently falling back to PATH (S3).
def decide_executable(env_slot: ExeSlot, setting_slot: ExeSlot) -> ExeDecision:
  match env_slot:
    case ExePresent{}:
      ExeUseEnv{}
    case ExeNotExecutable{}:
      ExeFailClosed{}
    case ExeMissing{}:
      match setting_slot:
        case ExePresent{}:
          ExeUseSetting{}
        case ExeNotExecutable{}:
          ExeFailClosed{}
        case ExeMissing{}:
          ExeSearchPath{}

def should_resume_conversation(mode: ResumeSetting, has_conversation: Bool) -> Bool:
  match mode has_conversation:
    case ResumeAuto{} True{}:
      True{}
    case _ _:
      False{}
