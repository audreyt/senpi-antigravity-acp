/** Runtime interface of core/policy/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type ConfigSource = Tag<"NoConfig" | "JsoncConfig" | "JsonConfig">;
export type AuthKind = Tag<"GeminiKey" | "AgentPlatform" | "OauthPersonal" | "OauthBusiness">;
export type AuthSetting =
  | Tag<"AuthUnset" | "AuthInvalid">
  | (Tag<"AuthValid"> & { readonly kind: AuthKind });
export type TriFlag = Tag<"FlagUnset" | "FlagOn" | "FlagOff">;
export type EnvBoolParse = Tag<"EnvAbsent" | "EnvTrue" | "EnvFalse" | "EnvGarbage">;
export type ResumeSetting = Tag<"ResumeAuto" | "ResumeOff">;
export type ProviderOp = Tag<
  | "OpAvailability"
  | "OpAuthCheck"
  | "OpResolveAmbient"
  | "OpLogin"
  | "OpRefreshToken"
  | "OpRefreshModels"
  | "OpFallback"
  | "OpStream"
>;
export type DenyCode = Tag<
  "DenyNone" | "DenyInvalidAuth" | "DenyDisabled" | "DenyNotOptedIn" | "DenyEnvGarbage"
>;
export type GateVerdict =
  | (Tag<"GateAllow"> & { readonly auth: AuthKind })
  | (Tag<"GateDeny"> & { readonly code: DenyCode });
export type CacheAction = Tag<"UseCached" | "RunProbe">;
export type ModelRefreshSource = Tag<
  "RefreshUseProbed" | "RefreshUseDisk" | "RefreshRunProbe" | "RefreshUseStatic"
>;
export type ExeSlot = Tag<"ExeMissing" | "ExePresent" | "ExeNotExecutable">;
export type ExeDecision = Tag<"ExeUseEnv" | "ExeUseSetting" | "ExeSearchPath" | "ExeFailClosed">;

declare const kernel: {
  readonly resolve_global_source: (has_jsonc: boolean, has_json: boolean) => ConfigSource;
  readonly merge_env_enabled: (global_flag: TriFlag, env_flag: EnvBoolParse) => TriFlag;
  readonly merge_auth_setting: (global_auth: AuthSetting, env_auth: AuthSetting) => AuthSetting;
  readonly effective_auth_kind: (setting: AuthSetting) => AuthKind;
  readonly gate_with_kind: (
    kind: AuthKind,
    env_flag: EnvBoolParse,
    global_flag: TriFlag,
    has_sentinel: boolean,
  ) => GateVerdict;
  readonly decide_provider_gate: (
    op: ProviderOp,
    auth: AuthSetting,
    global_flag: TriFlag,
    env_flag: EnvBoolParse,
    has_sentinel: boolean,
  ) => GateVerdict;
  readonly decide_subscription_enabled: (
    provider_flag: TriFlag,
    provider_env: EnvBoolParse,
    provider_auth: AuthSetting,
    has_sentinel: boolean,
    sub_flag: TriFlag,
    sub_env: EnvBoolParse,
  ) => boolean;
  readonly decide_cache_action: (
    forced: boolean,
    cached_ok: boolean,
    meta_matches: boolean,
    now: number,
    checked_at: number,
    ttl: number,
  ) => CacheAction;
  readonly model_cache_meta_matches: (
    schema_ok: boolean,
    exe_known: boolean,
    exe_matches: boolean,
    mtime_known: boolean,
    mtime_matches: boolean,
    auth_known: boolean,
    auth_matches: boolean,
  ) => boolean;
  readonly decide_model_cache_action: (
    forced: boolean,
    has_entries: boolean,
    schema_ok: boolean,
    exe_known: boolean,
    exe_matches: boolean,
    mtime_known: boolean,
    mtime_matches: boolean,
    auth_known: boolean,
    auth_matches: boolean,
    now: number,
    fetched_at: number,
    ttl: number,
  ) => CacheAction;
  readonly decide_model_refresh_source: (
    gate_allowed: boolean,
    forced: boolean,
    allow_network: boolean,
    aborted: boolean,
    disk_action: CacheAction,
    probed_ok: boolean,
    probed_meta_matches: boolean,
    probed_at: number,
    disk_at: number,
  ) => ModelRefreshSource;
  readonly decide_executable: (env_slot: ExeSlot, setting_slot: ExeSlot) => ExeDecision;
  readonly should_resume_conversation: (mode: ResumeSetting, has_conversation: boolean) => boolean;
};

export default kernel;
