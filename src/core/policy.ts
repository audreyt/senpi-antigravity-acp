import { assertBool, assertTag, nat } from "./host.ts";
import policyKernel, {
  type AuthKind,
  type AuthSetting,
  type CacheAction,
  type EnvBoolParse,
  type ExeSlot,
  type ProviderOp,
  type ResumeSetting,
  type TriFlag,
} from "./policy.generated.mjs";

export { policyKernel };

const CONFIG_SOURCES = ["NoConfig", "JsoncConfig", "JsonConfig"] as const;
const AUTH_KINDS = ["GeminiKey", "AgentPlatform", "OauthPersonal", "OauthBusiness"] as const;
const AUTH_SETTING_TAGS = ["AuthUnset", "AuthValid", "AuthInvalid"] as const;
const TRI_FLAGS = ["FlagUnset", "FlagOn", "FlagOff"] as const;
const ENV_BOOL_PARSES = ["EnvAbsent", "EnvTrue", "EnvFalse", "EnvGarbage"] as const;
const RESUME_SETTINGS = ["ResumeAuto", "ResumeOff"] as const;
const PROVIDER_OPS = [
  "OpAvailability",
  "OpAuthCheck",
  "OpResolveAmbient",
  "OpLogin",
  "OpRefreshToken",
  "OpRefreshModels",
  "OpFallback",
  "OpStream",
] as const;
const DENY_CODES = [
  "DenyNone",
  "DenyInvalidAuth",
  "DenyDisabled",
  "DenyNotOptedIn",
  "DenyEnvGarbage",
] as const;
const GATE_VERDICT_TAGS = ["GateAllow", "GateDeny"] as const;
const CACHE_ACTIONS = ["UseCached", "RunProbe"] as const;
const MODEL_REFRESH_SOURCES = [
  "RefreshUseProbed",
  "RefreshUseDisk",
  "RefreshRunProbe",
  "RefreshUseStatic",
] as const;
const EXE_SLOTS = ["ExeMissing", "ExePresent", "ExeNotExecutable"] as const;
const EXE_DECISIONS = ["ExeUseEnv", "ExeUseSetting", "ExeSearchPath", "ExeFailClosed"] as const;

export type ConfigSourceTag = (typeof CONFIG_SOURCES)[number];
export type AuthKindTag = (typeof AUTH_KINDS)[number];
export type AuthSettingInput =
  | { readonly kind: "AuthUnset" }
  | { readonly kind: "AuthInvalid" }
  | { readonly kind: "AuthValid"; readonly auth: AuthKindTag };
export type TriFlagTag = (typeof TRI_FLAGS)[number];
export type EnvBoolParseTag = (typeof ENV_BOOL_PARSES)[number];
export type ResumeSettingTag = (typeof RESUME_SETTINGS)[number];
export type ProviderOpTag = (typeof PROVIDER_OPS)[number];
export type DenyCodeTag = (typeof DENY_CODES)[number];
export type GateVerdictResult =
  | { readonly allowed: true; readonly auth: AuthKindTag }
  | { readonly allowed: false; readonly code: DenyCodeTag };
export type CacheActionTag = (typeof CACHE_ACTIONS)[number];
export type ModelRefreshSourceTag = (typeof MODEL_REFRESH_SOURCES)[number];
export type ExeSlotTag = (typeof EXE_SLOTS)[number];
export type ExeDecisionTag = (typeof EXE_DECISIONS)[number];

function toAuthKind(tag: AuthKindTag): AuthKind {
  return { $: assertTag({ $: tag }, AUTH_KINDS, "policy.authKind") };
}

function toAuthSetting(input: AuthSettingInput): AuthSetting {
  const tag = assertTag({ $: input.kind }, AUTH_SETTING_TAGS, "policy.authSetting");
  if (tag === "AuthValid") {
    return { $: "AuthValid", kind: toAuthKind((input as { readonly auth: AuthKindTag }).auth) };
  }
  return { $: tag };
}

function toTriFlag(tag: TriFlagTag): TriFlag {
  return { $: assertTag({ $: tag }, TRI_FLAGS, "policy.triFlag") };
}

function toEnvBoolParse(tag: EnvBoolParseTag): EnvBoolParse {
  return { $: assertTag({ $: tag }, ENV_BOOL_PARSES, "policy.envBoolParse") };
}

function toResumeSetting(tag: ResumeSettingTag): ResumeSetting {
  return { $: assertTag({ $: tag }, RESUME_SETTINGS, "policy.resumeSetting") };
}

function toProviderOp(tag: ProviderOpTag): ProviderOp {
  return { $: assertTag({ $: tag }, PROVIDER_OPS, "policy.providerOp") };
}

function toCacheAction(tag: CacheActionTag): CacheAction {
  return { $: assertTag({ $: tag }, CACHE_ACTIONS, "policy.cacheAction") };
}

function toExeSlot(tag: ExeSlotTag): ExeSlot {
  return { $: assertTag({ $: tag }, EXE_SLOTS, "policy.exeSlot") };
}

export function resolveGlobalSource(hasJsonc: boolean, hasJson: boolean): ConfigSourceTag {
  return assertTag(
    policyKernel.resolve_global_source(Boolean(hasJsonc), Boolean(hasJson)),
    CONFIG_SOURCES,
    "policy.resolveGlobalSource",
  );
}

export function mergeEnvEnabled(globalFlag: TriFlagTag, envFlag: EnvBoolParseTag): TriFlagTag {
  return assertTag(
    policyKernel.merge_env_enabled(toTriFlag(globalFlag), toEnvBoolParse(envFlag)),
    TRI_FLAGS,
    "policy.mergeEnvEnabled",
  );
}

export function mergeAuthSetting(
  globalAuth: AuthSettingInput,
  envAuth: AuthSettingInput,
): AuthSettingInput {
  const merged = policyKernel.merge_auth_setting(
    toAuthSetting(globalAuth),
    toAuthSetting(envAuth),
  );
  const tag = assertTag(merged, AUTH_SETTING_TAGS, "policy.mergeAuthSetting");
  if (tag === "AuthValid") {
    const auth = assertTag(
      (merged as { readonly kind: unknown }).kind,
      AUTH_KINDS,
      "policy.mergeAuthSetting.kind",
    );
    return { kind: "AuthValid", auth };
  }
  return { kind: tag };
}

export function effectiveAuthKind(setting: AuthSettingInput): AuthKindTag {
  return assertTag(
    policyKernel.effective_auth_kind(toAuthSetting(setting)),
    AUTH_KINDS,
    "policy.effectiveAuthKind",
  );
}

export function decideProviderGate(
  op: ProviderOpTag,
  auth: AuthSettingInput,
  globalFlag: TriFlagTag,
  envFlag: EnvBoolParseTag,
  hasSentinel: boolean,
): GateVerdictResult {
  const verdict = policyKernel.decide_provider_gate(
    toProviderOp(op),
    toAuthSetting(auth),
    toTriFlag(globalFlag),
    toEnvBoolParse(envFlag),
    Boolean(hasSentinel),
  );
  const tag = assertTag(verdict, GATE_VERDICT_TAGS, "policy.decideProviderGate");
  if (tag === "GateAllow") {
    const authKind = assertTag(
      (verdict as { readonly auth: unknown }).auth,
      AUTH_KINDS,
      "policy.decideProviderGate.auth",
    );
    return { allowed: true, auth: authKind };
  }
  const code = assertTag(
    (verdict as { readonly code: unknown }).code,
    DENY_CODES,
    "policy.decideProviderGate.code",
  );
  return { allowed: false, code };
}

export function decideSubscriptionEnabled(
  providerFlag: TriFlagTag,
  providerEnv: EnvBoolParseTag,
  providerAuth: AuthSettingInput,
  hasSentinel: boolean,
  subFlag: TriFlagTag,
  subEnv: EnvBoolParseTag,
): boolean {
  return assertBool(
    policyKernel.decide_subscription_enabled(
      toTriFlag(providerFlag),
      toEnvBoolParse(providerEnv),
      toAuthSetting(providerAuth),
      Boolean(hasSentinel),
      toTriFlag(subFlag),
      toEnvBoolParse(subEnv),
    ),
    "policy.decideSubscriptionEnabled",
  );
}

export function decideCacheAction(
  forced: boolean,
  cachedOk: boolean,
  metaMatches: boolean,
  now: number,
  checkedAt: number,
  ttl: number,
): CacheActionTag {
  return assertTag(
    policyKernel.decide_cache_action(
      Boolean(forced),
      Boolean(cachedOk),
      Boolean(metaMatches),
      nat(now),
      nat(checkedAt),
      nat(ttl),
    ),
    CACHE_ACTIONS,
    "policy.decideCacheAction",
  );
}

export function modelCacheMetaMatches(
  schemaOk: boolean,
  exeKnown: boolean,
  exeMatches: boolean,
  mtimeKnown: boolean,
  mtimeMatches: boolean,
  authKnown: boolean,
  authMatches: boolean,
): boolean {
  return assertBool(
    policyKernel.model_cache_meta_matches(
      Boolean(schemaOk),
      Boolean(exeKnown),
      Boolean(exeMatches),
      Boolean(mtimeKnown),
      Boolean(mtimeMatches),
      Boolean(authKnown),
      Boolean(authMatches),
    ),
    "policy.modelCacheMetaMatches",
  );
}

export function decideModelCacheAction(
  forced: boolean,
  hasEntries: boolean,
  schemaOk: boolean,
  exeKnown: boolean,
  exeMatches: boolean,
  mtimeKnown: boolean,
  mtimeMatches: boolean,
  authKnown: boolean,
  authMatches: boolean,
  now: number,
  fetchedAt: number,
  ttl: number,
): CacheActionTag {
  return assertTag(
    policyKernel.decide_model_cache_action(
      Boolean(forced),
      Boolean(hasEntries),
      Boolean(schemaOk),
      Boolean(exeKnown),
      Boolean(exeMatches),
      Boolean(mtimeKnown),
      Boolean(mtimeMatches),
      Boolean(authKnown),
      Boolean(authMatches),
      nat(now),
      nat(fetchedAt),
      nat(ttl),
    ),
    CACHE_ACTIONS,
    "policy.decideModelCacheAction",
  );
}

export function decideModelRefreshSource(
  gateAllowed: boolean,
  forced: boolean,
  allowNetwork: boolean,
  aborted: boolean,
  diskAction: CacheActionTag,
  probedOk: boolean,
  probedMetaMatches: boolean,
  probedAt: number,
  diskAt: number,
): ModelRefreshSourceTag {
  return assertTag(
    policyKernel.decide_model_refresh_source(
      Boolean(gateAllowed),
      Boolean(forced),
      Boolean(allowNetwork),
      Boolean(aborted),
      toCacheAction(diskAction),
      Boolean(probedOk),
      Boolean(probedMetaMatches),
      nat(probedAt),
      nat(diskAt),
    ),
    MODEL_REFRESH_SOURCES,
    "policy.decideModelRefreshSource",
  );
}

export function decideExecutable(envSlot: ExeSlotTag, settingSlot: ExeSlotTag): ExeDecisionTag {
  return assertTag(
    policyKernel.decide_executable(toExeSlot(envSlot), toExeSlot(settingSlot)),
    EXE_DECISIONS,
    "policy.decideExecutable",
  );
}

export function shouldResumeConversation(
  mode: ResumeSettingTag,
  hasConversation: boolean,
): boolean {
  return assertBool(
    policyKernel.should_resume_conversation(toResumeSetting(mode), Boolean(hasConversation)),
    "policy.shouldResumeConversation",
  );
}
