// not Bend: Senpi settings file IO and type re-export.
/**
 * Strictly global `<agentDir>` provider settings backed by LemmaScript-verified
 * `src/settings-marshal.ts` and Bend-verified `src/core/policy.ts`.
 * Untrusted project directories can never enable the provider or override `executablePath` (senpi#6362).
 */
import {
  ENV_AUTH_METHOD,
  ENV_ENABLED,
  ENV_EXECUTABLE,
  ENV_RESUME,
  SETTINGS_KEY,
} from "./constants.ts";
import {
  type AuthKindTag,
  type AuthSettingInput,
  decideProviderGate,
  effectiveAuthKind,
  type EnvBoolParseTag,
  type GateVerdictResult,
  mergeAuthSetting,
  mergeEnvEnabled,
  type ProviderOpTag,
  type ResumeSettingTag,
  shouldResumeConversation,
  type TriFlagTag,
} from "./core/policy.ts";
import { readGlobalSettingsRecord } from "./jsonc.ts";
import {
  parseAuthMethodRaw,
  parseEnvBoolRaw,
  parseResumeModeRaw,
  type RawAuthMethod,
  type RawEnvBool,
} from "./settings-marshal.ts";

export { readGlobalSettingsRecord } from "./jsonc.ts";

export type AntigravityResumeMode = "auto" | "off";
import type { AntigravityAuthMethod } from "./environment.ts";
export type { AntigravityAuthMethod };
export const DEFAULT_ANTIGRAVITY_AUTH_METHOD: AntigravityAuthMethod = "gemini-api-key";

export interface AntigravityAcpSettings {
  readonly enabled?: boolean;
  readonly executablePath?: string;
  readonly resumeMode?: AntigravityResumeMode;
  readonly authMethod?: AntigravityAuthMethod;
  readonly invalidAuthMethod?: string;
  readonly invalidEnabledEnv?: string;
}

type Environment = Readonly<Record<string, string | undefined>>;

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function parseNonEmptyString(value: unknown): string | undefined {
  return typeof value === "string" && value.length > 0 ? value : undefined;
}

function parseBoolean(value: unknown): boolean | undefined {
  return typeof value === "boolean" ? value : undefined;
}

function rawEnvBoolToTag(parsed: RawEnvBool): EnvBoolParseTag {
  if (parsed === "absent") return "EnvAbsent";
  if (parsed === "true") return "EnvTrue";
  if (parsed === "false") return "EnvFalse";
  return "EnvGarbage";
}

function boolToTriFlag(value: boolean | undefined): TriFlagTag {
  if (value === true) return "FlagOn";
  if (value === false) return "FlagOff";
  return "FlagUnset";
}

function rawAuthToPolicy(parsed: RawAuthMethod): AuthSettingInput {
  if (parsed === "unset") return { kind: "AuthUnset" };
  if (parsed === "gemini-api-key") return { kind: "AuthValid", auth: "GeminiKey" };
  if (parsed === "agent-platform") return { kind: "AuthValid", auth: "AgentPlatform" };
  if (parsed === "oauth-personal") return { kind: "AuthValid", auth: "OauthPersonal" };
  if (parsed === "oauth-business") return { kind: "AuthValid", auth: "OauthBusiness" };
  return { kind: "AuthInvalid" };
}

export function authKindTagToMethod(tag: AuthKindTag): AntigravityAuthMethod {
  if (tag === "AgentPlatform") return "agent-platform";
  if (tag === "OauthPersonal") return "oauth-personal";
  if (tag === "OauthBusiness") return "oauth-business";
  return "gemini-api-key";
}

export function authSettingFromSettings(settings: AntigravityAcpSettings): AuthSettingInput {
  if (settings.invalidAuthMethod !== undefined) return { kind: "AuthInvalid" };
  if (settings.authMethod === "gemini-api-key") return { kind: "AuthValid", auth: "GeminiKey" };
  if (settings.authMethod === "agent-platform") return { kind: "AuthValid", auth: "AgentPlatform" };
  if (settings.authMethod === "oauth-personal") return { kind: "AuthValid", auth: "OauthPersonal" };
  if (settings.authMethod === "oauth-business") return { kind: "AuthValid", auth: "OauthBusiness" };
  return { kind: "AuthUnset" };
}

export function effectiveAuthMethod(settings: AntigravityAcpSettings): AntigravityAuthMethod {
  return authKindTagToMethod(effectiveAuthKind(authSettingFromSettings(settings)));
}

export function evaluateProviderGate(
  op: ProviderOpTag,
  settings: AntigravityAcpSettings,
  hasSentinel: boolean,
): GateVerdictResult {
  const globalFlag = settings.invalidEnabledEnv !== undefined ? "FlagUnset" : boolToTriFlag(settings.enabled);
  const envFlag: EnvBoolParseTag = settings.invalidEnabledEnv !== undefined ? "EnvGarbage" : "EnvAbsent";
  return decideProviderGate(op, authSettingFromSettings(settings), globalFlag, envFlag, hasSentinel);
}

export function shouldResumeAgyConversation(
  settings: AntigravityAcpSettings,
  hasConversation: boolean,
): boolean {
  const mode: ResumeSettingTag = settings.resumeMode === "off" ? "ResumeOff" : "ResumeAuto";
  return shouldResumeConversation(mode, hasConversation);
}

function parseAuthField(value: unknown): Pick<AntigravityAcpSettings, "authMethod" | "invalidAuthMethod"> {
  if (value === undefined) return {};
  if (typeof value !== "string") {
    return { invalidAuthMethod: JSON.stringify(value) };
  }
  const parsed = parseAuthMethodRaw(value);
  if (
    parsed === "gemini-api-key" ||
    parsed === "agent-platform" ||
    parsed === "oauth-personal" ||
    parsed === "oauth-business"
  ) {
    return { authMethod: parsed };
  }
  return { invalidAuthMethod: value };
}

export function parseAntigravityAcpSettings(value: unknown): AntigravityAcpSettings {
  if (!isRecord(value)) return {};
  const enabled = parseBoolean(value.enabled);
  const executablePath = parseNonEmptyString(value.executablePath);
  const resumeRaw = typeof value.resumeMode === "string" ? parseResumeModeRaw(value.resumeMode) : "unset";
  const resumeMode: AntigravityResumeMode | undefined = resumeRaw === "unset" ? undefined : resumeRaw;
  const auth = parseAuthField(value.authMethod);
  return {
    ...(enabled !== undefined ? { enabled } : {}),
    ...(executablePath !== undefined ? { executablePath } : {}),
    ...(resumeMode !== undefined ? { resumeMode } : {}),
    ...auth,
  };
}

export function loadAntigravityAcpSettingsFromDisk(
  _cwd: string,
  agentDir: string,
  environment: Environment = process.env,
): AntigravityAcpSettings {
  const globalRecord = readGlobalSettingsRecord(agentDir);
  const globalSettings =
    globalRecord !== undefined ? parseAntigravityAcpSettings(globalRecord[SETTINGS_KEY]) : {};

  const envEnabledRaw = environment[ENV_ENABLED];
  const envEnabledParsed = parseEnvBoolRaw(envEnabledRaw);
  const mergedEnabledTag = mergeEnvEnabled(
    boolToTriFlag(globalSettings.enabled),
    rawEnvBoolToTag(envEnabledParsed),
  );
  const enabled =
    mergedEnabledTag === "FlagOn" ? true : mergedEnabledTag === "FlagOff" ? false : undefined;
  const invalidEnabledEnv = envEnabledParsed === "garbage" ? (envEnabledRaw ?? "") : undefined;

  const envExec = parseNonEmptyString(environment[ENV_EXECUTABLE]);
  const envResumeRaw = parseResumeModeRaw(environment[ENV_RESUME]);
  const resumeMode: AntigravityResumeMode | undefined =
    envResumeRaw === "unset" ? globalSettings.resumeMode : envResumeRaw;

  const envAuthRaw = environment[ENV_AUTH_METHOD];
  const envAuthParsed = parseAuthMethodRaw(envAuthRaw);
  const mergedAuth = mergeAuthSetting(
    authSettingFromSettings(globalSettings),
    rawAuthToPolicy(envAuthParsed),
  );
  const authFields: Pick<AntigravityAcpSettings, "authMethod" | "invalidAuthMethod"> =
    mergedAuth.kind === "AuthValid"
      ? { authMethod: authKindTagToMethod(mergedAuth.auth) }
      : mergedAuth.kind === "AuthInvalid"
        ? {
            invalidAuthMethod:
              envAuthParsed === "invalid"
                ? (envAuthRaw ?? "")
                : (globalSettings.invalidAuthMethod ?? ""),
          }
        : {};

  const executablePath = envExec ?? globalSettings.executablePath;
  return {
    ...(enabled !== undefined ? { enabled } : {}),
    ...(executablePath !== undefined ? { executablePath } : {}),
    ...(resumeMode !== undefined ? { resumeMode } : {}),
    ...authFields,
    ...(invalidEnabledEnv !== undefined ? { invalidEnabledEnv } : {}),
  };
}
