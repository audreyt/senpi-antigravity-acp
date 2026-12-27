/**
 * Strictly global `<agentDir>` subscription-delegation opt-in settings.
 * Zero `zod` dependency (uses LemmaScript-verified `src/settings-marshal.ts` and
 * Bend-verified `decideSubscriptionEnabled` from `src/core/policy.ts`).
 * Account delegation stays strictly decoupled from the API provider lane (S1 fail-closed).
 */
import { ENV_SUBSCRIPTION_ENABLED, SETTINGS_KEY } from "./constants.ts";
import {
  decideSubscriptionEnabled,
  type EnvBoolParseTag,
  type TriFlagTag,
} from "./core/policy.ts";
import { readGlobalSettingsRecord } from "./jsonc.ts";
import { parseEnvBoolRaw, type RawEnvBool } from "./settings-marshal.ts";
import { authSettingFromSettings, loadAntigravityAcpSettingsFromDisk } from "./settings.ts";

export interface SubscriptionSettings {
  readonly enabled?: boolean;
  readonly invalidEnabledEnv?: string;
  readonly invalidEnabledSetting?: string;
}

type Environment = Readonly<Record<string, string | undefined>>;

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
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

export function loadSubscriptionSettings(
  agentDir: string,
  environment: Environment = process.env,
): SubscriptionSettings {
  let fileEnabled: boolean | undefined;
  let invalidEnabledSetting: string | undefined;
  try {
    const raw = readGlobalSettingsRecord(agentDir);
    if (raw !== undefined) {
      const root = raw[SETTINGS_KEY];
      if (isRecord(root)) {
        const sub = root.subscription;
        if (isRecord(sub) && typeof sub.enabled === "boolean") {
          fileEnabled = sub.enabled;
        } else if (isRecord(sub) && "enabled" in sub) {
          invalidEnabledSetting = JSON.stringify(sub.enabled);
        }
      }
    }
  } catch {
    // Missing or unreadable global settings cannot opt in.
  }

  const envRaw = environment[ENV_SUBSCRIPTION_ENABLED];
  const envParsed = parseEnvBoolRaw(envRaw);
  const providerSettings = loadAntigravityAcpSettingsFromDisk("", agentDir, environment);
  const allowed = decideSubscriptionEnabled(
    providerSettings.invalidEnabledEnv !== undefined ? "FlagUnset" : boolToTriFlag(providerSettings.enabled),
    providerSettings.invalidEnabledEnv !== undefined ? "EnvGarbage" : "EnvAbsent",
    authSettingFromSettings(providerSettings),
    false,
    boolToTriFlag(fileEnabled),
    rawEnvBoolToTag(envParsed),
  );

  if (envParsed === "garbage") {
    return { enabled: false, invalidEnabledEnv: envRaw ?? "" };
  }
  if (allowed) {
    return { enabled: true };
  }
  if (fileEnabled === false || envParsed === "false") {
    return { enabled: false };
  }
  return invalidEnabledSetting !== undefined ? { invalidEnabledSetting } : {};
}

/** Explains why an attempted opt-in left the delegation tools unregistered; undefined when opt-in is simply unset. */
export function subscriptionOptInWarning(settings: SubscriptionSettings): string | undefined {
  const disabled = "so antigravity_acp_models and antigravity_acp_task are disabled.";
  if (settings.invalidEnabledEnv !== undefined) {
    return `antigravity-acp: ${ENV_SUBSCRIPTION_ENABLED}=${JSON.stringify(settings.invalidEnabledEnv)} is not true/false/1/0, ${disabled}`;
  }
  if (settings.invalidEnabledSetting !== undefined) {
    return `antigravity-acp: ${SETTINGS_KEY}.subscription.enabled must be true or false (got ${settings.invalidEnabledSetting}), ${disabled}`;
  }
  return undefined;
}
