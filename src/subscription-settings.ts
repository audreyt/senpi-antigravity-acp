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
  try {
    const raw = readGlobalSettingsRecord(agentDir);
    if (raw !== undefined) {
      const root = raw[SETTINGS_KEY];
      if (isRecord(root)) {
        const sub = root.subscription;
        if (isRecord(sub) && typeof sub.enabled === "boolean") {
          fileEnabled = sub.enabled;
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
  return {};
}
