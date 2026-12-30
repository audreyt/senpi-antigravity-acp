// not Bend: host process and wire IO for the shared ACP runtime.
/**
 * Child environment allowlisting and isolation backed by LemmaScript-verified
 * `src/settings-marshal.ts` and Bend-verified `src/core/env.ts`.
 * Fixes E1 (empty auth vars dropped) and E3 (empty XDG_RUNTIME_DIR uses Linux fallback).
 */
import { existsSync } from "node:fs";
import { ENV_DISABLE_AUTO_UPDATE, LOOPBACK_HOSTS } from "../constants.ts";
import {
  type EnvLaneTag,
  type EnvVarClassTag,
  filterEnvVar,
  type HostOsTag,
  loopbackAppendCount,
  resolveLinuxDbus,
  resolveLinuxRuntimeDir,
  type ValStateTag,
} from "../core/env.ts";
import {
  classifyEnvValueState,
  classifyEnvVarName,
  type EnvValueState,
  type EnvVarClass,
} from "../settings-marshal.ts";
export type AntigravityAuthMethod = "gemini-api-key" | "agent-platform" | "oauth-personal" | "oauth-business";

export type AgyEnvironmentOptions = {
  readonly authMethod?: AntigravityAuthMethod;
  readonly platform?: NodeJS.Platform;
  readonly uid?: number;
  readonly pathExists?: (path: string) => boolean;
};

function toEnvLane(authMethod: AntigravityAuthMethod | undefined): EnvLaneTag {
  if (authMethod === "gemini-api-key") return "LaneGeminiKey";
  if (authMethod === "agent-platform") return "LaneAgentPlatform";
  if (authMethod === "oauth-personal" || authMethod === "oauth-business") return "LaneOauth";
  return "LaneSub";
}

function toEnvVarClassTag(cls: EnvVarClass): EnvVarClassTag {
  if (cls === "allowlisted") return "VarAllowlisted";
  if (cls === "ca_cert") return "VarCaCert";
  if (cls === "gemini_key") return "VarGeminiKey";
  if (cls === "gcp_platform") return "VarGcpPlatform";
  return "VarForbidden";
}

function toValStateTag(state: EnvValueState): ValStateTag {
  if (state === "absent") return "ValAbsent";
  if (state === "empty") return "ValEmpty";
  return "ValNonEmpty";
}

function toHostOsTag(platform: NodeJS.Platform): HostOsTag {
  if (platform === "linux") return "OsLinux";
  if (platform === "win32") return "OsWin32";
  return "OsDarwin";
}

function mergeNoProxy(upper: string | undefined, lower: string | undefined): string {
  const seen = new Set<string>();
  const merged: string[] = [];
  for (const raw of [upper, lower]) {
    if (!raw) continue;
    for (const part of raw.split(",")) {
      const trimmed = part.trim();
      if (!trimmed || seen.has(trimmed)) continue;
      seen.add(trimmed);
      merged.push(trimmed);
    }
  }
  const hasLocalhost = seen.has("localhost");
  const hasIpv4 = seen.has("127.0.0.1");
  const hasIpv6 = seen.has("::1");
  const expectedAppends = loopbackAppendCount(hasLocalhost, hasIpv4, hasIpv6);
  let appended = 0;
  for (const host of LOOPBACK_HOSTS) {
    if (!seen.has(host)) {
      seen.add(host);
      merged.push(host);
      appended += 1;
    }
  }
  if (appended !== expectedAppends) {
    throw new Error(`Loopback append count mismatch: expected ${expectedAppends}, got ${appended}`);
  }
  return merged.join(",");
}

export function agyChildEnvironment(
  parent: Record<string, string | undefined> = process.env,
  options: AgyEnvironmentOptions = {},
): Record<string, string> {
  const lane = toEnvLane(options.authMethod);
  const environment: Record<string, string> = {};

  for (const key of Object.keys(parent)) {
    const value = parent[key];
    const keep = filterEnvVar(
      lane,
      toEnvVarClassTag(classifyEnvVarName(key)),
      toValStateTag(classifyEnvValueState(value)),
    );
    if (keep === "KeepVar" && value !== undefined) {
      environment[key] = value;
    }
  }

  const platform = options.platform ?? process.platform;
  const hostOs = toHostOsTag(platform);
  const uid = options.uid ?? process.getuid?.();
  const hasUid = uid !== undefined;
  const pathExists = options.pathExists ?? existsSync;

  const runtimeState = toValStateTag(classifyEnvValueState(environment.XDG_RUNTIME_DIR));
  const fallbackRuntimeDir = hasUid ? `/run/user/${uid}` : "";
  const runUserExists = hasUid && runtimeState !== "ValNonEmpty" && pathExists(fallbackRuntimeDir);
  const runtimeAction = resolveLinuxRuntimeDir(hostOs, runtimeState, hasUid, runUserExists);
  if (runtimeAction === "UseRunUserUid") {
    environment.XDG_RUNTIME_DIR = fallbackRuntimeDir;
  } else if (runtimeAction === "LeaveRuntimeDirUnset") {
    delete environment.XDG_RUNTIME_DIR;
  }

  const dbusState = toValStateTag(classifyEnvValueState(environment.DBUS_SESSION_BUS_ADDRESS));
  const effectiveRuntimeDir = environment.XDG_RUNTIME_DIR ?? fallbackRuntimeDir;
  const busPath = effectiveRuntimeDir ? `${effectiveRuntimeDir}/bus` : "";
  const busExists = hasUid && dbusState !== "ValNonEmpty" && busPath.length > 0 && pathExists(busPath);
  const dbusAction = resolveLinuxDbus(hostOs, dbusState, hasUid, busExists);
  if (dbusAction === "UseRunUserBus") {
    environment.DBUS_SESSION_BUS_ADDRESS = `unix:path=${busPath}`;
  } else if (dbusAction === "LeaveDbusUnset") {
    delete environment.DBUS_SESSION_BUS_ADDRESS;
  }

  const noProxy = mergeNoProxy(parent.NO_PROXY, parent.no_proxy);
  environment.NO_PROXY = noProxy;
  environment.no_proxy = noProxy;
  environment[ENV_DISABLE_AUTO_UPDATE] = "1";

  return environment;
}
