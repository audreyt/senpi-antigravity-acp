/**
 * `agy` executable resolution delegating explicit-path precedence and fail-closed
 * behavior strictly to Bend-verified `decideExecutable` (`src/core/policy.ts`).
 * Fixes S3: invalid explicit env/setting paths fail closed instead of falling back to PATH.
 */
import { accessSync, constants, existsSync } from "node:fs";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";
import { ENV_EXECUTABLE } from "./constants.ts";
import { decideExecutable, type ExeSlotTag } from "./core/policy.ts";

const INSTALLATION_GUIDE = "https://antigravity.google/docs/cli/installation";

export class AgyNotInstalledError extends Error {
  constructor(tried: readonly string[] = []) {
    super(
      `Antigravity CLI (agy) is not installed. Install it from ${INSTALLATION_GUIDE}.` +
        (tried.length > 0 ? ` Tried: ${tried.join(", ")}` : ""),
    );
    this.name = "AgyNotInstalledError";
  }
}

export type AgyExecutableDeps = {
  env: Record<string, string | undefined>;
  homedir: string;
  platform?: NodeJS.Platform;
  pathExists(path: string): boolean;
  isExecutable(path: string): boolean;
};

export function defaultAgyExecutableDeps(): AgyExecutableDeps {
  return {
    env: process.env,
    homedir: homedir(),
    platform: process.platform,
    pathExists: existsSync,
    isExecutable: (path) => {
      try {
        accessSync(path, constants.X_OK);
        return true;
      } catch {
        return false;
      }
    },
  };
}

function probeSlot(
  candidate: string | undefined,
  deps: AgyExecutableDeps,
  tried: string[],
): ExeSlotTag {
  if (!candidate) return "ExeMissing";
  if (!tried.includes(candidate)) tried.push(candidate);
  try {
    return deps.pathExists(candidate) && deps.isExecutable(candidate)
      ? "ExePresent"
      : "ExeNotExecutable";
  } catch {
    return "ExeNotExecutable";
  }
}

export function resolveAgyExecutable(
  settings: { executablePath?: string },
  deps: AgyExecutableDeps = defaultAgyExecutableDeps(),
): string {
  const tried: string[] = [];
  const envPath = deps.env[ENV_EXECUTABLE];
  const settingPath = settings.executablePath;
  const decision = decideExecutable(
    probeSlot(envPath, deps, tried),
    probeSlot(settingPath, deps, tried),
  );

  if (decision === "ExeUseEnv" && envPath) {
    return envPath;
  }
  if (decision === "ExeUseSetting" && settingPath) {
    return settingPath;
  }
  if (decision === "ExeFailClosed") {
    throw new AgyNotInstalledError(tried);
  }

  const platform = deps.platform ?? process.platform;
  const executableNames = platform === "win32" ? ["agy", "agy.exe"] : ["agy"];
  for (const directory of (deps.env.PATH ?? "").split(delimiter)) {
    if (!directory) continue;
    for (const name of executableNames) {
      const candidate = join(directory, name);
      if (probeSlot(candidate, deps, tried) === "ExePresent") {
        return candidate;
      }
    }
  }

  const fallbacks = [
    join(deps.homedir, ".local", "bin", "agy"),
    join(deps.homedir, ".local", "share", "mise", "shims", "agy"),
  ];
  for (const candidate of fallbacks) {
    if (probeSlot(candidate, deps, tried) === "ExePresent") {
      return candidate;
    }
  }
  throw new AgyNotInstalledError(tried);
}
