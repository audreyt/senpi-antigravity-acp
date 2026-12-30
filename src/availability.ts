/**
 * Probe and availability caching backed by Bend-verified `decideCacheAction` and
 * `decideProviderGate` (`src/core/policy.ts`) + `parseModelLineStrict` (`src/models-marshal.ts`).
 * Fixes A1 (metadata invalidation incl. `hasCreds`), A2 (clock-skew via kernel),
 * streaming UTF-8 decoding, and decoupled caller `AbortSignal`s.
 */
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { readFileSync, statSync } from "node:fs";
import { mkdir, rename, rm, writeFile } from "node:fs/promises";
import { dirname } from "node:path";
import {
  AVAILABILITY_CACHE_TTL_MS,
  DEFAULT_PROBE_TIMEOUT_MS,
  MAX_PROBE_STDOUT_BYTES,
  NEGATIVE_STATUS_TTL_MS,
  POSITIVE_STATUS_TTL_MS,
} from "./constants.ts";
import { decideCacheAction, decideProviderGate } from "./core/policy.ts";
import { agyChildEnvironment } from "./environment.ts";
import { resolveAgyExecutable } from "./executable.ts";
import { parseModelLineStrict } from "./models-marshal.ts";
import { classifyEnvValueState } from "./settings-marshal.ts";
import {
  type AntigravityAcpSettings,
  type AntigravityAuthMethod,
  authKindTagToMethod,
  authSettingFromSettings,
} from "./settings.ts";

export { AVAILABILITY_CACHE_TTL_MS };

const ANSI_ESCAPE_SEQUENCE = /\u001B(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~])/g;

export type AgyModelEntry = { id: string; label: string };

type CachedAvailabilityEntry = {
  readonly schemaVersion: 1;
  readonly executable: string;
  readonly executableMtimeMs: number;
  readonly authMethod: AntigravityAuthMethod;
  readonly hasCreds: boolean;
  readonly ok: true;
  readonly checkedAt: number;
};

export type AgyProbeResult = { ok: boolean; stdout: string };

export type ProbeChild = {
  stdout: { on(event: "data", listener: (chunk: Uint8Array | string) => void): unknown };
  once(event: "error", listener: (error: Error) => void): unknown;
  once(event: "close", listener: (code: number | null) => void): unknown;
  kill(signal: "SIGKILL"): unknown;
};

export type AgyAuthStatusReader = (
  signal?: AbortSignal,
  options?: { force?: boolean },
) => Promise<boolean>;

export type ProbedModelCatalog = {
  readonly entries: readonly AgyModelEntry[];
  readonly executable: string;
  readonly executableMtimeMs: number | undefined;
  readonly authMethod: AntigravityAuthMethod | undefined;
  readonly fetchedAt: number;
};

export interface AvailabilityProbeCache {
  readonly acpSupportedByExecutable: Map<string, boolean>;
  mostRecentModels: readonly AgyModelEntry[] | undefined;
  mostRecentCatalog: ProbedModelCatalog | undefined;
}

export function createAvailabilityProbeCache(): AvailabilityProbeCache {
  return {
    acpSupportedByExecutable: new Map<string, boolean>(),
    mostRecentModels: undefined,
    mostRecentCatalog: undefined,
  };
}

const defaultProbeCache = createAvailabilityProbeCache();

export function resetAvailabilityCachesForTests(): void {
  defaultProbeCache.acpSupportedByExecutable.clear();
  defaultProbeCache.mostRecentModels = undefined;
  defaultProbeCache.mostRecentCatalog = undefined;
}

export function parseProbedModelEntries(stdout: string): AgyModelEntry[] {
  const entries: AgyModelEntry[] = [];
  const seen = new Set<string>();
  for (const line of stdout.replace(ANSI_ESCAPE_SEQUENCE, "").split(/\r?\n|\r/)) {
    const parsed = parseModelLineStrict(line.trim());
    if (parsed.tag !== "entry" || seen.has(parsed.id)) continue;
    seen.add(parsed.id);
    entries.push({ id: parsed.id, label: parsed.label });
  }
  return entries;
}

export function createAgyAuthStatusReader(
  probe: (options?: { force?: boolean; signal?: AbortSignal }) => Promise<boolean>,
  now: () => number = Date.now,
): AgyAuthStatusReader {
  let cached: { at: number; value: boolean } | undefined;
  let inFlight: { promise: Promise<boolean>; controller: AbortController; waiters: number } | undefined;

  const startProbe = (force: boolean) => {
    const controller = new AbortController();
    const flight = {
      promise: Promise.resolve(false),
      controller,
      waiters: 0,
    };
    const status = probe({ force, signal: controller.signal }).then((value) => {
      if (!controller.signal.aborted) {
        cached = { at: now(), value };
      }
      return value;
    });
    flight.promise = status;
    inFlight = flight;
    const clear = () => {
      if (inFlight === flight) inFlight = undefined;
    };
    void status.then(clear, clear);
    return flight;
  };

  return (signal, options) => {
    if (signal?.aborted) return Promise.reject(signal.reason);

    const currentTime = now();
    const ttl = cached?.value ? POSITIVE_STATUS_TTL_MS : NEGATIVE_STATUS_TTL_MS;
    const action = decideCacheAction(
      options?.force === true,
      cached !== undefined,
      true,
      currentTime,
      cached?.at ?? 0,
      ttl,
    );
    if (action === "UseCached" && cached !== undefined) {
      return Promise.resolve(cached.value);
    }

    const flight =
      options?.force === true ? startProbe(true) : (inFlight ?? startProbe(false));
    flight.waiters += 1;
    return awaitWithDecoupledAbort(flight, signal);
  };
}

function awaitWithDecoupledAbort(
  flight: { promise: Promise<boolean>; controller: AbortController; waiters: number },
  signal: AbortSignal | undefined,
): Promise<boolean> {
  if (signal === undefined) {
    return flight.promise.finally(() => {
      flight.waiters = Math.max(0, flight.waiters - 1);
    });
  }
  if (signal.aborted) {
    flight.waiters = Math.max(0, flight.waiters - 1);
    if (flight.waiters === 0) flight.controller.abort(signal.reason);
    return Promise.reject(signal.reason);
  }
  const listenerAbort = new AbortController();
  let callerSettled = false;
  const aborted = new Promise<never>((_resolve, reject) => {
    signal.addEventListener(
      "abort",
      () => {
        if (callerSettled) return;
        callerSettled = true;
        flight.waiters = Math.max(0, flight.waiters - 1);
        if (flight.waiters === 0) flight.controller.abort(signal.reason);
        reject(signal.reason);
      },
      { once: true, signal: listenerAbort.signal },
    );
  });
  return Promise.race([
    flight.promise.finally(() => {
      if (!callerSettled) {
        callerSettled = true;
        flight.waiters = Math.max(0, flight.waiters - 1);
      }
    }),
    aborted,
  ]).finally(() => listenerAbort.abort());
}

export type ProbeAgyModelsOptions = {
  executable: string;
  executableMtimeMs?: number;
  authMethod?: AntigravityAuthMethod;
  env: Record<string, string>;
  timeoutMs?: number;
  force?: boolean;
  signal?: AbortSignal;
  cache?: AvailabilityProbeCache;
  now?: () => number;
  parseModels?: (stdout: string) => AgyModelEntry[];
  onModels?: (entries: readonly AgyModelEntry[]) => void;
  spawnProbe?: (command: string, args: readonly string[], env: Record<string, string>) => ProbeChild;
};

function runSimpleProbe(
  executable: string,
  args: readonly string[],
  env: Record<string, string>,
  timeoutMs: number,
  spawnProbe?: ProbeAgyModelsOptions["spawnProbe"],
  signal?: AbortSignal,
): Promise<{ code: number | null; stdout: string }> {
  if (signal?.aborted) return Promise.resolve({ code: null, stdout: "" });
  const doSpawn =
    spawnProbe ??
    ((command, commandArgs, childEnv) =>
      spawn(command, [...commandArgs], {
        stdio: ["ignore", "pipe", "ignore"],
        windowsHide: true,
        env: childEnv,
      }) as ProbeChild);
  let child: ProbeChild;
  try {
    child = doSpawn(executable, args, env);
  } catch {
    return Promise.resolve({ code: null, stdout: "" });
  }

  return new Promise((resolve) => {
    let settled = false;
    let stdout = "";
    let stdoutBytes = 0;
    const decoder = new TextDecoder();
    const onAbort = () => {
      try {
        child.kill("SIGKILL");
      } catch {
        // Process already exited.
      } finally {
        finish(null);
      }
    };
    const finish = (code: number | null) => {
      if (settled) return;
      settled = true;
      clearTimeout(deadline);
      signal?.removeEventListener("abort", onAbort);
      const tail = decoder.decode();
      if (tail && stdoutBytes < MAX_PROBE_STDOUT_BYTES) {
        stdout += tail;
      }
      resolve({ code, stdout });
    };
    const deadline = setTimeout(() => {
      try {
        child.kill("SIGKILL");
      } catch {
        // Process already exited.
      } finally {
        finish(null);
      }
    }, timeoutMs);
    deadline.unref?.();
    signal?.addEventListener("abort", onAbort, { once: true });
    child.stdout.on("data", (chunk) => {
      if (stdoutBytes >= MAX_PROBE_STDOUT_BYTES) return;
      const bytes = typeof chunk === "string" ? Buffer.from(chunk, "utf8") : Buffer.from(chunk);
      const remaining = MAX_PROBE_STDOUT_BYTES - stdoutBytes;
      const kept = bytes.subarray(0, remaining);
      stdout += decoder.decode(kept, { stream: true });
      stdoutBytes += kept.length;
    });
    child.once("error", () => finish(null));
    child.once("close", (code) => finish(code));
  });
}

export async function probeAgyAcpSupport(options: ProbeAgyModelsOptions): Promise<boolean> {
  const cache = options.cache ?? defaultProbeCache;
  const cached = cache.acpSupportedByExecutable.get(options.executable);
  if (cached !== undefined && options.spawnProbe === undefined && options.force !== true) {
    return cached;
  }
  const timeoutMs = options.timeoutMs ?? DEFAULT_PROBE_TIMEOUT_MS;
  const res = await runSimpleProbe(
    options.executable,
    ["acp", "--help"],
    options.env,
    timeoutMs,
    options.spawnProbe,
    options.signal,
  );
  const ok = res.code === 0;
  if (options.spawnProbe === undefined && !options.signal?.aborted) {
    cache.acpSupportedByExecutable.set(options.executable, ok);
  }
  return ok;
}

export async function probeAgyModels(options: ProbeAgyModelsOptions): Promise<AgyProbeResult> {
  const cache = options.cache ?? defaultProbeCache;
  const parse = options.parseModels ?? parseProbedModelEntries;
  const timeoutMs = options.timeoutMs ?? DEFAULT_PROBE_TIMEOUT_MS;
  const res = await runSimpleProbe(
    options.executable,
    ["models"],
    options.env,
    timeoutMs,
    options.spawnProbe,
    options.signal,
  );
  const parsed = res.code === 0 ? parse(res.stdout) : [];
  if (res.code === 0 && parsed.length > 0 && options.spawnProbe === undefined) {
    const fetchedAt = (options.now ?? Date.now)();
    const executableMtimeMs = options.executableMtimeMs ?? statExecutableMtimeMs(options.executable);
    cache.mostRecentModels = parsed;
    cache.mostRecentCatalog = {
      entries: parsed,
      executable: options.executable,
      executableMtimeMs,
      authMethod: options.authMethod,
      fetchedAt,
    };
    options.onModels?.(parsed);
  }
  return {
    ok: res.code === 0 && parsed.length > 0,
    stdout: res.stdout,
  };
}

export type ProbeAgyAuthStatusOptions = {
  settings?: AntigravityAcpSettings;
  timeoutMs?: number;
  env?: Record<string, string>;
  parentEnv?: Record<string, string | undefined>;
  resolveExecutable?: (settings: { executablePath?: string }) => string;
  spawnProbe?: ProbeAgyModelsOptions["spawnProbe"];
  cachePath?: string;
  cache?: AvailabilityProbeCache;
  force?: boolean;
  signal?: AbortSignal;
  now?: () => number;
  onModels?: (
    entries: readonly AgyModelEntry[],
    info: {
      readonly executable: string;
      readonly executableMtimeMs: number | undefined;
      readonly authMethod: AntigravityAuthMethod;
      readonly fetchedAt: number;
    },
  ) => void | Promise<void>;
};

export function statExecutableMtimeMs(path: string): number | undefined {
  try {
    const mtime = statSync(path).mtimeMs;
    return typeof mtime === "number" && Number.isFinite(mtime) ? mtime : undefined;
  } catch {
    return undefined;
  }
}

function isSupportedAuthMethod(value: unknown): value is AntigravityAuthMethod {
  return (
    value === "gemini-api-key" ||
    value === "agent-platform" ||
    value === "oauth-personal" ||
    value === "oauth-business"
  );
}

function isOauthAuthMethod(authMethod: AntigravityAuthMethod): boolean {
  return authMethod === "oauth-personal" || authMethod === "oauth-business";
}

function readAvailabilityCacheEntry(cachePath: string): CachedAvailabilityEntry | undefined {
  try {
    const parsed: unknown = JSON.parse(readFileSync(cachePath, "utf8"));
    if (typeof parsed !== "object" || parsed === null) return undefined;
    const rec = parsed as Record<string, unknown>;
    if (
      rec.schemaVersion !== 1 ||
      rec.ok !== true ||
      typeof rec.executable !== "string" ||
      typeof rec.executableMtimeMs !== "number" ||
      !Number.isFinite(rec.executableMtimeMs) ||
      !isSupportedAuthMethod(rec.authMethod) ||
      typeof rec.hasCreds !== "boolean" ||
      typeof rec.checkedAt !== "number" ||
      !Number.isFinite(rec.checkedAt)
    ) {
      return undefined;
    }
    return {
      schemaVersion: 1,
      executable: rec.executable,
      executableMtimeMs: rec.executableMtimeMs,
      authMethod: rec.authMethod,
      hasCreds: rec.hasCreds,
      ok: true,
      checkedAt: rec.checkedAt,
    };
  } catch {
    return undefined;
  }
}

async function writeAvailabilityCache(
  cachePath: string,
  entry: CachedAvailabilityEntry,
): Promise<void> {
  const tmpPath = `${cachePath}.${process.pid}.${randomUUID()}.tmp`;
  try {
    await mkdir(dirname(cachePath), { recursive: true });
    await writeFile(tmpPath, JSON.stringify(entry), "utf8");
    await rename(tmpPath, cachePath);
  } catch {
    await rm(tmpPath, { force: true }).catch(() => {});
    // Cache persistence is best-effort; never fail availability checks on read-only paths.
  }
}

function hasEnvAuth(
  authMethod: AntigravityAuthMethod,
  parentEnv: Record<string, string | undefined>,
): boolean {
  if (authMethod === "gemini-api-key") {
    return classifyEnvValueState(parentEnv.GEMINI_API_KEY) === "non_empty";
  }
  if (authMethod === "agent-platform") {
    return classifyEnvValueState(parentEnv.GOOGLE_CLOUD_PROJECT) === "non_empty";
  }
  // OAuth methods rely on agy's own local signed-in session (verified via `agy models` below).
  return true;
}

export async function probeAgyAuthStatus(options: ProbeAgyAuthStatusOptions = {}): Promise<boolean> {
  const settings = options.settings ?? {};
  const enabledFlag =
    settings.invalidEnabledEnv !== undefined
      ? "FlagUnset"
      : settings.enabled === false
        ? "FlagOff"
        : settings.enabled === true
          ? "FlagOn"
          : "FlagUnset";
  const hasSentinel = settings.enabled === undefined;
  const gate = decideProviderGate(
    "OpAvailability",
    authSettingFromSettings(settings),
    enabledFlag,
    settings.invalidEnabledEnv !== undefined ? "EnvGarbage" : "EnvAbsent",
    hasSentinel,
  );
  if (!gate.allowed) return false;

  let executable: string;
  try {
    executable = (options.resolveExecutable ?? resolveAgyExecutable)(settings);
  } catch {
    return false;
  }

  const parentEnv = options.parentEnv ?? process.env;
  const authMethod: AntigravityAuthMethod = authKindTagToMethod(gate.auth);
  const hasCreds = hasEnvAuth(authMethod, parentEnv);
  if (!hasCreds) return false;

  const now = (options.now ?? Date.now)();
  const cachePath = options.spawnProbe === undefined ? options.cachePath : undefined;
  const mtimeMs = options.spawnProbe === undefined ? statExecutableMtimeMs(executable) : undefined;
  if (cachePath !== undefined && mtimeMs !== undefined) {
    const cached = readAvailabilityCacheEntry(cachePath);
    const metaMatches =
      cached !== undefined &&
      cached.executable === executable &&
      cached.executableMtimeMs === mtimeMs &&
      cached.authMethod === authMethod &&
      cached.hasCreds === hasCreds;
    const action = decideCacheAction(
      options.force === true,
      cached !== undefined && cached.ok === true,
      metaMatches,
      now,
      cached?.checkedAt ?? 0,
      AVAILABILITY_CACHE_TTL_MS,
    );
    if (action === "UseCached") return true;
  }

  const childEnv = options.env ?? agyChildEnvironment(parentEnv, { authMethod });
  const acpOk = await probeAgyAcpSupport({
    executable,
    env: childEnv,
    timeoutMs: options.timeoutMs,
    force: options.force === true || cachePath !== undefined,
    signal: options.signal,
    cache: options.cache,
    spawnProbe: options.spawnProbe,
  });
  if (!acpOk) return false;

  if (isOauthAuthMethod(authMethod)) {
    // Fail closed when signed out without reading or extracting agy credentials.
    let probedEntries: readonly AgyModelEntry[] | undefined;
    const modelsProbe = await probeAgyModels({
      executable,
      executableMtimeMs: mtimeMs,
      authMethod,
      env: childEnv,
      timeoutMs: options.timeoutMs,
      force: options.force === true || cachePath !== undefined,
      signal: options.signal,
      cache: options.cache,
      now: options.now,
      onModels: (entries) => {
        probedEntries = entries;
      },
      spawnProbe: options.spawnProbe,
    });
    if (!modelsProbe.ok) return false;
    if (probedEntries !== undefined && probedEntries.length > 0 && options.onModels !== undefined) {
      await Promise.resolve(
        options.onModels(probedEntries, {
          executable,
          executableMtimeMs: mtimeMs,
          authMethod,
          fetchedAt: now,
        }),
      ).catch(() => {
        // Best-effort catalog persistence; never fail availability checks.
      });
    }
  }

  if (cachePath !== undefined && mtimeMs !== undefined) {
    await writeAvailabilityCache(cachePath, {
      schemaVersion: 1,
      executable,
      executableMtimeMs: mtimeMs,
      authMethod,
      hasCreds,
      ok: true,
      checkedAt: now,
    });
  }

  return true;
}

export function lastProbedModels(
  cache: AvailabilityProbeCache = defaultProbeCache,
): readonly AgyModelEntry[] | undefined {
  return cache.mostRecentModels;
}

export function lastProbedModelCatalog(
  cache: AvailabilityProbeCache = defaultProbeCache,
): ProbedModelCatalog | undefined {
  return cache.mostRecentCatalog;
}

export const readAgyAuthStatus = createAgyAuthStatusReader((options) =>
  probeAgyAuthStatus({ signal: options?.signal, force: options?.force }),
);
