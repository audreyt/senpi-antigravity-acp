/**
 * Antigravity ACP model catalog, tier resolution, and instance-scoped caching backed by
 * LemmaScript-verified `src/models-marshal.ts` and Bend-verified
 * `src/core/controls.ts` + `src/core/policy.ts`.
 *
 * Includes `gemini-helium-{xhigh,high,medium,low}`, `agy 1.6.1` CR-spinner splitting,
 * non-zero static `contextWindow` (avoids `pi-agy-acp` compaction abort), and
 * `cost.unknown: true` gated via `providerCostIsUnknown("CtrlProvider")` (M1).
 */
import { randomUUID } from "node:crypto";
import { readFileSync } from "node:fs";
import { mkdir, readFile, rename, rm, writeFile } from "node:fs/promises";
import { dirname } from "node:path";
import type { ThinkingLevel } from "@earendil-works/pi-ai";
import type { ProviderModelConfig } from "@code-yeongyu/senpi";
import type { AcpAvailableModel, AcpConfigOption } from "./acp-client.ts";
import {
  clampTier,
  type EffortReqTag,
  familyEmitPolicy,
  preferredTier,
  providerCostIsUnknown,
  type TierMaskInput,
  type TierTag,
} from "./core/controls.ts";
import { decideModelCacheAction } from "./core/policy.ts";
import {
  contextWindowForModelId,
  maxTokensForModelId,
  type ModelTier,
  parseModelLineStrict,
  splitModelTierSuffix,
} from "./models-marshal.ts";
import type { AntigravityAuthMethod } from "./settings.ts";

const ANSI_ESCAPE_SEQUENCE = /\u001B(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~])/g;
const LABEL_TIER_SUFFIX = /\s*\((Low|Medium|High|XHigh)\)\s*$/i;
export const MODEL_CACHE_TTL_MS = 24 * 60 * 60 * 1_000;
export const MODEL_CACHE_SCHEMA_VERSION = 2 as const;

export type AgyThinkingTier = ModelTier;
export type AgyModelEntry = { id: string; label: string };
export type ModelCacheMetadata = {
  readonly executable: string;
  readonly executableMtimeMs: number;
  readonly authMethod: AntigravityAuthMethod;
};
export type CachedAgyModelCatalog = {
  readonly entries: AgyModelEntry[];
  readonly fetchedAt: number;
};
export type ReadCachedAgyModelsOptions = {
  readonly expectedMeta?: ModelCacheMetadata;
  readonly ttlMs?: number;
  readonly force?: boolean;
};

export const STATIC_AGY_MODELS: readonly AgyModelEntry[] = [
  { id: "gemini-4-neon-xhigh", label: "Gemini 4 Neon (XHigh)" },
  { id: "gemini-4-neon-high", label: "Gemini 4 Neon (High)" },
  { id: "gemini-4-neon-medium", label: "Gemini 4 Neon (Medium)" },
  { id: "gemini-4-neon-low", label: "Gemini 4 Neon (Low)" },
  { id: "gemini-4-carbon-high", label: "Gemini 4 Carbon (High)" },
  { id: "gemini-4-carbon-medium", label: "Gemini 4 Carbon (Medium)" },
  { id: "gemini-4-carbon-low", label: "Gemini 4 Carbon (Low)" },
  { id: "gemini-helium-xhigh", label: "Gemini Helium (XHigh)" },
  { id: "gemini-helium-high", label: "Gemini Helium (High)" },
  { id: "gemini-helium-medium", label: "Gemini Helium (Medium)" },
  { id: "gemini-helium-low", label: "Gemini Helium (Low)" },
  { id: "gemini-4-argon-high", label: "Gemini 4 Argon (High)" },
  { id: "gemini-4-argon-medium", label: "Gemini 4 Argon (Medium)" },
  { id: "gemini-4-argon-low", label: "Gemini 4 Argon (Low)" },
  { id: "gemini-4-hydrogen-xhigh", label: "Gemini 4 Hydrogen (XHigh)" },
  { id: "gemini-4-hydrogen-high", label: "Gemini 4 Hydrogen (High)" },
  { id: "gemini-4-hydrogen-medium", label: "Gemini 4 Hydrogen (Medium)" },
  { id: "gemini-4-hydrogen-low", label: "Gemini 4 Hydrogen (Low)" },
  { id: "gemini-pro-orchestrator-neon", label: "Orchestrator (Neon)" },
  { id: "gemini-pro-orchestrator", label: "Orchestrator (Carbon)" },
  { id: "gemini-pro-orchestrator-argon", label: "Orchestrator (Argon)" },
  { id: "gemini-3.8-flash-high", label: "Gemini 3.8 Flash (High)" },
  { id: "gemini-3.8-flash-medium", label: "Gemini 3.8 Flash (Medium)" },
  { id: "gemini-3.8-flash-low", label: "Gemini 3.8 Flash (Low)" },
  { id: "claude-opus-5-5-high", label: "Claude Opus 5.5 (High)" },
  { id: "claude-opus-5-5-medium", label: "Claude Opus 5.5 (Medium)" },
  { id: "claude-opus-5-5-low", label: "Claude Opus 5.5 (Low)" },
  { id: "claude-sonnet-5-5-high", label: "Claude Sonnet 5.5 (High)" },
  { id: "claude-sonnet-5-5-medium", label: "Claude Sonnet 5.5 (Medium)" },
  { id: "claude-sonnet-5-5-low", label: "Claude Sonnet 5.5 (Low)" },
  { id: "gpt-oss-120b-medium", label: "GPT-OSS 120B (Medium)" },
];

export interface ModelCatalogCache {
  entries: readonly AgyModelEntry[];
}

export function createModelCatalogCache(
  initial: readonly AgyModelEntry[] = STATIC_AGY_MODELS,
): ModelCatalogCache {
  return { entries: initial.length > 0 ? [...initial] : [...STATIC_AGY_MODELS] };
}

const defaultCatalogCache = createModelCatalogCache();

export function rememberCatalogEntries(
  entries: readonly AgyModelEntry[],
  cache: ModelCatalogCache = defaultCatalogCache,
): void {
  if (entries.length > 0) cache.entries = [...entries];
}

export function currentCatalogEntries(
  cache: ModelCatalogCache = defaultCatalogCache,
): readonly AgyModelEntry[] {
  return cache.entries;
}

export function resetModelCatalogCacheForTests(): void {
  defaultCatalogCache.entries = [...STATIC_AGY_MODELS];
}

export function parseAgyModels(stdout: string): AgyModelEntry[] {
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

export function extractCatalogEntries(
  availableModels: readonly AcpAvailableModel[] | undefined,
  configOptions: readonly AcpConfigOption[] | undefined,
): AgyModelEntry[] {
  const entries: AgyModelEntry[] = [];
  const seen = new Set<string>();
  if (availableModels !== undefined && availableModels.length > 0) {
    for (const item of availableModels) {
      if (!item.modelId || seen.has(item.modelId)) continue;
      seen.add(item.modelId);
      entries.push({ id: item.modelId, label: item.name?.trim() || item.modelId });
    }
    return entries;
  }
  const modelOption = configOptions?.find((opt) => opt.id === "model" || opt.category === "model");
  for (const choice of modelOption?.options ?? []) {
    if (!choice.value || seen.has(choice.value)) continue;
    seen.add(choice.value);
    entries.push({ id: choice.value, label: choice.name?.trim() || choice.value });
  }
  return entries;
}

export function extractConfigOptionValues(
  configOptions: readonly AcpConfigOption[] | undefined,
  optionId: string,
): { currentValue?: string; values: string[] } {
  const option = configOptions?.find((opt) => opt.id === optionId || opt.category === optionId);
  if (!option) return { values: [] };
  return {
    ...(option.currentValue !== undefined ? { currentValue: option.currentValue } : {}),
    values: (option.options ?? []).map((choice) => choice.value).filter(Boolean),
  };
}

export function tierTagToAgyTier(tag: TierTag): AgyThinkingTier {
  if (tag === "TierLow") return "low";
  if (tag === "TierMed") return "medium";
  if (tag === "TierHigh") return "high";
  return "xhigh";
}

export function agyTierToTierTag(tier: AgyThinkingTier): TierTag {
  if (tier === "low") return "TierLow";
  if (tier === "medium") return "TierMed";
  if (tier === "high") return "TierHigh";
  return "TierXHigh";
}

export function reasoningToEffortReq(reasoning: ThinkingLevel | undefined): EffortReqTag {
  if (reasoning === undefined) return "EffNone";
  if (reasoning === "off") return "EffOff";
  if (reasoning === "minimal") return "EffMinimal";
  if (reasoning === "low") return "EffLow";
  if (reasoning === "medium") return "EffMed";
  if (reasoning === "high") return "EffHigh";
  if (reasoning === "xhigh" || reasoning === "max") return "EffXHigh";
  return "EffUnknown";
}

function tiersToMask(tiers: ReadonlySet<AgyThinkingTier>): TierMaskInput {
  return {
    hasLow: tiers.has("low"),
    hasMed: tiers.has("medium"),
    hasHigh: tiers.has("high"),
    hasXHigh: tiers.has("xhigh"),
  };
}

function intersectTierMasks(
  familyTiers: ReadonlySet<AgyThinkingTier> | undefined,
  advertisedTiers: readonly string[] | undefined,
): TierMaskInput | undefined {
  const advSet =
    advertisedTiers !== undefined && advertisedTiers.length > 0
      ? new Set(advertisedTiers)
      : undefined;
  if (familyTiers !== undefined && advSet !== undefined) {
    const both: TierMaskInput = {
      hasLow: familyTiers.has("low") && advSet.has("low"),
      hasMed: familyTiers.has("medium") && advSet.has("medium"),
      hasHigh: familyTiers.has("high") && advSet.has("high"),
      hasXHigh: familyTiers.has("xhigh") && advSet.has("xhigh"),
    };
    if (both.hasLow || both.hasMed || both.hasHigh || both.hasXHigh) return both;
  }
  if (familyTiers !== undefined && familyTiers.size > 0) return tiersToMask(familyTiers);
  if (advSet !== undefined) {
    return {
      hasLow: advSet.has("low"),
      hasMed: advSet.has("medium"),
      hasHigh: advSet.has("high"),
      hasXHigh: advSet.has("xhigh"),
    };
  }
  return undefined;
}

function buildModelCost(): ProviderModelConfig["cost"] {
  if (providerCostIsUnknown("CtrlProvider")) {
    return { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, unknown: true };
  }
  return { input: 0, output: 0, cacheRead: 0, cacheWrite: 0 };
}

function familyInfo(
  entries: readonly AgyModelEntry[],
): Map<string, { label: string; tiers: Set<AgyThinkingTier> }> {
  const rawIds = new Set(entries.map((e) => e.id));
  const families = new Map<string, { label: string; tiers: Set<AgyThinkingTier> }>();
  for (const entry of entries) {
    const split = splitModelTierSuffix(entry.id);
    if (split.tag !== "tiered") continue;
    if (rawIds.has(split.baseId)) continue;
    let family = families.get(split.baseId);
    if (!family) {
      const cleanLabel = entry.label.replace(LABEL_TIER_SUFFIX, "").trim() || split.baseId;
      family = { label: cleanLabel, tiers: new Set<AgyThinkingTier>() };
      families.set(split.baseId, family);
    }
    family.tiers.add(split.tier);
  }
  return families;
}

export function toProviderModels(entries: readonly AgyModelEntry[]): ProviderModelConfig[] {
  const models: ProviderModelConfig[] = [];
  const families = familyInfo(entries);
  const cost = buildModelCost();

  for (const [baseId, family] of families) {
    if (familyEmitPolicy(family.tiers.size) !== "EmitTiersNoBare") continue;
    models.push({
      id: baseId,
      name: `${family.label} via Antigravity`,
      reasoning: true,
      thinkingLevelMap: {
        off: null,
        minimal: null,
        low: family.tiers.has("low") ? "low" : null,
        medium: family.tiers.has("medium") ? "medium" : null,
        high: family.tiers.has("high") ? "high" : null,
        xhigh: family.tiers.has("xhigh") ? "xhigh" : null,
        max: null,
      },
      input: ["text", "image"],
      cost,
      contextWindow: contextWindowForModelId(baseId),
      maxTokens: maxTokensForModelId(baseId),
    });
  }

  for (const { id, label } of entries) {
    models.push({
      id,
      name: `${label} via Antigravity`,
      reasoning: false,
      input: ["text", "image"],
      cost,
      contextWindow: contextWindowForModelId(id),
      maxTokens: maxTokensForModelId(id),
    });
  }

  return models;
}

export function preferredAgyThinkingTier(
  reasoning: ThinkingLevel | undefined,
): AgyThinkingTier | undefined {
  const tag = preferredTier(reasoningToEffortReq(reasoning));
  return tag !== undefined ? tierTagToAgyTier(tag) : undefined;
}

export type ResolveAgyModelTargetOptions = {
  readonly entries?: readonly AgyModelEntry[];
  readonly cache?: ModelCatalogCache;
  readonly advertisedConfigModels?: readonly string[];
  readonly advertisedThoughtLevels?: readonly string[];
};

export type ResolvedAgyModelTarget = {
  readonly agyModelId: string;
  readonly thinkingTier?: AgyThinkingTier;
  readonly configModelId: string;
  readonly thoughtLevel?: AgyThinkingTier;
};

function isModelEntryList(
  value: readonly AgyModelEntry[] | ResolveAgyModelTargetOptions,
): value is readonly AgyModelEntry[] {
  return Array.isArray(value);
}

export function resolveAgyModelTarget(
  modelId: string,
  reasoning: ThinkingLevel | undefined,
  entriesOrOptions?: readonly AgyModelEntry[] | ResolveAgyModelTargetOptions,
): ResolvedAgyModelTarget {
  const options: ResolveAgyModelTargetOptions =
    entriesOrOptions === undefined
      ? {}
      : isModelEntryList(entriesOrOptions)
        ? { entries: entriesOrOptions }
        : entriesOrOptions;
  const entries = options.entries ?? options.cache?.entries ?? defaultCatalogCache.entries;
  const catalog = entries.length > 0 ? entries : STATIC_AGY_MODELS;
  const advertisedModels = options.advertisedConfigModels;
  const advertisedTiers = options.advertisedThoughtLevels;

  const clampDesired = (
    desired: AgyThinkingTier,
    familyTiers?: ReadonlySet<AgyThinkingTier>,
  ): AgyThinkingTier | undefined => {
    const mask = intersectTierMasks(familyTiers, advertisedTiers);
    if (mask === undefined) return desired;
    const clamped = clampTier(mask, agyTierToTierTag(desired));
    return clamped !== undefined ? tierTagToAgyTier(clamped) : undefined;
  };

  const exact = catalog.find((e) => e.id === modelId);
  if (exact !== undefined) {
    const split = splitModelTierSuffix(exact.id);
    if (split.tag === "tiered") {
      const families = familyInfo(catalog);
      const family = families.get(split.baseId);
      if (advertisedModels?.includes(split.baseId)) {
        const thoughtLevel = clampDesired(split.tier, family?.tiers);
        return {
          agyModelId: exact.id,
          thinkingTier: split.tier,
          configModelId: split.baseId,
          ...(thoughtLevel !== undefined ? { thoughtLevel } : {}),
        };
      }
      if (advertisedModels?.includes(exact.id)) {
        return {
          agyModelId: exact.id,
          thinkingTier: split.tier,
          configModelId: exact.id,
        };
      }
      if (family !== undefined && familyEmitPolicy(family.tiers.size) === "EmitTiersNoBare") {
        return {
          agyModelId: exact.id,
          thinkingTier: split.tier,
          configModelId: split.baseId,
          thoughtLevel: split.tier,
        };
      }
      return {
        agyModelId: exact.id,
        thinkingTier: split.tier,
        configModelId: exact.id,
      };
    }

    const staticFamily = familyInfo(STATIC_AGY_MODELS).get(exact.id);
    const desiredTag = preferredTier(reasoningToEffortReq(reasoning));
    if (
      reasoning !== undefined &&
      (staticFamily !== undefined || (advertisedTiers !== undefined && advertisedTiers.length > 0))
    ) {
      const desired = desiredTag !== undefined ? tierTagToAgyTier(desiredTag) : "low";
      const picked = clampDesired(desired, staticFamily?.tiers);
      if (picked !== undefined) {
        return {
          agyModelId: exact.id,
          thinkingTier: picked,
          configModelId: exact.id,
          thoughtLevel: picked,
        };
      }
    }
    return {
      agyModelId: exact.id,
      configModelId: exact.id,
    };
  }

  const families = familyInfo(catalog);
  const family = families.get(modelId);
  if (family !== undefined && family.tiers.size > 0) {
    const desiredTag = preferredTier(reasoningToEffortReq(reasoning));
    const desired = desiredTag !== undefined ? tierTagToAgyTier(desiredTag) : "xhigh";
    const picked = clampDesired(desired, family.tiers);
    const agyModelId = picked !== undefined ? `${modelId}-${picked}` : modelId;

    if (advertisedModels !== undefined) {
      if (advertisedModels.includes(modelId)) {
        return {
          agyModelId,
          ...(picked !== undefined ? { thinkingTier: picked, thoughtLevel: picked } : {}),
          configModelId: modelId,
        };
      }
      if (picked !== undefined && advertisedModels.includes(`${modelId}-${picked}`)) {
        return {
          agyModelId,
          thinkingTier: picked,
          configModelId: `${modelId}-${picked}`,
        };
      }
    }

    return {
      agyModelId,
      ...(picked !== undefined ? { thinkingTier: picked, thoughtLevel: picked } : {}),
      configModelId: modelId,
    };
  }

  return {
    agyModelId: modelId,
    configModelId: modelId,
  };
}

function isSupportedAuthMethod(value: unknown): value is AntigravityAuthMethod {
  return (
    value === "gemini-api-key" ||
    value === "agent-platform" ||
    value === "oauth-personal" ||
    value === "oauth-business"
  );
}

function parseCachedCatalog(
  raw: string,
  now: number,
  options?: ReadCachedAgyModelsOptions,
): CachedAgyModelCatalog | undefined {
  const parsed: unknown = JSON.parse(raw);
  if (
    typeof parsed !== "object" ||
    parsed === null ||
    !("fetchedAt" in parsed) ||
    !("entries" in parsed)
  ) {
    return undefined;
  }
  const rec = parsed as Record<string, unknown>;
  const { fetchedAt, entries } = rec;
  if (
    typeof fetchedAt !== "number" ||
    !Number.isFinite(fetchedAt) ||
    fetchedAt < 0 ||
    !Number.isFinite(now) ||
    now < 0 ||
    !Array.isArray(entries) ||
    !entries.every(
      (entry) =>
        typeof entry === "object" &&
        entry !== null &&
        "id" in entry &&
        typeof entry.id === "string" &&
        entry.id.length > 0 &&
        "label" in entry &&
        typeof entry.label === "string",
    )
  ) {
    return undefined;
  }
  const ttlMs = options?.ttlMs ?? MODEL_CACHE_TTL_MS;
  if (!Number.isFinite(ttlMs) || ttlMs < 0) {
    return undefined;
  }
  const expected = options?.expectedMeta;
  const schemaOk = rec.schemaVersion === MODEL_CACHE_SCHEMA_VERSION;
  const exeKnown =
    expected !== undefined &&
    expected.executable.length > 0 &&
    typeof rec.executable === "string" &&
    rec.executable.length > 0;
  const exeMatches = exeKnown && rec.executable === expected.executable;
  const mtimeKnown =
    expected !== undefined &&
    Number.isFinite(expected.executableMtimeMs) &&
    typeof rec.executableMtimeMs === "number" &&
    Number.isFinite(rec.executableMtimeMs);
  const mtimeMatches = mtimeKnown && rec.executableMtimeMs === expected.executableMtimeMs;
  const authKnown =
    expected !== undefined &&
    isSupportedAuthMethod(expected.authMethod) &&
    isSupportedAuthMethod(rec.authMethod);
  const authMatches = authKnown && rec.authMethod === expected.authMethod;

  const action = decideModelCacheAction(
    options?.force === true,
    entries.length > 0,
    schemaOk,
    exeKnown,
    exeMatches,
    mtimeKnown,
    mtimeMatches,
    authKnown,
    authMatches,
    Math.trunc(now),
    Math.trunc(fetchedAt),
    Math.trunc(ttlMs),
  );
  if (action !== "UseCached") return undefined;
  return { entries: entries as AgyModelEntry[], fetchedAt };
}

export function readCachedAgyModelCatalogSync(
  path: string,
  now: number,
  options?: ReadCachedAgyModelsOptions,
): CachedAgyModelCatalog | undefined {
  try {
    return parseCachedCatalog(readFileSync(path, "utf8"), now, options);
  } catch {
    return undefined;
  }
}

export async function readCachedAgyModelCatalog(
  path: string,
  now: number,
  options?: ReadCachedAgyModelsOptions,
): Promise<CachedAgyModelCatalog | undefined> {
  try {
    return parseCachedCatalog(await readFile(path, "utf8"), now, options);
  } catch {
    return undefined;
  }
}

export function readCachedAgyModelsSync(
  path: string,
  now: number,
  options?: ReadCachedAgyModelsOptions,
): AgyModelEntry[] | undefined {
  return readCachedAgyModelCatalogSync(path, now, options)?.entries;
}

export async function readCachedAgyModels(
  path: string,
  now: number,
  options?: ReadCachedAgyModelsOptions,
): Promise<AgyModelEntry[] | undefined> {
  return (await readCachedAgyModelCatalog(path, now, options))?.entries;
}

export async function writeCachedAgyModels(
  path: string,
  entries: readonly AgyModelEntry[],
  now: number,
  meta: ModelCacheMetadata,
): Promise<void> {
  const payload = JSON.stringify({
    schemaVersion: MODEL_CACHE_SCHEMA_VERSION,
    executable: meta.executable,
    executableMtimeMs: meta.executableMtimeMs,
    authMethod: meta.authMethod,
    fetchedAt: now,
    entries,
  });
  await mkdir(dirname(path), { recursive: true });
  const tmpPath = `${path}.${process.pid}.${randomUUID()}.tmp`;
  try {
    await writeFile(tmpPath, payload, "utf8");
    await rename(tmpPath, path);
  } catch (error) {
    await rm(tmpPath, { force: true }).catch(() => {});
    throw error;
  }
}
