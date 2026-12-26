/**
 * Zero-dependency global JSONC reader backed by LemmaScript-verified `src/jsonc-strip.ts`
 * and Bend-verified `resolveGlobalSource` (`core/policy`). Never reads project settings.
 */
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { resolveGlobalSource } from "./core/policy.ts";
import { stripJsoncCommentsAndTrailingCommas } from "./jsonc-strip.ts";

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

export function parseSettingsJson(content: string): Record<string, unknown> {
  const stripped = stripJsoncCommentsAndTrailingCommas(content);
  if (stripped.tag === "error") {
    throw new SyntaxError("Unterminated block comment in settings");
  }
  const parsed: unknown = JSON.parse(stripped.text);
  if (!isRecord(parsed)) {
    throw new TypeError("Settings must contain a JSON object");
  }
  return parsed;
}

export function readGlobalSettingsRecord(agentDir: string): Record<string, unknown> | undefined {
  const jsoncPath = join(agentDir, "settings.jsonc");
  const jsonPath = join(agentDir, "settings.json");
  const source = resolveGlobalSource(existsSync(jsoncPath), existsSync(jsonPath));
  if (source === "NoConfig") {
    return undefined;
  }
  const target = source === "JsoncConfig" ? jsoncPath : jsonPath;
  try {
    return parseSettingsJson(readFileSync(target, "utf8"));
  } catch {
    return undefined;
  }
}
