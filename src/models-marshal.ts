/**
 * Pure model catalog sizing, tier-suffix splitting, and `agy models` line parsing
 * verified with LemmaScript 0.6.24 (--backend=dafny). Zero RegExp or node:* imports.
 */

export type ModelTier = "low" | "medium" | "high" | "xhigh";

export type TierSplitResult =
  | { readonly tag: "no_tier" }
  | { readonly tag: "tiered"; readonly baseId: string; readonly tier: ModelTier };

export type ModelLineParseResult =
  | { readonly tag: "no_entry" }
  | { readonly tag: "entry"; readonly id: string; readonly label: string };

function isClaude5Family(id: string): boolean {
  //@ verify
  //@ pure
  return (
    id.startsWith("claude-opus-5") ||
    id.startsWith("claude-sonnet-5") ||
    id.startsWith("claude-fable-5")
  );
}

function isModelIdFirstChar(code: number): boolean {
  //@ verify
  //@ pure
  return (code >= 97 && code <= 122) || (code >= 48 && code <= 57);
}

function isModelIdRestChar(code: number): boolean {
  //@ verify
  //@ pure
  return (code >= 97 && code <= 122) || (code >= 48 && code <= 57) || code === 46 || code === 45;
}

export function contextWindowForModelId(id: string): number {
  //@ verify
  //@ ensures \result >= 200000
  //@ ensures id.startsWith("gemini-") ==> \result === 1048576
  //@ ensures (!id.startsWith("gemini-") && (id.startsWith("claude-opus-5") || id.startsWith("claude-sonnet-5") || id.startsWith("claude-fable-5"))) ==> \result === 1000000
  if (id.startsWith("gemini-")) {
    return 1048576;
  }
  if (isClaude5Family(id)) {
    return 1000000;
  }
  return 200000;
}

export function maxTokensForModelId(id: string): number {
  //@ verify
  //@ ensures \result >= 64000 && \result <= contextWindowForModelId(id)
  if (id.startsWith("gemini-")) {
    return 65536;
  }
  if (isClaude5Family(id)) {
    return 128000;
  }
  return 64000;
}

export function splitModelTierSuffix(id: string): TierSplitResult {
  //@ verify
  //@ ensures \result.tag === "tiered" ==> \result.baseId.length > 0
  //@ ensures (\result.tag === "tiered" && \result.tier === "xhigh") ==> id === \result.baseId + "-xhigh"
  //@ ensures (\result.tag === "tiered" && \result.tier === "medium") ==> id === \result.baseId + "-medium"
  //@ ensures (\result.tag === "tiered" && \result.tier === "high") ==> id === \result.baseId + "-high"
  //@ ensures (\result.tag === "tiered" && \result.tier === "low") ==> id === \result.baseId + "-low"
  if (id.endsWith("-xhigh") && id.length > 6) {
    return { tag: "tiered", baseId: id.slice(0, id.length - 6), tier: "xhigh" };
  }
  if (id.endsWith("-medium") && id.length > 7) {
    return { tag: "tiered", baseId: id.slice(0, id.length - 7), tier: "medium" };
  }
  if (id.endsWith("-high") && id.length > 5) {
    return { tag: "tiered", baseId: id.slice(0, id.length - 5), tier: "high" };
  }
  if (id.endsWith("-low") && id.length > 4) {
    return { tag: "tiered", baseId: id.slice(0, id.length - 4), tier: "low" };
  }
  return { tag: "no_tier" };
}

/**
 * Matches PR #7440 `^([a-z0-9][a-z0-9.-]*)(?:\t+| {2,})(.+)$` on an already-trimmed line.
 */
export function parseModelLineStrict(trimmedLine: string): ModelLineParseResult {
  //@ verify
  //@ ensures \result.tag === "entry" ==> (\result.id.length > 0 && \result.label.length > 0)
  const n = trimmedLine.length;
  if (n < 3) {
    return { tag: "no_entry" };
  }
  if (!isModelIdFirstChar(trimmedLine.charCodeAt(0))) {
    return { tag: "no_entry" };
  }

  let i = 1;
  while (i < n && isModelIdRestChar(trimmedLine.charCodeAt(i))) {
    //@ invariant 1 <= i && i <= n
    //@ decreases n - i
    i = i + 1;
  }

  const idEnd = i;
  if (i >= n) {
    return { tag: "no_entry" };
  }

  const sepCode = trimmedLine.charCodeAt(i);
  if (sepCode === 9) {
    while (i < n && trimmedLine.charCodeAt(i) === 9) {
      //@ invariant idEnd <= i && i <= n
      //@ decreases n - i
      i = i + 1;
    }
  } else if (sepCode === 32) {
    while (i < n && trimmedLine.charCodeAt(i) === 32) {
      //@ invariant idEnd <= i && i <= n
      //@ decreases n - i
      i = i + 1;
    }
    if (i - idEnd < 2) {
      return { tag: "no_entry" };
    }
  } else {
    return { tag: "no_entry" };
  }

  if (i >= n) {
    return { tag: "no_entry" };
  }

  const id = trimmedLine.slice(0, idEnd);
  const label = trimmedLine.slice(i);
  if (id.length === 0 || label.length === 0) {
    return { tag: "no_entry" };
  }
  return { tag: "entry", id, label };
}
