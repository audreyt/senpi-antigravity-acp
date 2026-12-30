// not Bend: read the official ACP configOptions wire shape for both clients.
type ValidatedChoice = { readonly value: string; readonly name?: string };
export type ValidatedConfigOption = {
  readonly id: string;
  readonly category?: string;
  readonly currentValue?: string;
  readonly options?: readonly ValidatedChoice[];
};

export function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

export function parseConfigOptionsStrict(value: unknown): readonly ValidatedConfigOption[] | undefined {
  if (!Array.isArray(value)) return undefined;
  const parsed: ValidatedConfigOption[] = [];
  for (const item of value) {
    if (!isRecord(item) || typeof item.id !== "string") return undefined;
    if (item.category !== undefined && typeof item.category !== "string") return undefined;
    if (item.currentValue !== undefined && typeof item.currentValue !== "string") return undefined;
    let options: ValidatedChoice[] | undefined;
    if (item.options !== undefined) {
      if (!Array.isArray(item.options)) return undefined;
      options = [];
      for (const opt of item.options) {
        if (!isRecord(opt) || typeof opt.value !== "string") return undefined;
        if (opt.name !== undefined && typeof opt.name !== "string") return undefined;
        options.push({
          value: opt.value,
          ...(opt.name !== undefined ? { name: opt.name } : {}),
        });
      }
    }
    parsed.push({
      id: item.id,
      ...(item.category !== undefined ? { category: item.category } : {}),
      ...(item.currentValue !== undefined ? { currentValue: item.currentValue } : {}),
      ...(options !== undefined ? { options } : {}),
    });
  }
  return parsed;
}

/** Extract values solely from official ACP `configOptions` (never legacy `availableModels`). */
export function extractConfigOptionValues(
  configOptions: readonly ValidatedConfigOption[] | undefined,
  id: string,
): { readonly currentValue?: string | undefined; readonly values: string[] } {
  const option = configOptions?.find((entry) => entry.id === id || entry.category === id);
  if (option === undefined) return { values: [] };
  const values: string[] = [];
  const seen = new Set<string>();
  for (const choice of option.options ?? []) {
    if (choice.value.length === 0 || seen.has(choice.value)) continue;
    seen.add(choice.value);
    values.push(choice.value);
  }
  return {
    ...(option.currentValue !== undefined ? { currentValue: option.currentValue } : {}),
    values,
  };
}
