/**
 * Shared runtime boundary helpers for Bend-emitted `.generated.mjs` kernels.
 *
 * Bend 2's JavaScript output omits an error arm on `match`: an unexpected
 * constructor tag silently falls through to the last branch. Every adapter
 * in `src/core/*.ts` validates returned tags, booleans, and natural numbers
 * through these helpers so drift between `.d.mts` and `.generated.mjs` fails
 * loudly instead of silently changing decisions.
 */

/** Largest immediate natural number in Bend 2's compiled JS runtime (2^48 - 1). */
export const MAX_NAT = 2 ** 48 - 1;

/**
 * Clamp a numeric value into Bend's immediate natural number domain `[0, max]`.
 * Non-finite values and negatives map to `0`; fractional values floor toward zero.
 */
export function nat(value: number, max = MAX_NAT): number {
  const safeMax = Number.isFinite(max) && max >= 0 ? Math.min(MAX_NAT, Math.floor(max)) : MAX_NAT;
  if (!Number.isFinite(value) || value <= 0) return 0;
  const floored = Math.floor(value);
  return floored > safeMax ? safeMax : floored;
}

/** Validate that a Bend JS constructor object has one of the expected `$` tags. */
export function assertTag<T extends string>(
  value: unknown,
  allowed: readonly T[],
  context: string,
): T {
  if (typeof value !== "object" || value === null || !("$" in value)) {
    throw new TypeError(`${context}: expected Bend constructor object with '$' tag, got ${typeof value}`);
  }
  const tag = (value as { readonly $: unknown }).$;
  if (typeof tag !== "string" || !(allowed as readonly string[]).includes(tag)) {
    throw new TypeError(
      `${context}: unexpected Bend constructor tag ${JSON.stringify(tag)}; expected one of [${allowed.join(", ")}]`,
    );
  }
  return tag as T;
}

/** Validate that a Bend JS return value is a finite non-negative integer within `MAX_NAT`. */
export function assertNat(value: unknown, context: string): number {
  if (typeof value !== "number" || !Number.isInteger(value) || value < 0 || value > MAX_NAT) {
    throw new TypeError(`${context}: expected Bend Nat in [0, ${MAX_NAT}], got ${String(value)}`);
  }
  return value;
}

/** Validate that a Bend JS return value is a boolean. */
export function assertBool(value: unknown, context: string): boolean {
  if (typeof value !== "boolean") {
    throw new TypeError(`${context}: expected Bend Bool, got ${typeof value}`);
  }
  return value;
}

/**
 * Convert a JS array into a monomorphic Bend recursive list ADT
 * (such as `NatList` with `NatNil`/`NatCons` or `BranchList` with `BranchNil`/`BranchCons`).
 */
export function toMonomorphicList<TInput, TNode>(
  items: readonly TInput[],
  makeNil: () => TNode,
  makeCons: (head: TInput, tail: TNode) => TNode,
): TNode {
  let acc = makeNil();
  for (let i = items.length - 1; i >= 0; i--) {
    acc = makeCons(items[i]!, acc);
  }
  return acc;
}

/**
 * Convert a monomorphic Bend recursive list ADT back into a JS array,
 * validating every node's constructor tag against `nilTag` and `consTag`.
 */
export function fromMonomorphicList<TNode, TOut>(
  list: TNode,
  nilTag: string,
  consTag: string,
  readNode: (node: TNode) => { readonly head: TOut; readonly tail: TNode },
  context: string,
): TOut[] {
  const out: TOut[] = [];
  let cursor = list;
  for (;;) {
    const tag = assertTag(cursor, [nilTag, consTag] as const, context);
    if (tag === nilTag) return out;
    const { head, tail } = readNode(cursor);
    out.push(head);
    cursor = tail;
  }
}

/** Validate and return an object property from a Bend constructor payload. */
export function expectRecord(value: unknown, context: string): Record<string, unknown> {
  if (typeof value !== "object" || value === null) {
    throw new TypeError(`${context}: expected Bend constructor record, got ${typeof value}`);
  }
  return value as Record<string, unknown>;
}
