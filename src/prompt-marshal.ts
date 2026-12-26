/**
 * Pure surrogate-safe bounded clipping and schema-keyword classification verified
 * with LemmaScript 0.6.24 (--backend=dafny). Closes T10, M6, and C1 at the TS boundary.
 */

export type SchemaKeywordClass =
  | "description"
  | "title"
  | "schema_map"
  | "schema_value"
  | "literal"
  | "other";

export function adjustHighSurrogateEnd(text: string, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= text.length
  //@ ensures 0 <= \result && \result <= idx
  //@ ensures (\result === idx || \result === idx - 1)
  if (idx > 0 && idx < text.length) {
    const prev = text.charCodeAt(idx - 1);
    const curr = text.charCodeAt(idx);
    if (prev >= 0xd800 && prev <= 0xdbff && curr >= 0xdc00 && curr <= 0xdfff) {
      return idx - 1;
    }
  }
  return idx;
}

export function adjustLowSurrogateStart(text: string, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= text.length
  //@ ensures idx <= \result && \result <= text.length
  //@ ensures (\result === idx || \result === idx + 1)
  if (idx > 0 && idx < text.length) {
    const prev = text.charCodeAt(idx - 1);
    const curr = text.charCodeAt(idx);
    if (prev >= 0xd800 && prev <= 0xdbff && curr >= 0xdc00 && curr <= 0xdfff) {
      return idx + 1;
    }
  }
  return idx;
}

export function clipBoundedSurrogateSafe(
  text: string,
  maxChars: number,
  headLen: number,
  tailLen: number,
  marker: string,
): string {
  //@ verify
  //@ requires maxChars >= 0 && headLen >= 0 && tailLen >= 0
  //@ ensures text.length <= maxChars ==> \result === text
  //@ ensures (text.length > maxChars && maxChars >= marker.length) ==> \result.length <= maxChars
  if (text.length <= maxChars) {
    return text;
  }
  if (maxChars < marker.length) {
    return marker.slice(0, maxChars);
  }
  const available = maxChars - marker.length;
  const clampedHead = headLen <= available ? headLen : available;
  const rem = available - clampedHead;
  const clampedTail = tailLen <= rem ? tailLen : rem;

  const rawHeadEnd = clampedHead <= text.length ? clampedHead : text.length;
  const safeHeadEnd = adjustHighSurrogateEnd(text, rawHeadEnd);

  const rawTailStart = clampedTail <= text.length ? text.length - clampedTail : 0;
  const minTailStart = safeHeadEnd <= rawTailStart ? rawTailStart : safeHeadEnd;
  const safeTailStart = adjustLowSurrogateStart(text, minTailStart);

  return text.slice(0, safeHeadEnd) + marker + text.slice(safeTailStart);
}

export function classifySchemaKeywordName(key: string): SchemaKeywordClass {
  //@ verify
  //@ ensures \result === "description" <==> key === "description"
  //@ ensures \result === "title" <==> key === "title"
  //@ ensures \result === "literal" <==> (key === "const" || key === "enum" || key === "default" || key === "examples")
  //@ ensures \result === "schema_map" <==> (key === "properties" || key === "patternProperties" || key === "$defs" || key === "definitions" || key === "dependentSchemas")
  if (key === "description") {
    return "description";
  }
  if (key === "title") {
    return "title";
  }
  if (key === "const" || key === "enum" || key === "default" || key === "examples") {
    return "literal";
  }
  if (
    key === "properties" ||
    key === "patternProperties" ||
    key === "$defs" ||
    key === "definitions" ||
    key === "dependentSchemas"
  ) {
    return "schema_map";
  }
  if (
    key === "items" ||
    key === "additionalItems" ||
    key === "prefixItems" ||
    key === "additionalProperties" ||
    key === "unevaluatedItems" ||
    key === "unevaluatedProperties" ||
    key === "propertyNames" ||
    key === "contains" ||
    key === "not" ||
    key === "if" ||
    key === "then" ||
    key === "else" ||
    key === "anyOf" ||
    key === "oneOf" ||
    key === "allOf"
  ) {
    return "schema_value";
  }
  return "other";
}
