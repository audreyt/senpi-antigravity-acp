/**
 * Pure `tool_search` sibling selection and session-branch binding scan verified
 * with LemmaScript 0.6.24 (--backend=dafny). Closes H3 and I1 at the TS boundary.
 */

export type BranchEntryKind = "other" | "compaction" | "valid_binding" | "corrupt_binding";

export function selectDiscoveredSiblings(
  eligibleNames: readonly string[],
  eligibleInMatchedGroup: readonly boolean[],
  offeredNames: readonly string[],
  priorDiscovered: readonly string[],
  maxSiblings: number,
): string[] {
  //@ verify
  //@ requires maxSiblings >= 0
  //@ requires eligibleNames.length === eligibleInMatchedGroup.length
  //@ ensures \result.length <= maxSiblings
  //@ ensures forall(k: nat, k < \result.length ==> !offeredNames.includes(\result[k]) && !priorDiscovered.includes(\result[k]))
  const selected: string[] = [];
  let i = 0;
  const n = eligibleNames.length;
  while (i < n && selected.length < maxSiblings) {
    //@ invariant 0 <= i && i <= n
    //@ invariant selected.length <= maxSiblings
    //@ invariant forall(k: nat, k < selected.length ==> !offeredNames.includes(selected[k]) && !priorDiscovered.includes(selected[k]))
    //@ decreases n - i
    if (eligibleInMatchedGroup[i]) {
      const name = eligibleNames[i];
      if (name !== undefined && !offeredNames.includes(name) && !priorDiscovered.includes(name)) {
        selected.push(name);
      }
    }
    i = i + 1;
  }
  return selected;
}

export function scanBranchForNewestBinding(kinds: readonly BranchEntryKind[]): number {
  //@ verify
  //@ ensures \result === -1 || (0 <= \result && \result < kinds.length && kinds[\result] === "valid_binding")
  //@ ensures \result >= 0 ==> forall(k: nat, \result < k && k < kinds.length ==> kinds[k] === "other")
  let i = kinds.length - 1;
  while (i >= 0) {
    //@ invariant -1 <= i && i < kinds.length
    //@ invariant forall(k: nat, i < k && k < kinds.length ==> kinds[k] === "other")
    //@ decreases i + 1
    const kind = kinds[i];
    if (kind === "compaction" || kind === "corrupt_binding") {
      return -1;
    }
    if (kind === "valid_binding") {
      return i;
    }
    i = i - 1;
  }
  return -1;
}

export function validateBindingSyncCount(syncedCount: number): boolean {
  //@ verify
  //@ ensures \result <==> syncedCount >= 0
  return syncedCount >= 0;
}
