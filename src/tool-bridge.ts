/**
 * Host tool-call queue driven strictly by Bend-verified `stepCallState` and
 * `callIsDetachedVisible` (`src/core/lifecycle.ts`).
 *
 * Guarantees H4: calls aborted mid-detach remain `{ kind: "CallDetaching", aborted: true }`
 * (invisible to `isDetached` / `hasDetached`) until `detachIds()` fires `EvFinishDetach`.
 */
import { randomUUID } from "node:crypto";
import type { BridgeCallResult } from "./bridge-server.ts";
import { DEFAULT_TOOL_BATCH_COALESCE_MS } from "./constants.ts";
import {
  callIsDetachedVisible,
  type CallStateValue,
  stepCallState,
} from "./core/lifecycle.ts";

export const TOOL_BATCH_COALESCE_MS = DEFAULT_TOOL_BATCH_COALESCE_MS;
export const TOOL_HOLD_TIMEOUT_MS = 160_000;

export type PendingToolCall = {
  toolCallId: string;
  name: string;
  args: Record<string, unknown>;
};

type PendingEntry = PendingToolCall & {
  state: CallStateValue;
  signal: AbortSignal;
  onAbort: () => void;
  resolve: (result: BridgeCallResult) => void;
  reject: (error: Error) => void;
};

type AvailabilityWaiter = {
  signal: AbortSignal | undefined;
  onAbort: () => void;
  resolve: () => void;
  reject: (error: Error) => void;
};

export class ToolCallQueue {
  readonly #pending: PendingEntry[] = [];
  readonly #states = new Map<string, CallStateValue>();
  readonly #availabilityWaiters: AvailabilityWaiter[] = [];

  get size(): number {
    return this.#pending.length;
  }

  get detachedCount(): number {
    let count = 0;
    for (const st of this.#states.values()) {
      if (callIsDetachedVisible(st)) count += 1;
    }
    return count;
  }

  stateOf(toolCallId: string): CallStateValue | undefined {
    return this.#states.get(toolCallId);
  }

  enqueue(name: string, args: Record<string, unknown>, signal: AbortSignal): Promise<BridgeCallResult> {
    if (signal.aborted) return Promise.reject(abortError(signal));

    const toolCallId = `agy_${randomUUID()}`;
    return new Promise<BridgeCallResult>((resolve, reject) => {
      const initialState: CallStateValue = { kind: "CallQueued" };
      const entry: PendingEntry = {
        toolCallId,
        name,
        args,
        state: initialState,
        signal,
        onAbort: () => {
          if (!this.#removeEntry(entry)) return;
          const next = stepCallState(entry.state, "EvAbort");
          entry.state = next;
          if (next.kind === "CallDetaching") {
            this.#states.set(entry.toolCallId, next);
          } else {
            this.#states.delete(entry.toolCallId);
          }
          reject(abortError(signal));
        },
        resolve,
        reject,
      };
      this.#pending.push(entry);
      this.#states.set(toolCallId, initialState);
      signal.addEventListener("abort", entry.onAbort, { once: true });
      this.#wakeAvailabilityWaiters();
    });
  }

  whenUnclaimed(signal?: AbortSignal): Promise<void> {
    if (signal?.aborted) return Promise.reject(abortError(signal));
    if (this.hasUnclaimed()) return Promise.resolve();

    return new Promise<void>((resolve, reject) => {
      const waiter: AvailabilityWaiter = {
        signal,
        onAbort: () => {
          const index = this.#availabilityWaiters.indexOf(waiter);
          if (index === -1) return;
          this.#availabilityWaiters.splice(index, 1);
          reject(abortError(signal));
        },
        resolve,
        reject,
      };
      this.#availabilityWaiters.push(waiter);
      signal?.addEventListener("abort", waiter.onAbort, { once: true });
    });
  }

  takeUnclaimed(): PendingToolCall | undefined {
    const pending = this.#pending.find((entry) => entry.state.kind === "CallQueued");
    if (pending === undefined) return undefined;
    const next = stepCallState(pending.state, "EvClaim");
    pending.state = next;
    this.#states.set(pending.toolCallId, next);
    return toPendingToolCall(pending);
  }

  markParked(toolCallId: string): boolean {
    const entry = this.#pending.find((candidate) => candidate.toolCallId === toolCallId);
    if (entry === undefined) return false;
    const next = stepCallState(entry.state, "EvPark");
    entry.state = next;
    this.#states.set(toolCallId, next);
    return true;
  }

  hasUnclaimed(): boolean {
    return this.#pending.some((entry) => entry.state.kind === "CallQueued");
  }

  isPending(toolCallId: string): boolean {
    return this.#pending.some((entry) => entry.toolCallId === toolCallId);
  }

  isDetached(toolCallId: string): boolean {
    const st = this.#states.get(toolCallId);
    return st !== undefined && callIsDetachedVisible(st);
  }

  hasDetached(): boolean {
    for (const st of this.#states.values()) {
      if (callIsDetachedVisible(st)) return true;
    }
    return false;
  }

  hasCall(toolCallId: string): boolean {
    return this.isPending(toolCallId) || this.isDetached(toolCallId);
  }

  consumeDetached(toolCallId: string): boolean {
    const st = this.#states.get(toolCallId);
    if (st === undefined || !callIsDetachedVisible(st)) return false;
    this.#states.delete(toolCallId);
    return true;
  }

  clearDetached(): void {
    for (const [id, st] of [...this.#states.entries()]) {
      if (callIsDetachedVisible(st) || st.kind === "CallDetaching") {
        if (!this.isPending(id)) this.#states.delete(id);
      }
    }
  }

  beginDetach(): string[] {
    const ids: string[] = [];
    for (const entry of this.#pending) {
      const next = stepCallState(entry.state, "EvBeginDetach");
      entry.state = next;
      this.#states.set(entry.toolCallId, next);
      ids.push(entry.toolCallId);
    }
    return ids;
  }

  detachIds(targetIds: ReadonlySet<string>, noticeText: string): string[] {
    const result: BridgeCallResult = {
      content: [{ type: "text", text: noticeText }],
      isError: true,
    };
    const ids: string[] = [];
    for (let index = this.#pending.length - 1; index >= 0; index -= 1) {
      const entry = this.#pending[index];
      if (entry === undefined || !targetIds.has(entry.toolCallId)) continue;
      this.#pending.splice(index, 1);
      entry.signal.removeEventListener("abort", entry.onAbort);
      const detaching =
        entry.state.kind === "CallDetaching"
          ? entry.state
          : stepCallState(entry.state, "EvBeginDetach");
      const next = stepCallState(detaching, "EvFinishDetach");
      entry.state = next;
      this.#states.set(entry.toolCallId, next);
      ids.push(entry.toolCallId);
      entry.resolve(result);
    }
    ids.reverse();
    for (const id of targetIds) {
      const st = this.#states.get(id);
      if (st === undefined || st.kind !== "CallDetaching") continue;
      const next = stepCallState(st, "EvFinishDetach");
      this.#states.set(id, next);
      if (callIsDetachedVisible(next)) {
        ids.push(id);
      }
    }
    return ids;
  }

  detachAll(noticeText: string): string[] {
    return this.detachIds(
      new Set(this.#pending.map((entry) => entry.toolCallId)),
      noticeText,
    );
  }

  resolve(toolCallId: string, result: BridgeCallResult): boolean {
    const entry = this.#pending.find((candidate) => candidate.toolCallId === toolCallId);
    if (entry === undefined) return false;
    this.#removeEntry(entry);
    stepCallState(entry.state, "EvComplete");
    this.#states.delete(toolCallId);
    entry.resolve(result);
    return true;
  }

  rejectAll(reason: string): void {
    const result: BridgeCallResult = {
      content: [{ type: "text", text: reason }],
      isError: true,
    };
    const entries = this.#pending.splice(0);
    for (const entry of entries) {
      entry.signal.removeEventListener("abort", entry.onAbort);
      stepCallState(entry.state, "EvReset");
      entry.resolve(result);
    }
    this.#states.clear();
  }

  #wakeAvailabilityWaiters(): void {
    if (!this.hasUnclaimed()) return;
    for (const waiter of this.#availabilityWaiters.splice(0)) {
      waiter.signal?.removeEventListener("abort", waiter.onAbort);
      if (waiter.signal?.aborted) {
        waiter.reject(abortError(waiter.signal));
        continue;
      }
      waiter.resolve();
    }
  }

  #removeEntry(entry: PendingEntry): boolean {
    const index = this.#pending.indexOf(entry);
    if (index === -1) return false;
    this.#pending.splice(index, 1);
    entry.signal.removeEventListener("abort", entry.onAbort);
    return true;
  }
}

function toPendingToolCall(entry: PendingEntry): PendingToolCall {
  return {
    toolCallId: entry.toolCallId,
    name: entry.name,
    args: entry.args,
  };
}

function abortError(signal: AbortSignal | undefined): Error {
  return signal?.reason instanceof Error
    ? signal.reason
    : new DOMException("The operation was aborted", "AbortError");
}
