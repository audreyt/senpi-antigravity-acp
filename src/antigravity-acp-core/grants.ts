// not Bend: store turn-local ACP identities and compare decoded JSON at the MCP boundary.
import { isDeepStrictEqual } from "node:util";
import type { AcpPermissionRequest } from "./acp-client.ts";
import { isRecord } from "./catalog.ts";
import { turn } from "./turn.ts";

export class Grants {
  #turn = -1;
  #requested = false;
  #ids = new Set<string>();
  #pending: {name: string; args: unknown}[] = [];
  readonly #strict: boolean;
  constructor(profile: "explicit-only" | "legacy-host") {
    this.#strict = profile === "explicit-only";
  }
  get pending() { return this.#pending.length; }
  #enter(seq: number) {
    if (seq === this.#turn) return;
    this.#turn = seq;
    this.#requested = false;
    this.#pending = [];
  }
  record(seq: number, request: AcpPermissionRequest, name: string, allowed: boolean) {
    this.#enter(seq);
    this.#requested = true;
    const call = request.toolCall;
    const cid = call?.toolCallId;
    const bag = call?.rawInput ?? call?.args;
    const args = isRecord(bag) && Object.hasOwn(bag, "ServerName") ? bag.Arguments : bag;
    const paired = call?.rawInput !== undefined && call.args !== undefined;
    const valid = turn("agree", paired, true, isDeepStrictEqual(call?.rawInput, call?.args));
    if (!turn("claim", allowed, valid, !!cid && !this.#ids.has(cid), args === undefined || isRecord(args))) return false;
    this.#ids.add(cid!);
    this.#pending.push({name, args});
    return true;
  }
  take(seq: number, active: boolean, name: string, args: Record<string, unknown>) {
    this.#enter(seq);
    const index = this.#pending.findIndex(g => g.name === name &&
      turn("binds", this.#strict, g.args !== undefined, isDeepStrictEqual(g.args ?? {}, args)));
    if (!turn("release", active, this.#strict, this.#requested, index >= 0)) return false;
    if (index >= 0) this.#pending.splice(index, 1);
    return true;
  }
}
