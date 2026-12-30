// not Bend: decode finite rows emitted by turn/emit.bend and turn/wire/emit.bend.
import binding from "../core/binding.json" with { type: "json" };
import table from "../core/table.json" with { type: "json" };
import bridge from "../core/bridge.json" with { type: "json" };

const rows = { ...table, ...binding, bridge };
export function turn<K extends keyof typeof rows>(key: K, ...bits: boolean[]): (typeof rows)[K][number] {
  const values = rows[key];
  if (values.length !== 2 ** bits.length || bits.some(b => typeof b !== "boolean")) {
    throw new TypeError(`invalid ${key} input`);
  }
  return values[bits.reduce((n, b) => n * 2 + Number(b), 0)]!;
}
