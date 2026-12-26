import { Ajv } from "ajv";
import { Ajv2020 } from "ajv/dist/2020.js";
import { describe, expect, test, vi } from "vitest";

vi.mock("@earendil-works/pi-ai", () => import("./mocks/pi-ai.ts"));

const { bridgeTools, MAX_BRIDGE_TOOLS_BYTES } = await import("../src/stream.ts");

const ajv = new Ajv({ strict: false });
const ajv2020 = new Ajv2020({ strict: false });

const bookLookup = {
  type: "object",
  properties: { author: { type: "string" }, title: { type: "string" } },
  oneOf: [{ required: ["author"] }, { required: ["title"] }],
};

const cases: { name: string; schema: Record<string, unknown>; samples: [unknown, boolean][] }[] = [
  {
    name: "book lookup by exactly one field",
    schema: bookLookup,
    samples: [
      [{ author: "Ishiguro" }, true],
      [{ title: "Klara" }, true],
      [{}, false],
      [{ author: "Ishiguro", title: "Klara" }, false],
    ],
  },
  {
    name: "overlapping nested choices",
    schema: { type: "array", items: { oneOf: [{ const: "a" }, { const: "a" }, { const: "b" }] } },
    samples: [
      [["a"], false],
      [["b"], true],
      [["other"], false],
    ],
  },
  {
    name: "an enum intersected with alternatives",
    schema: { type: "string", enum: ["a"], anyOf: [{ const: "a" }, { const: "b" }] },
    samples: [
      ["a", true],
      ["b", false],
    ],
  },
  {
    name: "simultaneous union keywords",
    schema: { anyOf: [{ const: 1 }, { const: 2 }], oneOf: [{ const: 2 }, { const: 3 }] },
    samples: [
      [1, false],
      [2, true],
      [3, false],
    ],
  },
  {
    name: "literal values and integer branches",
    schema: {
      anyOf: [
        { type: "integer", const: 1.5 },
        { type: "integer", const: 2 },
      ],
    },
    samples: [
      [1.5, false],
      [2, true],
    ],
  },
  {
    name: "branch-local additional property constraints",
    schema: {
      type: "object",
      properties: { title: { type: "string" } },
      anyOf: [{ properties: { title: { type: "string" } }, additionalProperties: { type: "number" } }],
    },
    samples: [
      [{ title: "Klara", pages: 304 }, true],
      [{ title: "Klara", pages: "many" }, false],
    ],
  },
];

describe("schema compaction contracts (PR #7440 + C1/C2/M6)", () => {
  test.each(cases)("advertised schema accepts the same inputs: $name", ({ schema, samples }) => {
    const source = ajv.compile(schema);
    const [tool] = bridgeTools(
      [{ name: "book_lookup", description: "Find a book", parameters: schema }],
      [],
    );
    if (!tool) throw new Error("book_lookup was omitted");
    const advertised = ajv.compile(tool.inputSchema);
    for (const [input, expected] of samples) {
      expect(source(input)).toBe(expected);
      expect(advertised(input)).toBe(expected);
    }
  });

  test("preserves const, enum, default, and examples literals verbatim even with description/title keys (M6)", () => {
    const hugeDesc = "d".repeat(400);
    const schema = {
      type: "object",
      description: hugeDesc,
      properties: {
        meta: {
          type: "object",
          description: hugeDesc,
          const: { description: "KEEP_CONST_DESC", title: "KEEP_CONST_TITLE" },
        },
        choice: {
          enum: [{ description: "KEEP_ENUM_DESC", title: "KEEP_ENUM_TITLE" }],
          default: { description: "KEEP_DEFAULT_DESC", title: "KEEP_DEFAULT_TITLE" },
          examples: [{ description: "KEEP_EXAMPLE_DESC", title: "KEEP_EXAMPLE_TITLE" }],
        },
      },
    };
    const [tool] = bridgeTools(
      [{ name: "literal_guard", description: "M6 test", parameters: schema }],
      [],
    );
    if (!tool) throw new Error("literal_guard missing");
    const serialized = JSON.stringify(tool.inputSchema);
    expect(serialized).toContain("KEEP_CONST_DESC");
    expect(serialized).toContain("KEEP_CONST_TITLE");
    expect(serialized).toContain("KEEP_ENUM_DESC");
    expect(serialized).toContain("KEEP_ENUM_TITLE");
    expect(serialized).toContain("KEEP_DEFAULT_DESC");
    expect(serialized).toContain("KEEP_DEFAULT_TITLE");
    expect(serialized).toContain("KEEP_EXAMPLE_DESC");
    expect(serialized).toContain("KEEP_EXAMPLE_TITLE");
  });

  test("handles patternProperties and dependentSchemas as schema maps (C1)", () => {
    const schema = {
      type: "object",
      patternProperties: {
        "^x-": { type: "string", description: "x".repeat(300) },
      },
      dependentSchemas: {
        flag: {
          type: "object",
          properties: {
            description: { type: "string", description: "y".repeat(300) },
          },
          required: ["description"],
        },
      },
      properties: {
        flag: { type: "boolean" },
      },
    };
    const tools = Array.from({ length: 12 }, (_, i) => ({
      name: `c1_tool_${i}`,
      description: "c1",
      parameters: schema,
    }));
    const bridged = bridgeTools(tools, []);
    expect(bridged).toHaveLength(12);
    const first = bridged[0]!;
    const compiled = ajv2020.compile(first.inputSchema);
    expect(compiled({ flag: true, description: "ok", "x-a": "v" })).toBe(true);
    expect(compiled({ flag: true, "x-a": "v" })).toBe(false);
    expect(compiled({ "x-a": 123 })).toBe(false);
    expect(first.inputSchema).toHaveProperty("dependentSchemas");
    const depSchema = (
      first.inputSchema as {
        dependentSchemas: { flag: { properties: { description: { type: string } } } };
      }
    ).dependentSchemas.flag;
    expect(depSchema.properties.description.type).toBe("string");
    expect(Buffer.byteLength(JSON.stringify(bridged), "utf8")).toBeLessThanOrEqual(
      MAX_BRIDGE_TOOLS_BYTES,
    );
  });

  test("recursive unevaluatedProperties and $id block root branch narrowing (C2)", () => {
    const schemaWithUneval = {
      type: "object",
      additionalProperties: true,
      properties: {
        shared: { type: "string" },
        extra: { type: "number" },
      },
      anyOf: [
        {
          properties: { shared: { type: "string" } },
          allOf: [{ unevaluatedProperties: false }],
          required: ["shared"],
        },
      ],
    };
    const [t1] = bridgeTools(
      [{ name: "c2_uneval", description: "c2", parameters: schemaWithUneval }],
      [],
    );
    const source1 = ajv2020.compile(schemaWithUneval);
    const adv1 = ajv2020.compile(t1!.inputSchema);
    expect(source1({ shared: "ok", extra: 1 })).toBe(false);
    expect(adv1({ shared: "ok", extra: 1 })).toBe(false);

    const schemaWithId = {
      type: "object",
      additionalProperties: true,
      properties: {
        a: { type: "string" },
        b: { type: "number" },
      },
      anyOf: [
        {
          $id: "urn:example:branch",
          required: ["a"],
        },
      ],
    };
    const [t2] = bridgeTools(
      [{ name: "c2_id", description: "c2", parameters: schemaWithId }],
      [],
    );
    expect(JSON.stringify(t2!.inputSchema)).toContain("urn:example:branch");
  });

  test("preserves schema-map keys named const/default/anyOf inside patternProperties and dependentSchemas (verifier #8)", () => {
    const schema = {
      type: "object",
      patternProperties: {
        "^x-": { type: "string", description: "p".repeat(300) },
      },
      dependentSchemas: {
        const: {
          type: "object",
          properties: { default: { type: "number" } },
          required: ["default"],
        },
        anyOf: {
          type: "object",
          properties: { flag: { type: "boolean" } },
          required: ["flag"],
        },
      },
      properties: {
        const: { type: "string" },
        anyOf: { type: "string" },
        flag: { type: "boolean" },
        default: { type: "number" },
      },
    };
    const [tool] = bridgeTools(
      [{ name: "c1_map_keys", description: "verifier #8", parameters: schema }],
      [],
    );
    expect(tool).toBeDefined();
    const dep = (tool!.inputSchema as { dependentSchemas?: Record<string, unknown> }).dependentSchemas;
    expect(dep).toHaveProperty("const");
    expect(dep).toHaveProperty("anyOf");
    const compiled = ajv2020.compile(tool!.inputSchema);
    expect(compiled({ const: "trigger", default: 1 })).toBe(true);
    expect(compiled({ const: "trigger" })).toBe(false);
    expect(compiled({ anyOf: "trigger", flag: true })).toBe(true);
    expect(compiled({ anyOf: "trigger" })).toBe(false);
  });
});
