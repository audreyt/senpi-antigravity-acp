import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { afterEach, describe, expect, test } from "vitest";
import { evaluateProviderGate, loadAntigravityAcpSettingsFromDisk } from "../src/settings.ts";
import { loadSubscriptionSettings } from "../src/subscription-settings.ts";

const roots: string[] = [];
afterEach(() => {
  for (const root of roots.splice(0)) rmSync(root, { recursive: true, force: true });
});

function directory(): string {
  const root = mkdtempSync(join(tmpdir(), "agy-sub-settings-"));
  roots.push(root);
  return root;
}

describe("subscription delegation opt-in & global-only isolation", () => {
  test("ignores project opt-in and the API provider enabled flag", () => {
    const root = directory();
    const project = directory();
    mkdirSync(join(project, ".senpi"));
    writeFileSync(
      join(project, ".senpi", "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: { enabled: true, subscription: { enabled: true } },
      }),
    );
    mkdirSync(join(root, ".senpi"));
    writeFileSync(
      join(root, ".senpi", "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: { enabled: true, subscription: { enabled: true } },
      }),
    );
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { enabled: true } }),
    );
    expect(loadSubscriptionSettings(root, {})).toEqual({});
    expect(loadAntigravityAcpSettingsFromDisk(project, root, {}).enabled).toBe(true);
  });

  test.each([
    ["true", true],
    ["TRUE", true],
    ["True", true],
    [" 1 ", true],
    ["false", false],
    ["0", false],
    ["yes", false],
    ["on", false],
    ["maybe", false],
    ["garbage", false],
    ["   ", false],
    ["", false],
  ] as const)("subscription env opt-in %j fails closed to %s (S1)", (value, expected) => {
    const root = directory();
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: { subscription: { enabled: true } },
      }),
    );
    const parsed = loadSubscriptionSettings(root, {
      SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED: value,
    });
    expect(parsed.enabled).toBe(expected);
  });

  test.each(["yes", "on", "2", "garbage", "   ", ""])(
    "provider env bool %j fails closed across all 8 ops (S1)",
    (badVal) => {
      const root = directory();
      writeFileSync(
        join(root, "settings.json"),
        JSON.stringify({ antigravityAcpProvider: { enabled: true } }),
      );
      const settings = loadAntigravityAcpSettingsFromDisk(root, root, {
        SENPI_ANTIGRAVITY_ACP_ENABLED: badVal,
      });
      expect(settings.invalidEnabledEnv).toBe(badVal);
      for (const op of [
        "OpAvailability",
        "OpAuthCheck",
        "OpResolveAmbient",
        "OpLogin",
        "OpRefreshToken",
        "OpRefreshModels",
        "OpFallback",
        "OpStream",
      ] as const) {
        const verdict = evaluateProviderGate(op, settings, true);
        expect(verdict).toEqual({ allowed: false, code: "DenyEnvGarbage" });
      }
    },
  );

  test("prefers global settings.jsonc over stale settings.json and ignores project jsonc", () => {
    const root = directory();
    mkdirSync(join(root, ".senpi"));
    writeFileSync(
      join(root, ".senpi", "settings.jsonc"),
      `// untrusted project override\n{ "antigravityAcpProvider": { "subscription": { "enabled": true, }, }, }\n`,
    );
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { subscription: { enabled: true } } }),
    );
    writeFileSync(
      join(root, "settings.jsonc"),
      `// active jsonc disables delegation\n{ "antigravityAcpProvider": { "subscription": { "enabled": false, }, }, }\n`,
    );
    expect(loadSubscriptionSettings(root, {})).toEqual({ enabled: false });

    writeFileSync(
      join(root, "settings.jsonc"),
      `/* active jsonc enables delegation */\n{ "antigravityAcpProvider": { "subscription": { "enabled": true, }, }, }\n`,
    );
    expect(loadSubscriptionSettings(root, {})).toEqual({ enabled: true });
  });

  test.each(["true", 1, null])("reports non-boolean subscription.enabled %j instead of ignoring it", (value) => {
    const root = directory();
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { subscription: { enabled: value } } }),
    );
    expect(loadSubscriptionSettings(root, {})).toEqual({
      invalidEnabledSetting: JSON.stringify(value),
    });
  });

  test("unreadable or invalid global settings cannot opt in", () => {
    const root = directory();
    writeFileSync(join(root, "settings.jsonc"), "{ \"antigravityAcpProvider\": { /* unterminated");
    expect(loadSubscriptionSettings(root, {})).toEqual({});
  });

  test("provider disable or invalid authMethod does not interfere with explicit subscription opt-in", () => {
    const root = directory();
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: {
          enabled: false,
          authMethod: "unsupported",
          subscription: { enabled: true },
        },
      }),
    );
    expect(loadSubscriptionSettings(root, {})).toEqual({ enabled: true });
    const provider = loadAntigravityAcpSettingsFromDisk(root, root, {});
    expect(evaluateProviderGate("OpStream", provider, true).allowed).toBe(false);
  });

  test.each([
    [1, { enabled: true, timeoutMinutes: 1 }],
    [30, { enabled: true, timeoutMinutes: 30 }],
    [120, { enabled: true, timeoutMinutes: 120 }],
    [0, { enabled: true, invalidTimeoutMinutes: "0" }],
    [-5, { enabled: true, invalidTimeoutMinutes: "-5" }],
    [121, { enabled: true, invalidTimeoutMinutes: "121" }],
    ["20", { enabled: true, invalidTimeoutMinutes: '"20"' }],
    [null, { enabled: true, invalidTimeoutMinutes: "null" }],
  ] as const)("subscription.timeoutMinutes %j loads as %j", (value, expected) => {
    const root = directory();
    writeFileSync(
      join(root, "settings.json"),
      JSON.stringify({
        antigravityAcpProvider: { subscription: { enabled: true, timeoutMinutes: value } },
      }),
    );
    expect(loadSubscriptionSettings(root, {})).toEqual(expected);
  });
});
