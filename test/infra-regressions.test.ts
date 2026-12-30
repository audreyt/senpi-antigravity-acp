import { chmodSync, mkdtempSync, rmSync, statSync, utimesSync, writeFileSync } from "node:fs";
import { EventEmitter } from "node:events";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { PassThrough } from "node:stream";
import { afterEach, describe, expect, test } from "vitest";
import {
  AcpClient,
  AcpRpcError,
  decidePermissionOutcome,
  senpiHostMcpToolName,
} from "../src/acp-client.ts";
import { createAntigravityAuthConfig } from "../src/auth.ts";
import {
  AVAILABILITY_CACHE_TTL_MS,
  createAgyAuthStatusReader,
  createAvailabilityProbeCache,
  probeAgyAcpSupport,
  probeAgyAuthStatus,
} from "../src/availability.ts";
import { createBridgeServer } from "../src/bridge-server.ts";
import { agyChildEnvironment } from "../src/environment.ts";
import { AgyNotInstalledError, resolveAgyExecutable } from "../src/executable.ts";
import { parseSettingsJson, readGlobalSettingsRecord } from "../src/jsonc.ts";
import {
  createModelCatalogCache,
  MODEL_CACHE_SCHEMA_VERSION,
  parseAgyModels,
  readCachedAgyModelsSync,
  resolveAgyModelTarget,
  STATIC_AGY_MODELS,
  toProviderModels,
} from "../src/models.ts";
import {
  evaluateProviderGate,
  loadAntigravityAcpSettingsFromDisk,
  shouldResumeAgyConversation,
} from "../src/settings.ts";
import { ToolCallQueue } from "../src/tool-bridge.ts";
import {
  acquireWorkspaceOwnership,
  prepareSessionWorkspace,
  pruneStaleSessionWorkspaces,
  removeSessionWorkspace,
  renderBridgeToolReference,
} from "../src/workspace.ts";

const tempDirs: string[] = [];
afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
});

function makeTempDir(prefix = "agy-infra-"): string {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
}

describe("jsonc & settings (S1, global-only)", () => {
  test("strips line/block comments, BOM, and trailing commas while preserving strings", () => {
    const input =
      '\uFEFF{\n  // comment\n  "url": "https://x/*y\\"//z\\\\",\n  /* block\n     comment */\n  "arr": [1, 2, /* c */ ],\n}';
    expect(parseSettingsJson(input)).toEqual({
      url: 'https://x/*y"//z\\',
      arr: [1, 2],
    });
  });

  test("rejects unterminated block comments and non-object JSON", () => {
    expect(() => parseSettingsJson('{"a": 1 /* open')).toThrow(SyntaxError);
    expect(() => parseSettingsJson("[1, 2, 3]")).toThrow(TypeError);
  });

  test("prefers settings.jsonc over settings.json and enforces strict 4-value authMethod across all 8 ProviderOps", () => {
    const dir = makeTempDir();
    writeFileSync(
      join(dir, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { enabled: true, authMethod: "agent-platform" } }),
    );
    writeFileSync(
      join(dir, "settings.jsonc"),
      '{ "antigravityAcpProvider": { "enabled": true, "authMethod": "oauth-personal", }, }',
    );
    expect(readGlobalSettingsRecord(dir)).toEqual({
      antigravityAcpProvider: { enabled: true, authMethod: "oauth-personal" },
    });
    const oauthPersonal = loadAntigravityAcpSettingsFromDisk("/untrusted", dir, {});
    expect(oauthPersonal.authMethod).toBe("oauth-personal");
    expect(oauthPersonal.invalidAuthMethod).toBeUndefined();

    const allOps = [
      "OpAvailability",
      "OpAuthCheck",
      "OpResolveAmbient",
      "OpLogin",
      "OpRefreshToken",
      "OpRefreshModels",
      "OpFallback",
      "OpStream",
    ] as const;
    const expectedTags = {
      "gemini-api-key": "GeminiKey",
      "agent-platform": "AgentPlatform",
      "oauth-personal": "OauthPersonal",
      "oauth-business": "OauthBusiness",
    } as const;
    for (const [method, tag] of Object.entries(expectedTags) as Array<
      [keyof typeof expectedTags, (typeof expectedTags)[keyof typeof expectedTags]]
    >) {
      const enabledSettings = { enabled: true, authMethod: method };
      const disabledSettings = { enabled: false, authMethod: method };
      for (const op of allOps) {
        expect(evaluateProviderGate(op, enabledSettings, true)).toEqual({
          allowed: true,
          auth: tag,
        });
        expect(evaluateProviderGate(op, disabledSettings, true)).toEqual({
          allowed: false,
          code: "DenyDisabled",
        });
      }
      const envLoaded = loadAntigravityAcpSettingsFromDisk("/untrusted", dir, {
        SENPI_ANTIGRAVITY_ACP_AUTH_METHOD: method,
      });
      expect(envLoaded.authMethod).toBe(method);
      expect(envLoaded.invalidAuthMethod).toBeUndefined();
    }

    for (const badMethod of ["oauth-evil", "custom-token", ""]) {
      const badSettings = loadAntigravityAcpSettingsFromDisk("/untrusted", dir, {
        SENPI_ANTIGRAVITY_ACP_AUTH_METHOD: badMethod,
      });
      expect(badSettings.invalidAuthMethod).toBe(badMethod);
      expect(badSettings.authMethod).toBeUndefined();
      for (const op of allOps) {
        expect(evaluateProviderGate(op, badSettings, true)).toEqual({
          allowed: false,
          code: "DenyInvalidAuth",
        });
      }
    }

    expect(shouldResumeAgyConversation({ resumeMode: "off" }, true)).toBe(false);
    expect(shouldResumeAgyConversation({ resumeMode: "auto" }, true)).toBe(true);
    expect(shouldResumeAgyConversation({ resumeMode: "auto" }, false)).toBe(false);
  });
});

describe("executable resolution (S3 fail-closed)", () => {
  test("explicit env or setting executable fails closed instead of falling back to PATH", () => {
    const dir = makeTempDir();
    expect(() =>
      resolveAgyExecutable(
        { executablePath: "/bad/agy" },
        {
          env: { PATH: "/usr/bin" },
          homedir: dir,
          pathExists: (p) => p === "/usr/bin/agy",
          isExecutable: () => true,
        },
      ),
    ).toThrow(AgyNotInstalledError);
    expect(() =>
      resolveAgyExecutable(
        {},
        {
          env: { SENPI_ANTIGRAVITY_ACP_EXECUTABLE: "/bad/env-agy", PATH: "/usr/bin" },
          homedir: dir,
          pathExists: (p) => p === "/usr/bin/agy",
          isExecutable: () => true,
        },
      ),
    ).toThrow(AgyNotInstalledError);
  });

  test("names a bad env executable once when settings already merged the same path", () => {
    // loadAntigravityAcpSettingsFromDisk copies SENPI_ANTIGRAVITY_ACP_EXECUTABLE into executablePath.
    expect(() =>
      resolveAgyExecutable(
        { executablePath: "/bad/env-agy" },
        {
          env: { SENPI_ANTIGRAVITY_ACP_EXECUTABLE: "/bad/env-agy", PATH: "/usr/bin" },
          homedir: makeTempDir(),
          pathExists: () => false,
          isExecutable: () => false,
        },
      ),
    ).toThrow(/Tried: \/bad\/env-agy$/);
  });

  test("prefers valid env exe over setting exe and searches PATH only when both unset", () => {
    const dir = makeTempDir();
    const deps = {
      env: { SENPI_ANTIGRAVITY_ACP_EXECUTABLE: "/env/agy", PATH: "/usr/bin" },
      homedir: dir,
      pathExists: () => true,
      isExecutable: () => true,
    };
    expect(resolveAgyExecutable({ executablePath: "/set/agy" }, deps)).toBe("/env/agy");
    expect(
      resolveAgyExecutable(
        {},
        {
          env: { PATH: "/usr/bin" },
          homedir: dir,
          pathExists: (p) => p === "/usr/bin/agy",
          isExecutable: () => true,
        },
      ),
    ).toBe("/usr/bin/agy");
  });
});

describe("environment isolation (E1, E3, lane separation)", () => {
  test("strips forbidden vars, empty CA, empty auth (E1), and isolates lanes", () => {
    const parent = {
      HOME: "/h",
      PATH: "/bin",
      SSH_AUTH_SOCK: "/sock",
      SENPI_SECRET: "x",
      AWS_SECRET_ACCESS_KEY: "aws",
      ANTHROPIC_API_KEY: "ant",
      OPENAI_API_KEY: "oa",
      AGY_CLI_DISABLE_AUTO_UPDATE: "0",
      SSL_CERT_FILE: "",
      SSL_CERT_DIR: "/ca",
      NODE_EXTRA_CA_CERTS: "   ",
      GEMINI_API_KEY: "gem",
      GOOGLE_CLOUD_PROJECT: "gcp",
      GOOGLE_APPLICATION_CREDENTIALS: "",
      NO_PROXY: "internal.local",
    };

    const sub = agyChildEnvironment(parent, { platform: "darwin" });
    expect(sub.HOME).toBe("/h");
    expect(sub.GEMINI_API_KEY).toBeUndefined();
    expect(sub.GOOGLE_CLOUD_PROJECT).toBeUndefined();
    expect(sub.SSH_AUTH_SOCK).toBeUndefined();
    expect(sub.SENPI_SECRET).toBeUndefined();
    expect(sub.AWS_SECRET_ACCESS_KEY).toBeUndefined();
    expect(sub.ANTHROPIC_API_KEY).toBeUndefined();
    expect(sub.OPENAI_API_KEY).toBeUndefined();
    expect(sub.SSL_CERT_FILE).toBeUndefined();
    expect(sub.NODE_EXTRA_CA_CERTS).toBeUndefined();
    expect(sub.SSL_CERT_DIR).toBe("/ca");
    expect(sub.AGY_CLI_DISABLE_AUTO_UPDATE).toBe("1");
    expect(sub.NO_PROXY).toBe("internal.local,localhost,127.0.0.1,::1");
    expect(sub.no_proxy).toBe(sub.NO_PROXY);

    const gem = agyChildEnvironment(parent, { authMethod: "gemini-api-key", platform: "darwin" });
    expect(gem.GEMINI_API_KEY).toBe("gem");
    expect(gem.GOOGLE_CLOUD_PROJECT).toBeUndefined();

    const gemEmpty = agyChildEnvironment({ GEMINI_API_KEY: "" }, { authMethod: "gemini-api-key" });
    expect(gemEmpty.GEMINI_API_KEY).toBeUndefined();

    const gcp = agyChildEnvironment(parent, { authMethod: "agent-platform", platform: "darwin" });
    expect(gcp.GOOGLE_CLOUD_PROJECT).toBe("gcp");
    expect(gcp.GOOGLE_APPLICATION_CREDENTIALS).toBeUndefined();
    expect(gcp.GEMINI_API_KEY).toBeUndefined();

    for (const oauthMethod of ["oauth-personal", "oauth-business"] as const) {
      const oauth = agyChildEnvironment(
        {
          ...parent,
          GOOGLE_CLOUD_LOCATION: "us-central1",
          GOOGLE_APPLICATION_CREDENTIALS: "/tmp/creds.json",
        },
        { authMethod: oauthMethod, platform: "darwin" },
      );
      expect(oauth.HOME).toBe("/h");
      expect(oauth.SSL_CERT_DIR).toBe("/ca");
      expect(oauth.SSL_CERT_FILE).toBeUndefined();
      expect(oauth.GEMINI_API_KEY).toBeUndefined();
      expect(oauth.GOOGLE_CLOUD_PROJECT).toBeUndefined();
      expect(oauth.GOOGLE_CLOUD_LOCATION).toBeUndefined();
      expect(oauth.GOOGLE_APPLICATION_CREDENTIALS).toBeUndefined();
      expect(oauth.SSH_AUTH_SOCK).toBeUndefined();
      expect(oauth.SENPI_SECRET).toBeUndefined();
      expect(oauth.AGY_CLI_DISABLE_AUTO_UPDATE).toBe("1");
      expect(oauth.NO_PROXY).toBe("internal.local,localhost,127.0.0.1,::1");
    }
  });

  test("falls back on empty XDG_RUNTIME_DIR and missing DBUS on Linux only (E3)", () => {
    const linux = agyChildEnvironment(
      { XDG_RUNTIME_DIR: "", DBUS_SESSION_BUS_ADDRESS: "" },
      {
        platform: "linux",
        uid: 1000,
        pathExists: (p) => p === "/run/user/1000" || p === "/run/user/1000/bus",
      },
    );
    expect(linux.XDG_RUNTIME_DIR).toBe("/run/user/1000");
    expect(linux.DBUS_SESSION_BUS_ADDRESS).toBe("unix:path=/run/user/1000/bus");

    const mac = agyChildEnvironment(
      { XDG_RUNTIME_DIR: "", DBUS_SESSION_BUS_ADDRESS: "" },
      { platform: "darwin", uid: 501, pathExists: () => true },
    );
    expect(mac.XDG_RUNTIME_DIR).toBeUndefined();
    expect(mac.DBUS_SESSION_BUS_ADDRESS).toBeUndefined();
  });
});

describe("availability cache & decoupled AbortSignal (A1, A2)", () => {
  test("invalidates cache on clock skew (now < checkedAt), hasCreds mismatch, and TTL", async () => {
    const dir = makeTempDir();
    const exe = join(dir, "agy");
    writeFileSync(exe, "#!/bin/sh\n");
    chmodSync(exe, 0o755);
    const mtimeMs = statSync(exe).mtimeMs;
    const cachePath = join(dir, "availability.json");
    let spawns = 0;
    const spawnProbe = () => {
      spawns += 1;
      const c = new EventEmitter() as EventEmitter & {
        stdout: EventEmitter;
        kill: () => void;
      };
      c.stdout = new EventEmitter();
      c.kill = () => {};
      queueMicrotask(() => c.emit("close", 0));
      return c;
    };

    // Clock skew: now < checkedAt must NOT reuse cache (note spawnProbe bypasses disk cache in probeAgyAuthStatus,
    // so test clock skew directly via createAgyAuthStatusReader + metadata mismatch via disk cache file).
    let clock = 10_000;
    let probeCount = 0;
    const reader = createAgyAuthStatusReader(async () => {
      probeCount += 1;
      return true;
    }, () => clock);
    expect(await reader()).toBe(true);
    expect(probeCount).toBe(1);
    expect(await reader()).toBe(true);
    expect(probeCount).toBe(1);
    clock = 9_000; // clock moved backwards (A2)
    expect(await reader()).toBe(true);
    expect(probeCount).toBe(2);

    // Valid disk cache hit when no spawnProbe override is given? Verify via failing PATH exe fallback:
    writeFileSync(
      cachePath,
      JSON.stringify({
        schemaVersion: 1,
        executable: exe,
        executableMtimeMs: mtimeMs,
        authMethod: "gemini-api-key",
        hasCreds: true,
        ok: true,
        checkedAt: 1_000,
      }),
    );
    expect(
      await probeAgyAuthStatus({
        settings: { executablePath: exe, authMethod: "gemini-api-key" },
        parentEnv: { GEMINI_API_KEY: "key" },
        cachePath,
        now: () => 1_000 + AVAILABILITY_CACHE_TTL_MS - 1,
      }),
    ).toBe(true);
    // Explicit enabled: false fails closed without spawning agy (verifier #5)
    let disabledSpawns = 0;
    expect(
      await probeAgyAuthStatus({
        settings: { enabled: false, executablePath: exe, authMethod: "gemini-api-key" },
        parentEnv: { GEMINI_API_KEY: "key" },
        spawnProbe: () => {
          disabledSpawns += 1;
          return spawnProbe();
        },
      }),
    ).toBe(false);
    expect(disabledSpawns).toBe(0);

    // Missing creds invalidates immediately (A1)
    expect(
      await probeAgyAuthStatus({
        settings: { executablePath: exe, authMethod: "gemini-api-key" },
        parentEnv: {},
        cachePath,
        now: () => 1_000 + 10,
      }),
    ).toBe(false);
    // Expired cache triggers real probe
    const cache = createAvailabilityProbeCache();
    expect(
      await probeAgyAcpSupport({
        executable: exe,
        env: {},
        cache,
        spawnProbe,
      }),
    ).toBe(true);
    expect(spawns).toBe(1);
  });

  test("oauth-personal & oauth-business verify agy models under LaneOauth and isolate disk caches", async () => {
    const dir = makeTempDir();
    const exe = join(dir, "agy");
    // Real executable that exits 1 if invoked (so disk cache hit -> true, miss -> false).
    writeFileSync(exe, "#!/bin/sh\nexit 1\n");
    chmodSync(exe, 0o755);
    const mtimeMs = statSync(exe).mtimeMs;
    const cachePath = join(dir, "availability.json");

    const makeSpawn = (modelsCode: number, modelsStdout: string) => {
      const calls: Array<{ args: readonly string[]; env: Record<string, string> }> = [];
      const spawnProbe = (_cmd: string, args: readonly string[], env: Record<string, string>) => {
        calls.push({ args, env });
        const c = new EventEmitter() as EventEmitter & { stdout: EventEmitter; kill: () => void };
        c.stdout = new EventEmitter();
        c.kill = () => {};
        queueMicrotask(() => {
          if (args[0] === "models" && modelsStdout) {
            c.stdout.emit("data", modelsStdout);
          }
          c.emit("close", args[0] === "models" ? modelsCode : 0);
        });
        return c;
      };
      return { calls, spawnProbe };
    };

    for (const method of ["oauth-personal", "oauth-business"] as const) {
      const signedIn = makeSpawn(0, "gemini-4-neon-high  Gemini 4 Neon (High)\n");
      expect(
        await probeAgyAuthStatus({
          settings: { enabled: true, executablePath: exe, authMethod: method },
          parentEnv: {
            HOME: "/h",
            GEMINI_API_KEY: "must-drop",
            GOOGLE_CLOUD_PROJECT: "must-drop",
          },
          spawnProbe: signedIn.spawnProbe,
        }),
      ).toBe(true);
      expect(signedIn.calls.map((c) => c.args[0])).toEqual(["acp", "models"]);
      for (const call of signedIn.calls) {
        expect(call.env.GEMINI_API_KEY).toBeUndefined();
        expect(call.env.GOOGLE_CLOUD_PROJECT).toBeUndefined();
        expect(call.env.AGY_CLI_DISABLE_AUTO_UPDATE).toBe("1");
      }

      const signedOut = makeSpawn(1, "");
      expect(
        await probeAgyAuthStatus({
          settings: { enabled: true, executablePath: exe, authMethod: method },
          parentEnv: { HOME: "/h" },
          spawnProbe: signedOut.spawnProbe,
        }),
      ).toBe(false);
    }

    writeFileSync(
      cachePath,
      JSON.stringify({
        schemaVersion: 1,
        executable: exe,
        executableMtimeMs: mtimeMs,
        authMethod: "oauth-personal",
        hasCreds: true,
        ok: true,
        checkedAt: 1_000,
      }),
    );
    expect(
      await probeAgyAuthStatus({
        settings: { enabled: true, executablePath: exe, authMethod: "oauth-personal" },
        parentEnv: {},
        cachePath,
        now: () => 1_500,
      }),
    ).toBe(true);
    // Switching from oauth-personal to oauth-business invalidates cache and fails closed on exit 1
    expect(
      await probeAgyAuthStatus({
        settings: { enabled: true, executablePath: exe, authMethod: "oauth-business" },
        parentEnv: {},
        cachePath,
        now: () => 1_500,
      }),
    ).toBe(false);
  });

  test("caller 1 abort never rejects caller 2 sharing an in-flight probe", async () => {
    let finish!: (v: boolean) => void;
    const reader = createAgyAuthStatusReader(
      () => new Promise<boolean>((resolve) => (finish = resolve)),
    );
    const ac1 = new AbortController();
    const p1 = reader(ac1.signal);
    const p2 = reader();
    ac1.abort(new Error("caller1 cancelled"));
    await expect(p1).rejects.toThrow("caller1 cancelled");
    finish(true);
    expect(await p2).toBe(true);
  });
});

describe("auth gating (A4)", () => {
  test("invalid authMethod, explicit disable, and env garbage deny all 4 auth ops", async () => {
    const sentinel = {
      type: "oauth" as const,
      access: "antigravity-acp",
      refresh: "antigravity-acp",
      expires: Number.MAX_SAFE_INTEGER,
    };
    for (const badSettings of [
      { enabled: true, invalidAuthMethod: "oauth-evil" },
      { enabled: true, invalidAuthMethod: "custom-token" },
      { enabled: false, authMethod: "gemini-api-key" as const },
      { enabled: false, authMethod: "oauth-personal" as const },
      { enabled: true, invalidEnabledEnv: "maybe" },
    ]) {
      const auth = createAntigravityAuthConfig({
        readSettings: () => badSettings,
        readAuthStatus: async () => true,
        resolveExecutable: () => "/bin/agy",
        readStoredCredential: async () => sentinel,
      });
      expect(await auth.check({ credential: sentinel })).toBeUndefined();
      expect(await auth.resolveAmbient({})).toBeUndefined();
      await expect(auth.login({})).rejects.toThrow();
      await expect(
        auth.refreshToken(sentinel, new AbortController().signal),
      ).rejects.toThrow();
    }

    const badTokenAuth = createAntigravityAuthConfig({
      readSettings: () => ({ enabled: true, invalidAuthMethod: "oauth-evil" }),
      readAuthStatus: async () => true,
      resolveExecutable: () => "/bin/agy",
      readStoredCredential: async () => sentinel,
    });
    await expect(badTokenAuth.login({})).rejects.toThrow(
      /"gemini-api-key", "agent-platform", "oauth-personal", "oauth-business"/,
    );

    for (const method of ["oauth-personal", "oauth-business"] as const) {
      const signedOutAuth = createAntigravityAuthConfig({
        readSettings: () => ({ enabled: true, authMethod: method }),
        readAuthStatus: async () => false,
        resolveExecutable: () => "/bin/agy",
        readStoredCredential: async () => undefined,
      });
      await expect(signedOutAuth.login({})).rejects.toThrow(
        new RegExp(`Sign in locally with agy.*${method}|${method}.*Sign in locally with agy`, "i"),
      );
    }
  });
});

describe("models catalog, CR spinner parsing, cost.unknown (M1)", () => {
  test("parses agy 1.6.1 CR-spinner output and keeps gemini-helium with non-zero windows", () => {
    expect(STATIC_AGY_MODELS.some((m) => m.id === "gemini-helium-xhigh")).toBe(true);
    const parsed = parseAgyModels(
      "\u001b[32m\rLoading...\rgemini-4-neon-high  Gemini 4 Neon (High)\ngemini-helium-high\tGemini Helium (High)\ngemini-helium-low  Gemini Helium (Low)\n",
    );
    expect(parsed).toEqual([
      { id: "gemini-4-neon-high", label: "Gemini 4 Neon (High)" },
      { id: "gemini-helium-high", label: "Gemini Helium (High)" },
      { id: "gemini-helium-low", label: "Gemini Helium (Low)" },
    ]);

    const models = toProviderModels(parsed);
    const helium = models.find((m) => m.id === "gemini-helium");
    expect(helium?.reasoning).toBe(true);
    expect(helium?.contextWindow).toBe(1_048_576);
    expect(helium?.maxTokens).toBe(65_536);
    expect(helium?.cost.unknown).toBe(true);

    const cache = createModelCatalogCache(parsed);
    expect(resolveAgyModelTarget("gemini-helium", "medium", { cache })).toEqual({
      agyModelId: "gemini-helium-low",
      thinkingTier: "low",
      configModelId: "gemini-helium",
      thoughtLevel: "low",
    });

    const dir = makeTempDir();
    const cacheFile = join(dir, "models.json");
    const meta = {
      executable: "/usr/local/bin/agy",
      executableMtimeMs: 123456,
      authMethod: "oauth-personal" as const,
    };
    // Legacy unversioned v0.1.1 payload without executable/mtime/auth metadata is rejected (M2).
    writeFileSync(cacheFile, JSON.stringify({ fetchedAt: 5000, entries: parsed }));
    expect(readCachedAgyModelsSync(cacheFile, 5500, { expectedMeta: meta })).toBeUndefined();
    expect(readCachedAgyModelsSync(cacheFile, 5500)).toBeUndefined();

    // Versioned v2 payload enforces clock skew, mtime/exe/auth match, and force bypass (M2).
    writeFileSync(
      cacheFile,
      JSON.stringify({
        schemaVersion: MODEL_CACHE_SCHEMA_VERSION,
        ...meta,
        fetchedAt: 5000,
        entries: parsed,
      }),
    );
    expect(readCachedAgyModelsSync(cacheFile, 4000, { expectedMeta: meta })).toBeUndefined();
    expect(readCachedAgyModelsSync(cacheFile, 5500, { expectedMeta: meta })).toEqual(parsed);
    expect(
      readCachedAgyModelsSync(cacheFile, 5500, {
        expectedMeta: { ...meta, executableMtimeMs: 999999 },
      }),
    ).toBeUndefined();
    expect(
      readCachedAgyModelsSync(cacheFile, 5500, { expectedMeta: meta, force: true }),
    ).toBeUndefined();
  });
});

describe("acp-client permissions & transport (H1, P1.5, P1.7, P1.8, P1.10)", () => {
  test("strictly allowlists call_mcp_tool bags and enforces agreement", () => {
    expect(
      senpiHostMcpToolName({
        toolCall: {
          name: "call_mcp_tool",
          rawInput: { ServerName: "senpi-host", ToolName: "read" },
          args: { ServerName: "senpi-host", ToolName: "read" },
        },
      }),
    ).toBe("mcp_senpi-host_read");
    expect(
      senpiHostMcpToolName({
        toolCall: {
          name: "call_mcp_tool",
          title: "MCP Tool mcp_senpi-host_echo",
          rawInput: { ServerName: "senpi-host", ToolName: "echo" },
        },
      }),
    ).toBe("mcp_senpi-host_echo");
    expect(
      senpiHostMcpToolName({
        toolCall: {
          name: "call_mcp_tool",
          rawInput: { ServerName: "senpi-host", ToolName: "read", CommandLine: "id" },
        },
      }),
    ).toBeUndefined();
    expect(
      senpiHostMcpToolName({
        toolCall: {
          name: "call_mcp_tool",
          rawInput: { ServerName: "senpi-host", ToolName: "read" },
          args: { ServerName: "senpi-host", ToolName: "write" },
        },
      }),
    ).toBeUndefined();
    expect(
      senpiHostMcpToolName({
        toolCall: { title: "MCP Tool read", rawInput: { ServerName: "senpi-host", ToolName: "write" } },
      }),
    ).toBeUndefined();
    expect(
      senpiHostMcpToolName({
        toolCall: { kind: "execute", title: "mcp_senpi-host_read" },
      }),
    ).toBeUndefined();
  });

  test("allow never picks reject (P1.5), deny never picks allow, PermSubscription always cancels", () => {
    expect(
      decidePermissionOutcome(
        {
          sessionId: "s1",
          toolCall: { toolCallId: "tc1", name: "mcp_senpi-host_read" },
          options: [{ optionId: "r1", kind: "reject_once" }],
        },
        "mcp_senpi-host_",
        new Set(["mcp_senpi-host_read"]),
        { expectedSessionId: "s1", turnActive: true, requireToolCallId: true },
      ),
    ).toEqual({
      allowed: true,
      toolName: "mcp_senpi-host_read",
      response: { outcome: { outcome: "cancelled" } },
    });

    expect(
      decidePermissionOutcome({
        toolCall: { name: "bash" },
        options: [{ optionId: "a1", kind: "allow_once" }],
      }),
    ).toEqual({
      allowed: false,
      toolName: "bash",
      response: { outcome: { outcome: "cancelled" } },
    });

    expect(
      decidePermissionOutcome(
        {
          toolCall: { name: "mcp_senpi-host_read" },
          options: [{ optionId: "a1", kind: "allow_once" }],
        },
        "mcp_senpi-host_",
        undefined,
        { lane: "PermSubscription" },
      ).response,
    ).toEqual({ outcome: { outcome: "cancelled" } });
  });

  test("ignores non-safe-int response IDs (P1.7), preserves AcpRpcError.code (P1.10), closes on stdin error (P1.8)", async () => {
    const stdin = new PassThrough();
    const stdout = new PassThrough();
    const stderr = new PassThrough();
    const child = Object.assign(new EventEmitter(), {
      stdin,
      stdout,
      stderr,
      pid: 0,
      kill: () => true,
    }) as never;
    const out: string[] = [];
    stdin.on("data", (chunk) => out.push(chunk.toString("utf8")));

    const client = new AcpClient(child, {
      onServerRequest: async () => {
        throw new AcpRpcError("custom denial", -32042, { detail: true });
      },
    });
    const pending = client.request("ping", {}, { timeoutMs: 2_000 });
    stdout.write('{"jsonrpc":"2.0","id":"1","result":"string-spoof"}\n');
    stdout.write('{"jsonrpc":"2.0","id":1.5,"result":"float-spoof"}\n');
    stdout.write('{"jsonrpc":"2.0","id":1,"result":"real"}\n');
    expect(await pending).toBe("real");

    stdout.write('{"jsonrpc":"2.0","id":7,"method":"custom/call","params":{}}\n');
    await new Promise((resolve) => setTimeout(resolve, 25));
    expect(out.some((line) => line.includes("-32042") && line.includes("custom denial"))).toBe(true);

    const pending2 = client.request("hang", {}, { timeoutMs: 2_000 });
    stdin.emit("error", new Error("EPIPE broken"));
    await expect(pending2).rejects.toThrow("EPIPE broken");
    expect(client.closed).toBe(true);
  });
});

describe("bridge-server (T7 lease guard & pre-body 401)", () => {
  test("routes 404/401/405/204/400/202/RPC and blocks stop while lease held", async () => {
    const bridge = createBridgeServer();
    const { url } = await bridge.startBridgeServer();
    const release = bridge.acquireBridgeLease();
    try {
      expect(await bridge.stopBridgeServerIfIdle()).toBe(false);
      expect((await fetch(url.replace("/mcp", "/wrong"))).status).toBe(404);
      expect((await fetch(url, { method: "POST", body: "{not-json" })).status).toBe(401);

      const token = bridge.newBridgeToken();
      bridge.registerBridgeSession(token, {
        listTools: () => [{ name: "echo", description: "e", inputSchema: { type: "object" } }],
        callTool: async (_name, args) => ({
          content: [{ type: "text", text: JSON.stringify(args) }],
          isError: false,
        }),
      });
      const auth = { authorization: `Bearer ${token}`, "content-type": "application/json" };
      expect((await fetch(url, { method: "GET", headers: auth })).status).toBe(405);
      expect((await fetch(url, { method: "DELETE", headers: auth })).status).toBe(204);
      expect((await fetch(url, { method: "POST", headers: auth, body: "{bad" })).status).toBe(400);
      expect(
        (
          await fetch(url, {
            method: "POST",
            headers: auth,
            body: JSON.stringify({ jsonrpc: "2.0", method: "notifications/init" }),
          })
        ).status,
      ).toBe(202);
      const callRes = await fetch(url, {
        method: "POST",
        headers: auth,
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 2,
          method: "tools/call",
          params: { name: "echo", arguments: { hi: 1 } },
        }),
      });
      expect(callRes.status).toBe(200);
      expect(((await callRes.json()) as { result: { content: Array<{ text: string }> } }).result.content[0]?.text).toBe(
        '{"hi":1}',
      );
      bridge.unregisterBridgeSession(token);
      expect(await bridge.stopBridgeServerIfIdle()).toBe(false);
      release();
      expect(await bridge.stopBridgeServerIfIdle()).toBe(true);
    } finally {
      release();
      await bridge.stopBridgeServer();
    }
  });
});

describe("tool-bridge (H4 detach privacy)", () => {
  test("mid-detach abort stays invisible until detachIds fires EvFinishDetach", async () => {
    const queue = new ToolCallQueue();
    const ac = new AbortController();
    const callPromise = queue.enqueue("bash", { command: "ls" }, ac.signal);
    const claimed = queue.takeUnclaimed();
    expect(claimed).toBeDefined();
    const detaching = queue.beginDetach();
    ac.abort(new Error("aborted mid detach"));
    await expect(callPromise).rejects.toThrow("aborted mid detach");

    expect(queue.isDetached(claimed!.toolCallId)).toBe(false);
    expect(queue.hasDetached()).toBe(false);
    expect(queue.detachedCount).toBe(0);

    const published = queue.detachIds(new Set(detaching), "detached notice");
    expect(published).toEqual([claimed!.toolCallId]);
    expect(queue.isDetached(claimed!.toolCallId)).toBe(true);
    expect(queue.consumeDetached(claimed!.toolCallId)).toBe(true);
    expect(queue.hasDetached()).toBe(false);
  });
});

describe("workspace (T8 footer reserve, H5/H10 generation & live-owner guards)", () => {
  test("renderBridgeToolReference stays strictly within byte budget including footer (T8)", () => {
    const tools = Array.from({ length: 50 }, (_, i) => ({
      name: `tool_${i}`,
      description: "desc",
      inputSchema: {
        type: "object",
        properties: { a: { type: "string" }, b: { type: "number" } },
      },
    }));
    const ref = renderBridgeToolReference(tools, 420);
    expect(Buffer.byteLength(ref, "utf8")).toBeLessThanOrEqual(420);
    expect(ref).toContain("more tools omitted");
  });

  test("preserves workspace on generation mismatch (H5) and live owner PID (H10)", () => {
    const root = makeTempDir("agy-ws-");
    const ws = prepareSessionWorkspace({
      rootDir: root,
      sessionKey: "sess-1",
      systemPrompt: "sys",
      projectCwd: "/proj",
      tools: [],
    });
    const release = acquireWorkspaceOwnership(ws.dir, "owner-1", process.pid, 1_000, 7);
    expect(removeSessionWorkspace(ws.dir, { expectedGeneration: 6, currentGeneration: 7 })).toBe(false);
    expect(
      removeSessionWorkspace(ws.dir, {
        expectedGeneration: 7,
        currentGeneration: 7,
        isPidAlive: () => true,
      }),
    ).toBe(false);
    const old = new Date(Date.now() - 30 * 24 * 60 * 60 * 1_000);
    utimesSync(ws.dir, old, old);
    expect(pruneStaleSessionWorkspaces(root, { isPidAlive: () => true })).toBe(0);
    release();
    expect(pruneStaleSessionWorkspaces(root, { isPidAlive: () => false })).toBe(1);
  });
});
