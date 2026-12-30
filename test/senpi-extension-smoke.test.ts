// not Bend: exercise the installed host with a separately pinned, unpatched CLI.
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { afterEach, describe, expect, test } from "vitest";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const tempDirs: string[] = [];

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true });
});

function walkTsFiles(dir: string): string[] {
  const out: string[] = [];
  for (const name of readdirSync(dir)) {
    const full = join(dir, name);
    const st = statSync(full);
    if (st.isDirectory()) out.push(...walkTsFiles(full));
    else if (name.endsWith(".ts") || name.endsWith(".d.mts")) out.push(full);
  }
  return out;
}

function findSenpiCli(): string | undefined {
  for (const candidate of [
    join(ROOT, "test/host/node_modules/.bin/senpi"),
    join(homedir(), ".local/bin/senpi"),
    join(homedir(), ".vite-plus/bin/omo"),
    join(homedir(), ".local/bin/omo"),
  ]) {
    if (existsSync(candidate)) return candidate;
  }
  return undefined;
}

describe("standalone external package contract", () => {
  test("package.json has zero runtime deps and valid pi extension manifest", () => {
    const pkg = JSON.parse(readFileSync(join(ROOT, "package.json"), "utf8")) as {
      type?: string;
      dependencies?: Record<string, string>;
      keywords?: string[];
      pi?: { extensions?: string[] };
    };
    expect(pkg.type).toBe("module");
    expect(pkg.dependencies).toEqual({});
    expect(pkg.pi?.extensions).toEqual(["./src/index.ts"]);
    expect(pkg.keywords).toContain("pi-package");
  });

  test("src/ contains zero zod, zero ../../ internal Senpi imports, and zero internal tool-search service imports", () => {
    const files = walkTsFiles(join(ROOT, "src"));
    expect(files.length).toBeGreaterThan(20);
    for (const file of files) {
      const content = readFileSync(file, "utf8");
      expect(content, `zod import in ${file}`).not.toMatch(/from\s+["']zod["']/);
      expect(content, `parent ../.. import in ${file}`).not.toMatch(/from\s+["']\.\.\/\.\.\//);
      expect(content, `internal tool-search import in ${file}`).not.toContain(
        "getToolSearchServiceForExtension",
      );
    }
  });

  test("loads cleanly in real isolated senpi/omo CLI via --no-extensions -e and lists gemini-helium", () => {
    const cli = findSenpiCli();
    if (!cli) {
      throw new Error("Expected senpi or omo CLI binary locally for live smoke test");
    }
    const agentDir = mkdtempSync(join(tmpdir(), "senpi-ext-smoke-"));
    tempDirs.push(agentDir);
    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { enabled: true, authMethod: "gemini-api-key" } }),
    );
    // The host catalogue can include a built-in provider of the same name. Observe
    // our actual calls, not the presence/absence of a global model name.
    const entry = join(agentDir, "observe.ts");
    const observation = join(agentDir, "observed");
    writeFileSync(entry, `// not Bend: observe registration on the actual host API without logging settings.
import {appendFileSync} from "node:fs";
import activate from ${JSON.stringify(join(ROOT, "src/index.ts"))};
export default function observe(api) {
  const note = text => appendFileSync(${JSON.stringify(observation)}, text + "\\n");
  note("entered");
  activate(new Proxy(api, {get(host, key) {
    if (key !== "registerProvider") return Reflect.get(host, key);
    return (id, cfg) => {
      note(id);
      return host.registerProvider(id, cfg);
    };
  }}));
  note("returned");
}
`);
    const enabledRun = spawnSync(cli, ["--no-extensions", "-e", entry, "--list-models", "antigravity-acp"], {
      cwd: agentDir,
      encoding: "utf8",
      timeout: 30_000,
      env: {
        ...process.env,
        SENPI_CODING_AGENT_DIR: agentDir,
        OMO_CODING_AGENT_DIR: agentDir,
        PI_CODING_AGENT_DIR: agentDir,
        SENPI_ANTIGRAVITY_ACP_ENABLED: "true",
        SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED: "false",
        GEMINI_API_KEY: "dummy-test-key",
      },
    });
    const enabledOut = `${enabledRun.stdout ?? ""}\n${enabledRun.stderr ?? ""}`;
    expect(enabledRun.status, `CLI failed (${cli}):\n${enabledOut}`).toBe(0);
    expect(readFileSync(observation, "utf8").trim().split("\n")).toEqual(["entered", "antigravity-acp", "returned"]);
    writeFileSync(observation, "");
    expect(enabledOut).toContain("antigravity-acp");
    expect(enabledOut).toContain("gemini-helium");
    expect(enabledOut).toMatch(/1\.0M|1M|1048576|1,048,576/);

    writeFileSync(
      join(agentDir, "settings.json"),
      JSON.stringify({ antigravityAcpProvider: { enabled: false } }),
    );
    const disabledRun = spawnSync(cli, ["--no-extensions", "-e", entry, "--list-models", "antigravity-acp"], {
      cwd: agentDir,
      encoding: "utf8",
      timeout: 30_000,
      env: {
        ...process.env,
        SENPI_CODING_AGENT_DIR: agentDir,
        OMO_CODING_AGENT_DIR: agentDir,
        PI_CODING_AGENT_DIR: agentDir,
        SENPI_ANTIGRAVITY_ACP_ENABLED: "false",
        SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED: "false",
        GEMINI_API_KEY: "dummy-test-key",
      },
    });
    const disabledOut = `${disabledRun.stdout ?? ""}\n${disabledRun.stderr ?? ""}`;
    expect(disabledRun.status, `disabled CLI failed:\n${disabledOut}`).toBe(0);
    expect(disabledOut).not.toMatch(/antigravity-acp\s+gemini-/);
    expect(readFileSync(observation, "utf8").trim().split("\n")).toEqual(["entered", "returned"]);
  });
});
