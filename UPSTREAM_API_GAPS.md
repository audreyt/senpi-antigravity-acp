# Upstream `code-yeongyu/senpi` Extension API Gaps

Ready-to-file report of the 4 extension API gaps encountered when packaging `antigravity-acp` as a standalone external extension (audited against `code-yeongyu/senpi` `origin/main` `45359041c7` / `v2026.12.24-4` and PR #7440 `0d04f966b0`).

---

## 1. `ProviderConfig.localOnly` is dropped during composition

- **Severity:** Metadata-only gap (no runtime enforcement)
- **Evidence:**
  - Accepted on `ProviderConfig.localOnly` (`packages/coding-agent/src/core/extensions/types.ts:3899`)
  - Accepted on `ProviderConfigInput.localOnly` (`packages/coding-agent/src/core/provider-composer.ts:156`)
  - **NOT** copied onto the composed `Provider` (`packages/coding-agent/src/core/provider-composer.ts:696-745`)
  - Absent from `packages/ai/src/` and unread anywhere (see `senpi#5028`)
  - Affects built-in local providers as well (`anthropic-subscription`, `cursor-cli-oauth`).
- **Local workaround (`src/index.ts`):** Still pass `localOnly: true` in `pi.registerProvider(...)`; no runtime change occurs until upstream wires it.
- **Proposed upstream fix:** Copy `localOnly` onto the composed `Provider` in `provider-composer.ts` and honor it in remote/worker routing so local subprocess providers are never dispatched remotely.

## 2. Missing `pi.getToolSearchCatalog()` on `ExtensionAPI`

- **Severity:** Real API gap (no public equivalent)
- **Evidence:**
  - `ToolDefinition` exposes `exposure: "search"`, `searchText`, `searchKeywords`, `searchGroup`, and `allowLazyActivation` (`packages/coding-agent/src/core/extensions/types.ts:1320-1335`).
  - However, `pi.getToolSearchCatalog()` does not exist anywhere in `code-yeongyu/senpi` `origin/main`.
  - Built-in PR #7440 (`tool-search.ts:3`) imported internal `getToolSearchServiceForExtension` from `../tool-search/service.ts`, which is not exported to external extensions.
- **Local workaround (`src/tool-search.ts`):** Optionally read `pi.getToolSearchCatalog?.()` if a host provides it, and otherwise fall back strictly to public `pi.getAllTools()` metadata (`tool.searchGroup`, `tool.namespace.name`, and MCP `tool.label` prefix), with zero internal Senpi imports.
- **Proposed upstream fix:** Add `getToolSearchCatalog?(): readonly { name: string; source: string; group?: string }[]` (or equivalent `ToolSearchCatalogEntry[]`) to `ExtensionAPI`.

## 3. Missing global-only settings helper / unexported JSONC parser

- **Severity:** Real API gap (security-sensitive)
- **Evidence:**
  - `pi.getSettings()` (`packages/coding-agent/src/core/extensions/types.ts:3613`) returns **merged global + project** settings, which is unsafe for `enabled` and `executablePath` because untrusted repositories must not enable subprocess providers or override executables (`senpi#6362`).
  - Built-in PR #7440 (`settings.ts:2-3`) imported internal `parseSettingsJson` (`../../../settings-json.ts`) and `resolveSettingsSource` (`../../../settings-manager.ts`), neither of which is exported from `@code-yeongyu/senpi` or any subpath module.
- **Local workaround (`src/jsonc.ts`, `src/jsonc-strip.ts`, `src/settings.ts`, `src/subscription-settings.ts`):** Read `<getAgentDir()>/settings.jsonc` dominating `settings.json` directly using a formally verified pure-TS LemmaScript JSONC stripper (`src/jsonc-strip.ts`) and Bend-verified source precedence (`src/core/policy.ts.resolveGlobalSource`).
- **Proposed upstream fix:** Expose a global-only settings reader (e.g. `pi.getGlobalSettings()`) and/or export `parseSettingsJson` and `resolveSettingsSource` from `@code-yeongyu/senpi`.

## 4. `ProviderConfig.oauth.{check, resolveAmbient}` missing from public types

- **Severity:** Public TypeScript type gap (runtime already works)
- **Evidence:**
  - Public `ProviderConfig.oauth` (`packages/coding-agent/src/core/extensions/types.ts:3864-3879`) omits `check?` and `resolveAmbient?`.
  - Internal `ExtensionOAuthConfig` (`packages/coding-agent/src/core/provider-composer.ts:53-61`) and `packages/coding-agent/src/core/provider-api-key-auth.ts:123` honor both at runtime (`adaptOAuth` forwards `check` at `provider-composer.ts:534`, and `provider-api-key-auth.ts` reads `resolveAmbient` directly).
- **Local workaround (`src/auth.ts`, `types/senpi-ambient.d.ts`):** Keep the helper return type widened to preserve runtime `check` and `resolveAmbient` on the registered `oauth` object (while `ProviderConfig.ambientAuth` at `types.ts:3846-3862` exists as a separate public surface).
- **Proposed upstream fix:** Add optional `check?` and `resolveAmbient?` signatures to public `ProviderConfig.oauth` in `packages/coding-agent/src/core/extensions/types.ts`, and verify `adaptOAuth` explicitly preserves `resolveAmbient`.

---

## Related Non-Blocking Notes

- **`zod` is absent from `VIRTUAL_MODULES`** (`packages/coding-agent/src/core/extensions/loader.ts:163-189`), whereas `typebox` is virtualized. This package replaces `zod` with virtualized `typebox` schemas plus zero-dependency runtime validators.
- **`disabledBuiltinExtensions`** (`packages/coding-agent/src/core/builtin-extension-selection.ts:26-39`) matches only bundled/registry built-in IDs; external packages are controlled via `packages` entries, `pi config`, or `-path`/`!pattern` filters.
- **`cost.unknown: true`** (`packages/ai/src/types.ts:1519`, `senpi#3844`) works as expected and is honored by `calculateCost()` (`packages/ai/src/models.ts:1338`).
- **`ctx.sessionManager.getBranch()`** is `async` (`session-manager.ts:3389`) and is awaited in `src/index.ts`.
