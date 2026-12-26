/// <reference path="../types/senpi-ambient.d.ts" />
/**
 * Senpi `/login` and ambient auth integration backed strictly by Bend-verified
 * `decideProviderGate` (`src/core/policy.ts`). Fixes A4: `AuthInvalid`, explicit
 * disable, and `EnvGarbage` deny EVERY auth op (`check`, `resolveAmbient`, `login`, `refreshToken`).
 *
 * Note (upstream gap #4): public `ProviderConfig.oauth` omits `check?` and `resolveAmbient?`
 * even though Senpi's runtime `provider-composer.ts` / `provider-api-key-auth.ts` honor them.
 */
import type {
  AuthCheck,
  AuthContext,
  AuthResult,
  OAuthCredential,
  OAuthCredentials,
  OAuthLoginCallbacks,
} from "@earendil-works/pi-ai";
import { ANTIGRAVITY_ACP_NAME, SENTINEL_API_KEY } from "./constants.ts";
import type { DenyCodeTag, ProviderOpTag } from "./core/policy.ts";
import {
  type AntigravityAcpSettings,
  type AntigravityAuthMethod,
  authKindTagToMethod,
  evaluateProviderGate,
} from "./settings.ts";

export type AntigravityOAuthConfig = {
  name: string;
  check(input: { ctx?: AuthContext; credential?: OAuthCredential }): Promise<AuthCheck | undefined>;
  resolveAmbient(input: { ctx?: AuthContext; signal?: AbortSignal }): Promise<AuthResult | undefined>;
  login(callbacks: OAuthLoginCallbacks): Promise<OAuthCredentials>;
  refreshToken(credentials: OAuthCredentials, signal: AbortSignal): Promise<OAuthCredentials>;
  getApiKey(credentials: OAuthCredentials): string;
};

const AUTH_CHECK: AuthCheck = { source: "Antigravity CLI (ACP)", type: "oauth" };

function signInGuidance(authMethod: AntigravityAuthMethod): string {
  if (authMethod === "agent-platform") {
    return "GOOGLE_CLOUD_PROJECT (and Application Default Credentials) are required for agent-platform auth.";
  }
  if (authMethod === "oauth-personal" || authMethod === "oauth-business") {
    return `Antigravity CLI is not signed in for authMethod: "${authMethod}". Sign in locally with agy, then run /login antigravity-acp again.`;
  }
  return 'GEMINI_API_KEY is missing (or configure authMethod: "agent-platform", "oauth-personal", or "oauth-business"). Set credentials or sign in locally with agy, then run /login antigravity-acp again.';
}

function formatDenyError(code: DenyCodeTag, settings: AntigravityAcpSettings): string {
  if (code === "DenyInvalidAuth") {
    return `Unsupported antigravity-acp authMethod "${settings.invalidAuthMethod ?? ""}". Supported values: "gemini-api-key", "agent-platform", "oauth-personal", "oauth-business".`;
  }
  if (code === "DenyEnvGarbage") {
    return `Invalid SENPI_ANTIGRAVITY_ACP_ENABLED value "${settings.invalidEnabledEnv ?? ""}". Expected true/false/1/0.`;
  }
  return "antigravity-acp is disabled in global settings.";
}

export type AntigravityAuthDeps = {
  readonly readSettings: () => AntigravityAcpSettings;
  readonly readAuthStatus: (signal?: AbortSignal, options?: { force?: boolean }) => Promise<boolean>;
  readonly resolveExecutable: (settings: AntigravityAcpSettings) => string;
  readonly readStoredCredential: () => Promise<OAuthCredential | undefined>;
};

export function createAntigravityAuthConfig(deps: AntigravityAuthDeps): AntigravityOAuthConfig {
  const checkGate = (op: ProviderOpTag, stored: OAuthCredential | undefined) => {
    const settings = deps.readSettings();
    const hasSentinel = stored?.access === SENTINEL_API_KEY;
    return { settings, verdict: evaluateProviderGate(op, settings, hasSentinel) };
  };

  const configuredFor = async (
    op: ProviderOpTag,
    stored: OAuthCredential | undefined,
    signal?: AbortSignal,
  ): Promise<boolean> => {
    const { verdict } = checkGate(op, stored);
    if (!verdict.allowed) return false;
    return deps.readAuthStatus(signal);
  };

  return {
    name: ANTIGRAVITY_ACP_NAME,

    async check({ credential }) {
      const stored = credential ?? (await deps.readStoredCredential());
      return (await configuredFor("OpAuthCheck", stored)) ? AUTH_CHECK : undefined;
    },

    async resolveAmbient({ signal }) {
      const stored = await deps.readStoredCredential();
      if (!(await configuredFor("OpResolveAmbient", stored, signal))) return undefined;
      return {
        auth: { apiKey: SENTINEL_API_KEY },
        source: AUTH_CHECK.source,
      };
    },

    async login(callbacks) {
      const { settings, verdict } = checkGate("OpLogin", {
        type: "oauth",
        access: SENTINEL_API_KEY,
        refresh: SENTINEL_API_KEY,
        expires: Number.MAX_SAFE_INTEGER,
      });
      if (!verdict.allowed) {
        throw new Error(formatDenyError(verdict.code, settings));
      }
      deps.resolveExecutable(settings);
      if (!(await deps.readAuthStatus(callbacks.signal, { force: true }))) {
        throw new Error(signInGuidance(authKindTagToMethod(verdict.auth)));
      }
      return sentinelCredential();
    },

    async refreshToken(credentials) {
      const stored = credentials as OAuthCredential;
      const { settings, verdict } = checkGate("OpRefreshToken", stored);
      if (!verdict.allowed) {
        throw new Error(formatDenyError(verdict.code, settings));
      }
      return credentials;
    },

    getApiKey() {
      return SENTINEL_API_KEY;
    },
  };
}

function sentinelCredential(): OAuthCredentials {
  return {
    access: SENTINEL_API_KEY,
    refresh: SENTINEL_API_KEY,
    expires: Number.MAX_SAFE_INTEGER,
  };
}
