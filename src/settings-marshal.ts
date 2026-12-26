/**
 * Pure settings, env-var, and bridge HTTP request classifiers verified with
 * LemmaScript 0.6.24 (--backend=dafny). Feeds the Bend `core/policy`, `core/env`,
 * and `core/protocol` kernels without duplicating policy logic.
 */

export type RawEnvBool = "absent" | "true" | "false" | "garbage";
export type RawAuthMethod =
  | "unset"
  | "gemini-api-key"
  | "agent-platform"
  | "oauth-personal"
  | "oauth-business"
  | "invalid";
export type RawResumeMode = "auto" | "off" | "unset";
export type EnvVarClass = "allowlisted" | "ca_cert" | "gemini_key" | "gcp_platform" | "forbidden";
export type EnvValueState = "absent" | "empty" | "non_empty";
export type BridgeHttpMethod = "get" | "post" | "delete" | "other";

export function parseEnvBoolRaw(raw: string | undefined): RawEnvBool {
  //@ verify
  //@ ensures raw === undefined ==> \result === "absent"
  //@ ensures (raw !== undefined && raw.trim().length > 0 && raw.trim().toLowerCase() !== "true" && raw.trim().toLowerCase() !== "1" && raw.trim().toLowerCase() !== "false" && raw.trim().toLowerCase() !== "0") ==> \result === "garbage"
  //@ ensures (raw !== undefined && raw.trim().length === 0) ==> \result === "garbage"
  //@ ensures (raw !== undefined && (raw.trim().toLowerCase() === "true" || raw.trim().toLowerCase() === "1")) ==> \result === "true"
  //@ ensures (raw !== undefined && (raw.trim().toLowerCase() === "false" || raw.trim().toLowerCase() === "0")) ==> \result === "false"
  if (raw === undefined) {
    return "absent";
  }
  const norm = raw.trim().toLowerCase();
  if (norm === "true" || norm === "1") {
    return "true";
  }
  if (norm === "false" || norm === "0") {
    return "false";
  }
  return "garbage";
}

export function parseAuthMethodRaw(raw: string | undefined): RawAuthMethod {
  //@ verify
  //@ ensures raw === undefined ==> \result === "unset"
  //@ ensures \result === "gemini-api-key" <==> raw === "gemini-api-key"
  //@ ensures \result === "agent-platform" <==> raw === "agent-platform"
  //@ ensures \result === "oauth-personal" <==> raw === "oauth-personal"
  //@ ensures \result === "oauth-business" <==> raw === "oauth-business"
  //@ ensures (raw !== undefined && raw !== "gemini-api-key" && raw !== "agent-platform" && raw !== "oauth-personal" && raw !== "oauth-business") ==> \result === "invalid"
  if (raw === undefined) {
    return "unset";
  }
  if (raw === "gemini-api-key") {
    return "gemini-api-key";
  }
  if (raw === "agent-platform") {
    return "agent-platform";
  }
  if (raw === "oauth-personal") {
    return "oauth-personal";
  }
  if (raw === "oauth-business") {
    return "oauth-business";
  }
  return "invalid";
}

export function parseResumeModeRaw(raw: string | undefined): RawResumeMode {
  //@ verify
  //@ ensures \result === "auto" <==> raw === "auto"
  //@ ensures \result === "off" <==> raw === "off"
  //@ ensures (raw !== "auto" && raw !== "off") ==> \result === "unset"
  if (raw === "auto") {
    return "auto";
  }
  if (raw === "off") {
    return "off";
  }
  return "unset";
}

function isAllowlistedEnvVar(name: string): boolean {
  //@ verify
  //@ pure
  return (
    name === "HOME" ||
    name === "USERPROFILE" ||
    name === "APPDATA" ||
    name === "LOCALAPPDATA" ||
    name === "PATH" ||
    name === "TMPDIR" ||
    name === "TEMP" ||
    name === "TMP" ||
    name === "LANG" ||
    name === "LC_ALL" ||
    name === "TERM" ||
    name === "XDG_CONFIG_HOME" ||
    name === "XDG_DATA_HOME" ||
    name === "XDG_CACHE_HOME" ||
    name === "XDG_RUNTIME_DIR" ||
    name === "DBUS_SESSION_BUS_ADDRESS" ||
    name === "HTTP_PROXY" ||
    name === "HTTPS_PROXY" ||
    name === "ALL_PROXY" ||
    name === "NO_PROXY" ||
    name === "http_proxy" ||
    name === "https_proxy" ||
    name === "all_proxy" ||
    name === "no_proxy" ||
    name === "SYSTEMROOT"
  );
}

/**
 * Classifies parent environment variable names before passing tags to `core/env`.
 * Matches PR #7440 `0d04f966b0` `environment.ts` (25 allowlisted vars + 3 CA vars +
 * `GEMINI_API_KEY` + 3 GCP platform vars; `AGY_CLI_DISABLE_AUTO_UPDATE` is set
 * unconditionally by the shell and is not forwarded from parent).
 */
export function classifyEnvVarName(name: string): EnvVarClass {
  //@ verify
  //@ ensures name.startsWith("SSH_") ==> \result === "forbidden"
  //@ ensures name.startsWith("SENPI_") ==> \result === "forbidden"
  //@ ensures name.startsWith("AWS_") ==> \result === "forbidden"
  //@ ensures (name === "ANTHROPIC_API_KEY" || name === "OPENAI_API_KEY") ==> \result === "forbidden"
  //@ ensures \result === "ca_cert" <==> (name === "SSL_CERT_FILE" || name === "SSL_CERT_DIR" || name === "NODE_EXTRA_CA_CERTS")
  //@ ensures \result === "gemini_key" <==> name === "GEMINI_API_KEY"
  //@ ensures \result === "gcp_platform" <==> (name === "GOOGLE_CLOUD_PROJECT" || name === "GOOGLE_CLOUD_LOCATION" || name === "GOOGLE_APPLICATION_CREDENTIALS")
  if (name === "SSL_CERT_FILE" || name === "SSL_CERT_DIR" || name === "NODE_EXTRA_CA_CERTS") {
    //@ assert name.charCodeAt(2) !== 72
    return "ca_cert";
  }
  if (name === "GEMINI_API_KEY") {
    //@ assert name.charCodeAt(0) !== 83
    return "gemini_key";
  }
  if (
    name === "GOOGLE_CLOUD_PROJECT" ||
    name === "GOOGLE_CLOUD_LOCATION" ||
    name === "GOOGLE_APPLICATION_CREDENTIALS"
  ) {
    return "gcp_platform";
  }
  if (name.startsWith("SSH_") || name.startsWith("SENPI_") || name.startsWith("AWS_")) {
    return "forbidden";
  }
  if (isAllowlistedEnvVar(name)) {
    return "allowlisted";
  }
  return "forbidden";
}

export function classifyEnvValueState(value: string | undefined): EnvValueState {
  //@ verify
  //@ ensures \result === "absent" <==> value === undefined
  //@ ensures (value !== undefined && value.trim().length === 0) ==> \result === "empty"
  //@ ensures (value !== undefined && value.trim().length > 0) ==> \result === "non_empty"
  if (value === undefined) {
    return "absent";
  }
  if (value.trim().length === 0) {
    return "empty";
  }
  return "non_empty";
}

export function classifyBridgeHttpMethod(method: string | undefined): BridgeHttpMethod {
  //@ verify
  //@ ensures \result === "get" <==> method === "GET"
  //@ ensures \result === "post" <==> method === "POST"
  //@ ensures \result === "delete" <==> method === "DELETE"
  //@ ensures (method !== "GET" && method !== "POST" && method !== "DELETE") ==> \result === "other"
  if (method === "GET") {
    return "get";
  }
  if (method === "POST") {
    return "post";
  }
  if (method === "DELETE") {
    return "delete";
  }
  return "other";
}

export function isExactBridgePath(pathname: string): boolean {
  //@ verify
  //@ ensures \result <==> pathname === "/mcp"
  return pathname === "/mcp";
}
