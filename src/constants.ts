/**
 * Canonical identifiers, env var names, limits, and timeouts for `senpi-antigravity-acp`.
 * Mirrors PR #7440 `0d04f966b0`.
 */

export const ANTIGRAVITY_ACP_PROVIDER_ID = "antigravity-acp";
export const ANTIGRAVITY_ACP_API_ID = "antigravity-acp";
export const ANTIGRAVITY_ACP_NAME = "Antigravity (agy ACP)";
export const BRIDGE_SERVER_NAME = "senpi-host";
export const AGENT_NAME = "senpi-host";
export const SETTINGS_KEY = "antigravityAcpProvider";
export const BRIDGE_TOOL_PREFIX = `mcp_${BRIDGE_SERVER_NAME}_`;

export const ACP_CLIENT_INFO = {
  name: "senpi",
  title: "Senpi",
  version: "1.0.0",
} as const;

/** Non-empty marker for Senpi's auth layer; never sent to any remote endpoint. */
export const SENTINEL_API_KEY = "antigravity-acp";

export const AGY_ACP_LAUNCH_ARGS = [
  "acp",
  "--agent",
  AGENT_NAME,
  "--process-per-session",
  "--include-default-customizations=false",
] as const;

export const ENV_ENABLED = "SENPI_ANTIGRAVITY_ACP_ENABLED";
export const ENV_EXECUTABLE = "SENPI_ANTIGRAVITY_ACP_EXECUTABLE";
export const ENV_RESUME = "SENPI_ANTIGRAVITY_ACP_RESUME";
export const ENV_AUTH_METHOD = "SENPI_ANTIGRAVITY_ACP_AUTH_METHOD";
export const ENV_SUBSCRIPTION_ENABLED = "SENPI_ANTIGRAVITY_ACP_SUBSCRIPTION_ENABLED";
export const ENV_DISABLE_AUTO_UPDATE = "AGY_CLI_DISABLE_AUTO_UPDATE";

export const POSITIVE_STATUS_TTL_MS = 5 * 60_000;
export const NEGATIVE_STATUS_TTL_MS = 15_000;
export const DEFAULT_PROBE_TIMEOUT_MS = 15_000;
export const MAX_PROBE_STDOUT_BYTES = 256 * 1024;
export const AVAILABILITY_CACHE_TTL_MS = 7 * 24 * 60 * 60 * 1_000;

export const STDERR_TAIL_BYTES = 16 * 1024;
export const MAX_LINE_CHARACTERS = 4 * 1024 * 1024;
export const MAX_BRIDGE_TOOLS_BYTES = 28_000;
export const MAX_BRIDGE_BODY_BYTES = 16 * 1024 * 1024;
export const DEFAULT_TOOL_BATCH_COALESCE_MS = 15;
export const LOOPBACK_HOSTS = ["localhost", "127.0.0.1", "::1"] as const;
