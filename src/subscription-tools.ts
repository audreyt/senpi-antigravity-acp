/**
 * Opt-in subscription delegation tool registrations (`antigravity_acp_models`,
 * `antigravity_acp_task`). Uses virtualized `typebox` schema + zero-dep runtime
 * input validation (zero `zod`).
 */
import type { ExtensionAPI } from "@code-yeongyu/senpi";
import { Type } from "typebox";
import { resolveAgyExecutable } from "./executable.ts";
import { loadAntigravityAcpSettingsFromDisk } from "./settings.ts";
import { runSubscriptionSession, validateSubscriptionTask } from "./subscription-session.ts";
import { loadSubscriptionSettings, subscriptionOptInWarning } from "./subscription-settings.ts";

const taskParameters = Type.Object(
  {
    task: Type.String({
      minLength: 1,
      description: "Complete task and all context to supply to the official AGY agent.",
    }),
    model: Type.String({
      minLength: 1,
      description: "Exact account-eligible model ID returned by antigravity_acp_models.",
    }),
    thought_level: Type.Optional(
      Type.String({
        minLength: 1,
        description:
          "Optional exact thought_level supported by the selected model. Available levels vary by model; omit to keep AGY's default or when no thought control is exposed.",
      }),
    ),
  },
  { additionalProperties: false },
);

/** Registers the tools on opt-in; otherwise returns a warning when the opt-in value was invalid. */
export function registerSubscriptionTools(
  pi: Pick<ExtensionAPI, "registerTool">,
  agentDir: string,
): string | undefined {
  const settings = loadSubscriptionSettings(agentDir);
  if (settings.enabled !== true) return subscriptionOptInWarning(settings);
  const sessionInput = (cwd: string, signal?: AbortSignal) => ({
    settings: loadSubscriptionSettings(agentDir),
    executable: resolveAgyExecutable(loadAntigravityAcpSettingsFromDisk(cwd, agentDir)),
    signal,
  });
  pi.registerTool({
    name: "antigravity_acp_models",
    label: "Antigravity account models",
    description:
      "List the existing AGY account's eligible models and the default model's official ACP controls (thought_level options vary by model). Requires global subscription opt-in; never logs in.",
    parameters: Type.Object({}, { additionalProperties: false }),
    async execute(_id, _params, signal, _update, ctx) {
      const details = await runSubscriptionSession(sessionInput(ctx.cwd, signal));
      return { content: [{ type: "text", text: JSON.stringify(details) }], details };
    },
  });
  pi.registerTool({
    name: "antigravity_acp_task",
    label: "Antigravity account task",
    description:
      "Delegate one whole task to the official AGY account agent with verified model and thought_level. Tool-free private session; supply all needed context. No login, filesystem tools, host tools or raw model API.",
    parameters: taskParameters,
    async execute(_id, rawParams, signal, _update, ctx) {
      const task = validateSubscriptionTask(rawParams);
      const details = await runSubscriptionSession({ ...sessionInput(ctx.cwd, signal), task });
      return {
        content: [{ type: "text", text: JSON.stringify(details) }],
        details,
      };
    },
  });
  return undefined;
}
