import Ajv from "ajv";

const ajv = new Ajv({ strict: false });

export function calculateCost(
  model: { cost?: { unknown?: true } },
  usage: { cost: { input: number; output: number; cacheRead: number; cacheWrite: number; total: number }; costUnknown?: true },
) {
  if (model.cost?.unknown) {
    usage.cost.input = 0;
    usage.cost.output = 0;
    usage.cost.cacheRead = 0;
    usage.cost.cacheWrite = 0;
    usage.cost.total = 0;
    usage.costUnknown = true;
  }
  return usage.cost;
}

export function createAssistantMessageEventStream() {
  const queue: unknown[] = [];
  let done = false;
  let notify: (() => void) | undefined;
  const wake = () => {
    const cb = notify;
    notify = undefined;
    cb?.();
  };
  return {
    push(event: unknown) {
      queue.push(event);
      wake();
    },
    end(result?: unknown) {
      if (result !== undefined && queue.length === 0) {
        queue.push({ type: "done", message: result });
      }
      done = true;
      wake();
    },
    async *[Symbol.asyncIterator]() {
      while (queue.length > 0 || !done) {
        if (queue.length > 0) {
          yield queue.shift();
          continue;
        }
        await new Promise<void>((resolve) => {
          notify = resolve;
        });
      }
    },
  };
}

export function collapseSystemMessages<T extends { messages: unknown[] }>(ctx: T): T {
  return ctx;
}

export function getInitialSystemMessage(messages: readonly { role: string }[]) {
  return messages.find((m) => m.role === "system");
}

export function getCurrentSystemPrompt(messages: readonly { role: string; content?: unknown }[]): string {
  const sys = messages.find((m) => m.role === "system");
  if (!sys) return "";
  if (typeof sys.content === "string") return sys.content;
  if (Array.isArray(sys.content)) {
    return sys.content
      .filter((b): b is { type: "text"; text: string } => typeof b === "object" && b !== null && (b as { type?: string }).type === "text")
      .map((b) => b.text)
      .join("\n");
  }
  return "";
}

export function getCurrentTools(messages: readonly { role: string; tools?: unknown[] }[]) {
  const sys = messages.find((m) => m.role === "system" && Array.isArray(m.tools));
  return sys?.tools ?? [];
}

export function validateToolArguments(
  tool: { name: string; parameters?: Record<string, unknown> },
  toolCallOrArgs: unknown,
) {
  const args =
    typeof toolCallOrArgs === "object" &&
    toolCallOrArgs !== null &&
    "arguments" in toolCallOrArgs &&
    (toolCallOrArgs as { type?: string }).type === "toolCall"
      ? (toolCallOrArgs as { arguments: unknown }).arguments
      : toolCallOrArgs;
  if (tool.parameters) {
    const validate = ajv.compile(tool.parameters);
    if (!validate(args)) {
      throw new Error(`Invalid arguments for ${tool.name}: ${ajv.errorsText(validate.errors)}`);
    }
  }
  return args;
}
