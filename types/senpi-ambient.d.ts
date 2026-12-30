/**
 * Minimal standalone ambient type declarations for peer packages (`@earendil-works/pi-ai`,
 * `@code-yeongyu/senpi`) when typechecking outside a Senpi monorepo checkout.
 * Mirrors upstream `code-yeongyu/senpi` `origin/main` `45359041c7` (`v2026.12.24-4`).
 * At runtime under Senpi/OmO, these specifiers resolve to the host's VIRTUAL_MODULES.
 */

declare module "@earendil-works/pi-ai" {
  export type Api = string;
  export type ThinkingLevel = "off" | "minimal" | "low" | "medium" | "high" | "xhigh" | "max";
  export type JsonObject = Record<string, unknown>;

  export interface TextContent {
    type: "text";
    text: string;
  }

  export interface ImageContent {
    type: "image";
    data: string;
    mimeType: string;
  }

  export interface AudioContent {
    type: "audio";
    data: string;
    mimeType: string;
  }

  export interface VideoContent {
    type: "video";
    data: string;
    mimeType: string;
  }

  export type InputContent = TextContent | ImageContent | AudioContent | VideoContent;

  export interface ThinkingContent {
    type: "thinking";
    thinking: string;
    thinkingSignature?: string;
  }

  export interface ToolCall {
    type: "toolCall";
    id: string;
    name: string;
    arguments: JsonObject;
  }

  export interface UsageCost {
    input: number;
    output: number;
    cacheRead: number;
    cacheWrite: number;
    total: number;
  }

  export interface Usage {
    input: number;
    output: number;
    cacheRead: number;
    cacheWrite: number;
    totalTokens: number;
    reasoning?: number;
    cost: UsageCost;
    costUnknown?: true;
  }

  export interface ModelCost {
    input: number;
    output: number;
    cacheRead: number;
    cacheWrite: number;
    unknown?: true;
  }

  export interface Model<TApi extends Api = Api> {
    id: string;
    name: string;
    api: TApi;
    provider: string;
    baseUrl: string;
    reasoning: boolean;
    input: ("text" | "image" | "audio" | "video")[];
    cost: ModelCost;
    contextWindow: number;
    maxTokens: number;
    thinkingLevelMap?: Partial<Record<ThinkingLevel, string | null>>;
    defaultThinkingLevel?: ThinkingLevel;
  }

  export interface SystemMessage {
    role: "system";
    content: string | InputContent[];
    tools?: ToolDefinitionLike[];
  }

  export interface UserMessage {
    role: "user";
    content: string | InputContent[];
    timestamp?: number;
  }

  export interface AssistantMessage {
    role: "assistant";
    content: (TextContent | ThinkingContent | ToolCall)[];
    api: Api;
    provider: string;
    model: string;
    usage: Usage;
    stopReason: "stop" | "length" | "toolUse" | "error" | "aborted";
    errorMessage?: string;
    timestamp: number;
  }

  export interface ToolResultMessage {
    role: "toolResult";
    toolCallId: string;
    toolName: string;
    content: InputContent[];
    isError: boolean;
    timestamp: number;
    details?: unknown;
  }

  export type Message = SystemMessage | UserMessage | AssistantMessage | ToolResultMessage;

  export interface ToolDefinitionLike {
    name: string;
    description: string;
    parameters: object;
  }

  export interface Context {
    systemPrompt?: string;
    messages: Message[];
    tools?: ToolDefinitionLike[];
    activeToolNames?: string[];
  }

  export interface TranscriptContext {
    messages: Message[];
    tools?: ToolDefinitionLike[];
    activeToolNames?: string[];
  }

  export interface SimpleStreamOptions {
    reasoning?: ThinkingLevel;
    sessionId?: string;
    cwd?: string;
    signal?: AbortSignal;
    apiKey?: string;
    onPayload?: (payload: unknown, model?: Model<Api>) => unknown | Promise<unknown>;
  }

  export interface AssistantMessageEventStream {
    push(event: unknown): void;
    end(result?: AssistantMessage): void;
    [Symbol.asyncIterator](): AsyncIterator<unknown>;
  }

  export interface AuthCheck {
    source: string;
    type: string;
  }

  export interface AuthContext {
    signal?: AbortSignal;
  }

  export interface AuthResult {
    auth: { apiKey: string };
    source: string;
    ambient?: true;
  }

  export interface OAuthCredential {
    type: "oauth";
    access: string;
    refresh: string;
    expires: number;
    [key: string]: unknown;
  }

  export interface OAuthCredentials {
    access: string;
    refresh: string;
    expires: number;
    [key: string]: unknown;
  }

  export interface OAuthLoginCallbacks {
    onAuth?(info: { url: string; instructions?: string }): void;
    onDeviceCode?(info: { userCode: string; verificationUri: string }): void;
    onPrompt?(prompt: { message: string; placeholder?: string }): Promise<string>;
    onProgress?(message: string): void;
    onManualCodeInput?(): Promise<string>;
    onSelect?(prompt: { message: string; options: string[] }): Promise<string>;
    signal?: AbortSignal;
  }

  export function calculateCost(model: Model<Api>, usage: Usage, atMs?: number): UsageCost;
  export function createAssistantMessageEventStream(): AssistantMessageEventStream;
  export function collapseSystemMessages(ctx: TranscriptContext): TranscriptContext;
  export function getInitialSystemMessage(messages: readonly Message[]): SystemMessage | undefined;
  export function getCurrentSystemPrompt(messages: readonly Message[]): string;
  export function getCurrentTools(messages: readonly Message[]): ToolDefinitionLike[];
  export function validateToolArguments(tool: ToolDefinitionLike, args: unknown): JsonObject;
}

declare module "@code-yeongyu/senpi" {
  import type {
    Api,
    AssistantMessageEventStream,
    InputContent,
    Model,
    OAuthCredentials,
    OAuthLoginCallbacks,
    SimpleStreamOptions,
    ThinkingLevel,
    TranscriptContext,
  } from "@earendil-works/pi-ai";

  export interface ProviderModelConfig {
    id: string;
    name: string;
    type?: "chat";
    api?: Api;
    baseUrl?: string;
    reasoning: boolean;
    thinkingLevelMap?: Model<Api>["thinkingLevelMap"];
    defaultThinkingLevel?: ThinkingLevel;
    input: Model<Api>["input"];
    cost: Model<Api>["cost"];
    contextWindow: number;
    maxTokens: number;
  }

  export interface RefreshModelsContext {
    signal: AbortSignal;
    allowNetwork?: boolean;
    force?: boolean;
  }

  export interface ProviderConfig {
    name?: string;
    baseUrl?: string;
    apiKey?: string;
    api?: Api;
    localOnly?: boolean;
    models?: ProviderModelConfig[];
    streamSimple?: (
      model: Model<Api>,
      context: TranscriptContext,
      options?: SimpleStreamOptions,
    ) => AssistantMessageEventStream;
    refreshModels?(context: RefreshModelsContext): Promise<ProviderModelConfig[]>;
    fallbackEligible?(): boolean;
    oauth?: {
      name: string;
      isSubscription?: boolean;
      login(callbacks: OAuthLoginCallbacks): Promise<OAuthCredentials>;
      refreshToken(credentials: OAuthCredentials, signal: AbortSignal): Promise<OAuthCredentials>;
      getApiKey(credentials: OAuthCredentials): string;
      modifyModels?(models: Model<Api>[], credentials: OAuthCredentials): Model<Api>[];
    };
  }

  export interface ToolInfo {
    name: string;
    label?: string;
    description?: string;
    exposure?: "direct" | "search" | "eval" | "hidden" | "deferred" | "codemode";
    allowLazyActivation?: boolean;
    searchGroup?: string;
    namespace?: { readonly name: string };
    parameters?: object;
  }

  export interface ToolResultEvent {
    toolName: string;
    toolCallId: string;
    isError: boolean;
    content: InputContent[];
    details?: unknown;
  }

  export interface ReadonlySessionManager {
    getSessionId(): string;
    getBranch(): Promise<readonly unknown[]> | readonly unknown[];
  }

  export interface ExtensionContext {
    cwd: string;
    agentDir: string;
    model?: { provider: string; id: string };
    sessionManager: ReadonlySessionManager;
    ui?: { notify(message: string, type?: "info" | "warning" | "error"): void };
  }

  export interface ToolDefinition {
    name: string;
    label: string;
    description: string;
    parameters: object;
    execute(
      toolCallId: string,
      params: Record<string, unknown>,
      signal: AbortSignal | undefined,
      onUpdate: unknown,
      ctx: ExtensionContext,
    ): Promise<{ content: InputContent[]; details?: unknown }>;
  }

  export interface ExtensionAPI {
    registerProvider(providerName: string, config: ProviderConfig): void;
    registerTool(tool: ToolDefinition): void;
    getAllTools(): ToolInfo[];
    appendEntry(customType: string, data: unknown): void;
    on(event: string, handler: (event: never, ctx: ExtensionContext) => unknown): () => void;
  }

  export function getAgentDir(): string;
}
