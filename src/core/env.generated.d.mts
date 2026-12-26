/** Runtime interface of core/env/kernel.bend. */
type Tag<T extends string> = { readonly $: T };

export type EnvLane = Tag<"LaneSub" | "LaneGeminiKey" | "LaneAgentPlatform" | "LaneOauth">;
export type EnvVarClass = Tag<
  "VarAllowlisted" | "VarCaCert" | "VarGeminiKey" | "VarGcpPlatform" | "VarForbidden"
>;
export type ValState = Tag<"ValAbsent" | "ValEmpty" | "ValNonEmpty">;
export type EnvKeep = Tag<"DropVar" | "KeepVar">;
export type HostOs = Tag<"OsLinux" | "OsDarwin" | "OsWin32">;
export type RuntimeDirAction = Tag<"KeepRuntimeDir" | "UseRunUserUid" | "LeaveRuntimeDirUnset">;
export type DbusAction = Tag<"KeepDbus" | "UseRunUserBus" | "LeaveDbusUnset">;

declare const kernel: {
  readonly filter_env_var: (lane: EnvLane, cls: EnvVarClass, val: ValState) => EnvKeep;
  readonly resolve_linux_runtime_dir: (
    os: HostOs,
    current: ValState,
    has_uid: boolean,
    run_user_exists: boolean,
  ) => RuntimeDirAction;
  readonly resolve_linux_dbus: (
    os: HostOs,
    current: ValState,
    has_uid: boolean,
    bus_exists: boolean,
  ) => DbusAction;
  readonly missing_one: (present: boolean) => number;
  readonly loopback_append_count: (
    has_localhost: boolean,
    has_ipv4: boolean,
    has_ipv6: boolean,
  ) => number;
};

export default kernel;
