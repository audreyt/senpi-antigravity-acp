import envKernel, {
  type EnvLane,
  type EnvVarClass,
  type HostOs,
  type ValState,
} from "./env.generated.mjs";
import { assertNat, assertTag } from "./host.ts";

export { envKernel };

const ENV_LANES = ["LaneSub", "LaneGeminiKey", "LaneAgentPlatform", "LaneOauth"] as const;
const ENV_VAR_CLASSES = [
  "VarAllowlisted",
  "VarCaCert",
  "VarGeminiKey",
  "VarGcpPlatform",
  "VarForbidden",
] as const;
const VAL_STATES = ["ValAbsent", "ValEmpty", "ValNonEmpty"] as const;
const ENV_KEEPS = ["DropVar", "KeepVar"] as const;
const HOST_OSES = ["OsLinux", "OsDarwin", "OsWin32"] as const;
const RUNTIME_DIR_ACTIONS = ["KeepRuntimeDir", "UseRunUserUid", "LeaveRuntimeDirUnset"] as const;
const DBUS_ACTIONS = ["KeepDbus", "UseRunUserBus", "LeaveDbusUnset"] as const;

export type EnvLaneTag = (typeof ENV_LANES)[number];
export type EnvVarClassTag = (typeof ENV_VAR_CLASSES)[number];
export type ValStateTag = (typeof VAL_STATES)[number];
export type EnvKeepTag = (typeof ENV_KEEPS)[number];
export type HostOsTag = (typeof HOST_OSES)[number];
export type RuntimeDirActionTag = (typeof RUNTIME_DIR_ACTIONS)[number];
export type DbusActionTag = (typeof DBUS_ACTIONS)[number];

function toEnvLane(tag: EnvLaneTag): EnvLane {
  return { $: assertTag({ $: tag }, ENV_LANES, "env.lane") };
}

function toEnvVarClass(tag: EnvVarClassTag): EnvVarClass {
  return { $: assertTag({ $: tag }, ENV_VAR_CLASSES, "env.varClass") };
}

function toValState(tag: ValStateTag): ValState {
  return { $: assertTag({ $: tag }, VAL_STATES, "env.valState") };
}

function toHostOs(tag: HostOsTag): HostOs {
  return { $: assertTag({ $: tag }, HOST_OSES, "env.hostOs") };
}

export function filterEnvVar(
  lane: EnvLaneTag,
  cls: EnvVarClassTag,
  val: ValStateTag,
): EnvKeepTag {
  return assertTag(
    envKernel.filter_env_var(toEnvLane(lane), toEnvVarClass(cls), toValState(val)),
    ENV_KEEPS,
    "env.filterEnvVar",
  );
}

export function resolveLinuxRuntimeDir(
  os: HostOsTag,
  current: ValStateTag,
  hasUid: boolean,
  runUserExists: boolean,
): RuntimeDirActionTag {
  return assertTag(
    envKernel.resolve_linux_runtime_dir(
      toHostOs(os),
      toValState(current),
      Boolean(hasUid),
      Boolean(runUserExists),
    ),
    RUNTIME_DIR_ACTIONS,
    "env.resolveLinuxRuntimeDir",
  );
}

export function resolveLinuxDbus(
  os: HostOsTag,
  current: ValStateTag,
  hasUid: boolean,
  busExists: boolean,
): DbusActionTag {
  return assertTag(
    envKernel.resolve_linux_dbus(
      toHostOs(os),
      toValState(current),
      Boolean(hasUid),
      Boolean(busExists),
    ),
    DBUS_ACTIONS,
    "env.resolveLinuxDbus",
  );
}

export function loopbackAppendCount(
  hasLocalhost: boolean,
  hasIpv4: boolean,
  hasIpv6: boolean,
): number {
  return assertNat(
    envKernel.loopback_append_count(Boolean(hasLocalhost), Boolean(hasIpv4), Boolean(hasIpv6)),
    "env.loopbackAppendCount",
  );
}
