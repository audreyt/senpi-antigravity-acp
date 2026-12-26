import Base

# Child process environment lane isolation.
type EnvLane is Data:
  LaneSub{}
  LaneGeminiKey{}
  LaneAgentPlatform{}
  LaneOauth{}

type EnvVarClass is Data:
  VarAllowlisted{}
  VarCaCert{}
  VarGeminiKey{}
  VarGcpPlatform{}
  VarForbidden{}

type ValState is Data:
  ValAbsent{}
  ValEmpty{}
  ValNonEmpty{}

type EnvKeep is Data:
  DropVar{}
  KeepVar{}

type HostOs is Data:
  OsLinux{}
  OsDarwin{}
  OsWin32{}

type RuntimeDirAction is Data:
  KeepRuntimeDir{}
  UseRunUserUid{}
  LeaveRuntimeDirUnset{}

type DbusAction is Data:
  KeepDbus{}
  UseRunUserBus{}
  LeaveDbusUnset{}

def filter_env_var(lane: EnvLane, cls: EnvVarClass, val: ValState) -> EnvKeep:
  match lane cls val:
    case _ VarForbidden{} _:
      DropVar{}
    case _ VarAllowlisted{} ValAbsent{}:
      DropVar{}
    case _ VarAllowlisted{} ValEmpty{}:
      KeepVar{}
    case _ VarAllowlisted{} ValNonEmpty{}:
      KeepVar{}
    case _ VarCaCert{} ValNonEmpty{}:
      KeepVar{}
    case _ VarCaCert{} ValAbsent{}:
      DropVar{}
    case _ VarCaCert{} ValEmpty{}:
      DropVar{}
    case LaneGeminiKey{} VarGeminiKey{} ValNonEmpty{}:
      KeepVar{}
    case _ VarGeminiKey{} _:
      DropVar{}
    case LaneAgentPlatform{} VarGcpPlatform{} ValNonEmpty{}:
      KeepVar{}
    case _ VarGcpPlatform{} _:
      DropVar{}

# E3: empty XDG_RUNTIME_DIR behaves identically to absent on Linux.
def resolve_linux_runtime_dir(os: HostOs, current: ValState, has_uid: Bool, run_user_exists: Bool) -> RuntimeDirAction:
  match os:
    case OsLinux{}:
      match current:
        case ValNonEmpty{}:
          KeepRuntimeDir{}
        case ValAbsent{}:
          match has_uid run_user_exists:
            case True{} True{}:
              UseRunUserUid{}
            case _ _:
              LeaveRuntimeDirUnset{}
        case ValEmpty{}:
          match has_uid run_user_exists:
            case True{} True{}:
              UseRunUserUid{}
            case _ _:
              LeaveRuntimeDirUnset{}
    case OsDarwin{}:
      LeaveRuntimeDirUnset{}
    case OsWin32{}:
      LeaveRuntimeDirUnset{}

def resolve_linux_dbus(os: HostOs, current: ValState, has_uid: Bool, bus_exists: Bool) -> DbusAction:
  match os:
    case OsLinux{}:
      match current:
        case ValNonEmpty{}:
          KeepDbus{}
        case ValAbsent{}:
          match has_uid bus_exists:
            case True{} True{}:
              UseRunUserBus{}
            case _ _:
              LeaveDbusUnset{}
        case ValEmpty{}:
          match has_uid bus_exists:
            case True{} True{}:
              UseRunUserBus{}
            case _ _:
              LeaveDbusUnset{}
    case OsDarwin{}:
      LeaveDbusUnset{}
    case OsWin32{}:
      LeaveDbusUnset{}

def missing_one(present: Bool) -> Nat:
  match present:
    case True{}:
      0n
    case False{}:
      1n

def loopback_append_count(has_localhost: Bool, has_ipv4: Bool, has_ipv6: Bool) -> Nat:
  Nat.add(missing_one(has_localhost), Nat.add(missing_one(has_ipv4), missing_one(has_ipv6)))
