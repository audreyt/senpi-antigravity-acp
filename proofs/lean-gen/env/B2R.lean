import Std

namespace B2R

inductive EnvLane where
  | LaneSub : EnvLane
  | LaneGeminiKey : EnvLane
  | LaneAgentPlatform : EnvLane
  | LaneOauth : EnvLane

inductive EnvVarClass where
  | VarAllowlisted : EnvVarClass
  | VarCaCert : EnvVarClass
  | VarGeminiKey : EnvVarClass
  | VarGcpPlatform : EnvVarClass
  | VarForbidden : EnvVarClass

inductive ValState where
  | ValAbsent : ValState
  | ValEmpty : ValState
  | ValNonEmpty : ValState

inductive EnvKeep where
  | DropVar : EnvKeep
  | KeepVar : EnvKeep

inductive HostOs where
  | OsLinux : HostOs
  | OsDarwin : HostOs
  | OsWin32 : HostOs

inductive RuntimeDirAction where
  | KeepRuntimeDir : RuntimeDirAction
  | UseRunUserUid : RuntimeDirAction
  | LeaveRuntimeDirUnset : RuntimeDirAction

inductive DbusAction where
  | KeepDbus : DbusAction
  | UseRunUserBus : DbusAction
  | LeaveDbusUnset : DbusAction

def filter_env_var (lane : EnvLane) (cls : EnvVarClass) (val : ValState) : EnvKeep :=
  (match lane with | EnvLane.LaneGeminiKey => (match cls with | EnvVarClass.VarForbidden => EnvKeep.DropVar | EnvVarClass.VarAllowlisted => (match val with | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.KeepVar | ValState.ValNonEmpty => EnvKeep.KeepVar) | EnvVarClass.VarCaCert => (match val with | ValState.ValNonEmpty => EnvKeep.KeepVar | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.DropVar) | EnvVarClass.VarGeminiKey => (match val with | ValState.ValNonEmpty => EnvKeep.KeepVar | _ => EnvKeep.DropVar) | EnvVarClass.VarGcpPlatform => EnvKeep.DropVar) | EnvLane.LaneAgentPlatform => (match cls with | EnvVarClass.VarForbidden => EnvKeep.DropVar | EnvVarClass.VarAllowlisted => (match val with | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.KeepVar | ValState.ValNonEmpty => EnvKeep.KeepVar) | EnvVarClass.VarCaCert => (match val with | ValState.ValNonEmpty => EnvKeep.KeepVar | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.DropVar) | EnvVarClass.VarGeminiKey => EnvKeep.DropVar | EnvVarClass.VarGcpPlatform => (match val with | ValState.ValNonEmpty => EnvKeep.KeepVar | _ => EnvKeep.DropVar)) | _ => (match cls with | EnvVarClass.VarForbidden => EnvKeep.DropVar | EnvVarClass.VarAllowlisted => (match val with | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.KeepVar | ValState.ValNonEmpty => EnvKeep.KeepVar) | EnvVarClass.VarCaCert => (match val with | ValState.ValNonEmpty => EnvKeep.KeepVar | ValState.ValAbsent => EnvKeep.DropVar | ValState.ValEmpty => EnvKeep.DropVar) | EnvVarClass.VarGeminiKey => EnvKeep.DropVar | EnvVarClass.VarGcpPlatform => EnvKeep.DropVar))

def resolve_linux_runtime_dir (os : HostOs) (current : ValState) (has_uid : Bool) (run_user_exists : Bool) : RuntimeDirAction :=
  (match os with | HostOs.OsLinux => (match current with | ValState.ValNonEmpty => RuntimeDirAction.KeepRuntimeDir | ValState.ValAbsent => (match has_uid with | true => (match run_user_exists with | true => RuntimeDirAction.UseRunUserUid | _ => RuntimeDirAction.LeaveRuntimeDirUnset) | _ => RuntimeDirAction.LeaveRuntimeDirUnset) | ValState.ValEmpty => (match has_uid with | true => (match run_user_exists with | true => RuntimeDirAction.UseRunUserUid | _ => RuntimeDirAction.LeaveRuntimeDirUnset) | _ => RuntimeDirAction.LeaveRuntimeDirUnset)) | HostOs.OsDarwin => RuntimeDirAction.LeaveRuntimeDirUnset | HostOs.OsWin32 => RuntimeDirAction.LeaveRuntimeDirUnset)

def resolve_linux_dbus (os : HostOs) (current : ValState) (has_uid : Bool) (bus_exists : Bool) : DbusAction :=
  (match os with | HostOs.OsLinux => (match current with | ValState.ValNonEmpty => DbusAction.KeepDbus | ValState.ValAbsent => (match has_uid with | true => (match bus_exists with | true => DbusAction.UseRunUserBus | _ => DbusAction.LeaveDbusUnset) | _ => DbusAction.LeaveDbusUnset) | ValState.ValEmpty => (match has_uid with | true => (match bus_exists with | true => DbusAction.UseRunUserBus | _ => DbusAction.LeaveDbusUnset) | _ => DbusAction.LeaveDbusUnset)) | HostOs.OsDarwin => DbusAction.LeaveDbusUnset | HostOs.OsWin32 => DbusAction.LeaveDbusUnset)

def missing_one (present : Bool) : Nat :=
  (match present with | true => (0 : Nat) | false => (1 : Nat))

def loopback_append_count (has_localhost : Bool) (has_ipv4 : Bool) (has_ipv6 : Bool) : Nat :=
  ((missing_one has_localhost) + ((missing_one has_ipv4) + (missing_one has_ipv6)))

theorem law_forbidden_always_dropped (lane : EnvLane) (val : ValState) :
    (((filter_env_var lane EnvVarClass.VarForbidden val) : EnvKeep) = EnvKeep.DropVar) := by
  cases lane
  all_goals cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_sub_drops_gemini_key (val : ValState) :
    (((filter_env_var EnvLane.LaneSub EnvVarClass.VarGeminiKey val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_sub_drops_gcp (val : ValState) :
    (((filter_env_var EnvLane.LaneSub EnvVarClass.VarGcpPlatform val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_gemini_drops_gcp (val : ValState) :
    (((filter_env_var EnvLane.LaneGeminiKey EnvVarClass.VarGcpPlatform val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_gcp_drops_gemini (val : ValState) :
    (((filter_env_var EnvLane.LaneAgentPlatform EnvVarClass.VarGeminiKey val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_empty_ca_dropped (lane : EnvLane) :
    (((filter_env_var lane EnvVarClass.VarCaCert ValState.ValEmpty) : EnvKeep) = EnvKeep.DropVar) := by
  cases lane
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_nonempty_ca_kept (lane : EnvLane) :
    (((filter_env_var lane EnvVarClass.VarCaCert ValState.ValNonEmpty) : EnvKeep) = EnvKeep.KeepVar) := by
  cases lane
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_empty_gemini_auth_dropped (lane : EnvLane) :
    (((filter_env_var lane EnvVarClass.VarGeminiKey ValState.ValEmpty) : EnvKeep) = EnvKeep.DropVar) := by
  cases lane
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_empty_gcp_auth_dropped (lane : EnvLane) :
    (((filter_env_var lane EnvVarClass.VarGcpPlatform ValState.ValEmpty) : EnvKeep) = EnvKeep.DropVar) := by
  cases lane
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_absent_always_dropped (lane : EnvLane) (cls : EnvVarClass) :
    (((filter_env_var lane cls ValState.ValAbsent) : EnvKeep) = EnvKeep.DropVar) := by
  cases lane
  all_goals cases cls
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_empty_xdg_uses_run_user :
    (((resolve_linux_runtime_dir HostOs.OsLinux ValState.ValEmpty true true) : RuntimeDirAction) = RuntimeDirAction.UseRunUserUid) := by
  try simp [resolve_linux_runtime_dir]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_non_linux_darwin_no_dbus_fallback (cur : ValState) (has_uid : Bool) (bus_exists : Bool) :
    (((resolve_linux_dbus HostOs.OsDarwin cur has_uid bus_exists) : DbusAction) = DbusAction.LeaveDbusUnset) := by
  cases cur
  all_goals cases has_uid
  all_goals cases bus_exists
  all_goals try simp [resolve_linux_dbus]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_non_linux_win32_no_dbus_fallback (cur : ValState) (has_uid : Bool) (bus_exists : Bool) :
    (((resolve_linux_dbus HostOs.OsWin32 cur has_uid bus_exists) : DbusAction) = DbusAction.LeaveDbusUnset) := by
  cases cur
  all_goals cases has_uid
  all_goals cases bus_exists
  all_goals try simp [resolve_linux_dbus]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_loopback_append_bounded (h1 : Bool) (h2 : Bool) (h3 : Bool) :
    (((Nat.ble (loopback_append_count h1 h2 h3) (3 : Nat)) : Bool) = true) := by
  cases h1
  all_goals cases h2
  all_goals cases h3
  all_goals try simp [missing_one, loopback_append_count]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_drops_gemini_key (val : ValState) :
    (((filter_env_var EnvLane.LaneOauth EnvVarClass.VarGeminiKey val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_oauth_drops_gcp (val : ValState) :
    (((filter_env_var EnvLane.LaneOauth EnvVarClass.VarGcpPlatform val) : EnvKeep) = EnvKeep.DropVar) := by
  cases val
  all_goals try simp [filter_env_var]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_forbidden_always_dropped
#print axioms B2R.law_sub_drops_gemini_key
#print axioms B2R.law_sub_drops_gcp
#print axioms B2R.law_gemini_drops_gcp
#print axioms B2R.law_gcp_drops_gemini
#print axioms B2R.law_empty_ca_dropped
#print axioms B2R.law_nonempty_ca_kept
#print axioms B2R.law_empty_gemini_auth_dropped
#print axioms B2R.law_empty_gcp_auth_dropped
#print axioms B2R.law_absent_always_dropped
#print axioms B2R.law_empty_xdg_uses_run_user
#print axioms B2R.law_non_linux_darwin_no_dbus_fallback
#print axioms B2R.law_non_linux_win32_no_dbus_fallback
#print axioms B2R.law_loopback_append_bounded
#print axioms B2R.law_oauth_drops_gemini_key
#print axioms B2R.law_oauth_drops_gcp
