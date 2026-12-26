import Base
import ./kernel.bend as K

law forbidden_always_dropped:
  for lane: K.EnvLane
  for val: K.ValState
  {K.filter_env_var(lane, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}

law sub_drops_gemini_key:
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}

law sub_drops_gcp:
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}

law gemini_drops_gcp:
  for val: K.ValState
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}

law gcp_drops_gemini:
  for val: K.ValState
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}

law empty_ca_dropped:
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}

law nonempty_ca_kept:
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}

law empty_gemini_auth_dropped:
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarGeminiKey{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}

law empty_gcp_auth_dropped:
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarGcpPlatform{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}

law absent_always_dropped:
  for lane: K.EnvLane
  for cls: K.EnvVarClass
  {K.filter_env_var(lane, cls, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}

law empty_xdg_uses_run_user:
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}

law non_linux_darwin_no_dbus_fallback:
  for cur: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsDarwin{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}

law non_linux_win32_no_dbus_fallback:
  for cur: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsWin32{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}

law loopback_append_bounded:
  for h1: Bool
  for h2: Bool
  for h3: Bool
  {Nat.is_le(K.loopback_append_count(h1, h2, h3), 3n) == True{} : Bool}

law oauth_drops_gemini_key:
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}

law oauth_drops_gcp:
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
