import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.forbidden_always_dropped(lane, val):
  match lane:
    case K.LaneSub{}:
      {==}
    case K.LaneGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{}:
      {==}
    case K.LaneOauth{}:
      {==}

def L.sub_drops_gemini_key(val):
  {==}

def L.sub_drops_gcp(val):
  {==}

def L.gemini_drops_gcp(val):
  {==}

def L.gcp_drops_gemini(val):
  {==}

def L.empty_ca_dropped(lane):
  match lane:
    case K.LaneSub{}:
      {==}
    case K.LaneGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{}:
      {==}
    case K.LaneOauth{}:
      {==}

def L.nonempty_ca_kept(lane):
  match lane:
    case K.LaneSub{}:
      {==}
    case K.LaneGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{}:
      {==}
    case K.LaneOauth{}:
      {==}

def L.empty_gemini_auth_dropped(lane):
  match lane:
    case K.LaneSub{}:
      {==}
    case K.LaneGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{}:
      {==}
    case K.LaneOauth{}:
      {==}

def L.empty_gcp_auth_dropped(lane):
  match lane:
    case K.LaneSub{}:
      {==}
    case K.LaneGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{}:
      {==}
    case K.LaneOauth{}:
      {==}

def L.absent_always_dropped(lane, cls):
  match lane cls:
    case K.LaneSub{} K.VarForbidden{}:
      {==}
    case K.LaneSub{} K.VarAllowlisted{}:
      {==}
    case K.LaneSub{} K.VarCaCert{}:
      {==}
    case K.LaneSub{} K.VarGeminiKey{}:
      {==}
    case K.LaneSub{} K.VarGcpPlatform{}:
      {==}
    case K.LaneGeminiKey{} K.VarForbidden{}:
      {==}
    case K.LaneGeminiKey{} K.VarAllowlisted{}:
      {==}
    case K.LaneGeminiKey{} K.VarCaCert{}:
      {==}
    case K.LaneGeminiKey{} K.VarGeminiKey{}:
      {==}
    case K.LaneGeminiKey{} K.VarGcpPlatform{}:
      {==}
    case K.LaneAgentPlatform{} K.VarForbidden{}:
      {==}
    case K.LaneAgentPlatform{} K.VarAllowlisted{}:
      {==}
    case K.LaneAgentPlatform{} K.VarCaCert{}:
      {==}
    case K.LaneAgentPlatform{} K.VarGeminiKey{}:
      {==}
    case K.LaneAgentPlatform{} K.VarGcpPlatform{}:
      {==}
    case K.LaneOauth{} K.VarForbidden{}:
      {==}
    case K.LaneOauth{} K.VarAllowlisted{}:
      {==}
    case K.LaneOauth{} K.VarCaCert{}:
      {==}
    case K.LaneOauth{} K.VarGeminiKey{}:
      {==}
    case K.LaneOauth{} K.VarGcpPlatform{}:
      {==}

def L.empty_xdg_uses_run_user():
  {==}

def L.non_linux_darwin_no_dbus_fallback(cur, has_uid, bus_exists):
  {==}

def L.non_linux_win32_no_dbus_fallback(cur, has_uid, bus_exists):
  {==}

def L.loopback_append_bounded(h1, h2, h3):
  match h1 h2 h3:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.oauth_drops_gemini_key(val):
  {==}

def L.oauth_drops_gcp(val):
  {==}
