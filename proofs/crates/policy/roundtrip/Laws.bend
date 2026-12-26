import Base
import ./Original.bend as K

def is_gate_allow(v: K.GateVerdict) -> Bool:
  match v:
    case K.GateAllow{_}:
      True{}
    case K.GateDeny{_}:
      False{}
