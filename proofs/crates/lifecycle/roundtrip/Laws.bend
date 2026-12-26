import Base
import ./Original.bend as K

def is_delta_decision(d: K.ContDecision) -> Bool:
  match d:
    case K.ContDeltaIdle{}:
      True{}
    case _:
      False{}

def is_idle_phase(p: K.SessPhase) -> Bool:
  match p:
    case K.PhaseIdle{}:
      True{}
    case _:
      False{}
