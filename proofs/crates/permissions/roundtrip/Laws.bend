import Base
import ./Original.bend as K

def is_reject_outcome(o: K.PermOutcome) -> Bool:
  match o:
    case K.PickRejectOnce{}:
      True{}
    case K.PickRejectAlways{}:
      True{}
    case _:
      False{}

def is_allow_outcome(o: K.PermOutcome) -> Bool:
  match o:
    case K.PickAllowOnce{}:
      True{}
    case K.PickAllowAlways{}:
      True{}
    case _:
      False{}

def decision_allowed(d: K.PermDecision) -> Bool:
  match d:
    case K.MkPermDecision{a, _}:
      a

def decision_outcome(d: K.PermDecision) -> K.PermOutcome:
  match d:
    case K.MkPermDecision{_, o}:
      o
