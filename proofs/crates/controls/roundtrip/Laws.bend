import Base
import ./Original.bend as K

def rb_thought_cleared(v: K.ReadbackVerdict) -> Bool:
  match v:
    case K.RbOk{st}:
      match st:
        case K.MkCtrlState{hm, m, ht, t, s}:
          Bool.and(Bool.not(ht), K.opt_tier_eq(t, K.NoTier{}))
    case _:
      False{}
