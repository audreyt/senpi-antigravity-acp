import Base
import ./kernel.bend as K

law explicit_denial_hides:
  {K.advertise(False{}, False{}) == False{} : Bool}
law login_available:
  {K.advertise(False{}, True{}) == True{} : Bool}
law enabled_visible:
  for unset: Bool
  {K.advertise(True{}, unset) == True{} : Bool}
