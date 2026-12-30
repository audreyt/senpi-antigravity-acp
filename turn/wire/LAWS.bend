import Base
import ./kernel.bend as K

law live_execute:
  {K.bridge(True{}, True{}, False{}, True{}) == True{} : Bool}
law bad_bags:
  for execute: Bool
  for direct: Bool
  {K.bridge(True{}, False{}, direct, execute) == False{} : Bool}
law direct:
  {K.bridge(False{}, False{}, True{}, False{}) == True{} : Bool}
law spoof:
  for bags: Bool
  {K.bridge(False{}, bags, True{}, True{}) == False{} : Bool}
law unknown:
  for bags: Bool
  for execute: Bool
  {K.bridge(False{}, bags, False{}, execute) == False{} : Bool}
