import Base
import ./kernel.bend as K

law equal_bags:
  {K.agree(True{}, True{}, True{}) == True{} : Bool}
law no_substitution:
  {K.agree(True{}, True{}, False{}) == False{} : Bool}
law no_wrong_name:
  for same: Bool
  {K.agree(True{}, False{}, same) == False{} : Bool}
law single_bag:
  for same: Bool
  for names: Bool
  {K.agree(False{}, names, same) == True{} : Bool}

law exact:
  for strict: Bool
  {K.binds(strict, True{}, True{}) == True{} : Bool}
law mismatch:
  for strict: Bool
  {K.binds(strict, True{}, False{}) == False{} : Bool}
law legacy_name_only:
  {K.binds(False{}, False{}, False{}) == True{} : Bool}
law strict_omitted:
  for empty: Bool
  {K.binds(True{}, False{}, empty) == empty : Bool}

law no_closed_turn:
  for strict: Bool
  for requested: Bool
  for found: Bool
  {K.release(False{}, strict, requested, found) == False{} : Bool}
law strict_requires_grant:
  for requested: Bool
  {K.release(True{}, True{}, requested, False{}) == False{} : Bool}
law no_replay:
  {K.release(True{}, False{}, True{}, False{}) == False{} : Bool}
law legacy_mcp:
  {K.release(True{}, False{}, False{}, False{}) == True{} : Bool}
law grant_accepted:
  for strict: Bool
  {K.release(True{}, strict, True{}, True{}) == True{} : Bool}
