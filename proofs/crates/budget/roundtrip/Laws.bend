import Base
import ./Original.bend as K

def suffix_kept_cost(p: K.SuffixPlan) -> Nat:
  match p:
    case K.MkSuffixPlan{kc, kcost, dc}:
      kcost

def suffix_total_count(p: K.SuffixPlan) -> Nat:
  match p:
    case K.MkSuffixPlan{kc, kcost, dc}:
      Nat.add(kc, dc)

def img_kept_count(p: K.ImgKeepPlan) -> Nat:
  match p:
    case K.MkImgKeepPlan{kc, kb, dc}:
      kc

def img_kept_bytes(p: K.ImgKeepPlan) -> Nat:
  match p:
    case K.MkImgKeepPlan{kc, kb, dc}:
      kb
