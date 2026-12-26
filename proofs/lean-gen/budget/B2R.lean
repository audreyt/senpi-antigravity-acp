import Std

namespace B2R

inductive NatList where
  | NatNil : NatList
  | NatCons : Nat → NatList → NatList

inductive PassId where
  | Pass1 : PassId
  | Pass2 : PassId
  | Pass3 : PassId

inductive SchemaKwClass where
  | KwStructural : SchemaKwClass
  | KwSchemaMap : SchemaKwClass
  | KwLiteral : SchemaKwClass
  | KwConstraint : SchemaKwClass
  | KwAnnotation : SchemaKwClass
  | KwOther : SchemaKwClass

inductive SuffixPlan where
  | MkSuffixPlan : Nat → Nat → Nat → SuffixPlan

inductive ImgKeepPlan where
  | MkImgKeepPlan : Nat → Nat → Nat → ImgKeepPlan

inductive ClipPlan where
  | ClipUnchanged : ClipPlan
  | ClipSlices : Nat → Nat → Nat → ClipPlan

inductive ToolExposure where
  | ExpDirect : ToolExposure
  | ExpSearch : ToolExposure
  | ExpHidden : ToolExposure

inductive PairNatNat where
  | TupleNatNat : Nat → Nat → PairNatNat

def nat_list_len (xs : NatList) : Nat :=
  (match xs with | NatList.NatNil => (0 : Nat) | NatList.NatCons _ b2r_local1 => ((nat_list_len b2r_local1) + (1 : Nat)))

def pass_rank (p : PassId) : Nat :=
  (match p with | PassId.Pass1 => (1 : Nat) | PassId.Pass2 => (2 : Nat) | PassId.Pass3 => (3 : Nat))

def select_compaction_pass (pass1_size : Nat) (pass2_size : Nat) (max_size : Nat) : PassId :=
  (if (Nat.ble pass1_size max_size) then PassId.Pass1 else (if (Nat.ble pass2_size max_size) then PassId.Pass2 else PassId.Pass3))

def can_collapse_const_union (branch_count : Nat) (all_const : Bool) (has_duplicates : Bool) (has_existing_enum : Bool) (has_dual_union : Bool) : Bool :=
  (let b2r_local2 := (Nat.ble (2 : Nat) branch_count); (let b2r_local3 := (all_const && ((!has_duplicates) && ((!has_existing_enum) && (!has_dual_union)))); (b2r_local2 && b2r_local3)))

def can_narrow_root_branch (additional_props_is_true : Bool) (has_recursive_uneval_props : Bool) (has_id_keyword : Bool) : Bool :=
  (additional_props_is_true && ((!has_recursive_uneval_props) && (!has_id_keyword)))

def should_preserve_verbatim (kw : SchemaKwClass) : Bool :=
  (match kw with | SchemaKwClass.KwLiteral => true | _ => false)

def compute_history_budget (total_cap : Nat) (reserved_overhead : Nat) (floor_cap : Nat) : Nat :=
  (let b2r_local5 := (total_cap - reserved_overhead); (let b2r_local6 := (if (Nat.blt b2r_local5 floor_cap) then floor_cap else b2r_local5); (min (total_cap : Nat) b2r_local6)))

def suffix_fit_cons (rest : SuffixPlan) (head : Nat) : SuffixPlan :=
  (match rest with | SuffixPlan.MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 => (SuffixPlan.MkSuffixPlan (b2r_local7 + (1 : Nat)) (head + b2r_local8) b2r_local9))

def plan_suffix_fit (costs : NatList) (budget : Nat) : SuffixPlan :=
  (match costs with | NatList.NatNil => (SuffixPlan.MkSuffixPlan (0 : Nat) (0 : Nat) (0 : Nat)) | NatList.NatCons b2r_local10 b2r_local11 => (if (Nat.ble b2r_local10 budget) then (suffix_fit_cons (plan_suffix_fit b2r_local11 (budget - b2r_local10)) b2r_local10) else (SuffixPlan.MkSuffixPlan (0 : Nat) (0 : Nat) ((nat_list_len b2r_local11) + (1 : Nat)))))

def image_keep_cons (rest : ImgKeepPlan) (head : Nat) : ImgKeepPlan :=
  (match rest with | ImgKeepPlan.MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 => (ImgKeepPlan.MkImgKeepPlan (b2r_local12 + (1 : Nat)) (head + b2r_local13) b2r_local14))

def plan_image_keep (sizes : NatList) (max_count : Nat) (max_bytes : Nat) : ImgKeepPlan :=
  (match sizes with | NatList.NatNil => (ImgKeepPlan.MkImgKeepPlan (0 : Nat) (0 : Nat) (0 : Nat)) | NatList.NatCons b2r_local15 b2r_local16 => (match max_count with | 0 => (ImgKeepPlan.MkImgKeepPlan (0 : Nat) (0 : Nat) ((nat_list_len b2r_local16) + (1 : Nat))) | Nat.succ b2r_local17 => (if (Nat.ble b2r_local15 max_bytes) then (image_keep_cons (plan_image_keep b2r_local16 b2r_local17 (max_bytes - b2r_local15)) b2r_local15) else (ImgKeepPlan.MkImgKeepPlan (0 : Nat) (0 : Nat) ((nat_list_len b2r_local16) + (1 : Nat))))))

def plan_tool_ref_count (item_count : Nat) (max_total : Nat) (footer_reserve : Nat) : Nat :=
  (min (item_count : Nat) (max_total - footer_reserve))

def Nat_div_go (p : PairNatNat) : Nat :=
  (match p with | PairNatNat.TupleNatNat b2r_local130 _ => b2r_local130)

def Nat_div (a : Nat) (b : Nat) : Nat :=
  (Nat_div_go (if ((b : Nat) == (0 : Nat)) then (PairNatNat.TupleNatNat (0 : Nat) a) else (PairNatNat.TupleNatNat (a / b) (a % b))))

def plan_clip (text_len : Nat) (max_len : Nat) (marker_len : Nat) : ClipPlan :=
  (let b2r_local18 := (max_len - marker_len); (let b2r_local19 := (Nat_div b2r_local18 (2 : Nat)); (let b2r_local20 := (b2r_local18 - b2r_local19); (if (Nat.ble text_len max_len) then ClipPlan.ClipUnchanged else (if (Nat.ble max_len marker_len) then (ClipPlan.ClipSlices (0 : Nat) (0 : Nat) max_len) else (ClipPlan.ClipSlices b2r_local20 b2r_local19 marker_len))))))

def clip_plan_len (plan : ClipPlan) (text_len : Nat) : Nat :=
  (match plan with | ClipPlan.ClipUnchanged => text_len | ClipPlan.ClipSlices b2r_local21 b2r_local22 b2r_local23 => ((b2r_local21 + b2r_local22) + b2r_local23))

def is_bridge_discoverable (exp : ToolExposure) : Bool :=
  (match exp with | ToolExposure.ExpDirect => true | ToolExposure.ExpSearch => true | ToolExposure.ExpHidden => false)

def cap_siblings (count : Nat) (cap : Nat) : Nat :=
  (min (count : Nat) cap)

def suffix_kept_cost (p : SuffixPlan) : Nat :=
  (match p with | SuffixPlan.MkSuffixPlan _ b2r_local119 _ => b2r_local119)

def suffix_total_count (p : SuffixPlan) : Nat :=
  (match p with | SuffixPlan.MkSuffixPlan b2r_local121 _ b2r_local123 => (b2r_local121 + b2r_local123))

def img_kept_count (p : ImgKeepPlan) : Nat :=
  (match p with | ImgKeepPlan.MkImgKeepPlan b2r_local124 _ _ => b2r_local124)

def img_kept_bytes (p : ImgKeepPlan) : Nat :=
  (match p with | ImgKeepPlan.MkImgKeepPlan _ b2r_local128 _ => b2r_local128)

theorem law_pass_select_fits_pass1 (p1 : Nat) (p2 : Nat) (slack : Nat) :
    (((select_compaction_pass p1 p2 (p1 + slack)) : PassId) = PassId.Pass1) := by
  try simp [select_compaction_pass]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_pass_select_falls_to_pass2 (cap : Nat) (gap : Nat) :
    (((select_compaction_pass (cap + ((1 : Nat) + gap)) cap cap) : PassId) = PassId.Pass2) := by
  try simp [select_compaction_pass]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_pass_select_falls_to_pass3 (cap : Nat) (gap1 : Nat) (gap2 : Nat) :
    (((select_compaction_pass (cap + ((1 : Nat) + gap1)) (cap + ((1 : Nat) + gap2)) cap) : PassId) = PassId.Pass3) := by
  try simp [select_compaction_pass]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_pass_select_monotone_when_p1_fits (p1 : Nat) (p2 : Nat) (cap : Nat) (extra : Nat) (h_0 : (((Nat.ble p1 cap) : Bool) = true)) :
    (((Nat.ble (pass_rank (select_compaction_pass p1 p2 (cap + extra))) (pass_rank (select_compaction_pass p1 p2 cap))) : Bool) = true) := by
  try simp [pass_rank, select_compaction_pass] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_pass_select_monotone_when_p2_fits (p1 : Nat) (p2 : Nat) (cap : Nat) (extra : Nat) (h_0 : (((Nat.ble p1 cap) : Bool) = false)) (h_1 : (((Nat.ble p2 cap) : Bool) = true)) :
    (((Nat.ble (pass_rank (select_compaction_pass p1 p2 (cap + extra))) (pass_rank (select_compaction_pass p1 p2 cap))) : Bool) = true) := by
  try simp [pass_rank, select_compaction_pass, Bool.eq_false_iff] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_pass_select_monotone_when_pass3 (p1 : Nat) (p2 : Nat) (cap : Nat) (extra : Nat) (h_0 : (((Nat.ble p1 cap) : Bool) = false)) (h_1 : (((Nat.ble p2 cap) : Bool) = false)) :
    (((Nat.ble (pass_rank (select_compaction_pass p1 p2 (cap + extra))) (pass_rank (select_compaction_pass p1 p2 cap))) : Bool) = true) := by
  try simp [pass_rank, select_compaction_pass, Bool.eq_false_iff] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_const_union_rejects_singleton (all_c : Bool) (dup : Bool) (en : Bool) (dual : Bool) :
    (((can_collapse_const_union (1 : Nat) all_c dup en dual) : Bool) = false) := by
  cases all_c
  all_goals cases dup
  all_goals cases en
  all_goals cases dual
  all_goals try simp [can_collapse_const_union, Bool.eq_false_iff]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_const_union_rejects_duplicates (n : Nat) (all_c : Bool) (en : Bool) (dual : Bool) :
    (((can_collapse_const_union n all_c true en dual) : Bool) = false) := by
  cases all_c
  all_goals cases en
  all_goals cases dual
  all_goals try simp [can_collapse_const_union, Bool.eq_false_iff]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_const_union_rejects_existing_enum (n : Nat) (all_c : Bool) (dup : Bool) (dual : Bool) :
    (((can_collapse_const_union n all_c dup true dual) : Bool) = false) := by
  cases all_c
  all_goals cases dup
  all_goals cases dual
  all_goals try simp [can_collapse_const_union, Bool.eq_false_iff]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_const_union_rejects_dual_union (n : Nat) (all_c : Bool) (dup : Bool) (en : Bool) :
    (((can_collapse_const_union n all_c dup en true) : Bool) = false) := by
  cases all_c
  all_goals cases dup
  all_goals cases en
  all_goals try simp [can_collapse_const_union, Bool.eq_false_iff]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_narrow_blocked_without_additional_true (rec_u : Bool) (has_id : Bool) :
    (((can_narrow_root_branch false rec_u has_id) : Bool) = false) := by
  cases rec_u
  all_goals cases has_id
  all_goals try simp [can_narrow_root_branch]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_narrow_blocked_by_recursive_uneval (add_t : Bool) (has_id : Bool) :
    (((can_narrow_root_branch add_t true has_id) : Bool) = false) := by
  cases add_t
  all_goals cases has_id
  all_goals try simp [can_narrow_root_branch]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_narrow_blocked_by_id (add_t : Bool) (rec_u : Bool) :
    (((can_narrow_root_branch add_t rec_u true) : Bool) = false) := by
  cases add_t
  all_goals cases rec_u
  all_goals try simp [can_narrow_root_branch]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_literal_keywords_always_verbatim :
    (((should_preserve_verbatim SchemaKwClass.KwLiteral) : Bool) = true) := by
  try simp [should_preserve_verbatim]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_history_budget_never_exceeds_total (total_cap : Nat) (overhead : Nat) (floor_cap : Nat) :
    (((Nat.ble (compute_history_budget total_cap overhead floor_cap) total_cap) : Bool) = true) := by
  try simp [compute_history_budget]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_suffix_fit_base_respects_budget (budget : Nat) :
    (((Nat.ble (suffix_kept_cost (plan_suffix_fit NatList.NatNil budget)) budget) : Bool) = true) := by
  try simp [nat_list_len, suffix_fit_cons, plan_suffix_fit, suffix_kept_cost]
  repeat (any_goals split)
  all_goals try simp [nat_list_len, plan_suffix_fit]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_suffix_fit_step_respects_budget (head : Nat) (tail : NatList) (budget : Nat) (h_0 : (((Nat.ble (suffix_kept_cost (plan_suffix_fit tail (budget - head))) (budget - head)) : Bool) = true)) :
    (((Nat.ble (suffix_kept_cost (plan_suffix_fit (NatList.NatCons head tail) budget)) budget) : Bool) = true) := by
  try simp [nat_list_len, suffix_fit_cons, plan_suffix_fit, suffix_kept_cost] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp [nat_list_len, plan_suffix_fit] at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_suffix_fit_base_conserves_count (budget : Nat) :
    (((suffix_total_count (plan_suffix_fit NatList.NatNil budget)) : Nat) = (nat_list_len NatList.NatNil)) := by
  try simp [nat_list_len, suffix_fit_cons, plan_suffix_fit, suffix_total_count]
  repeat (any_goals split)
  all_goals try simp [nat_list_len, plan_suffix_fit]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_suffix_fit_step_conserves_count (head : Nat) (tail : NatList) (budget : Nat) (h_0 : (((suffix_total_count (plan_suffix_fit tail (budget - head))) : Nat) = (nat_list_len tail))) :
    (((suffix_total_count (plan_suffix_fit (NatList.NatCons head tail) budget)) : Nat) = (nat_list_len (NatList.NatCons head tail))) := by
  try simp [nat_list_len, suffix_fit_cons, plan_suffix_fit, suffix_total_count] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp [nat_list_len, plan_suffix_fit] at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_image_keep_base_respects_count (max_count : Nat) (max_bytes : Nat) :
    (((Nat.ble (img_kept_count (plan_image_keep NatList.NatNil max_count max_bytes)) max_count) : Bool) = true) := by
  try simp [nat_list_len, image_keep_cons, plan_image_keep, img_kept_count]
  repeat (any_goals split)
  all_goals try simp [nat_list_len, plan_image_keep]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_image_keep_step_respects_count (head : Nat) (tail : NatList) (rem : Nat) (max_bytes : Nat) (h_0 : (((Nat.ble (img_kept_count (plan_image_keep tail rem (max_bytes - head))) rem) : Bool) = true)) :
    (((Nat.ble (img_kept_count (plan_image_keep (NatList.NatCons head tail) (rem + (1 : Nat)) max_bytes)) (rem + (1 : Nat))) : Bool) = true) := by
  try simp [nat_list_len, image_keep_cons, plan_image_keep, img_kept_count] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp [nat_list_len, plan_image_keep] at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_image_keep_base_respects_bytes (max_count : Nat) (max_bytes : Nat) :
    (((Nat.ble (img_kept_bytes (plan_image_keep NatList.NatNil max_count max_bytes)) max_bytes) : Bool) = true) := by
  try simp [nat_list_len, image_keep_cons, plan_image_keep, img_kept_bytes]
  repeat (any_goals split)
  all_goals try simp [nat_list_len, plan_image_keep]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_image_keep_step_respects_bytes (head : Nat) (tail : NatList) (rem : Nat) (max_bytes : Nat) (h_0 : (((Nat.ble (img_kept_bytes (plan_image_keep tail rem (max_bytes - head))) (max_bytes - head)) : Bool) = true)) :
    (((Nat.ble (img_kept_bytes (plan_image_keep (NatList.NatCons head tail) (rem + (1 : Nat)) max_bytes)) max_bytes) : Bool) = true) := by
  try simp [nat_list_len, image_keep_cons, plan_image_keep, img_kept_bytes] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp [nat_list_len, plan_image_keep] at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_tool_ref_reserves_footer (n : Nat) (max_total : Nat) (footer : Nat) (h_0 : (((Nat.ble footer max_total) : Bool) = true)) :
    (((Nat.ble ((plan_tool_ref_count n max_total footer) + footer) max_total) : Bool) = true) := by
  try simp [plan_tool_ref_count] at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_clip_unchanged_never_exceeds_max (text_len : Nat) (max_len : Nat) (marker_len : Nat) (h_0 : (((Nat.ble text_len max_len) : Bool) = true)) :
    (((Nat.ble (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len) : Bool) = true) := by
  try simp [Nat_div_go, Nat_div, plan_clip, clip_plan_len] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_clip_short_cap_never_exceeds_max (text_len : Nat) (max_len : Nat) (marker_len : Nat) (h_0 : (((Nat.ble text_len max_len) : Bool) = false)) (h_1 : (((Nat.ble max_len marker_len) : Bool) = true)) :
    (((Nat.ble (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len) : Bool) = true) := by
  try simp [Nat_div_go, Nat_div, plan_clip, clip_plan_len, Bool.eq_false_iff] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_clip_sliced_never_exceeds_max (text_len : Nat) (max_len : Nat) (marker_len : Nat) (h_0 : (((Nat.ble text_len max_len) : Bool) = false)) (h_1 : (((Nat.ble max_len marker_len) : Bool) = false)) :
    (((Nat.ble (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len) : Bool) = true) := by
  try simp [Nat_div_go, Nat_div, plan_clip, clip_plan_len, Bool.eq_false_iff] at *
  repeat (any_goals (first | split | split at *))
  all_goals try simp at *
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_hidden_not_discoverable :
    (((is_bridge_discoverable ToolExposure.ExpHidden) : Bool) = false) := by
  try simp [is_bridge_discoverable]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

theorem law_siblings_never_exceed_cap (count : Nat) (cap : Nat) :
    (((Nat.ble (cap_siblings count cap) cap) : Bool) = true) := by
  try simp [cap_siblings]
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_pass_select_fits_pass1
#print axioms B2R.law_pass_select_falls_to_pass2
#print axioms B2R.law_pass_select_falls_to_pass3
#print axioms B2R.law_pass_select_monotone_when_p1_fits
#print axioms B2R.law_pass_select_monotone_when_p2_fits
#print axioms B2R.law_pass_select_monotone_when_pass3
#print axioms B2R.law_const_union_rejects_singleton
#print axioms B2R.law_const_union_rejects_duplicates
#print axioms B2R.law_const_union_rejects_existing_enum
#print axioms B2R.law_const_union_rejects_dual_union
#print axioms B2R.law_narrow_blocked_without_additional_true
#print axioms B2R.law_narrow_blocked_by_recursive_uneval
#print axioms B2R.law_narrow_blocked_by_id
#print axioms B2R.law_literal_keywords_always_verbatim
#print axioms B2R.law_history_budget_never_exceeds_total
#print axioms B2R.law_suffix_fit_base_respects_budget
#print axioms B2R.law_suffix_fit_step_respects_budget
#print axioms B2R.law_suffix_fit_base_conserves_count
#print axioms B2R.law_suffix_fit_step_conserves_count
#print axioms B2R.law_image_keep_base_respects_count
#print axioms B2R.law_image_keep_step_respects_count
#print axioms B2R.law_image_keep_base_respects_bytes
#print axioms B2R.law_image_keep_step_respects_bytes
#print axioms B2R.law_tool_ref_reserves_footer
#print axioms B2R.law_clip_unchanged_never_exceeds_max
#print axioms B2R.law_clip_short_cap_never_exceeds_max
#print axioms B2R.law_clip_sliced_never_exceeds_max
#print axioms B2R.law_hidden_not_discoverable
#print axioms B2R.law_siblings_never_exceed_cap
