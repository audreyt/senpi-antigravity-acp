import B2R
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open B2R

namespace SenpiBudgetMathlib

/-- Universal `NatList` budget compliance for `plan_suffix_fit`. -/
theorem suffix_fit_respects_budget_all (xs : NatList) (budget : Nat) :
    suffix_kept_cost (plan_suffix_fit xs budget) ≤ budget := by
  induction xs generalizing budget with
  | NatNil =>
    have h := law_suffix_fit_base_respects_budget budget
    exact Nat.ble_eq.mp h
  | NatCons head tail ih =>
    have hstep := law_suffix_fit_step_respects_budget head tail budget
      (Nat.ble_eq.mpr (ih (budget - head)))
    exact Nat.ble_eq.mp hstep

/-- Universal `NatList` count conservation (`kept + dropped = length`) for `plan_suffix_fit`. -/
theorem suffix_fit_conserves_count_all (xs : NatList) (budget : Nat) :
    suffix_total_count (plan_suffix_fit xs budget) = nat_list_len xs := by
  induction xs generalizing budget with
  | NatNil => exact law_suffix_fit_base_conserves_count budget
  | NatCons head tail ih =>
    exact law_suffix_fit_step_conserves_count head tail budget (ih (budget - head))

/-- Universal count compliance for `plan_image_keep`. -/
theorem image_keep_respects_count_all (xs : NatList) (maxCount maxBytes : Nat) :
    img_kept_count (plan_image_keep xs maxCount maxBytes) ≤ maxCount := by
  induction xs generalizing maxCount maxBytes with
  | NatNil =>
    exact Nat.ble_eq.mp (law_image_keep_base_respects_count maxCount maxBytes)
  | NatCons head tail ih =>
    cases maxCount with
    | zero =>
      simp [plan_image_keep, img_kept_count]
    | succ rem =>
      have hstep := law_image_keep_step_respects_count head tail rem maxBytes
        (Nat.ble_eq.mpr (ih rem (maxBytes - head)))
      exact Nat.ble_eq.mp hstep

/-- Universal byte compliance for `plan_image_keep`. -/
theorem image_keep_respects_bytes_all (xs : NatList) (maxCount maxBytes : Nat) :
    img_kept_bytes (plan_image_keep xs maxCount maxBytes) ≤ maxBytes := by
  induction xs generalizing maxCount maxBytes with
  | NatNil =>
    exact Nat.ble_eq.mp (law_image_keep_base_respects_bytes maxCount maxBytes)
  | NatCons head tail ih =>
    cases maxCount with
    | zero =>
      simp [plan_image_keep, img_kept_bytes]
    | succ rem =>
      have hstep := law_image_keep_step_respects_bytes head tail rem maxBytes
        (Nat.ble_eq.mpr (ih rem (maxBytes - head)))
      exact Nat.ble_eq.mp hstep

/-- Total count (`kept + dropped`) extracted from an `ImgKeepPlan`. -/
def imgTotalCount : ImgKeepPlan → Nat
  | ImgKeepPlan.MkImgKeepPlan kc _ dc => kc + dc

/-- Universal count conservation for `plan_image_keep`. -/
theorem image_keep_conserves_count_all (xs : NatList) (maxCount maxBytes : Nat) :
    imgTotalCount (plan_image_keep xs maxCount maxBytes) = nat_list_len xs := by
  induction xs generalizing maxCount maxBytes with
  | NatNil => rfl
  | NatCons head tail ih =>
    cases maxCount with
    | zero =>
      simp [plan_image_keep, imgTotalCount, nat_list_len]
    | succ rem =>
      simp only [plan_image_keep]
      split
      · have ih' := ih rem (maxBytes - head)
        cases hrec : plan_image_keep tail rem (maxBytes - head) with
        | MkImgKeepPlan kc kb dc =>
          rw [hrec] at ih'
          simp only [image_keep_cons, imgTotalCount, nat_list_len] at ih' ⊢
          omega
      · simp [imgTotalCount, nat_list_len]

/-- `compute_history_budget` is antitone in `reserved_overhead`. -/
theorem compute_history_budget_antitone_overhead
    (totalCap floorCap : Nat) {ov₁ ov₂ : Nat} (hov : ov₁ ≤ ov₂) :
    compute_history_budget totalCap ov₂ floorCap ≤
      compute_history_budget totalCap ov₁ floorCap := by
  simp only [compute_history_budget]
  split <;> split <;> simp_all <;> omega

/-- `cap_siblings` forms an idempotent commutative associative meet (`min`). -/
theorem cap_siblings_comm (a b : Nat) : cap_siblings a b = cap_siblings b a := by
  simp [cap_siblings, Nat.min_comm]

theorem cap_siblings_assoc (a b c : Nat) :
    cap_siblings (cap_siblings a b) c = cap_siblings a (cap_siblings b c) := by
  simp [cap_siblings, Nat.min_assoc]

theorem cap_siblings_idem (a : Nat) : cap_siblings a a = a := by
  simp [cap_siblings]

/-- Batch `Finset.sum` count conservation for suffix plans across an arbitrary batch of prompts. -/
theorem batch_suffix_count_conservation {ι : Type*}
    (s : Finset ι) (costs : ι → NatList) (budget : ι → Nat) :
    (∑ i ∈ s, suffix_total_count (plan_suffix_fit (costs i) (budget i))) =
      ∑ i ∈ s, nat_list_len (costs i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact suffix_fit_conserves_count_all (costs i) (budget i)

/-- Batch `Finset.sum` budget compliance for suffix plans: kept cost + slack = budget per item. -/
theorem batch_suffix_cost_and_slack_conservation {ι : Type*}
    (s : Finset ι) (costs : ι → NatList) (budget : ι → Nat) :
    (∑ i ∈ s, suffix_kept_cost (plan_suffix_fit (costs i) (budget i))) +
      (∑ i ∈ s, (budget i - suffix_kept_cost (plan_suffix_fit (costs i) (budget i)))) =
      ∑ i ∈ s, budget i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hle := suffix_fit_respects_budget_all (costs i) (budget i)
  omega

/-- Batch `Finset.sum` image-byte conservation with slack across an arbitrary batch of turns. -/
theorem batch_image_bytes_and_slack_conservation {ι : Type*}
    (s : Finset ι) (sizes : ι → NatList) (maxCount maxBytes : ι → Nat) :
    (∑ i ∈ s, img_kept_bytes (plan_image_keep (sizes i) (maxCount i) (maxBytes i))) +
      (∑ i ∈ s, (maxBytes i - img_kept_bytes (plan_image_keep (sizes i) (maxCount i) (maxBytes i)))) =
      ∑ i ∈ s, maxBytes i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hle := image_keep_respects_bytes_all (sizes i) (maxCount i) (maxBytes i)
  omega

/-- Batch `Finset.sum` image count conservation (`kept + dropped = total images`). -/
theorem batch_image_count_conservation {ι : Type*}
    (s : Finset ι) (sizes : ι → NatList) (maxCount maxBytes : ι → Nat) :
    (∑ i ∈ s, imgTotalCount (plan_image_keep (sizes i) (maxCount i) (maxBytes i))) =
      ∑ i ∈ s, nat_list_len (sizes i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact image_keep_conserves_count_all (sizes i) (maxCount i) (maxBytes i)

/-- Batch `Finset.sum` history budget bound across sessions. -/
theorem batch_history_budget_le_total_cap {ι : Type*}
    (s : Finset ι) (totalCap overhead floorCap : ι → Nat) :
    (∑ i ∈ s, compute_history_budget (totalCap i) (overhead i) (floorCap i)) ≤
      ∑ i ∈ s, totalCap i := by
  apply Finset.sum_le_sum
  intro i _
  exact Nat.ble_eq.mp (law_history_budget_never_exceeds_total (totalCap i) (overhead i) (floorCap i))

/-- Batch `Finset.sum` tool-reference footer reservation (T8). -/
theorem batch_tool_ref_footer_reserve {ι : Type*}
    (s : Finset ι) (items maxTotal footer : ι → Nat)
    (hFooter : ∀ i ∈ s, footer i ≤ maxTotal i) :
    (∑ i ∈ s, plan_tool_ref_count (items i) (maxTotal i) (footer i)) +
      (∑ i ∈ s, footer i) ≤ ∑ i ∈ s, maxTotal i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.ble_eq.mp (law_tool_ref_reserves_footer (items i) (maxTotal i) (footer i)
    (Nat.ble_eq.mpr (hFooter i hi)))

/-- Batch `Finset.sum` sibling-cap upper bound. -/
theorem batch_cap_siblings_le_cap {ι : Type*}
    (s : Finset ι) (count cap : ι → Nat) :
    (∑ i ∈ s, cap_siblings (count i) (cap i)) ≤ ∑ i ∈ s, cap i := by
  apply Finset.sum_le_sum
  intro i _
  exact Nat.ble_eq.mp (law_siblings_never_exceed_cap (count i) (cap i))

end SenpiBudgetMathlib

#print axioms SenpiBudgetMathlib.suffix_fit_respects_budget_all
#print axioms SenpiBudgetMathlib.suffix_fit_conserves_count_all
#print axioms SenpiBudgetMathlib.image_keep_respects_count_all
#print axioms SenpiBudgetMathlib.image_keep_respects_bytes_all
#print axioms SenpiBudgetMathlib.image_keep_conserves_count_all
#print axioms SenpiBudgetMathlib.compute_history_budget_antitone_overhead
#print axioms SenpiBudgetMathlib.cap_siblings_comm
#print axioms SenpiBudgetMathlib.cap_siblings_assoc
#print axioms SenpiBudgetMathlib.cap_siblings_idem
#print axioms SenpiBudgetMathlib.batch_suffix_count_conservation
#print axioms SenpiBudgetMathlib.batch_suffix_cost_and_slack_conservation
#print axioms SenpiBudgetMathlib.batch_image_bytes_and_slack_conservation
#print axioms SenpiBudgetMathlib.batch_image_count_conservation
#print axioms SenpiBudgetMathlib.batch_history_budget_le_total_cap
#print axioms SenpiBudgetMathlib.batch_tool_ref_footer_reserve
#print axioms SenpiBudgetMathlib.batch_cap_siblings_le_cap
