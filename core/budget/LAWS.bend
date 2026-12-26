import Base
import ./kernel.bend as K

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

law pass_select_fits_pass1:
  for +p1: Nat
  for p2: Nat
  for slack: Nat
  {K.select_compaction_pass(p1, p2, Nat.add(p1, slack)) == K.Pass1{} : K.PassId}

law pass_select_falls_to_pass2:
  for +cap: Nat
  for gap: Nat
  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap)), cap, cap) == K.Pass2{} : K.PassId}

law pass_select_falls_to_pass3:
  for +cap: Nat
  for gap1: Nat
  for gap2: Nat
  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap1)), Nat.add(cap, Nat.add(1n, gap2)), cap) == K.Pass3{} : K.PassId}

law pass_select_monotone_when_p1_fits:
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h: {Nat.is_le(p1, cap) == True{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}

law pass_select_monotone_when_p2_fits:
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h1: {Nat.is_le(p1, cap) == False{} : Bool}
  for h2: {Nat.is_le(p2, cap) == True{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}

law pass_select_monotone_when_pass3:
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h1: {Nat.is_le(p1, cap) == False{} : Bool}
  for h2: {Nat.is_le(p2, cap) == False{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}

law const_union_rejects_singleton:
  for all_c: Bool
  for dup: Bool
  for en: Bool
  for dual: Bool
  {K.can_collapse_const_union(1n, all_c, dup, en, dual) == False{} : Bool}

law const_union_rejects_duplicates:
  for n: Nat
  for all_c: Bool
  for en: Bool
  for dual: Bool
  {K.can_collapse_const_union(n, all_c, True{}, en, dual) == False{} : Bool}

law const_union_rejects_existing_enum:
  for n: Nat
  for all_c: Bool
  for dup: Bool
  for dual: Bool
  {K.can_collapse_const_union(n, all_c, dup, True{}, dual) == False{} : Bool}

law const_union_rejects_dual_union:
  for n: Nat
  for all_c: Bool
  for dup: Bool
  for en: Bool
  {K.can_collapse_const_union(n, all_c, dup, en, True{}) == False{} : Bool}

law narrow_blocked_without_additional_true:
  for rec_u: Bool
  for has_id: Bool
  {K.can_narrow_root_branch(False{}, rec_u, has_id) == False{} : Bool}

law narrow_blocked_by_recursive_uneval:
  for add_t: Bool
  for has_id: Bool
  {K.can_narrow_root_branch(add_t, True{}, has_id) == False{} : Bool}

law narrow_blocked_by_id:
  for add_t: Bool
  for rec_u: Bool
  {K.can_narrow_root_branch(add_t, rec_u, True{}) == False{} : Bool}

law literal_keywords_always_verbatim:
  {K.should_preserve_verbatim(K.KwLiteral{}) == True{} : Bool}

law history_budget_never_exceeds_total:
  for +total_cap: Nat
  for +overhead: Nat
  for +floor_cap: Nat
  {Nat.is_le(K.compute_history_budget(total_cap, overhead, floor_cap), total_cap) == True{} : Bool}

law suffix_fit_base_respects_budget:
  for budget: Nat
  {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(K.NatNil{}, budget)), budget) == True{} : Bool}

law suffix_fit_step_respects_budget:
  for +head: Nat
  for +tail: K.NatList
  for +budget: Nat
  for ih: {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(tail, Nat.sub(budget, head))), Nat.sub(budget, head)) == True{} : Bool}
  {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(K.NatCons{head, tail}, budget)), budget) == True{} : Bool}

law suffix_fit_base_conserves_count:
  for budget: Nat
  {suffix_total_count(K.plan_suffix_fit(K.NatNil{}, budget)) == K.nat_list_len(K.NatNil{}) : Nat}

law suffix_fit_step_conserves_count:
  for +head: Nat
  for +tail: K.NatList
  for +budget: Nat
  for ih: {suffix_total_count(K.plan_suffix_fit(tail, Nat.sub(budget, head))) == K.nat_list_len(tail) : Nat}
  {suffix_total_count(K.plan_suffix_fit(K.NatCons{head, tail}, budget)) == K.nat_list_len(K.NatCons{head, tail}) : Nat}

law image_keep_base_respects_count:
  for max_count: Nat
  for max_bytes: Nat
  {Nat.is_le(img_kept_count(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_count) == True{} : Bool}

law image_keep_step_respects_count:
  for +head: Nat
  for +tail: K.NatList
  for +rem: Nat
  for +max_bytes: Nat
  for ih: {Nat.is_le(img_kept_count(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), rem) == True{} : Bool}
  {Nat.is_le(img_kept_count(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), Nat.add(rem, 1n)) == True{} : Bool}

law image_keep_base_respects_bytes:
  for max_count: Nat
  for max_bytes: Nat
  {Nat.is_le(img_kept_bytes(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_bytes) == True{} : Bool}

law image_keep_step_respects_bytes:
  for +head: Nat
  for +tail: K.NatList
  for +rem: Nat
  for +max_bytes: Nat
  for ih: {Nat.is_le(img_kept_bytes(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), Nat.sub(max_bytes, head)) == True{} : Bool}
  {Nat.is_le(img_kept_bytes(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), max_bytes) == True{} : Bool}

law tool_ref_reserves_footer:
  for +n: Nat
  for +max_total: Nat
  for +footer: Nat
  for h: {Nat.is_le(footer, max_total) == True{} : Bool}
  {Nat.is_le(Nat.add(K.plan_tool_ref_count(n, max_total, footer), footer), max_total) == True{} : Bool}

law clip_unchanged_never_exceeds_max:
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h: {Nat.is_le(text_len, max_len) == True{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}

law clip_short_cap_never_exceeds_max:
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}
  for h2: {Nat.is_le(max_len, marker_len) == True{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}

law clip_sliced_never_exceeds_max:
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}
  for h2: {Nat.is_le(max_len, marker_len) == False{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}

law hidden_not_discoverable:
  {K.is_bridge_discoverable(K.ExpHidden{}) == False{} : Bool}

law siblings_never_exceed_cap:
  for count: Nat
  for +cap: Nat
  {Nat.is_le(K.cap_siblings(count, cap), cap) == True{} : Bool}
