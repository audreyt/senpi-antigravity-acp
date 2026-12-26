import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def Off(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def clash(p: {False{} == True{} : Bool}) -> Empty:
  %p : Off(_)
  Unit{}

def clash_tf(p: {True{} == False{} : Bool}) -> Empty:
  clash(Equal.sym(Bool, True{}, False{}, p))

law nat_is_le_refl_l:
  for +n: Nat
  {True{} == Nat.is_le(n, n) : Bool}
def nat_is_le_refl_l(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_is_le_refl_l(p)

law nat_is_le_refl:
  for +n: Nat
  {Nat.is_le(n, n) == True{} : Bool}
def nat_is_le_refl(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_is_le_refl(p)

law nat_is_le_zero_l:
  for b: Nat
  {Nat.is_le(0n, b) == True{} : Bool}
def nat_is_le_zero_l(b):
  match b:
    case 0n:
      {==}
    case 1n+bp:
      {==}

law nat_is_le_add_r_l:
  for +a: Nat
  for b: Nat
  {True{} == Nat.is_le(a, Nat.add(a, b)) : Bool}
def nat_is_le_add_r_l(a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          {==}
    case 1n+p:
      nat_is_le_add_r_l(p, b)

law nat_is_le_add_r:
  for +a: Nat
  for b: Nat
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}
def nat_is_le_add_r(a, b):
  Equal.sym(Bool, True{}, Nat.is_le(a, Nat.add(a, b)), nat_is_le_add_r_l(a, b))

law nat_is_le_add_succ_false_l:
  for +a: Nat
  for gap: Nat
  {False{} == Nat.is_le(Nat.add(a, 1n+gap), a) : Bool}
def nat_is_le_add_succ_false_l(a, gap):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_is_le_add_succ_false_l(p, gap)

law nat_is_le_min_r:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}
def nat_is_le_min_r(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_is_le_min_r(ap, bp)

law nat_is_le_min_l:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}
def nat_is_le_min_l(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_is_le_min_l(ap, bp)

law nat_is_le_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for _ : {Nat.is_le(a, b) == True{} : Bool}
  for _ : {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}
def nat_is_le_trans(a, b, c, hab, hbc):
  match a b c:
    case 0n _ _:
      nat_is_le_zero_l(c)
    case 1n+ap 0n _:
      Empty.absurd({Nat.is_le(1n+ap, c) == True{} : Bool}, clash(hab))
    case 1n+ap 1n+_ 0n:
      Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool}, clash(hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_is_le_trans(ap, bp, cp, hab, hbc)

law nat_sub_zero:
  for +b: Nat
  {Nat.sub(b, 0n) == b : Nat}
def nat_sub_zero(b):
  match b:
    case 0n:
      {==}
    case 1n+bp:
      {==}

law nat_is_le_add_budget:
  for +head: Nat
  for +rest: Nat
  for +budget: Nat
  for _ : {Nat.is_le(head, budget) == True{} : Bool}
  for _ : {Nat.is_le(rest, Nat.sub(budget, head)) == True{} : Bool}
  {Nat.is_le(Nat.add(head, rest), budget) == True{} : Bool}
def nat_is_le_add_budget(head, rest, budget, hh, hr):
  match head budget:
    case 0n b:
      %nat_sub_zero(b) : {Nat.is_le(rest, _) == True{} : Bool}
      hr
    case 1n+hp 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n+hp, rest), 0n) == True{} : Bool}, clash(hh))
    case 1n+hp 1n+bp:
      nat_is_le_add_budget(hp, rest, bp, hh, hr)

law nat_add_zero_r:
  for +b: Nat
  {b == Nat.add(b, 0n) : Nat}
def nat_add_zero_r(b):
  match b:
    case 0n:
      {==}
    case 1n+bp:
      %nat_add_zero_r(bp) : {1n+bp == 1n+_ : Nat}
      {==}

law nat_add_succ_r:
  for +x: Nat
  for y: Nat
  {1n+Nat.add(x, y) == Nat.add(x, 1n+y) : Nat}
def nat_add_succ_r(x, y):
  match x:
    case 0n:
      {==}
    case 1n+xp:
      %nat_add_succ_r(xp, y) : {1n+1n+Nat.add(xp, y) == 1n+_ : Nat}
      {==}

law nat_sub_add_cancel_le:
  for +a: Nat
  for +b: Nat
  for _ : {Nat.is_le(a, b) == True{} : Bool}
  {b == Nat.add(Nat.sub(b, a), a) : Nat}
def nat_sub_add_cancel_le(a, b, h):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      %nat_add_zero_r(bp) : {1n+bp == 1n+_ : Nat}
      {==}
    case 1n+ap 0n:
      Empty.absurd({0n == Nat.add(Nat.sub(0n, 1n+ap), 1n+ap) : Nat}, clash(h))
    case 1n+ap 1n+bp:
      %nat_add_succ_r(Nat.sub(bp, ap), ap) : {1n+bp == _ : Nat}
      %nat_sub_add_cancel_le(ap, bp, h) : {1n+bp == 1n+_ : Nat}
      {==}

law nat_add_comm:
  for +a: Nat
  for +b: Nat
  {Nat.add(b, a) == Nat.add(a, b) : Nat}
def nat_add_comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, b, Nat.add(b, 0n), nat_add_zero_r(b))
    case 1n+ap:
      %nat_add_succ_r(b, ap) : {_ == 1n+Nat.add(ap, b) : Nat}
      %Equal.sym(Nat, Nat.add(b, ap), Nat.add(ap, b), nat_add_comm(ap, b)) : {1n+_ == 1n+Nat.add(ap, b) : Nat}
      {==}

law nat_is_le_mono_add_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for _ : {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}
def nat_is_le_mono_add_r(a, b, c, h):
  match a b:
    case 0n _:
      %nat_add_comm(b, c) : {Nat.is_le(c, _) == True{} : Bool}
      nat_is_le_add_r(c, b)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n+ap, c), c) == True{} : Bool}, clash(h))
    case 1n+ap 1n+bp:
      nat_is_le_mono_add_r(ap, bp, c, h)

law nat_is_le_mono_add_budget:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for _ : {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, Nat.add(b, c)) == True{} : Bool}
def nat_is_le_mono_add_budget(a, b, c, h):
  nat_is_le_trans(a, b, Nat.add(b, c), h, nat_is_le_add_r(b, c))

law nat_is_le_succ_r:
  for +p: Nat
  {Nat.is_le(p, 1n+p) == True{} : Bool}
def nat_is_le_succ_r(p):
  match p:
    case 0n:
      {==}
    case 1n+pp:
      nat_is_le_succ_r(pp)

law div2_go_le:
  for +n: Nat
  for +d: Nat
  {Nat.is_le(Nat.div.go(Nat.divmod.go(n, 1n, d, 0n)), Nat.add(d, n)) == True{} : Bool}
def div2_go_le(n, d):
  match n:
    case 0n:
      %nat_add_zero_r(d) : {Nat.is_le(d, _) == True{} : Bool}
      nat_is_le_refl(d)
    case 1n:
      %nat_add_succ_r(d, 0n) : {Nat.is_le(d, _) == True{} : Bool}
      %nat_add_zero_r(d) : {Nat.is_le(d, 1n+_) == True{} : Bool}
      nat_is_le_succ_r(d)
    case 2n+p:
      ih = div2_go_le(p, 1n+d)
      %nat_add_succ_r(d, 1n+p) : {Nat.is_le(Nat.div.go(Nat.divmod.go(p, 1n, 1n+d, 0n)), _) == True{} : Bool}
      %nat_add_succ_r(d, p) : {Nat.is_le(Nat.div.go(Nat.divmod.go(p, 1n, 1n+d, 0n)), 1n+_) == True{} : Bool}
      nat_is_le_trans(Nat.div.go(Nat.divmod.go(p, 1n, 1n+d, 0n)), 1n+Nat.add(d, p), 2n+Nat.add(d, p), ih, nat_is_le_succ_r(1n+Nat.add(d, p)))

law nat_div_le_self:
  for +a: Nat
  {Nat.is_le(Nat.div(a, 2n), a) == True{} : Bool}
def nat_div_le_self(a):
  div2_go_le(a, 0n)

law nat_le_of_not_le:
  for +a: Nat
  for +b: Nat
  for _ : {Nat.is_le(a, b) == False{} : Bool}
  {Nat.is_le(b, a) == True{} : Bool}
def nat_le_of_not_le(a, b, h):
  match a b:
    case 0n _:
      Empty.absurd({Nat.is_le(b, 0n) == True{} : Bool}, clash_tf(Equal.trans(Bool, True{}, Nat.is_le(0n, b), False{}, Equal.sym(Bool, Nat.is_le(0n, b), True{}, nat_is_le_zero_l(b)), h)))
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_le_of_not_le(ap, bp, h)

def L.pass_select_fits_pass1(p1, p2, slack):
  %nat_is_le_add_r_l(p1, slack) : {Bool.pick(K.PassId, _, K.Pass1{}, Bool.pick(K.PassId, Nat.is_le(p2, Nat.add(p1, slack)), K.Pass2{}, K.Pass3{})) == K.Pass1{} : K.PassId}
  {==}

def L.pass_select_falls_to_pass2(cap, gap):
  %nat_is_le_add_succ_false_l(cap, gap) : {Bool.pick(K.PassId, _, K.Pass1{}, Bool.pick(K.PassId, Nat.is_le(cap, cap), K.Pass2{}, K.Pass3{})) == K.Pass2{} : K.PassId}
  %nat_is_le_refl_l(cap) : {Bool.pick(K.PassId, _, K.Pass2{}, K.Pass3{}) == K.Pass2{} : K.PassId}
  {==}

def L.pass_select_falls_to_pass3(cap, gap1, gap2):
  %nat_is_le_add_succ_false_l(cap, gap1) : {Bool.pick(K.PassId, _, K.Pass1{}, Bool.pick(K.PassId, Nat.is_le(Nat.add(cap, 1n+gap2), cap), K.Pass2{}, K.Pass3{})) == K.Pass3{} : K.PassId}
  %nat_is_le_add_succ_false_l(cap, gap2) : {Bool.pick(K.PassId, _, K.Pass2{}, K.Pass3{}) == K.Pass3{} : K.PassId}
  {==}

law pass_mono_helper:
  for b1: Bool
  for b2: Bool
  for c1: Bool
  for c2: Bool
  for _ : {Bool.pick(Bool, b1, c1, True{}) == True{} : Bool}
  for _ : {Bool.pick(Bool, b2, c2, True{}) == True{} : Bool}
  {Nat.is_le(K.pass_rank(Bool.pick(K.PassId, c1, K.Pass1{}, Bool.pick(K.PassId, c2, K.Pass2{}, K.Pass3{}))), K.pass_rank(Bool.pick(K.PassId, b1, K.Pass1{}, Bool.pick(K.PassId, b2, K.Pass2{}, K.Pass3{})))) == True{} : Bool}
def pass_mono_helper(b1, b2, c1, c2, h1, h2):
  match b1 b2 c1 c2:
    case True{} _ True{} _:
      {==}
    case True{} _ False{} _:
      Empty.absurd({Nat.is_le(K.pass_rank(Bool.pick(K.PassId, c2, K.Pass2{}, K.Pass3{})), 1n) == True{} : Bool}, clash(h1))
    case False{} True{} True{} _:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      Empty.absurd({Nat.is_le(3n, 2n) == True{} : Bool}, clash(h2))
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

law mono_imp:
  for +p: Nat
  for +cap: Nat
  for extra: Nat
  {Bool.pick(Bool, Nat.is_le(p, cap), Nat.is_le(p, Nat.add(cap, extra)), True{}) == True{} : Bool}
def mono_imp(p, cap, extra):
  match p cap:
    case 0n _:
      %Equal.sym(Bool, Nat.is_le(0n, cap), True{}, nat_is_le_zero_l(cap)) : {Bool.pick(Bool, _, Nat.is_le(0n, Nat.add(cap, extra)), True{}) == True{} : Bool}
      nat_is_le_zero_l(Nat.add(cap, extra))
    case 1n+_ 0n:
      {==}
    case 1n+pp 1n+cp:
      mono_imp(pp, cp, extra)

def L.pass_select_monotone_when_p1_fits(p1, p2, cap, extra, h):
  pass_mono_helper(Nat.is_le(p1, cap), Nat.is_le(p2, cap), Nat.is_le(p1, Nat.add(cap, extra)), Nat.is_le(p2, Nat.add(cap, extra)), mono_imp(p1, cap, extra), mono_imp(p2, cap, extra))

def L.pass_select_monotone_when_p2_fits(p1, p2, cap, extra, h1, h2):
  pass_mono_helper(Nat.is_le(p1, cap), Nat.is_le(p2, cap), Nat.is_le(p1, Nat.add(cap, extra)), Nat.is_le(p2, Nat.add(cap, extra)), mono_imp(p1, cap, extra), mono_imp(p2, cap, extra))

def L.pass_select_monotone_when_pass3(p1, p2, cap, extra, h1, h2):
  pass_mono_helper(Nat.is_le(p1, cap), Nat.is_le(p2, cap), Nat.is_le(p1, Nat.add(cap, extra)), Nat.is_le(p2, Nat.add(cap, extra)), mono_imp(p1, cap, extra), mono_imp(p2, cap, extra))

law bool_and_false_r:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}
def bool_and_false_r(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def L.const_union_rejects_singleton(all_c, dup, en, dual):
  {==}

def L.const_union_rejects_duplicates(n, all_c, en, dual):
  %Equal.sym(Bool, Bool.and(all_c, False{}), False{}, bool_and_false_r(all_c)) : {Bool.and(Nat.is_le(2n, n), _) == False{} : Bool}
  bool_and_false_r(Nat.is_le(2n, n))

def L.const_union_rejects_existing_enum(n, all_c, dup, dual):
  %Equal.sym(Bool, Bool.and(Bool.not(dup), False{}), False{}, bool_and_false_r(Bool.not(dup))) : {Bool.and(Nat.is_le(2n, n), Bool.and(all_c, _)) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(all_c, False{}), False{}, bool_and_false_r(all_c)) : {Bool.and(Nat.is_le(2n, n), _) == False{} : Bool}
  bool_and_false_r(Nat.is_le(2n, n))

def L.const_union_rejects_dual_union(n, all_c, dup, en):
  %Equal.sym(Bool, Bool.and(Bool.not(en), False{}), False{}, bool_and_false_r(Bool.not(en))) : {Bool.and(Nat.is_le(2n, n), Bool.and(all_c, Bool.and(Bool.not(dup), _))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(Bool.not(dup), False{}), False{}, bool_and_false_r(Bool.not(dup))) : {Bool.and(Nat.is_le(2n, n), Bool.and(all_c, _)) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(all_c, False{}), False{}, bool_and_false_r(all_c)) : {Bool.and(Nat.is_le(2n, n), _) == False{} : Bool}
  bool_and_false_r(Nat.is_le(2n, n))

def L.narrow_blocked_without_additional_true(rec_u, has_id):
  {==}

def L.narrow_blocked_by_recursive_uneval(add_t, has_id):
  bool_and_false_r(add_t)

def L.narrow_blocked_by_id(add_t, rec_u):
  %Equal.sym(Bool, Bool.and(Bool.not(rec_u), False{}), False{}, bool_and_false_r(Bool.not(rec_u))) : {Bool.and(add_t, _) == False{} : Bool}
  bool_and_false_r(add_t)

def L.literal_keywords_always_verbatim():
  {==}

def L.history_budget_never_exceeds_total(total_cap, overhead, floor_cap):
  nat_is_le_min_l(total_cap, Bool.pick(Nat, Nat.is_lt(Nat.sub(total_cap, overhead), floor_cap), floor_cap, Nat.sub(total_cap, overhead)))

law suffix_step_budget:
  for fits: Bool
  for +head: Nat
  for tail: K.NatList
  for +budget: Nat
  for _ : {Nat.is_le(head, budget) == fits : Bool}
  for r: K.SuffixPlan
  for _ : {Nat.is_le(L.suffix_kept_cost(r), Nat.sub(budget, head)) == True{} : Bool}
  {Nat.is_le(L.suffix_kept_cost(Bool.pick(K.SuffixPlan, fits, K.suffix_fit_cons(r, head), K.MkSuffixPlan{0n, 0n, 1n+K.nat_list_len(tail)})), budget) == True{} : Bool}
def suffix_step_budget(fits, head, tail, budget, h, r, hr):
  match fits r:
    case False{} _:
      nat_is_le_zero_l(budget)
    case True{} K.MkSuffixPlan{kc, kcost, dc}:
      nat_is_le_add_budget(head, kcost, budget, h, hr)

def L.suffix_fit_base_respects_budget(budget):
  nat_is_le_zero_l(budget)

def L.suffix_fit_step_respects_budget(head, tail, budget, ih):
  suffix_step_budget(Nat.is_le(head, budget), head, tail, budget, {==}, K.plan_suffix_fit(tail, Nat.sub(budget, head)), ih)

def L.suffix_fit_base_conserves_count(budget):
  {==}

law suffix_step_count:
  for fits: Bool
  for head: Nat
  for tail: K.NatList
  for r: K.SuffixPlan
  for _ : {L.suffix_total_count(r) == K.nat_list_len(tail) : Nat}
  {L.suffix_total_count(Bool.pick(K.SuffixPlan, fits, K.suffix_fit_cons(r, head), K.MkSuffixPlan{0n, 0n, 1n+K.nat_list_len(tail)})) == 1n+K.nat_list_len(tail) : Nat}
def suffix_step_count(fits, head, tail, r, hr):
  match fits r:
    case False{} _:
      {==}
    case True{} K.MkSuffixPlan{kc, kcost, dc}:
      %Equal.sym(Nat, Nat.add(kc, dc), K.nat_list_len(tail), hr) : {1n+_ == 1n+K.nat_list_len(tail) : Nat}
      {==}

def L.suffix_fit_step_conserves_count(head, tail, budget, ih):
  suffix_step_count(Nat.is_le(head, budget), head, tail, K.plan_suffix_fit(tail, Nat.sub(budget, head)), ih)

def L.image_keep_base_respects_count(max_count, max_bytes):
  nat_is_le_zero_l(max_count)

law image_step_count:
  for fits: Bool
  for head: Nat
  for tail: K.NatList
  for rem: Nat
  for r: K.ImgKeepPlan
  for _ : {Nat.is_le(L.img_kept_count(r), rem) == True{} : Bool}
  {Nat.is_le(L.img_kept_count(Bool.pick(K.ImgKeepPlan, fits, K.image_keep_cons(r, head), K.MkImgKeepPlan{0n, 0n, 1n+K.nat_list_len(tail)})), 1n+rem) == True{} : Bool}
def image_step_count(fits, head, tail, rem, r, hr):
  match fits r:
    case False{} _:
      {==}
    case True{} K.MkImgKeepPlan{kc, kb, dc}:
      hr

def L.image_keep_step_respects_count(head, tail, rem, max_bytes, ih):
  %nat_add_comm(rem, 1n) : {Nat.is_le(L.img_kept_count(K.plan_image_keep(K.NatCons{head, tail}, _, max_bytes)), _) == True{} : Bool}
  image_step_count(Nat.is_le(head, max_bytes), head, tail, rem, K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head)), ih)

def L.image_keep_base_respects_bytes(max_count, max_bytes):
  nat_is_le_zero_l(max_bytes)

law image_step_bytes:
  for fits: Bool
  for +head: Nat
  for tail: K.NatList
  for +max_bytes: Nat
  for _ : {Nat.is_le(head, max_bytes) == fits : Bool}
  for r: K.ImgKeepPlan
  for _ : {Nat.is_le(L.img_kept_bytes(r), Nat.sub(max_bytes, head)) == True{} : Bool}
  {Nat.is_le(L.img_kept_bytes(Bool.pick(K.ImgKeepPlan, fits, K.image_keep_cons(r, head), K.MkImgKeepPlan{0n, 0n, 1n+K.nat_list_len(tail)})), max_bytes) == True{} : Bool}
def image_step_bytes(fits, head, tail, max_bytes, h, r, hr):
  match fits r:
    case False{} _:
      nat_is_le_zero_l(max_bytes)
    case True{} K.MkImgKeepPlan{kc, kb, dc}:
      nat_is_le_add_budget(head, kb, max_bytes, h, hr)

def L.image_keep_step_respects_bytes(head, tail, rem, max_bytes, ih):
  %nat_add_comm(rem, 1n) : {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(K.NatCons{head, tail}, _, max_bytes)), max_bytes) == True{} : Bool}
  image_step_bytes(Nat.is_le(head, max_bytes), head, tail, max_bytes, {==}, K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head)), ih)

def L.tool_ref_reserves_footer(n, max_total, footer, h):
  h1 = nat_is_le_min_r(n, Nat.sub(max_total, footer))
  h2 = nat_is_le_mono_add_r(Nat.min(n, Nat.sub(max_total, footer)), Nat.sub(max_total, footer), footer, h1)
  %Equal.sym(Nat, max_total, Nat.add(Nat.sub(max_total, footer), footer), nat_sub_add_cancel_le(footer, max_total, h)) : {Nat.is_le(Nat.add(Nat.min(n, Nat.sub(max_total, footer)), footer), _) == True{} : Bool}
  h2

law clip_helper:
  for b1: Bool
  for b2: Bool
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for _ : {Nat.is_le(text_len, max_len) == b1 : Bool}
  for _ : {Nat.is_le(max_len, marker_len) == b2 : Bool}
  {Nat.is_le(K.clip_plan_len(Bool.pick(K.ClipPlan, b1, K.ClipUnchanged{}, Bool.pick(K.ClipPlan, b2, K.ClipSlices{0n, 0n, max_len}, K.ClipSlices{Nat.sub(Nat.sub(max_len, marker_len), Nat.div(Nat.sub(max_len, marker_len), 2n)), Nat.div(Nat.sub(max_len, marker_len), 2n), marker_len})), text_len), max_len) == True{} : Bool}
def clip_helper(b1, b2, text_len, max_len, marker_len, h1, h2):
  match b1 b2:
    case True{} _:
      h1
    case False{} True{}:
      nat_is_le_refl(max_len)
    case False{} False{}:
      hm = nat_le_of_not_le(max_len, marker_len, h2)
      %nat_sub_add_cancel_le(Nat.div(Nat.sub(max_len, marker_len), 2n), Nat.sub(max_len, marker_len), nat_div_le_self(Nat.sub(max_len, marker_len))) : {Nat.is_le(Nat.add(_, marker_len), max_len) == True{} : Bool}
      %nat_sub_add_cancel_le(marker_len, max_len, hm) : {Nat.is_le(_, max_len) == True{} : Bool}
      nat_is_le_refl(max_len)

def L.clip_unchanged_never_exceeds_max(text_len, max_len, marker_len, h):
  clip_helper(Nat.is_le(text_len, max_len), Nat.is_le(max_len, marker_len), text_len, max_len, marker_len, {==}, {==})

def L.clip_short_cap_never_exceeds_max(text_len, max_len, marker_len, h1, h2):
  clip_helper(Nat.is_le(text_len, max_len), Nat.is_le(max_len, marker_len), text_len, max_len, marker_len, {==}, {==})

def L.clip_sliced_never_exceeds_max(text_len, max_len, marker_len, h1, h2):
  clip_helper(Nat.is_le(text_len, max_len), Nat.is_le(max_len, marker_len), text_len, max_len, marker_len, {==}, {==})

def L.hidden_not_discoverable():
  {==}

def L.siblings_never_exceed_cap(count, cap):
  nat_is_le_min_r(count, cap)
