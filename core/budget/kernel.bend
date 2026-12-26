import Base

# Schema compaction, history/image budgeting, tool-ref reserve, clipping, and discovery caps (C1, C2, M6, T8, T10).

type NatList is Data:
  NatNil{}
  NatCons{head: Nat, tail: NatList}

type PassId is Data:
  Pass1{}
  Pass2{}
  Pass3{}

# KwSchemaMap covers patternProperties/dependentSchemas; KwLiteral covers const/enum/default/examples.
type SchemaKwClass is Data:
  KwStructural{}
  KwSchemaMap{}
  KwLiteral{}
  KwConstraint{}
  KwAnnotation{}
  KwOther{}

type ToolExposure is Data:
  ExpDirect{}
  ExpSearch{}
  ExpHidden{}

type SuffixPlan is Data:
  MkSuffixPlan{kept_count: Nat, kept_cost: Nat, dropped_count: Nat}

type ImgKeepPlan is Data:
  MkImgKeepPlan{kept_count: Nat, kept_bytes: Nat, dropped_count: Nat}

type ClipPlan is Data:
  ClipUnchanged{}
  ClipSlices{head_len: Nat, tail_len: Nat, marker_len: Nat}

def nat_list_len(xs: NatList) -> Nat:
  match xs:
    case NatNil{}:
      0n
    case NatCons{head, tail}:
      1n+nat_list_len(tail)

def pass_rank(p: PassId) -> Nat:
  match p:
    case Pass1{}:
      1n
    case Pass2{}:
      2n
    case Pass3{}:
      3n

def select_compaction_pass(pass1_size: Nat, pass2_size: Nat, +max_size: Nat) -> PassId:
  Bool.pick(PassId, Nat.is_le(pass1_size, max_size), Pass1{},
    Bool.pick(PassId, Nat.is_le(pass2_size, max_size), Pass2{}, Pass3{}))

def can_collapse_const_union(branch_count: Nat, all_const: Bool, has_duplicates: Bool, has_existing_enum: Bool, has_dual_union: Bool) -> Bool:
  enough = Nat.is_le(2n, branch_count)
  clean = Bool.and(all_const, Bool.and(Bool.not(has_duplicates), Bool.and(Bool.not(has_existing_enum), Bool.not(has_dual_union))))
  Bool.and(enough, clean)

# Root-branch narrowing requires additionalProperties=true and forbids recursive unevaluatedProperties / $id (C1, C2).
def can_narrow_root_branch(additional_props_is_true: Bool, has_recursive_uneval_props: Bool, has_id_keyword: Bool) -> Bool:
  Bool.and(additional_props_is_true, Bool.and(Bool.not(has_recursive_uneval_props), Bool.not(has_id_keyword)))

# Literal keywords (const/enum/default/examples) are always preserved verbatim (M6).
def should_preserve_verbatim(kw: SchemaKwClass) -> Bool:
  match kw:
    case KwLiteral{}:
      True{}
    case _:
      False{}

def compute_history_budget(+total_cap: Nat, reserved_overhead: Nat, +floor_cap: Nat) -> Nat:
  +avail = Nat.sub(total_cap, reserved_overhead)
  floored = Bool.pick(Nat, Nat.is_lt(avail, floor_cap), floor_cap, avail)
  Nat.min(total_cap, floored)

def suffix_fit_cons(rest: SuffixPlan, head: Nat) -> SuffixPlan:
  match rest:
    case MkSuffixPlan{kc, kcost, dc}:
      MkSuffixPlan{1n+kc, Nat.add(head, kcost), dc}

# Costs are passed newest-first so contiguous suffix retention stops at the first item exceeding budget.
def plan_suffix_fit(costs: NatList, +budget: Nat) -> SuffixPlan:
  match costs:
    case NatNil{}:
      MkSuffixPlan{0n, 0n, 0n}
    case NatCons{+head, +tail}:
      Bool.pick(SuffixPlan, Nat.is_le(head, budget),
        suffix_fit_cons(plan_suffix_fit(tail, Nat.sub(budget, head)), head),
        MkSuffixPlan{0n, 0n, 1n+nat_list_len(tail)})

def image_keep_cons(rest: ImgKeepPlan, head: Nat) -> ImgKeepPlan:
  match rest:
    case MkImgKeepPlan{kc, kb, dc}:
      MkImgKeepPlan{1n+kc, Nat.add(head, kb), dc}

# Sizes are passed newest-first; stopping on first overflow keeps kept_count & kept_bytes monotone in both caps.
def plan_image_keep(sizes: NatList, max_count: Nat, +max_bytes: Nat) -> ImgKeepPlan:
  match sizes:
    case NatNil{}:
      MkImgKeepPlan{0n, 0n, 0n}
    case NatCons{+head, +tail}:
      match max_count:
        case 0n:
          MkImgKeepPlan{0n, 0n, 1n+nat_list_len(tail)}
        case 1n+rem_count:
          Bool.pick(ImgKeepPlan, Nat.is_le(head, max_bytes),
            image_keep_cons(plan_image_keep(tail, rem_count, Nat.sub(max_bytes, head)), head),
            MkImgKeepPlan{0n, 0n, 1n+nat_list_len(tail)})

# Always reserves footer_reserve slots for the omission footer (T8).
def plan_tool_ref_count(item_count: Nat, max_total: Nat, footer_reserve: Nat) -> Nat:
  Nat.min(item_count, Nat.sub(max_total, footer_reserve))

# Computes head/tail/marker lengths so clipped output never exceeds max_len (T10).
def plan_clip(+text_len: Nat, +max_len: Nat, +marker_len: Nat) -> ClipPlan:
  +body = Nat.sub(max_len, marker_len)
  +tail_len = Nat.div(body, 2n)
  head_len = Nat.sub(body, tail_len)
  Bool.pick(ClipPlan, Nat.is_le(text_len, max_len),
    ClipUnchanged{},
    Bool.pick(ClipPlan, Nat.is_le(max_len, marker_len),
      ClipSlices{0n, 0n, max_len},
      ClipSlices{head_len, tail_len, marker_len}))

def clip_plan_len(plan: ClipPlan, text_len: Nat) -> Nat:
  match plan:
    case ClipUnchanged{}:
      text_len
    case ClipSlices{head_len, tail_len, marker_len}:
      Nat.add(Nat.add(head_len, tail_len), marker_len)

def is_bridge_discoverable(exp: ToolExposure) -> Bool:
  match exp:
    case ExpDirect{}:
      True{}
    case ExpSearch{}:
      True{}
    case ExpHidden{}:
      False{}

def cap_siblings(count: Nat, cap: Nat) -> Nat:
  Nat.min(count, cap)
