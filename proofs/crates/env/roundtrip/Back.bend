import Base
import ./Original.bend as K
import ./bin.bend as B


# Whole-file AST, exact printer, chunked reassembly, queries, and syntactic/
# structural soundness checks for specs/Lib.antt. Shared and trusted.

type T is Data:
  Nm{s: String}
  Nu{s: String}
  Ap{f: T, x: T}
  ApNl{f: T, x: T}
  Pa{t: T}
  Op{o: String, x: T, y: T}
  Le{v: String, ty: Maybe<&2, String>, x: T, t: T}
  El{x: T, arms: T}
  Ar{c: String, vs: List<&2, String>, t: T, next: T}
  No{}

type Eq is Data:
  Eq{l: T, r: T}

type Imp is Data:
  ImpFrom{mod: String, items: List<&2, String>}
  ImpUse{mod: String, alias: String}

type CtorDecl is Data:
  CtorDecl{name: String, fields: List<&2, String>, result: String}

type DataDecl is Data:
  DataDecl{name: String, ctors: List<&2, CtorDecl>}

# `axiom` is absent by design.
type DefKind is Data:
  KAbbrev{}
  KUnfoldable{}
  KPub{}

type DefDecl is Data:
  DefDecl{kind: DefKind, name: String, sig: List<&2, String>, eqs: List<&2, Eq>}

type Param is Data:
  Param{v: String, ty: String}

type StepDecl is Data:
  StepDecl{name: String, params: List<&2, Param>, lhs: T, rhs: T, unf: Maybe<&2, String>, eqs: List<&2, Eq>}

type Item is Data:
  IData{d: DataDecl}
  IMutData{ds: List<&2, DataDecl>}
  IDef{d: DefDecl}
  IMutDef{ds: List<&2, DefDecl>}
  IStep{s: StepDecl}

type SpecFile is Data:
  SpecFile{imports: List<&2, Imp>, items: List<&2, Item>}

# --- Exact printer (SpecFile -> lines and chunked strings) ---

def words_to(xs: List<&2, String>, acc: String) -> String:
  match xs:
    case Nil{}: acc
    case x <> r: String.append(" ", String.append(x, words_to(r, acc)))
def bar_to(next: T, rest: String) -> String:
  match next:
    case No{}: rest
    case _: String.append(" | ", rest)
def let_ty_to(ty: Maybe<&2, String>, acc: String) -> String:
  match ty:
    case None{}: acc
    case Some{s}: String.append(" : ", String.append(s, acc))
def show_to(t: T, acc: String) -> String:
  match t:
    case Nm{s}: String.append(s, acc)
    case Nu{s}: String.append(s, acc)
    case Ap{f, x}: show_to(f, String.append(" ", show_to(x, acc)))
    case ApNl{f, x}: show_to(f, String.append("\n  ", show_to(x, acc)))
    case Pa{u}: String.append("(", show_to(u, String.append(")", acc)))
    case Op{o, x, y}: show_to(x, String.append(" ", String.append(o, String.append(" ", show_to(y, acc)))))
    case Le{v, ty, x, u}: String.append("let ", String.append(v, let_ty_to(ty, String.append(" = ", show_to(x, String.append(" in ", show_to(u, acc)))))))
    case El{x, arms}: String.append("elim ", show_to(x, String.append(" [ ", show_to(arms, String.append(" ]", acc)))))
    case Ar{c, vs, u, +next}: String.append(c, words_to(vs, String.append(" ↦ ", show_to(u, bar_to(next, show_to(next, acc))))))
    case No{}: acc

def show_imp(imp: Imp) -> String:
  match imp:
    case ImpFrom{mod, items}: String.concat(["from ", mod, " use ", String.join(items, ", ")])
    case ImpUse{mod, alias}: String.concat(["use ", mod, " as ", alias])
def show_imps(imps: List<&2, Imp>) -> List<&2, String>:
  List.foldr(&2, Imp, List<&2, String>, imp => r => show_imp(imp) <> r, imps, Nil{})
def show_ctors(cs: List<&2, CtorDecl>, +indent: String) -> List<&2, String>:
  match cs:
    case Nil{}: Nil{}
    case CtorDecl{name, fields, res} <> r: String.concat([indent, "  ", name, " : ", String.join(List.append(&2, String, fields, [res]), " → ")]) <> show_ctors(r, indent)
def show_data(d: DataDecl, +indent: String) -> List<&2, String>:
  DataDecl{name, ctors} = d
  String.concat([indent, "pub data ", name, " : Type 0 where"]) <> show_ctors(ctors, indent)
def show_mut_datas(ds: List<&2, DataDecl>, first: Bool) -> List<&2, String>:
  match ds first:
    case Nil{} _: Nil{}
    case d <> r True{}: List.append(&2, String, show_data(d, "  "), show_mut_datas(r, False{}))
    case d <> r False{}: "" <> List.append(&2, String, show_data(d, "  "), show_mut_datas(r, False{}))
def show_kind(k: DefKind) -> String:
  match k:
    case KAbbrev{}: "abbrev pub "
    case KUnfoldable{}: "unfoldable pub "
    case KPub{}: "pub "
def show_eq(e: Eq, indent: String) -> String:
  Eq{l, r} = e
  String.append(indent, show_to(l, String.append(" = ", show_to(r, ""))))
def show_eqs(es: List<&2, Eq>, +indent: String) -> List<&2, String>:
  match es:
    case Nil{}: Nil{}
    case e <> r: show_eq(e, indent) <> show_eqs(r, indent)
def show_def(d: DefDecl, +indent: String) -> List<&2, String>:
  DefDecl{kind, name, sig, eqs} = d
  String.concat([indent, show_kind(kind), name, " : ", String.join(sig, " → ")]) <> show_eqs(eqs, indent)
def show_mut_defs(ds: List<&2, DefDecl>, first: Bool) -> List<&2, String>:
  match ds first:
    case Nil{} _: Nil{}
    case d <> r True{}: List.append(&2, String, show_def(d, "  "), show_mut_defs(r, False{}))
    case d <> r False{}: "" <> List.append(&2, String, show_def(d, "  "), show_mut_defs(r, False{}))
def show_params_to(ps: List<&2, Param>, acc: String) -> String:
  match ps:
    case Nil{}: acc
    case Param{v, ty} <> Nil{}: String.concat(["(", v, " : ", ty, ")", acc])
    case Param{v, ty} <> r: String.concat(["(", v, " : ", ty, ") ", show_params_to(r, acc)])
def show_step(s: StepDecl) -> List<&2, String>:
  StepDecl{name, params, lhs, rhs, unf, eqs} = s
  +body = show_eqs(eqs, "")
  String.concat(["pub ", name, " : ", show_params_to(params, String.append(" → ", show_to(lhs, String.append(" ≡ ", show_to(rhs, "")))))]) <> Maybe.default(&2, List<&2, String>, Maybe.map(&2, String, List<&2, String>, u => String.append("unfolding ", u) <> body, unf), body)
def show_item(it: Item) -> List<&2, String>:
  match it:
    case IData{d}: show_data(d, "")
    case IMutData{ds}: "mutual" <> show_mut_datas(ds, True{})
    case IDef{d}: show_def(d, "")
    case IMutDef{ds}: "abbrev mutual" <> show_mut_defs(ds, True{})
    case IStep{s}: show_step(s)
def show_items(its: List<&2, Item>) -> List<&2, String>:
  List.foldr(&2, Item, List<&2, String>, it => r => "" <> List.append(&2, String, show_item(it), r), its, Nil{})
def show_file(sf: SpecFile) -> List<&2, String>:
  SpecFile{imps, its} = sf
  List.append(&2, String, show_imps(imps), show_items(its))
def unlines(ls: List<&2, String>) -> String:
  List.foldr(&2, String, String, l => r => String.append(l, String.append("\n", r)), ls, "")
def map_unlines(cs: List<&2, List<&2, String>>) -> List<&2, String>:
  List.foldr(&2, List<&2, String>, List<&2, String>, c => r => unlines(c) <> r, cs, Nil{})

# --- Queries over SpecFile ---

def str_in(+s: String, xs: List<&2, String>) -> Bool:
  List.contains(String, String.eq, xs, s)
def str_list_eq(a: List<&2, String>, b: List<&2, String>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> r y <> q: Bool.and(String.eq(x, y), str_list_eq(r, q))
    case _ _: False{}
# Generated names often differ only at the end. Reversing each name once
# preserves equality and puts the distinguishing suffix first.
def distinct_sorted(xs: List<&2, String>) -> Bool:
  match xs:
    case x <> +y <> r: Bool.and(Bool.not(String.eq(x, y)), distinct_sorted(y <> r))
    case _: True{}
def no_dups(xs: List<&2, String>) -> Bool:
  keys = List.foldr(&2, String, List<&2, String>, x => r => String.reverse(x) <> r, xs, Nil{})
  distinct_sorted(List.sort(~String, ~String.is_le, keys))
def all_str_in(xs: List<&2, String>, +ys: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(str_in(x, ys), all_str_in(r, ys))
def none_in(xs: List<&2, String>, +ys: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(Bool.not(str_in(x, ys)), none_in(r, ys))
def items_datas(its: List<&2, Item>) -> List<&2, DataDecl>:
  match its:
    case Nil{}: Nil{}
    case IData{d} <> r: d <> items_datas(r)
    case IMutData{ds} <> r: List.append(&2, DataDecl, ds, items_datas(r))
    case _ <> r: items_datas(r)
def file_datas(sf: SpecFile) -> List<&2, DataDecl>:
  SpecFile{_, its} = sf
  items_datas(its)
def items_defs(its: List<&2, Item>) -> List<&2, DefDecl>:
  match its:
    case Nil{}: Nil{}
    case IDef{d} <> r: d <> items_defs(r)
    case IMutDef{ds} <> r: List.append(&2, DefDecl, ds, items_defs(r))
    case _ <> r: items_defs(r)
def file_defs(sf: SpecFile) -> List<&2, DefDecl>:
  SpecFile{_, its} = sf
  items_defs(its)
def find_data_go(ds: List<&2, DataDecl>, +name: String) -> Maybe<&2, DataDecl>:
  match ds:
    case Nil{}: None{}
    case DataDecl{+dn, cs} <> r: Bool.pick(Maybe<&2, DataDecl>, String.eq(dn, name), Some{DataDecl{dn, cs}}, find_data_go(r, name))
def find_def_go(ds: List<&2, DefDecl>, +name: String) -> Maybe<&2, DefDecl>:
  match ds:
    case Nil{}: None{}
    case DefDecl{k, +dn, sig, eqs} <> r: Bool.pick(Maybe<&2, DefDecl>, String.eq(dn, name), Some{DefDecl{k, dn, sig, eqs}}, find_def_go(r, name))
def ctor_names(cs: List<&2, CtorDecl>) -> List<&2, String>:
  match cs:
    case Nil{}: Nil{}
    case CtorDecl{n, _, _} <> r: n <> ctor_names(r)
def all_ctor_names(ds: List<&2, DataDecl>) -> List<&2, String>:
  match ds:
    case Nil{}: Nil{}
    case DataDecl{_, cs} <> r: List.append(&2, String, ctor_names(cs), all_ctor_names(r))
def all_data_names(ds: List<&2, DataDecl>) -> List<&2, String>:
  match ds:
    case Nil{}: Nil{}
    case DataDecl{n, _} <> r: n <> all_data_names(r)
def all_def_names(ds: List<&2, DefDecl>) -> List<&2, String>:
  match ds:
    case Nil{}: Nil{}
    case DefDecl{_, n, _, _} <> r: n <> all_def_names(r)
def def_sig(sf: SpecFile, name: String) -> Maybe<&2, List<&2, String>>:
  Maybe.map(&2, DefDecl, List<&2, String>, \{DefDecl: _ => _ => sig => _ => sig}, find_def_go(file_defs(sf), name))
def def_eqs(sf: SpecFile, name: String) -> List<&2, Eq>:
  Maybe.default(&2, List<&2, Eq>, Maybe.map(&2, DefDecl, List<&2, Eq>, \{DefDecl: _ => _ => _ => eqs => eqs}, find_def_go(file_defs(sf), name)), Nil{})
def ctor_in_data(sf: SpecFile, dname: String, +cname: String) -> Bool:
  Maybe.default(&2, Bool, Maybe.map(&2, DataDecl, Bool, \{DataDecl: _ => cs => str_in(cname, ctor_names(cs))}, find_data_go(file_datas(sf), dname)), False{})
def find_ctor_go(cs: List<&2, CtorDecl>, +cname: String) -> Maybe<&2, CtorDecl>:
  match cs:
    case Nil{}: None{}
    case CtorDecl{+n, fs, res} <> r: Bool.pick(Maybe<&2, CtorDecl>, String.eq(n, cname), Some{CtorDecl{n, fs, res}}, find_ctor_go(r, cname))
def find_ctor(sf: SpecFile, dname: String, cname: String) -> Maybe<&2, CtorDecl>:
  Maybe.bind(&2, DataDecl, CtorDecl, find_data_go(file_datas(sf), dname), \{DataDecl: _ => cs => find_ctor_go(cs, cname)})
def data_ctor_count(sf: SpecFile, dname: String) -> Maybe<&2, Nat>:
  Maybe.map(&2, DataDecl, Nat, \{DataDecl: _ => cs => List.length(&2, CtorDecl, cs)}, find_data_go(file_datas(sf), dname))

# --- Whole-file trust checks: imports_ok, datas_ok, eq_heads_ok, str_helpers_ok ---

def base_prelude_items() -> List<&2, String>:
  ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb",
   "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]
def extra_prelude_items() -> List<&2, String>:
  ["◌*◌", "◌/◌", "◌%◌", "◌^◌", "bit_and", "bit_or", "bit_xor"]
def imp_is_base_prelude(imp: Imp) -> Bool:
  match imp:
    case ImpFrom{mod, items}: Bool.and(String.eq(mod, "RattleGenerated.Prelude"), str_list_eq(items, base_prelude_items()))
    case _: False{}
def imp_is_pinned(imp: Imp) -> Bool:
  match imp:
    case ImpFrom{+mod, +items}:
      Bool.or(Bool.and(String.eq(mod, "RattleGenerated.Prelude"), Bool.or(str_list_eq(items, base_prelude_items()), Bool.and(no_dups(items), all_str_in(items, extra_prelude_items())))),
      Bool.or(Bool.and(String.eq(mod, "Rattle.core.specs.Traits.Cmp"), str_list_eq(items, ["text_eq"])),
      Bool.or(Bool.and(String.eq(mod, "Prim.Native.Nat"), Bool.or(str_list_eq(items, ["◌-◌"]), str_list_eq(items, ["zero", "suc"]))),
              Bool.and(String.eq(mod, "std.Path"), str_list_eq(items, ["refl", "◌≡◌"])))))
    case ImpUse{+mod, +alias}:
      Bool.or(Bool.and(String.eq(mod, "RattleIeee.Arithmetic"), String.eq(alias, "b2r_arith")),
      Bool.or(Bool.and(String.eq(mod, "RattleIeee.Bits"), String.eq(alias, "b2r_bits")),
      Bool.or(Bool.and(String.eq(mod, "RattleIeee.Compare"), String.eq(alias, "b2r_compare")),
      Bool.or(Bool.and(String.eq(mod, "RattleIeee.Convert"), String.eq(alias, "b2r_convert")),
      Bool.or(Bool.and(String.eq(mod, "RattleIeee.Float"), String.eq(alias, "b2r_float")),
      Bool.or(Bool.and(String.eq(mod, "RattleIntegers.Integer"), String.eq(alias, "b2r_integer")),
      Bool.or(Bool.and(String.eq(mod, "Rattle.core.specs.Numbers.Int.Conversions"), String.eq(alias, "b2r_numbers")),
              Bool.and(String.eq(mod, "Rattle.core.specs"), String.eq(alias, "b2r_core")))))))))
def imported_names(imps: List<&2, Imp>) -> List<&2, String>:
  match imps:
    case Nil{}: Nil{}
    case ImpFrom{_, items} <> r: List.append(&2, String, items, imported_names(r))
    case ImpUse{_, alias} <> r: alias <> imported_names(r)
def needs_import(s: String) -> Bool:
  match s:
    case "bit_and": True{}
    case "bit_or": True{}
    case "bit_xor": True{}
    case "zero": True{}
    case "suc": True{}
    case "text_eq": True{}
    case _: False{}
def expr_ops_ok(t: T, +imp_names: List<&2, String>) -> Bool:
  match t:
    case Nm{+s}: Bool.pick(Bool, needs_import(s), str_in(s, imp_names), True{})
    case Nu{_}: True{}
    case Ap{f, x}: Bool.and(expr_ops_ok(f, imp_names), expr_ops_ok(x, imp_names))
    case ApNl{f, x}: Bool.and(expr_ops_ok(f, imp_names), expr_ops_ok(x, imp_names))
    case Pa{u}: expr_ops_ok(u, imp_names)
    case Op{o, x, y}: Bool.and(str_in(String.concat(["◌", o, "◌"]), imp_names), Bool.and(expr_ops_ok(x, imp_names), expr_ops_ok(y, imp_names)))
    case Le{_, _, x, u}: Bool.and(expr_ops_ok(x, imp_names), expr_ops_ok(u, imp_names))
    case El{x, arms}: Bool.and(expr_ops_ok(x, imp_names), expr_ops_ok(arms, imp_names))
    case Ar{_, _, u, next}: Bool.and(expr_ops_ok(u, imp_names), expr_ops_ok(next, imp_names))
    case No{}: True{}
def eqs_ops_ok(es: List<&2, Eq>, +imp_names: List<&2, String>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, r} <> rest: Bool.and(expr_ops_ok(l, imp_names), Bool.and(expr_ops_ok(r, imp_names), eqs_ops_ok(rest, imp_names)))
def defs_ops_ok(ds: List<&2, DefDecl>, +imp_names: List<&2, String>) -> Bool:
  match ds:
    case Nil{}: True{}
    case DefDecl{_, _, _, eqs} <> rest: Bool.and(eqs_ops_ok(eqs, imp_names), defs_ops_ok(rest, imp_names))
def imports_ok(+sf: SpecFile) -> Bool:
  SpecFile{+imps, _} = sf
  +inames = imported_names(imps)
  locals = List.append(&2, String, all_data_names(file_datas(sf)), List.append(&2, String, all_ctor_names(file_datas(sf)), all_def_names(file_defs(sf))))
  Bool.and(List.all(&2, Imp, imp_is_pinned, imps), Bool.and(List.any(&2, Imp, imp_is_base_prelude, imps), Bool.and(defs_ops_ok(file_defs(sf), inames), none_in(locals, inames))))

def ctors_return_type(cs: List<&2, CtorDecl>, +dname: String) -> Bool:
  match cs:
    case Nil{}: True{}
    case CtorDecl{_, _, res} <> r: Bool.and(String.eq(res, dname), ctors_return_type(r, dname))
def data_return_ok(d: DataDecl) -> Bool:
  match d:
    case DataDecl{_, Nil{}}: False{}
    case DataDecl{+dname, c <> cs}: ctors_return_type(c <> cs, dname)
def datas_ok(+sf: SpecFile) -> Bool:
  +ds = file_datas(sf)
  Bool.and(List.all(&2, DataDecl, data_return_ok, ds),
    no_dups(List.append(&2, String, "Bool" <> "ℕ" <> all_data_names(ds), List.append(&2, String, "true" <> "false" <> all_ctor_names(ds), all_def_names(file_defs(sf))))))

def eq_lhs_ok(t: T, +expected: String, need: Nat) -> Bool:
  match t:
    case Nm{s}: Bool.and(String.eq(s, expected), Nat.is_eq(need, 0n))
    case Ap{f, _}:
      match need:
        case 0n: False{}
        case 1n+p: eq_lhs_ok(f, expected, p)
    case _: False{}
def def_eqs_head_ok(es: List<&2, Eq>, +name: String, +arity: Nat) -> Bool:
  match es:
    case Nil{}: False{}
    case Eq{l, _} <> Nil{}: eq_lhs_ok(l, name, arity)
    case Eq{l, _} <> r: Bool.and(eq_lhs_ok(l, name, arity), def_eqs_head_ok(r, name, arity))
def defs_heads_check(n: Nat, name: String, eqs: List<&2, Eq>) -> Bool:
  match n:
    case 0n: False{}
    case 1n+arity: def_eqs_head_ok(eqs, name, arity)
def def_head_ok(d: DefDecl) -> Bool:
  DefDecl{_, name, sig, eqs} = d
  defs_heads_check(List.length(&2, String, sig), name, eqs)
def eq_heads_ok(sf: SpecFile) -> Bool:
  List.all(&2, DefDecl, def_head_ok, file_defs(sf))

def is_str_eq_def(d: DefDecl) -> Bool:
  match d:
    case DefDecl{KAbbrev{}, +name, sig, Con{e1, Nil{}}}:
      Bool.and(str_list_eq(sig, ["List ℕ", "List ℕ", "Bool"]), String.eq(show_eq(e1, ""), String.append(name, " a b = text_eq a b")))
    case _: False{}
def is_str_empty_def(d: DefDecl) -> Bool:
  match d:
    case DefDecl{KAbbrev{}, +name, sig, Con{e1, Con{e2, Nil{}}}}:
      Bool.and(str_list_eq(sig, ["List ℕ", "Bool"]), Bool.and(String.eq(show_eq(e1, ""), String.append(name, " [] = true")), String.eq(show_eq(e2, ""), String.append(name, " (_ ∷ _) = false"))))
    case _: False{}
def str_helpers_ok(+sf: SpecFile) -> Bool:
  Bool.and(List.any(&2, DefDecl, is_str_eq_def, file_defs(sf)), List.any(&2, DefDecl, is_str_empty_def, file_defs(sf)))

# --- Exact AnTT readability check (lexical rules, precedence, associativity) ---

# Match the ASCII literals directly instead of ordering 32-bit words for each bound.
def decimal_digit(c: Char) -> Bool:
  match c:
    case '0': True{}
    case '1': True{}
    case '2': True{}
    case '3': True{}
    case '4': True{}
    case '5': True{}
    case '6': True{}
    case '7': True{}
    case '8': True{}
    case '9': True{}
    case _: False{}
def all_digits(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(decimal_digit(c), all_digits(r))
def is_number(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{'0', r}: String.eq(r, "")
    case SCon{c, r}: Bool.and(decimal_digit(c), all_digits(r))
type NameChar is Data:
  Letter{}
  Joint{}
  Other{}
def alpha_char(c: Char) -> NameChar:
  match c:
    case 'a': Letter{}
    case 'b': Letter{}
    case 'c': Letter{}
    case 'd': Letter{}
    case 'e': Letter{}
    case 'f': Letter{}
    case 'g': Letter{}
    case 'h': Letter{}
    case 'i': Letter{}
    case 'j': Letter{}
    case 'k': Letter{}
    case 'l': Letter{}
    case 'm': Letter{}
    case 'n': Letter{}
    case 'o': Letter{}
    case 'p': Letter{}
    case 'q': Letter{}
    case 'r': Letter{}
    case 's': Letter{}
    case 't': Letter{}
    case 'u': Letter{}
    case 'v': Letter{}
    case 'w': Letter{}
    case 'x': Letter{}
    case 'y': Letter{}
    case 'z': Letter{}
    case 'A': Letter{}
    case 'B': Letter{}
    case 'C': Letter{}
    case 'D': Letter{}
    case 'E': Letter{}
    case 'F': Letter{}
    case 'G': Letter{}
    case 'H': Letter{}
    case 'I': Letter{}
    case 'J': Letter{}
    case 'K': Letter{}
    case 'L': Letter{}
    case 'M': Letter{}
    case 'N': Letter{}
    case 'O': Letter{}
    case 'P': Letter{}
    case 'Q': Letter{}
    case 'R': Letter{}
    case 'S': Letter{}
    case 'T': Letter{}
    case 'U': Letter{}
    case 'V': Letter{}
    case 'W': Letter{}
    case 'X': Letter{}
    case 'Y': Letter{}
    case 'Z': Letter{}
    case _: Other{}
def name_char(c: Char) -> NameChar:
  match c:
    case '_': Letter{}
    case '-': Joint{}
    case '.': Joint{}
    case +x: Bool.pick(NameChar, decimal_digit(x), Letter{}, alpha_char(x))
def name_step(k: NameChar, joint: Bool, rest: Bool -> Bool) -> Bool:
  match k joint:
    case Letter{} _: rest(False{})
    case Joint{} False{}: rest(True{})
    case _ _: False{}
def is_name_rest(s: String, +joint: Bool) -> Bool:
  match s:
    case SNil{}: Bool.not(joint)
    case SCon{c, r}: name_step(name_char(c), joint, j => is_name_rest(r, j))
# The first character must be a letter. Only the rest may contain
# digits, underscores or joints.
def is_name(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case "let": False{}
    case "in": False{}
    case "elim": False{}
    case SCon{c, r}: name_step(alpha_char(c), True{}, j => is_name_rest(r, j))
def is_type(+s: String) -> Bool:
  Bool.or(str_in(s, ["ℕ", "List ℕ"]), is_name(s))
def level(+o: String) -> Nat:
  Bool.pick(Nat, String.eq(o, "||"), 1n,
  Bool.pick(Nat, String.eq(o, "&&"), 2n,
  Bool.pick(Nat, str_in(o, ["+", "-"]), 3n,
  Bool.pick(Nat, String.eq(o, "∷"), 4n,
  Bool.pick(Nat, str_in(o, ["*", "/", "%"]), 5n,
  Bool.pick(Nat, String.eq(o, "^"), 6n, 0n))))))
def left_level(+o: String) -> Nat:
  Bool.pick(Nat, str_in(o, ["∷", "^"]), 1n+level(o), level(o))
def right_level(+o: String) -> Nat:
  Bool.pick(Nat, str_in(o, ["∷", "^"]), level(o), 1n+level(o))

type Place is Data:
  Level{n: Nat}
  FirstCase{}
  NextCase{}

def let_type_reads(ty: Maybe<&2, String>) -> Bool:
  Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, s => is_type(s), ty), True{})
def inputs_read(vs: List<&2, String>) -> Bool:
  match vs:
    case Nil{}: True{}
    case +v <> +r: Bool.and(Bool.or(String.eq(v, "_"), Bool.and(is_name(v), Bool.not(str_in(v, r)))), inputs_read(r))
def reads(t: T, +at: Place, +left: Bool, +broken: Bool) -> Bool:
  match t at:
    case Nm{+s} Level{_}: Bool.or(is_name(s), Bool.or(String.eq(s, "[]"), Bool.and(left, String.eq(s, "_"))))
    case Nu{s} Level{_}: is_number(s)
    case Pa{u} Level{_}: reads(u, Level{0n}, left, broken)
    case Ap{f, x} Level{n}: Bool.and(Nat.is_le(n, 7n), Bool.and(reads(f, Level{7n}, left, broken), reads(x, Level{8n}, left, broken)))
    case ApNl{f, x} Level{n}: Bool.and(Bool.and(broken, Nat.is_le(n, 7n)), Bool.and(reads(f, Level{7n}, left, broken), reads(x, Level{8n}, left, broken)))
    case Op{+o, x, y} Level{n}:
      Bool.and(Bool.and(Nat.is_gt(level(o), 0n), Nat.is_le(n, level(o))),
      Bool.and(reads(x, Level{left_level(o)}, left, broken), reads(y, Level{right_level(o)}, left, broken)))
    case Le{v, ty, x, u} Level{n}:
      Bool.and(Bool.and(Nat.is_eq(n, 0n), Bool.and(Bool.not(left), Bool.and(is_name(v), let_type_reads(ty)))),
      Bool.and(reads(x, Level{1n}, False{}, broken), reads(u, Level{0n}, False{}, broken)))
    case El{x, arms} Level{n}:
      Bool.and(Bool.and(Nat.is_eq(n, 0n), Bool.not(left)), Bool.and(reads(x, Level{8n}, False{}, broken), reads(arms, FirstCase{}, False{}, broken)))
    case Ar{c, vs, u, next} FirstCase{}:
      Bool.and(Bool.and(is_name(c), inputs_read(vs)), Bool.and(reads(u, Level{0n}, False{}, broken), reads(next, NextCase{}, False{}, broken)))
    case Ar{c, vs, u, next} NextCase{}:
      Bool.and(Bool.and(is_name(c), inputs_read(vs)), Bool.and(reads(u, Level{0n}, False{}, broken), reads(next, NextCase{}, False{}, broken)))
    case No{} NextCase{}: True{}
    case _ _: False{}
def eqs_read(es: List<&2, Eq>, +broken: Bool) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, r} <> rest: Bool.and(reads(l, Level{7n}, True{}, False{}), Bool.and(reads(r, Level{0n}, False{}, broken), eqs_read(rest, broken)))
def ctor_reads(c: CtorDecl) -> Bool:
  CtorDecl{name, fields, result} = c
  Bool.and(Bool.and(is_name(name), is_type(result)), List.all(&2, String, x => is_type(x), fields))
def data_reads(d: DataDecl) -> Bool:
  DataDecl{name, ctors} = d
  Bool.and(is_name(name), List.all(&2, CtorDecl, ctor_reads, ctors))
def def_reads(d: DefDecl, +broken: Bool) -> Bool:
  DefDecl{_, name, sig, eqs} = d
  Bool.and(Bool.and(is_name(name), List.all(&2, String, x => is_type(x), sig)), eqs_read(eqs, broken))
def param_reads(p: Param) -> Bool:
  Param{v, ty} = p
  Bool.and(is_name(v), is_type(ty))
def step_reads(s: StepDecl) -> Bool:
  StepDecl{name, params, lhs, rhs, unf, eqs} = s
  Bool.and(Bool.and(is_name(name), List.all(&2, Param, param_reads, params)),
  Bool.and(Bool.and(reads(lhs, Level{1n}, False{}, False{}), reads(rhs, Level{1n}, False{}, False{})),
  Bool.and(let_type_reads(unf), eqs_read(eqs, False{}))))
def item_reads(it: Item) -> Bool:
  match it:
    case IData{d}: data_reads(d)
    case IMutData{ds}: List.all(&2, DataDecl, data_reads, ds)
    case IDef{d}: def_reads(d, True{})
    case IMutDef{ds}: List.all(&2, DefDecl, d => def_reads(d, False{}), ds)
    case IStep{s}: step_reads(s)
def file_reads(sf: SpecFile) -> Bool:
  SpecFile{_, its} = sf
  List.all(&2, Item, item_reads, its)


# ---------------------------------------------------------------------------
# Crate table (constructors, signatures, and bijections proved against spec()).
# ---------------------------------------------------------------------------
type Ty is Data:
  Big{}
  Num{}
  Boo{}
  T_EnvLane{}
  T_EnvVarClass{}
  T_ValState{}
  T_EnvKeep{}
  T_HostOs{}
  T_RuntimeDirAction{}
  T_DbusAction{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_EnvLane{}: K.EnvLane
    case T_EnvVarClass{}: K.EnvVarClass
    case T_ValState{}: K.ValState
    case T_EnvKeep{}: K.EnvKeep
    case T_HostOs{}: K.HostOs
    case T_RuntimeDirAction{}: K.RuntimeDirAction
    case T_DbusAction{}: K.DbusAction

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_EnvLane{}: K.EnvLane
    case T_EnvVarClass{}: K.EnvVarClass
    case T_ValState{}: K.ValState
    case T_EnvKeep{}: K.EnvKeep
    case T_HostOs{}: K.HostOs
    case T_RuntimeDirAction{}: K.RuntimeDirAction
    case T_DbusAction{}: K.DbusAction

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_EnvLane{}: "EnvLane"
    case T_EnvVarClass{}: "EnvVarClass"
    case T_ValState{}: "ValState"
    case T_EnvKeep{}: "EnvKeep"
    case T_HostOs{}: "HostOs"
    case T_RuntimeDirAction{}: "RuntimeDirAction"
    case T_DbusAction{}: "DbusAction"

type SigTy is Data:
  SigTy{args: List<&2, Ty>, ret: Ty}

def map_antt(ts: List<&2, Ty>) -> List<&2, String>:
  match ts:
    case Nil{}: Nil{}
    case t <> r: antt_type(t) <> map_antt(r)

def antt_sig(s: SigTy) -> List<&2, String>:
  SigTy{args, ret} = s
  List.append(&2, String, map_antt(args), [antt_type(ret)])

def fn_type_go(args: List<&2, Ty>, ret: Ty) -> Type:
  match args:
    case Nil{}: OrigTy(ret)
    case t <> r: OrigTy(t) -> fn_type_go(r, ret)

def fn_type(s: SigTy) -> Type:
  SigTy{args, ret} = s
  fn_type_go(args, ret)

type Val is Data:
  Ok{t: Ty, v: El(t)}
  Bad{}

def app_el(-A: Data, -B: Type, x: A, f: A -> B) -> B:
  f(x)

def fits_loopback_append_count_fits(+a0: Bool, +a1: Bool, +a2: Bool) -> Bool:
  match a0 a1 a2:
    case +has_localhost +has_ipv4 +has_ipv6:
      Bool.and(B.fits_u64(Nat.add(K.missing_one(has_ipv4), K.missing_one(has_ipv6))), B.fits_u64(Nat.add(K.missing_one(has_localhost), Nat.add(K.missing_one(has_ipv4), K.missing_one(has_ipv6)))))

def c_true(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{Boo{}, True{}}
    case _: Bad{}

def c_false(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{Boo{}, False{}}
    case _: Bad{}

def c_zero(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{Num{}, Zero{}}
    case _: Bad{}

def c_suc(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{Num{}, Succ{a0}}
    case _: Bad{}

def c_LaneSub(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvLane{}, K.LaneSub{}}
    case _: Bad{}

def c_LaneGeminiKey(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvLane{}, K.LaneGeminiKey{}}
    case _: Bad{}

def c_LaneAgentPlatform(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvLane{}, K.LaneAgentPlatform{}}
    case _: Bad{}

def c_LaneOauth(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvLane{}, K.LaneOauth{}}
    case _: Bad{}

def c_VarAllowlisted(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvVarClass{}, K.VarAllowlisted{}}
    case _: Bad{}

def c_VarCaCert(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvVarClass{}, K.VarCaCert{}}
    case _: Bad{}

def c_VarGeminiKey(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvVarClass{}, K.VarGeminiKey{}}
    case _: Bad{}

def c_VarGcpPlatform(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvVarClass{}, K.VarGcpPlatform{}}
    case _: Bad{}

def c_VarForbidden(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvVarClass{}, K.VarForbidden{}}
    case _: Bad{}

def c_ValAbsent(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ValState{}, K.ValAbsent{}}
    case _: Bad{}

def c_ValEmpty(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ValState{}, K.ValEmpty{}}
    case _: Bad{}

def c_ValNonEmpty(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ValState{}, K.ValNonEmpty{}}
    case _: Bad{}

def c_DropVar(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvKeep{}, K.DropVar{}}
    case _: Bad{}

def c_KeepVar(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvKeep{}, K.KeepVar{}}
    case _: Bad{}

def c_OsLinux(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HostOs{}, K.OsLinux{}}
    case _: Bad{}

def c_OsDarwin(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HostOs{}, K.OsDarwin{}}
    case _: Bad{}

def c_OsWin32(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HostOs{}, K.OsWin32{}}
    case _: Bad{}

def c_KeepRuntimeDir(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RuntimeDirAction{}, K.KeepRuntimeDir{}}
    case _: Bad{}

def c_UseRunUserUid(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RuntimeDirAction{}, K.UseRunUserUid{}}
    case _: Bad{}

def c_LeaveRuntimeDirUnset(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RuntimeDirAction{}, K.LeaveRuntimeDirUnset{}}
    case _: Bad{}

def c_KeepDbus(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DbusAction{}, K.KeepDbus{}}
    case _: Bad{}

def c_UseRunUserBus(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DbusAction{}, K.UseRunUserBus{}}
    case _: Bad{}

def c_LeaveDbusUnset(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DbusAction{}, K.LeaveDbusUnset{}}
    case _: Bad{}

def g_loopback_append_count_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{Boo{}, fits_loopback_append_count_fits(a0, a1, a2)}
    case _: Bad{}

def f_filter_env_var(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_EnvLane{}, +a0}, Con{Ok{T_EnvVarClass{}, +a1}, Con{Ok{T_ValState{}, +a2}, Nil{}}}}: Ok{T_EnvKeep{}, K.filter_env_var(a0, a1, a2)}
    case _: Bad{}

def f_resolve_linux_runtime_dir(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostOs{}, +a0}, Con{Ok{T_ValState{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_RuntimeDirAction{}, K.resolve_linux_runtime_dir(a0, a1, a2, a3)}
    case _: Bad{}

def f_resolve_linux_dbus(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostOs{}, +a0}, Con{Ok{T_ValState{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_DbusAction{}, K.resolve_linux_dbus(a0, a1, a2, a3)}
    case _: Bad{}

def f_missing_one(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Nil{}}: Ok{Num{}, K.missing_one(a0)}
    case _: Bad{}

def f_loopback_append_count(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{Num{}, K.loopback_append_count(a0, a1, a2)}
    case _: Bad{}

def p_not(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Nil{}}: Ok{Boo{}, Bool.not(a0)}
    case _: Bad{}

def p_leb(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, Nat.is_le(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_le(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, B.bin_is_le(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_le(b0, b1)}
    case _: Bad{}

def p_ltb(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, Nat.is_lt(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_lt(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, B.bin_is_lt(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_lt(b0, b1)}
    case _: Bad{}

def p_eqb(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, Nat.is_eq(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_eq(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, B.bin_is_eq(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, B.bin_is_eq(b0, b1)}
    case _: Bad{}

def p_min(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Num{}, Nat.min(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_min(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, B.bin_min(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_min(b0, b1)}
    case _: Bad{}

def p_max(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Num{}, Nat.max(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_max(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, B.bin_max(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_max(b0, b1)}
    case _: Bad{}

def p_bit_and(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Num{}, B.bin_to_nat(B.bin_and(B.nat_to_bin(a0), B.nat_to_bin(a1)))}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_and(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, B.bin_and(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_and(b0, b1)}
    case _: Bad{}

def p_bit_or(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Num{}, B.bin_to_nat(B.bin_or(B.nat_to_bin(a0), B.nat_to_bin(a1)))}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_or(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, B.bin_or(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_or(b0, b1)}
    case _: Bad{}

def p_bit_xor(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Num{}, B.bin_to_nat(B.bin_xor(B.nat_to_bin(a0), B.nat_to_bin(a1)))}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_xor(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, B.bin_xor(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, B.bin_xor(b0, b1)}
    case _: Bad{}

def p_cond(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, c}, Con{Ok{Num{}, x}, Con{Ok{Num{}, y}, Nil{}}}}: Ok{Num{}, Bool.pick(Nat, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{Boo{}, x}, Con{Ok{Boo{}, y}, Nil{}}}}: Ok{Boo{}, Bool.pick(Bool, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_EnvLane{}, x}, Con{Ok{T_EnvLane{}, y}, Nil{}}}}: Ok{T_EnvLane{}, Bool.pick(K.EnvLane, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_EnvVarClass{}, x}, Con{Ok{T_EnvVarClass{}, y}, Nil{}}}}: Ok{T_EnvVarClass{}, Bool.pick(K.EnvVarClass, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ValState{}, x}, Con{Ok{T_ValState{}, y}, Nil{}}}}: Ok{T_ValState{}, Bool.pick(K.ValState, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_EnvKeep{}, x}, Con{Ok{T_EnvKeep{}, y}, Nil{}}}}: Ok{T_EnvKeep{}, Bool.pick(K.EnvKeep, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HostOs{}, x}, Con{Ok{T_HostOs{}, y}, Nil{}}}}: Ok{T_HostOs{}, Bool.pick(K.HostOs, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_RuntimeDirAction{}, x}, Con{Ok{T_RuntimeDirAction{}, y}, Nil{}}}}: Ok{T_RuntimeDirAction{}, Bool.pick(K.RuntimeDirAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_DbusAction{}, x}, Con{Ok{T_DbusAction{}, y}, Nil{}}}}: Ok{T_DbusAction{}, Bool.pick(K.DbusAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{Big{}, x}, Con{Ok{Big{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{Big{}, x}, Con{Ok{Num{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, x, B.nat_to_bin(y))}
    case Con{Ok{Boo{}, c}, Con{Ok{Num{}, x}, Con{Ok{Big{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, B.nat_to_bin(x), y)}
    case _: Bad{}

def lazy_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})

def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})

def name_t_n_2(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eepVar"), _ => c_KeepVar(xs), _ => lazy_val(String.eq(s, "eepRuntimeDir"), _ => c_KeepRuntimeDir(xs), _ => lazy_val(String.eq(s, "eepDbus"), _ => c_KeepDbus(xs), _ => Bad{})))

def name_t_go_10(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "gentPlatform"), _ => c_LaneAgentPlatform(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 71), _ => lazy_val(String.eq(r, "eminiKey"), _ => c_LaneGeminiKey(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "auth"), _ => c_LaneOauth(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "ub"), _ => c_LaneSub(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_9(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_10(xs, c, r)

def name_t_go_8(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_9(xs, r), _ => Bad{})

def name_t_n_7(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_8(xs, c, r)

def name_t_go_6(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_7(xs, r), _ => Bad{})

def name_t_n_5(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_6(xs, c, r)

def name_t_n_11(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "aveRuntimeDirUnset"), _ => c_LeaveRuntimeDirUnset(xs), _ => lazy_val(String.eq(s, "aveDbusUnset"), _ => c_LeaveDbusUnset(xs), _ => Bad{}))

def name_t_go_4(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_5(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_11(xs, r), _ => Bad{}))

def name_t_n_3(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_4(xs, c, r)

def name_t_n_12(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "sLinux"), _ => c_OsLinux(xs), _ => lazy_val(String.eq(s, "sDarwin"), _ => c_OsDarwin(xs), _ => lazy_val(String.eq(s, "sWin32"), _ => c_OsWin32(xs), _ => Bad{})))

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "seRunUserUid"), _ => c_UseRunUserUid(xs), _ => lazy_val(String.eq(s, "seRunUserBus"), _ => c_UseRunUserBus(xs), _ => Bad{}))

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "Absent"), _ => c_ValAbsent(xs), _ => lazy_val(String.eq(s, "Empty"), _ => c_ValEmpty(xs), _ => lazy_val(String.eq(s, "NonEmpty"), _ => c_ValNonEmpty(xs), _ => Bad{})))

def name_t_n_21(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eminiKey"), _ => c_VarGeminiKey(xs), _ => lazy_val(String.eq(s, "cpPlatform"), _ => c_VarGcpPlatform(xs), _ => Bad{}))

def name_t_go_20(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "llowlisted"), _ => c_VarAllowlisted(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "aCert"), _ => c_VarCaCert(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "orbidden"), _ => c_VarForbidden(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 71), _ => name_t_n_21(xs, r), _ => Bad{})))

def name_t_n_19(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_20(xs, c, r)

def name_t_go_17(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_18(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_19(xs, r), _ => Bad{}))

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_17(xs, c, r)

def name_t_go_15(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_16(xs, r), _ => Bad{})

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_15(xs, c, r)

def name_t_n_22(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "it_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "it_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "it_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_n_23(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "alse"), _ => c_false(xs), _ => lazy_val(String.eq(s, "ilter_env_var"), _ => f_filter_env_var(xs), _ => Bad{}))

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "opback_append_count_fits"), _ => g_loopback_append_count_fits(xs), _ => lazy_val(String.eq(s, "opback_append_count"), _ => f_loopback_append_count(xs), _ => Bad{}))

def name_t_go_25(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "b"), _ => p_leb(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 111), _ => name_t_n_26(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "b"), _ => p_ltb(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_25(xs, c, r)

def name_t_n_27(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "issing_one"), _ => f_missing_one(xs), _ => lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{})))

def name_t_n_28(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "esolve_linux_runtime_dir"), _ => f_resolve_linux_runtime_dir(xs), _ => lazy_val(String.eq(s, "esolve_linux_dbus"), _ => f_resolve_linux_dbus(xs), _ => Bad{}))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_lt(c, 76), _ => lazy_val(U32.is_lt(c, 75), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "ropVar"), _ => c_DropVar(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 75), _ => name_t_n_2(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 76), _ => name_t_n_3(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 79), _ => name_t_n_12(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_lt(c, 86), _ => lazy_val(U32.is_eq(c, 85), _ => name_t_n_13(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 86), _ => name_t_n_14(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_22(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "ond"), _ => p_cond(xs), _ => Bad{}), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "qb"), _ => p_eqb(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_23(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_24(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_27(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 110), _ => lazy_val(String.eq(r, "ot"), _ => p_not(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_28(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "uc"), _ => c_suc(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "rue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

def name_t(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_1(xs, c, r)

def name(+s: String, +xs: List<&2, Val>) -> Val:
  name_t(xs, s)

def o_Nat_add(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Num{}, Nat.add(a0, a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_add(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_add(b0, B.nat_to_bin(a1))}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_add(b0, b1)}
    case _ _: Bad{}

def o_Nat_sub(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Num{}, Nat.sub(a0, a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_sub(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_sub(b0, B.nat_to_bin(a1))}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_sub(b0, b1)}
    case _ _: Bad{}

def o_Nat_mul(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Num{}, Nat.mul(a0, a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_mul(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_mul(b0, B.nat_to_bin(a1))}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_mul(b0, b1)}
    case _ _: Bad{}

def o_Nat_div(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Num{}, Nat.div(a0, a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_div(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_div(b0, B.nat_to_bin(a1))}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_div(b0, b1)}
    case _ _: Bad{}

def o_Nat_mod(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Num{}, Nat.mod(a0, a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_mod(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_mod(b0, B.nat_to_bin(a1))}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_mod(b0, b1)}
    case _ _: Bad{}

def o_Nat_pow(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Num{}, a0} Ok{Num{}, a1}: Ok{Big{}, B.bin_pow_nat(B.nat_to_bin(a0), a1)}
    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, B.bin_pow(B.nat_to_bin(a0), b1)}
    case Ok{Big{}, b0} Ok{Num{}, a1}: Ok{Big{}, B.bin_pow_nat(b0, a1)}
    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, B.bin_pow(b0, b1)}
    case _ _: Bad{}

def o_Bool_and(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Boo{}, a0} Ok{Boo{}, a1}: Ok{Boo{}, Bool.and(a0, a1)}
    case _ _: Bad{}

def o_Bool_or(x: Val, y: Val) -> Val:
  match x y:
    case Ok{Boo{}, a0} Ok{Boo{}, a1}: Ok{Boo{}, Bool.or(a0, a1)}
    case _ _: Bad{}

def op(+o: String, +x: Val, +y: Val) -> Val:
  Bool.pick(Val, String.eq(o, "+"), o_Nat_add(x, y), Bool.pick(Val, String.eq(o, "-"), o_Nat_sub(x, y), Bool.pick(Val, String.eq(o, "*"), o_Nat_mul(x, y), Bool.pick(Val, String.eq(o, "/"), o_Nat_div(x, y), Bool.pick(Val, String.eq(o, "%"), o_Nat_mod(x, y), Bool.pick(Val, String.eq(o, "^"), o_Nat_pow(x, y), Bool.pick(Val, String.eq(o, "&&"), o_Bool_and(x, y), Bool.pick(Val, String.eq(o, "||"), o_Bool_or(x, y), Bad{}))))))))

type Open is Data:
  Open{c: String, fs: List<&2, Val>}

def open(v: Val) -> Maybe<&2, Open>:
  match v:
    case Ok{Boo{}, True{}}: Some{Open{"true", []}}
    case Ok{Boo{}, False{}}: Some{Open{"false", []}}
    case Ok{Num{}, Zero{}}: Some{Open{"zero", []}}
    case Ok{Num{}, Succ{a0}}: Some{Open{"suc", [Ok{Num{}, a0}]}}
    case Ok{T_EnvLane{}, K.LaneSub{}}: Some{Open{"LaneSub", []}}
    case Ok{T_EnvLane{}, K.LaneGeminiKey{}}: Some{Open{"LaneGeminiKey", []}}
    case Ok{T_EnvLane{}, K.LaneAgentPlatform{}}: Some{Open{"LaneAgentPlatform", []}}
    case Ok{T_EnvLane{}, K.LaneOauth{}}: Some{Open{"LaneOauth", []}}
    case Ok{T_EnvVarClass{}, K.VarAllowlisted{}}: Some{Open{"VarAllowlisted", []}}
    case Ok{T_EnvVarClass{}, K.VarCaCert{}}: Some{Open{"VarCaCert", []}}
    case Ok{T_EnvVarClass{}, K.VarGeminiKey{}}: Some{Open{"VarGeminiKey", []}}
    case Ok{T_EnvVarClass{}, K.VarGcpPlatform{}}: Some{Open{"VarGcpPlatform", []}}
    case Ok{T_EnvVarClass{}, K.VarForbidden{}}: Some{Open{"VarForbidden", []}}
    case Ok{T_ValState{}, K.ValAbsent{}}: Some{Open{"ValAbsent", []}}
    case Ok{T_ValState{}, K.ValEmpty{}}: Some{Open{"ValEmpty", []}}
    case Ok{T_ValState{}, K.ValNonEmpty{}}: Some{Open{"ValNonEmpty", []}}
    case Ok{T_EnvKeep{}, K.DropVar{}}: Some{Open{"DropVar", []}}
    case Ok{T_EnvKeep{}, K.KeepVar{}}: Some{Open{"KeepVar", []}}
    case Ok{T_HostOs{}, K.OsLinux{}}: Some{Open{"OsLinux", []}}
    case Ok{T_HostOs{}, K.OsDarwin{}}: Some{Open{"OsDarwin", []}}
    case Ok{T_HostOs{}, K.OsWin32{}}: Some{Open{"OsWin32", []}}
    case Ok{T_RuntimeDirAction{}, K.KeepRuntimeDir{}}: Some{Open{"KeepRuntimeDir", []}}
    case Ok{T_RuntimeDirAction{}, K.UseRunUserUid{}}: Some{Open{"UseRunUserUid", []}}
    case Ok{T_RuntimeDirAction{}, K.LeaveRuntimeDirUnset{}}: Some{Open{"LeaveRuntimeDirUnset", []}}
    case Ok{T_DbusAction{}, K.KeepDbus{}}: Some{Open{"KeepDbus", []}}
    case Ok{T_DbusAction{}, K.UseRunUserBus{}}: Some{Open{"UseRunUserBus", []}}
    case Ok{T_DbusAction{}, K.LeaveDbusUnset{}}: Some{Open{"LeaveDbusUnset", []}}
    case _: None{}

def is_constructor_n_2(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eepVar"), _ => True{}, _ => lazy_bool(String.eq(s, "eepRuntimeDir"), _ => True{}, _ => lazy_bool(String.eq(s, "eepDbus"), _ => True{}, _ => False{})))

def is_constructor_go_10(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "gentPlatform"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 71), _ => lazy_bool(String.eq(r, "eminiKey"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "auth"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "ub"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_9(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_10(c, r)

def is_constructor_go_8(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_9(r), _ => False{})

def is_constructor_n_7(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_8(c, r)

def is_constructor_go_6(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 110), _ => is_constructor_n_7(r), _ => False{})

def is_constructor_n_5(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_6(c, r)

def is_constructor_n_11(+s: String) -> Bool:
  lazy_bool(String.eq(s, "aveRuntimeDirUnset"), _ => True{}, _ => lazy_bool(String.eq(s, "aveDbusUnset"), _ => True{}, _ => False{}))

def is_constructor_go_4(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 101), _ => lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_5(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_11(r), _ => False{}))

def is_constructor_n_3(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_4(c, r)

def is_constructor_n_12(+s: String) -> Bool:
  lazy_bool(String.eq(s, "sLinux"), _ => True{}, _ => lazy_bool(String.eq(s, "sDarwin"), _ => True{}, _ => lazy_bool(String.eq(s, "sWin32"), _ => True{}, _ => False{})))

def is_constructor_n_13(+s: String) -> Bool:
  lazy_bool(String.eq(s, "seRunUserUid"), _ => True{}, _ => lazy_bool(String.eq(s, "seRunUserBus"), _ => True{}, _ => False{}))

def is_constructor_n_18(+s: String) -> Bool:
  lazy_bool(String.eq(s, "Absent"), _ => True{}, _ => lazy_bool(String.eq(s, "Empty"), _ => True{}, _ => lazy_bool(String.eq(s, "NonEmpty"), _ => True{}, _ => False{})))

def is_constructor_n_21(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eminiKey"), _ => True{}, _ => lazy_bool(String.eq(s, "cpPlatform"), _ => True{}, _ => False{}))

def is_constructor_go_20(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "llowlisted"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "aCert"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "orbidden"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 71), _ => is_constructor_n_21(r), _ => False{})))

def is_constructor_n_19(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_20(c, r)

def is_constructor_go_17(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 114), _ => lazy_bool(U32.is_eq(c, 108), _ => is_constructor_n_18(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_19(r), _ => False{}))

def is_constructor_n_16(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_17(c, r)

def is_constructor_go_15(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_16(r), _ => False{})

def is_constructor_n_14(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_15(c, r)

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 86), _ => lazy_bool(U32.is_lt(c, 76), _ => lazy_bool(U32.is_lt(c, 75), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "ropVar"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 75), _ => is_constructor_n_2(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 76), _ => is_constructor_n_3(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 79), _ => is_constructor_n_12(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => is_constructor_n_13(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_eq(c, 86), _ => is_constructor_n_14(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

def is_constructor(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_1(c, r)

# Hardened operational semantics (spliced after per-crate table).
# Binary naturals (`B.Bin`, `B.dec_to_bin`, `B.nat_to_bin`, `B.fits_u64`, ...)
# are imported from `./bin.bend as B` with zero duplication.
type Bind is Data:
  Bind{k: String, v: Val}
def only0(xs: List<&2, Val>, v: Val) -> Val:
  match xs:
    case Nil{}: v
    case _: Bad{}
def strict(v: Val, k: Val -> Val) -> Val:
  match v:
    case Bad{}: Bad{}
    case Ok{t, x}: k(Ok{t, x})
def digits_go(s: String, acc: Nat) -> Maybe<&2, Nat>:
  match s:
    case SNil{}: Some{acc}
    case SCon{Chr{+u}, r}:
      Bool.pick(Maybe<&2, Nat>, Char.is_digit(Chr{u}), digits_go(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(u), 48n))), None{})
def pick_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def pick_mb(-A: Data, b: Bool, t: Unit -> Maybe<&2, A>, f: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def parse_num(+s: String) -> Val:
  pick_val(is_number(s),
    _ => pick_val(Nat.is_le(String.length(s), 4n),
      _ => Maybe.default(&2, Val, Maybe.map(&2, Nat, Val, n => Ok{Num{}, n}, digits_go(s, 0n)), Bad{}),
      _ => Ok{Big{}, B.dec_to_bin(s)}),
    _ => Bad{})
def look(env: List<&2, Bind>, +s: String, +xs: List<&2, Val>) -> Val:
  match env:
    case Nil{}: name(s, xs)
    case Bind{k, v} <> r: pick_val(String.eq(k, s), _ => only0(xs, v), _ => look(r, s, xs))
def bind_step(+k: String, v: Val, m: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  Maybe.map(&2, List<&2, Bind>, List<&2, Bind>, +e => Bool.pick(List<&2, Bind>, String.eq(k, "_"), e, Bind{k, v} <> e), m)
def bind(ks: List<&2, String>, vs: List<&2, Val>, env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  match ks vs:
    case Nil{} Nil{}: Some{env}
    case +k <> r v <> q: bind_step(k, v, bind(r, q, env))
    case _ _: None{}

type EvalMode is Data:
  EvExpr{xs: List<&2, Val>}
  EvArms{scrut: Maybe<&2, Open>}

def run_arm_match(m: Maybe<&2, List<&2, Bind>>, hit: List<&2, Bind> -> Val) -> Val:
  match m:
    case None{}: Bad{}
    case Some{e}: hit(e)
def eval_m(t: T, +env: List<&2, Bind>, +mode: EvalMode) -> Val:
  match t mode:
    case Nm{s} EvExpr{xs}: look(env, s, xs)
    case Nu{s} EvExpr{xs}: only0(xs, parse_num(s))
    case Ap{f, x} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(f, env, EvExpr{vx <> xs}))
    case ApNl{f, x} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(f, env, EvExpr{vx <> xs}))
    case Pa{u} EvExpr{xs}: eval_m(u, env, EvExpr{xs})
    case Op{o, x, y} EvExpr{xs}: only0(xs, op(o, eval_m(x, env, EvExpr{Nil{}}), eval_m(y, env, EvExpr{Nil{}})))
    case Le{v, _, x, u} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(u, Bind{v, vx} <> env, EvExpr{xs}))
    case El{x, arms} EvExpr{xs}: only0(xs, eval_m(arms, env, EvArms{open(eval_m(x, env, EvExpr{Nil{}}))}))
    case Ar{c, vs, u, next} EvArms{Some{Open{+d, +fs}}}:
      pick_val(String.eq(c, d),
        _ => run_arm_match(bind(vs, fs, env), e => eval_m(u, e, EvExpr{Nil{}})),
        _ => eval_m(next, env, EvArms{Some{Open{d, fs}}}))
    case _ _: Bad{}
def eval(t: T, +env: List<&2, Bind>, +xs: List<&2, Val>) -> Val:
  eval_m(t, env, EvExpr{xs})

type Mode is Data:
  One{v: Val}
  Many{c: String, fs: List<&2, Val>}

def spine(m: Mode) -> Maybe<&2, Mode>:
  match m:
    case One{v}: Maybe.map(&2, Open, Mode, \{Open: c => fs => Many{c, List.reverse(&2, Val, fs)}}, open(v))
    case Many{c, fs}: Some{Many{c, fs}}
def last(m: Maybe<&2, Mode>, k: String -> Val -> List<&2, Val> -> Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case Some{Many{c, Con{v, r}}}: k(c, v, r)
    case _: None{}
def same(s: String, m: Maybe<&2, Mode>, env: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case Some{Many{c, Nil{}}}: Bool.pick(Maybe<&2, List<&2, Bind>>, String.eq(s, c), env, None{})
    case _: None{}
def fit_name(+s: String, m: Mode, +e: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case One{+v}: pick_mb(List<&2, Bind>, is_constructor(s), _ => same(s, spine(One{v}), Some{e}), _ => Some{Bool.pick(List<&2, Bind>, String.eq(s, "_"), e, Bind{s, v} <> e)})
    case Many{c, fs}: same(s, Some{Many{c, fs}}, Some{e})
def fit(p: T, m: Mode, env: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match p env:
    case _ None{}: None{}
    case Pa{q} Some{e}: fit(q, m, Some{e})
    case Nm{s} Some{e}: fit_name(s, m, e)
    case Ap{f, x} Some{e}: last(spine(m), c => v => r => fit(f, Many{c, r}, fit(x, One{v}, Some{e})))
    case _ Some{_}: None{}
def decided_pat(p: T, +in_app: Bool) -> Bool:
  match p in_app:
    case Pa{q} b: decided_pat(q, b)
    case Nm{+s} False{}: Bool.pick(Bool, str_in(s, ["true", "false", "zero", "suc", "None", "Some", "[]"]), is_constructor(s), True{})
    case Nm{s} True{}: is_constructor(s)
    case Ap{f, x} _: Bool.and(decided_pat(f, True{}), decided_pat(x, False{}))
    case _ _: False{}
def decided(l: T) -> Bool:
  match l:
    case Pa{q}: decided(q)
    case Nm{_}: True{}
    case Ap{f, x}: Bool.and(decided(f), decided_pat(x, False{}))
    case _: False{}
def run_go(env: Maybe<&2, List<&2, Bind>>, r: T, other: Unit -> Val) -> Val:
  match env:
    case None{}: other(Unit{})
    case Some{e}: eval(r, e, Nil{})
def run_chk(ok: Bool, hit: Unit -> Val) -> Val:
  match ok:
    case False{}: Bad{}
    case True{}: hit(Unit{})
def run(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>) -> Val:
  match es:
    case Nil{}: Bad{}
    case Eq{+l, r} <> rest: run_chk(decided(l), _ => run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs)))
def constructors_known(cs: List<&2, String>) -> Bool:
  List.all(&2, String, s => is_constructor(s), cs)
def open_name(m: Maybe<&2, Open>) -> String:
  Maybe.default(&2, String, Maybe.map(&2, Open, String, \{Open: c => _ => c}, m), "")
def apply_open(m: Maybe<&2, Open>) -> Val:
  Maybe.default(&2, Val, Maybe.map(&2, Open, Val, \{Open: c => fs => name(c, fs)}, m), Bad{})
def val_to_bin(v: Val) -> Val:
  match v:
    case Ok{Num{}, n}: Ok{Big{}, B.nat_to_bin(n)}
    case x: x

# ---------------------------------------------------------------------------
# Proved untrusted lemmas (checked by Bend, zero axioms).
# ---------------------------------------------------------------------------
def bool_absurd(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : Bool.pick(Type, _, A, Unit)
  Unit{}

def run_fast(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>) -> Val:
  match es:
    case Nil{}: Bad{}
    case Eq{l, r} <> rest: run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs))

def all_decided(es: List<&2, Eq>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, _} <> rest: Bool.and(decided(l), all_decided(rest))

def run_go_cong(env: Maybe<&2, List<&2, Bind>>, r: T, f: Unit -> Val, g: Unit -> Val, eq: {f(Unit{}) == g(Unit{}) : Val}) -> {run_go(env, r, f) == run_go(env, r, g) : Val}:
  match env:
    case None{}: eq
    case Some{_}: {==}

def run_of_decided_step(d: Bool, +l: T, r: T, +rest: List<&2, Eq>, +c: String, +fs: List<&2, Val>,
  h: {Bool.and(d, all_decided(rest)) == True{} : Bool},
  ih: {all_decided(rest) == True{} : Bool} -> {run(rest, c, fs) == run_fast(rest, c, fs) : Val}) -> {run_chk(d, _ => run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs))) == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}:
  match d:
    case True{}: run_go_cong(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs), _ => run_fast(rest, c, fs), ih(h))
    case False{}: bool_absurd({Bad{} == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}, h)

def run_of_decided(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>, h: {all_decided(es) == True{} : Bool}) -> {run(es, c, fs) == run_fast(es, c, fs) : Val}:
  match es:
    case Nil{}: {==}
    case Eq{+l, r} <> +rest:
      run_of_decided_step(decided(l), l, r, rest, c, fs, h, hr => run_of_decided(rest, c, fs, hr))

def use_reify(-A: Type, -M: Data, -dec: M -> A, -P: A -> Type, -x: A,
              p: Sigma<&2, &1, M, m => {dec(m) == x : A}>,
              k: @+m: M -> P(dec(m))) -> P(x):
  match p:
    case Tuple{+m, e}:
      %e : P(_)
      k(m)

type Reified<A: Type, M: Data, enc: A -> M, dec: M -> A, x: A> is Type:
  Reify{m: M, ed: {dec(m) == x : A}, ee: {m == enc(dec(m)) : M}}

def use_reify_lossy(-A: Type, -M: Data, -enc: A -> M, -dec: M -> A, -P: A -> Type, -x: A,
                    p: Reified<A, M, enc, dec, x>,
                    k: @+m: M -> @+ee: {m == enc(dec(m)) : M} -> P(dec(m))) -> P(x):
  match p:
    case Reify{+m, ed, +ee}:
      %ed : P(_)
      k(m, ee)

def dup_u32(-P: U32 -> Type, x: U32, k: @+y: U32 -> P(y)) -> P(x):
  match x:
    case U32{w}: k(U32{w})

def dup_char(-P: Char -> Type, x: Char, k: @+y: Char -> P(y)) -> P(x):
  match x:
    case Chr{u}: k(Chr{u})

def dup_nat(-P: Nat -> Type, x: Nat, k: @+y: Nat -> P(y)) -> P(x):
  match x:
    case 0n: k(0n)
    case 1n+p: k(1n+p)

def dup_word(+n: Nat, -P: Word(n) -> Type, w: Word(n), k: @+y: Word(n) -> P(y)) -> P(w):
  match n:
    case 0n:
      match w:
        case WNil{}: k(WNil{})
    case 1n+p:
      match w:
        case WCon{+b, t}: dup_word(p, y => P(WCon{b, y}), t, +yt => k(WCon{b, yt}))

law sym:
  for -A: Type
  for -a: A
  for -b: A
  for e: {a == b : A}
  {b == a : A}
def sym(A, a, b, e):
  %e : {_ == a : A}
  {==}

law trans:
  for -A: Type
  for -a: A
  for -b: A
  for -c: A
  for p: {a == b : A}
  for q: {b == c : A}
  {a == c : A}
def trans(A, a, b, c, p, q):
  %q : {a == _ : A}
  p

law pick:
  for -A: Type
  for -B: Type
  for b: Bool
  for -f: A -> B
  for -x: A
  for -y: A
  {Bool.pick(B, b, f(x), f(y)) == f(Bool.pick(A, b, x, y)) : B}
def pick(A, B, b, f, x, y):
  match b:
    case True{}: {==}
    case False{}: {==}

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law nat_double:
  for n: Nat
  {Nat.mul(n, 2n) == Nat.double(n) : Nat}
def nat_double(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %nat_double(p) : {2n+Nat.mul(p, 2n) == 2n+_ : Nat}
      {==}

law nat_gt:
  for a: Nat
  for b: Nat
  {Nat.is_lt(b, a) == Nat.is_gt(a, b) : Bool}
def nat_gt(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_gt(ap, bp)

law nat_ge:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, a) == Nat.is_ge(a, b) : Bool}
def nat_ge(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_ge(ap, bp)

law nat_cmp_cond:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Cmp, Nat.is_lt(a, b), LT{}, Bool.pick(Cmp, Nat.is_eq(a, b), EQ{}, GT{})) == Nat.cmp(a, b) : Cmp}
def nat_cmp_cond(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_cond(ap, bp)

law pair_divmod_eta:
  for p: Pair(Nat, Nat)
  {Tuple{Nat.div.go(p), Nat.mod.go(p)} == p : Pair(Nat, Nat)}
def pair_divmod_eta(p):
  match p:
    case Tuple{q, r}: {==}

law nat_divmod_eq:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Pair(Nat, Nat), Nat.is_eq(b, 0n), Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)}) == Nat.divmod(a, b) : Pair(Nat, Nat)}
def nat_divmod_eq(a, b):
  match b:
    case 0n: {==}
    case 1n+bp: pair_divmod_eta(Nat.divmod.go(a, bp, 0n, 0n))




law back_filter_env_var_1:
  for val: K.ValState
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_1(val):
  {==}

law back_filter_env_var_2:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarAllowlisted{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_2():
  {==}

law back_filter_env_var_3:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarAllowlisted{}, K.ValEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_3():
  {==}

law back_filter_env_var_4:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarAllowlisted{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_4():
  {==}

law back_filter_env_var_5:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_5():
  {==}

law back_filter_env_var_6:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarCaCert{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_6():
  {==}

law back_filter_env_var_7:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_7():
  {==}

law back_filter_env_var_8:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGeminiKey{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_8():
  {==}

law back_filter_env_var_9:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGeminiKey{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_9():
  {==}

law back_filter_env_var_10:
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGeminiKey{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_10():
  {==}

law back_filter_env_var_11:
  for val: K.ValState
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_11(val):
  {==}

law back_filter_env_var_12:
  for val: K.ValState
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_12(val):
  {==}

law back_filter_env_var_13:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarAllowlisted{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_13():
  {==}

law back_filter_env_var_14:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarAllowlisted{}, K.ValEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_14():
  {==}

law back_filter_env_var_15:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarAllowlisted{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_15():
  {==}

law back_filter_env_var_16:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_16():
  {==}

law back_filter_env_var_17:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarCaCert{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_17():
  {==}

law back_filter_env_var_18:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_18():
  {==}

law back_filter_env_var_19:
  for val: K.ValState
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_19(val):
  {==}

law back_filter_env_var_20:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGcpPlatform{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_20():
  {==}

law back_filter_env_var_21:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGcpPlatform{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_21():
  {==}

law back_filter_env_var_22:
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGcpPlatform{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_22():
  {==}

law back_filter_env_var_23:
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_23(val):
  {==}

law back_filter_env_var_24:
  {K.filter_env_var(K.LaneSub{}, K.VarAllowlisted{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_24():
  {==}

law back_filter_env_var_25:
  {K.filter_env_var(K.LaneSub{}, K.VarAllowlisted{}, K.ValEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_25():
  {==}

law back_filter_env_var_26:
  {K.filter_env_var(K.LaneSub{}, K.VarAllowlisted{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_26():
  {==}

law back_filter_env_var_27:
  {K.filter_env_var(K.LaneSub{}, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_27():
  {==}

law back_filter_env_var_28:
  {K.filter_env_var(K.LaneSub{}, K.VarCaCert{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_28():
  {==}

law back_filter_env_var_29:
  {K.filter_env_var(K.LaneSub{}, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_29():
  {==}

law back_filter_env_var_30:
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_30(val):
  {==}

law back_filter_env_var_31:
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_31(val):
  {==}

law back_filter_env_var_32:
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_32(val):
  {==}

law back_filter_env_var_33:
  {K.filter_env_var(K.LaneOauth{}, K.VarAllowlisted{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_33():
  {==}

law back_filter_env_var_34:
  {K.filter_env_var(K.LaneOauth{}, K.VarAllowlisted{}, K.ValEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_34():
  {==}

law back_filter_env_var_35:
  {K.filter_env_var(K.LaneOauth{}, K.VarAllowlisted{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_35():
  {==}

law back_filter_env_var_36:
  {K.filter_env_var(K.LaneOauth{}, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def back_filter_env_var_36():
  {==}

law back_filter_env_var_37:
  {K.filter_env_var(K.LaneOauth{}, K.VarCaCert{}, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_37():
  {==}

law back_filter_env_var_38:
  {K.filter_env_var(K.LaneOauth{}, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_38():
  {==}

law back_filter_env_var_39:
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_39(val):
  {==}

law back_filter_env_var_40:
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def back_filter_env_var_40(val):
  {==}

law back_resolve_linux_runtime_dir_1:
  for has_uid: Bool
  for run_user_exists: Bool
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValNonEmpty{}, has_uid, run_user_exists) == K.KeepRuntimeDir{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_1(has_uid, run_user_exists):
  {==}

law back_resolve_linux_runtime_dir_2:
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValAbsent{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_2():
  {==}

law back_resolve_linux_runtime_dir_3:
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValAbsent{}, True{}, False{}) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_3():
  {==}

law back_resolve_linux_runtime_dir_4:
  for run_user_exists: Bool
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValAbsent{}, False{}, run_user_exists) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_4(run_user_exists):
  {==}

law back_resolve_linux_runtime_dir_5:
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_5():
  {==}

law back_resolve_linux_runtime_dir_6:
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, False{}) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_6():
  {==}

law back_resolve_linux_runtime_dir_7:
  for run_user_exists: Bool
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, False{}, run_user_exists) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_7(run_user_exists):
  {==}

law back_resolve_linux_runtime_dir_8:
  for current: K.ValState
  for has_uid: Bool
  for run_user_exists: Bool
  {K.resolve_linux_runtime_dir(K.OsDarwin{}, current, has_uid, run_user_exists) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_8(current, has_uid, run_user_exists):
  {==}

law back_resolve_linux_runtime_dir_9:
  for current: K.ValState
  for has_uid: Bool
  for run_user_exists: Bool
  {K.resolve_linux_runtime_dir(K.OsWin32{}, current, has_uid, run_user_exists) == K.LeaveRuntimeDirUnset{} : K.RuntimeDirAction}
def back_resolve_linux_runtime_dir_9(current, has_uid, run_user_exists):
  {==}

law back_resolve_linux_dbus_1:
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValNonEmpty{}, has_uid, bus_exists) == K.KeepDbus{} : K.DbusAction}
def back_resolve_linux_dbus_1(has_uid, bus_exists):
  {==}

law back_resolve_linux_dbus_2:
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValAbsent{}, True{}, True{}) == K.UseRunUserBus{} : K.DbusAction}
def back_resolve_linux_dbus_2():
  {==}

law back_resolve_linux_dbus_3:
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValAbsent{}, True{}, False{}) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_3():
  {==}

law back_resolve_linux_dbus_4:
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValAbsent{}, False{}, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_4(bus_exists):
  {==}

law back_resolve_linux_dbus_5:
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserBus{} : K.DbusAction}
def back_resolve_linux_dbus_5():
  {==}

law back_resolve_linux_dbus_6:
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValEmpty{}, True{}, False{}) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_6():
  {==}

law back_resolve_linux_dbus_7:
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsLinux{}, K.ValEmpty{}, False{}, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_7(bus_exists):
  {==}

law back_resolve_linux_dbus_8:
  for current: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsDarwin{}, current, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_8(current, has_uid, bus_exists):
  {==}

law back_resolve_linux_dbus_9:
  for current: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsWin32{}, current, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def back_resolve_linux_dbus_9(current, has_uid, bus_exists):
  {==}

law back_missing_one_1:
  {K.missing_one(True{}) == 0n : Nat}
def back_missing_one_1():
  {==}

law back_missing_one_2:
  {K.missing_one(False{}) == 1n : Nat}
def back_missing_one_2():
  {==}

law back_loopback_append_count_1:
  for has_localhost: Bool
  for has_ipv4: Bool
  for has_ipv6: Bool
  {K.loopback_append_count(has_localhost, has_ipv4, has_ipv6) == Nat.add(K.missing_one(has_localhost), Nat.add(K.missing_one(has_ipv4), K.missing_one(has_ipv6))) : Nat}
def back_loopback_append_count_1(has_localhost, has_ipv4, has_ipv6):
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_filter_env_var() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"cls"}}, Nm{"val"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"LaneGeminiKey", [], Pa{El{Pa{Nm{"cls"}}, Ar{"VarForbidden", [], Nm{"DropVar"}, Ar{"VarAllowlisted", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"KeepVar"}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, No{}}}}}}, Ar{"VarCaCert", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, Ar{"VarGeminiKey", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, Ar{"VarGcpPlatform", [], Nm{"DropVar"}, No{}}}}}}}}, Ar{"LaneAgentPlatform", [], Pa{El{Pa{Nm{"cls"}}, Ar{"VarForbidden", [], Nm{"DropVar"}, Ar{"VarAllowlisted", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"KeepVar"}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, No{}}}}}}, Ar{"VarCaCert", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, Ar{"VarGeminiKey", [], Nm{"DropVar"}, Ar{"VarGcpPlatform", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, No{}}}}}}}}, Ar{"LaneSub", [], Pa{El{Pa{Nm{"cls"}}, Ar{"VarForbidden", [], Nm{"DropVar"}, Ar{"VarAllowlisted", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"KeepVar"}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, No{}}}}}}, Ar{"VarCaCert", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, Ar{"VarGeminiKey", [], Nm{"DropVar"}, Ar{"VarGcpPlatform", [], Nm{"DropVar"}, No{}}}}}}}}, Ar{"LaneOauth", [], Pa{El{Pa{Nm{"cls"}}, Ar{"VarForbidden", [], Nm{"DropVar"}, Ar{"VarAllowlisted", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"KeepVar"}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, No{}}}}}}, Ar{"VarCaCert", [], Pa{El{Pa{Nm{"val"}}, Ar{"ValNonEmpty", [], Nm{"KeepVar"}, Ar{"ValAbsent", [], Nm{"DropVar"}, Ar{"ValEmpty", [], Nm{"DropVar"}, No{}}}}}}, Ar{"VarGeminiKey", [], Nm{"DropVar"}, Ar{"VarGcpPlatform", [], Nm{"DropVar"}, No{}}}}}}}}, No{}}}}}}}}]

def d_resolve_linux_runtime_dir() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"resolve_linux_runtime_dir"}, Nm{"os"}}, Nm{"current"}}, Nm{"has_uid"}}, Nm{"run_user_exists"}}, Pa{El{Pa{Nm{"os"}}, Ar{"OsLinux", [], Pa{El{Pa{Nm{"current"}}, Ar{"ValNonEmpty", [], Nm{"KeepRuntimeDir"}, Ar{"ValAbsent", [], Pa{El{Pa{Nm{"has_uid"}}, Ar{"true", [], Pa{El{Pa{Nm{"run_user_exists"}}, Ar{"true", [], Nm{"UseRunUserUid"}, Ar{"false", [], Nm{"LeaveRuntimeDirUnset"}, No{}}}}}, Ar{"false", [], Nm{"LeaveRuntimeDirUnset"}, No{}}}}}, Ar{"ValEmpty", [], Pa{El{Pa{Nm{"has_uid"}}, Ar{"true", [], Pa{El{Pa{Nm{"run_user_exists"}}, Ar{"true", [], Nm{"UseRunUserUid"}, Ar{"false", [], Nm{"LeaveRuntimeDirUnset"}, No{}}}}}, Ar{"false", [], Nm{"LeaveRuntimeDirUnset"}, No{}}}}}, No{}}}}}}, Ar{"OsDarwin", [], Nm{"LeaveRuntimeDirUnset"}, Ar{"OsWin32", [], Nm{"LeaveRuntimeDirUnset"}, No{}}}}}}}]

def d_resolve_linux_dbus() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"resolve_linux_dbus"}, Nm{"os"}}, Nm{"current"}}, Nm{"has_uid"}}, Nm{"bus_exists"}}, Pa{El{Pa{Nm{"os"}}, Ar{"OsLinux", [], Pa{El{Pa{Nm{"current"}}, Ar{"ValNonEmpty", [], Nm{"KeepDbus"}, Ar{"ValAbsent", [], Pa{El{Pa{Nm{"has_uid"}}, Ar{"true", [], Pa{El{Pa{Nm{"bus_exists"}}, Ar{"true", [], Nm{"UseRunUserBus"}, Ar{"false", [], Nm{"LeaveDbusUnset"}, No{}}}}}, Ar{"false", [], Nm{"LeaveDbusUnset"}, No{}}}}}, Ar{"ValEmpty", [], Pa{El{Pa{Nm{"has_uid"}}, Ar{"true", [], Pa{El{Pa{Nm{"bus_exists"}}, Ar{"true", [], Nm{"UseRunUserBus"}, Ar{"false", [], Nm{"LeaveDbusUnset"}, No{}}}}}, Ar{"false", [], Nm{"LeaveDbusUnset"}, No{}}}}}, No{}}}}}}, Ar{"OsDarwin", [], Nm{"LeaveDbusUnset"}, Ar{"OsWin32", [], Nm{"LeaveDbusUnset"}, No{}}}}}}}]

def d_missing_one() -> List<&2, Eq>:
  [Eq{Ap{Nm{"missing_one"}, Nm{"present"}}, Pa{El{Pa{Nm{"present"}}, Ar{"true", [], Nu{"0"}, Ar{"false", [], Nu{"1"}, No{}}}}}}]

def d_loopback_append_count() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"loopback_append_count"}, Nm{"has_localhost"}}, Nm{"has_ipv4"}}, Nm{"has_ipv6"}}, Pa{Op{"+", Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_localhost"}}}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv4"}}}}}, Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv6"}}}}}}}}}}}]

def d_loopback_append_count_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"loopback_append_count_fits"}, Nm{"has_localhost"}}, Nm{"has_ipv4"}}, Nm{"has_ipv6"}}, Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv4"}}}}}, Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv6"}}}}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_localhost"}}}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv4"}}}}}, Pa{Pa{Ap{Nm{"missing_one"}, Pa{Nm{"has_ipv6"}}}}}}}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"EnvLane", [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}]}},
    IData{DataDecl{"EnvVarClass", [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}]}},
    IData{DataDecl{"ValState", [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}]}},
    IData{DataDecl{"EnvKeep", [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}]}},
    IData{DataDecl{"HostOs", [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}]}},
    IData{DataDecl{"RuntimeDirAction", [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}]}},
    IData{DataDecl{"DbusAction", [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}]}},
    IDef{DefDecl{KUnfoldable{}, "filter_env_var", ["EnvLane", "EnvVarClass", "ValState", "EnvKeep"], d_filter_env_var()}},
    IDef{DefDecl{KUnfoldable{}, "resolve_linux_runtime_dir", ["HostOs", "ValState", "Bool", "Bool", "RuntimeDirAction"], d_resolve_linux_runtime_dir()}},
    IDef{DefDecl{KUnfoldable{}, "resolve_linux_dbus", ["HostOs", "ValState", "Bool", "Bool", "DbusAction"], d_resolve_linux_dbus()}},
    IDef{DefDecl{KAbbrev{}, "missing_one", ["Bool", "ℕ"], d_missing_one()}},
    IDef{DefDecl{KUnfoldable{}, "loopback_append_count", ["Bool", "Bool", "Bool", "ℕ"], d_loopback_append_count()}},
    IDef{DefDecl{KAbbrev{}, "loopback_append_count_fits", ["Bool", "Bool", "Bool", "Bool"], d_loopback_append_count_fits()}}
  ]
}

def file_text() -> {show_file(spec()) == [
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌",
    "from Rattle.core.specs.Traits.Cmp use text_eq",
    "",
    "abbrev pub str_eq : List ℕ → List ℕ → Bool",
    "str_eq a b = text_eq a b",
    "",
    "abbrev pub str_is_empty : List ℕ → Bool",
    "str_is_empty [] = true",
    "str_is_empty (_ ∷ _) = false",
    "",
    "pub data EnvLane : Type 0 where",
    "  LaneSub : EnvLane",
    "  LaneGeminiKey : EnvLane",
    "  LaneAgentPlatform : EnvLane",
    "  LaneOauth : EnvLane",
    "",
    "pub data EnvVarClass : Type 0 where",
    "  VarAllowlisted : EnvVarClass",
    "  VarCaCert : EnvVarClass",
    "  VarGeminiKey : EnvVarClass",
    "  VarGcpPlatform : EnvVarClass",
    "  VarForbidden : EnvVarClass",
    "",
    "pub data ValState : Type 0 where",
    "  ValAbsent : ValState",
    "  ValEmpty : ValState",
    "  ValNonEmpty : ValState",
    "",
    "pub data EnvKeep : Type 0 where",
    "  DropVar : EnvKeep",
    "  KeepVar : EnvKeep",
    "",
    "pub data HostOs : Type 0 where",
    "  OsLinux : HostOs",
    "  OsDarwin : HostOs",
    "  OsWin32 : HostOs",
    "",
    "pub data RuntimeDirAction : Type 0 where",
    "  KeepRuntimeDir : RuntimeDirAction",
    "  UseRunUserUid : RuntimeDirAction",
    "  LeaveRuntimeDirUnset : RuntimeDirAction",
    "",
    "pub data DbusAction : Type 0 where",
    "  KeepDbus : DbusAction",
    "  UseRunUserBus : DbusAction",
    "  LeaveDbusUnset : DbusAction",
    "",
    "unfoldable pub filter_env_var : EnvLane → EnvVarClass → ValState → EnvKeep",
    "filter_env_var lane cls val = (elim (lane) [ LaneGeminiKey ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGcpPlatform ↦ DropVar ]) | LaneAgentPlatform ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) ]) | LaneSub ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) | LaneOauth ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) ])",
    "",
    "unfoldable pub resolve_linux_runtime_dir : HostOs → ValState → Bool → Bool → RuntimeDirAction",
    "resolve_linux_runtime_dir os current has_uid run_user_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepRuntimeDir | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) ]) | OsDarwin ↦ LeaveRuntimeDirUnset | OsWin32 ↦ LeaveRuntimeDirUnset ])",
    "",
    "unfoldable pub resolve_linux_dbus : HostOs → ValState → Bool → Bool → DbusAction",
    "resolve_linux_dbus os current has_uid bus_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepDbus | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) ]) | OsDarwin ↦ LeaveDbusUnset | OsWin32 ↦ LeaveDbusUnset ])",
    "",
    "abbrev pub missing_one : Bool → ℕ",
    "missing_one present = (elim (present) [ true ↦ 0 | false ↦ 1 ])",
    "",
    "unfoldable pub loopback_append_count : Bool → Bool → Bool → ℕ",
    "loopback_append_count has_localhost has_ipv4 has_ipv6 = (((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))",
    "",
    "abbrev pub loopback_append_count_fits : Bool → Bool → Bool → Bool",
    "loopback_append_count_fits has_localhost has_ipv4 has_ipv6 = (((ltb ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))) (18446744073709551616))) && ((ltb ((((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))) (18446744073709551616))))"
  ] : List<&2, String>}:
  {==}

def file_text_exact() -> {unlines(show_file(spec())) == "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data EnvLane : Type 0 where\n  LaneSub : EnvLane\n  LaneGeminiKey : EnvLane\n  LaneAgentPlatform : EnvLane\n  LaneOauth : EnvLane\n\npub data EnvVarClass : Type 0 where\n  VarAllowlisted : EnvVarClass\n  VarCaCert : EnvVarClass\n  VarGeminiKey : EnvVarClass\n  VarGcpPlatform : EnvVarClass\n  VarForbidden : EnvVarClass\n\npub data ValState : Type 0 where\n  ValAbsent : ValState\n  ValEmpty : ValState\n  ValNonEmpty : ValState\n\npub data EnvKeep : Type 0 where\n  DropVar : EnvKeep\n  KeepVar : EnvKeep\n\npub data HostOs : Type 0 where\n  OsLinux : HostOs\n  OsDarwin : HostOs\n  OsWin32 : HostOs\n\npub data RuntimeDirAction : Type 0 where\n  KeepRuntimeDir : RuntimeDirAction\n  UseRunUserUid : RuntimeDirAction\n  LeaveRuntimeDirUnset : RuntimeDirAction\n\npub data DbusAction : Type 0 where\n  KeepDbus : DbusAction\n  UseRunUserBus : DbusAction\n  LeaveDbusUnset : DbusAction\n\nunfoldable pub filter_env_var : EnvLane → EnvVarClass → ValState → EnvKeep\nfilter_env_var lane cls val = (elim (lane) [ LaneGeminiKey ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGcpPlatform ↦ DropVar ]) | LaneAgentPlatform ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) ]) | LaneSub ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) | LaneOauth ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) ])\n\nunfoldable pub resolve_linux_runtime_dir : HostOs → ValState → Bool → Bool → RuntimeDirAction\nresolve_linux_runtime_dir os current has_uid run_user_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepRuntimeDir | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) ]) | OsDarwin ↦ LeaveRuntimeDirUnset | OsWin32 ↦ LeaveRuntimeDirUnset ])\n\nunfoldable pub resolve_linux_dbus : HostOs → ValState → Bool → Bool → DbusAction\nresolve_linux_dbus os current has_uid bus_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepDbus | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) ]) | OsDarwin ↦ LeaveDbusUnset | OsWin32 ↦ LeaveDbusUnset ])\n\nabbrev pub missing_one : Bool → ℕ\nmissing_one present = (elim (present) [ true ↦ 0 | false ↦ 1 ])\n\nunfoldable pub loopback_append_count : Bool → Bool → Bool → ℕ\nloopback_append_count has_localhost has_ipv4 has_ipv6 = (((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))\n\nabbrev pub loopback_append_count_fits : Bool → Bool → Bool → Bool\nloopback_append_count_fits has_localhost has_ipv4 has_ipv6 = (((ltb ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))) (18446744073709551616))) && ((ltb ((((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))) (18446744073709551616))))\n" : String}:
  {==}

def file_imports_ok() -> {imports_ok(spec()) == True{} : Bool}:
  {==}

def file_datas_ok() -> {datas_ok(spec()) == True{} : Bool}:
  {==}

def file_heads_ok() -> {eq_heads_ok(spec()) == True{} : Bool}:
  {==}

def file_reads_ok() -> {file_reads(spec()) == True{} : Bool}:
  {==}

def file_str_helpers_ok() -> {str_helpers_ok(spec()) == True{} : Bool}:
  {==}


def file_constructors_ok() -> {constructors_known(List.append(&2, String, ["true", "false", "zero", "suc"], all_ctor_names(file_datas(spec())))) == True{} : Bool}:
  {==}

# Every number that the crate table turns into a U32 or a Char is below 2^32,
# and every Word has the width that its place needs (spliced after the table).
# AnTT has one type for all numbers, but the table keeps only 32 bits of one. So
# a place that needs a small number takes a number that is small by its form.
# `rg_of` in the table says what each name needs and gives. What is unknown fails.
# Every ℕ there is Whole{}, Low{} or Code{}: a Nat, a U32 or a Char. A `typed_` def
# takes its types from the table, so Bend refuses it if the original has another one.
type Width is Data:
  Wd{base: String, n: Nat}
type Rg is Data:
  Free{}
  Whole{}
  Low{}
  Code{}
  Wide{w: Width}
  Own{}
  Tail{}
type Rgs is Data:
  Rgs{args: List<&2, Rg>, fields: List<&2, Rg>, ret: Rg}
type Bd is Data:
  Bd{name: String, rg: Rg}
type Arg is Data:
  Arg{size: Width, rg: Rg}
type Rd is Data:
  Rd{name: String, eqs: List<&2, Eq>}


def lazy_rgs(b: Bool, t: Unit -> Maybe<&2, Rgs>, f: Unit -> Maybe<&2, Rgs>) -> Maybe<&2, Rgs>:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})

def rg_of_n_2(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eepVar"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eepRuntimeDir"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eepDbus"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_10(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "gentPlatform"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 71), _ => lazy_rgs(String.eq(r, "eminiKey"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "auth"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "ub"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_9(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_10(c, r)

def rg_of_go_8(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_9(r), _ => None{})

def rg_of_n_7(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_8(c, r)

def rg_of_go_6(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_7(r), _ => None{})

def rg_of_n_5(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_6(c, r)

def rg_of_n_11(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "aveRuntimeDirUnset"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "aveDbusUnset"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_4(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_5(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_11(r), _ => None{}))

def rg_of_n_3(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_4(c, r)

def rg_of_n_12(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "sLinux"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "sDarwin"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "sWin32"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "seRunUserUid"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "seRunUserBus"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "Absent"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "Empty"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "NonEmpty"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_21(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eminiKey"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "cpPlatform"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_20(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "llowlisted"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "aCert"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "orbidden"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 71), _ => rg_of_n_21(r), _ => None{})))

def rg_of_n_19(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_20(c, r)

def rg_of_go_17(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_18(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_19(r), _ => None{}))

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_17(c, r)

def rg_of_go_15(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_16(r), _ => None{})

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_15(c, r)

def rg_of_n_22(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ilter_env_var"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_23(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "oopback_append_count"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "oopback_append_count_fits"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "esolve_linux_runtime_dir"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "esolve_linux_dbus"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_lt(c, 75), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "ropVar"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 76), _ => lazy_rgs(U32.is_eq(c, 75), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 76), _ => rg_of_n_3(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 79), _ => rg_of_n_12(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 86), _ => lazy_rgs(U32.is_eq(c, 85), _ => rg_of_n_13(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 86), _ => rg_of_n_14(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_22(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_23(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 109), _ => lazy_rgs(String.eq(r, "issing_one"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_24(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "uc"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{})))))

def rg_of(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_1(c, r)

# --- Widths: a name and a number to add. "?" is unknown, "*" is any width. ---

def wd_var(+s: String) -> Bool:
  Bool.and(Bool.not(String.eq(s, "")), Bool.and(Bool.not(String.eq(s, "?")),
    Bool.and(Bool.not(String.eq(s, "*")), Bool.not(String.eq(s, "_")))))
def wd_fits(a: Width, b: Width) -> Bool:
  match a b:
    case Wd{+x, +n} Wd{+y, +m}:
      Bool.and(Bool.not(String.eq(y, "?")),
        Bool.or(Bool.and(String.eq(x, "*"), Nat.is_eq(n, 0n)),
          Bool.and(Bool.not(String.eq(x, "?")), Bool.and(String.eq(x, y), Nat.is_eq(n, m)))))
def wd_add(a: Width, b: Width) -> Width:
  match a b:
    case Wd{+x, +n} Wd{+y, +m}:
      Bool.pick(Width, Bool.or(str_in(x, ["?", "*"]), str_in(y, ["?", "*"])), Wd{"?", 0n},
        Bool.pick(Width, String.eq(y, ""), Wd{x, Nat.add(n, m)},
          Bool.pick(Width, String.eq(x, ""), Wd{y, Nat.add(n, m)}, Wd{"?", 0n})))
def wd_tail(a: Width) -> Width:
  match a:
    case Wd{+x, 1n+p}: Bool.pick(Width, str_in(x, ["?", "*"]), Wd{"?", 0n}, Wd{x, p})
    case Wd{_, 0n}: Wd{"?", 0n}
def wd_number(+s: String) -> Width:
  Bool.pick(Width, Nat.is_le(String.length(s), 4n), Wd{"", B.bin_to_nat(B.dec_to_bin(s))}, Wd{"?", 0n})
def wd_of(t: T) -> Width:
  match t:
    case Nm{+s}: Bool.pick(Width, String.eq(s, "zero"), Wd{"", 0n}, Wd{s, 0n})
    case Nu{s}: wd_number(s)
    case Pa{u}: wd_of(u)
    case Ap{Nm{s}, x}: Bool.pick(Width, String.eq(s, "suc"), wd_add(wd_of(x), Wd{"", 1n}), Wd{"?", 0n})
    case Op{o, x, y}: Bool.pick(Width, String.eq(o, "+"), wd_add(wd_of(x), wd_of(y)), Wd{"?", 0n})
    case _: Wd{"?", 0n}
def wd_swap(w: Width, +v: String, by: Width) -> Width:
  match w:
    case Wd{+s, +n}: Bool.pick(Width, Bool.and(wd_var(v), String.eq(s, v)), wd_add(by, Wd{"", n}), Wd{s, n})
def rg_width(r: Rg) -> Width:
  match r:
    case Wide{w}: w
    case _: Wd{"?", 0n}

# `#0` is the value of input 0, `#len0` its width, and `#w` the width of the whole.
def wd_input(args: List<&2, Arg>, +i: Nat, +s: String) -> Width:
  match args:
    case Nil{}: Wd{"?", 0n}
    case Arg{size, rg} <> r:
      Bool.pick(Width, String.eq(s, String.append("#", Nat.show(i))), size,
        Bool.pick(Width, String.eq(s, String.append("#len", Nat.show(i))), rg_width(rg), wd_input(r, 1n+i, s)))
def wd_fill(w: Width, +whole: Width, args: List<&2, Arg>) -> Width:
  match w:
    case Wd{+s, +n}:
      Bool.pick(Width, Bool.or(String.eq(s, ""), String.eq(s, "*")), Wd{s, n},
        wd_add(Bool.pick(Width, String.eq(s, "#w"), whole, wd_input(args, 0n, s)), Wd{"", n}))
def rg_fill(r: Rg, +whole: Width, args: List<&2, Arg>) -> Rg:
  match r:
    case Wide{w}: Wide{wd_fill(w, whole, args)}
    case Tail{}: Wide{wd_tail(whole)}
    case x: x

# --- What a term gives, or None if a place in it could get too large a number ---

def rg_small(r: Rg) -> Bool:
  match r:
    case Low{}: True{}
    case Code{}: True{}
    case _: False{}
def rg_wide_both(a: Rg, b: Rg) -> Rg:
  match a b:
    case Wide{Wd{+x, +n}} Wide{Wd{+y, +m}}:
      Bool.pick(Rg, Bool.or(String.eq(x, "?"), String.eq(y, "?")), Free{},
        Bool.pick(Rg, Bool.and(String.eq(x, "*"), Nat.is_eq(n, 0n)), Wide{Wd{y, m}},
          Bool.pick(Rg, Bool.and(String.eq(y, "*"), Nat.is_eq(m, 0n)), Wide{Wd{x, n}},
            Bool.pick(Rg, Bool.and(String.eq(x, y), Nat.is_eq(n, m)), Wide{Wd{x, n}}, Free{}))))
    case _ _: Free{}
def rg_both(+a: Rg, +b: Rg) -> Rg:
  Bool.pick(Rg, Bool.and(rg_small(a), rg_small(b)), Low{}, rg_wide_both(a, b))
def rg_least(a: Rg, b: Rg) -> Rg:
  Bool.pick(Rg, Bool.or(rg_small(a), rg_small(b)), Low{}, Free{})
def rg_fits(r: Rg, need: Rg) -> Bool:
  match r need:
    case _ Free{}: True{}
    case _ Whole{}: True{}
    case r Low{}: rg_small(r)
    case r Code{}: rg_small(r)
    case Wide{_} Own{}: True{}
    case Wide{v} Wide{w}: wd_fits(v, w)
    case _ _: False{}
def rg_below(+s: String) -> Bool:
  Bool.and(is_number(s), B.bin_is_lt(B.dec_to_bin(s), B.bin_pow2(32n)))
def rg_modulus(t: T) -> Bool:
  match t:
    case Pa{u}: rg_modulus(u)
    case Nu{+s}: Bool.and(is_number(s), Bool.and(Bool.not(String.eq(s, "0")), B.bin_is_le(B.dec_to_bin(s), B.bin_pow2(32n))))
    case _: False{}
def rg_op(+o: String, +a: Rg, y: T) -> Rg:
  Bool.pick(Rg, Bool.and(String.eq(o, "%"), rg_modulus(y)), Low{},
    Bool.pick(Rg, str_in(o, ["%", "/", "-"]), rg_least(a, Free{}), Free{}))
def rg_args(args: List<&2, Arg>, needs: List<&2, Rg>, +all: List<&2, Arg>) -> Bool:
  match args needs:
    case Nil{} Nil{}: True{}
    case Arg{_, r} <> rs need <> ns: Bool.and(rg_fits(r, rg_fill(need, Wd{"?", 0n}, all)), rg_args(rs, ns, all))
    case _ _: False{}
def rg_call(m: Maybe<&2, Rgs>, +args: List<&2, Arg>) -> Maybe<&2, Rg>:
  match m:
    case Some{Rgs{needs, _, ret}}: Bool.pick(Maybe<&2, Rg>, rg_args(args, needs, args), Some{rg_fill(ret, Wd{"?", 0n}, args)}, None{})
    case None{}: None{}
def rg_name(+s: String, +args: List<&2, Arg>) -> Maybe<&2, Rg>:
  match args:
    case Con{Arg{_, _}, Con{Arg{_, a}, Con{Arg{_, b}, Nil{}}}}:
      Bool.pick(Maybe<&2, Rg>, String.eq(s, "cond"), Some{rg_both(a, b)}, rg_call(rg_of(s), args))
    case Con{Arg{_, +a}, Con{Arg{_, +b}, Nil{}}}:
      Bool.pick(Maybe<&2, Rg>, str_in(s, ["min", "bit_and"]), Some{rg_least(a, b)},
        Bool.pick(Maybe<&2, Rg>, str_in(s, ["max", "bit_or", "bit_xor"]), Some{rg_both(a, b)},
          Bool.pick(Maybe<&2, Rg>, str_in(s, ["eqb", "leb", "ltb"]), Some{Free{}}, rg_call(rg_of(s), args))))
    case Con{Arg{_, _}, Nil{}}: Bool.pick(Maybe<&2, Rg>, String.eq(s, "not"), Some{Free{}}, rg_call(rg_of(s), args))
    case _: rg_call(rg_of(s), args)
def rg_alone(args: List<&2, Arg>, r: Rg) -> Maybe<&2, Rg>:
  match args:
    case Nil{}: Some{r}
    case _: None{}
def rg_look(env: List<&2, Bd>, +s: String, +args: List<&2, Arg>) -> Maybe<&2, Rg>:
  match env:
    case Nil{}: rg_name(s, args)
    case Bd{v, r} <> rest: Bool.pick(Maybe<&2, Rg>, String.eq(v, s), rg_alone(args, r), rg_look(rest, s, args))
# A width can mention a name. If the name gets another meaning, forget that width.
def rg_swap(r: Rg, +v: String, by: Width) -> Rg:
  match r:
    case Wide{w}: Wide{wd_swap(w, v, by)}
    case x: x
def rg_swap_all(env: List<&2, Bd>, +v: String, +by: Width) -> List<&2, Bd>:
  match env:
    case Nil{}: Nil{}
    case Bd{x, r} <> rest: Bd{x, rg_swap(r, v, by)} <> rg_swap_all(rest, v, by)
def rg_new(+v: String, r: Rg, env: List<&2, Bd>) -> List<&2, Bd>:
  Bd{v, rg_swap(r, v, Wd{"?", 0n})} <> rg_swap_all(env, v, Wd{"?", 0n})
def wd_forget(vs: List<&2, String>, w: Width) -> Width:
  match vs:
    case Nil{}: w
    case v <> r: wd_forget(r, wd_swap(w, v, Wd{"?", 0n}))
def rg_bind(vs: List<&2, String>, fields: List<&2, Rg>, +whole: Width, env: List<&2, Bd>) -> List<&2, Bd>:
  match vs fields:
    case v <> rs f <> fs: rg_new(v, rg_fill(f, whole, Nil{}), rg_bind(rs, fs, whole, env))
    case v <> rs Nil{}: rg_new(v, Free{}, rg_bind(rs, Nil{}, whole, env))
    case Nil{} _: env
# Where `elim (n) [ zero ↦ .. | suc p ↦ .. ]` has chosen, n is 0 or p + 1.
def rg_chosen(+c: String, vs: List<&2, String>, n: Width, +env: List<&2, Bd>) -> List<&2, Bd>:
  match vs n:
    case Nil{} Wd{+v, 0n}:
      Bool.pick(List<&2, Bd>, Bool.and(String.eq(c, "zero"), wd_var(v)), rg_swap_all(env, v, Wd{"", 0n}), env)
    case Con{+p, Nil{}} Wd{+v, 0n}:
      Bool.pick(List<&2, Bd>, Bool.and(String.eq(c, "suc"), Bool.and(wd_var(v), wd_var(p))), rg_swap_all(env, v, Wd{p, 1n}), env)
    case _ _: env
def rg_fields(+c: String) -> List<&2, Rg>:
  Maybe.default(&2, List<&2, Rg>, Maybe.map(&2, Rgs, List<&2, Rg>, \{Rgs: _ => fs => _ => fs}, rg_of(c)), Nil{})
def rg_arm(+c: String, +vs: List<&2, String>, args: List<&2, Arg>, env: List<&2, Bd>) -> List<&2, Bd>:
  match args:
    case Arg{size, r} <> _:
      rg_chosen(c, vs, wd_forget(vs, size), rg_bind(vs, rg_fields(c), wd_forget(vs, rg_width(r)), env))
    case Nil{}: Nil{}
def rg_then(m: Maybe<&2, Rg>, k: Rg -> Maybe<&2, Rg>) -> Maybe<&2, Rg>:
  match m:
    case Some{r}: k(r)
    case None{}: None{}
def rg_term(t: T, +env: List<&2, Bd>, +args: List<&2, Arg>) -> Maybe<&2, Rg>:
  match t:
    case Nm{s}: rg_look(env, s, args)
    case Nu{+s}: rg_alone(args, Bool.pick(Rg, rg_below(s), Low{}, Free{}))
    case Pa{u}: rg_term(u, env, args)
    case Ap{f, +x}: rg_then(rg_term(x, env, Nil{}), a => rg_term(f, env, Arg{wd_of(x), a} <> args))
    case ApNl{f, +x}: rg_then(rg_term(x, env, Nil{}), a => rg_term(f, env, Arg{wd_of(x), a} <> args))
    case Op{o, x, +y}: rg_then(rg_term(x, env, Nil{}), a => rg_then(rg_term(y, env, Nil{}), _ => rg_alone(args, rg_op(o, a, y))))
    case Le{v, _, x, u}: rg_then(rg_term(x, env, Nil{}), a => rg_term(u, rg_new(v, a, env), args))
    case El{+x, arms}: rg_then(rg_alone(args, Free{}), _ => rg_then(rg_term(x, env, Nil{}), a => rg_term(arms, env, [Arg{wd_of(x), a}])))
    case Ar{c, vs, u, No{}}: rg_term(u, rg_arm(c, vs, args, env), Nil{})
    case Ar{c, vs, u, next}:
      rg_then(rg_term(u, rg_arm(c, vs, args, env), Nil{}), a => rg_then(rg_term(next, env, args), b => Some{rg_both(a, b)}))
    case No{}: None{}

# --- The inputs of an equation: its patterns say how large their parts are ---

type Pats is Data:
  Pats{fields: List<&2, Rg>, env: List<&2, Bd>}
def rg_open(fields: List<&2, Rg>, +whole: Width) -> List<&2, Rg>:
  match fields:
    case Nil{}: Nil{}
    case f <> r: rg_fill(f, whole, Nil{}) <> rg_open(r, whole)
def rg_after(p: Pats, rest: List<&2, Rg>, env: List<&2, Bd>) -> Pats:
  Pats{_, more} = p
  Pats{rest, List.append(&2, Bd, env, more)}
def rg_next(p: Pats, k: Rg -> Pats) -> Pats:
  match p:
    case Pats{Nil{}, env}: rg_after(k(Free{}), Nil{}, env)
    case Pats{f <> rest, env}: rg_after(k(f), rest, env)
def rg_pattern(p: T, head: Bool, +r: Rg) -> Pats:
  match p head:
    case Nm{s} True{}: Pats{rg_open(rg_fields(s), rg_width(r)), Nil{}}
    case Nm{+s} False{}: Pats{Nil{}, Bool.pick(List<&2, Bd>, Bool.or(String.eq(s, "_"), is_constructor(s)), Nil{}, [Bd{s, r}])}
    case Pa{u} h: rg_pattern(u, h, r)
    case Ap{f, +x} _: rg_next(rg_pattern(f, True{}, r), field => rg_pattern(x, False{}, field))
    case _ _: Pats{Nil{}, Nil{}}
def rg_inputs(l: T, args: List<&2, T>) -> List<&2, T>:
  match l:
    case Ap{f, x}: rg_inputs(f, x <> args)
    case Pa{u}: rg_inputs(u, args)
    case _: args
def rg_given(needs: List<&2, Rg>, ps: List<&2, T>, +i: Nat) -> List<&2, Arg>:
  match needs ps:
    case Own{} <> ns p <> qs: Arg{wd_of(p), Wide{Wd{String.append("#own", Nat.show(i)), 0n}}} <> rg_given(ns, qs, 1n+i)
    case n <> ns p <> qs: Arg{wd_of(p), n} <> rg_given(ns, qs, 1n+i)
    case _ _: Nil{}
def rg_bound(p: Pats, rest: List<&2, Bd>) -> List<&2, Bd>:
  Pats{_, env} = p
  List.append(&2, Bd, env, rest)
def rg_env(given: List<&2, Arg>, ps: List<&2, T>, +all: List<&2, Arg>) -> List<&2, Bd>:
  match given ps:
    case Arg{_, r} <> gs p <> qs:
      rg_bound(rg_pattern(p, False{}, rg_fill(r, Wd{"?", 0n}, all)), rg_env(gs, qs, all))
    case _ _: Nil{}
def bd_names(env: List<&2, Bd>) -> List<&2, String>:
  match env:
    case Nil{}: Nil{}
    case Bd{v, _} <> r: v <> bd_names(r)
def rg_no_width(env: List<&2, Bd>) -> Bool:
  match env:
    case Nil{}: True{}
    case Bd{_, Wide{_}} <> _: False{}
    case _ <> r: rg_no_width(r)
# Only a width mentions a name. For the rest the first of two equal names counts, as in `look`.
def rg_body(r: T, +env: List<&2, Bd>) -> Bool:
  Bool.and(Bool.or(rg_no_width(env), no_dups(bd_names(env))), Maybe.is_some(&2, Rg, rg_term(r, env, Nil{})))
def rg_eqs(es: List<&2, Eq>, +needs: List<&2, Rg>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, r} <> rest:
      +ps = rg_inputs(l, Nil{})
      +given = rg_given(needs, ps, 0n)
      Bool.and(rg_body(r, rg_env(given, ps, given)), rg_eqs(rest, needs))
def rg_needs(+f: String) -> List<&2, Rg>:
  Maybe.default(&2, List<&2, Rg>, Maybe.map(&2, Rgs, List<&2, Rg>, \{Rgs: needs => _ => _ => needs}, rg_of(f)), Nil{})
def rg_def(d: Rd) -> Bool:
  Rd{name, eqs} = d
  rg_eqs(eqs, rg_needs(name))

# --- The table against the signatures of the file ---

def rg_type(r: Rg, other: Type) -> Type:
  match r:
    case Whole{}: Nat
    case Low{}: U32
    case Code{}: Char
    case _: other
def rg_at(rs: List<&2, Rg>, i: Nat) -> Rg:
  match rs i:
    case Nil{} _: Free{}
    case r <> _ 0n: r
    case _ <> rest 1n+p: rg_at(rest, p)
def rg_gives(+f: String) -> Rg:
  Maybe.default(&2, Rg, Maybe.map(&2, Rgs, Rg, \{Rgs: _ => _ => ret => ret}, rg_of(f)), Free{})
def rg_says(antt: String, r: Rg) -> Bool:
  match r:
    case Free{}: Bool.not(str_in(antt, ["ℕ", "Word"]))
    case Whole{}: String.eq(antt, "ℕ")
    case Low{}: String.eq(antt, "ℕ")
    case Code{}: String.eq(antt, "ℕ")
    case _: Bool.not(String.eq(antt, "ℕ"))
def rg_all_say(ts: List<&2, String>, rs: List<&2, Rg>) -> Bool:
  match ts rs:
    case Nil{} Nil{}: True{}
    case t <> ts r <> rs: Bool.and(rg_says(t, r), rg_all_say(ts, rs))
    case _ _: False{}
def rg_same(as: List<&2, Rg>, bs: List<&2, Rg>) -> Bool:
  match as bs:
    case Whole{} <> r Whole{} <> q: rg_same(r, q)
    case Low{} <> r Low{} <> q: rg_same(r, q)
    case Code{} <> r Code{} <> q: rg_same(r, q)
    case Whole{} <> _ _: False{}
    case Low{} <> _ _: False{}
    case Code{} <> _ _: False{}
    case _ <> r _ <> q: rg_same(r, q)
    case Nil{} Nil{}: True{}
    case _ _: False{}
def rg_ctor(c: CtorDecl) -> Bool:
  match c:
    case CtorDecl{+name, +fields, _}:
      Bool.and(rg_all_say(fields, rg_needs(name)), Bool.and(rg_all_say(fields, rg_fields(name)), rg_same(rg_needs(name), rg_fields(name))))
def rg_ctors(cs: List<&2, CtorDecl>) -> Bool:
  List.all(&2, CtorDecl, c => rg_ctor(c), cs)
def rg_data(d: DataDecl) -> Bool:
  DataDecl{_, cs} = d
  rg_ctors(cs)
def rg_is_helper(+d: DefDecl) -> Bool:
  Bool.or(is_str_eq_def(d), is_str_empty_def(d))
def rg_def_decl(+d: DefDecl) -> Bool:
  match d:
    case DefDecl{_, +name, sig, eqs}:
      Bool.or(rg_is_helper(d),
        Bool.and(rg_all_say(sig, List.append(&2, Rg, rg_needs(name), [rg_gives(name)])), rg_eqs(eqs, rg_needs(name))))
def ranges_ok(+sf: SpecFile) -> Bool:
  Bool.and(List.all(&2, DataDecl, d => rg_data(d), file_datas(sf)),
    List.all(&2, DefDecl, d => rg_def_decl(d), file_defs(sf)))


def file_ranges_ok() -> {ranges_ok(spec()) == True{} : Bool}:
  {==}

# A contract says nothing about an input that its guard rules out. So a guard may ask only
# that a sum or a product that the function computes stays below 2^64, and that a call meets
# the guard of its own function, each in the branch where the function does it.

type Sb is Data:
  Sb{v: String, t: T}
type Look is Data:
  Here{}
  Arm{c: String, xs: List<&2, T>, hole: T}
  Each{x: T}
type Did is Data:
  Does{t: T}
  Picks{c: T, a: T, b: T, env: List<&2, Sb>}
  Opens{x: T, arms: T, env: List<&2, Sb>}
type Known is Data:
  Known{c: String, xs: List<&2, T>}

def t_eq(a: T, b: T) -> Bool:
  match a b:
    case Nm{s} Nm{r}: String.eq(s, r)
    case Nu{s} Nu{r}: String.eq(s, r)
    case Ap{f, x} Ap{g, y}: Bool.and(t_eq(f, g), t_eq(x, y))
    case Pa{x} Pa{y}: t_eq(x, y)
    case Op{o, x, y} Op{p, z, w}: Bool.and(String.eq(o, p), Bool.and(t_eq(x, z), t_eq(y, w)))
    case Le{v, _, x, t} Le{w, _, y, u}: Bool.and(String.eq(v, w), Bool.and(t_eq(x, y), t_eq(t, u)))
    case El{x, t} El{y, u}: Bool.and(t_eq(x, y), t_eq(t, u))
    case Ar{c, _, t, n} Ar{d, _, u, m}: Bool.and(String.eq(c, d), Bool.and(t_eq(t, u), t_eq(n, m)))
    case No{} No{}: True{}
    case _ _: False{}

def flat(t: T) -> T:
  match t:
    case Pa{u}: flat(u)
    case Ap{f, x}: Ap{flat(f), flat(x)}
    case ApNl{f, x}: Ap{flat(f), flat(x)}
    case Op{o, x, y}: Op{o, flat(x), flat(y)}
    case Le{v, ty, x, u}: Le{v, ty, flat(x), flat(u)}
    case El{x, arms}: El{flat(x), flat(arms)}
    case Ar{c, vs, u, n}: Ar{c, vs, flat(u), flat(n)}
    case u: u

# --- A term without lets. An arm has fields of its scrutinee for its variables. ---

def sb_look(env: List<&2, Sb>, +s: String) -> T:
  match env:
    case Nil{}: Nm{s}
    case Sb{v, t} <> r: Bool.pick(T, String.eq(v, s), t, sb_look(r, s))
def sb_has(env: List<&2, Sb>, +s: String) -> Bool:
  match env:
    case Nil{}: False{}
    case Sb{v, _} <> r: Bool.or(String.eq(v, s), sb_has(r, s))
def sb_bind(vs: List<&2, String>, xs: List<&2, T>, +hole: T, env: List<&2, Sb>) -> List<&2, Sb>:
  match vs xs:
    case Nil{} _: env
    case v <> r Nil{}: Sb{v, hole} <> sb_bind(r, Nil{}, Pa{hole}, env)
    case v <> r x <> q: Sb{v, x} <> sb_bind(r, q, hole, env)
def field(c: String, x: T) -> T:
  Le{c, None{}, x, No{}}
def known(t: T, xs: List<&2, T>) -> Maybe<&2, Known>:
  match t:
    case Nm{+s}: Bool.pick(Maybe<&2, Known>, is_constructor(s), Some{Known{s, xs}}, None{})
    case Ap{f, x}: known(f, x <> xs)
    case _: None{}
def opened(-A: Data, m: Maybe<&2, Known>, yes: String -> List<&2, T> -> A, no: Unit -> A) -> A:
  match m:
    case None{}: no(Unit{})
    case Some{Known{c, xs}}: yes(c, xs)
def pick_t(b: Bool, t: Unit -> T, f: Unit -> T) -> T:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def plain(t: T, +env: List<&2, Sb>, look: Look) -> T:
  match t look:
    case Nm{s} Here{}: sb_look(env, s)
    case Nu{s} Here{}: Nu{s}
    case Ap{f, x} Here{}: Ap{plain(f, env, Here{}), plain(x, env, Here{})}
    case Op{o, x, y} Here{}: Op{o, plain(x, env, Here{}), plain(y, env, Here{})}
    case Le{v, _, x, u} Here{}: plain(u, Sb{v, plain(x, env, Here{})} <> env, Here{})
    case El{x, +arms} Here{}:
      +px = plain(x, env, Here{})
      opened(T, known(px, []), c => xs => plain(arms, env, Arm{c, xs, No{}}), _ => El{px, plain(arms, env, Each{px})})
    case Ar{+c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      pick_t(String.eq(c, d), _ => plain(u, sb_bind(vs, xs, hole, env), Here{}), _ => plain(n, env, Arm{d, xs, hole}))
    case Ar{+c, vs, u, n} Each{+x}: Ar{c, [], plain(u, sb_bind(vs, [], field(c, x), env), Here{}), plain(n, env, Each{x})}
    case _ _: No{}

# --- What a body computes in any case, so not what is in a branch ---

def choice(f: T) -> Bool:
  match f:
    case Ap{Nm{s}, c}: String.eq(s, "cond")
    case Ap{Ap{Nm{s}, c}, a}: String.eq(s, "cond")
    case _: False{}
def does(+f: T, +x: T, +env: List<&2, Sb>, +acc: List<&2, Did>) -> List<&2, Did>:
  match f:
    case Nm{+s}:
      Does{plain(Ap{Nm{s}, x}, env, Here{})} <> Bool.pick(List<&2, Did>, Bool.and(Bool.not(sb_has(env, s)), String.eq(s, "suc")), Does{Op{"+", plain(x, env, Here{}), Nu{"1"}}} <> acc, acc)
    case Ap{Ap{Nm{+s}, +c}, +a}:
      Bool.pick(Did, Bool.and(Bool.not(sb_has(env, s)), String.eq(s, "cond")), Picks{plain(c, env, Here{}), a, x, env}, Does{plain(Ap{Ap{Ap{Nm{s}, c}, a}, x}, env, Here{})}) <> acc
    case +g: Does{plain(Ap{g, x}, env, Here{})} <> acc
def pick_did(b: Bool, t: Unit -> List<&2, Did>, f: Unit -> List<&2, Did>) -> List<&2, Did>:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def uses_var(t: T, +v: String) -> Bool:
  match t:
    case Nm{s}: String.eq(v, s)
    case Pa{u}: uses_var(u, v)
    case Ap{f, x}: Bool.or(uses_var(f, v), uses_var(x, v))
    case ApNl{f, x}: Bool.or(uses_var(f, v), uses_var(x, v))
    case Op{_, x, y}: Bool.or(uses_var(x, v), uses_var(y, v))
    case Le{+w, _, x, +u}:
      Bool.or(
        Bool.and(uses_var(u, w), uses_var(x, v)),
        Bool.and(Bool.not(String.eq(v, w)), uses_var(u, v)))
    case El{x, arms}: Bool.or(uses_var(x, v), uses_var(arms, v))
    case Ar{_, vs, u, n}: Bool.or(Bool.and(Bool.not(str_in(v, vs)), uses_var(u, v)), uses_var(n, v))
    case _: False{}
def found(t: T, +env: List<&2, Sb>, look: Look, +acc: List<&2, Did>) -> List<&2, Did>:
  match t look:
    case Nm{s} Here{}: Does{sb_look(env, s)} <> acc
    case Ap{+f, +x} Here{}: does(f, x, env, found(f, env, Here{}, pick_did(choice(f), _ => acc, _ => found(x, env, Here{}, acc))))
    case Op{+o, +x, +y} Here{}: Does{plain(Op{o, x, y}, env, Here{})} <> found(x, env, Here{}, found(y, env, Here{}, acc))
    case Le{+v, _, +x, +u} Here{}:
      pick_did(uses_var(u, v),
        _ => found(x, env, Here{}, found(u, Sb{v, plain(x, env, Here{})} <> env, Here{}, acc)),
        _ => found(u, env, Here{}, acc))
    case El{+x, +arms} Here{}:
      +px = plain(x, env, Here{})
      found(x, env, Here{}, opened(List<&2, Did>, known(px, []), c => xs => found(arms, env, Arm{c, xs, No{}}, acc), _ => Opens{px, arms, env} <> acc))
    case Ar{c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      pick_did(String.eq(c, d), _ => found(u, sb_bind(vs, xs, hole, env), Here{}, acc), _ => found(n, env, Arm{d, xs, hole}, acc))
    case _ _: acc

# --- Does the guard ask only for that? ---

def in_did(did: List<&2, Did>, +t: T) -> Bool:
  match did:
    case Nil{}: False{}
    case Does{u} <> r: Bool.or(t_eq(t, u), in_did(r, t))
    case _ <> r: in_did(r, t)
def picked(did: List<&2, Did>, +c: T, +yes: Bool) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Picks{d, a, b, env} <> r:
      +rest = picked(r, c, yes)
      Bool.pick(List<&2, Did>, t_eq(c, d), found(Bool.pick(T, yes, a, b), env, Here{}, rest), rest)
    case _ <> r: picked(r, c, yes)
def opens(did: List<&2, Did>, +x: T) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Opens{+y, arms, env} <> r:
      +rest = opens(r, x)
      Bool.pick(List<&2, Did>, t_eq(x, y), Opens{y, arms, env} <> rest, rest)
    case _ <> r: opens(r, x)
def in_arm(did: List<&2, Did>, +c: String) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Opens{x, arms, env} <> r: found(arms, env, Arm{c, [], field(c, x)}, in_arm(r, c))
    case _ <> r: in_arm(r, c)
def fits_heres(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c0, SCon{c1, SCon{c2, SCon{c3, SCon{c4, r}}}}}:
      Bool.and(Char.is_eq(c0, '_'), Bool.and(Char.is_eq(c1, 'h'), Bool.and(Char.is_eq(c2, 'e'), Bool.and(Char.is_eq(c3, 'r'), Bool.and(Char.is_eq(c4, 'e'), fits_heres(r))))))
    case _: False{}
def fits_tail(s: String) -> Bool:
  match s:
    case SCon{c0, SCon{c1, SCon{c2, SCon{c3, SCon{c4, r}}}}}:
      Bool.and(Char.is_eq(c0, '_'), Bool.and(Char.is_eq(c1, 'f'), Bool.and(Char.is_eq(c2, 'i'), Bool.and(Char.is_eq(c3, 't'), Bool.and(Char.is_eq(c4, 's'), fits_heres(r))))))
    case _: False{}
def dec_digit(+c: Char) -> Nat:
  Bool.pick(Nat, Char.is_eq(c, '1'), 1n,
  Bool.pick(Nat, Char.is_eq(c, '2'), 2n,
  Bool.pick(Nat, Char.is_eq(c, '3'), 3n,
  Bool.pick(Nat, Char.is_eq(c, '4'), 4n,
  Bool.pick(Nat, Char.is_eq(c, '5'), 5n,
  Bool.pick(Nat, Char.is_eq(c, '6'), 6n,
  Bool.pick(Nat, Char.is_eq(c, '7'), 7n,
  Bool.pick(Nat, Char.is_eq(c, '8'), 8n,
  Bool.pick(Nat, Char.is_eq(c, '9'), 9n, 0n)))))))))
def dec_cons(+d: Nat, r: List<&2, Nat>) -> List<&2, Nat>:
  match r:
    case Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(d, 0n), Nil{}, [d])
    case x <> xs: d <> (x <> xs)
def dec_str(s: String, acc: List<&2, Nat>) -> List<&2, Nat>:
  match s:
    case SNil{}: acc
    case SCon{c, r}: dec_str(r, dec_cons(dec_digit(c), acc))
def dec_u64_lim() -> List<&2, Nat>:
  [6n, 1n, 6n, 1n, 5n, 5n, 9n, 0n, 7n, 3n, 7n, 0n, 4n, 4n, 7n, 6n, 4n, 4n, 8n, 1n]
def dec_lt_go(a: List<&2, Nat>, b: List<&2, Nat>, acc: Bool) -> Bool:
  match a b:
    case Nil{} Nil{}: acc
    case Nil{} _ <> _: True{}
    case _ <> _ Nil{}: False{}
    case +x <> r +y <> q: dec_lt_go(r, q, Bool.pick(Bool, Nat.is_eq(x, y), acc, Nat.is_lt(x, y)))
def dec_lt_u64(a: List<&2, Nat>) -> Bool:
  dec_lt_go(a, dec_u64_lim(), False{})
def dec_add(a: List<&2, Nat>, b: List<&2, Nat>, +carry: Nat) -> List<&2, Nat>:
  match a b:
    case Nil{} Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(carry, 0n), Nil{}, [carry])
    case x <> r Nil{}:
      +s = Nat.add(x, carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(r, Nil{}, Bool.pick(Nat, over, 1n, 0n)))
    case Nil{} y <> q:
      +s = Nat.add(y, carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(Nil{}, q, Bool.pick(Nat, over, 1n, 0n)))
    case x <> r y <> q:
      +s = Nat.add(Nat.add(x, y), carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(r, q, Bool.pick(Nat, over, 1n, 0n)))
def dec_mul_d(a: List<&2, Nat>, +d: Nat, +carry: Nat) -> List<&2, Nat>:
  match a:
    case Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(carry, 0n), Nil{}, [carry])
    case x <> r:
      +p = Nat.add(Nat.mul(x, d), carry)
      +q = Nat.div(p, 10n)
      dec_cons(Nat.sub(p, Nat.mul(q, 10n)), dec_mul_d(r, d, q))
def dec_mul(a: List<&2, Nat>, +b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}: Nil{}
    case +d <> r:
      +tail = dec_mul(r, b)
      +hi = Bool.pick(List<&2, Nat>, dec_lt_u64(tail), dec_cons(0n, tail), dec_u64_lim())
      Bool.pick(List<&2, Nat>, Nat.is_eq(d, 0n), hi, dec_add(dec_mul_d(b, d, 0n), hi, 0n))
def min_dec(t: T) -> List<&2, Nat>:
  match t:
    case Nu{s}: dec_str(s, Nil{})
    case Pa{u}: min_dec(u)
    case Ap{Nm{s}, x}: Bool.pick(List<&2, Nat>, String.eq(s, "suc"), dec_add(min_dec(x), [1n], 0n), Nil{})
    case Op{+o, x, y}:
      +a = min_dec(x)
      +b = min_dec(y)
      Bool.pick(List<&2, Nat>, String.eq(o, "+"), dec_add(a, b, 0n),
        Bool.pick(List<&2, Nat>, String.eq(o, "*"), dec_mul(a, b), Nil{}))
    case _: Nil{}
def nums_lt_u64(t: T) -> Bool:
  match t:
    case Nu{s}: dec_lt_u64(dec_str(s, Nil{}))
    case Pa{u}: nums_lt_u64(u)
    case Ap{f, x}: Bool.and(nums_lt_u64(f), nums_lt_u64(x))
    case ApNl{f, x}: Bool.and(nums_lt_u64(f), nums_lt_u64(x))
    case Op{_, x, y}: Bool.and(nums_lt_u64(x), nums_lt_u64(y))
    case Le{_, _, x, u}: Bool.and(nums_lt_u64(x), nums_lt_u64(u))
    case El{x, arms}: Bool.and(nums_lt_u64(x), nums_lt_u64(arms))
    case Ar{_, _, u, n}: Bool.and(nums_lt_u64(u), nums_lt_u64(n))
    case _: True{}
def u64_plausible(+s: T) -> Bool:
  Bool.and(nums_lt_u64(s), dec_lt_u64(min_dec(s)))
def owner_go(s: String) -> Maybe<&2, String>:
  match s:
    case SNil{}: None{}
    case SCon{+c, +r}: Bool.pick(Maybe<&2, String>, fits_tail(SCon{c, r}), Some{""}, Maybe.map(&2, String, String, x => SCon{c, x}, owner_go(r)))
def owner(s: String) -> String:
  Maybe.default(&2, String, owner_go(s), "")
def of_owner(t: T) -> T:
  match t:
    case Nm{s}: Nm{owner(s)}
    case Ap{f, x}: Ap{of_owner(f), x}
    case x: x
def head(t: T) -> String:
  match t:
    case Nm{s}: s
    case Ap{f, _}: head(f)
    case _: ""
def grows(t: T) -> Bool:
  match t:
    case Op{o, _, _}: str_in(o, ["+", "*"])
    case _: False{}
def call_met(+t: T, +did: List<&2, Did>, guards: List<&2, String>) -> Bool:
  Bool.and(str_in(head(t), guards), in_did(did, of_owner(t)))
def met(t: T, +did: List<&2, Did>, +guards: List<&2, String>) -> Bool:
  match t:
    case Ap{Ap{Nm{+f}, +s}, Nu{+n}}:
      Bool.pick(Bool, String.eq(f, "ltb"), Bool.and(String.eq(n, "18446744073709551616"), Bool.and(grows(s), Bool.and(u64_plausible(s), in_did(did, s)))), call_met(Ap{Ap{Nm{f}, s}, Nu{n}}, did, guards))
    case +g: call_met(g, did, guards)
def asks(t: T, +env: List<&2, Sb>, look: Look, +did: List<&2, Did>, +guards: List<&2, String>) -> Bool:
  match t look:
    case Nm{+s} Here{}: Bool.or(Bool.and(Bool.not(sb_has(env, s)), str_in(s, ["true", "false"])), met(sb_look(env, s), did, guards))
    case Le{v, _, x, u} Here{}: asks(u, Sb{v, plain(x, env, Here{})} <> env, Here{}, did, guards)
    case Op{o, x, y} Here{}: Bool.and(String.eq(o, "&&"), Bool.and(asks(x, env, Here{}, did, guards), asks(y, env, Here{}, did, guards)))
    case Ap{Ap{Ap{Nm{+f}, +c}, +a}, +b} Here{}:
      +pc = plain(c, env, Here{})
      Bool.pick(Bool, Bool.and(Bool.not(sb_has(env, f)), String.eq(f, "cond")),
        Bool.and(asks(a, env, Here{}, picked(did, pc, True{}), guards), asks(b, env, Here{}, picked(did, pc, False{}), guards)),
        met(plain(Ap{Ap{Ap{Nm{f}, c}, a}, b}, env, Here{}), did, guards))
    case Ap{f, x} Here{}: met(plain(Ap{f, x}, env, Here{}), did, guards)
    case El{x, +arms} Here{}:
      +px = plain(x, env, Here{})
      opened(Bool, known(px, []), c => xs => asks(arms, env, Arm{c, xs, No{}}, did, guards), _ => asks(arms, env, Each{px}, opens(did, px), guards))
    case Ar{c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      Bool.pick(Bool, String.eq(c, d), asks(u, sb_bind(vs, xs, hole, env), Here{}, did, guards), asks(n, env, Arm{d, xs, hole}, did, guards))
    case Ar{+c, vs, u, n} Each{+x}:
      Bool.and(asks(u, sb_bind(vs, [], field(c, x), env), Here{}, in_arm(did, c), guards), asks(n, env, Each{x}, did, guards))
    case No{} Each{_}: True{}
    case _ _: False{}

# --- The equations of a guard and of its function that have an input in common ---

def bare(l: T) -> T:
  match l:
    case Ap{f, x}: Ap{bare(f), x}
    case _: Nu{""}
def meet(p: T, q: T) -> T:
  match p q:
    case Nu{a} Nu{b}: Nu{a}
    case Ap{f, x} Ap{g, y}: Ap{meet(f, g), meet(x, y)}
    case Nm{+s} Nm{+r}: Bool.pick(T, is_constructor(s), Bool.pick(T, Bool.or(String.eq(s, r), Bool.not(is_constructor(r))), Nm{s}, No{}), Nm{r})
    case Nm{s} +q: Bool.pick(T, is_constructor(s), No{}, q)
    case +p Nm{s}: Bool.pick(T, is_constructor(s), No{}, p)
    case _ _: No{}
def meets(t: T) -> Bool:
  match t:
    case No{}: False{}
    case Ap{f, x}: Bool.and(meets(f), meets(x))
    case _: True{}
def inputs(t: T, +hole: T) -> T:
  match t:
    case Nm{+s}: Bool.pick(T, is_constructor(s), Nm{s}, hole)
    case Ap{f, x}: Ap{inputs(f, Op{"<", hole, No{}}), inputs(x, Op{">", hole, No{}})}
    case x: x
def named(p: T, t: T, +env: List<&2, Sb>) -> List<&2, Sb>:
  match p t:
    case Nm{+s} +t: Bool.pick(List<&2, Sb>, is_constructor(s), env, Sb{s, t} <> env)
    case Ap{f, x} Ap{g, y}: named(f, g, named(x, y, env))
    case _ _: env
def pair_ok(+l: T, g: T, +m: T, b: T, +guards: List<&2, String>) -> Bool:
  +both = meet(l, m)
  +t = inputs(both, Nu{"#"})
  Bool.or(Bool.not(meets(both)), asks(g, named(l, t, []), Here{}, found(b, named(m, t, []), Here{}, []), guards))
def eq_ok(g: Eq, +m: T, b: T, +guards: List<&2, String>) -> Bool:
  match g:
    case Eq{l, t}: pair_ok(bare(flat(l)), flat(t), m, b, guards)
def rows_ok(+g: Eq, es: List<&2, Eq>, +guards: List<&2, String>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{m, b} <> r: Bool.and(eq_ok(g, bare(flat(m)), flat(b), guards), rows_ok(g, r, guards))
def eqs_ok(gs: List<&2, Eq>, +es: List<&2, Eq>, +guards: List<&2, String>) -> Bool:
  match gs:
    case Nil{}: True{}
    case +g <> r: Bool.and(rows_ok(g, es, guards), eqs_ok(r, es, guards))
def same_inputs(gs: List<&2, String>, fs: List<&2, String>) -> Bool:
  match gs fs:
    case Con{g, Nil{}} Con{f, Nil{}}: String.eq(g, "Bool")
    case Con{g, r} Con{f, q}: Bool.and(String.eq(g, f), same_inputs(r, q))
    case _ _: False{}
def inputs_ok(gs: Maybe<&2, List<&2, String>>, fs: Maybe<&2, List<&2, String>>) -> Bool:
  match gs fs:
    case Some{a} Some{b}: same_inputs(a, b)
    case _ _: False{}
def guard_ok(+sf: SpecFile, +name: String, +guards: List<&2, String>) -> Bool:
  +f = owner(name)
  Bool.and(inputs_ok(def_sig(sf, name), def_sig(sf, f)), eqs_ok(def_eqs(sf, name), def_eqs(sf, f), guards))
def guards_of(ds: List<&2, DefDecl>, +defs: List<&2, String>, +functions: List<&2, String>) -> List<&2, String>:
  match ds:
    case Nil{}: []
    case DefDecl{_, +name, _, _} <> r:
      +rest = guards_of(r, defs, functions)
      Bool.pick(List<&2, String>, Bool.and(str_in(owner(name), defs), Bool.not(str_in(name, functions))), name <> rest, rest)
def all_guards_ok(names: List<&2, String>, +sf: SpecFile, +guards: List<&2, String>) -> Bool:
  match names:
    case Nil{}: True{}
    case name <> r: Bool.and(guard_ok(sf, name, guards), all_guards_ok(r, sf, guards))
def guard_owners(names: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: []
    case name <> r: owner(name) <> guard_owners(r)
def guards_ok(+sf: SpecFile, functions: List<&2, String>, required: List<&2, String>) -> Bool:
  +guards = guards_of(file_defs(sf), all_def_names(file_defs(sf)), functions)
  Bool.and(no_dups(guard_owners(guards)), Bool.and(all_str_in(required, guards), all_guards_ok(guards, sf, guards)))

# --- A guard may be false only where the types leave no input ---
# no_false gives such an answer no value. For each guard that rules_out names, the proof file
# shows that it still has one for the inputs of the original function.

def no_false(t: T) -> T:
  match t:
    case Nm{+s}: pick_t(String.eq(s, "false"), _ => No{}, _ => Nm{s})
    case Pa{u}: Pa{no_false(u)}
    case Op{+o, +x, +y}: pick_t(String.eq(o, "&&"), _ => Op{o, no_false(x), no_false(y)}, _ => Op{o, x, y})
    case Le{v, ty, x, u}: Le{v, ty, x, no_false(u)}
    case El{x, arms}: El{x, no_false(arms)}
    case Ar{c, vs, u, n}: Ar{c, vs, no_false(u), no_false(n)}
    case Ap{+f, +x}: pick_t(String.eq(head(flat(f)), "cond"), _ => Ap{no_false(f), no_false(x)}, _ => Ap{f, x})
    case ApNl{+f, +x}: pick_t(String.eq(head(flat(f)), "cond"), _ => ApNl{no_false(f), no_false(x)}, _ => ApNl{f, x})
    case u: u
def no_false_eqs(es: List<&2, Eq>) -> List<&2, Eq>:
  match es:
    case Nil{}: []
    case Eq{l, r} <> q: Eq{l, no_false(r)} <> no_false_eqs(q)
def loses(es: List<&2, Eq>) -> Bool:
  match es:
    case Nil{}: False{}
    case Eq{_, +r} <> q: Bool.or(Bool.not(t_eq(flat(r), flat(no_false(r)))), loses(q))
def rules_out_go(names: List<&2, String>, +sf: SpecFile) -> List<&2, String>:
  match names:
    case Nil{}: []
    case +name <> r:
      +rest = rules_out_go(r, sf)
      Bool.pick(List<&2, String>, loses(def_eqs(sf, name)), name <> rest, rest)
def rules_out(+sf: SpecFile, functions: List<&2, String>) -> List<&2, String>:
  rules_out_go(guards_of(file_defs(sf), all_def_names(file_defs(sf)), functions), sf)

# ---------------------------------------------------------------------------
# Datatype & constructor bijections against spec().
# ---------------------------------------------------------------------------
law data_count_EnvLane:
  {data_ctor_count(spec(), "EnvLane") == Some{4n} : Maybe<&2, Nat>}
def data_count_EnvLane():
  {==}

law ctor_sig_LaneSub:
  {find_ctor(spec(), "EnvLane", "LaneSub") == Some{CtorDecl{"LaneSub", map_antt([]), antt_type(T_EnvLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LaneSub():
  {==}

law ctor_open_LaneSub:
  {open(name("LaneSub", [])) == Some{Open{"LaneSub", []}} : Maybe<&2, Open>}
def ctor_open_LaneSub():
  {==}

law ctor_sig_LaneGeminiKey:
  {find_ctor(spec(), "EnvLane", "LaneGeminiKey") == Some{CtorDecl{"LaneGeminiKey", map_antt([]), antt_type(T_EnvLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LaneGeminiKey():
  {==}

law ctor_open_LaneGeminiKey:
  {open(name("LaneGeminiKey", [])) == Some{Open{"LaneGeminiKey", []}} : Maybe<&2, Open>}
def ctor_open_LaneGeminiKey():
  {==}

law ctor_sig_LaneAgentPlatform:
  {find_ctor(spec(), "EnvLane", "LaneAgentPlatform") == Some{CtorDecl{"LaneAgentPlatform", map_antt([]), antt_type(T_EnvLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LaneAgentPlatform():
  {==}

law ctor_open_LaneAgentPlatform:
  {open(name("LaneAgentPlatform", [])) == Some{Open{"LaneAgentPlatform", []}} : Maybe<&2, Open>}
def ctor_open_LaneAgentPlatform():
  {==}

law ctor_sig_LaneOauth:
  {find_ctor(spec(), "EnvLane", "LaneOauth") == Some{CtorDecl{"LaneOauth", map_antt([]), antt_type(T_EnvLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LaneOauth():
  {==}

law ctor_open_LaneOauth:
  {open(name("LaneOauth", [])) == Some{Open{"LaneOauth", []}} : Maybe<&2, Open>}
def ctor_open_LaneOauth():
  {==}

law data_roundtrip_EnvLane:
  for +x: K.EnvLane
  {apply_open(open(Ok{T_EnvLane{}, x})) == Ok{T_EnvLane{}, x} : Val}
def data_roundtrip_EnvLane(x):
  match x:
    case K.LaneSub{}: {==}
    case K.LaneGeminiKey{}: {==}
    case K.LaneAgentPlatform{}: {==}
    case K.LaneOauth{}: {==}

law data_closed_EnvLane:
  for +x: K.EnvLane
  {ctor_in_data(spec(), "EnvLane", open_name(open(Ok{T_EnvLane{}, x}))) == True{} : Bool}
def data_closed_EnvLane(x):
  match x:
    case K.LaneSub{}: {==}
    case K.LaneGeminiKey{}: {==}
    case K.LaneAgentPlatform{}: {==}
    case K.LaneOauth{}: {==}

law data_count_EnvVarClass:
  {data_ctor_count(spec(), "EnvVarClass") == Some{5n} : Maybe<&2, Nat>}
def data_count_EnvVarClass():
  {==}

law ctor_sig_VarAllowlisted:
  {find_ctor(spec(), "EnvVarClass", "VarAllowlisted") == Some{CtorDecl{"VarAllowlisted", map_antt([]), antt_type(T_EnvVarClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_VarAllowlisted():
  {==}

law ctor_open_VarAllowlisted:
  {open(name("VarAllowlisted", [])) == Some{Open{"VarAllowlisted", []}} : Maybe<&2, Open>}
def ctor_open_VarAllowlisted():
  {==}

law ctor_sig_VarCaCert:
  {find_ctor(spec(), "EnvVarClass", "VarCaCert") == Some{CtorDecl{"VarCaCert", map_antt([]), antt_type(T_EnvVarClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_VarCaCert():
  {==}

law ctor_open_VarCaCert:
  {open(name("VarCaCert", [])) == Some{Open{"VarCaCert", []}} : Maybe<&2, Open>}
def ctor_open_VarCaCert():
  {==}

law ctor_sig_VarGeminiKey:
  {find_ctor(spec(), "EnvVarClass", "VarGeminiKey") == Some{CtorDecl{"VarGeminiKey", map_antt([]), antt_type(T_EnvVarClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_VarGeminiKey():
  {==}

law ctor_open_VarGeminiKey:
  {open(name("VarGeminiKey", [])) == Some{Open{"VarGeminiKey", []}} : Maybe<&2, Open>}
def ctor_open_VarGeminiKey():
  {==}

law ctor_sig_VarGcpPlatform:
  {find_ctor(spec(), "EnvVarClass", "VarGcpPlatform") == Some{CtorDecl{"VarGcpPlatform", map_antt([]), antt_type(T_EnvVarClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_VarGcpPlatform():
  {==}

law ctor_open_VarGcpPlatform:
  {open(name("VarGcpPlatform", [])) == Some{Open{"VarGcpPlatform", []}} : Maybe<&2, Open>}
def ctor_open_VarGcpPlatform():
  {==}

law ctor_sig_VarForbidden:
  {find_ctor(spec(), "EnvVarClass", "VarForbidden") == Some{CtorDecl{"VarForbidden", map_antt([]), antt_type(T_EnvVarClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_VarForbidden():
  {==}

law ctor_open_VarForbidden:
  {open(name("VarForbidden", [])) == Some{Open{"VarForbidden", []}} : Maybe<&2, Open>}
def ctor_open_VarForbidden():
  {==}

law data_roundtrip_EnvVarClass:
  for +x: K.EnvVarClass
  {apply_open(open(Ok{T_EnvVarClass{}, x})) == Ok{T_EnvVarClass{}, x} : Val}
def data_roundtrip_EnvVarClass(x):
  match x:
    case K.VarAllowlisted{}: {==}
    case K.VarCaCert{}: {==}
    case K.VarGeminiKey{}: {==}
    case K.VarGcpPlatform{}: {==}
    case K.VarForbidden{}: {==}

law data_closed_EnvVarClass:
  for +x: K.EnvVarClass
  {ctor_in_data(spec(), "EnvVarClass", open_name(open(Ok{T_EnvVarClass{}, x}))) == True{} : Bool}
def data_closed_EnvVarClass(x):
  match x:
    case K.VarAllowlisted{}: {==}
    case K.VarCaCert{}: {==}
    case K.VarGeminiKey{}: {==}
    case K.VarGcpPlatform{}: {==}
    case K.VarForbidden{}: {==}

law data_count_ValState:
  {data_ctor_count(spec(), "ValState") == Some{3n} : Maybe<&2, Nat>}
def data_count_ValState():
  {==}

law ctor_sig_ValAbsent:
  {find_ctor(spec(), "ValState", "ValAbsent") == Some{CtorDecl{"ValAbsent", map_antt([]), antt_type(T_ValState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ValAbsent():
  {==}

law ctor_open_ValAbsent:
  {open(name("ValAbsent", [])) == Some{Open{"ValAbsent", []}} : Maybe<&2, Open>}
def ctor_open_ValAbsent():
  {==}

law ctor_sig_ValEmpty:
  {find_ctor(spec(), "ValState", "ValEmpty") == Some{CtorDecl{"ValEmpty", map_antt([]), antt_type(T_ValState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ValEmpty():
  {==}

law ctor_open_ValEmpty:
  {open(name("ValEmpty", [])) == Some{Open{"ValEmpty", []}} : Maybe<&2, Open>}
def ctor_open_ValEmpty():
  {==}

law ctor_sig_ValNonEmpty:
  {find_ctor(spec(), "ValState", "ValNonEmpty") == Some{CtorDecl{"ValNonEmpty", map_antt([]), antt_type(T_ValState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ValNonEmpty():
  {==}

law ctor_open_ValNonEmpty:
  {open(name("ValNonEmpty", [])) == Some{Open{"ValNonEmpty", []}} : Maybe<&2, Open>}
def ctor_open_ValNonEmpty():
  {==}

law data_roundtrip_ValState:
  for +x: K.ValState
  {apply_open(open(Ok{T_ValState{}, x})) == Ok{T_ValState{}, x} : Val}
def data_roundtrip_ValState(x):
  match x:
    case K.ValAbsent{}: {==}
    case K.ValEmpty{}: {==}
    case K.ValNonEmpty{}: {==}

law data_closed_ValState:
  for +x: K.ValState
  {ctor_in_data(spec(), "ValState", open_name(open(Ok{T_ValState{}, x}))) == True{} : Bool}
def data_closed_ValState(x):
  match x:
    case K.ValAbsent{}: {==}
    case K.ValEmpty{}: {==}
    case K.ValNonEmpty{}: {==}

law data_count_EnvKeep:
  {data_ctor_count(spec(), "EnvKeep") == Some{2n} : Maybe<&2, Nat>}
def data_count_EnvKeep():
  {==}

law ctor_sig_DropVar:
  {find_ctor(spec(), "EnvKeep", "DropVar") == Some{CtorDecl{"DropVar", map_antt([]), antt_type(T_EnvKeep{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DropVar():
  {==}

law ctor_open_DropVar:
  {open(name("DropVar", [])) == Some{Open{"DropVar", []}} : Maybe<&2, Open>}
def ctor_open_DropVar():
  {==}

law ctor_sig_KeepVar:
  {find_ctor(spec(), "EnvKeep", "KeepVar") == Some{CtorDecl{"KeepVar", map_antt([]), antt_type(T_EnvKeep{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KeepVar():
  {==}

law ctor_open_KeepVar:
  {open(name("KeepVar", [])) == Some{Open{"KeepVar", []}} : Maybe<&2, Open>}
def ctor_open_KeepVar():
  {==}

law data_roundtrip_EnvKeep:
  for +x: K.EnvKeep
  {apply_open(open(Ok{T_EnvKeep{}, x})) == Ok{T_EnvKeep{}, x} : Val}
def data_roundtrip_EnvKeep(x):
  match x:
    case K.DropVar{}: {==}
    case K.KeepVar{}: {==}

law data_closed_EnvKeep:
  for +x: K.EnvKeep
  {ctor_in_data(spec(), "EnvKeep", open_name(open(Ok{T_EnvKeep{}, x}))) == True{} : Bool}
def data_closed_EnvKeep(x):
  match x:
    case K.DropVar{}: {==}
    case K.KeepVar{}: {==}

law data_count_HostOs:
  {data_ctor_count(spec(), "HostOs") == Some{3n} : Maybe<&2, Nat>}
def data_count_HostOs():
  {==}

law ctor_sig_OsLinux:
  {find_ctor(spec(), "HostOs", "OsLinux") == Some{CtorDecl{"OsLinux", map_antt([]), antt_type(T_HostOs{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OsLinux():
  {==}

law ctor_open_OsLinux:
  {open(name("OsLinux", [])) == Some{Open{"OsLinux", []}} : Maybe<&2, Open>}
def ctor_open_OsLinux():
  {==}

law ctor_sig_OsDarwin:
  {find_ctor(spec(), "HostOs", "OsDarwin") == Some{CtorDecl{"OsDarwin", map_antt([]), antt_type(T_HostOs{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OsDarwin():
  {==}

law ctor_open_OsDarwin:
  {open(name("OsDarwin", [])) == Some{Open{"OsDarwin", []}} : Maybe<&2, Open>}
def ctor_open_OsDarwin():
  {==}

law ctor_sig_OsWin32:
  {find_ctor(spec(), "HostOs", "OsWin32") == Some{CtorDecl{"OsWin32", map_antt([]), antt_type(T_HostOs{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OsWin32():
  {==}

law ctor_open_OsWin32:
  {open(name("OsWin32", [])) == Some{Open{"OsWin32", []}} : Maybe<&2, Open>}
def ctor_open_OsWin32():
  {==}

law data_roundtrip_HostOs:
  for +x: K.HostOs
  {apply_open(open(Ok{T_HostOs{}, x})) == Ok{T_HostOs{}, x} : Val}
def data_roundtrip_HostOs(x):
  match x:
    case K.OsLinux{}: {==}
    case K.OsDarwin{}: {==}
    case K.OsWin32{}: {==}

law data_closed_HostOs:
  for +x: K.HostOs
  {ctor_in_data(spec(), "HostOs", open_name(open(Ok{T_HostOs{}, x}))) == True{} : Bool}
def data_closed_HostOs(x):
  match x:
    case K.OsLinux{}: {==}
    case K.OsDarwin{}: {==}
    case K.OsWin32{}: {==}

law data_count_RuntimeDirAction:
  {data_ctor_count(spec(), "RuntimeDirAction") == Some{3n} : Maybe<&2, Nat>}
def data_count_RuntimeDirAction():
  {==}

law ctor_sig_KeepRuntimeDir:
  {find_ctor(spec(), "RuntimeDirAction", "KeepRuntimeDir") == Some{CtorDecl{"KeepRuntimeDir", map_antt([]), antt_type(T_RuntimeDirAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KeepRuntimeDir():
  {==}

law ctor_open_KeepRuntimeDir:
  {open(name("KeepRuntimeDir", [])) == Some{Open{"KeepRuntimeDir", []}} : Maybe<&2, Open>}
def ctor_open_KeepRuntimeDir():
  {==}

law ctor_sig_UseRunUserUid:
  {find_ctor(spec(), "RuntimeDirAction", "UseRunUserUid") == Some{CtorDecl{"UseRunUserUid", map_antt([]), antt_type(T_RuntimeDirAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_UseRunUserUid():
  {==}

law ctor_open_UseRunUserUid:
  {open(name("UseRunUserUid", [])) == Some{Open{"UseRunUserUid", []}} : Maybe<&2, Open>}
def ctor_open_UseRunUserUid():
  {==}

law ctor_sig_LeaveRuntimeDirUnset:
  {find_ctor(spec(), "RuntimeDirAction", "LeaveRuntimeDirUnset") == Some{CtorDecl{"LeaveRuntimeDirUnset", map_antt([]), antt_type(T_RuntimeDirAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LeaveRuntimeDirUnset():
  {==}

law ctor_open_LeaveRuntimeDirUnset:
  {open(name("LeaveRuntimeDirUnset", [])) == Some{Open{"LeaveRuntimeDirUnset", []}} : Maybe<&2, Open>}
def ctor_open_LeaveRuntimeDirUnset():
  {==}

law data_roundtrip_RuntimeDirAction:
  for +x: K.RuntimeDirAction
  {apply_open(open(Ok{T_RuntimeDirAction{}, x})) == Ok{T_RuntimeDirAction{}, x} : Val}
def data_roundtrip_RuntimeDirAction(x):
  match x:
    case K.KeepRuntimeDir{}: {==}
    case K.UseRunUserUid{}: {==}
    case K.LeaveRuntimeDirUnset{}: {==}

law data_closed_RuntimeDirAction:
  for +x: K.RuntimeDirAction
  {ctor_in_data(spec(), "RuntimeDirAction", open_name(open(Ok{T_RuntimeDirAction{}, x}))) == True{} : Bool}
def data_closed_RuntimeDirAction(x):
  match x:
    case K.KeepRuntimeDir{}: {==}
    case K.UseRunUserUid{}: {==}
    case K.LeaveRuntimeDirUnset{}: {==}

law data_count_DbusAction:
  {data_ctor_count(spec(), "DbusAction") == Some{3n} : Maybe<&2, Nat>}
def data_count_DbusAction():
  {==}

law ctor_sig_KeepDbus:
  {find_ctor(spec(), "DbusAction", "KeepDbus") == Some{CtorDecl{"KeepDbus", map_antt([]), antt_type(T_DbusAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KeepDbus():
  {==}

law ctor_open_KeepDbus:
  {open(name("KeepDbus", [])) == Some{Open{"KeepDbus", []}} : Maybe<&2, Open>}
def ctor_open_KeepDbus():
  {==}

law ctor_sig_UseRunUserBus:
  {find_ctor(spec(), "DbusAction", "UseRunUserBus") == Some{CtorDecl{"UseRunUserBus", map_antt([]), antt_type(T_DbusAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_UseRunUserBus():
  {==}

law ctor_open_UseRunUserBus:
  {open(name("UseRunUserBus", [])) == Some{Open{"UseRunUserBus", []}} : Maybe<&2, Open>}
def ctor_open_UseRunUserBus():
  {==}

law ctor_sig_LeaveDbusUnset:
  {find_ctor(spec(), "DbusAction", "LeaveDbusUnset") == Some{CtorDecl{"LeaveDbusUnset", map_antt([]), antt_type(T_DbusAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_LeaveDbusUnset():
  {==}

law ctor_open_LeaveDbusUnset:
  {open(name("LeaveDbusUnset", [])) == Some{Open{"LeaveDbusUnset", []}} : Maybe<&2, Open>}
def ctor_open_LeaveDbusUnset():
  {==}

law data_roundtrip_DbusAction:
  for +x: K.DbusAction
  {apply_open(open(Ok{T_DbusAction{}, x})) == Ok{T_DbusAction{}, x} : Val}
def data_roundtrip_DbusAction(x):
  match x:
    case K.KeepDbus{}: {==}
    case K.UseRunUserBus{}: {==}
    case K.LeaveDbusUnset{}: {==}

law data_closed_DbusAction:
  for +x: K.DbusAction
  {ctor_in_data(spec(), "DbusAction", open_name(open(Ok{T_DbusAction{}, x}))) == True{} : Bool}
def data_closed_DbusAction(x):
  match x:
    case K.KeepDbus{}: {==}
    case K.UseRunUserBus{}: {==}
    case K.LeaveDbusUnset{}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_filter_env_var() -> SigTy:
  SigTy{[T_EnvLane{}, T_EnvVarClass{}, T_ValState{}], T_EnvKeep{}}

law sig_match_filter_env_var:
  {def_sig(spec(), "filter_env_var") == Some{antt_sig(sig_filter_env_var())} : Maybe<&2, List<&2, String>>}
def sig_match_filter_env_var():
  {==}

law def_eqs_filter_env_var:
  {def_eqs(spec(), "filter_env_var") == d_filter_env_var() : List<&2, Eq>}
def def_eqs_filter_env_var():
  {==}

def sig_type_filter_env_var() -> fn_type(sig_filter_env_var()):
  a0 => a1 => a2 => K.filter_env_var(a0, a1, a2)

law mean_filter_env_var:
  for +a0: K.EnvLane
  for +a1: K.EnvVarClass
  for +a2: K.ValState
  {run(d_filter_env_var(), "filter_env_var", [Ok{T_ValState{}, a2}, Ok{T_EnvVarClass{}, a1}, Ok{T_EnvLane{}, a0}]) == Ok{T_EnvKeep{}, K.filter_env_var(a0, a1, a2)} : Val}
def mean_filter_env_var(a0, a1, a2):
  match a0 a1 a2:
    case K.LaneGeminiKey{} K.VarForbidden{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneGeminiKey{} K.VarAllowlisted{} K.ValAbsent{}:
      {==}
    case K.LaneGeminiKey{} K.VarAllowlisted{} K.ValEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarAllowlisted{} K.ValNonEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarCaCert{} K.ValNonEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarCaCert{} K.ValAbsent{}:
      {==}
    case K.LaneGeminiKey{} K.VarCaCert{} K.ValEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarGeminiKey{} K.ValNonEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarGeminiKey{} K.ValAbsent{}:
      {==}
    case K.LaneGeminiKey{} K.VarGeminiKey{} K.ValEmpty{}:
      {==}
    case K.LaneGeminiKey{} K.VarGcpPlatform{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneAgentPlatform{} K.VarForbidden{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneAgentPlatform{} K.VarAllowlisted{} K.ValAbsent{}:
      {==}
    case K.LaneAgentPlatform{} K.VarAllowlisted{} K.ValEmpty{}:
      {==}
    case K.LaneAgentPlatform{} K.VarAllowlisted{} K.ValNonEmpty{}:
      {==}
    case K.LaneAgentPlatform{} K.VarCaCert{} K.ValNonEmpty{}:
      {==}
    case K.LaneAgentPlatform{} K.VarCaCert{} K.ValAbsent{}:
      {==}
    case K.LaneAgentPlatform{} K.VarCaCert{} K.ValEmpty{}:
      {==}
    case K.LaneAgentPlatform{} K.VarGeminiKey{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneAgentPlatform{} K.VarGcpPlatform{} K.ValNonEmpty{}:
      {==}
    case K.LaneAgentPlatform{} K.VarGcpPlatform{} K.ValAbsent{}:
      {==}
    case K.LaneAgentPlatform{} K.VarGcpPlatform{} K.ValEmpty{}:
      {==}
    case K.LaneSub{} K.VarForbidden{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneSub{} K.VarAllowlisted{} K.ValAbsent{}:
      {==}
    case K.LaneSub{} K.VarAllowlisted{} K.ValEmpty{}:
      {==}
    case K.LaneSub{} K.VarAllowlisted{} K.ValNonEmpty{}:
      {==}
    case K.LaneSub{} K.VarCaCert{} K.ValNonEmpty{}:
      {==}
    case K.LaneSub{} K.VarCaCert{} K.ValAbsent{}:
      {==}
    case K.LaneSub{} K.VarCaCert{} K.ValEmpty{}:
      {==}
    case K.LaneSub{} K.VarGeminiKey{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneSub{} K.VarGcpPlatform{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneOauth{} K.VarForbidden{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneOauth{} K.VarAllowlisted{} K.ValAbsent{}:
      {==}
    case K.LaneOauth{} K.VarAllowlisted{} K.ValEmpty{}:
      {==}
    case K.LaneOauth{} K.VarAllowlisted{} K.ValNonEmpty{}:
      {==}
    case K.LaneOauth{} K.VarCaCert{} K.ValNonEmpty{}:
      {==}
    case K.LaneOauth{} K.VarCaCert{} K.ValAbsent{}:
      {==}
    case K.LaneOauth{} K.VarCaCert{} K.ValEmpty{}:
      {==}
    case K.LaneOauth{} K.VarGeminiKey{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.LaneOauth{} K.VarGcpPlatform{} +val:
      match val:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}

def sig_resolve_linux_runtime_dir() -> SigTy:
  SigTy{[T_HostOs{}, T_ValState{}, Boo{}, Boo{}], T_RuntimeDirAction{}}

law sig_match_resolve_linux_runtime_dir:
  {def_sig(spec(), "resolve_linux_runtime_dir") == Some{antt_sig(sig_resolve_linux_runtime_dir())} : Maybe<&2, List<&2, String>>}
def sig_match_resolve_linux_runtime_dir():
  {==}

law def_eqs_resolve_linux_runtime_dir:
  {def_eqs(spec(), "resolve_linux_runtime_dir") == d_resolve_linux_runtime_dir() : List<&2, Eq>}
def def_eqs_resolve_linux_runtime_dir():
  {==}

def sig_type_resolve_linux_runtime_dir() -> fn_type(sig_resolve_linux_runtime_dir()):
  a0 => a1 => a2 => a3 => K.resolve_linux_runtime_dir(a0, a1, a2, a3)

law mean_resolve_linux_runtime_dir:
  for +a0: K.HostOs
  for +a1: K.ValState
  for +a2: Bool
  for +a3: Bool
  {run(d_resolve_linux_runtime_dir(), "resolve_linux_runtime_dir", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{T_ValState{}, a1}, Ok{T_HostOs{}, a0}]) == Ok{T_RuntimeDirAction{}, K.resolve_linux_runtime_dir(a0, a1, a2, a3)} : Val}
def mean_resolve_linux_runtime_dir(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.OsLinux{} K.ValNonEmpty{} +has_uid +run_user_exists:
      {==}
    case K.OsLinux{} K.ValAbsent{} True{} True{}:
      {==}
    case K.OsLinux{} K.ValAbsent{} True{} False{}:
      {==}
    case K.OsLinux{} K.ValAbsent{} False{} +run_user_exists:
      {==}
    case K.OsLinux{} K.ValEmpty{} True{} True{}:
      {==}
    case K.OsLinux{} K.ValEmpty{} True{} False{}:
      {==}
    case K.OsLinux{} K.ValEmpty{} False{} +run_user_exists:
      {==}
    case K.OsDarwin{} +current +has_uid +run_user_exists:
      match current:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.OsWin32{} +current +has_uid +run_user_exists:
      match current:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}

def sig_resolve_linux_dbus() -> SigTy:
  SigTy{[T_HostOs{}, T_ValState{}, Boo{}, Boo{}], T_DbusAction{}}

law sig_match_resolve_linux_dbus:
  {def_sig(spec(), "resolve_linux_dbus") == Some{antt_sig(sig_resolve_linux_dbus())} : Maybe<&2, List<&2, String>>}
def sig_match_resolve_linux_dbus():
  {==}

law def_eqs_resolve_linux_dbus:
  {def_eqs(spec(), "resolve_linux_dbus") == d_resolve_linux_dbus() : List<&2, Eq>}
def def_eqs_resolve_linux_dbus():
  {==}

def sig_type_resolve_linux_dbus() -> fn_type(sig_resolve_linux_dbus()):
  a0 => a1 => a2 => a3 => K.resolve_linux_dbus(a0, a1, a2, a3)

law mean_resolve_linux_dbus:
  for +a0: K.HostOs
  for +a1: K.ValState
  for +a2: Bool
  for +a3: Bool
  {run(d_resolve_linux_dbus(), "resolve_linux_dbus", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{T_ValState{}, a1}, Ok{T_HostOs{}, a0}]) == Ok{T_DbusAction{}, K.resolve_linux_dbus(a0, a1, a2, a3)} : Val}
def mean_resolve_linux_dbus(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.OsLinux{} K.ValNonEmpty{} +has_uid +bus_exists:
      {==}
    case K.OsLinux{} K.ValAbsent{} True{} True{}:
      {==}
    case K.OsLinux{} K.ValAbsent{} True{} False{}:
      {==}
    case K.OsLinux{} K.ValAbsent{} False{} +bus_exists:
      {==}
    case K.OsLinux{} K.ValEmpty{} True{} True{}:
      {==}
    case K.OsLinux{} K.ValEmpty{} True{} False{}:
      {==}
    case K.OsLinux{} K.ValEmpty{} False{} +bus_exists:
      {==}
    case K.OsDarwin{} +current +has_uid +bus_exists:
      match current:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}
    case K.OsWin32{} +current +has_uid +bus_exists:
      match current:
        case K.ValAbsent{}:
          {==}
        case K.ValEmpty{}:
          {==}
        case K.ValNonEmpty{}:
          {==}

def sig_missing_one() -> SigTy:
  SigTy{[Boo{}], Num{}}

law sig_match_missing_one:
  {def_sig(spec(), "missing_one") == Some{antt_sig(sig_missing_one())} : Maybe<&2, List<&2, String>>}
def sig_match_missing_one():
  {==}

law def_eqs_missing_one:
  {def_eqs(spec(), "missing_one") == d_missing_one() : List<&2, Eq>}
def def_eqs_missing_one():
  {==}

def sig_type_missing_one() -> fn_type(sig_missing_one()):
  a0 => K.missing_one(a0)

def typed_missing_one(a0: rg_type(rg_at(rg_needs("missing_one"), 0n), Bool)) -> rg_type(rg_gives("missing_one"), Nat):
  K.missing_one(a0)

law mean_missing_one:
  for +a0: Bool
  {run(d_missing_one(), "missing_one", [Ok{Boo{}, a0}]) == Ok{Num{}, K.missing_one(a0)} : Val}
def mean_missing_one(a0):
  match a0:
    case True{}:
      {==}
    case False{}:
      {==}

def sig_loopback_append_count() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}], Num{}}

law sig_match_loopback_append_count:
  {def_sig(spec(), "loopback_append_count") == Some{antt_sig(sig_loopback_append_count())} : Maybe<&2, List<&2, String>>}
def sig_match_loopback_append_count():
  {==}

law def_eqs_loopback_append_count:
  {def_eqs(spec(), "loopback_append_count") == d_loopback_append_count() : List<&2, Eq>}
def def_eqs_loopback_append_count():
  {==}

def sig_type_loopback_append_count() -> fn_type(sig_loopback_append_count()):
  a0 => a1 => a2 => K.loopback_append_count(a0, a1, a2)

def typed_loopback_append_count(a0: rg_type(rg_at(rg_needs("loopback_append_count"), 0n), Bool), a1: rg_type(rg_at(rg_needs("loopback_append_count"), 1n), Bool), a2: rg_type(rg_at(rg_needs("loopback_append_count"), 2n), Bool)) -> rg_type(rg_gives("loopback_append_count"), Nat):
  K.loopback_append_count(a0, a1, a2)

law mean_loopback_append_count:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  {run(d_loopback_append_count(), "loopback_append_count", [Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{Num{}, K.loopback_append_count(a0, a1, a2)} : Val}
def mean_loopback_append_count(a0, a1, a2):
  match a0 a1 a2:
    case +has_localhost +has_ipv4 +has_ipv6:
      {==}

# ---------------------------------------------------------------------------
# `_fits` guard proofs read directly from spec() using exact fits_u64.
# ---------------------------------------------------------------------------
law guard_and_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("&&", a, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
def guard_and_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("&&", _, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("&&", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.and(c, d)} : Val}
  {==}

law guard_or_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("||", a, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
def guard_or_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("||", _, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("||", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.or(c, d)} : Val}
  {==}

law u64_limit_exact:
  {B.dec_to_bin("18446744073709551616") == B.bin_pow2(64n) : B.Bin}
def u64_limit_exact():
  {==}

law fits_u64_zero:
  {B.fits_u64(0n) == True{} : Bool}
def fits_u64_zero():
  {==}

law sig_match_loopback_append_count_fits:
  {def_sig(spec(), "loopback_append_count_fits") == Some{antt_sig(SigTy{[Boo{}, Boo{}, Boo{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_loopback_append_count_fits():
  {==}

law def_eqs_loopback_append_count_fits:
  {def_eqs(spec(), "loopback_append_count_fits") == d_loopback_append_count_fits() : List<&2, Eq>}
def def_eqs_loopback_append_count_fits():
  {==}

law mean_loopback_append_count_fits:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  {run(d_loopback_append_count_fits(), "loopback_append_count_fits", [Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{Boo{}, fits_loopback_append_count_fits(a0, a1, a2)} : Val}
def mean_loopback_append_count_fits(a0, a1, a2):
  match a0 a1 a2:
    case +has_localhost +has_ipv4 +has_ipv6:
      {==}

# src/kernel.rt as the translator writes it. Bend prints the whole file from these items, so
# nothing in it can go unread: a type together with how it stands for one of the specification,
# a function together with its contract, and a law. Only the bodies of functions and what a
# law claims are plain lines. laws_core.bend reads the claims. No line has a line break in it,
# so the lines give the text of the file.

type Member is Data:
  Member{name: String, params: List<&2, String>, types: List<&2, String>, tag: String}
type Shape is Data:
  Enum{}
  Struct{}
  Never{}
type KItem is Data:
  KLine{s: String}
  KType{attrs: List<&2, String>, shape: Shape, name: String, rows: List<&2, Member>, any: Bool}
  KFn{public: Bool, note: List<&2, String>, rust: String, params: List<&2, Member>, ret: String, guard: Maybe<&2, String>, target: String, body: List<&2, String>}
  KClone{name: String, body: List<&2, String>}
  KLaw{note: List<&2, String>, rust: String, label: Maybe<&2, String>, claim: List<&2, String>}

def join(xs: List<&2, String>, +sep: String) -> String:
  match xs:
    case Nil{}: ""
    case x <> Nil{}: x
    case x <> r: String.append(x, String.append(sep, join(r, sep)))
def spaced(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> r: String.append(" ", String.append(x, spaced(r)))
def held(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> r: String.append(" (", String.append(x, String.append(")", held(r))))

# --- Printer ---

def show_variant(r: Member) -> String:
  match r:
    case Member{n, _, Nil{}, _}: String.concat(["    ", n, ","])
    case Member{n, _, ts, _}: String.concat(["    ", n, "(", join(ts, ", "), "),"])
def show_variants(rs: List<&2, Member>, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Nil{}: rest
    case r <> q: show_variant(r) <> show_variants(q, rest)
def show_fields(ps: List<&2, String>, ts: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match ps ts:
    case p <> r t <> q: String.concat(["    pub ", p, ": ", t, ","]) <> show_fields(r, q, rest)
    case _ _: rest
def show_record(rs: List<&2, Member>, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Con{Member{_, ps, ts, _}, _}: show_fields(ps, ts, rest)
    case _: rest
def show_model(r: Member, applied: Bool) -> String:
  match r:
    case Member{n, Nil{}, _, t}: String.concat(["    ghost ", n, " = { specs.", t, " };"])
    case Member{n, +ps, _, t}: String.concat(["    ghost ", n, " = { λ", spaced(ps), ". specs.", t, Bool.pick(String, applied, spaced(ps), ""), " };"])
def show_models(rs: List<&2, Member>, +applied: Bool, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Nil{}: rest
    case r <> q: show_model(r, applied) <> show_models(q, applied, rest)
def model_of(+n: String, rs: List<&2, Member>, applied: Bool, any: Bool) -> List<&2, String>:
  +close = Bool.pick(List<&2, String>, any, [String.concat(["    ghost any = { specs.b2r_any_", n, " };"]), "}", ""], ["}", ""])
  "}" <> "" <> String.concat(["impl Model for ", n, " {"]) <> String.concat(["    ghost Value = { specs.", n, " };"]) <> show_models(rs, applied, close)
def show_type(s: Shape, +n: String, +rs: List<&2, Member>, any: Bool) -> List<&2, String>:
  match s:
    case Enum{}: String.concat(["pub enum ", n, " {"]) <> show_variants(rs, model_of(n, rs, True{}, any))
    case Struct{}: String.concat(["pub struct ", n, " {"]) <> show_record(rs, model_of(n, rs, True{}, any))
    case Never{}: String.concat(["pub struct ", n, " {"]) <> show_record(rs, model_of(n, rs, False{}, any))
def param_text(ps: List<&2, Member>) -> List<&2, String>:
  match ps:
    case Member{n, _, t <> _, _} <> r: String.concat([n, ": ", t]) <> param_text(r)
    case _: []
def param_names(ps: List<&2, Member>) -> List<&2, String>:
  match ps:
    case Member{n, _, _, _} <> r: n <> param_names(r)
    case _: []
def show_guard(g: Maybe<&2, String>, given: String, rest: List<&2, String>) -> List<&2, String>:
  match g:
    case None{}: rest
    case Some{f}: String.concat(["    requires fits { specs.", f, given, " ≡ true }"]) <> rest
def ends_with(ls: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}: rest
    case l <> Nil{}: String.append(l, "}") <> rest
    case l <> r: l <> ends_with(r, rest)
def show_claim(label: Maybe<&2, String>, claim: List<&2, String>) -> List<&2, String>:
  match label claim:
    case _ Nil{}: []
    case None{} l <> r: ends_with(String.append("    ensures {", l) <> r, ["{}", ""])
    case Some{n} l <> r: ends_with(String.concat(["    ensures ", n, " {", l]) <> r, ["{}", ""])
def show_kitem(k: KItem) -> List<&2, String>:
  match k:
    case KLine{s}: [s]
    case KType{attrs, s, n, rs, any}: List.append(&2, String, attrs, show_type(s, n, rs, any))
    case KFn{public, note, rust, +ps, ret, guard, target, body}:
      +given = held(param_names(ps))
      List.append(&2, String, note, "#[total]" <> String.concat([Bool.pick(String, public, "pub ", ""), "fn ", rust, "(", join(param_text(ps), ", "), ") -> ", ret]) <>
        show_guard(guard, given, String.concat(["    ensures def_eq { result ≡ specs.", target, given, " }"]) <> "{" <> List.append(&2, String, body, ["}", ""])))
    case KClone{n, body}: String.concat(["impl Clone for ", n, " {"]) <> List.append(&2, String, body, ["}", ""])
    case KLaw{note, rust, label, claim}: List.append(&2, String, note, "#[total]" <> String.concat(["pub fn ", rust, "()"]) <> show_claim(label, claim))
def show_kernel(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case k <> r: List.append(&2, String, show_kitem(k), show_kernel(r))

# --- What an item may hold ---
# A text in an item could close it and open another one. So names have the characters of a
# name, a type has no brace, and a body has neither a quote, a comment nor an attribute.

type Mark is Data:
  Safe{}
  Slash{}
  Star{}
  Semi{}
  Brace{}
  Closes{}
  Banned{}
def mark(c: Char) -> Mark:
  match c:
    case '{': Brace{}
    case '}': Closes{}
    case '/': Slash{}
    case '*': Star{}
    case ';': Semi{}
    case '"': Banned{}
    case '\'': Banned{}
    case '#': Banned{}
    case '\\': Banned{}
    case '\n': Banned{}
    case _: Safe{}
def closed(depth: Nat, k: Nat -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match depth:
    case 0n: None{}
    case 1n+d: k(d)
def step(m: Mark, slash: Bool, depth: Nat, k: Bool -> Nat -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m slash:
    case Safe{} _: k(False{}, depth)
    case Semi{} _: k(False{}, depth)
    case Slash{} False{}: k(True{}, depth)
    case Slash{} True{}: None{}
    case Star{} False{}: k(False{}, depth)
    case Star{} True{}: None{}
    case Brace{} _: k(False{}, 1n+depth)
    case Closes{} _: closed(depth, d => k(False{}, d))
    case Banned{} _: None{}
# How many braces are open after a line. None{} if it closes one more, or has a comment, a text or an attribute.
def braces(s: String, slash: Bool, depth: Nat) -> Maybe<&2, Nat>:
  match s:
    case SNil{}: Some{depth}
    case SCon{c, r}: step(mark(c), slash, depth, b => d => braces(r, b, d))
def body_ok(ls: List<&2, String>, depth: Maybe<&2, Nat>) -> Bool:
  match ls depth:
    case _ None{}: False{}
    case Nil{} Some{d}: Nat.is_eq(d, 0n)
    case l <> r Some{d}: body_ok(r, braces(l, False{}, d))
def no_brace(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{'{', _}: False{}
    case SCon{'}', _}: False{}
    case SCon{_, r}: no_brace(r)
def claim_ok(+ls: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, ls)), Bool.and(List.all(&2, String, l => no_brace(l), ls), body_ok(ls, Some{0n})))
def one_line(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{'\n', _}: False{}
    case SCon{_, r}: one_line(r)
def is_note(s: String) -> Bool:
  match s:
    case SCon{'/', SCon{'/', r}}: one_line(r)
    case _: False{}
def notes_ok(ls: List<&2, String>) -> Bool:
  List.all(&2, String, l => is_note(l), ls)
def law_ok(note: List<&2, String>, rust: String, label: Maybe<&2, String>, claim: List<&2, String>) -> Bool:
  Bool.and(Bool.and(notes_ok(note), is_name(rust)), Bool.and(Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, l => is_name(l), label), True{}), claim_ok(claim)))
def is_letter(k: NameChar) -> Bool:
  match k:
    case Letter{}: True{}
    case _: False{}
def type_char(c: Char) -> Bool:
  match c:
    case '<': True{}
    case '>': True{}
    case '&': True{}
    case '[': True{}
    case ']': True{}
    case x: is_letter(name_char(x))
def rust_type_rest(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(type_char(c), rust_type_rest(r))
def rust_type(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, r}: Bool.and(type_char(c), rust_type_rest(r))
def all_rust_types(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(rust_type(x), all_rust_types(r))
def all_names(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(is_name(x), all_names(r))
def same_length(xs: List<&2, String>, ys: List<&2, String>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case _ <> r _ <> q: same_length(r, q)
    case _ _: False{}

def without_total(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}: []
    case +l <> r:
      +rest = without_total(r)
      Bool.pick(List<&2, String>, String.eq(l, "    #[total]"), rest, l <> rest)
def rows_closed(rs: List<&2, Member>) -> Bool:
  match rs:
    case Nil{}: True{}
    case Member{n, +ps, ts, t} <> r:
      Bool.and(Bool.and(Bool.and(is_name(n), is_name(t)), Bool.and(Bool.and(all_names(ps), no_dups(ps)), all_rust_types(ts))), rows_closed(r))
def params_closed(ps: List<&2, Member>) -> Bool:
  match ps:
    case Nil{}: True{}
    case Member{n, Nil{}, Con{ty, Nil{}}, t} <> r: Bool.and(Bool.and(is_name(n), Bool.and(rust_type(ty), String.eq(t, ""))), params_closed(r))
    case _ <> _: False{}
def item_closed(k: KItem) -> Bool:
  match k:
    case KLine{s}: str_in(s, ["", "use core::marker::Model;", "use core::convert::Infallible;", "use core::num::MaybeNan;", "use core::num::casts::FloatCast;"])
    case KType{attrs, _, n, rs, _}: Bool.and(Bool.and(is_name(n), all_str_in(attrs, ["#[derive(Clone, Copy)]", "#[derive(Clone, Drop)]", "#[derive(Drop)]", "#[total]"])), rows_closed(rs))
    case KFn{_, note, rust, +ps, ret, guard, target, body}:
      Bool.and(Bool.and(notes_ok(note), Bool.and(all_names([rust, target, Maybe.default(&2, String, guard, "fits")]), rust_type(ret))),
        Bool.and(Bool.and(params_closed(ps), no_dups(param_names(ps))), body_ok(body, Some{0n})))
    case KClone{n, body}: Bool.and(is_name(n), body_ok(without_total(body), Some{0n}))
    case KLaw{note, rust, label, claim}: law_ok(note, rust, label, claim)
def rust_names(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{_, _, rust, _, _, _, _, _} <> r: rust <> rust_names(r)
    case KLaw{_, rust, _, _} <> r: rust <> rust_names(r)
    case _ <> r: rust_names(r)
def items_closed(+ks: List<&2, KItem>) -> Bool:
  Bool.and(no_dups(rust_names(ks)), List.all(&2, KItem, k => item_closed(k), ks))

# --- An item and the specification ---

def snake_go(s: String, +prev: Bool) -> String:
  match s:
    case SNil{}: ""
    case SCon{+c, r}:
      +up = Char.is_upper(c)
      +low = Char.to_lower(c)
      +rest = snake_go(r, Bool.or(Char.is_lower(c), Char.is_digit(c)))
      Bool.pick(String, Bool.and(prev, up), SCon{'_', SCon{low, rest}}, SCon{low, rest})
def strip_tag(+p: Char, s: String) -> Maybe<&2, String>:
  match s:
    case SCon{c, SCon{'_', r}}: Bool.pick(Maybe<&2, String>, Char.is_eq(c, p), Some{r}, None{})
    case _: None{}
def has_num_suffix(full: String, base: String) -> Bool:
  match full base:
    case SCon{'_', +d} SNil{}: Bool.and(Bool.not(String.eq(d, "")), all_digits(d))
    case SCon{b, q} SCon{a, r}: Bool.and(Char.is_eq(a, b), has_num_suffix(q, r))
    case _ _: False{}
def rust_stem_ok(+r: String, +b: String, +rust: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(String.eq(r, b),
    Bool.or(Bool.and(has_num_suffix(r, b), Bool.not(str_in(rust, fnames))),
      Bool.and(has_num_suffix(b, r), Bool.not(str_in(target, rnames)))))
def rust_fits_base(+rust: String, +b: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(rust_stem_ok(rust, b, rust, target, rnames, fnames),
    Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, r => rust_stem_ok(r, b, rust, target, rnames, fnames), strip_tag('b', rust)), False{}))
def rust_ok(+rust: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(rust_fits_base(rust, snake_go(target, False{}), target, rnames, fnames),
    Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, t => rust_fits_base(rust, snake_go(t, False{}), target, rnames, fnames), strip_tag('k', target)), False{}))

# AnTT uses one numeric type. The range table distinguishes Nat from U32 and Char.
def rust_matches(+rust: String, +ty: String, rg: Rg, field: Bool) -> Bool:
  match rg:
    case Whole{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u64"))
    case Low{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u32"))
    case Code{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u32"))
    case _:
      Bool.pick(Bool, String.eq(ty, "Bool"), String.eq(rust, "bool"),
        Bool.pick(Bool, String.eq(ty, "b2r_float.Float"), String.eq(rust, "MaybeNan<f32>"),
          Bool.and(Bool.not(String.eq(ty, "ℕ")), Bool.or(String.eq(rust, ty),
            Bool.and(field, String.eq(rust, String.concat(["Box<", ty, ">"])))))))
def fields_ok(ts: List<&2, String>, fs: List<&2, String>, rs: List<&2, Rg>) -> Bool:
  match ts fs rs:
    case Nil{} Nil{} Nil{}: True{}
    case t <> ts f <> fs r <> rs: Bool.and(rust_matches(t, f, r, True{}), fields_ok(ts, fs, rs))
    case _ _ _: False{}
def row_ok(r: Member, c: CtorDecl, applied: Bool) -> Bool:
  match r c:
    case Member{_, ps, +ts, t} CtorDecl{+d, +fields, _}:
      Bool.and(String.eq(t, d), Bool.and(same_length(ps, ts), Bool.pick(Bool, applied, fields_ok(ts, fields, rg_fields(d)), same_length(fields, []))))
def rows_match(rs: List<&2, Member>, cs: List<&2, CtorDecl>, +applied: Bool) -> Bool:
  match rs cs:
    case Nil{} Nil{}: True{}
    case r <> q c <> d: Bool.and(row_ok(r, c, applied), rows_match(q, d, applied))
    case _ _: False{}
def named_as(rs: List<&2, Member>, n: String) -> Bool:
  match rs:
    case Con{Member{m, _, _, _}, Nil{}}: String.eq(m, n)
    case _: False{}
def never_as(rs: List<&2, Member>, n: String) -> Bool:
  match rs:
    case Con{Member{m, Con{p, Nil{}}, Con{ty, Nil{}}, _}, Nil{}}:
      Bool.and(String.eq(m, n), Bool.and(String.eq(p, "never"), String.eq(ty, "Infallible")))
    case _: False{}
def shape_ok(s: Shape, rs: List<&2, Member>, n: String) -> Bool:
  match s:
    case Enum{}: True{}
    case Struct{}: named_as(rs, n)
    case Never{}: never_as(rs, n)
def takes_fields(s: Shape) -> Bool:
  match s:
    case Never{}: False{}
    case _: True{}
def type_ok(d: Maybe<&2, DataDecl>, rs: List<&2, Member>, applied: Bool) -> Bool:
  match d:
    case Some{DataDecl{_, cs}}: rows_match(rs, cs, applied)
    case None{}: False{}
def params_ok(ps: List<&2, Member>, ret: String, sig: List<&2, String>, rs: List<&2, Rg>) -> Bool:
  match ps sig rs:
    case Nil{} Con{ty, Nil{}} Con{r, Nil{}}: rust_matches(ret, ty, r, False{})
    case Member{_, _, Con{t, Nil{}}, _} <> p ty <> q r <> rest:
      Bool.and(rust_matches(t, ty, r, False{}), params_ok(p, ret, q, rest))
    case _ _ _: False{}
def fits_sig(m: Maybe<&2, List<&2, String>>, ps: List<&2, Member>, ret: String, +name: String) -> Bool:
  match m:
    case Some{sig}: params_ok(ps, ret, sig, List.append(&2, Rg, rg_needs(name), [rg_gives(name)]))
    case None{}: False{}
def guard_is(g: Maybe<&2, String>, target: String, guards: List<&2, String>) -> Bool:
  match g:
    case None{}: True{}
    case Some{+f}: Bool.and(String.eq(owner(f), target), str_in(f, guards))
def kitem_ok(k: KItem, +sf: SpecFile, +guards: List<&2, String>, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  match k:
    case KType{_, +s, +n, +rs, _}: Bool.and(shape_ok(s, rs, n), type_ok(find_data_go(file_datas(sf), n), rs, takes_fields(s)))
    case KFn{_, _, rust, ps, ret, guard, +target, _}:
      Bool.and(rust_ok(rust, target, rnames, fnames), Bool.and(fits_sig(def_sig(sf, target), ps, ret, target), guard_is(guard, target, guards)))
    case _: True{}
def items_ok(ks: List<&2, KItem>, +sf: SpecFile, +guards: List<&2, String>, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  match ks:
    case Nil{}: True{}
    case k <> r: Bool.and(kitem_ok(k, sf, guards, rnames, fnames), items_ok(r, sf, guards, rnames, fnames))
# The functions that others can call, each with its name in Rust, and the guards that their contracts name.
def functions(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{True{}, _, _, _, _, _, target, _} <> r: target <> functions(r)
    case _ <> r: functions(r)
def required(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{_, _, _, _, _, Some{g}, _, _} <> r: g <> required(r)
    case _ <> r: required(r)
def kernel_ok(+ks: List<&2, KItem>, +sf: SpecFile) -> Bool:
  +fns = functions(ks)
  Bool.and(Bool.and(no_dups(fns), items_closed(ks)),
    items_ok(ks, sf, guards_of(file_defs(sf), all_def_names(file_defs(sf)), fns), rust_names(ks), fns))

def kernel_0() -> List<&2, KItem>:
  [
    KLine{"use core::marker::Model;"},
    KLine{""},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "EnvLane", [Member{"LaneSub", [], [], "LaneSub"}, Member{"LaneGeminiKey", [], [], "LaneGeminiKey"}, Member{"LaneAgentPlatform", [], [], "LaneAgentPlatform"}, Member{"LaneOauth", [], [], "LaneOauth"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "EnvVarClass", [Member{"VarAllowlisted", [], [], "VarAllowlisted"}, Member{"VarCaCert", [], [], "VarCaCert"}, Member{"VarGeminiKey", [], [], "VarGeminiKey"}, Member{"VarGcpPlatform", [], [], "VarGcpPlatform"}, Member{"VarForbidden", [], [], "VarForbidden"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ValState", [Member{"ValAbsent", [], [], "ValAbsent"}, Member{"ValEmpty", [], [], "ValEmpty"}, Member{"ValNonEmpty", [], [], "ValNonEmpty"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "EnvKeep", [Member{"DropVar", [], [], "DropVar"}, Member{"KeepVar", [], [], "KeepVar"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "HostOs", [Member{"OsLinux", [], [], "OsLinux"}, Member{"OsDarwin", [], [], "OsDarwin"}, Member{"OsWin32", [], [], "OsWin32"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "RuntimeDirAction", [Member{"KeepRuntimeDir", [], [], "KeepRuntimeDir"}, Member{"UseRunUserUid", [], [], "UseRunUserUid"}, Member{"LeaveRuntimeDirUnset", [], [], "LeaveRuntimeDirUnset"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "DbusAction", [Member{"KeepDbus", [], [], "KeepDbus"}, Member{"UseRunUserBus", [], [], "UseRunUserBus"}, Member{"LeaveDbusUnset", [], [], "LeaveDbusUnset"}], False{}},
    KFn{True{}, [], "filter_env_var", [Member{"lane", [], ["EnvLane"], ""}, Member{"cls", [], ["EnvVarClass"], ""}, Member{"val", [], ["ValState"], ""}], "EnvKeep", None{}, "filter_env_var", ["    match lane {", "        EnvLane::LaneGeminiKey => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        b2r_local0 => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGcpPlatform => EnvKeep::DropVar,", "            },", "        EnvLane::LaneAgentPlatform => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => EnvKeep::DropVar,", "                EnvVarClass::VarGcpPlatform => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        b2r_local1 => EnvKeep::DropVar,", "                    },", "            },", "        b2r_local2 => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => EnvKeep::DropVar,", "                EnvVarClass::VarGcpPlatform => EnvKeep::DropVar,", "            },", "    }"]},
    KFn{True{}, [], "resolve_linux_runtime_dir", [Member{"os", [], ["HostOs"], ""}, Member{"current", [], ["ValState"], ""}, Member{"has_uid", [], ["bool"], ""}, Member{"run_user_exists", [], ["bool"], ""}], "RuntimeDirAction", None{}, "resolve_linux_runtime_dir", ["    match os {", "        HostOs::OsLinux => match current {", "                ValState::ValNonEmpty => RuntimeDirAction::KeepRuntimeDir,", "                ValState::ValAbsent => match has_uid {", "                        true => match run_user_exists {", "                                true => RuntimeDirAction::UseRunUserUid,", "                                b2r_local3 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                            },", "                        b2r_local4 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                    },", "                ValState::ValEmpty => match has_uid {", "                        true => match run_user_exists {", "                                true => RuntimeDirAction::UseRunUserUid,", "                                b2r_local5 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                            },", "                        b2r_local6 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                    },", "            },", "        HostOs::OsDarwin => RuntimeDirAction::LeaveRuntimeDirUnset,", "        HostOs::OsWin32 => RuntimeDirAction::LeaveRuntimeDirUnset,", "    }"]},
    KFn{True{}, [], "resolve_linux_dbus", [Member{"os", [], ["HostOs"], ""}, Member{"current", [], ["ValState"], ""}, Member{"has_uid", [], ["bool"], ""}, Member{"bus_exists", [], ["bool"], ""}], "DbusAction", None{}, "resolve_linux_dbus", ["    match os {", "        HostOs::OsLinux => match current {", "                ValState::ValNonEmpty => DbusAction::KeepDbus,", "                ValState::ValAbsent => match has_uid {", "                        true => match bus_exists {", "                                true => DbusAction::UseRunUserBus,", "                                b2r_local7 => DbusAction::LeaveDbusUnset,", "                            },", "                        b2r_local8 => DbusAction::LeaveDbusUnset,", "                    },", "                ValState::ValEmpty => match has_uid {", "                        true => match bus_exists {", "                                true => DbusAction::UseRunUserBus,", "                                b2r_local9 => DbusAction::LeaveDbusUnset,", "                            },", "                        b2r_local10 => DbusAction::LeaveDbusUnset,", "                    },", "            },", "        HostOs::OsDarwin => DbusAction::LeaveDbusUnset,", "        HostOs::OsWin32 => DbusAction::LeaveDbusUnset,", "    }"]},
    KFn{True{}, [], "missing_one", [Member{"present", [], ["bool"], ""}], "u64", None{}, "missing_one", ["    match present {", "        true => 0u64,", "        false => 1u64,", "    }"]},
    KFn{True{}, [], "loopback_append_count", [Member{"has_localhost", [], ["bool"], ""}, Member{"has_ipv4", [], ["bool"], ""}, Member{"has_ipv6", [], ["bool"], ""}], "u64", Some{"loopback_append_count_fits"}, "loopback_append_count", ["    missing_one(has_localhost) + (missing_one(has_ipv4) + missing_one(has_ipv6))"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum EnvLane {", "    LaneSub,", "    LaneGeminiKey,", "    LaneAgentPlatform,", "    LaneOauth,", "}", "", "impl Model for EnvLane {", "    ghost Value = { specs.EnvLane };", "    ghost LaneSub = { specs.LaneSub };", "    ghost LaneGeminiKey = { specs.LaneGeminiKey };", "    ghost LaneAgentPlatform = { specs.LaneAgentPlatform };", "    ghost LaneOauth = { specs.LaneOauth };", "}", "", "#[derive(Clone, Copy)]", "pub enum EnvVarClass {", "    VarAllowlisted,", "    VarCaCert,", "    VarGeminiKey,", "    VarGcpPlatform,", "    VarForbidden,", "}", "", "impl Model for EnvVarClass {", "    ghost Value = { specs.EnvVarClass };", "    ghost VarAllowlisted = { specs.VarAllowlisted };", "    ghost VarCaCert = { specs.VarCaCert };", "    ghost VarGeminiKey = { specs.VarGeminiKey };", "    ghost VarGcpPlatform = { specs.VarGcpPlatform };", "    ghost VarForbidden = { specs.VarForbidden };", "}", "", "#[derive(Clone, Copy)]", "pub enum ValState {", "    ValAbsent,", "    ValEmpty,", "    ValNonEmpty,", "}", "", "impl Model for ValState {", "    ghost Value = { specs.ValState };", "    ghost ValAbsent = { specs.ValAbsent };", "    ghost ValEmpty = { specs.ValEmpty };", "    ghost ValNonEmpty = { specs.ValNonEmpty };", "}", "", "#[derive(Clone, Copy)]", "pub enum EnvKeep {", "    DropVar,", "    KeepVar,", "}", "", "impl Model for EnvKeep {", "    ghost Value = { specs.EnvKeep };", "    ghost DropVar = { specs.DropVar };", "    ghost KeepVar = { specs.KeepVar };", "}", "", "#[derive(Clone, Copy)]", "pub enum HostOs {", "    OsLinux,", "    OsDarwin,", "    OsWin32,", "}", "", "impl Model for HostOs {", "    ghost Value = { specs.HostOs };", "    ghost OsLinux = { specs.OsLinux };", "    ghost OsDarwin = { specs.OsDarwin };", "    ghost OsWin32 = { specs.OsWin32 };", "}", "", "#[derive(Clone, Copy)]", "pub enum RuntimeDirAction {", "    KeepRuntimeDir,", "    UseRunUserUid,", "    LeaveRuntimeDirUnset,", "}", "", "impl Model for RuntimeDirAction {", "    ghost Value = { specs.RuntimeDirAction };", "    ghost KeepRuntimeDir = { specs.KeepRuntimeDir };", "    ghost UseRunUserUid = { specs.UseRunUserUid };", "    ghost LeaveRuntimeDirUnset = { specs.LeaveRuntimeDirUnset };", "}", "", "#[derive(Clone, Copy)]", "pub enum DbusAction {", "    KeepDbus,", "    UseRunUserBus,", "    LeaveDbusUnset,", "}", "", "impl Model for DbusAction {", "    ghost Value = { specs.DbusAction };", "    ghost KeepDbus = { specs.KeepDbus };", "    ghost UseRunUserBus = { specs.UseRunUserBus };", "    ghost LeaveDbusUnset = { specs.LeaveDbusUnset };", "}", "", "#[total]", "pub fn filter_env_var(lane: EnvLane, cls: EnvVarClass, val: ValState) -> EnvKeep", "    ensures def_eq { result ≡ specs.filter_env_var (lane) (cls) (val) }", "{", "    match lane {", "        EnvLane::LaneGeminiKey => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        b2r_local0 => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGcpPlatform => EnvKeep::DropVar,", "            },", "        EnvLane::LaneAgentPlatform => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => EnvKeep::DropVar,", "                EnvVarClass::VarGcpPlatform => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        b2r_local1 => EnvKeep::DropVar,", "                    },", "            },", "        b2r_local2 => match cls {", "                EnvVarClass::VarForbidden => EnvKeep::DropVar,", "                EnvVarClass::VarAllowlisted => match val {", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::KeepVar,", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                    },", "                EnvVarClass::VarCaCert => match val {", "                        ValState::ValNonEmpty => EnvKeep::KeepVar,", "                        ValState::ValAbsent => EnvKeep::DropVar,", "                        ValState::ValEmpty => EnvKeep::DropVar,", "                    },", "                EnvVarClass::VarGeminiKey => EnvKeep::DropVar,", "                EnvVarClass::VarGcpPlatform => EnvKeep::DropVar,", "            },", "    }", "}", "", "#[total]", "pub fn resolve_linux_runtime_dir(os: HostOs, current: ValState, has_uid: bool, run_user_exists: bool) -> RuntimeDirAction", "    ensures def_eq { result ≡ specs.resolve_linux_runtime_dir (os) (current) (has_uid) (run_user_exists) }", "{", "    match os {", "        HostOs::OsLinux => match current {", "                ValState::ValNonEmpty => RuntimeDirAction::KeepRuntimeDir,", "                ValState::ValAbsent => match has_uid {", "                        true => match run_user_exists {", "                                true => RuntimeDirAction::UseRunUserUid,", "                                b2r_local3 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                            },", "                        b2r_local4 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                    },", "                ValState::ValEmpty => match has_uid {", "                        true => match run_user_exists {", "                                true => RuntimeDirAction::UseRunUserUid,", "                                b2r_local5 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                            },", "                        b2r_local6 => RuntimeDirAction::LeaveRuntimeDirUnset,", "                    },", "            },", "        HostOs::OsDarwin => RuntimeDirAction::LeaveRuntimeDirUnset,", "        HostOs::OsWin32 => RuntimeDirAction::LeaveRuntimeDirUnset,", "    }", "}", "", "#[total]", "pub fn resolve_linux_dbus(os: HostOs, current: ValState, has_uid: bool, bus_exists: bool) -> DbusAction", "    ensures def_eq { result ≡ specs.resolve_linux_dbus (os) (current) (has_uid) (bus_exists) }", "{", "    match os {", "        HostOs::OsLinux => match current {", "                ValState::ValNonEmpty => DbusAction::KeepDbus,", "                ValState::ValAbsent => match has_uid {", "                        true => match bus_exists {", "                                true => DbusAction::UseRunUserBus,", "                                b2r_local7 => DbusAction::LeaveDbusUnset,", "                            },", "                        b2r_local8 => DbusAction::LeaveDbusUnset,", "                    },", "                ValState::ValEmpty => match has_uid {", "                        true => match bus_exists {", "                                true => DbusAction::UseRunUserBus,", "                                b2r_local9 => DbusAction::LeaveDbusUnset,", "                            },", "                        b2r_local10 => DbusAction::LeaveDbusUnset,", "                    },", "            },", "        HostOs::OsDarwin => DbusAction::LeaveDbusUnset,", "        HostOs::OsWin32 => DbusAction::LeaveDbusUnset,", "    }", "}", "", "#[total]", "pub fn missing_one(present: bool) -> u64", "    ensures def_eq { result ≡ specs.missing_one (present) }", "{", "    match present {", "        true => 0u64,", "        false => 1u64,", "    }", "}", "", "#[total]", "pub fn loopback_append_count(has_localhost: bool, has_ipv4: bool, has_ipv6: bool) -> u64", "    requires fits { specs.loopback_append_count_fits (has_localhost) (has_ipv4) (has_ipv6) ≡ true }", "    ensures def_eq { result ≡ specs.loopback_append_count (has_localhost) (has_ipv4) (has_ipv6) }", "{", "    missing_one(has_localhost) + (missing_one(has_ipv4) + missing_one(has_ipv6))", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  kernel_0()

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["filter_env_var", "resolve_linux_runtime_dir", "resolve_linux_dbus", "missing_one", "loopback_append_count"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
