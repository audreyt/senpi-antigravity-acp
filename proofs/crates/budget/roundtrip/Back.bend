import Base
import ./Original.bend as K
import ./Laws.bend as L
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
type M_PairNatNat is Data:
  M_TupleNatNat{f0: Nat, f1: Nat}

def enc_PairNatNat(x: Pair(Nat, Nat)) -> M_PairNatNat:
  match x:
    case Tuple{a0, a1}:
      M_TupleNatNat{a0, a1}

def dec_PairNatNat(x: M_PairNatNat) -> Pair(Nat, Nat):
  match x:
    case M_TupleNatNat{a0, a1}:
      Tuple{a0, a1}

type Ty is Data:
  Big{}
  Num{}
  Boo{}
  T_NatList{}
  T_PassId{}
  T_SchemaKwClass{}
  T_SuffixPlan{}
  T_ImgKeepPlan{}
  T_ClipPlan{}
  T_ToolExposure{}
  T_PairNatNat{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_NatList{}: K.NatList
    case T_PassId{}: K.PassId
    case T_SchemaKwClass{}: K.SchemaKwClass
    case T_SuffixPlan{}: K.SuffixPlan
    case T_ImgKeepPlan{}: K.ImgKeepPlan
    case T_ClipPlan{}: K.ClipPlan
    case T_ToolExposure{}: K.ToolExposure
    case T_PairNatNat{}: M_PairNatNat

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_NatList{}: K.NatList
    case T_PassId{}: K.PassId
    case T_SchemaKwClass{}: K.SchemaKwClass
    case T_SuffixPlan{}: K.SuffixPlan
    case T_ImgKeepPlan{}: K.ImgKeepPlan
    case T_ClipPlan{}: K.ClipPlan
    case T_ToolExposure{}: K.ToolExposure
    case T_PairNatNat{}: Pair(Nat, Nat)

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_NatList{}: "NatList"
    case T_PassId{}: "PassId"
    case T_SchemaKwClass{}: "SchemaKwClass"
    case T_SuffixPlan{}: "SuffixPlan"
    case T_ImgKeepPlan{}: "ImgKeepPlan"
    case T_ClipPlan{}: "ClipPlan"
    case T_ToolExposure{}: "ToolExposure"
    case T_PairNatNat{}: "PairNatNat"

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

def size_NatList(x: K.NatList) -> Nat:
  match x:
    case K.NatNil{}: 1n
    case K.NatCons{f0, f1}: Nat.add(1n, size_NatList(f1))

def app_el(-A: Data, -B: Type, x: A, f: A -> B) -> B:
  f(x)

def fits_nat_list_len_fits(+a0: K.NatList) -> Bool:
  match a0:
    case K.NatNil{}:
      True{}
    case K.NatCons{+b2r_local0, +b2r_local1}:
      Bool.and(fits_nat_list_len_fits(b2r_local1), B.fits_u64(Nat.add(K.nat_list_len(b2r_local1), 1n)))

def fits_suffix_fit_cons_fits(+a0: K.SuffixPlan, +a1: Nat) -> Bool:
  match a0 a1:
    case K.MkSuffixPlan{+b2r_local7, +b2r_local8, +b2r_local9} +head:
      Bool.and(B.fits_u64(Nat.add(b2r_local7, 1n)), B.fits_u64(Nat.add(head, b2r_local8)))

def fits_plan_suffix_fit_fits(+a0: K.NatList, +a1: Nat) -> Bool:
  match a0 a1:
    case K.NatNil{} +budget:
      True{}
    case K.NatCons{+b2r_local10, +b2r_local11} +budget:
      Bool.pick(Bool, Nat.is_le(b2r_local10, budget), Bool.and(fits_plan_suffix_fit_fits(b2r_local11, Nat.sub(budget, b2r_local10)), fits_suffix_fit_cons_fits(K.plan_suffix_fit(b2r_local11, Nat.sub(budget, b2r_local10)), b2r_local10)), Bool.and(fits_nat_list_len_fits(b2r_local11), B.fits_u64(Nat.add(K.nat_list_len(b2r_local11), 1n))))

def fits_image_keep_cons_fits(+a0: K.ImgKeepPlan, +a1: Nat) -> Bool:
  match a0 a1:
    case K.MkImgKeepPlan{+b2r_local12, +b2r_local13, +b2r_local14} +head:
      Bool.and(B.fits_u64(Nat.add(b2r_local12, 1n)), B.fits_u64(Nat.add(head, b2r_local13)))

def fits_plan_image_keep_fits(+a0: K.NatList, +a1: Nat, +a2: Nat) -> Bool:
  match a0 a1 a2:
    case K.NatNil{} +max_count +max_bytes:
      True{}
    case K.NatCons{+b2r_local15, +b2r_local16} Zero{} +max_bytes:
      Bool.and(fits_nat_list_len_fits(b2r_local16), B.fits_u64(Nat.add(K.nat_list_len(b2r_local16), 1n)))
    case K.NatCons{+b2r_local15, +b2r_local16} Succ{+b2r_local17} +max_bytes:
      Bool.pick(Bool, Nat.is_le(b2r_local15, max_bytes), Bool.and(fits_plan_image_keep_fits(b2r_local16, b2r_local17, Nat.sub(max_bytes, b2r_local15)), fits_image_keep_cons_fits(K.plan_image_keep(b2r_local16, b2r_local17, Nat.sub(max_bytes, b2r_local15)), b2r_local15)), Bool.and(fits_nat_list_len_fits(b2r_local16), B.fits_u64(Nat.add(K.nat_list_len(b2r_local16), 1n))))

def fits_clip_plan_len_fits(+a0: K.ClipPlan, +a1: Nat) -> Bool:
  match a0 a1:
    case K.ClipUnchanged{} +text_len:
      True{}
    case K.ClipSlices{+b2r_local21, +b2r_local22, +b2r_local23} +text_len:
      Bool.and(B.fits_u64(Nat.add(b2r_local21, b2r_local22)), B.fits_u64(Nat.add(Nat.add(b2r_local21, b2r_local22), b2r_local23)))

def fits_suffix_total_count_fits(+a0: K.SuffixPlan) -> Bool:
  match a0:
    case K.MkSuffixPlan{+b2r_local121, +b2r_local122, +b2r_local123}:
      B.fits_u64(Nat.add(b2r_local121, b2r_local123))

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

def c_NatNil(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_NatList{}, K.NatNil{}}
    case _: Bad{}

def c_NatCons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{T_NatList{}, +a1}, Nil{}}}: Ok{T_NatList{}, K.NatCons{a0, a1}}
    case _: Bad{}

def c_Pass1(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PassId{}, K.Pass1{}}
    case _: Bad{}

def c_Pass2(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PassId{}, K.Pass2{}}
    case _: Bad{}

def c_Pass3(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PassId{}, K.Pass3{}}
    case _: Bad{}

def c_KwStructural(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwStructural{}}
    case _: Bad{}

def c_KwSchemaMap(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwSchemaMap{}}
    case _: Bad{}

def c_KwLiteral(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwLiteral{}}
    case _: Bad{}

def c_KwConstraint(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwConstraint{}}
    case _: Bad{}

def c_KwAnnotation(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwAnnotation{}}
    case _: Bad{}

def c_KwOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SchemaKwClass{}, K.KwOther{}}
    case _: Bad{}

def c_MkSuffixPlan(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_SuffixPlan{}, K.MkSuffixPlan{a0, a1, a2}}
    case _: Bad{}

def c_MkImgKeepPlan(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{a0, a1, a2}}
    case _: Bad{}

def c_ClipUnchanged(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ClipPlan{}, K.ClipUnchanged{}}
    case _: Bad{}

def c_ClipSlices(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ClipPlan{}, K.ClipSlices{a0, a1, a2}}
    case _: Bad{}

def c_ExpDirect(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolExposure{}, K.ExpDirect{}}
    case _: Bad{}

def c_ExpSearch(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolExposure{}, K.ExpSearch{}}
    case _: Bad{}

def c_ExpHidden(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolExposure{}, K.ExpHidden{}}
    case _: Bad{}

def c_TupleNatNat(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_PairNatNat{}, M_TupleNatNat{a0, a1}}
    case _: Bad{}

def s_b2r_size_NatList(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Nil{}}: Ok{Num{}, size_NatList(a0)}
    case _: Bad{}

def g_nat_list_len_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Nil{}}: Ok{Boo{}, fits_nat_list_len_fits(a0)}
    case _: Bad{}

def g_suffix_fit_cons_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SuffixPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, fits_suffix_fit_cons_fits(a0, a1)}
    case _: Bad{}

def g_plan_suffix_fit_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, fits_plan_suffix_fit_fits(a0, a1)}
    case _: Bad{}

def g_image_keep_cons_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ImgKeepPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, fits_image_keep_cons_fits(a0, a1)}
    case _: Bad{}

def g_plan_image_keep_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{Boo{}, fits_plan_image_keep_fits(a0, a1, a2)}
    case _: Bad{}

def g_clip_plan_len_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ClipPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, fits_clip_plan_len_fits(a0, a1)}
    case _: Bad{}

def g_suffix_total_count_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SuffixPlan{}, +a0}, Nil{}}: Ok{Boo{}, fits_suffix_total_count_fits(a0)}
    case _: Bad{}

def f_nat_list_len(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Nil{}}: Ok{Num{}, K.nat_list_len(a0)}
    case _: Bad{}

def f_pass_rank(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PassId{}, +a0}, Nil{}}: Ok{Num{}, K.pass_rank(a0)}
    case _: Bad{}

def f_select_compaction_pass(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_PassId{}, K.select_compaction_pass(a0, a1, a2)}
    case _: Bad{}

def f_can_collapse_const_union(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{Boo{}, K.can_collapse_const_union(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_can_narrow_root_branch(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{Boo{}, K.can_narrow_root_branch(a0, a1, a2)}
    case _: Bad{}

def f_should_preserve_verbatim(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SchemaKwClass{}, +a0}, Nil{}}: Ok{Boo{}, K.should_preserve_verbatim(a0)}
    case _: Bad{}

def f_compute_history_budget(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{Num{}, K.compute_history_budget(a0, a1, a2)}
    case _: Bad{}

def f_suffix_fit_cons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SuffixPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_SuffixPlan{}, K.suffix_fit_cons(a0, a1)}
    case _: Bad{}

def f_plan_suffix_fit(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_SuffixPlan{}, K.plan_suffix_fit(a0, a1)}
    case _: Bad{}

def f_image_keep_cons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ImgKeepPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_ImgKeepPlan{}, K.image_keep_cons(a0, a1)}
    case _: Bad{}

def f_plan_image_keep(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_NatList{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ImgKeepPlan{}, K.plan_image_keep(a0, a1, a2)}
    case _: Bad{}

def f_plan_tool_ref_count(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{Num{}, K.plan_tool_ref_count(a0, a1, a2)}
    case _: Bad{}

def f_Nat_div_go(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PairNatNat{}, +a0}, Nil{}}: Ok{Num{}, Nat.div.go(dec_PairNatNat(a0))}
    case _: Bad{}

def f_Nat_div(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Num{}, Nat.div(a0, a1)}
    case _: Bad{}

def f_plan_clip(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ClipPlan{}, K.plan_clip(a0, a1, a2)}
    case _: Bad{}

def f_clip_plan_len(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ClipPlan{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Num{}, K.clip_plan_len(a0, a1)}
    case _: Bad{}

def f_is_bridge_discoverable(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ToolExposure{}, +a0}, Nil{}}: Ok{Boo{}, K.is_bridge_discoverable(a0)}
    case _: Bad{}

def f_cap_siblings(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Num{}, K.cap_siblings(a0, a1)}
    case _: Bad{}

def f_suffix_kept_cost(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SuffixPlan{}, +a0}, Nil{}}: Ok{Num{}, L.suffix_kept_cost(a0)}
    case _: Bad{}

def f_suffix_total_count(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SuffixPlan{}, +a0}, Nil{}}: Ok{Num{}, L.suffix_total_count(a0)}
    case _: Bad{}

def f_img_kept_count(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ImgKeepPlan{}, +a0}, Nil{}}: Ok{Num{}, L.img_kept_count(a0)}
    case _: Bad{}

def f_img_kept_bytes(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ImgKeepPlan{}, +a0}, Nil{}}: Ok{Num{}, L.img_kept_bytes(a0)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_NatList{}, x}, Con{Ok{T_NatList{}, y}, Nil{}}}}: Ok{T_NatList{}, Bool.pick(K.NatList, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PassId{}, x}, Con{Ok{T_PassId{}, y}, Nil{}}}}: Ok{T_PassId{}, Bool.pick(K.PassId, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_SchemaKwClass{}, x}, Con{Ok{T_SchemaKwClass{}, y}, Nil{}}}}: Ok{T_SchemaKwClass{}, Bool.pick(K.SchemaKwClass, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_SuffixPlan{}, x}, Con{Ok{T_SuffixPlan{}, y}, Nil{}}}}: Ok{T_SuffixPlan{}, Bool.pick(K.SuffixPlan, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ImgKeepPlan{}, x}, Con{Ok{T_ImgKeepPlan{}, y}, Nil{}}}}: Ok{T_ImgKeepPlan{}, Bool.pick(K.ImgKeepPlan, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ClipPlan{}, x}, Con{Ok{T_ClipPlan{}, y}, Nil{}}}}: Ok{T_ClipPlan{}, Bool.pick(K.ClipPlan, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ToolExposure{}, x}, Con{Ok{T_ToolExposure{}, y}, Nil{}}}}: Ok{T_ToolExposure{}, Bool.pick(K.ToolExposure, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PairNatNat{}, x}, Con{Ok{T_PairNatNat{}, y}, Nil{}}}}: Ok{T_PairNatNat{}, Bool.pick(M_PairNatNat, c, x, y)}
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
  lazy_val(String.eq(s, "lipUnchanged"), _ => c_ClipUnchanged(xs), _ => lazy_val(String.eq(s, "lipSlices"), _ => c_ClipSlices(xs), _ => Bad{}))

def name_t_n_3(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "xpDirect"), _ => c_ExpDirect(xs), _ => lazy_val(String.eq(s, "xpSearch"), _ => c_ExpSearch(xs), _ => lazy_val(String.eq(s, "xpHidden"), _ => c_ExpHidden(xs), _ => Bad{})))

def name_t_n_8(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "tructural"), _ => c_KwStructural(xs), _ => lazy_val(String.eq(s, "chemaMap"), _ => c_KwSchemaMap(xs), _ => Bad{}))

def name_t_go_7(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 76), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "nnotation"), _ => c_KwAnnotation(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "onstraint"), _ => c_KwConstraint(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 76), _ => lazy_val(String.eq(r, "iteral"), _ => c_KwLiteral(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ther"), _ => c_KwOther(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => name_t_n_8(xs, r), _ => Bad{}))))

def name_t_n_6(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_7(xs, c, r)

def name_t_go_5(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 119), _ => name_t_n_6(xs, r), _ => Bad{})

def name_t_n_4(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_5(xs, c, r)

def name_t_n_9(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "kSuffixPlan"), _ => c_MkSuffixPlan(xs), _ => lazy_val(String.eq(s, "kImgKeepPlan"), _ => c_MkImgKeepPlan(xs), _ => Bad{}))

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "div_go"), _ => f_Nat_div_go(xs), _ => lazy_val(String.eq(s, "div"), _ => f_Nat_div(xs), _ => Bad{}))

def name_t_go_15(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "ons"), _ => c_NatCons(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 95), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "il"), _ => c_NatNil(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 95), _ => name_t_n_16(xs, r), _ => Bad{})))

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_15(xs, c, r)

def name_t_go_13(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_14(xs, r), _ => Bad{})

def name_t_n_12(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_13(xs, c, r)

def name_t_go_11(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_12(xs, r), _ => Bad{})

def name_t_n_10(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_11(xs, c, r)

def name_t_n_17(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ass1"), _ => c_Pass1(xs), _ => lazy_val(String.eq(s, "ass2"), _ => c_Pass2(xs), _ => lazy_val(String.eq(s, "ass3"), _ => c_Pass3(xs), _ => Bad{})))

def name_t_n_20(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "t_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "t_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "t_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_go_19(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 50), _ => lazy_val(String.eq(r, "r_size_NatList"), _ => s_b2r_size_NatList(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_20(xs, r), _ => Bad{}))

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_n_23(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "n_collapse_const_union"), _ => f_can_collapse_const_union(xs), _ => lazy_val(String.eq(s, "n_narrow_root_branch"), _ => f_can_narrow_root_branch(xs), _ => lazy_val(String.eq(s, "p_siblings"), _ => f_cap_siblings(xs), _ => Bad{})))

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ip_plan_len_fits"), _ => g_clip_plan_len_fits(xs), _ => lazy_val(String.eq(s, "ip_plan_len"), _ => f_clip_plan_len(xs), _ => Bad{}))

def name_t_n_25(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "mpute_history_budget"), _ => f_compute_history_budget(xs), _ => lazy_val(String.eq(s, "nd"), _ => p_cond(xs), _ => Bad{}))

def name_t_go_22(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_23(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_24(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => name_t_n_25(xs, r), _ => Bad{})))

def name_t_n_21(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_22(xs, c, r)

def name_t_n_30(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ge_keep_cons_fits"), _ => g_image_keep_cons_fits(xs), _ => lazy_val(String.eq(s, "ge_keep_cons"), _ => f_image_keep_cons(xs), _ => Bad{}))

def name_t_n_31(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "_kept_count"), _ => f_img_kept_count(xs), _ => lazy_val(String.eq(s, "_kept_bytes"), _ => f_img_kept_bytes(xs), _ => Bad{}))

def name_t_go_29(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 103), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_30(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 103), _ => name_t_n_31(xs, r), _ => Bad{}))

def name_t_n_28(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_29(xs, c, r)

def name_t_go_27(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_28(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "_bridge_discoverable"), _ => f_is_bridge_discoverable(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_27(xs, c, r)

def name_t_n_32(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{}))

def name_t_n_33(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{}))

def name_t_n_34(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "at_list_len_fits"), _ => g_nat_list_len_fits(xs), _ => lazy_val(String.eq(s, "at_list_len"), _ => f_nat_list_len(xs), _ => lazy_val(String.eq(s, "ot"), _ => p_not(xs), _ => Bad{})))

def name_t_n_45(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "mage_keep_fits"), _ => g_plan_image_keep_fits(xs), _ => lazy_val(String.eq(s, "mage_keep"), _ => f_plan_image_keep(xs), _ => Bad{}))

def name_t_n_46(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "uffix_fit_fits"), _ => g_plan_suffix_fit_fits(xs), _ => lazy_val(String.eq(s, "uffix_fit"), _ => f_plan_suffix_fit(xs), _ => Bad{}))

def name_t_go_44(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "lip"), _ => f_plan_clip(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_45(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_46(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "ool_ref_count"), _ => f_plan_tool_ref_count(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_43(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_44(xs, c, r)

def name_t_go_42(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_43(xs, r), _ => Bad{})

def name_t_n_41(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_42(xs, c, r)

def name_t_go_40(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_41(xs, r), _ => Bad{})

def name_t_n_39(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_40(xs, c, r)

def name_t_go_38(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_39(xs, r), _ => Bad{})

def name_t_n_37(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_38(xs, c, r)

def name_t_go_36(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 97), _ => lazy_val(String.eq(r, "ss_rank"), _ => f_pass_rank(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_37(xs, r), _ => Bad{}))

def name_t_n_35(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_36(xs, c, r)

def name_t_n_61(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "it_cons_fits"), _ => g_suffix_fit_cons_fits(xs), _ => lazy_val(String.eq(s, "it_cons"), _ => f_suffix_fit_cons(xs), _ => Bad{}))

def name_t_n_62(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "otal_count_fits"), _ => g_suffix_total_count_fits(xs), _ => lazy_val(String.eq(s, "otal_count"), _ => f_suffix_total_count(xs), _ => Bad{}))

def name_t_go_60(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 107), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_61(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 107), _ => lazy_val(String.eq(r, "ept_cost"), _ => f_suffix_kept_cost(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_62(xs, r), _ => Bad{})))

def name_t_n_59(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_60(xs, c, r)

def name_t_go_58(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_59(xs, r), _ => Bad{})

def name_t_n_57(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_58(xs, c, r)

def name_t_go_56(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 120), _ => name_t_n_57(xs, r), _ => Bad{})

def name_t_n_55(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_56(xs, c, r)

def name_t_go_54(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_55(xs, r), _ => Bad{})

def name_t_n_53(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_54(xs, c, r)

def name_t_go_52(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 102), _ => name_t_n_53(xs, r), _ => Bad{})

def name_t_n_51(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_52(xs, c, r)

def name_t_go_50(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, ""), _ => c_suc(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_51(xs, r), _ => Bad{}))

def name_t_n_49(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_50(xs, c, r)

def name_t_go_48(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "lect_compaction_pass"), _ => f_select_compaction_pass(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 117), _ => lazy_val(U32.is_eq(c, 104), _ => lazy_val(String.eq(r, "ould_preserve_verbatim"), _ => f_should_preserve_verbatim(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 117), _ => name_t_n_49(xs, r), _ => Bad{})))

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_48(xs, c, r)

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 75), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_eq(c, 67), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 69), _ => name_t_n_3(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 75), _ => name_t_n_4(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_9(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 78), _ => name_t_n_10(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 80), _ => name_t_n_17(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_eq(c, 84), _ => lazy_val(String.eq(r, "upleNatNat"), _ => c_TupleNatNat(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_18(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => name_t_n_21(xs, r), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "qb"), _ => p_eqb(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => lazy_val(String.eq(r, "alse"), _ => c_false(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_26(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_32(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_33(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_eq(c, 110), _ => name_t_n_34(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_35(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_47(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "rue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_NatList{}, K.NatNil{}}: Some{Open{"NatNil", []}}
    case Ok{T_NatList{}, K.NatCons{a0, a1}}: Some{Open{"NatCons", [Ok{Num{}, a0}, Ok{T_NatList{}, a1}]}}
    case Ok{T_PassId{}, K.Pass1{}}: Some{Open{"Pass1", []}}
    case Ok{T_PassId{}, K.Pass2{}}: Some{Open{"Pass2", []}}
    case Ok{T_PassId{}, K.Pass3{}}: Some{Open{"Pass3", []}}
    case Ok{T_SchemaKwClass{}, K.KwStructural{}}: Some{Open{"KwStructural", []}}
    case Ok{T_SchemaKwClass{}, K.KwSchemaMap{}}: Some{Open{"KwSchemaMap", []}}
    case Ok{T_SchemaKwClass{}, K.KwLiteral{}}: Some{Open{"KwLiteral", []}}
    case Ok{T_SchemaKwClass{}, K.KwConstraint{}}: Some{Open{"KwConstraint", []}}
    case Ok{T_SchemaKwClass{}, K.KwAnnotation{}}: Some{Open{"KwAnnotation", []}}
    case Ok{T_SchemaKwClass{}, K.KwOther{}}: Some{Open{"KwOther", []}}
    case Ok{T_SuffixPlan{}, K.MkSuffixPlan{a0, a1, a2}}: Some{Open{"MkSuffixPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}}
    case Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{a0, a1, a2}}: Some{Open{"MkImgKeepPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}}
    case Ok{T_ClipPlan{}, K.ClipUnchanged{}}: Some{Open{"ClipUnchanged", []}}
    case Ok{T_ClipPlan{}, K.ClipSlices{a0, a1, a2}}: Some{Open{"ClipSlices", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}}
    case Ok{T_ToolExposure{}, K.ExpDirect{}}: Some{Open{"ExpDirect", []}}
    case Ok{T_ToolExposure{}, K.ExpSearch{}}: Some{Open{"ExpSearch", []}}
    case Ok{T_ToolExposure{}, K.ExpHidden{}}: Some{Open{"ExpHidden", []}}
    case Ok{T_PairNatNat{}, M_TupleNatNat{a0, a1}}: Some{Open{"TupleNatNat", [Ok{Num{}, a0}, Ok{Num{}, a1}]}}
    case _: None{}

def is_constructor_n_2(+s: String) -> Bool:
  lazy_bool(String.eq(s, "lipUnchanged"), _ => True{}, _ => lazy_bool(String.eq(s, "lipSlices"), _ => True{}, _ => False{}))

def is_constructor_n_3(+s: String) -> Bool:
  lazy_bool(String.eq(s, "xpDirect"), _ => True{}, _ => lazy_bool(String.eq(s, "xpSearch"), _ => True{}, _ => lazy_bool(String.eq(s, "xpHidden"), _ => True{}, _ => False{})))

def is_constructor_n_8(+s: String) -> Bool:
  lazy_bool(String.eq(s, "tructural"), _ => True{}, _ => lazy_bool(String.eq(s, "chemaMap"), _ => True{}, _ => False{}))

def is_constructor_go_7(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 76), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "nnotation"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "onstraint"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 76), _ => lazy_bool(String.eq(r, "iteral"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ther"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => is_constructor_n_8(r), _ => False{}))))

def is_constructor_n_6(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_7(c, r)

def is_constructor_go_5(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 119), _ => is_constructor_n_6(r), _ => False{})

def is_constructor_n_4(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_5(c, r)

def is_constructor_n_9(+s: String) -> Bool:
  lazy_bool(String.eq(s, "kSuffixPlan"), _ => True{}, _ => lazy_bool(String.eq(s, "kImgKeepPlan"), _ => True{}, _ => False{}))

def is_constructor_n_10(+s: String) -> Bool:
  lazy_bool(String.eq(s, "atNil"), _ => True{}, _ => lazy_bool(String.eq(s, "atCons"), _ => True{}, _ => False{}))

def is_constructor_n_11(+s: String) -> Bool:
  lazy_bool(String.eq(s, "ass1"), _ => True{}, _ => lazy_bool(String.eq(s, "ass2"), _ => True{}, _ => lazy_bool(String.eq(s, "ass3"), _ => True{}, _ => False{})))

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_lt(c, 75), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 67), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => is_constructor_n_3(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_eq(c, 75), _ => is_constructor_n_4(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_9(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 78), _ => is_constructor_n_10(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 80), _ => is_constructor_n_11(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_eq(c, 84), _ => lazy_bool(String.eq(r, "upleNatNat"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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



def reify_PairNatNat(x: Pair(Nat, Nat)) -> Sigma<&2, &1, M_PairNatNat, m => {dec_PairNatNat(m) == x : Pair(Nat, Nat)}>:
  match x:
    case Tuple{+a0, +a1}:
      Tuple{M_TupleNatNat{a0, a1}, {==}}

law enc_dec_PairNatNat:
  for +m: M_PairNatNat
  {m == enc_PairNatNat(dec_PairNatNat(m)) : M_PairNatNat}
def enc_dec_PairNatNat(m):
  match m:
    case M_TupleNatNat{+a0, +a1}:
      {==}

law dec_enc_PairNatNat:
  for x: Pair(Nat, Nat)
  {dec_PairNatNat(enc_PairNatNat(x)) == x : Pair(Nat, Nat)}
def dec_enc_PairNatNat(x):
  use_reify(Pair(Nat, Nat), M_PairNatNat, dec_PairNatNat, y => {dec_PairNatNat(enc_PairNatNat(y)) == y : Pair(Nat, Nat)}, x, reify_PairNatNat(x), m => (%enc_dec_PairNatNat(m) : {dec_PairNatNat(_) == dec_PairNatNat(m) : Pair(Nat, Nat)}; {==}))

law back_nat_list_len_1:
  {K.nat_list_len(K.NatNil{}) == 0n : Nat}
def back_nat_list_len_1():
  {==}

law back_nat_list_len_2:
  for v0: Nat
  for v1: K.NatList
  {K.nat_list_len(K.NatCons{v0, v1}) == (1n+K.nat_list_len(v1)) : Nat}
def back_nat_list_len_2(v0, v1):
  {==}

law back_pass_rank_1:
  {K.pass_rank(K.Pass1{}) == 1n : Nat}
def back_pass_rank_1():
  {==}

law back_pass_rank_2:
  {K.pass_rank(K.Pass2{}) == 2n : Nat}
def back_pass_rank_2():
  {==}

law back_pass_rank_3:
  {K.pass_rank(K.Pass3{}) == 3n : Nat}
def back_pass_rank_3():
  {==}

law back_select_compaction_pass_1:
  for pass1_size: Nat
  for pass2_size: Nat
  for max_size: Nat
  {K.select_compaction_pass(pass1_size, pass2_size, max_size) == Bool.pick(K.PassId, Nat.is_le(pass1_size, max_size), K.Pass1{}, Bool.pick(K.PassId, Nat.is_le(pass2_size, max_size), K.Pass2{}, K.Pass3{})) : K.PassId}
def back_select_compaction_pass_1(pass1_size, pass2_size, max_size):
  {==}

law back_can_collapse_const_union_1:
  for branch_count: Nat
  for all_const: Bool
  for has_duplicates: Bool
  for has_existing_enum: Bool
  for has_dual_union: Bool
  {K.can_collapse_const_union(branch_count, all_const, has_duplicates, has_existing_enum, has_dual_union) == Bool.and(Nat.is_le(2n, branch_count), Bool.and(all_const, Bool.and(Bool.not(has_duplicates), Bool.and(Bool.not(has_existing_enum), Bool.not(has_dual_union))))) : Bool}
def back_can_collapse_const_union_1(branch_count, all_const, has_duplicates, has_existing_enum, has_dual_union):
  {==}

law back_can_narrow_root_branch_1:
  for additional_props_is_true: Bool
  for has_recursive_uneval_props: Bool
  for has_id_keyword: Bool
  {K.can_narrow_root_branch(additional_props_is_true, has_recursive_uneval_props, has_id_keyword) == Bool.and(additional_props_is_true, Bool.and(Bool.not(has_recursive_uneval_props), Bool.not(has_id_keyword))) : Bool}
def back_can_narrow_root_branch_1(additional_props_is_true, has_recursive_uneval_props, has_id_keyword):
  {==}

law back_should_preserve_verbatim_1:
  {K.should_preserve_verbatim(K.KwLiteral{}) == True{} : Bool}
def back_should_preserve_verbatim_1():
  {==}

law back_should_preserve_verbatim_2:
  {K.should_preserve_verbatim(K.KwStructural{}) == False{} : Bool}
def back_should_preserve_verbatim_2():
  {==}

law back_should_preserve_verbatim_3:
  {K.should_preserve_verbatim(K.KwSchemaMap{}) == False{} : Bool}
def back_should_preserve_verbatim_3():
  {==}

law back_should_preserve_verbatim_4:
  {K.should_preserve_verbatim(K.KwConstraint{}) == False{} : Bool}
def back_should_preserve_verbatim_4():
  {==}

law back_should_preserve_verbatim_5:
  {K.should_preserve_verbatim(K.KwAnnotation{}) == False{} : Bool}
def back_should_preserve_verbatim_5():
  {==}

law back_should_preserve_verbatim_6:
  {K.should_preserve_verbatim(K.KwOther{}) == False{} : Bool}
def back_should_preserve_verbatim_6():
  {==}

law back_compute_history_budget_1:
  for total_cap: Nat
  for reserved_overhead: Nat
  for floor_cap: Nat
  {K.compute_history_budget(total_cap, reserved_overhead, floor_cap) == Nat.min(total_cap, Bool.pick(Nat, Nat.is_lt(Nat.sub(total_cap, reserved_overhead), floor_cap), floor_cap, Nat.sub(total_cap, reserved_overhead))) : Nat}
def back_compute_history_budget_1(total_cap, reserved_overhead, floor_cap):
  {==}

law back_suffix_fit_cons_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  for head: Nat
  {K.suffix_fit_cons(K.MkSuffixPlan{v0, v1, v2}, head) == K.MkSuffixPlan{(1n+v0), Nat.add(head, v1), v2} : K.SuffixPlan}
def back_suffix_fit_cons_1(v0, v1, v2, head):
  {==}

law back_plan_suffix_fit_1:
  for budget: Nat
  {K.plan_suffix_fit(K.NatNil{}, budget) == K.MkSuffixPlan{0n, 0n, 0n} : K.SuffixPlan}
def back_plan_suffix_fit_1(budget):
  {==}

law back_plan_suffix_fit_2:
  for v0: Nat
  for v1: K.NatList
  for budget: Nat
  {K.plan_suffix_fit(K.NatCons{v0, v1}, budget) == Bool.pick(K.SuffixPlan, Nat.is_le(v0, budget), K.suffix_fit_cons(K.plan_suffix_fit(v1, Nat.sub(budget, v0)), v0), K.MkSuffixPlan{0n, 0n, (1n+K.nat_list_len(v1))}) : K.SuffixPlan}
def back_plan_suffix_fit_2(v0, v1, budget):
  {==}

law back_image_keep_cons_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  for head: Nat
  {K.image_keep_cons(K.MkImgKeepPlan{v0, v1, v2}, head) == K.MkImgKeepPlan{(1n+v0), Nat.add(head, v1), v2} : K.ImgKeepPlan}
def back_image_keep_cons_1(v0, v1, v2, head):
  {==}

law back_plan_image_keep_1:
  for max_count: Nat
  for max_bytes: Nat
  {K.plan_image_keep(K.NatNil{}, max_count, max_bytes) == K.MkImgKeepPlan{0n, 0n, 0n} : K.ImgKeepPlan}
def back_plan_image_keep_1(max_count, max_bytes):
  {==}

law back_plan_image_keep_2:
  for v0: Nat
  for v1: K.NatList
  for max_bytes: Nat
  {K.plan_image_keep(K.NatCons{v0, v1}, 0n, max_bytes) == K.MkImgKeepPlan{0n, 0n, (1n+K.nat_list_len(v1))} : K.ImgKeepPlan}
def back_plan_image_keep_2(v0, v1, max_bytes):
  {==}

law back_plan_image_keep_3:
  for v0: Nat
  for v1: K.NatList
  for v2: Nat
  for max_bytes: Nat
  {K.plan_image_keep(K.NatCons{v0, v1}, (1n+v2), max_bytes) == Bool.pick(K.ImgKeepPlan, Nat.is_le(v0, max_bytes), K.image_keep_cons(K.plan_image_keep(v1, v2, Nat.sub(max_bytes, v0)), v0), K.MkImgKeepPlan{0n, 0n, (1n+K.nat_list_len(v1))}) : K.ImgKeepPlan}
def back_plan_image_keep_3(v0, v1, v2, max_bytes):
  {==}

law back_plan_tool_ref_count_1:
  for item_count: Nat
  for max_total: Nat
  for footer_reserve: Nat
  {K.plan_tool_ref_count(item_count, max_total, footer_reserve) == Nat.min(item_count, Nat.sub(max_total, footer_reserve)) : Nat}
def back_plan_tool_ref_count_1(item_count, max_total, footer_reserve):
  {==}

law back_Nat_div_go_1:
  for v0: Nat
  for v1: Nat
  {Nat.div.go(Tuple{v0, v1}) == v0 : Nat}
def back_Nat_div_go_1(v0, v1):
  {==}

law back_Nat_div_1:
  for a: Nat
  for b: Nat
  {Nat.div(a, b) == Nat.div.go(Nat.divmod(a, b)) : Nat}
def back_Nat_div_1(a, b):
  {==}

law back_plan_clip_1:
  for text_len: Nat
  for max_len: Nat
  for marker_len: Nat
  {K.plan_clip(text_len, max_len, marker_len) == Bool.pick(K.ClipPlan, Nat.is_le(text_len, max_len), K.ClipUnchanged{}, Bool.pick(K.ClipPlan, Nat.is_le(max_len, marker_len), K.ClipSlices{0n, 0n, max_len}, K.ClipSlices{Nat.sub(Nat.sub(max_len, marker_len), Nat.div(Nat.sub(max_len, marker_len), 2n)), Nat.div(Nat.sub(max_len, marker_len), 2n), marker_len})) : K.ClipPlan}
def back_plan_clip_1(text_len, max_len, marker_len):
  {==}

law back_clip_plan_len_1:
  for text_len: Nat
  {K.clip_plan_len(K.ClipUnchanged{}, text_len) == text_len : Nat}
def back_clip_plan_len_1(text_len):
  {==}

law back_clip_plan_len_2:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  for text_len: Nat
  {K.clip_plan_len(K.ClipSlices{v0, v1, v2}, text_len) == Nat.add(Nat.add(v0, v1), v2) : Nat}
def back_clip_plan_len_2(v0, v1, v2, text_len):
  {==}

law back_is_bridge_discoverable_1:
  {K.is_bridge_discoverable(K.ExpDirect{}) == True{} : Bool}
def back_is_bridge_discoverable_1():
  {==}

law back_is_bridge_discoverable_2:
  {K.is_bridge_discoverable(K.ExpSearch{}) == True{} : Bool}
def back_is_bridge_discoverable_2():
  {==}

law back_is_bridge_discoverable_3:
  {K.is_bridge_discoverable(K.ExpHidden{}) == False{} : Bool}
def back_is_bridge_discoverable_3():
  {==}

law back_cap_siblings_1:
  for count: Nat
  for cap: Nat
  {K.cap_siblings(count, cap) == Nat.min(count, cap) : Nat}
def back_cap_siblings_1(count, cap):
  {==}

law back_suffix_kept_cost_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  {L.suffix_kept_cost(K.MkSuffixPlan{v0, v1, v2}) == v1 : Nat}
def back_suffix_kept_cost_1(v0, v1, v2):
  {==}

law back_suffix_total_count_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  {L.suffix_total_count(K.MkSuffixPlan{v0, v1, v2}) == Nat.add(v0, v2) : Nat}
def back_suffix_total_count_1(v0, v1, v2):
  {==}

law back_img_kept_count_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  {L.img_kept_count(K.MkImgKeepPlan{v0, v1, v2}) == v0 : Nat}
def back_img_kept_count_1(v0, v1, v2):
  {==}

law back_img_kept_bytes_1:
  for v0: Nat
  for v1: Nat
  for v2: Nat
  {L.img_kept_bytes(K.MkImgKeepPlan{v0, v1, v2}) == v1 : Nat}
def back_img_kept_bytes_1(v0, v1, v2):
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_b2r_size_NatList() -> List<&2, Eq>:
  [Eq{Ap{Nm{"b2r_size_NatList"}, Nm{"NatNil"}}, Nu{"1"}}, Eq{Ap{Nm{"b2r_size_NatList"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"_"}}, Nm{"child1"}}}}, Op{"+", Nu{"1"}, Pa{Ap{Nm{"b2r_size_NatList"}, Nm{"child1"}}}}}]

def d_nat_list_len() -> List<&2, Eq>:
  [Eq{Ap{Nm{"nat_list_len"}, Nm{"NatNil"}}, Nu{"0"}}, Eq{Ap{Nm{"nat_list_len"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local0"}}, Nm{"b2r_local1"}}}}, Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local1"}}}}}, Pa{Nu{"1"}}}}}]

def d_nat_list_len_fits() -> List<&2, Eq>:
  [Eq{Ap{Nm{"nat_list_len_fits"}, Nm{"NatNil"}}, Nm{"true"}}, Eq{Ap{Nm{"nat_list_len_fits"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local0"}}, Nm{"b2r_local1"}}}}, Pa{Op{"&&", Pa{Pa{Ap{Nm{"nat_list_len_fits"}, Pa{Nm{"b2r_local1"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local1"}}}}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}]

def d_pass_rank() -> List<&2, Eq>:
  [Eq{Ap{Nm{"pass_rank"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"Pass1", [], Nu{"1"}, Ar{"Pass2", [], Nu{"2"}, Ar{"Pass3", [], Nu{"3"}, No{}}}}}}}]

def d_select_compaction_pass() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"pass1_size"}}, Nm{"pass2_size"}}, Nm{"max_size"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"pass1_size"}}}, Pa{Nm{"max_size"}}}}}}, Pa{Nm{"Pass1"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"pass2_size"}}}, Pa{Nm{"max_size"}}}}}}, Pa{Nm{"Pass2"}}}, Pa{Nm{"Pass3"}}}}}}}}]

def d_can_collapse_const_union() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"can_collapse_const_union"}, Nm{"branch_count"}}, Nm{"all_const"}}, Nm{"has_duplicates"}}, Nm{"has_existing_enum"}}, Nm{"has_dual_union"}}, Pa{Le{"b2r_local2", None{}, Pa{Ap{Ap{Nm{"leb"}, Pa{Nu{"2"}}}, Pa{Nm{"branch_count"}}}}, Pa{Le{"b2r_local3", None{}, Pa{Op{"&&", Pa{Nm{"all_const"}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"has_duplicates"}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"has_existing_enum"}}}}}, Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"has_dual_union"}}}}}}}}}}}}}, Pa{Op{"&&", Pa{Nm{"b2r_local2"}}, Pa{Nm{"b2r_local3"}}}}}}}}}]

def d_can_narrow_root_branch() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"can_narrow_root_branch"}, Nm{"additional_props_is_true"}}, Nm{"has_recursive_uneval_props"}}, Nm{"has_id_keyword"}}, Pa{Op{"&&", Pa{Nm{"additional_props_is_true"}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"has_recursive_uneval_props"}}}}}, Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"has_id_keyword"}}}}}}}}}}}]

def d_should_preserve_verbatim() -> List<&2, Eq>:
  [Eq{Ap{Nm{"should_preserve_verbatim"}, Nm{"kw"}}, Pa{El{Pa{Nm{"kw"}}, Ar{"KwLiteral", [], Nm{"true"}, Ar{"KwStructural", [], Nm{"false"}, Ar{"KwSchemaMap", [], Nm{"false"}, Ar{"KwConstraint", [], Nm{"false"}, Ar{"KwAnnotation", [], Nm{"false"}, Ar{"KwOther", [], Nm{"false"}, No{}}}}}}}}}}]

def d_compute_history_budget() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"compute_history_budget"}, Nm{"total_cap"}}, Nm{"reserved_overhead"}}, Nm{"floor_cap"}}, Pa{Le{"b2r_local5", Some{"ℕ"}, Pa{Op{"-", Pa{Nm{"total_cap"}}, Pa{Nm{"reserved_overhead"}}}}, Pa{Le{"b2r_local6", None{}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Nm{"b2r_local5"}}}, Pa{Nm{"floor_cap"}}}}}}, Pa{Nm{"floor_cap"}}}, Pa{Nm{"b2r_local5"}}}}, Pa{Ap{Ap{Nm{"min"}, Pa{Nm{"total_cap"}}}, Pa{Nm{"b2r_local6"}}}}}}}}}]

def d_suffix_fit_cons() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"suffix_fit_cons"}, Nm{"rest"}}, Nm{"head"}}, Pa{El{Pa{Nm{"rest"}}, Ar{"MkSuffixPlan", ["b2r_local7", "b2r_local8", "b2r_local9"], Pa{Ap{Ap{Ap{Nm{"MkSuffixPlan"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local7"}}, Pa{Nu{"1"}}}}}}, Pa{Pa{Op{"+", Pa{Nm{"head"}}, Pa{Nm{"b2r_local8"}}}}}}, Pa{Nm{"b2r_local9"}}}}, No{}}}}}]

def d_suffix_fit_cons_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"suffix_fit_cons_fits"}, Nm{"rest"}}, Nm{"head"}}, Pa{El{Pa{Nm{"rest"}}, Ar{"MkSuffixPlan", ["b2r_local7", "b2r_local8", "b2r_local9"], Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local7"}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"head"}}, Pa{Nm{"b2r_local8"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}, No{}}}}}]

def d_plan_suffix_fit() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"plan_suffix_fit"}, Nm{"NatNil"}}, Nm{"budget"}}, Pa{Ap{Ap{Ap{Nm{"MkSuffixPlan"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}}}, Eq{Ap{Ap{Nm{"plan_suffix_fit"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local10"}}, Nm{"b2r_local11"}}}}, Nm{"budget"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"b2r_local10"}}}, Pa{Nm{"budget"}}}}}}, Pa{Pa{Ap{Ap{Nm{"suffix_fit_cons"}, Pa{Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Pa{Nm{"b2r_local11"}}}, Pa{Pa{Op{"-", Pa{Nm{"budget"}}, Pa{Nm{"b2r_local10"}}}}}}}}}, Pa{Nm{"b2r_local10"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"MkSuffixPlan"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local11"}}}}}, Pa{Nu{"1"}}}}}}}}}}}]

def d_plan_suffix_fit_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"plan_suffix_fit_fits"}, Nm{"NatNil"}}, Nm{"budget"}}, Nm{"true"}}, Eq{Ap{Ap{Nm{"plan_suffix_fit_fits"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local10"}}, Nm{"b2r_local11"}}}}, Nm{"budget"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"b2r_local10"}}}, Pa{Nm{"budget"}}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"plan_suffix_fit_fits"}, Pa{Nm{"b2r_local11"}}}, Pa{Pa{Op{"-", Pa{Nm{"budget"}}, Pa{Nm{"b2r_local10"}}}}}}}}, Pa{Pa{Ap{Ap{Nm{"suffix_fit_cons_fits"}, Pa{Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Pa{Nm{"b2r_local11"}}}, Pa{Pa{Op{"-", Pa{Nm{"budget"}}, Pa{Nm{"b2r_local10"}}}}}}}}}, Pa{Nm{"b2r_local10"}}}}}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Nm{"nat_list_len_fits"}, Pa{Nm{"b2r_local11"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local11"}}}}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}}}}]

def d_image_keep_cons() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"image_keep_cons"}, Nm{"rest"}}, Nm{"head"}}, Pa{El{Pa{Nm{"rest"}}, Ar{"MkImgKeepPlan", ["b2r_local12", "b2r_local13", "b2r_local14"], Pa{Ap{Ap{Ap{Nm{"MkImgKeepPlan"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local12"}}, Pa{Nu{"1"}}}}}}, Pa{Pa{Op{"+", Pa{Nm{"head"}}, Pa{Nm{"b2r_local13"}}}}}}, Pa{Nm{"b2r_local14"}}}}, No{}}}}}]

def d_image_keep_cons_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"image_keep_cons_fits"}, Nm{"rest"}}, Nm{"head"}}, Pa{El{Pa{Nm{"rest"}}, Ar{"MkImgKeepPlan", ["b2r_local12", "b2r_local13", "b2r_local14"], Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local12"}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"head"}}, Pa{Nm{"b2r_local13"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}, No{}}}}}]

def d_plan_image_keep() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"plan_image_keep"}, Nm{"NatNil"}}, Nm{"max_count"}}, Nm{"max_bytes"}}, Pa{Ap{Ap{Ap{Nm{"MkImgKeepPlan"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}}}, Eq{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local15"}}, Nm{"b2r_local16"}}}}, Nm{"zero"}}, Nm{"max_bytes"}}, Pa{Ap{Ap{Ap{Nm{"MkImgKeepPlan"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Nu{"1"}}}}}}}}, Eq{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local15"}}, Nm{"b2r_local16"}}}}, Pa{Ap{Nm{"suc"}, Nm{"b2r_local17"}}}}, Nm{"max_bytes"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"b2r_local15"}}}, Pa{Nm{"max_bytes"}}}}}}, Pa{Pa{Ap{Ap{Nm{"image_keep_cons"}, Pa{Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Nm{"b2r_local16"}}}, Pa{Nm{"b2r_local17"}}}, Pa{Pa{Op{"-", Pa{Nm{"max_bytes"}}, Pa{Nm{"b2r_local15"}}}}}}}}}, Pa{Nm{"b2r_local15"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"MkImgKeepPlan"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Nu{"1"}}}}}}}}}}}]

def d_plan_image_keep_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"plan_image_keep_fits"}, Nm{"NatNil"}}, Nm{"max_count"}}, Nm{"max_bytes"}}, Nm{"true"}}, Eq{Ap{Ap{Ap{Nm{"plan_image_keep_fits"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local15"}}, Nm{"b2r_local16"}}}}, Nm{"zero"}}, Nm{"max_bytes"}}, Pa{Op{"&&", Pa{Pa{Ap{Nm{"nat_list_len_fits"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}, Eq{Ap{Ap{Ap{Nm{"plan_image_keep_fits"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"b2r_local15"}}, Nm{"b2r_local16"}}}}, Pa{Ap{Nm{"suc"}, Nm{"b2r_local17"}}}}, Nm{"max_bytes"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"b2r_local15"}}}, Pa{Nm{"max_bytes"}}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Ap{Ap{Nm{"plan_image_keep_fits"}, Pa{Nm{"b2r_local16"}}}, Pa{Nm{"b2r_local17"}}}, Pa{Pa{Op{"-", Pa{Nm{"max_bytes"}}, Pa{Nm{"b2r_local15"}}}}}}}}, Pa{Pa{Ap{Ap{Nm{"image_keep_cons_fits"}, Pa{Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Nm{"b2r_local16"}}}, Pa{Nm{"b2r_local17"}}}, Pa{Pa{Op{"-", Pa{Nm{"max_bytes"}}, Pa{Nm{"b2r_local15"}}}}}}}}}, Pa{Nm{"b2r_local15"}}}}}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Nm{"nat_list_len_fits"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"nat_list_len"}, Pa{Nm{"b2r_local16"}}}}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}}}}]

def d_plan_tool_ref_count() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"plan_tool_ref_count"}, Nm{"item_count"}}, Nm{"max_total"}}, Nm{"footer_reserve"}}, Pa{Ap{Ap{Nm{"min"}, Pa{Nm{"item_count"}}}, Pa{Pa{Op{"-", Pa{Nm{"max_total"}}, Pa{Nm{"footer_reserve"}}}}}}}}]

def d_Nat_div_go() -> List<&2, Eq>:
  [Eq{Ap{Nm{"Nat_div_go"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"TupleNatNat", ["b2r_local130", "b2r_local131"], Nm{"b2r_local130"}, No{}}}}}]

def d_Nat_div() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"Nat_div"}, Nm{"a"}}, Nm{"b"}}, Pa{Ap{Nm{"Nat_div_go"}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b"}}}, Pa{Nu{"0"}}}}}}, Pa{Pa{Ap{Ap{Nm{"TupleNatNat"}, Pa{Nu{"0"}}}, Pa{Nm{"a"}}}}}}, Pa{Pa{Ap{Ap{Nm{"TupleNatNat"}, Pa{Pa{Op{"/", Pa{Nm{"a"}}, Pa{Nm{"b"}}}}}}, Pa{Pa{Op{"%", Pa{Nm{"a"}}, Pa{Nm{"b"}}}}}}}}}}}}}}]

def d_plan_clip() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"plan_clip"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"marker_len"}}, Pa{Le{"b2r_local18", Some{"ℕ"}, Pa{Op{"-", Pa{Nm{"max_len"}}, Pa{Nm{"marker_len"}}}}, Pa{Le{"b2r_local19", None{}, Pa{Ap{Ap{Nm{"Nat_div"}, Pa{Nm{"b2r_local18"}}}, Pa{Nu{"2"}}}}, Pa{Le{"b2r_local20", Some{"ℕ"}, Pa{Op{"-", Pa{Nm{"b2r_local18"}}, Pa{Nm{"b2r_local19"}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"text_len"}}}, Pa{Nm{"max_len"}}}}}}, Pa{Nm{"ClipUnchanged"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"max_len"}}}, Pa{Nm{"marker_len"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"ClipSlices"}, Pa{Nu{"0"}}}, Pa{Nu{"0"}}}, Pa{Nm{"max_len"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"ClipSlices"}, Pa{Nm{"b2r_local20"}}}, Pa{Nm{"b2r_local19"}}}, Pa{Nm{"marker_len"}}}}}}}}}}}}}}}}}]

def d_clip_plan_len() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"clip_plan_len"}, Nm{"plan"}}, Nm{"text_len"}}, Pa{El{Pa{Nm{"plan"}}, Ar{"ClipUnchanged", [], Nm{"text_len"}, Ar{"ClipSlices", ["b2r_local21", "b2r_local22", "b2r_local23"], Pa{Op{"+", Pa{Pa{Op{"+", Pa{Nm{"b2r_local21"}}, Pa{Nm{"b2r_local22"}}}}}, Pa{Nm{"b2r_local23"}}}}, No{}}}}}}]

def d_clip_plan_len_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"clip_plan_len_fits"}, Nm{"plan"}}, Nm{"text_len"}}, Pa{El{Pa{Nm{"plan"}}, Ar{"ClipUnchanged", [], Nm{"true"}, Ar{"ClipSlices", ["b2r_local21", "b2r_local22", "b2r_local23"], Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local21"}}, Pa{Nm{"b2r_local22"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Op{"+", Pa{Nm{"b2r_local21"}}, Pa{Nm{"b2r_local22"}}}}}, Pa{Nm{"b2r_local23"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}, No{}}}}}}]

def d_is_bridge_discoverable() -> List<&2, Eq>:
  [Eq{Ap{Nm{"is_bridge_discoverable"}, Nm{"exp"}}, Pa{El{Pa{Nm{"exp"}}, Ar{"ExpDirect", [], Nm{"true"}, Ar{"ExpSearch", [], Nm{"true"}, Ar{"ExpHidden", [], Nm{"false"}, No{}}}}}}}]

def d_cap_siblings() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"cap_siblings"}, Nm{"count"}}, Nm{"cap"}}, Pa{Ap{Ap{Nm{"min"}, Pa{Nm{"count"}}}, Pa{Nm{"cap"}}}}}]

def d_suffix_kept_cost() -> List<&2, Eq>:
  [Eq{Ap{Nm{"suffix_kept_cost"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"MkSuffixPlan", ["b2r_local118", "b2r_local119", "b2r_local120"], Nm{"b2r_local119"}, No{}}}}}]

def d_suffix_total_count() -> List<&2, Eq>:
  [Eq{Ap{Nm{"suffix_total_count"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"MkSuffixPlan", ["b2r_local121", "b2r_local122", "b2r_local123"], Pa{Op{"+", Pa{Nm{"b2r_local121"}}, Pa{Nm{"b2r_local123"}}}}, No{}}}}}]

def d_suffix_total_count_fits() -> List<&2, Eq>:
  [Eq{Ap{Nm{"suffix_total_count_fits"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"MkSuffixPlan", ["b2r_local121", "b2r_local122", "b2r_local123"], Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"b2r_local121"}}, Pa{Nm{"b2r_local123"}}}}}}, Pa{Nu{"18446744073709551616"}}}}, No{}}}}}]

def d_img_kept_count() -> List<&2, Eq>:
  [Eq{Ap{Nm{"img_kept_count"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"MkImgKeepPlan", ["b2r_local124", "b2r_local125", "b2r_local126"], Nm{"b2r_local124"}, No{}}}}}]

def d_img_kept_bytes() -> List<&2, Eq>:
  [Eq{Ap{Nm{"img_kept_bytes"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"MkImgKeepPlan", ["b2r_local127", "b2r_local128", "b2r_local129"], Nm{"b2r_local128"}, No{}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}, ImpFrom{"Prim.Native.Nat", ["◌-◌"]}, ImpFrom{"RattleGenerated.Prelude", ["◌/◌", "◌%◌"]}, ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"NatList", [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}]}},
    IData{DataDecl{"PassId", [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}]}},
    IData{DataDecl{"SchemaKwClass", [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}]}},
    IData{DataDecl{"SuffixPlan", [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}]}},
    IData{DataDecl{"ImgKeepPlan", [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}]}},
    IData{DataDecl{"ClipPlan", [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}]}},
    IData{DataDecl{"ToolExposure", [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}]}},
    IData{DataDecl{"PairNatNat", [CtorDecl{"TupleNatNat", ["ℕ", "ℕ"], "PairNatNat"}]}},
    IDef{DefDecl{KAbbrev{}, "b2r_size_NatList", ["NatList", "ℕ"], d_b2r_size_NatList()}},
    IDef{DefDecl{KAbbrev{}, "nat_list_len", ["NatList", "ℕ"], d_nat_list_len()}},
    IDef{DefDecl{KAbbrev{}, "nat_list_len_fits", ["NatList", "Bool"], d_nat_list_len_fits()}},
    IDef{DefDecl{KUnfoldable{}, "pass_rank", ["PassId", "ℕ"], d_pass_rank()}},
    IDef{DefDecl{KUnfoldable{}, "select_compaction_pass", ["ℕ", "ℕ", "ℕ", "PassId"], d_select_compaction_pass()}},
    IDef{DefDecl{KUnfoldable{}, "can_collapse_const_union", ["ℕ", "Bool", "Bool", "Bool", "Bool", "Bool"], d_can_collapse_const_union()}},
    IDef{DefDecl{KUnfoldable{}, "can_narrow_root_branch", ["Bool", "Bool", "Bool", "Bool"], d_can_narrow_root_branch()}},
    IDef{DefDecl{KUnfoldable{}, "should_preserve_verbatim", ["SchemaKwClass", "Bool"], d_should_preserve_verbatim()}},
    IDef{DefDecl{KUnfoldable{}, "compute_history_budget", ["ℕ", "ℕ", "ℕ", "ℕ"], d_compute_history_budget()}},
    IDef{DefDecl{KUnfoldable{}, "suffix_fit_cons", ["SuffixPlan", "ℕ", "SuffixPlan"], d_suffix_fit_cons()}},
    IDef{DefDecl{KAbbrev{}, "suffix_fit_cons_fits", ["SuffixPlan", "ℕ", "Bool"], d_suffix_fit_cons_fits()}},
    IDef{DefDecl{KAbbrev{}, "plan_suffix_fit", ["NatList", "ℕ", "SuffixPlan"], d_plan_suffix_fit()}},
    IDef{DefDecl{KAbbrev{}, "plan_suffix_fit_fits", ["NatList", "ℕ", "Bool"], d_plan_suffix_fit_fits()}},
    IDef{DefDecl{KUnfoldable{}, "image_keep_cons", ["ImgKeepPlan", "ℕ", "ImgKeepPlan"], d_image_keep_cons()}},
    IDef{DefDecl{KAbbrev{}, "image_keep_cons_fits", ["ImgKeepPlan", "ℕ", "Bool"], d_image_keep_cons_fits()}},
    IDef{DefDecl{KAbbrev{}, "plan_image_keep", ["NatList", "ℕ", "ℕ", "ImgKeepPlan"], d_plan_image_keep()}},
    IDef{DefDecl{KAbbrev{}, "plan_image_keep_fits", ["NatList", "ℕ", "ℕ", "Bool"], d_plan_image_keep_fits()}},
    IDef{DefDecl{KUnfoldable{}, "plan_tool_ref_count", ["ℕ", "ℕ", "ℕ", "ℕ"], d_plan_tool_ref_count()}},
    IDef{DefDecl{KUnfoldable{}, "Nat_div_go", ["PairNatNat", "ℕ"], d_Nat_div_go()}},
    IDef{DefDecl{KUnfoldable{}, "Nat_div", ["ℕ", "ℕ", "ℕ"], d_Nat_div()}},
    IDef{DefDecl{KUnfoldable{}, "plan_clip", ["ℕ", "ℕ", "ℕ", "ClipPlan"], d_plan_clip()}},
    IDef{DefDecl{KUnfoldable{}, "clip_plan_len", ["ClipPlan", "ℕ", "ℕ"], d_clip_plan_len()}},
    IDef{DefDecl{KAbbrev{}, "clip_plan_len_fits", ["ClipPlan", "ℕ", "Bool"], d_clip_plan_len_fits()}},
    IDef{DefDecl{KUnfoldable{}, "is_bridge_discoverable", ["ToolExposure", "Bool"], d_is_bridge_discoverable()}},
    IDef{DefDecl{KUnfoldable{}, "cap_siblings", ["ℕ", "ℕ", "ℕ"], d_cap_siblings()}},
    IDef{DefDecl{KUnfoldable{}, "suffix_kept_cost", ["SuffixPlan", "ℕ"], d_suffix_kept_cost()}},
    IDef{DefDecl{KUnfoldable{}, "suffix_total_count", ["SuffixPlan", "ℕ"], d_suffix_total_count()}},
    IDef{DefDecl{KAbbrev{}, "suffix_total_count_fits", ["SuffixPlan", "Bool"], d_suffix_total_count_fits()}},
    IDef{DefDecl{KUnfoldable{}, "img_kept_count", ["ImgKeepPlan", "ℕ"], d_img_kept_count()}},
    IDef{DefDecl{KUnfoldable{}, "img_kept_bytes", ["ImgKeepPlan", "ℕ"], d_img_kept_bytes()}}
  ]
}

def file_text() -> {show_file(spec()) == [
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌",
    "from Rattle.core.specs.Traits.Cmp use text_eq",
    "from Prim.Native.Nat use ◌-◌",
    "from RattleGenerated.Prelude use ◌/◌, ◌%◌",
    "from Prim.Native.Nat use zero, suc",
    "",
    "abbrev pub str_eq : List ℕ → List ℕ → Bool",
    "str_eq a b = text_eq a b",
    "",
    "abbrev pub str_is_empty : List ℕ → Bool",
    "str_is_empty [] = true",
    "str_is_empty (_ ∷ _) = false",
    "",
    "pub data NatList : Type 0 where",
    "  NatNil : NatList",
    "  NatCons : ℕ → NatList → NatList",
    "",
    "pub data PassId : Type 0 where",
    "  Pass1 : PassId",
    "  Pass2 : PassId",
    "  Pass3 : PassId",
    "",
    "pub data SchemaKwClass : Type 0 where",
    "  KwStructural : SchemaKwClass",
    "  KwSchemaMap : SchemaKwClass",
    "  KwLiteral : SchemaKwClass",
    "  KwConstraint : SchemaKwClass",
    "  KwAnnotation : SchemaKwClass",
    "  KwOther : SchemaKwClass",
    "",
    "pub data SuffixPlan : Type 0 where",
    "  MkSuffixPlan : ℕ → ℕ → ℕ → SuffixPlan",
    "",
    "pub data ImgKeepPlan : Type 0 where",
    "  MkImgKeepPlan : ℕ → ℕ → ℕ → ImgKeepPlan",
    "",
    "pub data ClipPlan : Type 0 where",
    "  ClipUnchanged : ClipPlan",
    "  ClipSlices : ℕ → ℕ → ℕ → ClipPlan",
    "",
    "pub data ToolExposure : Type 0 where",
    "  ExpDirect : ToolExposure",
    "  ExpSearch : ToolExposure",
    "  ExpHidden : ToolExposure",
    "",
    "pub data PairNatNat : Type 0 where",
    "  TupleNatNat : ℕ → ℕ → PairNatNat",
    "",
    "abbrev pub b2r_size_NatList : NatList → ℕ",
    "b2r_size_NatList NatNil = 1",
    "b2r_size_NatList (NatCons _ child1) = 1 + (b2r_size_NatList child1)",
    "",
    "abbrev pub nat_list_len : NatList → ℕ",
    "nat_list_len NatNil = 0",
    "nat_list_len (NatCons b2r_local0 b2r_local1) = (((nat_list_len (b2r_local1))) + (1))",
    "",
    "abbrev pub nat_list_len_fits : NatList → Bool",
    "nat_list_len_fits NatNil = true",
    "nat_list_len_fits (NatCons b2r_local0 b2r_local1) = (((nat_list_len_fits (b2r_local1))) && ((ltb ((((nat_list_len (b2r_local1))) + (1))) (18446744073709551616))))",
    "",
    "unfoldable pub pass_rank : PassId → ℕ",
    "pass_rank p = (elim (p) [ Pass1 ↦ 1 | Pass2 ↦ 2 | Pass3 ↦ 3 ])",
    "",
    "unfoldable pub select_compaction_pass : ℕ → ℕ → ℕ → PassId",
    "select_compaction_pass pass1_size pass2_size max_size = (cond ((leb (pass1_size) (max_size))) (Pass1) ((cond ((leb (pass2_size) (max_size))) (Pass2) (Pass3))))",
    "",
    "unfoldable pub can_collapse_const_union : ℕ → Bool → Bool → Bool → Bool → Bool",
    "can_collapse_const_union branch_count all_const has_duplicates has_existing_enum has_dual_union = (let b2r_local2 = (leb (2) (branch_count)) in (let b2r_local3 = ((all_const) && ((((not (has_duplicates))) && ((((not (has_existing_enum))) && ((not (has_dual_union)))))))) in ((b2r_local2) && (b2r_local3))))",
    "",
    "unfoldable pub can_narrow_root_branch : Bool → Bool → Bool → Bool",
    "can_narrow_root_branch additional_props_is_true has_recursive_uneval_props has_id_keyword = ((additional_props_is_true) && ((((not (has_recursive_uneval_props))) && ((not (has_id_keyword))))))",
    "",
    "unfoldable pub should_preserve_verbatim : SchemaKwClass → Bool",
    "should_preserve_verbatim kw = (elim (kw) [ KwLiteral ↦ true | KwStructural ↦ false | KwSchemaMap ↦ false | KwConstraint ↦ false | KwAnnotation ↦ false | KwOther ↦ false ])",
    "",
    "unfoldable pub compute_history_budget : ℕ → ℕ → ℕ → ℕ",
    "compute_history_budget total_cap reserved_overhead floor_cap = (let b2r_local5 : ℕ = ((total_cap) - (reserved_overhead)) in (let b2r_local6 = (cond ((ltb (b2r_local5) (floor_cap))) (floor_cap) (b2r_local5)) in (min (total_cap) (b2r_local6))))",
    "",
    "unfoldable pub suffix_fit_cons : SuffixPlan → ℕ → SuffixPlan",
    "suffix_fit_cons rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (MkSuffixPlan (((b2r_local7) + (1))) (((head) + (b2r_local8))) (b2r_local9)) ])",
    "",
    "abbrev pub suffix_fit_cons_fits : SuffixPlan → ℕ → Bool",
    "suffix_fit_cons_fits rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (((ltb (((b2r_local7) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local8))) (18446744073709551616)))) ])",
    "",
    "abbrev pub plan_suffix_fit : NatList → ℕ → SuffixPlan",
    "plan_suffix_fit NatNil budget = (MkSuffixPlan (0) (0) (0))",
    "plan_suffix_fit (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((suffix_fit_cons ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))) ((MkSuffixPlan (0) (0) ((((nat_list_len (b2r_local11))) + (1))))))",
    "",
    "abbrev pub plan_suffix_fit_fits : NatList → ℕ → Bool",
    "plan_suffix_fit_fits NatNil budget = true",
    "plan_suffix_fit_fits (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((((plan_suffix_fit_fits (b2r_local11) (((budget) - (b2r_local10))))) && ((suffix_fit_cons_fits ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))))) ((((nat_list_len_fits (b2r_local11))) && ((ltb ((((nat_list_len (b2r_local11))) + (1))) (18446744073709551616))))))",
    "",
    "unfoldable pub image_keep_cons : ImgKeepPlan → ℕ → ImgKeepPlan",
    "image_keep_cons rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (MkImgKeepPlan (((b2r_local12) + (1))) (((head) + (b2r_local13))) (b2r_local14)) ])",
    "",
    "abbrev pub image_keep_cons_fits : ImgKeepPlan → ℕ → Bool",
    "image_keep_cons_fits rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (((ltb (((b2r_local12) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local13))) (18446744073709551616)))) ])",
    "",
    "abbrev pub plan_image_keep : NatList → ℕ → ℕ → ImgKeepPlan",
    "plan_image_keep NatNil max_count max_bytes = (MkImgKeepPlan (0) (0) (0))",
    "plan_image_keep (NatCons b2r_local15 b2r_local16) zero max_bytes = (MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))",
    "plan_image_keep (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((image_keep_cons ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))) ((MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))))",
    "",
    "abbrev pub plan_image_keep_fits : NatList → ℕ → ℕ → Bool",
    "plan_image_keep_fits NatNil max_count max_bytes = true",
    "plan_image_keep_fits (NatCons b2r_local15 b2r_local16) zero max_bytes = (((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))",
    "plan_image_keep_fits (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((((plan_image_keep_fits (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) && ((image_keep_cons_fits ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))))) ((((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))))",
    "",
    "unfoldable pub plan_tool_ref_count : ℕ → ℕ → ℕ → ℕ",
    "plan_tool_ref_count item_count max_total footer_reserve = (min (item_count) (((max_total) - (footer_reserve))))",
    "",
    "unfoldable pub Nat_div_go : PairNatNat → ℕ",
    "Nat_div_go p = (elim (p) [ TupleNatNat b2r_local130 b2r_local131 ↦ b2r_local130 ])",
    "",
    "unfoldable pub Nat_div : ℕ → ℕ → ℕ",
    "Nat_div a b = (Nat_div_go ((cond ((eqb (b) (0))) ((TupleNatNat (0) (a))) ((TupleNatNat (((a) / (b))) (((a) % (b))))))))",
    "",
    "unfoldable pub plan_clip : ℕ → ℕ → ℕ → ClipPlan",
    "plan_clip text_len max_len marker_len = (let b2r_local18 : ℕ = ((max_len) - (marker_len)) in (let b2r_local19 = (Nat_div (b2r_local18) (2)) in (let b2r_local20 : ℕ = ((b2r_local18) - (b2r_local19)) in (cond ((leb (text_len) (max_len))) (ClipUnchanged) ((cond ((leb (max_len) (marker_len))) ((ClipSlices (0) (0) (max_len))) ((ClipSlices (b2r_local20) (b2r_local19) (marker_len)))))))))",
    "",
    "unfoldable pub clip_plan_len : ClipPlan → ℕ → ℕ",
    "clip_plan_len plan text_len = (elim (plan) [ ClipUnchanged ↦ text_len | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ ((((b2r_local21) + (b2r_local22))) + (b2r_local23)) ])",
    "",
    "abbrev pub clip_plan_len_fits : ClipPlan → ℕ → Bool",
    "clip_plan_len_fits plan text_len = (elim (plan) [ ClipUnchanged ↦ true | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ (((ltb (((b2r_local21) + (b2r_local22))) (18446744073709551616))) && ((ltb (((((b2r_local21) + (b2r_local22))) + (b2r_local23))) (18446744073709551616)))) ])",
    "",
    "unfoldable pub is_bridge_discoverable : ToolExposure → Bool",
    "is_bridge_discoverable exp = (elim (exp) [ ExpDirect ↦ true | ExpSearch ↦ true | ExpHidden ↦ false ])",
    "",
    "unfoldable pub cap_siblings : ℕ → ℕ → ℕ",
    "cap_siblings count cap = (min (count) (cap))",
    "",
    "unfoldable pub suffix_kept_cost : SuffixPlan → ℕ",
    "suffix_kept_cost p = (elim (p) [ MkSuffixPlan b2r_local118 b2r_local119 b2r_local120 ↦ b2r_local119 ])",
    "",
    "unfoldable pub suffix_total_count : SuffixPlan → ℕ",
    "suffix_total_count p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ ((b2r_local121) + (b2r_local123)) ])",
    "",
    "abbrev pub suffix_total_count_fits : SuffixPlan → Bool",
    "suffix_total_count_fits p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ (ltb (((b2r_local121) + (b2r_local123))) (18446744073709551616)) ])",
    "",
    "unfoldable pub img_kept_count : ImgKeepPlan → ℕ",
    "img_kept_count p = (elim (p) [ MkImgKeepPlan b2r_local124 b2r_local125 b2r_local126 ↦ b2r_local124 ])",
    "",
    "unfoldable pub img_kept_bytes : ImgKeepPlan → ℕ",
    "img_kept_bytes p = (elim (p) [ MkImgKeepPlan b2r_local127 b2r_local128 b2r_local129 ↦ b2r_local128 ])"
  ] : List<&2, String>}:
  {==}

def file_text_exact() -> {unlines(show_file(spec())) == "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\nfrom Prim.Native.Nat use ◌-◌\nfrom RattleGenerated.Prelude use ◌/◌, ◌%◌\nfrom Prim.Native.Nat use zero, suc\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data NatList : Type 0 where\n  NatNil : NatList\n  NatCons : ℕ → NatList → NatList\n\npub data PassId : Type 0 where\n  Pass1 : PassId\n  Pass2 : PassId\n  Pass3 : PassId\n\npub data SchemaKwClass : Type 0 where\n  KwStructural : SchemaKwClass\n  KwSchemaMap : SchemaKwClass\n  KwLiteral : SchemaKwClass\n  KwConstraint : SchemaKwClass\n  KwAnnotation : SchemaKwClass\n  KwOther : SchemaKwClass\n\npub data SuffixPlan : Type 0 where\n  MkSuffixPlan : ℕ → ℕ → ℕ → SuffixPlan\n\npub data ImgKeepPlan : Type 0 where\n  MkImgKeepPlan : ℕ → ℕ → ℕ → ImgKeepPlan\n\npub data ClipPlan : Type 0 where\n  ClipUnchanged : ClipPlan\n  ClipSlices : ℕ → ℕ → ℕ → ClipPlan\n\npub data ToolExposure : Type 0 where\n  ExpDirect : ToolExposure\n  ExpSearch : ToolExposure\n  ExpHidden : ToolExposure\n\npub data PairNatNat : Type 0 where\n  TupleNatNat : ℕ → ℕ → PairNatNat\n\nabbrev pub b2r_size_NatList : NatList → ℕ\nb2r_size_NatList NatNil = 1\nb2r_size_NatList (NatCons _ child1) = 1 + (b2r_size_NatList child1)\n\nabbrev pub nat_list_len : NatList → ℕ\nnat_list_len NatNil = 0\nnat_list_len (NatCons b2r_local0 b2r_local1) = (((nat_list_len (b2r_local1))) + (1))\n\nabbrev pub nat_list_len_fits : NatList → Bool\nnat_list_len_fits NatNil = true\nnat_list_len_fits (NatCons b2r_local0 b2r_local1) = (((nat_list_len_fits (b2r_local1))) && ((ltb ((((nat_list_len (b2r_local1))) + (1))) (18446744073709551616))))\n\nunfoldable pub pass_rank : PassId → ℕ\npass_rank p = (elim (p) [ Pass1 ↦ 1 | Pass2 ↦ 2 | Pass3 ↦ 3 ])\n\nunfoldable pub select_compaction_pass : ℕ → ℕ → ℕ → PassId\nselect_compaction_pass pass1_size pass2_size max_size = (cond ((leb (pass1_size) (max_size))) (Pass1) ((cond ((leb (pass2_size) (max_size))) (Pass2) (Pass3))))\n\nunfoldable pub can_collapse_const_union : ℕ → Bool → Bool → Bool → Bool → Bool\ncan_collapse_const_union branch_count all_const has_duplicates has_existing_enum has_dual_union = (let b2r_local2 = (leb (2) (branch_count)) in (let b2r_local3 = ((all_const) && ((((not (has_duplicates))) && ((((not (has_existing_enum))) && ((not (has_dual_union)))))))) in ((b2r_local2) && (b2r_local3))))\n\nunfoldable pub can_narrow_root_branch : Bool → Bool → Bool → Bool\ncan_narrow_root_branch additional_props_is_true has_recursive_uneval_props has_id_keyword = ((additional_props_is_true) && ((((not (has_recursive_uneval_props))) && ((not (has_id_keyword))))))\n\nunfoldable pub should_preserve_verbatim : SchemaKwClass → Bool\nshould_preserve_verbatim kw = (elim (kw) [ KwLiteral ↦ true | KwStructural ↦ false | KwSchemaMap ↦ false | KwConstraint ↦ false | KwAnnotation ↦ false | KwOther ↦ false ])\n\nunfoldable pub compute_history_budget : ℕ → ℕ → ℕ → ℕ\ncompute_history_budget total_cap reserved_overhead floor_cap = (let b2r_local5 : ℕ = ((total_cap) - (reserved_overhead)) in (let b2r_local6 = (cond ((ltb (b2r_local5) (floor_cap))) (floor_cap) (b2r_local5)) in (min (total_cap) (b2r_local6))))\n\nunfoldable pub suffix_fit_cons : SuffixPlan → ℕ → SuffixPlan\nsuffix_fit_cons rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (MkSuffixPlan (((b2r_local7) + (1))) (((head) + (b2r_local8))) (b2r_local9)) ])\n\nabbrev pub suffix_fit_cons_fits : SuffixPlan → ℕ → Bool\nsuffix_fit_cons_fits rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (((ltb (((b2r_local7) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local8))) (18446744073709551616)))) ])\n\nabbrev pub plan_suffix_fit : NatList → ℕ → SuffixPlan\nplan_suffix_fit NatNil budget = (MkSuffixPlan (0) (0) (0))\nplan_suffix_fit (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((suffix_fit_cons ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))) ((MkSuffixPlan (0) (0) ((((nat_list_len (b2r_local11))) + (1))))))\n\nabbrev pub plan_suffix_fit_fits : NatList → ℕ → Bool\nplan_suffix_fit_fits NatNil budget = true\nplan_suffix_fit_fits (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((((plan_suffix_fit_fits (b2r_local11) (((budget) - (b2r_local10))))) && ((suffix_fit_cons_fits ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))))) ((((nat_list_len_fits (b2r_local11))) && ((ltb ((((nat_list_len (b2r_local11))) + (1))) (18446744073709551616))))))\n\nunfoldable pub image_keep_cons : ImgKeepPlan → ℕ → ImgKeepPlan\nimage_keep_cons rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (MkImgKeepPlan (((b2r_local12) + (1))) (((head) + (b2r_local13))) (b2r_local14)) ])\n\nabbrev pub image_keep_cons_fits : ImgKeepPlan → ℕ → Bool\nimage_keep_cons_fits rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (((ltb (((b2r_local12) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local13))) (18446744073709551616)))) ])\n\nabbrev pub plan_image_keep : NatList → ℕ → ℕ → ImgKeepPlan\nplan_image_keep NatNil max_count max_bytes = (MkImgKeepPlan (0) (0) (0))\nplan_image_keep (NatCons b2r_local15 b2r_local16) zero max_bytes = (MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))\nplan_image_keep (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((image_keep_cons ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))) ((MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))))\n\nabbrev pub plan_image_keep_fits : NatList → ℕ → ℕ → Bool\nplan_image_keep_fits NatNil max_count max_bytes = true\nplan_image_keep_fits (NatCons b2r_local15 b2r_local16) zero max_bytes = (((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))\nplan_image_keep_fits (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((((plan_image_keep_fits (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) && ((image_keep_cons_fits ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))))) ((((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))))\n\nunfoldable pub plan_tool_ref_count : ℕ → ℕ → ℕ → ℕ\nplan_tool_ref_count item_count max_total footer_reserve = (min (item_count) (((max_total) - (footer_reserve))))\n\nunfoldable pub Nat_div_go : PairNatNat → ℕ\nNat_div_go p = (elim (p) [ TupleNatNat b2r_local130 b2r_local131 ↦ b2r_local130 ])\n\nunfoldable pub Nat_div : ℕ → ℕ → ℕ\nNat_div a b = (Nat_div_go ((cond ((eqb (b) (0))) ((TupleNatNat (0) (a))) ((TupleNatNat (((a) / (b))) (((a) % (b))))))))\n\nunfoldable pub plan_clip : ℕ → ℕ → ℕ → ClipPlan\nplan_clip text_len max_len marker_len = (let b2r_local18 : ℕ = ((max_len) - (marker_len)) in (let b2r_local19 = (Nat_div (b2r_local18) (2)) in (let b2r_local20 : ℕ = ((b2r_local18) - (b2r_local19)) in (cond ((leb (text_len) (max_len))) (ClipUnchanged) ((cond ((leb (max_len) (marker_len))) ((ClipSlices (0) (0) (max_len))) ((ClipSlices (b2r_local20) (b2r_local19) (marker_len)))))))))\n\nunfoldable pub clip_plan_len : ClipPlan → ℕ → ℕ\nclip_plan_len plan text_len = (elim (plan) [ ClipUnchanged ↦ text_len | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ ((((b2r_local21) + (b2r_local22))) + (b2r_local23)) ])\n\nabbrev pub clip_plan_len_fits : ClipPlan → ℕ → Bool\nclip_plan_len_fits plan text_len = (elim (plan) [ ClipUnchanged ↦ true | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ (((ltb (((b2r_local21) + (b2r_local22))) (18446744073709551616))) && ((ltb (((((b2r_local21) + (b2r_local22))) + (b2r_local23))) (18446744073709551616)))) ])\n\nunfoldable pub is_bridge_discoverable : ToolExposure → Bool\nis_bridge_discoverable exp = (elim (exp) [ ExpDirect ↦ true | ExpSearch ↦ true | ExpHidden ↦ false ])\n\nunfoldable pub cap_siblings : ℕ → ℕ → ℕ\ncap_siblings count cap = (min (count) (cap))\n\nunfoldable pub suffix_kept_cost : SuffixPlan → ℕ\nsuffix_kept_cost p = (elim (p) [ MkSuffixPlan b2r_local118 b2r_local119 b2r_local120 ↦ b2r_local119 ])\n\nunfoldable pub suffix_total_count : SuffixPlan → ℕ\nsuffix_total_count p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ ((b2r_local121) + (b2r_local123)) ])\n\nabbrev pub suffix_total_count_fits : SuffixPlan → Bool\nsuffix_total_count_fits p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ (ltb (((b2r_local121) + (b2r_local123))) (18446744073709551616)) ])\n\nunfoldable pub img_kept_count : ImgKeepPlan → ℕ\nimg_kept_count p = (elim (p) [ MkImgKeepPlan b2r_local124 b2r_local125 b2r_local126 ↦ b2r_local124 ])\n\nunfoldable pub img_kept_bytes : ImgKeepPlan → ℕ\nimg_kept_bytes p = (elim (p) [ MkImgKeepPlan b2r_local127 b2r_local128 b2r_local129 ↦ b2r_local128 ])\n" : String}:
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
  lazy_rgs(String.eq(s, "lipUnchanged"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "lipSlices"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [Whole{}, Whole{}, Whole{}], Free{}}}, _ => None{}))

def rg_of_n_3(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "xpDirect"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "xpSearch"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "xpHidden"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_8(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "tructural"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "chemaMap"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_7(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 76), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "nnotation"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "onstraint"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 76), _ => lazy_rgs(String.eq(r, "iteral"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => rg_of_n_8(r), _ => None{}))))

def rg_of_n_6(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_7(c, r)

def rg_of_go_5(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 119), _ => rg_of_n_6(r), _ => None{})

def rg_of_n_4(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_5(c, r)

def rg_of_n_9(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "kSuffixPlan"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [Whole{}, Whole{}, Whole{}], Free{}}}, _ => lazy_rgs(String.eq(s, "kImgKeepPlan"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [Whole{}, Whole{}, Whole{}], Free{}}}, _ => None{}))

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "div_go"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "div"), _ => Some{Rgs{[Whole{}, Whole{}], [], Whole{}}}, _ => None{}))

def rg_of_go_15(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "ons"), _ => Some{Rgs{[Whole{}, Free{}], [Whole{}, Free{}], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 95), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "il"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_16(r), _ => None{})))

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_15(c, r)

def rg_of_go_13(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_14(r), _ => None{})

def rg_of_n_12(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_13(c, r)

def rg_of_go_11(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_12(r), _ => None{})

def rg_of_n_10(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_11(c, r)

def rg_of_n_17(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ass1"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ass2"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ass3"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_20(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "n_collapse_const_union"), _ => Some{Rgs{[Whole{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "n_narrow_root_branch"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "p_siblings"), _ => Some{Rgs{[Whole{}, Whole{}], [], Whole{}}}, _ => None{})))

def rg_of_n_21(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ip_plan_len"), _ => Some{Rgs{[Free{}, Whole{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "ip_plan_len_fits"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_go_19(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_20(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 111), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_21(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 111), _ => lazy_rgs(String.eq(r, "mpute_history_budget"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Whole{}}}, _ => None{}), _ => None{})))

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_n_26(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ge_keep_cons"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ge_keep_cons_fits"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_27(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "_kept_count"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "_kept_bytes"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}))

def rg_of_go_25(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 103), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_26(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_27(r), _ => None{}))

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_25(c, r)

def rg_of_go_23(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_24(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "_bridge_discoverable"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_22(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_23(c, r)

def rg_of_n_28(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "at_list_len"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "at_list_len_fits"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_39(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "mage_keep"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "mage_keep_fits"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_40(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "uffix_fit"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "uffix_fit_fits"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_go_38(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_eq(c, 99), _ => lazy_rgs(String.eq(r, "lip"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_39(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_40(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "ool_ref_count"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Whole{}}}, _ => None{}), _ => None{})))

def rg_of_n_37(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_38(c, r)

def rg_of_go_36(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_37(r), _ => None{})

def rg_of_n_35(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_36(c, r)

def rg_of_go_34(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_35(r), _ => None{})

def rg_of_n_33(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_34(c, r)

def rg_of_go_32(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_33(r), _ => None{})

def rg_of_n_31(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_32(c, r)

def rg_of_go_30(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 97), _ => lazy_rgs(String.eq(r, "ss_rank"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_31(r), _ => None{}))

def rg_of_n_29(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_30(c, r)

def rg_of_n_55(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "it_cons"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "it_cons_fits"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_56(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "otal_count"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "otal_count_fits"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_54(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 107), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_55(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 107), _ => lazy_rgs(String.eq(r, "ept_cost"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_56(r), _ => None{})))

def rg_of_n_53(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_54(c, r)

def rg_of_go_52(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_53(r), _ => None{})

def rg_of_n_51(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_52(c, r)

def rg_of_go_50(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 120), _ => rg_of_n_51(r), _ => None{})

def rg_of_n_49(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_50(c, r)

def rg_of_go_48(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_49(r), _ => None{})

def rg_of_n_47(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_48(c, r)

def rg_of_go_46(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_47(r), _ => None{})

def rg_of_n_45(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_46(c, r)

def rg_of_go_44(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_eq(c, 99), _ => lazy_rgs(String.eq(r, ""), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_45(r), _ => None{}))

def rg_of_n_43(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_44(c, r)

def rg_of_go_42(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "lect_compaction_pass"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 117), _ => lazy_rgs(U32.is_eq(c, 104), _ => lazy_rgs(String.eq(r, "ould_preserve_verbatim"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_43(r), _ => None{})))

def rg_of_n_41(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_42(c, r)

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 99), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 75), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_eq(c, 67), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 69), _ => rg_of_n_3(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 75), _ => rg_of_n_4(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_9(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 78), _ => rg_of_n_10(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => rg_of_n_17(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 98), _ => lazy_rgs(U32.is_eq(c, 84), _ => lazy_rgs(String.eq(r, "upleNatNat"), _ => Some{Rgs{[Whole{}, Whole{}], [Whole{}, Whole{}], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 98), _ => lazy_rgs(String.eq(r, "2r_size_NatList"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_18(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 102), _ => lazy_rgs(String.eq(r, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 110), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_22(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_28(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_29(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_41(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{})))))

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
def typed_NatCons(x0: rg_type(rg_at(rg_fields("NatCons"), 0n), Nat), x1: rg_type(rg_at(rg_fields("NatCons"), 1n), K.NatList)) -> K.NatList:
  K.NatCons{x0, x1}

law data_count_NatList:
  {data_ctor_count(spec(), "NatList") == Some{2n} : Maybe<&2, Nat>}
def data_count_NatList():
  {==}

law ctor_sig_NatNil:
  {find_ctor(spec(), "NatList", "NatNil") == Some{CtorDecl{"NatNil", map_antt([]), antt_type(T_NatList{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NatNil():
  {==}

law ctor_open_NatNil:
  {open(name("NatNil", [])) == Some{Open{"NatNil", []}} : Maybe<&2, Open>}
def ctor_open_NatNil():
  {==}

law ctor_sig_NatCons:
  {find_ctor(spec(), "NatList", "NatCons") == Some{CtorDecl{"NatCons", map_antt([Num{}, T_NatList{}]), antt_type(T_NatList{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NatCons():
  {==}

law ctor_open_NatCons:
  for +a0: Nat
  for +a1: K.NatList
  {open(name("NatCons", [Ok{Num{}, a0}, Ok{T_NatList{}, a1}])) == Some{Open{"NatCons", [Ok{Num{}, a0}, Ok{T_NatList{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_NatCons(a0, a1):
  {==}

law data_roundtrip_NatList:
  for +x: K.NatList
  {apply_open(open(Ok{T_NatList{}, x})) == Ok{T_NatList{}, x} : Val}
def data_roundtrip_NatList(x):
  match x:
    case K.NatNil{}: {==}
    case K.NatCons{a0, a1}: {==}

law data_closed_NatList:
  for +x: K.NatList
  {ctor_in_data(spec(), "NatList", open_name(open(Ok{T_NatList{}, x}))) == True{} : Bool}
def data_closed_NatList(x):
  match x:
    case K.NatNil{}: {==}
    case K.NatCons{a0, a1}: {==}

law data_count_PassId:
  {data_ctor_count(spec(), "PassId") == Some{3n} : Maybe<&2, Nat>}
def data_count_PassId():
  {==}

law ctor_sig_Pass1:
  {find_ctor(spec(), "PassId", "Pass1") == Some{CtorDecl{"Pass1", map_antt([]), antt_type(T_PassId{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Pass1():
  {==}

law ctor_open_Pass1:
  {open(name("Pass1", [])) == Some{Open{"Pass1", []}} : Maybe<&2, Open>}
def ctor_open_Pass1():
  {==}

law ctor_sig_Pass2:
  {find_ctor(spec(), "PassId", "Pass2") == Some{CtorDecl{"Pass2", map_antt([]), antt_type(T_PassId{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Pass2():
  {==}

law ctor_open_Pass2:
  {open(name("Pass2", [])) == Some{Open{"Pass2", []}} : Maybe<&2, Open>}
def ctor_open_Pass2():
  {==}

law ctor_sig_Pass3:
  {find_ctor(spec(), "PassId", "Pass3") == Some{CtorDecl{"Pass3", map_antt([]), antt_type(T_PassId{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Pass3():
  {==}

law ctor_open_Pass3:
  {open(name("Pass3", [])) == Some{Open{"Pass3", []}} : Maybe<&2, Open>}
def ctor_open_Pass3():
  {==}

law data_roundtrip_PassId:
  for +x: K.PassId
  {apply_open(open(Ok{T_PassId{}, x})) == Ok{T_PassId{}, x} : Val}
def data_roundtrip_PassId(x):
  match x:
    case K.Pass1{}: {==}
    case K.Pass2{}: {==}
    case K.Pass3{}: {==}

law data_closed_PassId:
  for +x: K.PassId
  {ctor_in_data(spec(), "PassId", open_name(open(Ok{T_PassId{}, x}))) == True{} : Bool}
def data_closed_PassId(x):
  match x:
    case K.Pass1{}: {==}
    case K.Pass2{}: {==}
    case K.Pass3{}: {==}

law data_count_SchemaKwClass:
  {data_ctor_count(spec(), "SchemaKwClass") == Some{6n} : Maybe<&2, Nat>}
def data_count_SchemaKwClass():
  {==}

law ctor_sig_KwStructural:
  {find_ctor(spec(), "SchemaKwClass", "KwStructural") == Some{CtorDecl{"KwStructural", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwStructural():
  {==}

law ctor_open_KwStructural:
  {open(name("KwStructural", [])) == Some{Open{"KwStructural", []}} : Maybe<&2, Open>}
def ctor_open_KwStructural():
  {==}

law ctor_sig_KwSchemaMap:
  {find_ctor(spec(), "SchemaKwClass", "KwSchemaMap") == Some{CtorDecl{"KwSchemaMap", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwSchemaMap():
  {==}

law ctor_open_KwSchemaMap:
  {open(name("KwSchemaMap", [])) == Some{Open{"KwSchemaMap", []}} : Maybe<&2, Open>}
def ctor_open_KwSchemaMap():
  {==}

law ctor_sig_KwLiteral:
  {find_ctor(spec(), "SchemaKwClass", "KwLiteral") == Some{CtorDecl{"KwLiteral", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwLiteral():
  {==}

law ctor_open_KwLiteral:
  {open(name("KwLiteral", [])) == Some{Open{"KwLiteral", []}} : Maybe<&2, Open>}
def ctor_open_KwLiteral():
  {==}

law ctor_sig_KwConstraint:
  {find_ctor(spec(), "SchemaKwClass", "KwConstraint") == Some{CtorDecl{"KwConstraint", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwConstraint():
  {==}

law ctor_open_KwConstraint:
  {open(name("KwConstraint", [])) == Some{Open{"KwConstraint", []}} : Maybe<&2, Open>}
def ctor_open_KwConstraint():
  {==}

law ctor_sig_KwAnnotation:
  {find_ctor(spec(), "SchemaKwClass", "KwAnnotation") == Some{CtorDecl{"KwAnnotation", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwAnnotation():
  {==}

law ctor_open_KwAnnotation:
  {open(name("KwAnnotation", [])) == Some{Open{"KwAnnotation", []}} : Maybe<&2, Open>}
def ctor_open_KwAnnotation():
  {==}

law ctor_sig_KwOther:
  {find_ctor(spec(), "SchemaKwClass", "KwOther") == Some{CtorDecl{"KwOther", map_antt([]), antt_type(T_SchemaKwClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KwOther():
  {==}

law ctor_open_KwOther:
  {open(name("KwOther", [])) == Some{Open{"KwOther", []}} : Maybe<&2, Open>}
def ctor_open_KwOther():
  {==}

law data_roundtrip_SchemaKwClass:
  for +x: K.SchemaKwClass
  {apply_open(open(Ok{T_SchemaKwClass{}, x})) == Ok{T_SchemaKwClass{}, x} : Val}
def data_roundtrip_SchemaKwClass(x):
  match x:
    case K.KwStructural{}: {==}
    case K.KwSchemaMap{}: {==}
    case K.KwLiteral{}: {==}
    case K.KwConstraint{}: {==}
    case K.KwAnnotation{}: {==}
    case K.KwOther{}: {==}

law data_closed_SchemaKwClass:
  for +x: K.SchemaKwClass
  {ctor_in_data(spec(), "SchemaKwClass", open_name(open(Ok{T_SchemaKwClass{}, x}))) == True{} : Bool}
def data_closed_SchemaKwClass(x):
  match x:
    case K.KwStructural{}: {==}
    case K.KwSchemaMap{}: {==}
    case K.KwLiteral{}: {==}
    case K.KwConstraint{}: {==}
    case K.KwAnnotation{}: {==}
    case K.KwOther{}: {==}

def typed_MkSuffixPlan(x0: rg_type(rg_at(rg_fields("MkSuffixPlan"), 0n), Nat), x1: rg_type(rg_at(rg_fields("MkSuffixPlan"), 1n), Nat), x2: rg_type(rg_at(rg_fields("MkSuffixPlan"), 2n), Nat)) -> K.SuffixPlan:
  K.MkSuffixPlan{x0, x1, x2}

law data_count_SuffixPlan:
  {data_ctor_count(spec(), "SuffixPlan") == Some{1n} : Maybe<&2, Nat>}
def data_count_SuffixPlan():
  {==}

law ctor_sig_MkSuffixPlan:
  {find_ctor(spec(), "SuffixPlan", "MkSuffixPlan") == Some{CtorDecl{"MkSuffixPlan", map_antt([Num{}, Num{}, Num{}]), antt_type(T_SuffixPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkSuffixPlan():
  {==}

law ctor_open_MkSuffixPlan:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {open(name("MkSuffixPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}])) == Some{Open{"MkSuffixPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_MkSuffixPlan(a0, a1, a2):
  {==}

law data_roundtrip_SuffixPlan:
  for +x: K.SuffixPlan
  {apply_open(open(Ok{T_SuffixPlan{}, x})) == Ok{T_SuffixPlan{}, x} : Val}
def data_roundtrip_SuffixPlan(x):
  match x:
    case K.MkSuffixPlan{a0, a1, a2}: {==}

law data_closed_SuffixPlan:
  for +x: K.SuffixPlan
  {ctor_in_data(spec(), "SuffixPlan", open_name(open(Ok{T_SuffixPlan{}, x}))) == True{} : Bool}
def data_closed_SuffixPlan(x):
  match x:
    case K.MkSuffixPlan{a0, a1, a2}: {==}

def typed_MkImgKeepPlan(x0: rg_type(rg_at(rg_fields("MkImgKeepPlan"), 0n), Nat), x1: rg_type(rg_at(rg_fields("MkImgKeepPlan"), 1n), Nat), x2: rg_type(rg_at(rg_fields("MkImgKeepPlan"), 2n), Nat)) -> K.ImgKeepPlan:
  K.MkImgKeepPlan{x0, x1, x2}

law data_count_ImgKeepPlan:
  {data_ctor_count(spec(), "ImgKeepPlan") == Some{1n} : Maybe<&2, Nat>}
def data_count_ImgKeepPlan():
  {==}

law ctor_sig_MkImgKeepPlan:
  {find_ctor(spec(), "ImgKeepPlan", "MkImgKeepPlan") == Some{CtorDecl{"MkImgKeepPlan", map_antt([Num{}, Num{}, Num{}]), antt_type(T_ImgKeepPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkImgKeepPlan():
  {==}

law ctor_open_MkImgKeepPlan:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {open(name("MkImgKeepPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}])) == Some{Open{"MkImgKeepPlan", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_MkImgKeepPlan(a0, a1, a2):
  {==}

law data_roundtrip_ImgKeepPlan:
  for +x: K.ImgKeepPlan
  {apply_open(open(Ok{T_ImgKeepPlan{}, x})) == Ok{T_ImgKeepPlan{}, x} : Val}
def data_roundtrip_ImgKeepPlan(x):
  match x:
    case K.MkImgKeepPlan{a0, a1, a2}: {==}

law data_closed_ImgKeepPlan:
  for +x: K.ImgKeepPlan
  {ctor_in_data(spec(), "ImgKeepPlan", open_name(open(Ok{T_ImgKeepPlan{}, x}))) == True{} : Bool}
def data_closed_ImgKeepPlan(x):
  match x:
    case K.MkImgKeepPlan{a0, a1, a2}: {==}

def typed_ClipSlices(x0: rg_type(rg_at(rg_fields("ClipSlices"), 0n), Nat), x1: rg_type(rg_at(rg_fields("ClipSlices"), 1n), Nat), x2: rg_type(rg_at(rg_fields("ClipSlices"), 2n), Nat)) -> K.ClipPlan:
  K.ClipSlices{x0, x1, x2}

law data_count_ClipPlan:
  {data_ctor_count(spec(), "ClipPlan") == Some{2n} : Maybe<&2, Nat>}
def data_count_ClipPlan():
  {==}

law ctor_sig_ClipUnchanged:
  {find_ctor(spec(), "ClipPlan", "ClipUnchanged") == Some{CtorDecl{"ClipUnchanged", map_antt([]), antt_type(T_ClipPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ClipUnchanged():
  {==}

law ctor_open_ClipUnchanged:
  {open(name("ClipUnchanged", [])) == Some{Open{"ClipUnchanged", []}} : Maybe<&2, Open>}
def ctor_open_ClipUnchanged():
  {==}

law ctor_sig_ClipSlices:
  {find_ctor(spec(), "ClipPlan", "ClipSlices") == Some{CtorDecl{"ClipSlices", map_antt([Num{}, Num{}, Num{}]), antt_type(T_ClipPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ClipSlices():
  {==}

law ctor_open_ClipSlices:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {open(name("ClipSlices", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}])) == Some{Open{"ClipSlices", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{Num{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_ClipSlices(a0, a1, a2):
  {==}

law data_roundtrip_ClipPlan:
  for +x: K.ClipPlan
  {apply_open(open(Ok{T_ClipPlan{}, x})) == Ok{T_ClipPlan{}, x} : Val}
def data_roundtrip_ClipPlan(x):
  match x:
    case K.ClipUnchanged{}: {==}
    case K.ClipSlices{a0, a1, a2}: {==}

law data_closed_ClipPlan:
  for +x: K.ClipPlan
  {ctor_in_data(spec(), "ClipPlan", open_name(open(Ok{T_ClipPlan{}, x}))) == True{} : Bool}
def data_closed_ClipPlan(x):
  match x:
    case K.ClipUnchanged{}: {==}
    case K.ClipSlices{a0, a1, a2}: {==}

law data_count_ToolExposure:
  {data_ctor_count(spec(), "ToolExposure") == Some{3n} : Maybe<&2, Nat>}
def data_count_ToolExposure():
  {==}

law ctor_sig_ExpDirect:
  {find_ctor(spec(), "ToolExposure", "ExpDirect") == Some{CtorDecl{"ExpDirect", map_antt([]), antt_type(T_ToolExposure{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExpDirect():
  {==}

law ctor_open_ExpDirect:
  {open(name("ExpDirect", [])) == Some{Open{"ExpDirect", []}} : Maybe<&2, Open>}
def ctor_open_ExpDirect():
  {==}

law ctor_sig_ExpSearch:
  {find_ctor(spec(), "ToolExposure", "ExpSearch") == Some{CtorDecl{"ExpSearch", map_antt([]), antt_type(T_ToolExposure{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExpSearch():
  {==}

law ctor_open_ExpSearch:
  {open(name("ExpSearch", [])) == Some{Open{"ExpSearch", []}} : Maybe<&2, Open>}
def ctor_open_ExpSearch():
  {==}

law ctor_sig_ExpHidden:
  {find_ctor(spec(), "ToolExposure", "ExpHidden") == Some{CtorDecl{"ExpHidden", map_antt([]), antt_type(T_ToolExposure{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExpHidden():
  {==}

law ctor_open_ExpHidden:
  {open(name("ExpHidden", [])) == Some{Open{"ExpHidden", []}} : Maybe<&2, Open>}
def ctor_open_ExpHidden():
  {==}

law data_roundtrip_ToolExposure:
  for +x: K.ToolExposure
  {apply_open(open(Ok{T_ToolExposure{}, x})) == Ok{T_ToolExposure{}, x} : Val}
def data_roundtrip_ToolExposure(x):
  match x:
    case K.ExpDirect{}: {==}
    case K.ExpSearch{}: {==}
    case K.ExpHidden{}: {==}

law data_closed_ToolExposure:
  for +x: K.ToolExposure
  {ctor_in_data(spec(), "ToolExposure", open_name(open(Ok{T_ToolExposure{}, x}))) == True{} : Bool}
def data_closed_ToolExposure(x):
  match x:
    case K.ExpDirect{}: {==}
    case K.ExpSearch{}: {==}
    case K.ExpHidden{}: {==}

def typed_TupleNatNat(x0: rg_type(rg_at(rg_fields("TupleNatNat"), 0n), Nat), x1: rg_type(rg_at(rg_fields("TupleNatNat"), 1n), Nat)) -> Pair(Nat, Nat):
  Tuple{x0, x1}

law data_count_PairNatNat:
  {data_ctor_count(spec(), "PairNatNat") == Some{1n} : Maybe<&2, Nat>}
def data_count_PairNatNat():
  {==}

law ctor_sig_TupleNatNat:
  {find_ctor(spec(), "PairNatNat", "TupleNatNat") == Some{CtorDecl{"TupleNatNat", map_antt([Num{}, Num{}]), antt_type(T_PairNatNat{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TupleNatNat():
  {==}

law ctor_open_TupleNatNat:
  for +a0: Nat
  for +a1: Nat
  {open(name("TupleNatNat", [Ok{Num{}, a0}, Ok{Num{}, a1}])) == Some{Open{"TupleNatNat", [Ok{Num{}, a0}, Ok{Num{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_TupleNatNat(a0, a1):
  {==}

law data_roundtrip_PairNatNat:
  for +x: M_PairNatNat
  {apply_open(open(Ok{T_PairNatNat{}, x})) == Ok{T_PairNatNat{}, x} : Val}
def data_roundtrip_PairNatNat(x):
  match x:
    case M_TupleNatNat{a0, a1}: {==}

law data_closed_PairNatNat:
  for +x: M_PairNatNat
  {ctor_in_data(spec(), "PairNatNat", open_name(open(Ok{T_PairNatNat{}, x}))) == True{} : Bool}
def data_closed_PairNatNat(x):
  match x:
    case M_TupleNatNat{a0, a1}: {==}

law sig_match_b2r_size_NatList:
  {def_sig(spec(), "b2r_size_NatList") == Some{[antt_type(T_NatList{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}
def sig_match_b2r_size_NatList():
  {==}

law def_eqs_b2r_size_NatList:
  {def_eqs(spec(), "b2r_size_NatList") == d_b2r_size_NatList() : List<&2, Eq>}
def def_eqs_b2r_size_NatList():
  {==}

law mean_b2r_size_NatList:
  for +x: K.NatList
  {run(d_b2r_size_NatList(), "b2r_size_NatList", [Ok{T_NatList{}, x}]) == Ok{Num{}, size_NatList(x)} : Val}
def mean_b2r_size_NatList(x):
  match x:
    case K.NatNil{}: {==}
    case K.NatCons{a0, a1}: {==}

law size_NatList_pos:
  for +x: K.NatList
  {Nat.is_lt(0n, size_NatList(x)) == True{} : Bool}
def size_NatList_pos(x):
  match x:
    case K.NatNil{}: {==}
    case K.NatCons{a0, a1}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_nat_list_len() -> SigTy:
  SigTy{[T_NatList{}], Num{}}

law sig_match_nat_list_len:
  {def_sig(spec(), "nat_list_len") == Some{antt_sig(sig_nat_list_len())} : Maybe<&2, List<&2, String>>}
def sig_match_nat_list_len():
  {==}

law def_eqs_nat_list_len:
  {def_eqs(spec(), "nat_list_len") == d_nat_list_len() : List<&2, Eq>}
def def_eqs_nat_list_len():
  {==}

def sig_type_nat_list_len() -> fn_type(sig_nat_list_len()):
  a0 => K.nat_list_len(a0)

def typed_nat_list_len(a0: rg_type(rg_at(rg_needs("nat_list_len"), 0n), K.NatList)) -> rg_type(rg_gives("nat_list_len"), Nat):
  K.nat_list_len(a0)

law mean_nat_list_len:
  for +a0: K.NatList
  {run(d_nat_list_len(), "nat_list_len", [Ok{T_NatList{}, a0}]) == Ok{Num{}, K.nat_list_len(a0)} : Val}
def mean_nat_list_len(a0):
  match a0:
    case K.NatNil{}:
      {==}
    case K.NatCons{+v0, +v1}:
      trans(Val, run(d_nat_list_len(), "nat_list_len", [Ok{T_NatList{}, K.NatCons{v0, v1}}]), Ok{Num{}, Nat.add(K.nat_list_len(v1), 1n)}, Ok{Num{}, K.nat_list_len(K.NatCons{v0, v1})}, {==}, (%succ(K.nat_list_len(v1)) : {Ok{Num{}, Nat.add(K.nat_list_len(v1), 1n)} == Ok{Num{}, _} : Val}; {==}))

def sig_pass_rank() -> SigTy:
  SigTy{[T_PassId{}], Num{}}

law sig_match_pass_rank:
  {def_sig(spec(), "pass_rank") == Some{antt_sig(sig_pass_rank())} : Maybe<&2, List<&2, String>>}
def sig_match_pass_rank():
  {==}

law def_eqs_pass_rank:
  {def_eqs(spec(), "pass_rank") == d_pass_rank() : List<&2, Eq>}
def def_eqs_pass_rank():
  {==}

def sig_type_pass_rank() -> fn_type(sig_pass_rank()):
  a0 => K.pass_rank(a0)

def typed_pass_rank(a0: rg_type(rg_at(rg_needs("pass_rank"), 0n), K.PassId)) -> rg_type(rg_gives("pass_rank"), Nat):
  K.pass_rank(a0)

law mean_pass_rank:
  for +a0: K.PassId
  {run(d_pass_rank(), "pass_rank", [Ok{T_PassId{}, a0}]) == Ok{Num{}, K.pass_rank(a0)} : Val}
def mean_pass_rank(a0):
  match a0:
    case K.Pass1{}:
      {==}
    case K.Pass2{}:
      {==}
    case K.Pass3{}:
      {==}

def sig_select_compaction_pass() -> SigTy:
  SigTy{[Num{}, Num{}, Num{}], T_PassId{}}

law sig_match_select_compaction_pass:
  {def_sig(spec(), "select_compaction_pass") == Some{antt_sig(sig_select_compaction_pass())} : Maybe<&2, List<&2, String>>}
def sig_match_select_compaction_pass():
  {==}

law def_eqs_select_compaction_pass:
  {def_eqs(spec(), "select_compaction_pass") == d_select_compaction_pass() : List<&2, Eq>}
def def_eqs_select_compaction_pass():
  {==}

def sig_type_select_compaction_pass() -> fn_type(sig_select_compaction_pass()):
  a0 => a1 => a2 => K.select_compaction_pass(a0, a1, a2)

def typed_select_compaction_pass(a0: rg_type(rg_at(rg_needs("select_compaction_pass"), 0n), Nat), a1: rg_type(rg_at(rg_needs("select_compaction_pass"), 1n), Nat), a2: rg_type(rg_at(rg_needs("select_compaction_pass"), 2n), Nat)) -> rg_type(rg_gives("select_compaction_pass"), K.PassId):
  K.select_compaction_pass(a0, a1, a2)

law mean_select_compaction_pass:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_select_compaction_pass(), "select_compaction_pass", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{T_PassId{}, K.select_compaction_pass(a0, a1, a2)} : Val}
def mean_select_compaction_pass(a0, a1, a2):
  match a0 a1 a2:
    case +pass1_size +pass2_size +max_size:
      {==}

def sig_can_collapse_const_union() -> SigTy:
  SigTy{[Num{}, Boo{}, Boo{}, Boo{}, Boo{}], Boo{}}

law sig_match_can_collapse_const_union:
  {def_sig(spec(), "can_collapse_const_union") == Some{antt_sig(sig_can_collapse_const_union())} : Maybe<&2, List<&2, String>>}
def sig_match_can_collapse_const_union():
  {==}

law def_eqs_can_collapse_const_union:
  {def_eqs(spec(), "can_collapse_const_union") == d_can_collapse_const_union() : List<&2, Eq>}
def def_eqs_can_collapse_const_union():
  {==}

def sig_type_can_collapse_const_union() -> fn_type(sig_can_collapse_const_union()):
  a0 => a1 => a2 => a3 => a4 => K.can_collapse_const_union(a0, a1, a2, a3, a4)

def typed_can_collapse_const_union(a0: rg_type(rg_at(rg_needs("can_collapse_const_union"), 0n), Nat), a1: rg_type(rg_at(rg_needs("can_collapse_const_union"), 1n), Bool), a2: rg_type(rg_at(rg_needs("can_collapse_const_union"), 2n), Bool), a3: rg_type(rg_at(rg_needs("can_collapse_const_union"), 3n), Bool), a4: rg_type(rg_at(rg_needs("can_collapse_const_union"), 4n), Bool)) -> rg_type(rg_gives("can_collapse_const_union"), Bool):
  K.can_collapse_const_union(a0, a1, a2, a3, a4)

law mean_can_collapse_const_union:
  for +a0: Nat
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  {run(d_can_collapse_const_union(), "can_collapse_const_union", [Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Num{}, a0}]) == Ok{Boo{}, K.can_collapse_const_union(a0, a1, a2, a3, a4)} : Val}
def mean_can_collapse_const_union(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +branch_count +all_const +has_duplicates +has_existing_enum +has_dual_union:
      {==}

def sig_can_narrow_root_branch() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}], Boo{}}

law sig_match_can_narrow_root_branch:
  {def_sig(spec(), "can_narrow_root_branch") == Some{antt_sig(sig_can_narrow_root_branch())} : Maybe<&2, List<&2, String>>}
def sig_match_can_narrow_root_branch():
  {==}

law def_eqs_can_narrow_root_branch:
  {def_eqs(spec(), "can_narrow_root_branch") == d_can_narrow_root_branch() : List<&2, Eq>}
def def_eqs_can_narrow_root_branch():
  {==}

def sig_type_can_narrow_root_branch() -> fn_type(sig_can_narrow_root_branch()):
  a0 => a1 => a2 => K.can_narrow_root_branch(a0, a1, a2)

law mean_can_narrow_root_branch:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  {run(d_can_narrow_root_branch(), "can_narrow_root_branch", [Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{Boo{}, K.can_narrow_root_branch(a0, a1, a2)} : Val}
def mean_can_narrow_root_branch(a0, a1, a2):
  match a0 a1 a2:
    case +additional_props_is_true +has_recursive_uneval_props +has_id_keyword:
      {==}

def sig_should_preserve_verbatim() -> SigTy:
  SigTy{[T_SchemaKwClass{}], Boo{}}

law sig_match_should_preserve_verbatim:
  {def_sig(spec(), "should_preserve_verbatim") == Some{antt_sig(sig_should_preserve_verbatim())} : Maybe<&2, List<&2, String>>}
def sig_match_should_preserve_verbatim():
  {==}

law def_eqs_should_preserve_verbatim:
  {def_eqs(spec(), "should_preserve_verbatim") == d_should_preserve_verbatim() : List<&2, Eq>}
def def_eqs_should_preserve_verbatim():
  {==}

def sig_type_should_preserve_verbatim() -> fn_type(sig_should_preserve_verbatim()):
  a0 => K.should_preserve_verbatim(a0)

law mean_should_preserve_verbatim:
  for +a0: K.SchemaKwClass
  {run(d_should_preserve_verbatim(), "should_preserve_verbatim", [Ok{T_SchemaKwClass{}, a0}]) == Ok{Boo{}, K.should_preserve_verbatim(a0)} : Val}
def mean_should_preserve_verbatim(a0):
  match a0:
    case K.KwLiteral{}:
      {==}
    case K.KwStructural{}:
      {==}
    case K.KwSchemaMap{}:
      {==}
    case K.KwConstraint{}:
      {==}
    case K.KwAnnotation{}:
      {==}
    case K.KwOther{}:
      {==}

def sig_compute_history_budget() -> SigTy:
  SigTy{[Num{}, Num{}, Num{}], Num{}}

law sig_match_compute_history_budget:
  {def_sig(spec(), "compute_history_budget") == Some{antt_sig(sig_compute_history_budget())} : Maybe<&2, List<&2, String>>}
def sig_match_compute_history_budget():
  {==}

law def_eqs_compute_history_budget:
  {def_eqs(spec(), "compute_history_budget") == d_compute_history_budget() : List<&2, Eq>}
def def_eqs_compute_history_budget():
  {==}

def sig_type_compute_history_budget() -> fn_type(sig_compute_history_budget()):
  a0 => a1 => a2 => K.compute_history_budget(a0, a1, a2)

def typed_compute_history_budget(a0: rg_type(rg_at(rg_needs("compute_history_budget"), 0n), Nat), a1: rg_type(rg_at(rg_needs("compute_history_budget"), 1n), Nat), a2: rg_type(rg_at(rg_needs("compute_history_budget"), 2n), Nat)) -> rg_type(rg_gives("compute_history_budget"), Nat):
  K.compute_history_budget(a0, a1, a2)

law mean_compute_history_budget:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_compute_history_budget(), "compute_history_budget", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{Num{}, K.compute_history_budget(a0, a1, a2)} : Val}
def mean_compute_history_budget(a0, a1, a2):
  match a0 a1 a2:
    case +total_cap +reserved_overhead +floor_cap:
      {==}

def sig_suffix_fit_cons() -> SigTy:
  SigTy{[T_SuffixPlan{}, Num{}], T_SuffixPlan{}}

law sig_match_suffix_fit_cons:
  {def_sig(spec(), "suffix_fit_cons") == Some{antt_sig(sig_suffix_fit_cons())} : Maybe<&2, List<&2, String>>}
def sig_match_suffix_fit_cons():
  {==}

law def_eqs_suffix_fit_cons:
  {def_eqs(spec(), "suffix_fit_cons") == d_suffix_fit_cons() : List<&2, Eq>}
def def_eqs_suffix_fit_cons():
  {==}

def sig_type_suffix_fit_cons() -> fn_type(sig_suffix_fit_cons()):
  a0 => a1 => K.suffix_fit_cons(a0, a1)

def typed_suffix_fit_cons(a0: rg_type(rg_at(rg_needs("suffix_fit_cons"), 0n), K.SuffixPlan), a1: rg_type(rg_at(rg_needs("suffix_fit_cons"), 1n), Nat)) -> rg_type(rg_gives("suffix_fit_cons"), K.SuffixPlan):
  K.suffix_fit_cons(a0, a1)

law mean_suffix_fit_cons:
  for +a0: K.SuffixPlan
  for +a1: Nat
  {run(d_suffix_fit_cons(), "suffix_fit_cons", [Ok{Num{}, a1}, Ok{T_SuffixPlan{}, a0}]) == Ok{T_SuffixPlan{}, K.suffix_fit_cons(a0, a1)} : Val}
def mean_suffix_fit_cons(a0, a1):
  match a0 a1:
    case K.MkSuffixPlan{+v0, +v1, +v2} +head:
      trans(Val, run(d_suffix_fit_cons(), "suffix_fit_cons", [Ok{Num{}, head}, Ok{T_SuffixPlan{}, K.MkSuffixPlan{v0, v1, v2}}]), Ok{T_SuffixPlan{}, K.MkSuffixPlan{Nat.add(v0, 1n), Nat.add(head, v1), v2}}, Ok{T_SuffixPlan{}, K.suffix_fit_cons(K.MkSuffixPlan{v0, v1, v2}, head)}, {==}, (%succ(v0) : {Ok{T_SuffixPlan{}, K.MkSuffixPlan{Nat.add(v0, 1n), Nat.add(head, v1), v2}} == Ok{T_SuffixPlan{}, K.MkSuffixPlan{_, Nat.add(head, v1), v2}} : Val}; {==}))

def sig_plan_suffix_fit() -> SigTy:
  SigTy{[T_NatList{}, Num{}], T_SuffixPlan{}}

law sig_match_plan_suffix_fit:
  {def_sig(spec(), "plan_suffix_fit") == Some{antt_sig(sig_plan_suffix_fit())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_suffix_fit():
  {==}

law def_eqs_plan_suffix_fit:
  {def_eqs(spec(), "plan_suffix_fit") == d_plan_suffix_fit() : List<&2, Eq>}
def def_eqs_plan_suffix_fit():
  {==}

def sig_type_plan_suffix_fit() -> fn_type(sig_plan_suffix_fit()):
  a0 => a1 => K.plan_suffix_fit(a0, a1)

def typed_plan_suffix_fit(a0: rg_type(rg_at(rg_needs("plan_suffix_fit"), 0n), K.NatList), a1: rg_type(rg_at(rg_needs("plan_suffix_fit"), 1n), Nat)) -> rg_type(rg_gives("plan_suffix_fit"), K.SuffixPlan):
  K.plan_suffix_fit(a0, a1)

law mean_plan_suffix_fit:
  for +a0: K.NatList
  for +a1: Nat
  {run(d_plan_suffix_fit(), "plan_suffix_fit", [Ok{Num{}, a1}, Ok{T_NatList{}, a0}]) == Ok{T_SuffixPlan{}, K.plan_suffix_fit(a0, a1)} : Val}
def mean_plan_suffix_fit(a0, a1):
  match a0 a1:
    case K.NatNil{} +budget:
      {==}
    case K.NatCons{+v0, +v1} +budget:
      trans(Val, run(d_plan_suffix_fit(), "plan_suffix_fit", [Ok{Num{}, budget}, Ok{T_NatList{}, K.NatCons{v0, v1}}]), Ok{T_SuffixPlan{}, Bool.pick(K.SuffixPlan, Nat.is_le(v0, budget), K.suffix_fit_cons(K.plan_suffix_fit(v1, Nat.sub(budget, v0)), v0), K.MkSuffixPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)})}, Ok{T_SuffixPlan{}, K.plan_suffix_fit(K.NatCons{v0, v1}, budget)}, {==}, (%succ(K.nat_list_len(v1)) : {Ok{T_SuffixPlan{}, Bool.pick(K.SuffixPlan, Nat.is_le(v0, budget), K.suffix_fit_cons(K.plan_suffix_fit(v1, Nat.sub(budget, v0)), v0), K.MkSuffixPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)})} == Ok{T_SuffixPlan{}, Bool.pick(K.SuffixPlan, Nat.is_le(v0, budget), K.suffix_fit_cons(K.plan_suffix_fit(v1, Nat.sub(budget, v0)), v0), K.MkSuffixPlan{0n, 0n, _})} : Val}; {==}))

def sig_image_keep_cons() -> SigTy:
  SigTy{[T_ImgKeepPlan{}, Num{}], T_ImgKeepPlan{}}

law sig_match_image_keep_cons:
  {def_sig(spec(), "image_keep_cons") == Some{antt_sig(sig_image_keep_cons())} : Maybe<&2, List<&2, String>>}
def sig_match_image_keep_cons():
  {==}

law def_eqs_image_keep_cons:
  {def_eqs(spec(), "image_keep_cons") == d_image_keep_cons() : List<&2, Eq>}
def def_eqs_image_keep_cons():
  {==}

def sig_type_image_keep_cons() -> fn_type(sig_image_keep_cons()):
  a0 => a1 => K.image_keep_cons(a0, a1)

def typed_image_keep_cons(a0: rg_type(rg_at(rg_needs("image_keep_cons"), 0n), K.ImgKeepPlan), a1: rg_type(rg_at(rg_needs("image_keep_cons"), 1n), Nat)) -> rg_type(rg_gives("image_keep_cons"), K.ImgKeepPlan):
  K.image_keep_cons(a0, a1)

law mean_image_keep_cons:
  for +a0: K.ImgKeepPlan
  for +a1: Nat
  {run(d_image_keep_cons(), "image_keep_cons", [Ok{Num{}, a1}, Ok{T_ImgKeepPlan{}, a0}]) == Ok{T_ImgKeepPlan{}, K.image_keep_cons(a0, a1)} : Val}
def mean_image_keep_cons(a0, a1):
  match a0 a1:
    case K.MkImgKeepPlan{+v0, +v1, +v2} +head:
      trans(Val, run(d_image_keep_cons(), "image_keep_cons", [Ok{Num{}, head}, Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{v0, v1, v2}}]), Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{Nat.add(v0, 1n), Nat.add(head, v1), v2}}, Ok{T_ImgKeepPlan{}, K.image_keep_cons(K.MkImgKeepPlan{v0, v1, v2}, head)}, {==}, (%succ(v0) : {Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{Nat.add(v0, 1n), Nat.add(head, v1), v2}} == Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{_, Nat.add(head, v1), v2}} : Val}; {==}))

def sig_plan_image_keep() -> SigTy:
  SigTy{[T_NatList{}, Num{}, Num{}], T_ImgKeepPlan{}}

law sig_match_plan_image_keep:
  {def_sig(spec(), "plan_image_keep") == Some{antt_sig(sig_plan_image_keep())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_image_keep():
  {==}

law def_eqs_plan_image_keep:
  {def_eqs(spec(), "plan_image_keep") == d_plan_image_keep() : List<&2, Eq>}
def def_eqs_plan_image_keep():
  {==}

def sig_type_plan_image_keep() -> fn_type(sig_plan_image_keep()):
  a0 => a1 => a2 => K.plan_image_keep(a0, a1, a2)

def typed_plan_image_keep(a0: rg_type(rg_at(rg_needs("plan_image_keep"), 0n), K.NatList), a1: rg_type(rg_at(rg_needs("plan_image_keep"), 1n), Nat), a2: rg_type(rg_at(rg_needs("plan_image_keep"), 2n), Nat)) -> rg_type(rg_gives("plan_image_keep"), K.ImgKeepPlan):
  K.plan_image_keep(a0, a1, a2)

law mean_plan_image_keep:
  for +a0: K.NatList
  for +a1: Nat
  for +a2: Nat
  {run(d_plan_image_keep(), "plan_image_keep", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_NatList{}, a0}]) == Ok{T_ImgKeepPlan{}, K.plan_image_keep(a0, a1, a2)} : Val}
def mean_plan_image_keep(a0, a1, a2):
  match a0 a1 a2:
    case K.NatNil{} +max_count +max_bytes:
      {==}
    case K.NatCons{+v0, +v1} Zero{} +max_bytes:
      trans(Val, run(d_plan_image_keep(), "plan_image_keep", [Ok{Num{}, max_bytes}, Ok{Num{}, 0n}, Ok{T_NatList{}, K.NatCons{v0, v1}}]), Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)}}, Ok{T_ImgKeepPlan{}, K.plan_image_keep(K.NatCons{v0, v1}, 0n, max_bytes)}, {==}, (%succ(K.nat_list_len(v1)) : {Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)}} == Ok{T_ImgKeepPlan{}, K.MkImgKeepPlan{0n, 0n, _}} : Val}; {==}))
    case K.NatCons{+v0, +v1} Succ{+v2} +max_bytes:
      trans(Val, run(d_plan_image_keep(), "plan_image_keep", [Ok{Num{}, max_bytes}, Ok{Num{}, (1n+v2)}, Ok{T_NatList{}, K.NatCons{v0, v1}}]), Ok{T_ImgKeepPlan{}, Bool.pick(K.ImgKeepPlan, Nat.is_le(v0, max_bytes), K.image_keep_cons(K.plan_image_keep(v1, v2, Nat.sub(max_bytes, v0)), v0), K.MkImgKeepPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)})}, Ok{T_ImgKeepPlan{}, K.plan_image_keep(K.NatCons{v0, v1}, (1n+v2), max_bytes)}, {==}, (%succ(K.nat_list_len(v1)) : {Ok{T_ImgKeepPlan{}, Bool.pick(K.ImgKeepPlan, Nat.is_le(v0, max_bytes), K.image_keep_cons(K.plan_image_keep(v1, v2, Nat.sub(max_bytes, v0)), v0), K.MkImgKeepPlan{0n, 0n, Nat.add(K.nat_list_len(v1), 1n)})} == Ok{T_ImgKeepPlan{}, Bool.pick(K.ImgKeepPlan, Nat.is_le(v0, max_bytes), K.image_keep_cons(K.plan_image_keep(v1, v2, Nat.sub(max_bytes, v0)), v0), K.MkImgKeepPlan{0n, 0n, _})} : Val}; {==}))

def sig_plan_tool_ref_count() -> SigTy:
  SigTy{[Num{}, Num{}, Num{}], Num{}}

law sig_match_plan_tool_ref_count:
  {def_sig(spec(), "plan_tool_ref_count") == Some{antt_sig(sig_plan_tool_ref_count())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_tool_ref_count():
  {==}

law def_eqs_plan_tool_ref_count:
  {def_eqs(spec(), "plan_tool_ref_count") == d_plan_tool_ref_count() : List<&2, Eq>}
def def_eqs_plan_tool_ref_count():
  {==}

def sig_type_plan_tool_ref_count() -> fn_type(sig_plan_tool_ref_count()):
  a0 => a1 => a2 => K.plan_tool_ref_count(a0, a1, a2)

def typed_plan_tool_ref_count(a0: rg_type(rg_at(rg_needs("plan_tool_ref_count"), 0n), Nat), a1: rg_type(rg_at(rg_needs("plan_tool_ref_count"), 1n), Nat), a2: rg_type(rg_at(rg_needs("plan_tool_ref_count"), 2n), Nat)) -> rg_type(rg_gives("plan_tool_ref_count"), Nat):
  K.plan_tool_ref_count(a0, a1, a2)

law mean_plan_tool_ref_count:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_plan_tool_ref_count(), "plan_tool_ref_count", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{Num{}, K.plan_tool_ref_count(a0, a1, a2)} : Val}
def mean_plan_tool_ref_count(a0, a1, a2):
  match a0 a1 a2:
    case +item_count +max_total +footer_reserve:
      {==}

def sig_Nat_div_go() -> SigTy:
  SigTy{[T_PairNatNat{}], Num{}}

law sig_match_Nat_div_go:
  {def_sig(spec(), "Nat_div_go") == Some{antt_sig(sig_Nat_div_go())} : Maybe<&2, List<&2, String>>}
def sig_match_Nat_div_go():
  {==}

law def_eqs_Nat_div_go:
  {def_eqs(spec(), "Nat_div_go") == d_Nat_div_go() : List<&2, Eq>}
def def_eqs_Nat_div_go():
  {==}

def sig_type_Nat_div_go() -> fn_type(sig_Nat_div_go()):
  a0 => Nat.div.go(a0)

def typed_Nat_div_go(a0: rg_type(rg_at(rg_needs("Nat_div_go"), 0n), Pair(Nat, Nat))) -> rg_type(rg_gives("Nat_div_go"), Nat):
  Nat.div.go(a0)

law mean_Nat_div_go:
  for a0: Pair(Nat, Nat)
  {run(d_Nat_div_go(), "Nat_div_go", [Ok{T_PairNatNat{}, enc_PairNatNat(a0)}]) == Ok{Num{}, Nat.div.go(a0)} : Val}
def mean_Nat_div_go(a0):
  match a0:
    case Tuple{+v0, v1}:
      dup_nat(dy_v1 => {run(d_Nat_div_go(), "Nat_div_go", [Ok{T_PairNatNat{}, enc_PairNatNat(Tuple{v0, dy_v1})}]) == Ok{Num{}, Nat.div.go(Tuple{v0, dy_v1})} : Val}, v1, dp_v1 => ({==}))

def sig_Nat_div() -> SigTy:
  SigTy{[Num{}, Num{}], Num{}}

law sig_match_Nat_div:
  {def_sig(spec(), "Nat_div") == Some{antt_sig(sig_Nat_div())} : Maybe<&2, List<&2, String>>}
def sig_match_Nat_div():
  {==}

law def_eqs_Nat_div:
  {def_eqs(spec(), "Nat_div") == d_Nat_div() : List<&2, Eq>}
def def_eqs_Nat_div():
  {==}

def sig_type_Nat_div() -> fn_type(sig_Nat_div()):
  a0 => a1 => Nat.div(a0, a1)

def typed_Nat_div(a0: rg_type(rg_at(rg_needs("Nat_div"), 0n), Nat), a1: rg_type(rg_at(rg_needs("Nat_div"), 1n), Nat)) -> rg_type(rg_gives("Nat_div"), Nat):
  Nat.div(a0, a1)

law mean_Nat_div:
  for +a0: Nat
  for +a1: Nat
  {run(d_Nat_div(), "Nat_div", [Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{Num{}, Nat.div(a0, a1)} : Val}
def mean_Nat_div(a0, a1):
  match a0 a1:
    case +a +b:
      trans(Val, run(d_Nat_div(), "Nat_div", [Ok{Num{}, b}, Ok{Num{}, a}]), Ok{Num{}, Nat.div.go(dec_PairNatNat(Bool.pick(M_PairNatNat, Nat.is_eq(b, 0n), M_TupleNatNat{0n, a}, M_TupleNatNat{Nat.div(a, b), Nat.mod(a, b)})))}, Ok{Num{}, Nat.div(a, b)}, {==}, (%nat_divmod_eq(a, b) : {Ok{Num{}, Nat.div.go(dec_PairNatNat(Bool.pick(M_PairNatNat, Nat.is_eq(b, 0n), M_TupleNatNat{0n, a}, M_TupleNatNat{Nat.div(a, b), Nat.mod(a, b)})))} == Ok{Num{}, Nat.div.go(_)} : Val}; %dec_enc_PairNatNat(Bool.pick(Pair(Nat, Nat), Nat.is_eq(b, 0n), Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)})) : {Ok{Num{}, Nat.div.go(dec_PairNatNat(Bool.pick(M_PairNatNat, Nat.is_eq(b, 0n), M_TupleNatNat{0n, a}, M_TupleNatNat{Nat.div(a, b), Nat.mod(a, b)})))} == Ok{Num{}, Nat.div.go(_)} : Val}; %pick(Pair(Nat, Nat), M_PairNatNat, Nat.is_eq(b, 0n), enc_PairNatNat, Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)}) : {Ok{Num{}, Nat.div.go(dec_PairNatNat(Bool.pick(M_PairNatNat, Nat.is_eq(b, 0n), M_TupleNatNat{0n, a}, M_TupleNatNat{Nat.div(a, b), Nat.mod(a, b)})))} == Ok{Num{}, Nat.div.go(dec_PairNatNat(_))} : Val}; {==}))

def sig_plan_clip() -> SigTy:
  SigTy{[Num{}, Num{}, Num{}], T_ClipPlan{}}

law sig_match_plan_clip:
  {def_sig(spec(), "plan_clip") == Some{antt_sig(sig_plan_clip())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_clip():
  {==}

law def_eqs_plan_clip:
  {def_eqs(spec(), "plan_clip") == d_plan_clip() : List<&2, Eq>}
def def_eqs_plan_clip():
  {==}

def sig_type_plan_clip() -> fn_type(sig_plan_clip()):
  a0 => a1 => a2 => K.plan_clip(a0, a1, a2)

def typed_plan_clip(a0: rg_type(rg_at(rg_needs("plan_clip"), 0n), Nat), a1: rg_type(rg_at(rg_needs("plan_clip"), 1n), Nat), a2: rg_type(rg_at(rg_needs("plan_clip"), 2n), Nat)) -> rg_type(rg_gives("plan_clip"), K.ClipPlan):
  K.plan_clip(a0, a1, a2)

law mean_plan_clip:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_plan_clip(), "plan_clip", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{T_ClipPlan{}, K.plan_clip(a0, a1, a2)} : Val}
def mean_plan_clip(a0, a1, a2):
  match a0 a1 a2:
    case +text_len +max_len +marker_len:
      {==}

def sig_clip_plan_len() -> SigTy:
  SigTy{[T_ClipPlan{}, Num{}], Num{}}

law sig_match_clip_plan_len:
  {def_sig(spec(), "clip_plan_len") == Some{antt_sig(sig_clip_plan_len())} : Maybe<&2, List<&2, String>>}
def sig_match_clip_plan_len():
  {==}

law def_eqs_clip_plan_len:
  {def_eqs(spec(), "clip_plan_len") == d_clip_plan_len() : List<&2, Eq>}
def def_eqs_clip_plan_len():
  {==}

def sig_type_clip_plan_len() -> fn_type(sig_clip_plan_len()):
  a0 => a1 => K.clip_plan_len(a0, a1)

def typed_clip_plan_len(a0: rg_type(rg_at(rg_needs("clip_plan_len"), 0n), K.ClipPlan), a1: rg_type(rg_at(rg_needs("clip_plan_len"), 1n), Nat)) -> rg_type(rg_gives("clip_plan_len"), Nat):
  K.clip_plan_len(a0, a1)

law mean_clip_plan_len:
  for +a0: K.ClipPlan
  for +a1: Nat
  {run(d_clip_plan_len(), "clip_plan_len", [Ok{Num{}, a1}, Ok{T_ClipPlan{}, a0}]) == Ok{Num{}, K.clip_plan_len(a0, a1)} : Val}
def mean_clip_plan_len(a0, a1):
  match a0 a1:
    case K.ClipUnchanged{} +text_len:
      {==}
    case K.ClipSlices{+v0, +v1, +v2} +text_len:
      {==}

def sig_is_bridge_discoverable() -> SigTy:
  SigTy{[T_ToolExposure{}], Boo{}}

law sig_match_is_bridge_discoverable:
  {def_sig(spec(), "is_bridge_discoverable") == Some{antt_sig(sig_is_bridge_discoverable())} : Maybe<&2, List<&2, String>>}
def sig_match_is_bridge_discoverable():
  {==}

law def_eqs_is_bridge_discoverable:
  {def_eqs(spec(), "is_bridge_discoverable") == d_is_bridge_discoverable() : List<&2, Eq>}
def def_eqs_is_bridge_discoverable():
  {==}

def sig_type_is_bridge_discoverable() -> fn_type(sig_is_bridge_discoverable()):
  a0 => K.is_bridge_discoverable(a0)

law mean_is_bridge_discoverable:
  for +a0: K.ToolExposure
  {run(d_is_bridge_discoverable(), "is_bridge_discoverable", [Ok{T_ToolExposure{}, a0}]) == Ok{Boo{}, K.is_bridge_discoverable(a0)} : Val}
def mean_is_bridge_discoverable(a0):
  match a0:
    case K.ExpDirect{}:
      {==}
    case K.ExpSearch{}:
      {==}
    case K.ExpHidden{}:
      {==}

def sig_cap_siblings() -> SigTy:
  SigTy{[Num{}, Num{}], Num{}}

law sig_match_cap_siblings:
  {def_sig(spec(), "cap_siblings") == Some{antt_sig(sig_cap_siblings())} : Maybe<&2, List<&2, String>>}
def sig_match_cap_siblings():
  {==}

law def_eqs_cap_siblings:
  {def_eqs(spec(), "cap_siblings") == d_cap_siblings() : List<&2, Eq>}
def def_eqs_cap_siblings():
  {==}

def sig_type_cap_siblings() -> fn_type(sig_cap_siblings()):
  a0 => a1 => K.cap_siblings(a0, a1)

def typed_cap_siblings(a0: rg_type(rg_at(rg_needs("cap_siblings"), 0n), Nat), a1: rg_type(rg_at(rg_needs("cap_siblings"), 1n), Nat)) -> rg_type(rg_gives("cap_siblings"), Nat):
  K.cap_siblings(a0, a1)

law mean_cap_siblings:
  for +a0: Nat
  for +a1: Nat
  {run(d_cap_siblings(), "cap_siblings", [Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{Num{}, K.cap_siblings(a0, a1)} : Val}
def mean_cap_siblings(a0, a1):
  match a0 a1:
    case +count +cap:
      {==}

def sig_suffix_kept_cost() -> SigTy:
  SigTy{[T_SuffixPlan{}], Num{}}

law sig_match_suffix_kept_cost:
  {def_sig(spec(), "suffix_kept_cost") == Some{antt_sig(sig_suffix_kept_cost())} : Maybe<&2, List<&2, String>>}
def sig_match_suffix_kept_cost():
  {==}

law def_eqs_suffix_kept_cost:
  {def_eqs(spec(), "suffix_kept_cost") == d_suffix_kept_cost() : List<&2, Eq>}
def def_eqs_suffix_kept_cost():
  {==}

def sig_type_suffix_kept_cost() -> fn_type(sig_suffix_kept_cost()):
  a0 => L.suffix_kept_cost(a0)

def typed_suffix_kept_cost(a0: rg_type(rg_at(rg_needs("suffix_kept_cost"), 0n), K.SuffixPlan)) -> rg_type(rg_gives("suffix_kept_cost"), Nat):
  L.suffix_kept_cost(a0)

law mean_suffix_kept_cost:
  for +a0: K.SuffixPlan
  {run(d_suffix_kept_cost(), "suffix_kept_cost", [Ok{T_SuffixPlan{}, a0}]) == Ok{Num{}, L.suffix_kept_cost(a0)} : Val}
def mean_suffix_kept_cost(a0):
  match a0:
    case K.MkSuffixPlan{+v0, +v1, +v2}:
      {==}

def sig_suffix_total_count() -> SigTy:
  SigTy{[T_SuffixPlan{}], Num{}}

law sig_match_suffix_total_count:
  {def_sig(spec(), "suffix_total_count") == Some{antt_sig(sig_suffix_total_count())} : Maybe<&2, List<&2, String>>}
def sig_match_suffix_total_count():
  {==}

law def_eqs_suffix_total_count:
  {def_eqs(spec(), "suffix_total_count") == d_suffix_total_count() : List<&2, Eq>}
def def_eqs_suffix_total_count():
  {==}

def sig_type_suffix_total_count() -> fn_type(sig_suffix_total_count()):
  a0 => L.suffix_total_count(a0)

def typed_suffix_total_count(a0: rg_type(rg_at(rg_needs("suffix_total_count"), 0n), K.SuffixPlan)) -> rg_type(rg_gives("suffix_total_count"), Nat):
  L.suffix_total_count(a0)

law mean_suffix_total_count:
  for +a0: K.SuffixPlan
  {run(d_suffix_total_count(), "suffix_total_count", [Ok{T_SuffixPlan{}, a0}]) == Ok{Num{}, L.suffix_total_count(a0)} : Val}
def mean_suffix_total_count(a0):
  match a0:
    case K.MkSuffixPlan{+v0, +v1, +v2}:
      {==}

def sig_img_kept_count() -> SigTy:
  SigTy{[T_ImgKeepPlan{}], Num{}}

law sig_match_img_kept_count:
  {def_sig(spec(), "img_kept_count") == Some{antt_sig(sig_img_kept_count())} : Maybe<&2, List<&2, String>>}
def sig_match_img_kept_count():
  {==}

law def_eqs_img_kept_count:
  {def_eqs(spec(), "img_kept_count") == d_img_kept_count() : List<&2, Eq>}
def def_eqs_img_kept_count():
  {==}

def sig_type_img_kept_count() -> fn_type(sig_img_kept_count()):
  a0 => L.img_kept_count(a0)

def typed_img_kept_count(a0: rg_type(rg_at(rg_needs("img_kept_count"), 0n), K.ImgKeepPlan)) -> rg_type(rg_gives("img_kept_count"), Nat):
  L.img_kept_count(a0)

law mean_img_kept_count:
  for +a0: K.ImgKeepPlan
  {run(d_img_kept_count(), "img_kept_count", [Ok{T_ImgKeepPlan{}, a0}]) == Ok{Num{}, L.img_kept_count(a0)} : Val}
def mean_img_kept_count(a0):
  match a0:
    case K.MkImgKeepPlan{+v0, +v1, +v2}:
      {==}

def sig_img_kept_bytes() -> SigTy:
  SigTy{[T_ImgKeepPlan{}], Num{}}

law sig_match_img_kept_bytes:
  {def_sig(spec(), "img_kept_bytes") == Some{antt_sig(sig_img_kept_bytes())} : Maybe<&2, List<&2, String>>}
def sig_match_img_kept_bytes():
  {==}

law def_eqs_img_kept_bytes:
  {def_eqs(spec(), "img_kept_bytes") == d_img_kept_bytes() : List<&2, Eq>}
def def_eqs_img_kept_bytes():
  {==}

def sig_type_img_kept_bytes() -> fn_type(sig_img_kept_bytes()):
  a0 => L.img_kept_bytes(a0)

def typed_img_kept_bytes(a0: rg_type(rg_at(rg_needs("img_kept_bytes"), 0n), K.ImgKeepPlan)) -> rg_type(rg_gives("img_kept_bytes"), Nat):
  L.img_kept_bytes(a0)

law mean_img_kept_bytes:
  for +a0: K.ImgKeepPlan
  {run(d_img_kept_bytes(), "img_kept_bytes", [Ok{T_ImgKeepPlan{}, a0}]) == Ok{Num{}, L.img_kept_bytes(a0)} : Val}
def mean_img_kept_bytes(a0):
  match a0:
    case K.MkImgKeepPlan{+v0, +v1, +v2}:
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

law sig_match_nat_list_len_fits:
  {def_sig(spec(), "nat_list_len_fits") == Some{antt_sig(SigTy{[T_NatList{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_nat_list_len_fits():
  {==}

law def_eqs_nat_list_len_fits:
  {def_eqs(spec(), "nat_list_len_fits") == d_nat_list_len_fits() : List<&2, Eq>}
def def_eqs_nat_list_len_fits():
  {==}

law mean_nat_list_len_fits:
  for +a0: K.NatList
  {run(d_nat_list_len_fits(), "nat_list_len_fits", [Ok{T_NatList{}, a0}]) == Ok{Boo{}, fits_nat_list_len_fits(a0)} : Val}
def mean_nat_list_len_fits(a0):
  match a0:
    case K.NatNil{}:
      {==}
    case K.NatCons{+b2r_local0, +b2r_local1}:
      {==}

law sig_match_suffix_fit_cons_fits:
  {def_sig(spec(), "suffix_fit_cons_fits") == Some{antt_sig(SigTy{[T_SuffixPlan{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_suffix_fit_cons_fits():
  {==}

law def_eqs_suffix_fit_cons_fits:
  {def_eqs(spec(), "suffix_fit_cons_fits") == d_suffix_fit_cons_fits() : List<&2, Eq>}
def def_eqs_suffix_fit_cons_fits():
  {==}

law mean_suffix_fit_cons_fits:
  for +a0: K.SuffixPlan
  for +a1: Nat
  {run(d_suffix_fit_cons_fits(), "suffix_fit_cons_fits", [Ok{Num{}, a1}, Ok{T_SuffixPlan{}, a0}]) == Ok{Boo{}, fits_suffix_fit_cons_fits(a0, a1)} : Val}
def mean_suffix_fit_cons_fits(a0, a1):
  match a0 a1:
    case K.MkSuffixPlan{+b2r_local7, +b2r_local8, +b2r_local9} +head:
      {==}

law sig_match_plan_suffix_fit_fits:
  {def_sig(spec(), "plan_suffix_fit_fits") == Some{antt_sig(SigTy{[T_NatList{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_plan_suffix_fit_fits():
  {==}

law def_eqs_plan_suffix_fit_fits:
  {def_eqs(spec(), "plan_suffix_fit_fits") == d_plan_suffix_fit_fits() : List<&2, Eq>}
def def_eqs_plan_suffix_fit_fits():
  {==}

law mean_plan_suffix_fit_fits:
  for +a0: K.NatList
  for +a1: Nat
  {run(d_plan_suffix_fit_fits(), "plan_suffix_fit_fits", [Ok{Num{}, a1}, Ok{T_NatList{}, a0}]) == Ok{Boo{}, fits_plan_suffix_fit_fits(a0, a1)} : Val}
def mean_plan_suffix_fit_fits(a0, a1):
  match a0 a1:
    case K.NatNil{} +budget:
      {==}
    case K.NatCons{+b2r_local10, +b2r_local11} +budget:
      {==}

law sig_match_image_keep_cons_fits:
  {def_sig(spec(), "image_keep_cons_fits") == Some{antt_sig(SigTy{[T_ImgKeepPlan{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_image_keep_cons_fits():
  {==}

law def_eqs_image_keep_cons_fits:
  {def_eqs(spec(), "image_keep_cons_fits") == d_image_keep_cons_fits() : List<&2, Eq>}
def def_eqs_image_keep_cons_fits():
  {==}

law mean_image_keep_cons_fits:
  for +a0: K.ImgKeepPlan
  for +a1: Nat
  {run(d_image_keep_cons_fits(), "image_keep_cons_fits", [Ok{Num{}, a1}, Ok{T_ImgKeepPlan{}, a0}]) == Ok{Boo{}, fits_image_keep_cons_fits(a0, a1)} : Val}
def mean_image_keep_cons_fits(a0, a1):
  match a0 a1:
    case K.MkImgKeepPlan{+b2r_local12, +b2r_local13, +b2r_local14} +head:
      {==}

law sig_match_plan_image_keep_fits:
  {def_sig(spec(), "plan_image_keep_fits") == Some{antt_sig(SigTy{[T_NatList{}, Num{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_plan_image_keep_fits():
  {==}

law def_eqs_plan_image_keep_fits:
  {def_eqs(spec(), "plan_image_keep_fits") == d_plan_image_keep_fits() : List<&2, Eq>}
def def_eqs_plan_image_keep_fits():
  {==}

law mean_plan_image_keep_fits:
  for +a0: K.NatList
  for +a1: Nat
  for +a2: Nat
  {run(d_plan_image_keep_fits(), "plan_image_keep_fits", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_NatList{}, a0}]) == Ok{Boo{}, fits_plan_image_keep_fits(a0, a1, a2)} : Val}
def mean_plan_image_keep_fits(a0, a1, a2):
  match a0 a1 a2:
    case K.NatNil{} +max_count +max_bytes:
      {==}
    case K.NatCons{+b2r_local15, +b2r_local16} Zero{} +max_bytes:
      {==}
    case K.NatCons{+b2r_local15, +b2r_local16} Succ{+b2r_local17} +max_bytes:
      {==}

law sig_match_clip_plan_len_fits:
  {def_sig(spec(), "clip_plan_len_fits") == Some{antt_sig(SigTy{[T_ClipPlan{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_clip_plan_len_fits():
  {==}

law def_eqs_clip_plan_len_fits:
  {def_eqs(spec(), "clip_plan_len_fits") == d_clip_plan_len_fits() : List<&2, Eq>}
def def_eqs_clip_plan_len_fits():
  {==}

law mean_clip_plan_len_fits:
  for +a0: K.ClipPlan
  for +a1: Nat
  {run(d_clip_plan_len_fits(), "clip_plan_len_fits", [Ok{Num{}, a1}, Ok{T_ClipPlan{}, a0}]) == Ok{Boo{}, fits_clip_plan_len_fits(a0, a1)} : Val}
def mean_clip_plan_len_fits(a0, a1):
  match a0 a1:
    case K.ClipUnchanged{} +text_len:
      {==}
    case K.ClipSlices{+b2r_local21, +b2r_local22, +b2r_local23} +text_len:
      {==}

law sig_match_suffix_total_count_fits:
  {def_sig(spec(), "suffix_total_count_fits") == Some{antt_sig(SigTy{[T_SuffixPlan{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_suffix_total_count_fits():
  {==}

law def_eqs_suffix_total_count_fits:
  {def_eqs(spec(), "suffix_total_count_fits") == d_suffix_total_count_fits() : List<&2, Eq>}
def def_eqs_suffix_total_count_fits():
  {==}

law mean_suffix_total_count_fits:
  for +a0: K.SuffixPlan
  {run(d_suffix_total_count_fits(), "suffix_total_count_fits", [Ok{T_SuffixPlan{}, a0}]) == Ok{Boo{}, fits_suffix_total_count_fits(a0)} : Val}
def mean_suffix_total_count_fits(a0):
  match a0:
    case K.MkSuffixPlan{+b2r_local121, +b2r_local122, +b2r_local123}:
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
    KType{["#[derive(Clone, Drop)]", "#[total]"], Enum{}, "NatList", [Member{"NatNil", [], [], "NatNil"}, Member{"NatCons", ["head", "tail"], ["u64", "Box<NatList>"], "NatCons"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "PassId", [Member{"Pass1", [], [], "Pass1"}, Member{"Pass2", [], [], "Pass2"}, Member{"Pass3", [], [], "Pass3"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "SchemaKwClass", [Member{"KwStructural", [], [], "KwStructural"}, Member{"KwSchemaMap", [], [], "KwSchemaMap"}, Member{"KwLiteral", [], [], "KwLiteral"}, Member{"KwConstraint", [], [], "KwConstraint"}, Member{"KwAnnotation", [], [], "KwAnnotation"}, Member{"KwOther", [], [], "KwOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "SuffixPlan", [Member{"SuffixPlan", ["kept_count", "kept_cost", "dropped_count"], ["u64", "u64", "u64"], "MkSuffixPlan"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "ImgKeepPlan", [Member{"ImgKeepPlan", ["kept_count", "kept_bytes", "dropped_count"], ["u64", "u64", "u64"], "MkImgKeepPlan"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ClipPlan", [Member{"ClipUnchanged", [], [], "ClipUnchanged"}, Member{"ClipSlices", ["head_len", "tail_len", "marker_len"], ["u64", "u64", "u64"], "ClipSlices"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ToolExposure", [Member{"ExpDirect", [], [], "ExpDirect"}, Member{"ExpSearch", [], [], "ExpSearch"}, Member{"ExpHidden", [], [], "ExpHidden"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "PairNatNat", [Member{"PairNatNat", ["fst", "snd"], ["u64", "u64"], "TupleNatNat"}], False{}},
    KFn{True{}, [], "nat_list_len", [Member{"xs", [], ["NatList"], ""}], "u64", Some{"nat_list_len_fits"}, "nat_list_len", ["    match xs {", "        NatList::NatNil => 0u64,", "        NatList::NatCons(b2r_local0, b2r_local1) => {", "            let b2r_local1 = *b2r_local1;", "            nat_list_len(b2r_local1) + 1u64", "        },", "    }"]},
    KFn{True{}, [], "pass_rank", [Member{"p", [], ["PassId"], ""}], "u64", None{}, "pass_rank", ["    match p {", "        PassId::Pass1 => 1u64,", "        PassId::Pass2 => 2u64,", "        PassId::Pass3 => 3u64,", "    }"]},
    KFn{True{}, [], "select_compaction_pass", [Member{"pass1_size", [], ["u64"], ""}, Member{"pass2_size", [], ["u64"], ""}, Member{"max_size", [], ["u64"], ""}], "PassId", None{}, "select_compaction_pass", ["    if pass1_size <= max_size {", "        PassId::Pass1", "    } else {", "        if pass2_size <= max_size {", "            PassId::Pass2", "        } else {", "            PassId::Pass3", "        }", "    }"]},
    KFn{True{}, [], "can_collapse_const_union", [Member{"branch_count", [], ["u64"], ""}, Member{"all_const", [], ["bool"], ""}, Member{"has_duplicates", [], ["bool"], ""}, Member{"has_existing_enum", [], ["bool"], ""}, Member{"has_dual_union", [], ["bool"], ""}], "bool", None{}, "can_collapse_const_union", ["    {", "        let b2r_local2 = 2u64 <= branch_count;", "        {", "            let b2r_local3 = all_const && ((!has_duplicates) && ((!has_existing_enum) && (!has_dual_union)));", "            b2r_local2 && b2r_local3", "        }", "    }"]},
    KFn{True{}, [], "can_narrow_root_branch", [Member{"additional_props_is_true", [], ["bool"], ""}, Member{"has_recursive_uneval_props", [], ["bool"], ""}, Member{"has_id_keyword", [], ["bool"], ""}], "bool", None{}, "can_narrow_root_branch", ["    additional_props_is_true && ((!has_recursive_uneval_props) && (!has_id_keyword))"]},
    KFn{True{}, [], "should_preserve_verbatim", [Member{"kw", [], ["SchemaKwClass"], ""}], "bool", None{}, "should_preserve_verbatim", ["    match kw {", "        SchemaKwClass::KwLiteral => true,", "        b2r_local4 => false,", "    }"]},
    KFn{True{}, [], "compute_history_budget", [Member{"total_cap", [], ["u64"], ""}, Member{"reserved_overhead", [], ["u64"], ""}, Member{"floor_cap", [], ["u64"], ""}], "u64", None{}, "compute_history_budget", ["    {", "        let b2r_local5 = total_cap.saturating_sub(reserved_overhead);", "        {", "            let b2r_local6 = if b2r_local5 < floor_cap {", "                floor_cap", "            } else {", "                b2r_local5", "            };", "            { let (x, y) = (total_cap, b2r_local6); if x <= y { x } else { y } }", "        }", "    }"]},
    KFn{True{}, [], "suffix_fit_cons", [Member{"rest", [], ["SuffixPlan"], ""}, Member{"head", [], ["u64"], ""}], "SuffixPlan", Some{"suffix_fit_cons_fits"}, "suffix_fit_cons", ["    match rest {", "        SuffixPlan { kept_count: b2r_local7, kept_cost: b2r_local8, dropped_count: b2r_local9 } => SuffixPlan { kept_count: b2r_local7 + 1u64, kept_cost: head + b2r_local8, dropped_count: b2r_local9 },", "    }"]},
    KFn{True{}, [], "plan_suffix_fit", [Member{"costs", [], ["NatList"], ""}, Member{"budget", [], ["u64"], ""}], "SuffixPlan", Some{"plan_suffix_fit_fits"}, "plan_suffix_fit", ["    match costs {", "        NatList::NatNil => SuffixPlan { kept_count: 0u64, kept_cost: 0u64, dropped_count: 0u64 },", "        NatList::NatCons(b2r_local10, b2r_local11) => {", "            let b2r_local11 = *b2r_local11;", "            if b2r_local10 <= budget {", "                suffix_fit_cons(plan_suffix_fit(b2r_local11, budget.saturating_sub(b2r_local10)), b2r_local10)", "            } else {", "                SuffixPlan { kept_count: 0u64, kept_cost: 0u64, dropped_count: nat_list_len(b2r_local11) + 1u64 }", "            }", "        },", "    }"]},
    KFn{True{}, [], "image_keep_cons", [Member{"rest", [], ["ImgKeepPlan"], ""}, Member{"head", [], ["u64"], ""}], "ImgKeepPlan", Some{"image_keep_cons_fits"}, "image_keep_cons", ["    match rest {", "        ImgKeepPlan { kept_count: b2r_local12, kept_bytes: b2r_local13, dropped_count: b2r_local14 } => ImgKeepPlan { kept_count: b2r_local12 + 1u64, kept_bytes: head + b2r_local13, dropped_count: b2r_local14 },", "    }"]},
    KFn{True{}, [], "plan_image_keep", [Member{"sizes", [], ["NatList"], ""}, Member{"max_count", [], ["u64"], ""}, Member{"max_bytes", [], ["u64"], ""}], "ImgKeepPlan", Some{"plan_image_keep_fits"}, "plan_image_keep", ["    match sizes {", "        NatList::NatNil => ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: 0u64 },", "        NatList::NatCons(b2r_local15, b2r_local16) => {", "            let b2r_local16 = *b2r_local16;", "            if max_count == 0 {", "                ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: nat_list_len(b2r_local16) + 1u64 }", "            } else {", "                let b2r_local17 = max_count - 1;", "                if b2r_local15 <= max_bytes {", "                        image_keep_cons(plan_image_keep(b2r_local16, b2r_local17, max_bytes.saturating_sub(b2r_local15)), b2r_local15)", "                    } else {", "                        ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: nat_list_len(b2r_local16) + 1u64 }", "                    }", "            }", "        },", "    }"]},
    KFn{True{}, [], "plan_tool_ref_count", [Member{"item_count", [], ["u64"], ""}, Member{"max_total", [], ["u64"], ""}, Member{"footer_reserve", [], ["u64"], ""}], "u64", None{}, "plan_tool_ref_count", ["    { let (x, y) = (item_count, max_total.saturating_sub(footer_reserve)); if x <= y { x } else { y } }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Drop)]", "#[total]", "pub enum NatList {", "    NatNil,", "    NatCons(u64, Box<NatList>),", "}", "", "impl Model for NatList {", "    ghost Value = { specs.NatList };", "    ghost NatNil = { specs.NatNil };", "    ghost NatCons = { λ head tail. specs.NatCons head tail };", "}", "", "#[derive(Clone, Copy)]", "pub enum PassId {", "    Pass1,", "    Pass2,", "    Pass3,", "}", "", "impl Model for PassId {", "    ghost Value = { specs.PassId };", "    ghost Pass1 = { specs.Pass1 };", "    ghost Pass2 = { specs.Pass2 };", "    ghost Pass3 = { specs.Pass3 };", "}", "", "#[derive(Clone, Copy)]", "pub enum SchemaKwClass {", "    KwStructural,", "    KwSchemaMap,", "    KwLiteral,", "    KwConstraint,", "    KwAnnotation,", "    KwOther,", "}", "", "impl Model for SchemaKwClass {", "    ghost Value = { specs.SchemaKwClass };", "    ghost KwStructural = { specs.KwStructural };", "    ghost KwSchemaMap = { specs.KwSchemaMap };", "    ghost KwLiteral = { specs.KwLiteral };", "    ghost KwConstraint = { specs.KwConstraint };", "    ghost KwAnnotation = { specs.KwAnnotation };", "    ghost KwOther = { specs.KwOther };", "}", "", "#[derive(Clone, Copy)]", "pub struct SuffixPlan {", "    pub kept_count: u64,", "    pub kept_cost: u64,", "    pub dropped_count: u64,", "}", "", "impl Model for SuffixPlan {", "    ghost Value = { specs.SuffixPlan };", "    ghost SuffixPlan = { λ kept_count kept_cost dropped_count. specs.MkSuffixPlan kept_count kept_cost dropped_count };", "}", "", "#[derive(Clone, Copy)]", "pub struct ImgKeepPlan {", "    pub kept_count: u64,", "    pub kept_bytes: u64,", "    pub dropped_count: u64,", "}", "", "impl Model for ImgKeepPlan {", "    ghost Value = { specs.ImgKeepPlan };", "    ghost ImgKeepPlan = { λ kept_count kept_bytes dropped_count. specs.MkImgKeepPlan kept_count kept_bytes dropped_count };", "}", "", "#[derive(Clone, Copy)]", "pub enum ClipPlan {", "    ClipUnchanged,", "    ClipSlices(u64, u64, u64),", "}", "", "impl Model for ClipPlan {", "    ghost Value = { specs.ClipPlan };", "    ghost ClipUnchanged = { specs.ClipUnchanged };", "    ghost ClipSlices = { λ head_len tail_len marker_len. specs.ClipSlices head_len tail_len marker_len };", "}", "", "#[derive(Clone, Copy)]", "pub enum ToolExposure {", "    ExpDirect,", "    ExpSearch,", "    ExpHidden,", "}", "", "impl Model for ToolExposure {", "    ghost Value = { specs.ToolExposure };", "    ghost ExpDirect = { specs.ExpDirect };", "    ghost ExpSearch = { specs.ExpSearch };", "    ghost ExpHidden = { specs.ExpHidden };", "}", "", "#[derive(Clone, Copy)]", "pub struct PairNatNat {", "    pub fst: u64,", "    pub snd: u64,", "}", "", "impl Model for PairNatNat {", "    ghost Value = { specs.PairNatNat };", "    ghost PairNatNat = { λ fst snd. specs.TupleNatNat fst snd };", "}", "", "#[total]", "pub fn nat_list_len(xs: NatList) -> u64", "    requires fits { specs.nat_list_len_fits (xs) ≡ true }", "    ensures def_eq { result ≡ specs.nat_list_len (xs) }", "{", "    match xs {", "        NatList::NatNil => 0u64,", "        NatList::NatCons(b2r_local0, b2r_local1) => {", "            let b2r_local1 = *b2r_local1;", "            nat_list_len(b2r_local1) + 1u64", "        },", "    }", "}", "", "#[total]", "pub fn pass_rank(p: PassId) -> u64", "    ensures def_eq { result ≡ specs.pass_rank (p) }", "{", "    match p {", "        PassId::Pass1 => 1u64,", "        PassId::Pass2 => 2u64,", "        PassId::Pass3 => 3u64,", "    }", "}", "", "#[total]", "pub fn select_compaction_pass(pass1_size: u64, pass2_size: u64, max_size: u64) -> PassId", "    ensures def_eq { result ≡ specs.select_compaction_pass (pass1_size) (pass2_size) (max_size) }", "{", "    if pass1_size <= max_size {", "        PassId::Pass1", "    } else {", "        if pass2_size <= max_size {", "            PassId::Pass2", "        } else {", "            PassId::Pass3", "        }", "    }", "}", "", "#[total]", "pub fn can_collapse_const_union(branch_count: u64, all_const: bool, has_duplicates: bool, has_existing_enum: bool, has_dual_union: bool) -> bool", "    ensures def_eq { result ≡ specs.can_collapse_const_union (branch_count) (all_const) (has_duplicates) (has_existing_enum) (has_dual_union) }", "{", "    {", "        let b2r_local2 = 2u64 <= branch_count;", "        {", "            let b2r_local3 = all_const && ((!has_duplicates) && ((!has_existing_enum) && (!has_dual_union)));", "            b2r_local2 && b2r_local3", "        }", "    }", "}", "", "#[total]", "pub fn can_narrow_root_branch(additional_props_is_true: bool, has_recursive_uneval_props: bool, has_id_keyword: bool) -> bool", "    ensures def_eq { result ≡ specs.can_narrow_root_branch (additional_props_is_true) (has_recursive_uneval_props) (has_id_keyword) }", "{", "    additional_props_is_true && ((!has_recursive_uneval_props) && (!has_id_keyword))", "}", "", "#[total]", "pub fn should_preserve_verbatim(kw: SchemaKwClass) -> bool", "    ensures def_eq { result ≡ specs.should_preserve_verbatim (kw) }", "{", "    match kw {", "        SchemaKwClass::KwLiteral => true,", "        b2r_local4 => false,", "    }", "}", "", "#[total]", "pub fn compute_history_budget(total_cap: u64, reserved_overhead: u64, floor_cap: u64) -> u64", "    ensures def_eq { result ≡ specs.compute_history_budget (total_cap) (reserved_overhead) (floor_cap) }", "{", "    {", "        let b2r_local5 = total_cap.saturating_sub(reserved_overhead);", "        {", "            let b2r_local6 = if b2r_local5 < floor_cap {", "                floor_cap", "            } else {", "                b2r_local5", "            };", "            { let (x, y) = (total_cap, b2r_local6); if x <= y { x } else { y } }", "        }", "    }", "}", "", "#[total]", "pub fn suffix_fit_cons(rest: SuffixPlan, head: u64) -> SuffixPlan", "    requires fits { specs.suffix_fit_cons_fits (rest) (head) ≡ true }", "    ensures def_eq { result ≡ specs.suffix_fit_cons (rest) (head) }", "{", "    match rest {", "        SuffixPlan { kept_count: b2r_local7, kept_cost: b2r_local8, dropped_count: b2r_local9 } => SuffixPlan { kept_count: b2r_local7 + 1u64, kept_cost: head + b2r_local8, dropped_count: b2r_local9 },", "    }", "}", "", "#[total]", "pub fn plan_suffix_fit(costs: NatList, budget: u64) -> SuffixPlan", "    requires fits { specs.plan_suffix_fit_fits (costs) (budget) ≡ true }", "    ensures def_eq { result ≡ specs.plan_suffix_fit (costs) (budget) }", "{", "    match costs {", "        NatList::NatNil => SuffixPlan { kept_count: 0u64, kept_cost: 0u64, dropped_count: 0u64 },", "        NatList::NatCons(b2r_local10, b2r_local11) => {", "            let b2r_local11 = *b2r_local11;", "            if b2r_local10 <= budget {", "                suffix_fit_cons(plan_suffix_fit(b2r_local11, budget.saturating_sub(b2r_local10)), b2r_local10)", "            } else {", "                SuffixPlan { kept_count: 0u64, kept_cost: 0u64, dropped_count: nat_list_len(b2r_local11) + 1u64 }", "            }", "        },", "    }", "}", "", "#[total]", "pub fn image_keep_cons(rest: ImgKeepPlan, head: u64) -> ImgKeepPlan", "    requires fits { specs.image_keep_cons_fits (rest) (head) ≡ true }", "    ensures def_eq { result ≡ specs.image_keep_cons (rest) (head) }", "{", "    match rest {", "        ImgKeepPlan { kept_count: b2r_local12, kept_bytes: b2r_local13, dropped_count: b2r_local14 } => ImgKeepPlan { kept_count: b2r_local12 + 1u64, kept_bytes: head + b2r_local13, dropped_count: b2r_local14 },", "    }", "}", "", "#[total]", "pub fn plan_image_keep(sizes: NatList, max_count: u64, max_bytes: u64) -> ImgKeepPlan", "    requires fits { specs.plan_image_keep_fits (sizes) (max_count) (max_bytes) ≡ true }", "    ensures def_eq { result ≡ specs.plan_image_keep (sizes) (max_count) (max_bytes) }", "{", "    match sizes {", "        NatList::NatNil => ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: 0u64 },", "        NatList::NatCons(b2r_local15, b2r_local16) => {", "            let b2r_local16 = *b2r_local16;", "            if max_count == 0 {", "                ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: nat_list_len(b2r_local16) + 1u64 }", "            } else {", "                let b2r_local17 = max_count - 1;", "                if b2r_local15 <= max_bytes {", "                        image_keep_cons(plan_image_keep(b2r_local16, b2r_local17, max_bytes.saturating_sub(b2r_local15)), b2r_local15)", "                    } else {", "                        ImgKeepPlan { kept_count: 0u64, kept_bytes: 0u64, dropped_count: nat_list_len(b2r_local16) + 1u64 }", "                    }", "            }", "        },", "    }", "}", "", "#[total]", "pub fn plan_tool_ref_count(item_count: u64, max_total: u64, footer_reserve: u64) -> u64", "    ensures def_eq { result ≡ specs.plan_tool_ref_count (item_count) (max_total) (footer_reserve) }", "{", "    { let (x, y) = (item_count, max_total.saturating_sub(footer_reserve)); if x <= y { x } else { y } }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "nat_div_go", [Member{"p", [], ["PairNatNat"], ""}], "u64", None{}, "Nat_div_go", ["    match p {", "        PairNatNat { fst: b2r_local130, snd: b2r_local131 } => b2r_local130,", "    }"]},
    KFn{True{}, [], "nat_div", [Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}], "u64", None{}, "Nat_div", ["    nat_div_go(if b == 0u64 {", "        PairNatNat { fst: 0u64, snd: a }", "    } else {", "        PairNatNat { fst: a / b, snd: a % b }", "    })"]},
    KFn{True{}, [], "plan_clip", [Member{"text_len", [], ["u64"], ""}, Member{"max_len", [], ["u64"], ""}, Member{"marker_len", [], ["u64"], ""}], "ClipPlan", None{}, "plan_clip", ["    {", "        let b2r_local18 = max_len.saturating_sub(marker_len);", "        {", "            let b2r_local19 = nat_div(b2r_local18, 2u64);", "            {", "                let b2r_local20 = b2r_local18.saturating_sub(b2r_local19);", "                if text_len <= max_len {", "                    ClipPlan::ClipUnchanged", "                } else {", "                    if max_len <= marker_len {", "                        ClipPlan::ClipSlices(0u64, 0u64, max_len)", "                    } else {", "                        ClipPlan::ClipSlices(b2r_local20, b2r_local19, marker_len)", "                    }", "                }", "            }", "        }", "    }"]},
    KFn{True{}, [], "clip_plan_len", [Member{"plan", [], ["ClipPlan"], ""}, Member{"text_len", [], ["u64"], ""}], "u64", Some{"clip_plan_len_fits"}, "clip_plan_len", ["    match plan {", "        ClipPlan::ClipUnchanged => text_len,", "        ClipPlan::ClipSlices(b2r_local21, b2r_local22, b2r_local23) => (b2r_local21 + b2r_local22) + b2r_local23,", "    }"]},
    KFn{True{}, [], "is_bridge_discoverable", [Member{"exp", [], ["ToolExposure"], ""}], "bool", None{}, "is_bridge_discoverable", ["    match exp {", "        ToolExposure::ExpDirect => true,", "        ToolExposure::ExpSearch => true,", "        ToolExposure::ExpHidden => false,", "    }"]},
    KFn{True{}, [], "cap_siblings", [Member{"count", [], ["u64"], ""}, Member{"cap", [], ["u64"], ""}], "u64", None{}, "cap_siblings", ["    { let (x, y) = (count, cap); if x <= y { x } else { y } }"]},
    KFn{True{}, [], "suffix_kept_cost", [Member{"p", [], ["SuffixPlan"], ""}], "u64", None{}, "suffix_kept_cost", ["    match p {", "        SuffixPlan { kept_count: b2r_local118, kept_cost: b2r_local119, dropped_count: b2r_local120 } => b2r_local119,", "    }"]},
    KFn{True{}, [], "suffix_total_count", [Member{"p", [], ["SuffixPlan"], ""}], "u64", Some{"suffix_total_count_fits"}, "suffix_total_count", ["    match p {", "        SuffixPlan { kept_count: b2r_local121, kept_cost: b2r_local122, dropped_count: b2r_local123 } => b2r_local121 + b2r_local123,", "    }"]},
    KFn{True{}, [], "img_kept_count", [Member{"p", [], ["ImgKeepPlan"], ""}], "u64", None{}, "img_kept_count", ["    match p {", "        ImgKeepPlan { kept_count: b2r_local124, kept_bytes: b2r_local125, dropped_count: b2r_local126 } => b2r_local124,", "    }"]},
    KFn{True{}, [], "img_kept_bytes", [Member{"p", [], ["ImgKeepPlan"], ""}], "u64", None{}, "img_kept_bytes", ["    match p {", "        ImgKeepPlan { kept_count: b2r_local127, kept_bytes: b2r_local128, dropped_count: b2r_local129 } => b2r_local128,", "    }"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn nat_div_go(p: PairNatNat) -> u64", "    ensures def_eq { result ≡ specs.Nat_div_go (p) }", "{", "    match p {", "        PairNatNat { fst: b2r_local130, snd: b2r_local131 } => b2r_local130,", "    }", "}", "", "#[total]", "pub fn nat_div(a: u64, b: u64) -> u64", "    ensures def_eq { result ≡ specs.Nat_div (a) (b) }", "{", "    nat_div_go(if b == 0u64 {", "        PairNatNat { fst: 0u64, snd: a }", "    } else {", "        PairNatNat { fst: a / b, snd: a % b }", "    })", "}", "", "#[total]", "pub fn plan_clip(text_len: u64, max_len: u64, marker_len: u64) -> ClipPlan", "    ensures def_eq { result ≡ specs.plan_clip (text_len) (max_len) (marker_len) }", "{", "    {", "        let b2r_local18 = max_len.saturating_sub(marker_len);", "        {", "            let b2r_local19 = nat_div(b2r_local18, 2u64);", "            {", "                let b2r_local20 = b2r_local18.saturating_sub(b2r_local19);", "                if text_len <= max_len {", "                    ClipPlan::ClipUnchanged", "                } else {", "                    if max_len <= marker_len {", "                        ClipPlan::ClipSlices(0u64, 0u64, max_len)", "                    } else {", "                        ClipPlan::ClipSlices(b2r_local20, b2r_local19, marker_len)", "                    }", "                }", "            }", "        }", "    }", "}", "", "#[total]", "pub fn clip_plan_len(plan: ClipPlan, text_len: u64) -> u64", "    requires fits { specs.clip_plan_len_fits (plan) (text_len) ≡ true }", "    ensures def_eq { result ≡ specs.clip_plan_len (plan) (text_len) }", "{", "    match plan {", "        ClipPlan::ClipUnchanged => text_len,", "        ClipPlan::ClipSlices(b2r_local21, b2r_local22, b2r_local23) => (b2r_local21 + b2r_local22) + b2r_local23,", "    }", "}", "", "#[total]", "pub fn is_bridge_discoverable(exp: ToolExposure) -> bool", "    ensures def_eq { result ≡ specs.is_bridge_discoverable (exp) }", "{", "    match exp {", "        ToolExposure::ExpDirect => true,", "        ToolExposure::ExpSearch => true,", "        ToolExposure::ExpHidden => false,", "    }", "}", "", "#[total]", "pub fn cap_siblings(count: u64, cap: u64) -> u64", "    ensures def_eq { result ≡ specs.cap_siblings (count) (cap) }", "{", "    { let (x, y) = (count, cap); if x <= y { x } else { y } }", "}", "", "#[total]", "pub fn suffix_kept_cost(p: SuffixPlan) -> u64", "    ensures def_eq { result ≡ specs.suffix_kept_cost (p) }", "{", "    match p {", "        SuffixPlan { kept_count: b2r_local118, kept_cost: b2r_local119, dropped_count: b2r_local120 } => b2r_local119,", "    }", "}", "", "#[total]", "pub fn suffix_total_count(p: SuffixPlan) -> u64", "    requires fits { specs.suffix_total_count_fits (p) ≡ true }", "    ensures def_eq { result ≡ specs.suffix_total_count (p) }", "{", "    match p {", "        SuffixPlan { kept_count: b2r_local121, kept_cost: b2r_local122, dropped_count: b2r_local123 } => b2r_local121 + b2r_local123,", "    }", "}", "", "#[total]", "pub fn img_kept_count(p: ImgKeepPlan) -> u64", "    ensures def_eq { result ≡ specs.img_kept_count (p) }", "{", "    match p {", "        ImgKeepPlan { kept_count: b2r_local124, kept_bytes: b2r_local125, dropped_count: b2r_local126 } => b2r_local124,", "    }", "}", "", "#[total]", "pub fn img_kept_bytes(p: ImgKeepPlan) -> u64", "    ensures def_eq { result ≡ specs.img_kept_bytes (p) }", "{", "    match p {", "        ImgKeepPlan { kept_count: b2r_local127, kept_bytes: b2r_local128, dropped_count: b2r_local129 } => b2r_local128,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), kernel_1())

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["nat_list_len", "pass_rank", "select_compaction_pass", "can_collapse_const_union", "can_narrow_root_branch", "should_preserve_verbatim", "compute_history_budget", "suffix_fit_cons", "plan_suffix_fit", "image_keep_cons", "plan_image_keep", "plan_tool_ref_count", "Nat_div_go", "Nat_div", "plan_clip", "clip_plan_len", "is_bridge_discoverable", "cap_siblings", "suffix_kept_cost", "suffix_total_count", "img_kept_count", "img_kept_bytes"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
