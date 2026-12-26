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


# Laws (spliced after syntax.bend): src/laws.rt against LAWS.bend.
# One tree on each side prints the exact text and reads back as itself, and gives the
# proposition over an abstract table `ops: Ops`, so that a law which is true by
# computing cannot stand for another one.

# --- src/laws.rt: claims over the terms of syntax.bend. A run of blanks counts as one. ---

type Cl is Data:
  CEq{l: T, r: T}
  CNe{l: T, r: T}
  COr{a: Cl, b: Cl}
  CPa{c: Cl}
type Law is Data:
  LClaim{c: Cl}
  LFor{vs: List<&2, String>, ty: String, rest: Law}
  LCond{c: Cl, rest: Law}
type RtLaw is Data:
  RtLaw{name: String, label: Maybe<&2, String>, body: Law}

def cat(xs: List<&2, String>) -> String:
  String.concat(xs)
def show_cl(c: Cl) -> String:
  match c:
    case CEq{l, r}: show_to(l, String.append(" ≡ ", show_to(r, "")))
    case CNe{l, r}: show_to(l, String.append(" ≢ ", show_to(r, "")))
    case COr{a, b}: cat([show_cl(a), " ⊎ ", show_cl(b)])
    case CPa{u}: cat(["(", show_cl(u), ")"])
def show_law(l: Law) -> String:
  match l:
    case LClaim{c}: show_cl(c)
    case LFor{vs, ty, rest}: cat(["(", String.join(vs, " "), " : ", ty, ") → ", show_law(rest)])
    case LCond{c, rest}: cat([show_cl(c), " → ", show_law(rest)])
def show_label(l: Maybe<&2, String>) -> String:
  match l:
    case None{}: ""
    case Some{s}: String.append(s, " ")
def show_rt(r: RtLaw) -> String:
  RtLaw{name, label, body} = r
  cat(["#[total] pub fn ", name, "() ensures ", show_label(label), "{ ", show_law(body), " } {} "])
def one_blank(s: String, +after: Bool) -> String:
  match s after:
    case SNil{} _: ""
    case SCon{' ', r} True{}: one_blank(r, True{})
    case SCon{' ', r} False{}: SCon{' ', one_blank(r, True{})}
    case SCon{'\n', r} True{}: one_blank(r, True{})
    case SCon{'\n', r} False{}: SCon{' ', one_blank(r, True{})}
    case SCon{c, r} _: SCon{c, one_blank(r, False{})}

# A character of a text is below 2^32: the crate table keeps only 32 bits of it.
def is_char_code(t: T) -> Bool:
  match t:
    case Pa{u}: is_char_code(u)
    case Nu{s}: Nat.is_le(String.length(s), 9n)
    case _: False{}
def is_scon(f: T) -> Bool:
  match f:
    case Pa{u}: is_scon(u)
    case Nm{s}: str_in(s, ["SCon", "specs.SCon"])
    case _: False{}
def chars_fit(t: T) -> Bool:
  match t:
    case Ap{+f, +x}: Bool.and(Bool.or(Bool.not(is_scon(f)), is_char_code(x)), Bool.and(chars_fit(f), chars_fit(x)))
    case Pa{u}: chars_fit(u)
    case Op{_, x, y}: Bool.and(chars_fit(x), chars_fit(y))
    case Nm{_}: True{}
    case Nu{_}: True{}
    case _: False{}
def side_reads(+t: T) -> Bool:
  Bool.and(chars_fit(t), reads(t, Level{1n}, False{}, False{}))
def claim_reads(c: Cl, +alone: Bool) -> Bool:
  match c:
    case CEq{l, r}: Bool.and(side_reads(l), side_reads(r))
    case CNe{l, r}: Bool.and(side_reads(l), side_reads(r))
    case COr{a, b}: Bool.and(alone, Bool.and(claim_reads(a, False{}), claim_reads(b, False{})))
    case CPa{u}: claim_reads(u, True{})
def are_names(+xs: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, xs)), List.all(&2, String, x => is_name(x), xs))
def law_reads(l: Law) -> Bool:
  match l:
    case LClaim{c}: claim_reads(c, True{})
    case LFor{+vs, ty, rest}: Bool.and(are_names(vs), Bool.and(is_type(ty), law_reads(rest)))
    case LCond{c, rest}: Bool.and(claim_reads(c, True{}), law_reads(rest))
def is_rt_law(r: RtLaw) -> Bool:
  RtLaw{name, label, body} = r
  Bool.and(Bool.and(is_name(name), Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, s => is_name(s), label), True{})), law_reads(body))

# --- All of src/laws.rt: notes, imports and laws (after the items of contracts.bend) ---
# A name that a law uses has to mean what it means in the specification of this crate. So
# only that one is imported, with no other name for anything, and the pinned modules.

type Part is Data:
  Note{s: String}
  Uses{imp: Imp}
  Specs{crate: String, rows: List<&2, List<&2, String>>}
  Has{k: KItem}
def show_rows(rs: List<&2, List<&2, String>>) -> List<&2, String>:
  match rs:
    case Nil{}: ["};", ""]
    case r <> Nil{}: String.append("        ", String.join(r, ", ")) <> ["};", ""]
    case r <> q: cat(["        ", String.join(r, ", "), ","]) <> show_rows(q)
def show_part(p: Part) -> List<&2, String>:
  match p:
    case Note{s}: [s]
    case Uses{imp}: [cat(["ghost { ", show_imp(imp), " };"])]
    case Specs{crate, rows}: "ghost {" <> cat(["    from Rattle.", crate, ".specs use"]) <> show_rows(rows)
    case Has{k}: show_kitem(k)
def show_parts(ps: List<&2, Part>) -> List<&2, String>:
  match ps:
    case Nil{}: []
    case p <> r: List.append(&2, String, show_part(p), show_parts(r))
def part_ok(p: Part, +crate: String) -> Bool:
  match p:
    case Note{+s}: Bool.or(String.eq(s, ""), is_note(s))
    case Uses{imp}: imp_is_pinned(imp)
    case Specs{c, rows}: Bool.and(String.eq(c, crate), List.all(&2, List<&2, String>, r => all_names(r), rows))
    case Has{KLaw{note, rust, label, claim}}: law_ok(note, rust, label, claim)
    case Has{_}: False{}
def laws_in(ps: List<&2, Part>) -> List<&2, KItem>:
  match ps:
    case Nil{}: []
    case Has{k} <> r: k <> laws_in(r)
    case _ <> r: laws_in(r)
def all_parts_ok(ps: List<&2, Part>, +crate: String) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> r: Bool.and(part_ok(p, crate), all_parts_ok(r, crate))
def parts_ok(+ps: List<&2, Part>, crate: String) -> Bool:
  Bool.and(no_dups(rust_names(laws_in(ps))), all_parts_ok(ps, crate))
# The text of a law in a file, with one blank for many.
def law_text(ks: List<&2, KItem>, +name: String) -> String:
  match ks:
    case Nil{}: ""
    case KLaw{_, +rust, label, claim} <> r:
      Bool.pick(String, String.eq(rust, name), one_blank(unlines(show_kitem(KLaw{[], rust, label, claim})), False{}), law_text(r, name))
    case _ <> r: law_text(r, name)

# --- specs/Lib.antt: imports and `pub data` blocks, with other lines checked not to hide either ---

type SpecPart is Data:
  SImp{imp: Imp}
  SData{d: DataDecl}
  SMut{ds: List<&2, DataDecl>}
  SOther{line: String}
def show_spec_part(p: SpecPart) -> List<&2, String>:
  match p:
    case SImp{imp}: [show_imp(imp)]
    case SData{d}: show_data(d, "")
    case SMut{ds}: "mutual" <> show_mut_datas(ds, True{})
    case SOther{line}: [line]
def show_spec_parts(ps: List<&2, SpecPart>) -> List<&2, String>:
  match ps:
    case Nil{}: []
    case p <> r: List.append(&2, String, show_spec_part(p), show_spec_parts(r))
def trim_sp(s: String) -> String:
  match s:
    case SCon{' ', r}: trim_sp(r)
    case _: s
def plain_spec_chars(s: String, +dash: Bool) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}:
      match c:
        case '\n': False{}
        case '\r': False{}
        case '\t': False{}
        case '{': False{}
        case '}': False{}
        case '-': Bool.pick(Bool, dash, False{}, plain_spec_chars(r, True{}))
        case _: plain_spec_chars(r, False{})
def is_reserved_go(t: String) -> Bool:
  match t:
    case SCon{'d', r}: String.starts_with(r, "ata ")
    case SCon{'a', r}: String.starts_with(r, "xiom ")
    case SCon{'m', +r}: Bool.or(String.eq(r, "utual"), Bool.or(String.starts_with(r, "utual "), String.starts_with(r, "odule ")))
    case SCon{'f', r}: String.starts_with(r, "rom ")
    case SCon{'u', r}: String.starts_with(r, "se ")
    case SCon{'i', r}: String.starts_with(r, "mport ")
    case SCon{'o', r}: String.starts_with(r, "pen ")
    case SCon{'p', +r}:
      Bool.and(String.starts_with(r, "ub "),
        Bool.or(String.starts_with(trim_sp(String.drop(r, 3n)), "data "),
                String.starts_with(trim_sp(String.drop(r, 3n)), "axiom ")))
    case _: False{}
def is_reserved_spec_line(s: String) -> Bool:
  is_reserved_go(trim_sp(s))
def spec_part_ok(p: SpecPart) -> Bool:
  match p:
    case SImp{imp}: imp_is_pinned(imp)
    case SData{_}: True{}
    case SMut{_}: True{}
    case SOther{+line}: Bool.and(plain_spec_chars(line, False{}), Bool.not(is_reserved_spec_line(line)))
def spec_part_datas(ps: List<&2, SpecPart>) -> List<&2, DataDecl>:
  match ps:
    case Nil{}: Nil{}
    case SData{d} <> r: d <> spec_part_datas(r)
    case SMut{ds} <> r: List.append(&2, DataDecl, ds, spec_part_datas(r))
    case _ <> r: spec_part_datas(r)
def all_spec_parts_ok(ps: List<&2, SpecPart>) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> r: Bool.and(spec_part_ok(p), all_spec_parts_ok(r))
def ctor_decl_ok(c: CtorDecl) -> Bool:
  CtorDecl{cn, fs, res} = c
  Bool.and(is_name(cn), Bool.and(is_name(res), List.all(&2, String, f => is_type(f), fs)))
def data_decl_ok(d: DataDecl) -> Bool:
  DataDecl{+name, +cs} = d
  Bool.and(is_name(name), Bool.and(data_return_ok(DataDecl{name, cs}), List.all(&2, CtorDecl, c => ctor_decl_ok(c), cs)))
def spec_parts_ok(+ps: List<&2, SpecPart>) -> Bool:
  +ds = spec_part_datas(ps)
  Bool.and(all_spec_parts_ok(ps),
    Bool.and(List.all(&2, DataDecl, d => data_decl_ok(d), ds),
      no_dups("Bool" <> "ℕ" <> List.append(&2, String, all_data_names(ds), "true" <> "false" <> all_ctor_names(ds)))))

# --- LAWS.bend: a tree with each blank of the text ---

type Sep is Data:
  Em{}
  Sp{n: Nat}
  Nl{n: Nat}
def spaces(n: Nat) -> String:
  match n:
    case 0n: ""
    case 1n+p: String.append(" ", spaces(p))

def show_sep(s: Sep) -> String:
  match s:
    case Em{}: ""
    case Sp{n}: spaces(n)
    case Nl{n}: String.append("\n", spaces(n))
type BQ is Data:
  BQ0{}
  BQ1{}
  BQ2{}

def show_bq(q: BQ) -> String:
  match q:
    case BQ0{}: "-"
    case BQ1{}: ""
    case BQ2{}: "+"

def show_tpls(ts: List<&2, String>) -> String:
  match ts:
    case Nil{}: ""
    case t <> Nil{}: cat(["~", t, ","])
    case t <> r: cat(["~", t, ", ", show_tpls(r)])

# Term and argument list nodes combined to avoid mutual recursion in Bend.
type BT is Data:
  BVar{s: String}
  BNat{s: String}
  BStr{s: String}
  BSucc{x: BT}
  BCons{h: BT, s1: Sep, s2: Sep, t: BT}
  BCon{name: String, args: BT}
  BCall{name: String, tpls: List<&2, String>, args: BT}
  BList{items: BT}
  BTNil{}
  BTOne{pre: Sep, x: BT}
  BTMore{pre: Sep, x: BT, rest: BT}

def show_bt(t: BT) -> String:
  match t:
    case BVar{s}: s
    case BNat{s}: cat([s, "n"])
    case BStr{s}: cat(["\"", s, "\""])
    case BSucc{x}: cat(["1n+", show_bt(x)])
    case BCons{h, s1, s2, tl}: cat([show_bt(h), show_sep(s1), "<>", show_sep(s2), show_bt(tl)])
    case BCon{name, args}: cat([name, "{", show_bt(args), "}"])
    case BCall{name, tpls, args}: cat([name, "(", show_tpls(tpls), show_bt(args), ")"])
    case BList{items}: cat(["[", show_bt(items), "]"])
    case BTNil{}: ""
    case BTOne{pre, x}: cat([show_sep(pre), show_bt(x)])
    case BTMore{pre, x, rest}: cat([show_sep(pre), show_bt(x), ",", show_bt(rest)])

type BProp is Data:
  BPEq{s0: Sep, l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String, s5: Sep}
  BPNe{s0: Sep, l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String, s5: Sep}
  BPAnd{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrBar{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrCall{a: BProp, s1: Sep, b: BProp}
  BPPred{name: String, args: BT}

def show_bprop(p: BProp) -> String:
  match p:
    case BPEq{s0, l, s1, s2, r, s3, s4, ty, s5}:
      cat(["{", show_sep(s0), show_bt(l), show_sep(s1), "==", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, show_sep(s5), "}"])
    case BPNe{s0, l, s1, s2, r, s3, s4, ty, s5}:
      cat(["{", show_sep(s0), show_bt(l), show_sep(s1), "!=", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, show_sep(s5), "}"])
    case BPAnd{a, s1, s2, b}: cat([show_bprop(a), show_sep(s1), "&", show_sep(s2), show_bprop(b)])
    case BPOrBar{a, s1, s2, b}: cat([show_bprop(a), show_sep(s1), "|", show_sep(s2), show_bprop(b)])
    case BPOrCall{a, s1, b}: cat(["Or(", show_bprop(a), ",", show_sep(s1), show_bprop(b), ")"])
    case BPPred{name, args}: cat([name, "(", show_bt(args), ")"])

type BLaw is Data:
  BLawEnd{lead: Sep, prop: BProp}
  BLawForVal{q: BQ, name: String, ty: String, rest: BLaw}
  BLawForProp{q: BQ, name: String, prop: BProp, rest: BLaw}

def show_blaw(b: BLaw) -> String:
  match b:
    case BLawEnd{lead, prop}: cat([show_sep(lead), show_bprop(prop)])
    case BLawForVal{q, name, ty, rest}: cat(["  for ", show_bq(q), name, ": ", ty, "\n", show_blaw(rest)])
    case BLawForProp{q, name, prop, rest}: cat(["  for ", show_bq(q), name, ": ", show_bprop(prop), "\n", show_blaw(rest)])

type BendLaw is Data:
  BendLaw{name: String, body: BLaw}

def show_bend(b: BendLaw) -> String:
  match b:
    case BendLaw{name, body}: cat(["law ", name, ":\n", show_blaw(body)])

def is_id_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, Chr{95})))

def is_bend_rest(s: String, +dot: Bool) -> Bool:
  match s:
    case SNil{}: Bool.not(dot)
    case SCon{+c, r}:
      Bool.and(Bool.or(is_id_char(c), Bool.and(Bool.not(dot), Char.is_eq(c, '.'))), is_bend_rest(r, Char.is_eq(c, '.')))

def is_bend_name(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, r}: Bool.and(Char.is_alpha(c), is_bend_rest(r, False{}))

def is_gap(s: Sep) -> Bool:
  match s:
    case Em{}: False{}
    case Sp{n}: Nat.is_gt(n, 0n)
    case Nl{_}: True{}

def pat_reads(t: T, +at: Nat) -> Bool:
  match t:
    case Nm{s}: is_name(s)
    case Pa{u}: pat_reads(u, 0n)
    case Ap{f, x}: Bool.and(Nat.is_le(at, 7n), Bool.and(pat_reads(f, 7n), pat_reads(x, 8n)))
    case _: False{}

def lim_eq_reads(e: Eq) -> Bool:
  Eq{lhs, rhs} = e
  Bool.and(pat_reads(lhs, 7n), side_reads(rhs))

# The same lines that the file proof printed, not a second copy of an equation.
def spec_line(lines: List<&2, String>, n: Nat) -> String:
  match lines n:
    case Nil{} _: ""
    case s <> _ 0n: s
    case _ <> rest 1n+p: spec_line(rest, p)

def are_bend_names(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(is_bend_name(x), are_bend_names(r))

# Type text without (), {}, `:`, `->`, `|` or line breaks cannot hide a condition.
def is_type_rest(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{+c, r}:
      Bool.and(
        Bool.or(is_id_char(c), Bool.or(Char.is_eq(c, '.'), Bool.or(Char.is_eq(c, ' '), Bool.or(Char.is_eq(c, ','),
        Bool.or(Char.is_eq(c, '&'), Bool.or(Char.is_eq(c, '<'), Char.is_eq(c, '>'))))))),
        is_type_rest(r))

def is_bend_type(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{43}, +r}:
      Bool.and(Bool.or(String.starts_with(r, "List<"), String.starts_with(r, "Maybe<")), is_type_rest(r))
    case SCon{c, r}: Bool.and(Char.is_alpha(c), is_type_rest(r))

def is_plain(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{+c, r}:
      Bool.and(Bool.not(Bool.or(Char.is_eq(c, Chr{34}), Bool.or(Char.is_eq(c, Chr{92}), Char.is_eq(c, Chr{10})))), is_plain(r))

def are_items(t: BT) -> Bool:
  match t:
    case BTNil{}: True{}
    case BTOne{_, _}: True{}
    case BTMore{_, _, _}: True{}
    case _: False{}

def is_empty(t: BT) -> Bool:
  match t:
    case BTNil{}: True{}
    case _: False{}

def is_cons(t: BT) -> Bool:
  match t:
    case BCons{_, _, _, _}: True{}
    case _: False{}

def is_atom(+t: BT) -> Bool:
  Bool.not(Bool.or(are_items(t), is_cons(t)))

def bt_reads(t: BT) -> Bool:
  match t:
    case BVar{s}: is_bend_name(s)
    case BNat{s}: is_number(s)
    case BStr{s}: is_plain(s)
    case BSucc{+x}: Bool.and(is_atom(x), bt_reads(x))
    case BCons{+h, _, _, +tl}: Bool.and(Bool.and(is_atom(h), bt_reads(h)), Bool.and(Bool.not(are_items(tl)), bt_reads(tl)))
    case BCon{name, +args}: Bool.and(is_bend_name(name), Bool.and(are_items(args), bt_reads(args)))
    case BCall{name, tpls, +args}: Bool.and(Bool.and(is_bend_name(name), are_bend_names(tpls)), Bool.and(are_items(args), bt_reads(args)))
    case BList{+items}: Bool.and(are_items(items), bt_reads(items))
    case BTNil{}: True{}
    case BTOne{_, +x}: Bool.and(Bool.not(are_items(x)), bt_reads(x))
    case BTMore{_, +x, +rest}:
      Bool.and(Bool.and(Bool.not(are_items(x)), bt_reads(x)),
      Bool.and(Bool.and(are_items(rest), Bool.not(is_empty(rest))), bt_reads(rest)))

def is_operand(p: BProp) -> Bool:
  match p:
    case BPAnd{_, _, _, _}: False{}
    case BPOrBar{_, _, _, _}: False{}
    case _: True{}

def bprop_reads(p: BProp) -> Bool:
  match p:
    case BPEq{_, +l, _, _, +r, _, _, ty, _}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(Bool.not(are_items(l)), bt_reads(l)), Bool.and(Bool.not(are_items(r)), bt_reads(r))))
    case BPNe{_, +l, _, _, +r, _, _, ty, _}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(Bool.not(are_items(l)), bt_reads(l)), Bool.and(Bool.not(are_items(r)), bt_reads(r))))
    case BPAnd{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrBar{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrCall{a, _, b}: Bool.and(bprop_reads(a), bprop_reads(b))
    case BPPred{+name, +args}:
      Bool.and(Bool.and(is_bend_name(name), Bool.not(String.eq(name, "Or"))), Bool.and(are_items(args), bt_reads(args)))

def blaw_reads(b: BLaw) -> Bool:
  match b:
    case BLawEnd{lead, prop}: Bool.and(is_gap(lead), bprop_reads(prop))
    case BLawForVal{_, name, ty, rest}: Bool.and(Bool.and(is_bend_name(name), is_bend_type(ty)), blaw_reads(rest))
    case BLawForProp{_, name, prop, rest}: Bool.and(Bool.and(is_bend_name(name), bprop_reads(prop)), blaw_reads(rest))

def is_bend_law(b: BendLaw) -> Bool:
  match b:
    case BendLaw{name, body}: Bool.and(is_bend_name(name), blaw_reads(body))

# --- Values. The crate table that follows says what Ops, Ty and El are. ---

type Val<-Ty: Data, -El: Ty -> Type> is Data:
  Val{t: Ty, -v: El(t)}

type Bind<-Ty: Data, -El: Ty -> Type> is Data:
  Bind{k: String, v: Val<Ty, El>}
def bad_prop(loose: Bool) -> Type:
  match loose:
    case True{}: Unit
    case False{}: Empty
def guard_prop(ok: Bool, loose: Bool, T: Type) -> Type:
  match ok:
    case True{}: T
    case False{}: bad_prop(loose)

def look_env(-Ty: Data, -El: Ty -> Type, env: List<&2, Bind<Ty, El>>, +s: String) -> Maybe<&2, Val<Ty, El>>:
  match env:
    case Nil{}: None{}
    case Bind{k, v} <> r: Bool.pick(Maybe<&2, Val<Ty, El>>, String.eq(k, s), Some{v}, look_env(Ty, El, r, s))
# Proof-carrying pair for records with an erased invariant (e.g. Booking).
type EPair<-A: Type, -B: Type> is Type:
  EPair{-wit: A, val: B}

def epair(-A: Type, -B: Type) -> Type:
  EPair<A, B>

def epair_val(-A: Type, -B: Type, p: EPair<A, B>) -> B:
  match p:
    case EPair{w, v}: v

type LV<-A: Data, -N: Data> is Data:
  LBad{}
  LNum{-n: N}
  LBoo{-b: Bool}
  LVal{v: A}


def spec_parts_0() -> List<&2, SpecPart>:
  [
    SImp{ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}},
    SImp{ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}},
    SImp{ImpFrom{"Prim.Native.Nat", ["◌-◌"]}},
    SImp{ImpFrom{"RattleGenerated.Prelude", ["◌/◌", "◌%◌"]}},
    SImp{ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}},
    SOther{""},
    SOther{"abbrev pub str_eq : List ℕ → List ℕ → Bool"},
    SOther{"str_eq a b = text_eq a b"},
    SOther{""},
    SOther{"abbrev pub str_is_empty : List ℕ → Bool"},
    SOther{"str_is_empty [] = true"},
    SOther{"str_is_empty (_ ∷ _) = false"},
    SOther{""},
    SData{DataDecl{"NatList", [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}]}},
    SOther{""},
    SData{DataDecl{"PassId", [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}]}},
    SOther{""},
    SData{DataDecl{"SchemaKwClass", [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}]}},
    SOther{""},
    SData{DataDecl{"SuffixPlan", [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}]}},
    SOther{""},
    SData{DataDecl{"ImgKeepPlan", [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}]}},
    SOther{""},
    SData{DataDecl{"ClipPlan", [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}]}},
    SOther{""},
    SData{DataDecl{"ToolExposure", [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}]}},
    SOther{""},
    SData{DataDecl{"PairNatNat", [CtorDecl{"TupleNatNat", ["ℕ", "ℕ"], "PairNatNat"}]}},
    SOther{""},
    SOther{"abbrev pub b2r_size_NatList : NatList → ℕ"},
    SOther{"b2r_size_NatList NatNil = 1"},
    SOther{"b2r_size_NatList (NatCons _ child1) = 1 + (b2r_size_NatList child1)"},
    SOther{""},
    SOther{"abbrev pub nat_list_len : NatList → ℕ"},
    SOther{"nat_list_len NatNil = 0"},
    SOther{"nat_list_len (NatCons b2r_local0 b2r_local1) = (((nat_list_len (b2r_local1))) + (1))"},
    SOther{""},
    SOther{"abbrev pub nat_list_len_fits : NatList → Bool"},
    SOther{"nat_list_len_fits NatNil = true"},
    SOther{"nat_list_len_fits (NatCons b2r_local0 b2r_local1) = (((nat_list_len_fits (b2r_local1))) && ((ltb ((((nat_list_len (b2r_local1))) + (1))) (18446744073709551616))))"},
    SOther{""},
    SOther{"unfoldable pub pass_rank : PassId → ℕ"},
    SOther{"pass_rank p = (elim (p) [ Pass1 ↦ 1 | Pass2 ↦ 2 | Pass3 ↦ 3 ])"},
    SOther{""},
    SOther{"unfoldable pub select_compaction_pass : ℕ → ℕ → ℕ → PassId"},
    SOther{"select_compaction_pass pass1_size pass2_size max_size = (cond ((leb (pass1_size) (max_size))) (Pass1) ((cond ((leb (pass2_size) (max_size))) (Pass2) (Pass3))))"},
    SOther{""},
    SOther{"unfoldable pub can_collapse_const_union : ℕ → Bool → Bool → Bool → Bool → Bool"},
    SOther{"can_collapse_const_union branch_count all_const has_duplicates has_existing_enum has_dual_union = (let b2r_local2 = (leb (2) (branch_count)) in (let b2r_local3 = ((all_const) && ((((not (has_duplicates))) && ((((not (has_existing_enum))) && ((not (has_dual_union)))))))) in ((b2r_local2) && (b2r_local3))))"},
    SOther{""},
    SOther{"unfoldable pub can_narrow_root_branch : Bool → Bool → Bool → Bool"},
    SOther{"can_narrow_root_branch additional_props_is_true has_recursive_uneval_props has_id_keyword = ((additional_props_is_true) && ((((not (has_recursive_uneval_props))) && ((not (has_id_keyword))))))"},
    SOther{""},
    SOther{"unfoldable pub should_preserve_verbatim : SchemaKwClass → Bool"},
    SOther{"should_preserve_verbatim kw = (elim (kw) [ KwLiteral ↦ true | KwStructural ↦ false | KwSchemaMap ↦ false | KwConstraint ↦ false | KwAnnotation ↦ false | KwOther ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub compute_history_budget : ℕ → ℕ → ℕ → ℕ"},
    SOther{"compute_history_budget total_cap reserved_overhead floor_cap = (let b2r_local5 : ℕ = ((total_cap) - (reserved_overhead)) in (let b2r_local6 = (cond ((ltb (b2r_local5) (floor_cap))) (floor_cap) (b2r_local5)) in (min (total_cap) (b2r_local6))))"},
    SOther{""},
    SOther{"unfoldable pub suffix_fit_cons : SuffixPlan → ℕ → SuffixPlan"},
    SOther{"suffix_fit_cons rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (MkSuffixPlan (((b2r_local7) + (1))) (((head) + (b2r_local8))) (b2r_local9)) ])"},
    SOther{""},
    SOther{"abbrev pub suffix_fit_cons_fits : SuffixPlan → ℕ → Bool"},
    SOther{"suffix_fit_cons_fits rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (((ltb (((b2r_local7) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local8))) (18446744073709551616)))) ])"},
    SOther{""},
    SOther{"abbrev pub plan_suffix_fit : NatList → ℕ → SuffixPlan"},
    SOther{"plan_suffix_fit NatNil budget = (MkSuffixPlan (0) (0) (0))"},
    SOther{"plan_suffix_fit (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((suffix_fit_cons ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))) ((MkSuffixPlan (0) (0) ((((nat_list_len (b2r_local11))) + (1))))))"},
    SOther{""},
    SOther{"abbrev pub plan_suffix_fit_fits : NatList → ℕ → Bool"},
    SOther{"plan_suffix_fit_fits NatNil budget = true"},
    SOther{"plan_suffix_fit_fits (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((((plan_suffix_fit_fits (b2r_local11) (((budget) - (b2r_local10))))) && ((suffix_fit_cons_fits ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))))) ((((nat_list_len_fits (b2r_local11))) && ((ltb ((((nat_list_len (b2r_local11))) + (1))) (18446744073709551616))))))"},
    SOther{""},
    SOther{"unfoldable pub image_keep_cons : ImgKeepPlan → ℕ → ImgKeepPlan"},
    SOther{"image_keep_cons rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (MkImgKeepPlan (((b2r_local12) + (1))) (((head) + (b2r_local13))) (b2r_local14)) ])"},
    SOther{""},
    SOther{"abbrev pub image_keep_cons_fits : ImgKeepPlan → ℕ → Bool"},
    SOther{"image_keep_cons_fits rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (((ltb (((b2r_local12) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local13))) (18446744073709551616)))) ])"},
    SOther{""},
    SOther{"abbrev pub plan_image_keep : NatList → ℕ → ℕ → ImgKeepPlan"},
    SOther{"plan_image_keep NatNil max_count max_bytes = (MkImgKeepPlan (0) (0) (0))"},
    SOther{"plan_image_keep (NatCons b2r_local15 b2r_local16) zero max_bytes = (MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))"},
    SOther{"plan_image_keep (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((image_keep_cons ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))) ((MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))))"},
    SOther{""},
    SOther{"abbrev pub plan_image_keep_fits : NatList → ℕ → ℕ → Bool"},
    SOther{"plan_image_keep_fits NatNil max_count max_bytes = true"},
    SOther{"plan_image_keep_fits (NatCons b2r_local15 b2r_local16) zero max_bytes = (((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))"},
    SOther{"plan_image_keep_fits (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((((plan_image_keep_fits (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) && ((image_keep_cons_fits ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))))) ((((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))))"},
    SOther{""},
    SOther{"unfoldable pub plan_tool_ref_count : ℕ → ℕ → ℕ → ℕ"},
    SOther{"plan_tool_ref_count item_count max_total footer_reserve = (min (item_count) (((max_total) - (footer_reserve))))"},
    SOther{""},
    SOther{"unfoldable pub Nat_div_go : PairNatNat → ℕ"},
    SOther{"Nat_div_go p = (elim (p) [ TupleNatNat b2r_local130 b2r_local131 ↦ b2r_local130 ])"},
    SOther{""},
    SOther{"unfoldable pub Nat_div : ℕ → ℕ → ℕ"},
    SOther{"Nat_div a b = (Nat_div_go ((cond ((eqb (b) (0))) ((TupleNatNat (0) (a))) ((TupleNatNat (((a) / (b))) (((a) % (b))))))))"},
    SOther{""},
    SOther{"unfoldable pub plan_clip : ℕ → ℕ → ℕ → ClipPlan"},
    SOther{"plan_clip text_len max_len marker_len = (let b2r_local18 : ℕ = ((max_len) - (marker_len)) in (let b2r_local19 = (Nat_div (b2r_local18) (2)) in (let b2r_local20 : ℕ = ((b2r_local18) - (b2r_local19)) in (cond ((leb (text_len) (max_len))) (ClipUnchanged) ((cond ((leb (max_len) (marker_len))) ((ClipSlices (0) (0) (max_len))) ((ClipSlices (b2r_local20) (b2r_local19) (marker_len)))))))))"},
    SOther{""},
    SOther{"unfoldable pub clip_plan_len : ClipPlan → ℕ → ℕ"},
    SOther{"clip_plan_len plan text_len = (elim (plan) [ ClipUnchanged ↦ text_len | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ ((((b2r_local21) + (b2r_local22))) + (b2r_local23)) ])"},
    SOther{""},
    SOther{"abbrev pub clip_plan_len_fits : ClipPlan → ℕ → Bool"},
    SOther{"clip_plan_len_fits plan text_len = (elim (plan) [ ClipUnchanged ↦ true | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ (((ltb (((b2r_local21) + (b2r_local22))) (18446744073709551616))) && ((ltb (((((b2r_local21) + (b2r_local22))) + (b2r_local23))) (18446744073709551616)))) ])"},
    SOther{""},
    SOther{"unfoldable pub is_bridge_discoverable : ToolExposure → Bool"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use ◌-◌", "from RattleGenerated.Prelude use ◌/◌, ◌%◌", "from Prim.Native.Nat use zero, suc", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data NatList : Type 0 where", "  NatNil : NatList", "  NatCons : ℕ → NatList → NatList", "", "pub data PassId : Type 0 where", "  Pass1 : PassId", "  Pass2 : PassId", "  Pass3 : PassId", "", "pub data SchemaKwClass : Type 0 where", "  KwStructural : SchemaKwClass", "  KwSchemaMap : SchemaKwClass", "  KwLiteral : SchemaKwClass", "  KwConstraint : SchemaKwClass", "  KwAnnotation : SchemaKwClass", "  KwOther : SchemaKwClass", "", "pub data SuffixPlan : Type 0 where", "  MkSuffixPlan : ℕ → ℕ → ℕ → SuffixPlan", "", "pub data ImgKeepPlan : Type 0 where", "  MkImgKeepPlan : ℕ → ℕ → ℕ → ImgKeepPlan", "", "pub data ClipPlan : Type 0 where", "  ClipUnchanged : ClipPlan", "  ClipSlices : ℕ → ℕ → ℕ → ClipPlan", "", "pub data ToolExposure : Type 0 where", "  ExpDirect : ToolExposure", "  ExpSearch : ToolExposure", "  ExpHidden : ToolExposure", "", "pub data PairNatNat : Type 0 where", "  TupleNatNat : ℕ → ℕ → PairNatNat", "", "abbrev pub b2r_size_NatList : NatList → ℕ", "b2r_size_NatList NatNil = 1", "b2r_size_NatList (NatCons _ child1) = 1 + (b2r_size_NatList child1)", "", "abbrev pub nat_list_len : NatList → ℕ", "nat_list_len NatNil = 0", "nat_list_len (NatCons b2r_local0 b2r_local1) = (((nat_list_len (b2r_local1))) + (1))", "", "abbrev pub nat_list_len_fits : NatList → Bool", "nat_list_len_fits NatNil = true", "nat_list_len_fits (NatCons b2r_local0 b2r_local1) = (((nat_list_len_fits (b2r_local1))) && ((ltb ((((nat_list_len (b2r_local1))) + (1))) (18446744073709551616))))", "", "unfoldable pub pass_rank : PassId → ℕ", "pass_rank p = (elim (p) [ Pass1 ↦ 1 | Pass2 ↦ 2 | Pass3 ↦ 3 ])", "", "unfoldable pub select_compaction_pass : ℕ → ℕ → ℕ → PassId", "select_compaction_pass pass1_size pass2_size max_size = (cond ((leb (pass1_size) (max_size))) (Pass1) ((cond ((leb (pass2_size) (max_size))) (Pass2) (Pass3))))", "", "unfoldable pub can_collapse_const_union : ℕ → Bool → Bool → Bool → Bool → Bool", "can_collapse_const_union branch_count all_const has_duplicates has_existing_enum has_dual_union = (let b2r_local2 = (leb (2) (branch_count)) in (let b2r_local3 = ((all_const) && ((((not (has_duplicates))) && ((((not (has_existing_enum))) && ((not (has_dual_union)))))))) in ((b2r_local2) && (b2r_local3))))", "", "unfoldable pub can_narrow_root_branch : Bool → Bool → Bool → Bool", "can_narrow_root_branch additional_props_is_true has_recursive_uneval_props has_id_keyword = ((additional_props_is_true) && ((((not (has_recursive_uneval_props))) && ((not (has_id_keyword))))))", "", "unfoldable pub should_preserve_verbatim : SchemaKwClass → Bool", "should_preserve_verbatim kw = (elim (kw) [ KwLiteral ↦ true | KwStructural ↦ false | KwSchemaMap ↦ false | KwConstraint ↦ false | KwAnnotation ↦ false | KwOther ↦ false ])", "", "unfoldable pub compute_history_budget : ℕ → ℕ → ℕ → ℕ", "compute_history_budget total_cap reserved_overhead floor_cap = (let b2r_local5 : ℕ = ((total_cap) - (reserved_overhead)) in (let b2r_local6 = (cond ((ltb (b2r_local5) (floor_cap))) (floor_cap) (b2r_local5)) in (min (total_cap) (b2r_local6))))", "", "unfoldable pub suffix_fit_cons : SuffixPlan → ℕ → SuffixPlan", "suffix_fit_cons rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (MkSuffixPlan (((b2r_local7) + (1))) (((head) + (b2r_local8))) (b2r_local9)) ])", "", "abbrev pub suffix_fit_cons_fits : SuffixPlan → ℕ → Bool", "suffix_fit_cons_fits rest head = (elim (rest) [ MkSuffixPlan b2r_local7 b2r_local8 b2r_local9 ↦ (((ltb (((b2r_local7) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local8))) (18446744073709551616)))) ])", "", "abbrev pub plan_suffix_fit : NatList → ℕ → SuffixPlan", "plan_suffix_fit NatNil budget = (MkSuffixPlan (0) (0) (0))", "plan_suffix_fit (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((suffix_fit_cons ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))) ((MkSuffixPlan (0) (0) ((((nat_list_len (b2r_local11))) + (1))))))", "", "abbrev pub plan_suffix_fit_fits : NatList → ℕ → Bool", "plan_suffix_fit_fits NatNil budget = true", "plan_suffix_fit_fits (NatCons b2r_local10 b2r_local11) budget = (cond ((leb (b2r_local10) (budget))) ((((plan_suffix_fit_fits (b2r_local11) (((budget) - (b2r_local10))))) && ((suffix_fit_cons_fits ((plan_suffix_fit (b2r_local11) (((budget) - (b2r_local10))))) (b2r_local10))))) ((((nat_list_len_fits (b2r_local11))) && ((ltb ((((nat_list_len (b2r_local11))) + (1))) (18446744073709551616))))))", "", "unfoldable pub image_keep_cons : ImgKeepPlan → ℕ → ImgKeepPlan", "image_keep_cons rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (MkImgKeepPlan (((b2r_local12) + (1))) (((head) + (b2r_local13))) (b2r_local14)) ])", "", "abbrev pub image_keep_cons_fits : ImgKeepPlan → ℕ → Bool", "image_keep_cons_fits rest head = (elim (rest) [ MkImgKeepPlan b2r_local12 b2r_local13 b2r_local14 ↦ (((ltb (((b2r_local12) + (1))) (18446744073709551616))) && ((ltb (((head) + (b2r_local13))) (18446744073709551616)))) ])", "", "abbrev pub plan_image_keep : NatList → ℕ → ℕ → ImgKeepPlan", "plan_image_keep NatNil max_count max_bytes = (MkImgKeepPlan (0) (0) (0))", "plan_image_keep (NatCons b2r_local15 b2r_local16) zero max_bytes = (MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))", "plan_image_keep (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((image_keep_cons ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))) ((MkImgKeepPlan (0) (0) ((((nat_list_len (b2r_local16))) + (1))))))", "", "abbrev pub plan_image_keep_fits : NatList → ℕ → ℕ → Bool", "plan_image_keep_fits NatNil max_count max_bytes = true", "plan_image_keep_fits (NatCons b2r_local15 b2r_local16) zero max_bytes = (((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))", "plan_image_keep_fits (NatCons b2r_local15 b2r_local16) (suc b2r_local17) max_bytes = (cond ((leb (b2r_local15) (max_bytes))) ((((plan_image_keep_fits (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) && ((image_keep_cons_fits ((plan_image_keep (b2r_local16) (b2r_local17) (((max_bytes) - (b2r_local15))))) (b2r_local15))))) ((((nat_list_len_fits (b2r_local16))) && ((ltb ((((nat_list_len (b2r_local16))) + (1))) (18446744073709551616))))))", "", "unfoldable pub plan_tool_ref_count : ℕ → ℕ → ℕ → ℕ", "plan_tool_ref_count item_count max_total footer_reserve = (min (item_count) (((max_total) - (footer_reserve))))", "", "unfoldable pub Nat_div_go : PairNatNat → ℕ", "Nat_div_go p = (elim (p) [ TupleNatNat b2r_local130 b2r_local131 ↦ b2r_local130 ])", "", "unfoldable pub Nat_div : ℕ → ℕ → ℕ", "Nat_div a b = (Nat_div_go ((cond ((eqb (b) (0))) ((TupleNatNat (0) (a))) ((TupleNatNat (((a) / (b))) (((a) % (b))))))))", "", "unfoldable pub plan_clip : ℕ → ℕ → ℕ → ClipPlan", "plan_clip text_len max_len marker_len = (let b2r_local18 : ℕ = ((max_len) - (marker_len)) in (let b2r_local19 = (Nat_div (b2r_local18) (2)) in (let b2r_local20 : ℕ = ((b2r_local18) - (b2r_local19)) in (cond ((leb (text_len) (max_len))) (ClipUnchanged) ((cond ((leb (max_len) (marker_len))) ((ClipSlices (0) (0) (max_len))) ((ClipSlices (b2r_local20) (b2r_local19) (marker_len)))))))))", "", "unfoldable pub clip_plan_len : ClipPlan → ℕ → ℕ", "clip_plan_len plan text_len = (elim (plan) [ ClipUnchanged ↦ text_len | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ ((((b2r_local21) + (b2r_local22))) + (b2r_local23)) ])", "", "abbrev pub clip_plan_len_fits : ClipPlan → ℕ → Bool", "clip_plan_len_fits plan text_len = (elim (plan) [ ClipUnchanged ↦ true | ClipSlices b2r_local21 b2r_local22 b2r_local23 ↦ (((ltb (((b2r_local21) + (b2r_local22))) (18446744073709551616))) && ((ltb (((((b2r_local21) + (b2r_local22))) + (b2r_local23))) (18446744073709551616)))) ])", "", "unfoldable pub is_bridge_discoverable : ToolExposure → Bool"] : List<&2, String>}:
  {==}

def spec_parts_1() -> List<&2, SpecPart>:
  [
    SOther{"is_bridge_discoverable exp = (elim (exp) [ ExpDirect ↦ true | ExpSearch ↦ true | ExpHidden ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub cap_siblings : ℕ → ℕ → ℕ"},
    SOther{"cap_siblings count cap = (min (count) (cap))"},
    SOther{""},
    SOther{"unfoldable pub suffix_kept_cost : SuffixPlan → ℕ"},
    SOther{"suffix_kept_cost p = (elim (p) [ MkSuffixPlan b2r_local118 b2r_local119 b2r_local120 ↦ b2r_local119 ])"},
    SOther{""},
    SOther{"unfoldable pub suffix_total_count : SuffixPlan → ℕ"},
    SOther{"suffix_total_count p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ ((b2r_local121) + (b2r_local123)) ])"},
    SOther{""},
    SOther{"abbrev pub suffix_total_count_fits : SuffixPlan → Bool"},
    SOther{"suffix_total_count_fits p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ (ltb (((b2r_local121) + (b2r_local123))) (18446744073709551616)) ])"},
    SOther{""},
    SOther{"unfoldable pub img_kept_count : ImgKeepPlan → ℕ"},
    SOther{"img_kept_count p = (elim (p) [ MkImgKeepPlan b2r_local124 b2r_local125 b2r_local126 ↦ b2r_local124 ])"},
    SOther{""},
    SOther{"unfoldable pub img_kept_bytes : ImgKeepPlan → ℕ"},
    SOther{"img_kept_bytes p = (elim (p) [ MkImgKeepPlan b2r_local127 b2r_local128 b2r_local129 ↦ b2r_local128 ])"}
  ]

def spec_parts_text_1() -> {show_spec_parts(spec_parts_1()) == ["is_bridge_discoverable exp = (elim (exp) [ ExpDirect ↦ true | ExpSearch ↦ true | ExpHidden ↦ false ])", "", "unfoldable pub cap_siblings : ℕ → ℕ → ℕ", "cap_siblings count cap = (min (count) (cap))", "", "unfoldable pub suffix_kept_cost : SuffixPlan → ℕ", "suffix_kept_cost p = (elim (p) [ MkSuffixPlan b2r_local118 b2r_local119 b2r_local120 ↦ b2r_local119 ])", "", "unfoldable pub suffix_total_count : SuffixPlan → ℕ", "suffix_total_count p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ ((b2r_local121) + (b2r_local123)) ])", "", "abbrev pub suffix_total_count_fits : SuffixPlan → Bool", "suffix_total_count_fits p = (elim (p) [ MkSuffixPlan b2r_local121 b2r_local122 b2r_local123 ↦ (ltb (((b2r_local121) + (b2r_local123))) (18446744073709551616)) ])", "", "unfoldable pub img_kept_count : ImgKeepPlan → ℕ", "img_kept_count p = (elim (p) [ MkImgKeepPlan b2r_local124 b2r_local125 b2r_local126 ↦ b2r_local124 ])", "", "unfoldable pub img_kept_bytes : ImgKeepPlan → ℕ", "img_kept_bytes p = (elim (p) [ MkImgKeepPlan b2r_local127 b2r_local128 b2r_local129 ↦ b2r_local128 ])"] : List<&2, String>}:
  {==}

def spec_parts() -> List<&2, SpecPart>:
  List.append(&2, SpecPart, spec_parts_0(), spec_parts_1())

def spec_datas() -> List<&2, DataDecl>:
  spec_part_datas(spec_parts())

def spec_parts_closed() -> {spec_parts_ok(spec_parts()) == True{} : Bool}:
  {==}

def laws_rt_0() -> List<&2, Part>:
  [
    Note{"// Generated from LAWS.bend by bend2rattle. Edit that file, not this one."},
    Note{"//"},
    Note{"// `(x : T) →` means for every x of type T. Any other `p →` means if p."},
    Note{"// `a ≡ b` means a equals b."},
    Note{"// `leb a b` is true when a ≤ b."},
    Note{""},
    Specs{"senpi_budget", [["ExpHidden", "KwLiteral", "NatCons", "NatList", "NatNil", "Pass1", "Pass2", "Pass3"], ["can_collapse_const_union", "can_narrow_root_branch", "cap_siblings"], ["clip_plan_len", "compute_history_budget", "img_kept_bytes", "img_kept_count"], ["is_bridge_discoverable", "nat_list_len", "pass_rank", "plan_clip", "plan_image_keep"], ["plan_suffix_fit", "plan_tool_ref_count", "select_compaction_pass"], ["should_preserve_verbatim", "suffix_kept_cost", "suffix_total_count"]]},
    Has{KLaw{[], "pass_select_fits_pass1", None{}, ["", "        (p1 p2 slack : ℕ) →", "        select_compaction_pass p1 p2 (p1 + slack) ≡ Pass1", "    "]}},
    Has{KLaw{[], "pass_select_falls_to_pass2", None{}, ["", "        (cap gap : ℕ) →", "        select_compaction_pass (cap + (1 + gap)) cap cap ≡ Pass2", "    "]}},
    Has{KLaw{[], "pass_select_falls_to_pass3", None{}, ["", "        (cap gap1 gap2 : ℕ) →", "        select_compaction_pass (cap + (1 + gap1)) (cap + (1 + gap2)) cap ≡ Pass3", "    "]}},
    Has{KLaw{[], "pass_select_monotone_when_p1_fits", None{}, ["", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ true →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    "]}},
    Has{KLaw{[], "pass_select_monotone_when_p2_fits", None{}, ["", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ false →", "        leb p2 cap ≡ true →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    "]}},
    Has{KLaw{[], "pass_select_monotone_when_pass3", None{}, ["", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ false →", "        leb p2 cap ≡ false →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    "]}},
    Has{KLaw{[], "const_union_rejects_singleton", None{}, ["", "        (all_c dup en dual : Bool) →", "        can_collapse_const_union 1 all_c dup en dual ≡ false", "    "]}},
    Has{KLaw{[], "const_union_rejects_duplicates", None{}, ["", "        (n : ℕ) → (all_c en dual : Bool) →", "        can_collapse_const_union n all_c true en dual ≡ false", "    "]}},
    Has{KLaw{[], "const_union_rejects_existing_enum", None{}, ["", "        (n : ℕ) → (all_c dup dual : Bool) →", "        can_collapse_const_union n all_c dup true dual ≡ false", "    "]}},
    Has{KLaw{[], "const_union_rejects_dual_union", None{}, ["", "        (n : ℕ) → (all_c dup en : Bool) →", "        can_collapse_const_union n all_c dup en true ≡ false", "    "]}},
    Has{KLaw{[], "narrow_blocked_without_additional_true", None{}, ["", "        (rec_u has_id : Bool) →", "        can_narrow_root_branch false rec_u has_id ≡ false", "    "]}},
    Has{KLaw{[], "narrow_blocked_by_recursive_uneval", None{}, ["", "        (add_t has_id : Bool) →", "        can_narrow_root_branch add_t true has_id ≡ false", "    "]}},
    Has{KLaw{[], "narrow_blocked_by_id", None{}, ["", "        (add_t rec_u : Bool) →", "        can_narrow_root_branch add_t rec_u true ≡ false", "    "]}},
    Has{KLaw{[], "literal_keywords_always_verbatim", None{}, ["", "        should_preserve_verbatim KwLiteral ≡ true", "    "]}},
    Has{KLaw{[], "history_budget_never_exceeds_total", None{}, ["", "        (total_cap overhead floor_cap : ℕ) →", "        leb (compute_history_budget total_cap overhead floor_cap) total_cap ≡ true", "    "]}},
    Has{KLaw{[], "suffix_fit_base_respects_budget", None{}, ["", "        (budget : ℕ) →", "        leb (suffix_kept_cost (plan_suffix_fit NatNil budget)) budget ≡ true", "    "]}},
    Has{KLaw{[], "suffix_fit_step_respects_budget", None{}, ["", "        (head : ℕ) → (tail : NatList) → (budget : ℕ) →", "        leb", "            (suffix_kept_cost (plan_suffix_fit tail (budget - head)))", "            (budget - head)", "        ≡ true →", "        leb (suffix_kept_cost (plan_suffix_fit (NatCons head tail) budget)) budget", "        ≡ true", "    "]}},
    Has{KLaw{[], "suffix_fit_base_conserves_count", None{}, ["", "        (budget : ℕ) →", "        suffix_total_count (plan_suffix_fit NatNil budget) ≡ nat_list_len NatNil", "    "]}},
    Has{KLaw{[], "suffix_fit_step_conserves_count", None{}, ["", "        (head : ℕ) → (tail : NatList) → (budget : ℕ) →", "        suffix_total_count (plan_suffix_fit tail (budget - head))", "        ≡ nat_list_len tail →", "        suffix_total_count (plan_suffix_fit (NatCons head tail) budget)", "        ≡ nat_list_len (NatCons head tail)", "    "]}},
    Has{KLaw{[], "image_keep_base_respects_count", None{}, ["", "        (max_count max_bytes : ℕ) →", "        leb (img_kept_count (plan_image_keep NatNil max_count max_bytes)) max_count", "        ≡ true", "    "]}},
    Has{KLaw{[], "image_keep_step_respects_count", None{}, ["", "        (head : ℕ) → (tail : NatList) → (rem max_bytes : ℕ) →", "        leb (img_kept_count (plan_image_keep tail rem (max_bytes - head))) rem", "        ≡ true →", "        leb", "            (img_kept_count", "                 (plan_image_keep (NatCons head tail) (rem + 1) max_bytes))", "            (rem + 1)", "        ≡ true", "    "]}},
    Has{KLaw{[], "image_keep_base_respects_bytes", None{}, ["", "        (max_count max_bytes : ℕ) →", "        leb (img_kept_bytes (plan_image_keep NatNil max_count max_bytes)) max_bytes", "        ≡ true", "    "]}},
    Has{KLaw{[], "image_keep_step_respects_bytes", None{}, ["", "        (head : ℕ) → (tail : NatList) → (rem max_bytes : ℕ) →", "        leb", "            (img_kept_bytes (plan_image_keep tail rem (max_bytes - head)))", "            (max_bytes - head)", "        ≡ true →", "        leb", "            (img_kept_bytes", "                 (plan_image_keep (NatCons head tail) (rem + 1) max_bytes))", "            max_bytes", "        ≡ true", "    "]}},
    Has{KLaw{[], "tool_ref_reserves_footer", None{}, ["", "        (n max_total footer : ℕ) →", "        leb footer max_total ≡ true →", "        leb (plan_tool_ref_count n max_total footer + footer) max_total ≡ true", "    "]}},
    Has{KLaw{[], "clip_unchanged_never_exceeds_max", None{}, ["", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ true →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    "]}},
    Has{KLaw{[], "clip_short_cap_never_exceeds_max", None{}, ["", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ false →", "        leb max_len marker_len ≡ true →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    "]}},
    Has{KLaw{[], "clip_sliced_never_exceeds_max", None{}, ["", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ false →", "        leb max_len marker_len ≡ false →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    "]}},
    Has{KLaw{[], "hidden_not_discoverable", None{}, ["", "        is_bridge_discoverable ExpHidden ≡ false", "    "]}},
    Has{KLaw{[], "siblings_never_exceed_cap", None{}, ["", "        (count cap : ℕ) →", "        leb (cap_siblings count cap) cap ≡ true", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "// `leb a b` is true when a ≤ b.", "", "ghost {", "    from Rattle.senpi_budget.specs use", "        ExpHidden, KwLiteral, NatCons, NatList, NatNil, Pass1, Pass2, Pass3,", "        can_collapse_const_union, can_narrow_root_branch, cap_siblings,", "        clip_plan_len, compute_history_budget, img_kept_bytes, img_kept_count,", "        is_bridge_discoverable, nat_list_len, pass_rank, plan_clip, plan_image_keep,", "        plan_suffix_fit, plan_tool_ref_count, select_compaction_pass,", "        should_preserve_verbatim, suffix_kept_cost, suffix_total_count", "};", "", "#[total]", "pub fn pass_select_fits_pass1()", "    ensures {", "        (p1 p2 slack : ℕ) →", "        select_compaction_pass p1 p2 (p1 + slack) ≡ Pass1", "    }", "{}", "", "#[total]", "pub fn pass_select_falls_to_pass2()", "    ensures {", "        (cap gap : ℕ) →", "        select_compaction_pass (cap + (1 + gap)) cap cap ≡ Pass2", "    }", "{}", "", "#[total]", "pub fn pass_select_falls_to_pass3()", "    ensures {", "        (cap gap1 gap2 : ℕ) →", "        select_compaction_pass (cap + (1 + gap1)) (cap + (1 + gap2)) cap ≡ Pass3", "    }", "{}", "", "#[total]", "pub fn pass_select_monotone_when_p1_fits()", "    ensures {", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ true →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn pass_select_monotone_when_p2_fits()", "    ensures {", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ false →", "        leb p2 cap ≡ true →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn pass_select_monotone_when_pass3()", "    ensures {", "        (p1 p2 cap extra : ℕ) →", "        leb p1 cap ≡ false →", "        leb p2 cap ≡ false →", "        leb", "            (pass_rank (select_compaction_pass p1 p2 (cap + extra)))", "            (pass_rank (select_compaction_pass p1 p2 cap))", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn const_union_rejects_singleton()", "    ensures {", "        (all_c dup en dual : Bool) →", "        can_collapse_const_union 1 all_c dup en dual ≡ false", "    }", "{}", "", "#[total]", "pub fn const_union_rejects_duplicates()", "    ensures {", "        (n : ℕ) → (all_c en dual : Bool) →", "        can_collapse_const_union n all_c true en dual ≡ false", "    }", "{}", "", "#[total]", "pub fn const_union_rejects_existing_enum()", "    ensures {", "        (n : ℕ) → (all_c dup dual : Bool) →", "        can_collapse_const_union n all_c dup true dual ≡ false", "    }", "{}", "", "#[total]", "pub fn const_union_rejects_dual_union()", "    ensures {", "        (n : ℕ) → (all_c dup en : Bool) →", "        can_collapse_const_union n all_c dup en true ≡ false", "    }", "{}", "", "#[total]", "pub fn narrow_blocked_without_additional_true()", "    ensures {", "        (rec_u has_id : Bool) →", "        can_narrow_root_branch false rec_u has_id ≡ false", "    }", "{}", "", "#[total]", "pub fn narrow_blocked_by_recursive_uneval()", "    ensures {", "        (add_t has_id : Bool) →", "        can_narrow_root_branch add_t true has_id ≡ false", "    }", "{}", "", "#[total]", "pub fn narrow_blocked_by_id()", "    ensures {", "        (add_t rec_u : Bool) →", "        can_narrow_root_branch add_t rec_u true ≡ false", "    }", "{}", "", "#[total]", "pub fn literal_keywords_always_verbatim()", "    ensures {", "        should_preserve_verbatim KwLiteral ≡ true", "    }", "{}", "", "#[total]", "pub fn history_budget_never_exceeds_total()", "    ensures {", "        (total_cap overhead floor_cap : ℕ) →", "        leb (compute_history_budget total_cap overhead floor_cap) total_cap ≡ true", "    }", "{}", "", "#[total]", "pub fn suffix_fit_base_respects_budget()", "    ensures {", "        (budget : ℕ) →", "        leb (suffix_kept_cost (plan_suffix_fit NatNil budget)) budget ≡ true", "    }", "{}", "", "#[total]", "pub fn suffix_fit_step_respects_budget()", "    ensures {", "        (head : ℕ) → (tail : NatList) → (budget : ℕ) →", "        leb", "            (suffix_kept_cost (plan_suffix_fit tail (budget - head)))", "            (budget - head)", "        ≡ true →", "        leb (suffix_kept_cost (plan_suffix_fit (NatCons head tail) budget)) budget", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn suffix_fit_base_conserves_count()", "    ensures {", "        (budget : ℕ) →", "        suffix_total_count (plan_suffix_fit NatNil budget) ≡ nat_list_len NatNil", "    }", "{}", "", "#[total]", "pub fn suffix_fit_step_conserves_count()", "    ensures {", "        (head : ℕ) → (tail : NatList) → (budget : ℕ) →", "        suffix_total_count (plan_suffix_fit tail (budget - head))", "        ≡ nat_list_len tail →", "        suffix_total_count (plan_suffix_fit (NatCons head tail) budget)", "        ≡ nat_list_len (NatCons head tail)", "    }", "{}", "", "#[total]", "pub fn image_keep_base_respects_count()", "    ensures {", "        (max_count max_bytes : ℕ) →", "        leb (img_kept_count (plan_image_keep NatNil max_count max_bytes)) max_count", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn image_keep_step_respects_count()", "    ensures {", "        (head : ℕ) → (tail : NatList) → (rem max_bytes : ℕ) →", "        leb (img_kept_count (plan_image_keep tail rem (max_bytes - head))) rem", "        ≡ true →", "        leb", "            (img_kept_count", "                 (plan_image_keep (NatCons head tail) (rem + 1) max_bytes))", "            (rem + 1)", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn image_keep_base_respects_bytes()", "    ensures {", "        (max_count max_bytes : ℕ) →", "        leb (img_kept_bytes (plan_image_keep NatNil max_count max_bytes)) max_bytes", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn image_keep_step_respects_bytes()", "    ensures {", "        (head : ℕ) → (tail : NatList) → (rem max_bytes : ℕ) →", "        leb", "            (img_kept_bytes (plan_image_keep tail rem (max_bytes - head)))", "            (max_bytes - head)", "        ≡ true →", "        leb", "            (img_kept_bytes", "                 (plan_image_keep (NatCons head tail) (rem + 1) max_bytes))", "            max_bytes", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn tool_ref_reserves_footer()", "    ensures {", "        (n max_total footer : ℕ) →", "        leb footer max_total ≡ true →", "        leb (plan_tool_ref_count n max_total footer + footer) max_total ≡ true", "    }", "{}", "", "#[total]", "pub fn clip_unchanged_never_exceeds_max()", "    ensures {", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ true →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn clip_short_cap_never_exceeds_max()", "    ensures {", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ false →", "        leb max_len marker_len ≡ true →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn clip_sliced_never_exceeds_max()", "    ensures {", "        (text_len max_len marker_len : ℕ) →", "        leb text_len max_len ≡ false →", "        leb max_len marker_len ≡ false →", "        leb (clip_plan_len (plan_clip text_len max_len marker_len) text_len) max_len", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn hidden_not_discoverable()", "    ensures {", "        is_bridge_discoverable ExpHidden ≡ false", "    }", "{}", "", "#[total]", "pub fn siblings_never_exceed_cap()", "    ensures {", "        (count cap : ℕ) →", "        leb (cap_siblings count cap) cap ≡ true", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  laws_rt_0()

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_budget") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["pass_select_fits_pass1", "pass_select_falls_to_pass2", "pass_select_falls_to_pass3", "pass_select_monotone_when_p1_fits", "pass_select_monotone_when_p2_fits", "pass_select_monotone_when_pass3", "const_union_rejects_singleton", "const_union_rejects_duplicates", "const_union_rejects_existing_enum", "const_union_rejects_dual_union", "narrow_blocked_without_additional_true", "narrow_blocked_by_recursive_uneval", "narrow_blocked_by_id", "literal_keywords_always_verbatim", "history_budget_never_exceeds_total", "suffix_fit_base_respects_budget", "suffix_fit_step_respects_budget", "suffix_fit_base_conserves_count", "suffix_fit_step_conserves_count", "image_keep_base_respects_count", "image_keep_step_respects_count", "image_keep_base_respects_bytes", "image_keep_step_respects_bytes", "tool_ref_reserves_footer", "clip_unchanged_never_exceeds_max", "clip_short_cap_never_exceeds_max", "clip_sliced_never_exceeds_max", "hidden_not_discoverable", "siblings_never_exceed_cap"] : List<&2, String>}:
  {==}

# ---------------------------------------------------------------------------
# Crate table (abstract Ops, types, and trie-dispatched name lookup).
# ---------------------------------------------------------------------------
type OpsG0 is Data:
  OpsG0{
    -p_leb: Nat -> Nat -> Bool,
    -p_ltb: Nat -> Nat -> Bool,
    -p_eqb: Nat -> Nat -> Bool,
    -p_min: Nat -> Nat -> Nat,
    -p_max: Nat -> Nat -> Nat,
    -p_not: Bool -> Bool,
    -o_add: Nat -> Nat -> Nat,
    -o_sub: Nat -> Nat -> Nat
  }

type OpsG1 is Data:
  OpsG1{
    -o_mul: Nat -> Nat -> Nat,
    -o_and: Bool -> Bool -> Bool,
    -o_or: Bool -> Bool -> Bool,
    -f_can_collapse_const_union: Nat -> Bool -> Bool -> Bool -> Bool -> Bool,
    -f_can_narrow_root_branch: Bool -> Bool -> Bool -> Bool,
    -f_cap_siblings: Nat -> Nat -> Nat,
    -f_clip_plan_len: K.ClipPlan -> Nat -> Nat,
    -f_compute_history_budget: Nat -> Nat -> Nat -> Nat
  }

type OpsG2 is Data:
  OpsG2{
    -f_img_kept_bytes: K.ImgKeepPlan -> Nat,
    -f_img_kept_count: K.ImgKeepPlan -> Nat,
    -f_is_bridge_discoverable: K.ToolExposure -> Bool,
    -f_nat_list_len: K.NatList -> Nat,
    -f_pass_rank: K.PassId -> Nat,
    -f_plan_clip: Nat -> Nat -> Nat -> K.ClipPlan,
    -f_plan_image_keep: K.NatList -> Nat -> Nat -> K.ImgKeepPlan,
    -f_plan_suffix_fit: K.NatList -> Nat -> K.SuffixPlan
  }

type OpsG3 is Data:
  OpsG3{
    -f_plan_tool_ref_count: Nat -> Nat -> Nat -> Nat,
    -f_select_compaction_pass: Nat -> Nat -> Nat -> K.PassId,
    -f_should_preserve_verbatim: K.SchemaKwClass -> Bool,
    -f_suffix_kept_cost: K.SuffixPlan -> Nat,
    -f_suffix_total_count: K.SuffixPlan -> Nat
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2, g3: OpsG3}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => v3 => v4 => K.can_collapse_const_union(v0, v1, v2, v3, v4), v0 => v1 => v2 => K.can_narrow_root_branch(v0, v1, v2), v0 => v1 => K.cap_siblings(v0, v1), v0 => v1 => K.clip_plan_len(v0, v1), v0 => v1 => v2 => K.compute_history_budget(v0, v1, v2)},
    OpsG2{v0 => L.img_kept_bytes(v0), v0 => L.img_kept_count(v0), v0 => K.is_bridge_discoverable(v0), v0 => K.nat_list_len(v0), v0 => K.pass_rank(v0), v0 => v1 => v2 => K.plan_clip(v0, v1, v2), v0 => v1 => v2 => K.plan_image_keep(v0, v1, v2), v0 => v1 => K.plan_suffix_fit(v0, v1)},
    OpsG3{v0 => v1 => v2 => K.plan_tool_ref_count(v0, v1, v2), v0 => v1 => v2 => K.select_compaction_pass(v0, v1, v2), v0 => K.should_preserve_verbatim(v0), v0 => L.suffix_kept_cost(v0), v0 => L.suffix_total_count(v0)}
  }

def AddOne_g(gg: OpsG0) -> Type:
  match gg:
    case OpsG0{_, _, _, _, _, _, add, _}: @-n: Nat -> {add(n, 1n) == 1n+n : Nat}

def AddOne(ops: Ops) -> Type:
  match ops:
    case Ops{gg, _, _, _}: AddOne_g(gg)

type Ty is Data:
  Bad{}
  Num{}
  Boo{}
  T_ClipPlan{}
  T_ImgKeepPlan{}
  T_NatList{}
  T_PassId{}
  T_SchemaKwClass{}
  T_SuffixPlan{}
  T_ToolExposure{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_ClipPlan{}: K.ClipPlan
    case T_ImgKeepPlan{}: K.ImgKeepPlan
    case T_NatList{}: K.NatList
    case T_PassId{}: K.PassId
    case T_SchemaKwClass{}: K.SchemaKwClass
    case T_SuffixPlan{}: K.SuffixPlan
    case T_ToolExposure{}: K.ToolExposure

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_ClipPlan{}: "ClipPlan"
    case T_ImgKeepPlan{}: "ImgKeepPlan"
    case T_NatList{}: "NatList"
    case T_PassId{}: "PassId"
    case T_SchemaKwClass{}: "SchemaKwClass"
    case T_SuffixPlan{}: "SuffixPlan"
    case T_ToolExposure{}: "ToolExposure"

def is_pr(t: Ty) -> Bool:
  False{}

def bad(-ops: Ops) -> Val<Ty, El(ops)>:
  Val{Bad{}, Unit{}}

def mk_num(-ops: Ops, n: Nat) -> Val<Ty, El(ops)>:
  Val{Num{}, n}

def bend_succ(-ops: Ops, v: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match v:
    case Val{Num{}, n}: Val{Num{}, 1n+n}
    case _: bad(ops)

def rt_type_of_n_2(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "chemaKwClass"), T_SchemaKwClass{}, Bool.pick(Ty, String.eq(s, "uffixPlan"), T_SuffixPlan{}, Bad{}))

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 73), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "ool"), Boo{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "lipPlan"), T_ClipPlan{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 78), Bool.pick(Ty, U32.is_eq(c, 73), Bool.pick(Ty, String.eq(r, "mgKeepPlan"), T_ImgKeepPlan{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 78), Bool.pick(Ty, String.eq(r, "atList"), T_NatList{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "assId"), T_PassId{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 83), rt_type_of_n_2(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 84), Bool.pick(Ty, String.eq(r, "oolExposure"), T_ToolExposure{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{}))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_n_6(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "chemaKwClass"), T_SchemaKwClass{}, Bool.pick(Ty, String.eq(s, "uffixPlan"), T_SuffixPlan{}, Bad{}))

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 73), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "lipPlan"), T_ClipPlan{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 78), Bool.pick(Ty, U32.is_eq(c, 73), Bool.pick(Ty, String.eq(r, "mgKeepPlan"), T_ImgKeepPlan{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 78), Bool.pick(Ty, String.eq(r, "atList"), T_NatList{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "assId"), T_PassId{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 83), bend_type_of_n_6(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 84), Bool.pick(Ty, String.eq(r, "oolExposure"), T_ToolExposure{}, Bad{}), Bad{}))))

def bend_type_of_n_4(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_5(c, r)

def bend_type_of_go_3(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 46), bend_type_of_n_4(r), Bad{})

def bend_type_of_n_2(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_3(c, r)

def bend_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 75), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "ool"), Boo{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 78), Bool.pick(Ty, U32.is_eq(c, 75), bend_type_of_n_2(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 78), Bool.pick(Ty, String.eq(r, "at"), Num{}, Bad{}), Bad{})))

def bend_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_1(c, r)

def same_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x == y : Nat}
    case _: bad_prop(loose)

def same_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x == y : Bool}
    case _: bad_prop(loose)

def same_T_ClipPlan(-ops: Ops, loose: Bool, -x: K.ClipPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClipPlan{}, y}: {x == y : K.ClipPlan}
    case _: bad_prop(loose)

def same_T_ImgKeepPlan(-ops: Ops, loose: Bool, -x: K.ImgKeepPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ImgKeepPlan{}, y}: {x == y : K.ImgKeepPlan}
    case _: bad_prop(loose)

def same_T_NatList(-ops: Ops, loose: Bool, -x: K.NatList, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_NatList{}, y}: {x == y : K.NatList}
    case _: bad_prop(loose)

def same_T_PassId(-ops: Ops, loose: Bool, -x: K.PassId, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PassId{}, y}: {x == y : K.PassId}
    case _: bad_prop(loose)

def same_T_SchemaKwClass(-ops: Ops, loose: Bool, -x: K.SchemaKwClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SchemaKwClass{}, y}: {x == y : K.SchemaKwClass}
    case _: bad_prop(loose)

def same_T_SuffixPlan(-ops: Ops, loose: Bool, -x: K.SuffixPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SuffixPlan{}, y}: {x == y : K.SuffixPlan}
    case _: bad_prop(loose)

def same_T_ToolExposure(-ops: Ops, loose: Bool, -x: K.ToolExposure, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolExposure{}, y}: {x == y : K.ToolExposure}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_ClipPlan{}, x}: same_T_ClipPlan(ops, loose, x, v)
    case Val{T_ImgKeepPlan{}, x}: same_T_ImgKeepPlan(ops, loose, x, v)
    case Val{T_NatList{}, x}: same_T_NatList(ops, loose, x, v)
    case Val{T_PassId{}, x}: same_T_PassId(ops, loose, x, v)
    case Val{T_SchemaKwClass{}, x}: same_T_SchemaKwClass(ops, loose, x, v)
    case Val{T_SuffixPlan{}, x}: same_T_SuffixPlan(ops, loose, x, v)
    case Val{T_ToolExposure{}, x}: same_T_ToolExposure(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ClipPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClipPlan{}, x}: same_T_ClipPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ImgKeepPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ImgKeepPlan{}, x}: same_T_ImgKeepPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_NatList(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_NatList{}, x}: same_T_NatList(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_PassId(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PassId{}, x}: same_T_PassId(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_SchemaKwClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SchemaKwClass{}, x}: same_T_SchemaKwClass(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_SuffixPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SuffixPlan{}, x}: same_T_SuffixPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ToolExposure(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolExposure{}, x}: same_T_ToolExposure(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_ClipPlan{}: same_at_T_ClipPlan(ops, loose, u, v)
    case T_ImgKeepPlan{}: same_at_T_ImgKeepPlan(ops, loose, u, v)
    case T_NatList{}: same_at_T_NatList(ops, loose, u, v)
    case T_PassId{}: same_at_T_PassId(ops, loose, u, v)
    case T_SchemaKwClass{}: same_at_T_SchemaKwClass(ops, loose, u, v)
    case T_SuffixPlan{}: same_at_T_SuffixPlan(ops, loose, u, v)
    case T_ToolExposure{}: same_at_T_ToolExposure(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_ClipPlan(-ops: Ops, loose: Bool, -x: K.ClipPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClipPlan{}, y}: {x != y : K.ClipPlan}
    case _: bad_prop(loose)

def diff_T_ImgKeepPlan(-ops: Ops, loose: Bool, -x: K.ImgKeepPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ImgKeepPlan{}, y}: {x != y : K.ImgKeepPlan}
    case _: bad_prop(loose)

def diff_T_NatList(-ops: Ops, loose: Bool, -x: K.NatList, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_NatList{}, y}: {x != y : K.NatList}
    case _: bad_prop(loose)

def diff_T_PassId(-ops: Ops, loose: Bool, -x: K.PassId, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PassId{}, y}: {x != y : K.PassId}
    case _: bad_prop(loose)

def diff_T_SchemaKwClass(-ops: Ops, loose: Bool, -x: K.SchemaKwClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SchemaKwClass{}, y}: {x != y : K.SchemaKwClass}
    case _: bad_prop(loose)

def diff_T_SuffixPlan(-ops: Ops, loose: Bool, -x: K.SuffixPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SuffixPlan{}, y}: {x != y : K.SuffixPlan}
    case _: bad_prop(loose)

def diff_T_ToolExposure(-ops: Ops, loose: Bool, -x: K.ToolExposure, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolExposure{}, y}: {x != y : K.ToolExposure}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_ClipPlan{}, x}: diff_T_ClipPlan(ops, loose, x, v)
    case Val{T_ImgKeepPlan{}, x}: diff_T_ImgKeepPlan(ops, loose, x, v)
    case Val{T_NatList{}, x}: diff_T_NatList(ops, loose, x, v)
    case Val{T_PassId{}, x}: diff_T_PassId(ops, loose, x, v)
    case Val{T_SchemaKwClass{}, x}: diff_T_SchemaKwClass(ops, loose, x, v)
    case Val{T_SuffixPlan{}, x}: diff_T_SuffixPlan(ops, loose, x, v)
    case Val{T_ToolExposure{}, x}: diff_T_ToolExposure(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ClipPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClipPlan{}, x}: diff_T_ClipPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ImgKeepPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ImgKeepPlan{}, x}: diff_T_ImgKeepPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_NatList(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_NatList{}, x}: diff_T_NatList(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_PassId(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PassId{}, x}: diff_T_PassId(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_SchemaKwClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SchemaKwClass{}, x}: diff_T_SchemaKwClass(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_SuffixPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SuffixPlan{}, x}: diff_T_SuffixPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ToolExposure(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolExposure{}, x}: diff_T_ToolExposure(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_ClipPlan{}: diff_at_T_ClipPlan(ops, loose, u, v)
    case T_ImgKeepPlan{}: diff_at_T_ImgKeepPlan(ops, loose, u, v)
    case T_NatList{}: diff_at_T_NatList(ops, loose, u, v)
    case T_PassId{}: diff_at_T_PassId(ops, loose, u, v)
    case T_SchemaKwClass{}: diff_at_T_SchemaKwClass(ops, loose, u, v)
    case T_SuffixPlan{}: diff_at_T_SuffixPlan(ops, loose, u, v)
    case T_ToolExposure{}: diff_at_T_ToolExposure(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_ClipUnchanged(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClipPlan{}, K.ClipUnchanged{}}
    case _: bad(ops)

def c_ClipSlices(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ClipPlan{}, K.ClipSlices{a0, a1, a2}}
    case _: bad(ops)

def c_MkImgKeepPlan(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ImgKeepPlan{}, K.MkImgKeepPlan{a0, a1, a2}}
    case _: bad(ops)

def c_NatNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NatList{}, K.NatNil{}}
    case _: bad(ops)

def c_NatCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{T_NatList{}, a1}, Nil{}}}: Val{T_NatList{}, K.NatCons{a0, a1}}
    case _: bad(ops)

def c_Pass1(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass1{}}
    case _: bad(ops)

def c_Pass2(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass2{}}
    case _: bad(ops)

def c_Pass3(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass3{}}
    case _: bad(ops)

def c_KwStructural(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwStructural{}}
    case _: bad(ops)

def c_KwSchemaMap(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwSchemaMap{}}
    case _: bad(ops)

def c_KwLiteral(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwLiteral{}}
    case _: bad(ops)

def c_KwConstraint(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwConstraint{}}
    case _: bad(ops)

def c_KwAnnotation(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwAnnotation{}}
    case _: bad(ops)

def c_KwOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwOther{}}
    case _: bad(ops)

def c_MkSuffixPlan(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_SuffixPlan{}, K.MkSuffixPlan{a0, a1, a2}}
    case _: bad(ops)

def c_ExpDirect(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpDirect{}}
    case _: bad(ops)

def c_ExpSearch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpSearch{}}
    case _: bad(ops)

def c_ExpHidden(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpHidden{}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_ClipUnchanged(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClipPlan{}, K.ClipUnchanged{}}
    case _: bad(ops)

def bc_K_ClipSlices(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ClipPlan{}, K.ClipSlices{a0, a1, a2}}
    case _: bad(ops)

def bc_K_MkImgKeepPlan(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ImgKeepPlan{}, K.MkImgKeepPlan{a0, a1, a2}}
    case _: bad(ops)

def bc_K_NatNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NatList{}, K.NatNil{}}
    case _: bad(ops)

def bc_K_NatCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{T_NatList{}, a1}, Nil{}}}: Val{T_NatList{}, K.NatCons{a0, a1}}
    case _: bad(ops)

def bc_K_Pass1(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass1{}}
    case _: bad(ops)

def bc_K_Pass2(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass2{}}
    case _: bad(ops)

def bc_K_Pass3(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PassId{}, K.Pass3{}}
    case _: bad(ops)

def bc_K_KwStructural(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwStructural{}}
    case _: bad(ops)

def bc_K_KwSchemaMap(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwSchemaMap{}}
    case _: bad(ops)

def bc_K_KwLiteral(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwLiteral{}}
    case _: bad(ops)

def bc_K_KwConstraint(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwConstraint{}}
    case _: bad(ops)

def bc_K_KwAnnotation(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwAnnotation{}}
    case _: bad(ops)

def bc_K_KwOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SchemaKwClass{}, K.KwOther{}}
    case _: bad(ops)

def bc_K_MkSuffixPlan(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_SuffixPlan{}, K.MkSuffixPlan{a0, a1, a2}}
    case _: bad(ops)

def bc_K_ExpDirect(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpDirect{}}
    case _: bad(ops)

def bc_K_ExpSearch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpSearch{}}
    case _: bad(ops)

def bc_K_ExpHidden(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolExposure{}, K.ExpHidden{}}
    case _: bad(ops)

def p_leb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_leb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_leb_g(ops, gg, xs)

def p_ltb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_ltb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_ltb_g(ops, gg, xs)

def p_eqb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, fn, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_eqb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_eqb_g(ops, gg, xs)

def p_min_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_min(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_min_g(ops, gg, xs)

def p_max_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, fn, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_max(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_max_g(ops, gg, xs)

def p_not_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def p_not(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_not_g(ops, gg, xs)

def p_geb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_geb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_geb_g(ops, gg, xs)

def p_gtb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_gtb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: p_gtb_g(ops, gg, xs)

def opfn_o_add_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, fn, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_add(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: opfn_o_add_g(ops, gg, xs)

def opfn_o_sub_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, _, fn} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_sub(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: opfn_o_sub_g(ops, gg, xs)

def opfn_o_mul_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_mul(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: opfn_o_mul_g(ops, gg, xs)

def opfn_o_and_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, fn, _, _, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_and(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: opfn_o_and_g(ops, gg, xs)

def opfn_o_or_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, fn, _, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_or(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: opfn_o_or_g(ops, gg, xs)

def fn_can_collapse_const_union_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Boo{}, a4}, Nil{}}}}}}: Val{Boo{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_can_collapse_const_union(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_can_collapse_const_union_g(ops, gg, xs)

def fn_can_narrow_root_branch_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{Boo{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_can_narrow_root_branch(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_can_narrow_root_branch_g(ops, gg, xs)

def fn_cap_siblings_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_cap_siblings(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_cap_siblings_g(ops, gg, xs)

def fn_clip_plan_len_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{T_ClipPlan{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_clip_plan_len(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_clip_plan_len_g(ops, gg, xs)

def fn_compute_history_budget_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{Num{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_compute_history_budget(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_compute_history_budget_g(ops, gg, xs)

def fn_img_kept_bytes_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn, _, _, _, _, _, _, _} Con{Val{T_ImgKeepPlan{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_img_kept_bytes(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_img_kept_bytes_g(ops, gg, xs)

def fn_img_kept_count_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, fn, _, _, _, _, _, _} Con{Val{T_ImgKeepPlan{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_img_kept_count(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_img_kept_count_g(ops, gg, xs)

def fn_is_bridge_discoverable_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, fn, _, _, _, _, _} Con{Val{T_ToolExposure{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_is_bridge_discoverable(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_is_bridge_discoverable_g(ops, gg, xs)

def fn_nat_list_len_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, fn, _, _, _, _} Con{Val{T_NatList{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_nat_list_len(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_nat_list_len_g(ops, gg, xs)

def fn_pass_rank_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, fn, _, _, _} Con{Val{T_PassId{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_pass_rank(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_pass_rank_g(ops, gg, xs)

def fn_plan_clip_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, fn, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ClipPlan{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_plan_clip(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_plan_clip_g(ops, gg, xs)

def fn_plan_image_keep_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, _, fn, _} Con{Val{T_NatList{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ImgKeepPlan{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_plan_image_keep(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_plan_image_keep_g(ops, gg, xs)

def fn_plan_suffix_fit_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, _, _, fn} Con{Val{T_NatList{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{T_SuffixPlan{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_plan_suffix_fit(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_plan_suffix_fit_g(ops, gg, xs)

def fn_plan_tool_ref_count_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{Num{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_plan_tool_ref_count(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_plan_tool_ref_count_g(ops, gg, xs)

def fn_select_compaction_pass_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, fn, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_PassId{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_select_compaction_pass(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_select_compaction_pass_g(ops, gg, xs)

def fn_should_preserve_verbatim_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, fn, _, _} Con{Val{T_SchemaKwClass{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_should_preserve_verbatim(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_should_preserve_verbatim_g(ops, gg, xs)

def fn_suffix_kept_cost_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, _, fn, _} Con{Val{T_SuffixPlan{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_suffix_kept_cost(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_suffix_kept_cost_g(ops, gg, xs)

def fn_suffix_total_count_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, _, _, fn} Con{Val{T_SuffixPlan{}, a0}, Nil{}}: Val{Num{}, fn(a0)}
    case _ _: bad(ops)

def fn_suffix_total_count(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_suffix_total_count_g(ops, gg, xs)

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lipUnchanged"), c_ClipUnchanged(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lipSlices"), c_ClipSlices(ops, xs), bad(ops)))

def name_val_t_go_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "irect"), c_ExpDirect(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "idden"), c_ExpHidden(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "earch"), c_ExpSearch(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_8(ops, xs, c, r)

def name_val_t_go_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_7(ops, xs, r), bad(ops))

def name_val_t_n_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_6(ops, xs, c, r)

def name_val_t_go_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), name_val_t_n_5(ops, xs, r), bad(ops))

def name_val_t_n_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_4(ops, xs, c, r)

def name_val_t_n_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tructural"), c_KwStructural(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "chemaMap"), c_KwSchemaMap(ops, xs), bad(ops)))

def name_val_t_go_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nnotation"), c_KwAnnotation(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "onstraint"), c_KwConstraint(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iteral"), c_KwLiteral(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), c_KwOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), name_val_t_n_13(ops, xs, r), bad(ops)))))

def name_val_t_n_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_12(ops, xs, c, r)

def name_val_t_go_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 119), name_val_t_n_11(ops, xs, r), bad(ops))

def name_val_t_n_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_10(ops, xs, c, r)

def name_val_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kImgKeepPlan"), c_MkImgKeepPlan(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kSuffixPlan"), c_MkSuffixPlan(ops, xs), bad(ops)))

def name_val_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "atNil"), c_NatNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "atCons"), c_NatCons(ops, xs), bad(ops)))

def name_val_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 50), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Pass1(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 51), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 50), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Pass2(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 51), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Pass3(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_23(ops, xs, c, r)

def name_val_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_22(ops, xs, r), bad(ops))

def name_val_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_21(ops, xs, c, r)

def name_val_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_20(ops, xs, r), bad(ops))

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_19(ops, xs, c, r)

def name_val_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_18(ops, xs, r), bad(ops))

def name_val_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_17(ops, xs, c, r)

def name_val_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "_collapse_const_union"), fn_can_collapse_const_union(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "_narrow_root_branch"), fn_can_narrow_root_branch(ops, xs), bad(ops)))

def name_val_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_28(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "_siblings"), fn_cap_siblings(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_27(ops, xs, c, r)

def name_val_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_26(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ip_plan_len"), fn_clip_plan_len(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mpute_history_budget"), fn_compute_history_budget(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_25(ops, xs, c, r)

def name_val_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "g_kept_bytes"), fn_img_kept_bytes(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "g_kept_count"), fn_img_kept_count(ops, xs), bad(ops)))

def name_val_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_31(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "_bridge_discoverable"), fn_is_bridge_discoverable(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_30(ops, xs, c, r)

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eb"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tb"), p_ltb(ops, xs), bad(ops)))

def name_val_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ot"), p_not(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "at_list_len"), fn_nat_list_len(ops, xs), bad(ops)))

def name_val_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "lip"), fn_plan_clip(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mage_keep"), fn_plan_image_keep(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "uffix_fit"), fn_plan_suffix_fit(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ool_ref_count"), fn_plan_tool_ref_count(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_44(ops, xs, c, r)

def name_val_t_go_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), name_val_t_n_43(ops, xs, r), bad(ops))

def name_val_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_42(ops, xs, c, r)

def name_val_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_41(ops, xs, r), bad(ops))

def name_val_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_40(ops, xs, c, r)

def name_val_t_go_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_39(ops, xs, r), bad(ops))

def name_val_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_38(ops, xs, c, r)

def name_val_t_go_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ss_rank"), fn_pass_rank(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_37(ops, xs, r), bad(ops)))

def name_val_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_36(ops, xs, c, r)

def name_val_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ffix_kept_cost"), fn_suffix_kept_cost(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ffix_total_count"), fn_suffix_total_count(ops, xs), bad(ops)))

def name_val_t_go_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 104), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "lect_compaction_pass"), fn_select_compaction_pass(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ould_preserve_verbatim"), fn_should_preserve_verbatim(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_47(ops, xs, r), bad(ops))))

def name_val_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_46(ops, xs, c, r)

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), name_val_t_n_3(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), name_val_t_n_9(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_14(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), name_val_t_n_15(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), name_val_t_n_16(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_24(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_false(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_29(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_32(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_33(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_34(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_35(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_true(ops, xs), bad(ops)), bad(ops))))))

def name_val_t(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_1(ops, xs, c, r)

def name_val(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  name_val_t(ops, xs, s)

def call_name(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:
  k(name_val(ops, s, xs))

def do_o_add_g(-ops: Ops, gg: OpsG0, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG0{_, _, _, _, _, _, fn, _} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_add(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: do_o_add_g(ops, gg, x, y)

def do_o_sub_g(-ops: Ops, gg: OpsG0, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG0{_, _, _, _, _, _, _, fn} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_sub(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _, _}: do_o_sub_g(ops, gg, x, y)

def do_o_mul_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{fn, _, _, _, _, _, _, _} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_mul(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: do_o_mul_g(ops, gg, x, y)

def do_o_and_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, fn, _, _, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_and(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: do_o_and_g(ops, gg, x, y)

def do_o_or_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, _, fn, _, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_or(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: do_o_or_g(ops, gg, x, y)

def op_val(+ops: Ops, +o: String, +x: Val<Ty, El(ops)>, +y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(o, "+"), do_o_add(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "-"), do_o_sub(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "*"), do_o_mul(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "&&"), do_o_and(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "||"), do_o_or(ops, x, y), bad(ops))))))

def bend_str(-ops: Ops, s: String) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_cons(-ops: Ops, h: Val<Ty, El(ops)>, tl: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_list(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lipUnchanged"), bc_K_ClipUnchanged(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lipSlices"), bc_K_ClipSlices(ops, xs), bad(ops)))

def bend_ctr_t_go_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "irect"), bc_K_ExpDirect(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "idden"), bc_K_ExpHidden(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "earch"), bc_K_ExpSearch(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_12(ops, xs, c, r)

def bend_ctr_t_go_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_11(ops, xs, r), bad(ops))

def bend_ctr_t_n_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_10(ops, xs, c, r)

def bend_ctr_t_go_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), bend_ctr_t_n_9(ops, xs, r), bad(ops))

def bend_ctr_t_n_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_8(ops, xs, c, r)

def bend_ctr_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tructural"), bc_K_KwStructural(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "chemaMap"), bc_K_KwSchemaMap(ops, xs), bad(ops)))

def bend_ctr_t_go_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nnotation"), bc_K_KwAnnotation(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "onstraint"), bc_K_KwConstraint(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iteral"), bc_K_KwLiteral(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), bc_K_KwOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), bend_ctr_t_n_17(ops, xs, r), bad(ops)))))

def bend_ctr_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_16(ops, xs, c, r)

def bend_ctr_t_go_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 119), bend_ctr_t_n_15(ops, xs, r), bad(ops))

def bend_ctr_t_n_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_14(ops, xs, c, r)

def bend_ctr_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kImgKeepPlan"), bc_K_MkImgKeepPlan(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kSuffixPlan"), bc_K_MkSuffixPlan(ops, xs), bad(ops)))

def bend_ctr_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "atNil"), bc_K_NatNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "atCons"), bc_K_NatCons(ops, xs), bad(ops)))

def bend_ctr_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 50), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Pass1(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 51), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 50), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Pass2(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 51), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Pass3(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_27(ops, xs, c, r)

def bend_ctr_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_26(ops, xs, r), bad(ops))

def bend_ctr_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_25(ops, xs, c, r)

def bend_ctr_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_24(ops, xs, r), bad(ops))

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_23(ops, xs, c, r)

def bend_ctr_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_22(ops, xs, r), bad(ops))

def bend_ctr_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_21(ops, xs, c, r)

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), bend_ctr_t_n_7(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_ctr_t_n_13(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_18(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_ctr_t_n_19(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), bend_ctr_t_n_20(ops, xs, r), bad(ops)))))

def bend_ctr_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_5(ops, xs, c, r)

def bend_ctr_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_ctr_t_n_4(ops, xs, r), bad(ops))

def bend_ctr_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_3(ops, xs, c, r)

def bend_ctr_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), bc_False(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_ctr_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), bc_True(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_1(ops, xs, c, r)

def bend_ctr(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  bend_ctr_t(ops, xs, s)

def bend_call_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nd"), opfn_o_and(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "r"), opfn_o_or(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_11(ops, xs, c, r)

def bend_call_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_10(ops, xs, r), bad(ops))

def bend_call_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_9(ops, xs, c, r)

def bend_call_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_8(ops, xs, r), bad(ops))

def bend_call_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_7(ops, xs, c, r)

def bend_call_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_call_t_n_6(ops, xs, r), bad(ops))

def bend_call_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_5(ops, xs, c, r)

def bend_call_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_call_t_n_4(ops, xs, r), bad(ops))

def bend_call_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_3(ops, xs, c, r)

def bend_call_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "_collapse_const_union"), fn_can_collapse_const_union(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "_narrow_root_branch"), fn_can_narrow_root_branch(ops, xs), bad(ops)))

def bend_call_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_call_t_n_20(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "_siblings"), fn_cap_siblings(ops, xs), bad(ops)), bad(ops)))

def bend_call_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_19(ops, xs, c, r)

def bend_call_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_18(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ip_plan_len"), fn_clip_plan_len(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mpute_history_budget"), fn_compute_history_budget(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_17(ops, xs, c, r)

def bend_call_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "lip"), fn_plan_clip(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mage_keep"), fn_plan_image_keep(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "uffix_fit"), fn_plan_suffix_fit(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ool_ref_count"), fn_plan_tool_ref_count(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_30(ops, xs, c, r)

def bend_call_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_29(ops, xs, r), bad(ops))

def bend_call_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_28(ops, xs, c, r)

def bend_call_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_call_t_n_27(ops, xs, r), bad(ops))

def bend_call_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_26(ops, xs, c, r)

def bend_call_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_25(ops, xs, r), bad(ops))

def bend_call_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_24(ops, xs, c, r)

def bend_call_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ss_rank"), fn_pass_rank(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_23(ops, xs, r), bad(ops)))

def bend_call_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_22(ops, xs, c, r)

def bend_call_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "elect_compaction_pass"), fn_select_compaction_pass(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "hould_preserve_verbatim"), fn_should_preserve_verbatim(ops, xs), bad(ops)))

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "s_bridge_discoverable"), fn_is_bridge_discoverable(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "at_list_len"), fn_nat_list_len(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_call_t_n_21(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_31(ops, xs, r), bad(ops)))))

def bend_call_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_15(ops, xs, c, r)

def bend_call_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_14(ops, xs, r), bad(ops))

def bend_call_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_13(ops, xs, c, r)

def bend_call_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_geb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_gtb(ops, xs), bad(ops)))

def bend_call_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_ltb(ops, xs), bad(ops)))

def bend_call_t_go_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "q"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_call_t_n_46(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_47(ops, xs, r), bad(ops))))

def bend_call_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_45(ops, xs, c, r)

def bend_call_t_go_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_44(ops, xs, r), bad(ops))

def bend_call_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_43(ops, xs, c, r)

def bend_call_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_42(ops, xs, r), bad(ops))

def bend_call_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_41(ops, xs, c, r)

def bend_call_t_go_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "x"), p_max(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n"), p_min(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "l"), opfn_o_mul(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_49(ops, xs, c, r)

def bend_call_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dd"), opfn_o_add(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_40(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_48(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), opfn_o_sub(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_39(ops, xs, c, r)

def bend_call_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_38(ops, xs, r), bad(ops))

def bend_call_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_37(ops, xs, c, r)

def bend_call_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_36(ops, xs, r), bad(ops))

def bend_call_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_35(ops, xs, c, r)

def bend_call_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_34(ops, xs, r), bad(ops))

def bend_call_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_33(ops, xs, c, r)

def bend_call_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "mg_kept_bytes"), fn_img_kept_bytes(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "mg_kept_count"), fn_img_kept_count(ops, xs), bad(ops)))

def bend_call_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uffix_kept_cost"), fn_suffix_kept_cost(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uffix_total_count"), fn_suffix_total_count(ops, xs), bad(ops)))

def bend_call_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_32(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_50(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_51(ops, xs, r), bad(ops)))))

def bend_call_t(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_1(ops, xs, c, r)

def bend_call(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  bend_call_t(ops, xs, s)

def bend_pred(+ops: Ops, loose: Bool, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Type:
  bad_prop(loose)

def val_lv(-ops: Ops, v: Val<Ty, El(ops)>) -> LV<Val<Ty, El(ops)>, B.Bin>:
  LBad{}

def lim_call(-ops: Ops, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>) -> LV<Val<Ty, El(ops)>, B.Bin>:
  LBad{}

# --- What src/laws.rt says ---

def digits(s: String, acc: Nat) -> Nat:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, r}: digits(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(c), 48n)))
def eval_name(+ops: Ops, m: Maybe<&2, Val<Ty, El(ops)>>, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:
  match m xs:
    case Some{v} Nil{}: k(v)
    case Some{_} _: k(bad(ops))
    case None{} +xs: call_name(ops, s, xs, k)
def eval_rt(+ops: Ops, t: T, +env: List<&2, Bind<Ty, El(ops)>>, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:
  match t xs:
    case Nm{+s} +xs: eval_name(ops, look_env(Ty, El(ops), env, s), s, xs, k)
    case Nu{s} Nil{}: k(mk_num(ops, digits(s, 0n)))
    case Ap{f, x} +xs: eval_rt(ops, x, env, Nil{}, vx => eval_rt(ops, f, env, vx <> xs, k))
    case Pa{u} +xs: eval_rt(ops, u, env, xs, k)
    case Op{o, x, y} Nil{}: eval_rt(ops, x, env, Nil{}, vx => eval_rt(ops, y, env, Nil{}, vy => k(op_val(ops, o, vx, vy))))
    case _ _: k(bad(ops))
def eval_lit(+ops: Ops, t: T, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match t xs:
    case Nm{s} xs: name_val(ops, s, xs)
    case Nu{s} Nil{}: mk_num(ops, digits(s, 0n))
    case Ap{f, x} xs: eval_lit(ops, f, eval_lit(ops, x, Nil{}) <> xs)
    case Pa{u} xs: eval_lit(ops, u, xs)
    case Op{o, x, y} Nil{}: op_val(ops, o, eval_lit(ops, x, Nil{}), eval_lit(ops, y, Nil{}))
    case _ _: bad(ops)
def says_cl(+ops: Ops, +loose: Bool, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match c:
    case CPa{u}: says_cl(ops, loose, u, env)
    case COr{a, b}: Or(says_cl(ops, loose, a, env), says_cl(ops, loose, b, env))
    case CEq{l, r}: eval_rt(ops, l, env, Nil{}, vl => eval_rt(ops, r, env, Nil{}, vr => same_val(ops, loose, vl, vr)))
    case CNe{l, r}: eval_rt(ops, l, env, Nil{}, vl => eval_rt(ops, r, env, Nil{}, vr => diff_val(ops, loose, vl, vr)))
def bind_vars(+ops: Ops, vs: List<&2, String>, +ty: Ty, +env: List<&2, Bind<Ty, El(ops)>>, k: List<&2, Bind<Ty, El(ops)>> -> Type) -> Type:
  match vs:
    case Nil{}: k(env)
    case v <> more: @x: El(ops, ty) -> bind_vars(ops, more, ty, Bind{v, Val{ty, x}} <> env, k)

type CQ is Data:
  CUser{}
  CErased{}
  CLimit{}

type LBind<-Ty: Data, -El: Ty -> Type> is Data:
  LBind{k: String, v: LV<Val<Ty, El>, B.Bin>}

def look_lv(-Ty: Data, -El: Ty -> Type, env: List<&2, LBind<Ty, El>>, +s: String) -> Maybe<&2, LV<Val<Ty, El>, B.Bin>>:
  match env:
    case Nil{}: None{}
    case LBind{k, v} <> r: Bool.pick(Maybe<&2, LV<Val<Ty, El>, B.Bin>>, String.eq(k, s), Some{v}, look_lv(Ty, El, r, s))

def env_lv(-ops: Ops, env: List<&2, Bind<Ty, El(ops)>>) -> List<&2, LBind<Ty, El(ops)>>:
  match env:
    case Nil{}: Nil{}
    case Bind{k, v} <> r: LBind{k, val_lv(ops, v)} <> env_lv(ops, r)

def lim_op(-Ty: Data, -El: Ty -> Type, +o: String, x: LV<Val<Ty, El>, B.Bin>, y: LV<Val<Ty, El>, B.Bin>) -> LV<Val<Ty, El>, B.Bin>:
  match x y:
    case LBoo{a} LBoo{b}:
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "&&"), LBoo{Bool.and(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "||"), LBoo{Bool.or(a, b)}, LBad{}))
    case LNum{a} LNum{b}:
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "+"), LNum{B.bin_add(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "-"), LNum{B.bin_sub(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "*"), LNum{B.bin_mul(a, b)}, LBad{})))
    case _ _: LBad{}

def lim_prim(
  -ops: Ops, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match xs:
    case Nil{}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "true"), LBoo{True{}},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "false"), LBoo{False{}}, lim_call(ops, s, Nil{})))
    case Con{LBoo{a}, Nil{}}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "not"), LBoo{Bool.not(a)}, lim_call(ops, s, [LBoo{a}]))
    case Con{LNum{a}, Con{LNum{b}, Nil{}}}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "leb"), LBoo{B.bin_is_le(a, b)},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "ltb"), LBoo{B.bin_is_lt(a, b)},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "eqb"), LBoo{B.bin_is_eq(a, b)},
        lim_call(ops, s, [LNum{a}, LNum{b}]))))
    case rest: lim_call(ops, s, rest)

def eval_lim_res(
  -ops: Ops, m: Maybe<&2, LV<Val<Ty, El(ops)>, B.Bin>>, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match m:
    case Some{v}:
      match xs:
        case Nil{}: v
        case _: LBad{}
    case None{}: lim_prim(ops, s, xs)

def eval_lim(
  -ops: Ops, t: T, +env: List<&2, LBind<Ty, El(ops)>>, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match t:
    case Nm{+s}: eval_lim_res(ops, look_lv(Ty, El(ops), env, s), s, xs)
    case Nu{s}:
      match xs:
        case Nil{}: LNum{B.dec_to_bin(s)}
        case _: LBad{}
    case Pa{u}: eval_lim(ops, u, env, xs)
    case Ap{f, x}:
      eval_lim(ops, f, env,
        eval_lim(ops, x, env, Nil{}) <> xs)
    case Op{o, x, y}:
      match xs:
        case Nil{}:
          lim_op(Ty, El(ops), o,
            eval_lim(ops, x, env, Nil{}),
            eval_lim(ops, y, env, Nil{}))
        case _: LBad{}
    case _: LBad{}

def is_some_lv(-Ty: Data, -El: Ty -> Type, m: Maybe<&2, LV<Val<Ty, El>, B.Bin>>) -> Bool:
  match m:
    case Some{_}: True{}
    case None{}: False{}

def has_bound_var(-Ty: Data, -El: Ty -> Type, t: T, +env: List<&2, LBind<Ty, El>>) -> Bool:
  match t:
    case Nm{s}: is_some_lv(Ty, El, look_lv(Ty, El, env, s))
    case Nu{_}: False{}
    case Pa{u}: has_bound_var(Ty, El, u, env)
    case Ap{f, x}: Bool.or(has_bound_var(Ty, El, f, env), has_bound_var(Ty, El, x, env))
    case Op{_, x, y}: Bool.or(has_bound_var(Ty, El, x, env), has_bound_var(Ty, El, y, env))
    case _: False{}

def lim_eq_ty(-Ty: Data, -El: Ty -> Type, loose: Bool, u: LV<Val<Ty, El>, B.Bin>, v: LV<Val<Ty, El>, B.Bin>) -> Type:
  match u v:
    case LBoo{a} LBoo{b}: {a == b : Bool}
    case LNum{a} LNum{b}: {a == b : B.Bin}
    case _ _: bad_prop(loose)

def says_lim_cl(
  -ops: Ops, +loose: Bool, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>
) -> Type:
  match c:
    case CPa{u}: says_lim_cl(ops, loose, u, env)
    case CEq{+l, r}:
      +lenv = env_lv(ops, env)
      guard_prop(has_bound_var(Ty, El(ops), l, lenv), loose,
        lim_eq_ty(Ty, El(ops), loose,
          eval_lim(ops, l, lenv, Nil{}),
          eval_lim(ops, r, lenv, Nil{})))
    case _: bad_prop(loose)

def cond_arrow(qs: List<&2, CQ>, -U: Type, -L: Type, k: List<&2, CQ> -> Type) -> Type:
  match qs:
    case Nil{}: @h: U -> k(Nil{})
    case CUser{} <> more: @h: U -> k(more)
    case CErased{} <> more: @-h: U -> k(more)
    case CLimit{} <> more: @-h: L -> k(more)

def rt_ty_ok(+ty: String) -> Bool:
  +t = rt_type_of(ty)
  +n = ty_name(t)
  Bool.and(Bool.not(is_bad(t)), Bool.and(Bool.not(is_pr(t)), Bool.or(String.eq(ty, n), String.eq(ty, String.append("specs.", n)))))
def says_law(+ops: Ops, +loose: Bool, l: Law, +env: List<&2, Bind<Ty, El(ops)>>, qs: List<&2, CQ>) -> Type:
  match l:
    case LClaim{c}: says_cl(ops, loose, c, env)
    case LFor{vs, +ty, rest}: guard_prop(rt_ty_ok(ty), loose, bind_vars(ops, vs, rt_type_of(ty), env, e => says_law(ops, loose, rest, e, qs)))
    case LCond{+c, rest}:
      cond_arrow(qs, says_cl(ops, Bool.not(loose), c, env), says_lim_cl(ops, Bool.not(loose), c, env),
        q => says_law(ops, loose, rest, env, q))
def says_rt(+ops: Ops, r: RtLaw, qs: List<&2, CQ>, loose: Bool) -> Type:
  RtLaw{_, _, body} = r
  says_law(ops, loose, body, Nil{}, qs)

# --- What LAWS.bend says ---

def one_val(-ops: Ops, vs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match vs:
    case Con{v, Nil{}}: v
    case _: bad(ops)
def tpl_key(ts: List<&2, String>) -> String:
  match ts:
    case Nil{}: ""
    case t <> r: cat(["~", t, tpl_key(r)])
# A term gives one value, and a list of arguments gives the value of each.
def eval_bt(+ops: Ops, t: BT, +env: List<&2, Bind<Ty, El(ops)>>) -> List<&2, Val<Ty, El(ops)>>:
  match t:
    case BVar{+s}: [Maybe.default(&2, Val<Ty, El(ops)>, look_env(Ty, El(ops), env, s), bad(ops))]
    case BNat{s}: [mk_num(ops, digits(s, 0n))]
    case BStr{s}: [bend_str(ops, s)]
    case BSucc{x}: [bend_succ(ops, one_val(ops, eval_bt(ops, x, env)))]
    case BCons{h, _, _, tl}: [bend_cons(ops, one_val(ops, eval_bt(ops, h, env)), one_val(ops, eval_bt(ops, tl, env)))]
    case BCon{name, args}: [bend_ctr(ops, name, eval_bt(ops, args, env))]
    case BCall{name, tpls, args}: [bend_call(ops, String.append(name, tpl_key(tpls)), eval_bt(ops, args, env))]
    case BList{items}: [bend_list(ops, eval_bt(ops, items, env))]
    case BTNil{}: Nil{}
    case BTOne{_, x}: [one_val(ops, eval_bt(ops, x, env))]
    case BTMore{_, x, rest}: one_val(ops, eval_bt(ops, x, env)) <> eval_bt(ops, rest, env)
def says_bprop(+ops: Ops, +loose: Bool, p: BProp, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match p:
    case BPEq{_, l, _, _, r, _, _, +ty, _}: same_val_at(ops, loose, bend_type_of(ty), one_val(ops, eval_bt(ops, l, env)), one_val(ops, eval_bt(ops, r, env)))
    case BPNe{_, l, _, _, r, _, _, +ty, _}: diff_val_at(ops, loose, bend_type_of(ty), one_val(ops, eval_bt(ops, l, env)), one_val(ops, eval_bt(ops, r, env)))
    case BPAnd{a, _, _, b}: Pair(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPOrBar{a, _, _, b}: Or(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPOrCall{a, _, b}: Or(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPPred{name, args}: bend_pred(ops, loose, name, eval_bt(ops, args, env))
def for_val(+ops: Ops, q: BQ, +ty: Ty, k: Val<Ty, El(ops)> -> Type) -> Type:
  match q:
    case BQ0{}: @-x: El(ops, ty) -> k(Val{ty, x})
    case _: @x: El(ops, ty) -> k(Val{ty, x})
def for_prop(q: BQ, -A: Type, -B: Type) -> Type:
  match q:
    case BQ0{}: @-h: A -> B
    case _: @h: A -> B
def says_blaw(+ops: Ops, +loose: Bool, b: BLaw, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match b:
    case BLawEnd{_, prop}: says_bprop(ops, loose, prop, env)
    case BLawForVal{q, name, +ty, rest}: guard_prop(Bool.not(is_bad(bend_type_of(ty))), loose, for_val(ops, q, bend_type_of(ty), v => says_blaw(ops, loose, rest, Bind{name, v} <> env)))
    case BLawForProp{q, _, prop, rest}: for_prop(q, says_bprop(ops, Bool.not(loose), prop, env), says_blaw(ops, loose, rest, env))
def says_bend(+ops: Ops, b: BendLaw, loose: Bool) -> Type:
  BendLaw{_, body} = b
  says_blaw(ops, loose, body, Nil{})

# --- ADT correspondence: each non-builtin Ty matches its `pub data` in specs/Lib.antt ---

type Boxed<-A: Type> is Data:
  Boxed{-val: A}
type AlgNil is Data:
  AlgNil{}
type AlgCons<-A: Type, -B: Data> is Data:
  AlgCons{-head: A, tail: B}
def ap_box(-A: Type, -B: Type, bf: Boxed<@-a: A -> B>, ba: Boxed<A>) -> Boxed<B>:
  match bf ba:
    case Boxed{f} Boxed{a}: Boxed{f(a)}
def bind_box(-R: Type, b: Boxed<R>, k: @-r: R -> Type) -> Type:
  match b:
    case Boxed{r}: k(r)
def field_ty_go(+ops: Ops, is_rec: Bool, R: Type, +ty: Ty) -> Type:
  match is_rec:
    case True{}: R
    case False{}: El(ops, ty)
def ctor_alg(+ops: Ops, +dname: String, R: Type, fs: List<&2, String>) -> Type:
  match fs:
    case Nil{}: R
    case +f <> rest:
      @-x: field_ty_go(ops, String.eq(f, dname), R, rt_type_of(f)) -> ctor_alg(ops, dname, R, rest)
def data_algs(+ops: Ops, +dname: String, R: Type, cs: List<&2, CtorDecl>) -> Data:
  match cs:
    case Nil{}: AlgNil
    case CtorDecl{_, fs, _} <> rest:
      AlgCons<ctor_alg(ops, dname, R, fs), data_algs(ops, dname, R, rest)>
def ctor_step_go(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  +fn: String, rest: List<&2, String>,
  is_rec: Bool,
  -a: @-x: field_ty_go(ops, is_rec, R, rt_type_of(fn)) -> ctor_alg(ops, dname, R, rest),
  -c: @-x: field_ty_go(ops, is_rec, El(ops, ty), rt_type_of(fn)) -> ctor_alg(ops, dname, El(ops, ty), rest)) -> Type:
  match is_rec a c:
    case True{} a c:
      @x: El(ops, ty) -> bind_box(R, f(x), r => ctor_step(ops, dname, ty, R, f, rest, a(r), c(x)))
    case False{} a c:
      @x: El(ops, rt_type_of(fn)) -> ctor_step(ops, dname, ty, R, f, rest, a(x), c(x))
def ctor_step(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  fs: List<&2, String>,
  -a: ctor_alg(ops, dname, R, fs),
  -c: ctor_alg(ops, dname, El(ops, ty), fs)) -> Type:
  match fs a c:
    case Nil{} a c: {f(c) == Boxed{a} : Boxed<R>}
    case +fn <> rest a c:
      ctor_step_go(ops, dname, ty, R, f, fn, rest, String.eq(fn, dname), a, c)
def ctors_step(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  cs: List<&2, CtorDecl>,
  algs: data_algs(ops, dname, R, cs),
  ins: data_algs(ops, dname, El(ops, ty), cs)) -> Type:
  match cs algs ins:
    case Nil{} _ _: Unit
    case CtorDecl{_, fs, _} <> rest AlgCons{a, as} AlgCons{c, cs_in}:
      Pair(ctor_step(ops, dname, ty, R, f, fs, a, c), ctors_step(ops, dname, ty, R, f, rest, as, cs_in))
def data_ctors_of(m: Maybe<&2, DataDecl>) -> List<&2, CtorDecl>:
  match m:
    case None{}: Nil{}
    case Some{DataDecl{_, cs}}: cs
def field_name_ok(+dname: String, +f: String) -> Bool:
  +t = rt_type_of(f)
  Bool.or(String.eq(f, dname), Bool.and(Bool.not(is_bad(t)), Bool.and(Bool.not(is_pr(t)), String.eq(f, ty_name(t)))))
def ctor_fields_ok(+dname: String, fs: List<&2, String>) -> Bool:
  match fs:
    case Nil{}: True{}
    case f <> r: Bool.and(field_name_ok(dname, f), ctor_fields_ok(dname, r))
def ctors_fields_ok(+dname: String, cs: List<&2, CtorDecl>) -> Bool:
  match cs:
    case Nil{}: True{}
    case CtorDecl{_, fs, res} <> r: Bool.and(String.eq(res, dname), Bool.and(ctor_fields_ok(dname, fs), ctors_fields_ok(dname, r)))
def data_iso_go(+ops: Ops, m: Maybe<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(m)) -> @x: El(ops, ty) -> Boxed<R>,
  ins: data_algs(ops, dname, El(ops, ty), data_ctors_of(m))) -> Type:
  match m fold ins:
    case None{} _ _: Empty
    case Some{DataDecl{_, +cs}} fold ins:
      guard_prop(Bool.and(Bool.not(is_bad(ty)), ctors_fields_ok(dname, cs)), False{},
        Pair(
          @-R: Type -> @algs: data_algs(ops, dname, R, cs) -> ctors_step(ops, dname, ty, R, fold(R, algs), cs, algs, ins),
          @x: El(ops, ty) -> {fold(El(ops, ty), ins, x) == Boxed{x} : Boxed<El(ops, ty)>}))
def data_iso(+ops: Ops, ds: List<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(find_data_go(ds, dname))) -> @x: El(ops, ty) -> Boxed<R>,
  ins: data_algs(ops, dname, El(ops, ty), data_ctors_of(find_data_go(ds, dname)))) -> Type:
  data_iso_go(ops, find_data_go(ds, dname), dname, ty, fold, ins)
def data_pr_ok_go(+ops: Ops, m: Maybe<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(m)) -> @x: El(ops, ty) -> Boxed<R>) -> Type:
  match m fold:
    case Some{DataDecl{_, Con{CtorDecl{_, +fs, +res}, Nil{}}}} _:
      guard_prop(Bool.and(Bool.not(is_bad(ty)), Bool.and(is_pr(ty), Bool.and(String.eq(res, dname), ctor_fields_ok(dname, fs)))), False{}, Unit)
    case _ _: Empty
def data_pr_ok(+ops: Ops, ds: List<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(find_data_go(ds, dname))) -> @x: El(ops, ty) -> Boxed<R>) -> Type:
  data_pr_ok_go(ops, find_data_go(ds, dname), dname, ty, fold)
def data_is_text_go(m: Maybe<&2, DataDecl>) -> Bool:
  match m:
    case Some{DataDecl{_, Con{CtorDecl{"SNil", Nil{}, "Text"}, Con{CtorDecl{"SCon", Con{"ℕ", Con{"Text", Nil{}}}, "Text"}, Nil{}}}}}: True{}
    case _: False{}
def data_is_text(ds: List<&2, DataDecl>) -> Bool:
  data_is_text_go(find_data_go(ds, "Text"))
def ctors_field_lists(cs: List<&2, CtorDecl>) -> List<&2, List<&2, String>>:
  match cs:
    case Nil{}: Nil{}
    case CtorDecl{_, fs, _} <> r: fs <> ctors_field_lists(r)
def str_lists_eq(a: List<&2, List<&2, String>>, b: List<&2, List<&2, String>>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> r y <> q: Bool.and(str_list_eq(x, y), str_lists_eq(r, q))
    case _ _: False{}
def data_erased_go(m: Maybe<&2, DataDecl>, +dname: String, want: List<&2, List<&2, String>>) -> Bool:
  match m:
    case Some{DataDecl{_, +cs}}: Bool.and(ctors_fields_ok(dname, cs), str_lists_eq(ctors_field_lists(cs), want))
    case None{}: False{}
def data_erased_ok(ds: List<&2, DataDecl>, +ty: Ty, +dname: String, want: List<&2, List<&2, String>>) -> Bool:
  Bool.and(String.eq(ty_name(ty), dname), data_erased_go(find_data_go(ds, dname), dname, want))

# Lemmas for the laws. Bend checks them, so nobody has to trust them.

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law ge_eq_le:
  for a: Nat
  for b: Nat
  {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}
def ge_eq_le(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: ge_eq_le(p, q)

law cast_ge_to_le:
  for +a: Nat
  for +b: Nat
  for -c: Bool
  for e: {Nat.is_ge(a, b) == c : Bool}
  {Nat.is_le(b, a) == c : Bool}
def cast_ge_to_le(a, b, c, e):
  %ge_eq_le(a, b) : {_ == c : Bool}
  e

law cast_le_to_ge:
  for +a: Nat
  for +b: Nat
  for -c: Bool
  for e: {Nat.is_le(b, a) == c : Bool}
  {Nat.is_ge(a, b) == c : Bool}
def cast_le_to_ge(a, b, c, e):
  %Equal.sym(Bool, Nat.is_ge(a, b), Nat.is_le(b, a), ge_eq_le(a, b)) : {_ == c : Bool}
  e

law box_case:
  for -A: Type
  for -P: @b: Boxed<A> -> Type
  for f: @-a: A -> P(Boxed{a})
  for b: Boxed<A>
  P(b)
def box_case(A, P, f, b):
  match b:
    case Boxed{a}: f(a)


# ---------------------------------------------------------------------------
# ADT correspondence: each non-builtin Ty matches its `pub data` in specs/Lib.antt.
# ---------------------------------------------------------------------------
def fold_T_ClipPlan_go(-R: Type, -a_0: ctor_alg(real_ops(), "ClipPlan", R, []), -a_1: ctor_alg(real_ops(), "ClipPlan", R, ["ℕ", "ℕ", "ℕ"]), x: K.ClipPlan) -> Boxed<R>:
  match x:
    case K.ClipUnchanged{}: Boxed{a_0}
    case K.ClipSlices{x0, x1, x2}: Boxed{a_1(x0, x1, x2)}

def fold_T_ClipPlan(-R: Type, algs: data_algs(real_ops(), "ClipPlan", R, [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}]), x: K.ClipPlan) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_ClipPlan_go(R, a_0, a_1, x)

def in_T_ClipPlan() -> data_algs(real_ops(), "ClipPlan", K.ClipPlan, [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}]):
  AlgCons{K.ClipUnchanged{}, AlgCons{x0 => x1 => x2 => K.ClipSlices{x0, x1, x2}, AlgNil{}}}

law in_fold_T_ClipPlan:
  for x: K.ClipPlan
  {fold_T_ClipPlan_go(K.ClipPlan, (K.ClipUnchanged{}), (x0 => x1 => x2 => K.ClipSlices{x0, x1, x2}), x) == Boxed{x} : Boxed<K.ClipPlan>}
def in_fold_T_ClipPlan(x):
  match x:
    case K.ClipUnchanged{}: {==}
    case K.ClipSlices{x0, x1, x2}: {==}

law iso_T_ClipPlan_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ClipPlan", R, [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}])
  ctors_step(real_ops(), "ClipPlan", T_ClipPlan{}, R, fold_T_ClipPlan(R, algs), [CtorDecl{"ClipUnchanged", [], "ClipPlan"}, CtorDecl{"ClipSlices", ["ℕ", "ℕ", "ℕ"], "ClipPlan"}], algs, in_T_ClipPlan())
def iso_T_ClipPlan_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => x1 => x2 => {==}, Unit{}}}

law data_iso_T_ClipPlan:
  data_iso(real_ops(), spec_datas(), ty_name(T_ClipPlan{}), T_ClipPlan{}, fold_T_ClipPlan, in_T_ClipPlan())
def data_iso_T_ClipPlan():
  Tuple{iso_T_ClipPlan_step, in_fold_T_ClipPlan}

def fold_T_ImgKeepPlan_go(-R: Type, -a_0: ctor_alg(real_ops(), "ImgKeepPlan", R, ["ℕ", "ℕ", "ℕ"]), x: K.ImgKeepPlan) -> Boxed<R>:
  match x:
    case K.MkImgKeepPlan{x0, x1, x2}: Boxed{a_0(x0, x1, x2)}

def fold_T_ImgKeepPlan(-R: Type, algs: data_algs(real_ops(), "ImgKeepPlan", R, [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}]), x: K.ImgKeepPlan) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_ImgKeepPlan_go(R, a_0, x)

def in_T_ImgKeepPlan() -> data_algs(real_ops(), "ImgKeepPlan", K.ImgKeepPlan, [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}]):
  AlgCons{x0 => x1 => x2 => K.MkImgKeepPlan{x0, x1, x2}, AlgNil{}}

law in_fold_T_ImgKeepPlan:
  for x: K.ImgKeepPlan
  {fold_T_ImgKeepPlan_go(K.ImgKeepPlan, (x0 => x1 => x2 => K.MkImgKeepPlan{x0, x1, x2}), x) == Boxed{x} : Boxed<K.ImgKeepPlan>}
def in_fold_T_ImgKeepPlan(x):
  match x:
    case K.MkImgKeepPlan{x0, x1, x2}: {==}

law iso_T_ImgKeepPlan_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ImgKeepPlan", R, [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}])
  ctors_step(real_ops(), "ImgKeepPlan", T_ImgKeepPlan{}, R, fold_T_ImgKeepPlan(R, algs), [CtorDecl{"MkImgKeepPlan", ["ℕ", "ℕ", "ℕ"], "ImgKeepPlan"}], algs, in_T_ImgKeepPlan())
def iso_T_ImgKeepPlan_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => {==}, Unit{}}

law data_iso_T_ImgKeepPlan:
  data_iso(real_ops(), spec_datas(), ty_name(T_ImgKeepPlan{}), T_ImgKeepPlan{}, fold_T_ImgKeepPlan, in_T_ImgKeepPlan())
def data_iso_T_ImgKeepPlan():
  Tuple{iso_T_ImgKeepPlan_step, in_fold_T_ImgKeepPlan}

def fold_T_NatList_go(-R: Type, -a_0: ctor_alg(real_ops(), "NatList", R, []), -a_1: ctor_alg(real_ops(), "NatList", R, ["ℕ", "NatList"]), x: K.NatList) -> Boxed<R>:
  match x:
    case K.NatNil{}: Boxed{a_0}
    case K.NatCons{x0, x1}: ap_box(R, R, Boxed{r1 => a_1(x0, r1)}, fold_T_NatList_go(R, a_0, a_1, x1))

def fold_T_NatList(-R: Type, algs: data_algs(real_ops(), "NatList", R, [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}]), x: K.NatList) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_NatList_go(R, a_0, a_1, x)

def in_T_NatList() -> data_algs(real_ops(), "NatList", K.NatList, [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}]):
  AlgCons{K.NatNil{}, AlgCons{x0 => x1 => K.NatCons{x0, x1}, AlgNil{}}}

law in_fold_T_NatList:
  for x: K.NatList
  {fold_T_NatList_go(K.NatList, (K.NatNil{}), (x0 => x1 => K.NatCons{x0, x1}), x) == Boxed{x} : Boxed<K.NatList>}
def in_fold_T_NatList(x):
  match x:
    case K.NatNil{}: {==}
    case K.NatCons{x0, x1}:
      %Equal.sym(Boxed<K.NatList>, fold_T_NatList_go(K.NatList, (K.NatNil{}), (x0 => x1 => K.NatCons{x0, x1}), x1), Boxed{x1}, in_fold_T_NatList(x1)) : {ap_box(K.NatList, K.NatList, Boxed{r1 => K.NatCons{x0, r1}}, _) == Boxed{K.NatCons{x0, x1}} : Boxed<K.NatList>}
      {==}

law iso_T_NatList_step:
  for -R: Type
  for algs: data_algs(real_ops(), "NatList", R, [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}])
  ctors_step(real_ops(), "NatList", T_NatList{}, R, fold_T_NatList(R, algs), [CtorDecl{"NatNil", [], "NatList"}, CtorDecl{"NatCons", ["ℕ", "NatList"], "NatList"}], algs, in_T_NatList())
def iso_T_NatList_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => x1 => box_case(R, b0 => bind_box(R, b0, r1 => {ap_box(R, R, Boxed{u1 => a_1(x0, u1)}, b0) == Boxed{a_1(x0, r1)} : Boxed<R>}), r1 => {==}, fold_T_NatList_go(R, a_0, a_1, x1)), Unit{}}}

law data_iso_T_NatList:
  data_iso(real_ops(), spec_datas(), ty_name(T_NatList{}), T_NatList{}, fold_T_NatList, in_T_NatList())
def data_iso_T_NatList():
  Tuple{iso_T_NatList_step, in_fold_T_NatList}

def fold_T_PassId_go(-R: Type, -a_0: ctor_alg(real_ops(), "PassId", R, []), -a_1: ctor_alg(real_ops(), "PassId", R, []), -a_2: ctor_alg(real_ops(), "PassId", R, []), x: K.PassId) -> Boxed<R>:
  match x:
    case K.Pass1{}: Boxed{a_0}
    case K.Pass2{}: Boxed{a_1}
    case K.Pass3{}: Boxed{a_2}

def fold_T_PassId(-R: Type, algs: data_algs(real_ops(), "PassId", R, [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}]), x: K.PassId) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_PassId_go(R, a_0, a_1, a_2, x)

def in_T_PassId() -> data_algs(real_ops(), "PassId", K.PassId, [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}]):
  AlgCons{K.Pass1{}, AlgCons{K.Pass2{}, AlgCons{K.Pass3{}, AlgNil{}}}}

law in_fold_T_PassId:
  for x: K.PassId
  {fold_T_PassId_go(K.PassId, (K.Pass1{}), (K.Pass2{}), (K.Pass3{}), x) == Boxed{x} : Boxed<K.PassId>}
def in_fold_T_PassId(x):
  match x:
    case K.Pass1{}: {==}
    case K.Pass2{}: {==}
    case K.Pass3{}: {==}

law iso_T_PassId_step:
  for -R: Type
  for algs: data_algs(real_ops(), "PassId", R, [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}])
  ctors_step(real_ops(), "PassId", T_PassId{}, R, fold_T_PassId(R, algs), [CtorDecl{"Pass1", [], "PassId"}, CtorDecl{"Pass2", [], "PassId"}, CtorDecl{"Pass3", [], "PassId"}], algs, in_T_PassId())
def iso_T_PassId_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_PassId:
  data_iso(real_ops(), spec_datas(), ty_name(T_PassId{}), T_PassId{}, fold_T_PassId, in_T_PassId())
def data_iso_T_PassId():
  Tuple{iso_T_PassId_step, in_fold_T_PassId}

def fold_T_SchemaKwClass_go(-R: Type, -a_0: ctor_alg(real_ops(), "SchemaKwClass", R, []), -a_1: ctor_alg(real_ops(), "SchemaKwClass", R, []), -a_2: ctor_alg(real_ops(), "SchemaKwClass", R, []), -a_3: ctor_alg(real_ops(), "SchemaKwClass", R, []), -a_4: ctor_alg(real_ops(), "SchemaKwClass", R, []), -a_5: ctor_alg(real_ops(), "SchemaKwClass", R, []), x: K.SchemaKwClass) -> Boxed<R>:
  match x:
    case K.KwStructural{}: Boxed{a_0}
    case K.KwSchemaMap{}: Boxed{a_1}
    case K.KwLiteral{}: Boxed{a_2}
    case K.KwConstraint{}: Boxed{a_3}
    case K.KwAnnotation{}: Boxed{a_4}
    case K.KwOther{}: Boxed{a_5}

def fold_T_SchemaKwClass(-R: Type, algs: data_algs(real_ops(), "SchemaKwClass", R, [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}]), x: K.SchemaKwClass) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}: fold_T_SchemaKwClass_go(R, a_0, a_1, a_2, a_3, a_4, a_5, x)

def in_T_SchemaKwClass() -> data_algs(real_ops(), "SchemaKwClass", K.SchemaKwClass, [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}]):
  AlgCons{K.KwStructural{}, AlgCons{K.KwSchemaMap{}, AlgCons{K.KwLiteral{}, AlgCons{K.KwConstraint{}, AlgCons{K.KwAnnotation{}, AlgCons{K.KwOther{}, AlgNil{}}}}}}}

law in_fold_T_SchemaKwClass:
  for x: K.SchemaKwClass
  {fold_T_SchemaKwClass_go(K.SchemaKwClass, (K.KwStructural{}), (K.KwSchemaMap{}), (K.KwLiteral{}), (K.KwConstraint{}), (K.KwAnnotation{}), (K.KwOther{}), x) == Boxed{x} : Boxed<K.SchemaKwClass>}
def in_fold_T_SchemaKwClass(x):
  match x:
    case K.KwStructural{}: {==}
    case K.KwSchemaMap{}: {==}
    case K.KwLiteral{}: {==}
    case K.KwConstraint{}: {==}
    case K.KwAnnotation{}: {==}
    case K.KwOther{}: {==}

law iso_T_SchemaKwClass_step:
  for -R: Type
  for algs: data_algs(real_ops(), "SchemaKwClass", R, [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}])
  ctors_step(real_ops(), "SchemaKwClass", T_SchemaKwClass{}, R, fold_T_SchemaKwClass(R, algs), [CtorDecl{"KwStructural", [], "SchemaKwClass"}, CtorDecl{"KwSchemaMap", [], "SchemaKwClass"}, CtorDecl{"KwLiteral", [], "SchemaKwClass"}, CtorDecl{"KwConstraint", [], "SchemaKwClass"}, CtorDecl{"KwAnnotation", [], "SchemaKwClass"}, CtorDecl{"KwOther", [], "SchemaKwClass"}], algs, in_T_SchemaKwClass())
def iso_T_SchemaKwClass_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}

law data_iso_T_SchemaKwClass:
  data_iso(real_ops(), spec_datas(), ty_name(T_SchemaKwClass{}), T_SchemaKwClass{}, fold_T_SchemaKwClass, in_T_SchemaKwClass())
def data_iso_T_SchemaKwClass():
  Tuple{iso_T_SchemaKwClass_step, in_fold_T_SchemaKwClass}

def fold_T_SuffixPlan_go(-R: Type, -a_0: ctor_alg(real_ops(), "SuffixPlan", R, ["ℕ", "ℕ", "ℕ"]), x: K.SuffixPlan) -> Boxed<R>:
  match x:
    case K.MkSuffixPlan{x0, x1, x2}: Boxed{a_0(x0, x1, x2)}

def fold_T_SuffixPlan(-R: Type, algs: data_algs(real_ops(), "SuffixPlan", R, [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}]), x: K.SuffixPlan) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_SuffixPlan_go(R, a_0, x)

def in_T_SuffixPlan() -> data_algs(real_ops(), "SuffixPlan", K.SuffixPlan, [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}]):
  AlgCons{x0 => x1 => x2 => K.MkSuffixPlan{x0, x1, x2}, AlgNil{}}

law in_fold_T_SuffixPlan:
  for x: K.SuffixPlan
  {fold_T_SuffixPlan_go(K.SuffixPlan, (x0 => x1 => x2 => K.MkSuffixPlan{x0, x1, x2}), x) == Boxed{x} : Boxed<K.SuffixPlan>}
def in_fold_T_SuffixPlan(x):
  match x:
    case K.MkSuffixPlan{x0, x1, x2}: {==}

law iso_T_SuffixPlan_step:
  for -R: Type
  for algs: data_algs(real_ops(), "SuffixPlan", R, [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}])
  ctors_step(real_ops(), "SuffixPlan", T_SuffixPlan{}, R, fold_T_SuffixPlan(R, algs), [CtorDecl{"MkSuffixPlan", ["ℕ", "ℕ", "ℕ"], "SuffixPlan"}], algs, in_T_SuffixPlan())
def iso_T_SuffixPlan_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => {==}, Unit{}}

law data_iso_T_SuffixPlan:
  data_iso(real_ops(), spec_datas(), ty_name(T_SuffixPlan{}), T_SuffixPlan{}, fold_T_SuffixPlan, in_T_SuffixPlan())
def data_iso_T_SuffixPlan():
  Tuple{iso_T_SuffixPlan_step, in_fold_T_SuffixPlan}

def fold_T_ToolExposure_go(-R: Type, -a_0: ctor_alg(real_ops(), "ToolExposure", R, []), -a_1: ctor_alg(real_ops(), "ToolExposure", R, []), -a_2: ctor_alg(real_ops(), "ToolExposure", R, []), x: K.ToolExposure) -> Boxed<R>:
  match x:
    case K.ExpDirect{}: Boxed{a_0}
    case K.ExpSearch{}: Boxed{a_1}
    case K.ExpHidden{}: Boxed{a_2}

def fold_T_ToolExposure(-R: Type, algs: data_algs(real_ops(), "ToolExposure", R, [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}]), x: K.ToolExposure) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ToolExposure_go(R, a_0, a_1, a_2, x)

def in_T_ToolExposure() -> data_algs(real_ops(), "ToolExposure", K.ToolExposure, [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}]):
  AlgCons{K.ExpDirect{}, AlgCons{K.ExpSearch{}, AlgCons{K.ExpHidden{}, AlgNil{}}}}

law in_fold_T_ToolExposure:
  for x: K.ToolExposure
  {fold_T_ToolExposure_go(K.ToolExposure, (K.ExpDirect{}), (K.ExpSearch{}), (K.ExpHidden{}), x) == Boxed{x} : Boxed<K.ToolExposure>}
def in_fold_T_ToolExposure(x):
  match x:
    case K.ExpDirect{}: {==}
    case K.ExpSearch{}: {==}
    case K.ExpHidden{}: {==}

law iso_T_ToolExposure_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ToolExposure", R, [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}])
  ctors_step(real_ops(), "ToolExposure", T_ToolExposure{}, R, fold_T_ToolExposure(R, algs), [CtorDecl{"ExpDirect", [], "ToolExposure"}, CtorDecl{"ExpSearch", [], "ToolExposure"}, CtorDecl{"ExpHidden", [], "ToolExposure"}], algs, in_T_ToolExposure())
def iso_T_ToolExposure_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ToolExposure:
  data_iso(real_ops(), spec_datas(), ty_name(T_ToolExposure{}), T_ToolExposure{}, fold_T_ToolExposure, in_T_ToolExposure())
def data_iso_T_ToolExposure():
  Tuple{iso_T_ToolExposure_step, in_fold_T_ToolExposure}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- pass_select_fits_pass1 ---
def rt_pass_select_fits_pass1() -> RtLaw:
  RtLaw{"pass_select_fits_pass1", None{}, LFor{["p1", "p2", "slack"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Pa{Op{"+", Nm{"p1"}, Nm{"slack"}}}}, Nm{"Pass1"}}}}}

law text_rt_pass_select_fits_pass1:
  {show_rt(rt_pass_select_fits_pass1()) == law_text(laws_in(laws_rt()), "pass_select_fits_pass1") : String}
def text_rt_pass_select_fits_pass1():
  {==}

law reads_rt_pass_select_fits_pass1:
  {is_rt_law(rt_pass_select_fits_pass1()) == True{} : Bool}
def reads_rt_pass_select_fits_pass1():
  {==}

def bend_pass_select_fits_pass1() -> BendLaw:
  BendLaw{"pass_select_fits_pass1", BLawForVal{BQ2{}, "p1", "Nat", BLawForVal{BQ1{}, "p2", "Nat", BLawForVal{BQ1{}, "slack", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"p1"}, BTOne{Sp{1n}, BVar{"slack"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Pass1", BTNil{}}, Sp{1n}, Sp{1n}, "K.PassId", Em{}}}}}}}

law text_bend_pass_select_fits_pass1:
  {show_bend(bend_pass_select_fits_pass1()) == "law pass_select_fits_pass1:\n  for +p1: Nat\n  for p2: Nat\n  for slack: Nat\n  {K.select_compaction_pass(p1, p2, Nat.add(p1, slack)) == K.Pass1{} : K.PassId}" : String}
def text_bend_pass_select_fits_pass1():
  {==}

law reads_bend_pass_select_fits_pass1:
  {is_bend_law(bend_pass_select_fits_pass1()) == True{} : Bool}
def reads_bend_pass_select_fits_pass1():
  {==}

law from_rattle_pass_select_fits_pass1:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_fits_pass1(), Nil{}, True{})
  says_bend(ops, bend_pass_select_fits_pass1(), False{})
def from_rattle_pass_select_fits_pass1(ops, proved):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_pass_select_fits_pass1:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_fits_pass1(), True{})
  says_rt(ops, rt_pass_select_fits_pass1(), Nil{}, False{})
def to_rattle_pass_select_fits_pass1(ops, given):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_pass_select_fits_pass1:
  for proved: says_rt(real_ops(), rt_pass_select_fits_pass1(), Nil{}, True{})
  for +p1: Nat
  for p2: Nat
  for slack: Nat
  {K.select_compaction_pass(p1, p2, Nat.add(p1, slack)) == K.Pass1{} : K.PassId}
def real_from_rattle_pass_select_fits_pass1(proved, p1, p2, slack):
  from_rattle_pass_select_fits_pass1(real_ops(), proved, p1, p2, slack)

law real_to_rattle_pass_select_fits_pass1:
  for given: @+p1: Nat -> @p2: Nat -> @slack: Nat -> {K.select_compaction_pass(p1, p2, Nat.add(p1, slack)) == K.Pass1{} : K.PassId}
  says_rt(real_ops(), rt_pass_select_fits_pass1(), Nil{}, False{})
def real_to_rattle_pass_select_fits_pass1(given):
  to_rattle_pass_select_fits_pass1(real_ops(), p1 => p2 => slack => given(p1, p2, slack))

# --- pass_select_falls_to_pass2 ---
def rt_pass_select_falls_to_pass2() -> RtLaw:
  RtLaw{"pass_select_falls_to_pass2", None{}, LFor{["cap", "gap"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Pa{Op{"+", Nm{"cap"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"cap"}}, Nm{"cap"}}, Nm{"Pass2"}}}}}

law text_rt_pass_select_falls_to_pass2:
  {show_rt(rt_pass_select_falls_to_pass2()) == law_text(laws_in(laws_rt()), "pass_select_falls_to_pass2") : String}
def text_rt_pass_select_falls_to_pass2():
  {==}

law reads_rt_pass_select_falls_to_pass2:
  {is_rt_law(rt_pass_select_falls_to_pass2()) == True{} : Bool}
def reads_rt_pass_select_falls_to_pass2():
  {==}

def bend_pass_select_falls_to_pass2() -> BendLaw:
  BendLaw{"pass_select_falls_to_pass2", BLawForVal{BQ2{}, "cap", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTMore{Sp{1n}, BVar{"cap"}, BTOne{Sp{1n}, BVar{"cap"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Pass2", BTNil{}}, Sp{1n}, Sp{1n}, "K.PassId", Em{}}}}}}

law text_bend_pass_select_falls_to_pass2:
  {show_bend(bend_pass_select_falls_to_pass2()) == "law pass_select_falls_to_pass2:\n  for +cap: Nat\n  for gap: Nat\n  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap)), cap, cap) == K.Pass2{} : K.PassId}" : String}
def text_bend_pass_select_falls_to_pass2():
  {==}

law reads_bend_pass_select_falls_to_pass2:
  {is_bend_law(bend_pass_select_falls_to_pass2()) == True{} : Bool}
def reads_bend_pass_select_falls_to_pass2():
  {==}

law from_rattle_pass_select_falls_to_pass2:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_falls_to_pass2(), Nil{}, True{})
  says_bend(ops, bend_pass_select_falls_to_pass2(), False{})
def from_rattle_pass_select_falls_to_pass2(ops, proved):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_pass_select_falls_to_pass2:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_falls_to_pass2(), True{})
  says_rt(ops, rt_pass_select_falls_to_pass2(), Nil{}, False{})
def to_rattle_pass_select_falls_to_pass2(ops, given):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_pass_select_falls_to_pass2:
  for proved: says_rt(real_ops(), rt_pass_select_falls_to_pass2(), Nil{}, True{})
  for +cap: Nat
  for gap: Nat
  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap)), cap, cap) == K.Pass2{} : K.PassId}
def real_from_rattle_pass_select_falls_to_pass2(proved, cap, gap):
  from_rattle_pass_select_falls_to_pass2(real_ops(), proved, cap, gap)

law real_to_rattle_pass_select_falls_to_pass2:
  for given: @+cap: Nat -> @gap: Nat -> {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap)), cap, cap) == K.Pass2{} : K.PassId}
  says_rt(real_ops(), rt_pass_select_falls_to_pass2(), Nil{}, False{})
def real_to_rattle_pass_select_falls_to_pass2(given):
  to_rattle_pass_select_falls_to_pass2(real_ops(), cap => gap => given(cap, gap))

# --- pass_select_falls_to_pass3 ---
def rt_pass_select_falls_to_pass3() -> RtLaw:
  RtLaw{"pass_select_falls_to_pass3", None{}, LFor{["cap", "gap1", "gap2"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Pa{Op{"+", Nm{"cap"}, Pa{Op{"+", Nu{"1"}, Nm{"gap1"}}}}}}, Pa{Op{"+", Nm{"cap"}, Pa{Op{"+", Nu{"1"}, Nm{"gap2"}}}}}}, Nm{"cap"}}, Nm{"Pass3"}}}}}

law text_rt_pass_select_falls_to_pass3:
  {show_rt(rt_pass_select_falls_to_pass3()) == law_text(laws_in(laws_rt()), "pass_select_falls_to_pass3") : String}
def text_rt_pass_select_falls_to_pass3():
  {==}

law reads_rt_pass_select_falls_to_pass3:
  {is_rt_law(rt_pass_select_falls_to_pass3()) == True{} : Bool}
def reads_rt_pass_select_falls_to_pass3():
  {==}

def bend_pass_select_falls_to_pass3() -> BendLaw:
  BendLaw{"pass_select_falls_to_pass3", BLawForVal{BQ2{}, "cap", "Nat", BLawForVal{BQ1{}, "gap1", "Nat", BLawForVal{BQ1{}, "gap2", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap1"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap2"}}}}}}}, BTOne{Sp{1n}, BVar{"cap"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Pass3", BTNil{}}, Sp{1n}, Sp{1n}, "K.PassId", Em{}}}}}}}

law text_bend_pass_select_falls_to_pass3:
  {show_bend(bend_pass_select_falls_to_pass3()) == "law pass_select_falls_to_pass3:\n  for +cap: Nat\n  for gap1: Nat\n  for gap2: Nat\n  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap1)), Nat.add(cap, Nat.add(1n, gap2)), cap) == K.Pass3{} : K.PassId}" : String}
def text_bend_pass_select_falls_to_pass3():
  {==}

law reads_bend_pass_select_falls_to_pass3:
  {is_bend_law(bend_pass_select_falls_to_pass3()) == True{} : Bool}
def reads_bend_pass_select_falls_to_pass3():
  {==}

law from_rattle_pass_select_falls_to_pass3:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_falls_to_pass3(), Nil{}, True{})
  says_bend(ops, bend_pass_select_falls_to_pass3(), False{})
def from_rattle_pass_select_falls_to_pass3(ops, proved):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_pass_select_falls_to_pass3:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_falls_to_pass3(), True{})
  says_rt(ops, rt_pass_select_falls_to_pass3(), Nil{}, False{})
def to_rattle_pass_select_falls_to_pass3(ops, given):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_pass_select_falls_to_pass3:
  for proved: says_rt(real_ops(), rt_pass_select_falls_to_pass3(), Nil{}, True{})
  for +cap: Nat
  for gap1: Nat
  for gap2: Nat
  {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap1)), Nat.add(cap, Nat.add(1n, gap2)), cap) == K.Pass3{} : K.PassId}
def real_from_rattle_pass_select_falls_to_pass3(proved, cap, gap1, gap2):
  from_rattle_pass_select_falls_to_pass3(real_ops(), proved, cap, gap1, gap2)

law real_to_rattle_pass_select_falls_to_pass3:
  for given: @+cap: Nat -> @gap1: Nat -> @gap2: Nat -> {K.select_compaction_pass(Nat.add(cap, Nat.add(1n, gap1)), Nat.add(cap, Nat.add(1n, gap2)), cap) == K.Pass3{} : K.PassId}
  says_rt(real_ops(), rt_pass_select_falls_to_pass3(), Nil{}, False{})
def real_to_rattle_pass_select_falls_to_pass3(given):
  to_rattle_pass_select_falls_to_pass3(real_ops(), cap => gap1 => gap2 => given(cap, gap1, gap2))

# --- pass_select_monotone_when_p1_fits ---
def rt_pass_select_monotone_when_p1_fits() -> RtLaw:
  RtLaw{"pass_select_monotone_when_p1_fits", None{}, LFor{["p1", "p2", "cap", "extra"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"p1"}}, Nm{"cap"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Pa{Op{"+", Nm{"cap"}, Nm{"extra"}}}}}}}}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Nm{"cap"}}}}}}, Nm{"true"}}}}}}

law text_rt_pass_select_monotone_when_p1_fits:
  {show_rt(rt_pass_select_monotone_when_p1_fits()) == law_text(laws_in(laws_rt()), "pass_select_monotone_when_p1_fits") : String}
def text_rt_pass_select_monotone_when_p1_fits():
  {==}

law reads_rt_pass_select_monotone_when_p1_fits:
  {is_rt_law(rt_pass_select_monotone_when_p1_fits()) == True{} : Bool}
def reads_rt_pass_select_monotone_when_p1_fits():
  {==}

def bend_pass_select_monotone_when_p1_fits() -> BendLaw:
  BendLaw{"pass_select_monotone_when_p1_fits", BLawForVal{BQ2{}, "p1", "Nat", BLawForVal{BQ2{}, "p2", "Nat", BLawForVal{BQ2{}, "cap", "Nat", BLawForVal{BQ2{}, "extra", "Nat", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"p1"}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BVar{"extra"}}}}}}}}}}, BTOne{Sp{1n}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BVar{"cap"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_pass_select_monotone_when_p1_fits:
  {show_bend(bend_pass_select_monotone_when_p1_fits()) == "law pass_select_monotone_when_p1_fits:\n  for +p1: Nat\n  for +p2: Nat\n  for +cap: Nat\n  for +extra: Nat\n  for h: {Nat.is_le(p1, cap) == True{} : Bool}\n  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}" : String}
def text_bend_pass_select_monotone_when_p1_fits():
  {==}

law reads_bend_pass_select_monotone_when_p1_fits:
  {is_bend_law(bend_pass_select_monotone_when_p1_fits()) == True{} : Bool}
def reads_bend_pass_select_monotone_when_p1_fits():
  {==}

law from_rattle_pass_select_monotone_when_p1_fits:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_monotone_when_p1_fits(), Nil{}, True{})
  says_bend(ops, bend_pass_select_monotone_when_p1_fits(), False{})
def from_rattle_pass_select_monotone_when_p1_fits(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_pass_select_monotone_when_p1_fits:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_monotone_when_p1_fits(), True{})
  says_rt(ops, rt_pass_select_monotone_when_p1_fits(), Nil{}, False{})
def to_rattle_pass_select_monotone_when_p1_fits(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_pass_select_monotone_when_p1_fits:
  for proved: says_rt(real_ops(), rt_pass_select_monotone_when_p1_fits(), Nil{}, True{})
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h: {Nat.is_le(p1, cap) == True{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
def real_from_rattle_pass_select_monotone_when_p1_fits(proved, p1, p2, cap, extra, h):
  from_rattle_pass_select_monotone_when_p1_fits(real_ops(), proved, p1, p2, cap, extra, h)

law real_to_rattle_pass_select_monotone_when_p1_fits:
  for given: @+p1: Nat -> @+p2: Nat -> @+cap: Nat -> @+extra: Nat -> @h: {Nat.is_le(p1, cap) == True{} : Bool} -> {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
  says_rt(real_ops(), rt_pass_select_monotone_when_p1_fits(), Nil{}, False{})
def real_to_rattle_pass_select_monotone_when_p1_fits(given):
  to_rattle_pass_select_monotone_when_p1_fits(real_ops(), p1 => p2 => cap => extra => h => given(p1, p2, cap, extra, h))

# --- pass_select_monotone_when_p2_fits ---
def rt_pass_select_monotone_when_p2_fits() -> RtLaw:
  RtLaw{"pass_select_monotone_when_p2_fits", None{}, LFor{["p1", "p2", "cap", "extra"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"p1"}}, Nm{"cap"}}, Nm{"false"}}, LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"p2"}}, Nm{"cap"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Pa{Op{"+", Nm{"cap"}, Nm{"extra"}}}}}}}}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Nm{"cap"}}}}}}, Nm{"true"}}}}}}}

law text_rt_pass_select_monotone_when_p2_fits:
  {show_rt(rt_pass_select_monotone_when_p2_fits()) == law_text(laws_in(laws_rt()), "pass_select_monotone_when_p2_fits") : String}
def text_rt_pass_select_monotone_when_p2_fits():
  {==}

law reads_rt_pass_select_monotone_when_p2_fits:
  {is_rt_law(rt_pass_select_monotone_when_p2_fits()) == True{} : Bool}
def reads_rt_pass_select_monotone_when_p2_fits():
  {==}

def bend_pass_select_monotone_when_p2_fits() -> BendLaw:
  BendLaw{"pass_select_monotone_when_p2_fits", BLawForVal{BQ2{}, "p1", "Nat", BLawForVal{BQ2{}, "p2", "Nat", BLawForVal{BQ2{}, "cap", "Nat", BLawForVal{BQ2{}, "extra", "Nat", BLawForProp{BQ1{}, "h1", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"p1"}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawForProp{BQ1{}, "h2", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"p2"}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BVar{"extra"}}}}}}}}}}, BTOne{Sp{1n}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BVar{"cap"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}

law text_bend_pass_select_monotone_when_p2_fits:
  {show_bend(bend_pass_select_monotone_when_p2_fits()) == "law pass_select_monotone_when_p2_fits:\n  for +p1: Nat\n  for +p2: Nat\n  for +cap: Nat\n  for +extra: Nat\n  for h1: {Nat.is_le(p1, cap) == False{} : Bool}\n  for h2: {Nat.is_le(p2, cap) == True{} : Bool}\n  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}" : String}
def text_bend_pass_select_monotone_when_p2_fits():
  {==}

law reads_bend_pass_select_monotone_when_p2_fits:
  {is_bend_law(bend_pass_select_monotone_when_p2_fits()) == True{} : Bool}
def reads_bend_pass_select_monotone_when_p2_fits():
  {==}

law from_rattle_pass_select_monotone_when_p2_fits:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_monotone_when_p2_fits(), Nil{}, True{})
  says_bend(ops, bend_pass_select_monotone_when_p2_fits(), False{})
def from_rattle_pass_select_monotone_when_p2_fits(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_pass_select_monotone_when_p2_fits:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_monotone_when_p2_fits(), True{})
  says_rt(ops, rt_pass_select_monotone_when_p2_fits(), Nil{}, False{})
def to_rattle_pass_select_monotone_when_p2_fits(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_pass_select_monotone_when_p2_fits:
  for proved: says_rt(real_ops(), rt_pass_select_monotone_when_p2_fits(), Nil{}, True{})
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h1: {Nat.is_le(p1, cap) == False{} : Bool}
  for h2: {Nat.is_le(p2, cap) == True{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
def real_from_rattle_pass_select_monotone_when_p2_fits(proved, p1, p2, cap, extra, h1, h2):
  from_rattle_pass_select_monotone_when_p2_fits(real_ops(), proved, p1, p2, cap, extra, h1, h2)

law real_to_rattle_pass_select_monotone_when_p2_fits:
  for given: @+p1: Nat -> @+p2: Nat -> @+cap: Nat -> @+extra: Nat -> @h1: {Nat.is_le(p1, cap) == False{} : Bool} -> @h2: {Nat.is_le(p2, cap) == True{} : Bool} -> {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
  says_rt(real_ops(), rt_pass_select_monotone_when_p2_fits(), Nil{}, False{})
def real_to_rattle_pass_select_monotone_when_p2_fits(given):
  to_rattle_pass_select_monotone_when_p2_fits(real_ops(), p1 => p2 => cap => extra => h1 => h2 => given(p1, p2, cap, extra, h1, h2))

# --- pass_select_monotone_when_pass3 ---
def rt_pass_select_monotone_when_pass3() -> RtLaw:
  RtLaw{"pass_select_monotone_when_pass3", None{}, LFor{["p1", "p2", "cap", "extra"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"p1"}}, Nm{"cap"}}, Nm{"false"}}, LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"p2"}}, Nm{"cap"}}, Nm{"false"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Pa{Op{"+", Nm{"cap"}, Nm{"extra"}}}}}}}}, Pa{Ap{Nm{"pass_rank"}, Pa{Ap{Ap{Ap{Nm{"select_compaction_pass"}, Nm{"p1"}}, Nm{"p2"}}, Nm{"cap"}}}}}}, Nm{"true"}}}}}}}

law text_rt_pass_select_monotone_when_pass3:
  {show_rt(rt_pass_select_monotone_when_pass3()) == law_text(laws_in(laws_rt()), "pass_select_monotone_when_pass3") : String}
def text_rt_pass_select_monotone_when_pass3():
  {==}

law reads_rt_pass_select_monotone_when_pass3:
  {is_rt_law(rt_pass_select_monotone_when_pass3()) == True{} : Bool}
def reads_rt_pass_select_monotone_when_pass3():
  {==}

def bend_pass_select_monotone_when_pass3() -> BendLaw:
  BendLaw{"pass_select_monotone_when_pass3", BLawForVal{BQ2{}, "p1", "Nat", BLawForVal{BQ2{}, "p2", "Nat", BLawForVal{BQ2{}, "cap", "Nat", BLawForVal{BQ2{}, "extra", "Nat", BLawForProp{BQ1{}, "h1", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"p1"}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawForProp{BQ1{}, "h2", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"p2"}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cap"}, BTOne{Sp{1n}, BVar{"extra"}}}}}}}}}}, BTOne{Sp{1n}, BCall{"K.pass_rank", [], BTOne{Em{}, BCall{"K.select_compaction_pass", [], BTMore{Em{}, BVar{"p1"}, BTMore{Sp{1n}, BVar{"p2"}, BTOne{Sp{1n}, BVar{"cap"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}

law text_bend_pass_select_monotone_when_pass3:
  {show_bend(bend_pass_select_monotone_when_pass3()) == "law pass_select_monotone_when_pass3:\n  for +p1: Nat\n  for +p2: Nat\n  for +cap: Nat\n  for +extra: Nat\n  for h1: {Nat.is_le(p1, cap) == False{} : Bool}\n  for h2: {Nat.is_le(p2, cap) == False{} : Bool}\n  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}" : String}
def text_bend_pass_select_monotone_when_pass3():
  {==}

law reads_bend_pass_select_monotone_when_pass3:
  {is_bend_law(bend_pass_select_monotone_when_pass3()) == True{} : Bool}
def reads_bend_pass_select_monotone_when_pass3():
  {==}

law from_rattle_pass_select_monotone_when_pass3:
  for +ops: Ops
  for proved: says_rt(ops, rt_pass_select_monotone_when_pass3(), Nil{}, True{})
  says_bend(ops, bend_pass_select_monotone_when_pass3(), False{})
def from_rattle_pass_select_monotone_when_pass3(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_pass_select_monotone_when_pass3:
  for +ops: Ops
  for given: says_bend(ops, bend_pass_select_monotone_when_pass3(), True{})
  says_rt(ops, rt_pass_select_monotone_when_pass3(), Nil{}, False{})
def to_rattle_pass_select_monotone_when_pass3(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_pass_select_monotone_when_pass3:
  for proved: says_rt(real_ops(), rt_pass_select_monotone_when_pass3(), Nil{}, True{})
  for +p1: Nat
  for +p2: Nat
  for +cap: Nat
  for +extra: Nat
  for h1: {Nat.is_le(p1, cap) == False{} : Bool}
  for h2: {Nat.is_le(p2, cap) == False{} : Bool}
  {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
def real_from_rattle_pass_select_monotone_when_pass3(proved, p1, p2, cap, extra, h1, h2):
  from_rattle_pass_select_monotone_when_pass3(real_ops(), proved, p1, p2, cap, extra, h1, h2)

law real_to_rattle_pass_select_monotone_when_pass3:
  for given: @+p1: Nat -> @+p2: Nat -> @+cap: Nat -> @+extra: Nat -> @h1: {Nat.is_le(p1, cap) == False{} : Bool} -> @h2: {Nat.is_le(p2, cap) == False{} : Bool} -> {Nat.is_le(K.pass_rank(K.select_compaction_pass(p1, p2, Nat.add(cap, extra))), K.pass_rank(K.select_compaction_pass(p1, p2, cap))) == True{} : Bool}
  says_rt(real_ops(), rt_pass_select_monotone_when_pass3(), Nil{}, False{})
def real_to_rattle_pass_select_monotone_when_pass3(given):
  to_rattle_pass_select_monotone_when_pass3(real_ops(), p1 => p2 => cap => extra => h1 => h2 => given(p1, p2, cap, extra, h1, h2))

# --- const_union_rejects_singleton ---
def rt_const_union_rejects_singleton() -> RtLaw:
  RtLaw{"const_union_rejects_singleton", None{}, LFor{["all_c", "dup", "en", "dual"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"can_collapse_const_union"}, Nu{"1"}}, Nm{"all_c"}}, Nm{"dup"}}, Nm{"en"}}, Nm{"dual"}}, Nm{"false"}}}}}

law text_rt_const_union_rejects_singleton:
  {show_rt(rt_const_union_rejects_singleton()) == law_text(laws_in(laws_rt()), "const_union_rejects_singleton") : String}
def text_rt_const_union_rejects_singleton():
  {==}

law reads_rt_const_union_rejects_singleton:
  {is_rt_law(rt_const_union_rejects_singleton()) == True{} : Bool}
def reads_rt_const_union_rejects_singleton():
  {==}

def bend_const_union_rejects_singleton() -> BendLaw:
  BendLaw{"const_union_rejects_singleton", BLawForVal{BQ1{}, "all_c", "Bool", BLawForVal{BQ1{}, "dup", "Bool", BLawForVal{BQ1{}, "en", "Bool", BLawForVal{BQ1{}, "dual", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_collapse_const_union", [], BTMore{Em{}, BNat{"1"}, BTMore{Sp{1n}, BVar{"all_c"}, BTMore{Sp{1n}, BVar{"dup"}, BTMore{Sp{1n}, BVar{"en"}, BTOne{Sp{1n}, BVar{"dual"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_const_union_rejects_singleton:
  {show_bend(bend_const_union_rejects_singleton()) == "law const_union_rejects_singleton:\n  for all_c: Bool\n  for dup: Bool\n  for en: Bool\n  for dual: Bool\n  {K.can_collapse_const_union(1n, all_c, dup, en, dual) == False{} : Bool}" : String}
def text_bend_const_union_rejects_singleton():
  {==}

law reads_bend_const_union_rejects_singleton:
  {is_bend_law(bend_const_union_rejects_singleton()) == True{} : Bool}
def reads_bend_const_union_rejects_singleton():
  {==}

law from_rattle_const_union_rejects_singleton:
  for +ops: Ops
  for proved: says_rt(ops, rt_const_union_rejects_singleton(), Nil{}, True{})
  says_bend(ops, bend_const_union_rejects_singleton(), False{})
def from_rattle_const_union_rejects_singleton(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_const_union_rejects_singleton:
  for +ops: Ops
  for given: says_bend(ops, bend_const_union_rejects_singleton(), True{})
  says_rt(ops, rt_const_union_rejects_singleton(), Nil{}, False{})
def to_rattle_const_union_rejects_singleton(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_const_union_rejects_singleton:
  for proved: says_rt(real_ops(), rt_const_union_rejects_singleton(), Nil{}, True{})
  for all_c: Bool
  for dup: Bool
  for en: Bool
  for dual: Bool
  {K.can_collapse_const_union(1n, all_c, dup, en, dual) == False{} : Bool}
def real_from_rattle_const_union_rejects_singleton(proved, all_c, dup, en, dual):
  from_rattle_const_union_rejects_singleton(real_ops(), proved, all_c, dup, en, dual)

law real_to_rattle_const_union_rejects_singleton:
  for given: @all_c: Bool -> @dup: Bool -> @en: Bool -> @dual: Bool -> {K.can_collapse_const_union(1n, all_c, dup, en, dual) == False{} : Bool}
  says_rt(real_ops(), rt_const_union_rejects_singleton(), Nil{}, False{})
def real_to_rattle_const_union_rejects_singleton(given):
  to_rattle_const_union_rejects_singleton(real_ops(), all_c => dup => en => dual => given(all_c, dup, en, dual))

# --- const_union_rejects_duplicates ---
def rt_const_union_rejects_duplicates() -> RtLaw:
  RtLaw{"const_union_rejects_duplicates", None{}, LFor{["n"], "ℕ", LFor{["all_c", "en", "dual"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"can_collapse_const_union"}, Nm{"n"}}, Nm{"all_c"}}, Nm{"true"}}, Nm{"en"}}, Nm{"dual"}}, Nm{"false"}}}}}}

law text_rt_const_union_rejects_duplicates:
  {show_rt(rt_const_union_rejects_duplicates()) == law_text(laws_in(laws_rt()), "const_union_rejects_duplicates") : String}
def text_rt_const_union_rejects_duplicates():
  {==}

law reads_rt_const_union_rejects_duplicates:
  {is_rt_law(rt_const_union_rejects_duplicates()) == True{} : Bool}
def reads_rt_const_union_rejects_duplicates():
  {==}

def bend_const_union_rejects_duplicates() -> BendLaw:
  BendLaw{"const_union_rejects_duplicates", BLawForVal{BQ1{}, "n", "Nat", BLawForVal{BQ1{}, "all_c", "Bool", BLawForVal{BQ1{}, "en", "Bool", BLawForVal{BQ1{}, "dual", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_collapse_const_union", [], BTMore{Em{}, BVar{"n"}, BTMore{Sp{1n}, BVar{"all_c"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"en"}, BTOne{Sp{1n}, BVar{"dual"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_const_union_rejects_duplicates:
  {show_bend(bend_const_union_rejects_duplicates()) == "law const_union_rejects_duplicates:\n  for n: Nat\n  for all_c: Bool\n  for en: Bool\n  for dual: Bool\n  {K.can_collapse_const_union(n, all_c, True{}, en, dual) == False{} : Bool}" : String}
def text_bend_const_union_rejects_duplicates():
  {==}

law reads_bend_const_union_rejects_duplicates:
  {is_bend_law(bend_const_union_rejects_duplicates()) == True{} : Bool}
def reads_bend_const_union_rejects_duplicates():
  {==}

law from_rattle_const_union_rejects_duplicates:
  for +ops: Ops
  for proved: says_rt(ops, rt_const_union_rejects_duplicates(), Nil{}, True{})
  says_bend(ops, bend_const_union_rejects_duplicates(), False{})
def from_rattle_const_union_rejects_duplicates(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_const_union_rejects_duplicates:
  for +ops: Ops
  for given: says_bend(ops, bend_const_union_rejects_duplicates(), True{})
  says_rt(ops, rt_const_union_rejects_duplicates(), Nil{}, False{})
def to_rattle_const_union_rejects_duplicates(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_const_union_rejects_duplicates:
  for proved: says_rt(real_ops(), rt_const_union_rejects_duplicates(), Nil{}, True{})
  for n: Nat
  for all_c: Bool
  for en: Bool
  for dual: Bool
  {K.can_collapse_const_union(n, all_c, True{}, en, dual) == False{} : Bool}
def real_from_rattle_const_union_rejects_duplicates(proved, n, all_c, en, dual):
  from_rattle_const_union_rejects_duplicates(real_ops(), proved, n, all_c, en, dual)

law real_to_rattle_const_union_rejects_duplicates:
  for given: @n: Nat -> @all_c: Bool -> @en: Bool -> @dual: Bool -> {K.can_collapse_const_union(n, all_c, True{}, en, dual) == False{} : Bool}
  says_rt(real_ops(), rt_const_union_rejects_duplicates(), Nil{}, False{})
def real_to_rattle_const_union_rejects_duplicates(given):
  to_rattle_const_union_rejects_duplicates(real_ops(), n => all_c => en => dual => given(n, all_c, en, dual))

# --- const_union_rejects_existing_enum ---
def rt_const_union_rejects_existing_enum() -> RtLaw:
  RtLaw{"const_union_rejects_existing_enum", None{}, LFor{["n"], "ℕ", LFor{["all_c", "dup", "dual"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"can_collapse_const_union"}, Nm{"n"}}, Nm{"all_c"}}, Nm{"dup"}}, Nm{"true"}}, Nm{"dual"}}, Nm{"false"}}}}}}

law text_rt_const_union_rejects_existing_enum:
  {show_rt(rt_const_union_rejects_existing_enum()) == law_text(laws_in(laws_rt()), "const_union_rejects_existing_enum") : String}
def text_rt_const_union_rejects_existing_enum():
  {==}

law reads_rt_const_union_rejects_existing_enum:
  {is_rt_law(rt_const_union_rejects_existing_enum()) == True{} : Bool}
def reads_rt_const_union_rejects_existing_enum():
  {==}

def bend_const_union_rejects_existing_enum() -> BendLaw:
  BendLaw{"const_union_rejects_existing_enum", BLawForVal{BQ1{}, "n", "Nat", BLawForVal{BQ1{}, "all_c", "Bool", BLawForVal{BQ1{}, "dup", "Bool", BLawForVal{BQ1{}, "dual", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_collapse_const_union", [], BTMore{Em{}, BVar{"n"}, BTMore{Sp{1n}, BVar{"all_c"}, BTMore{Sp{1n}, BVar{"dup"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"dual"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_const_union_rejects_existing_enum:
  {show_bend(bend_const_union_rejects_existing_enum()) == "law const_union_rejects_existing_enum:\n  for n: Nat\n  for all_c: Bool\n  for dup: Bool\n  for dual: Bool\n  {K.can_collapse_const_union(n, all_c, dup, True{}, dual) == False{} : Bool}" : String}
def text_bend_const_union_rejects_existing_enum():
  {==}

law reads_bend_const_union_rejects_existing_enum:
  {is_bend_law(bend_const_union_rejects_existing_enum()) == True{} : Bool}
def reads_bend_const_union_rejects_existing_enum():
  {==}

law from_rattle_const_union_rejects_existing_enum:
  for +ops: Ops
  for proved: says_rt(ops, rt_const_union_rejects_existing_enum(), Nil{}, True{})
  says_bend(ops, bend_const_union_rejects_existing_enum(), False{})
def from_rattle_const_union_rejects_existing_enum(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_const_union_rejects_existing_enum:
  for +ops: Ops
  for given: says_bend(ops, bend_const_union_rejects_existing_enum(), True{})
  says_rt(ops, rt_const_union_rejects_existing_enum(), Nil{}, False{})
def to_rattle_const_union_rejects_existing_enum(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_const_union_rejects_existing_enum:
  for proved: says_rt(real_ops(), rt_const_union_rejects_existing_enum(), Nil{}, True{})
  for n: Nat
  for all_c: Bool
  for dup: Bool
  for dual: Bool
  {K.can_collapse_const_union(n, all_c, dup, True{}, dual) == False{} : Bool}
def real_from_rattle_const_union_rejects_existing_enum(proved, n, all_c, dup, dual):
  from_rattle_const_union_rejects_existing_enum(real_ops(), proved, n, all_c, dup, dual)

law real_to_rattle_const_union_rejects_existing_enum:
  for given: @n: Nat -> @all_c: Bool -> @dup: Bool -> @dual: Bool -> {K.can_collapse_const_union(n, all_c, dup, True{}, dual) == False{} : Bool}
  says_rt(real_ops(), rt_const_union_rejects_existing_enum(), Nil{}, False{})
def real_to_rattle_const_union_rejects_existing_enum(given):
  to_rattle_const_union_rejects_existing_enum(real_ops(), n => all_c => dup => dual => given(n, all_c, dup, dual))

# --- const_union_rejects_dual_union ---
def rt_const_union_rejects_dual_union() -> RtLaw:
  RtLaw{"const_union_rejects_dual_union", None{}, LFor{["n"], "ℕ", LFor{["all_c", "dup", "en"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"can_collapse_const_union"}, Nm{"n"}}, Nm{"all_c"}}, Nm{"dup"}}, Nm{"en"}}, Nm{"true"}}, Nm{"false"}}}}}}

law text_rt_const_union_rejects_dual_union:
  {show_rt(rt_const_union_rejects_dual_union()) == law_text(laws_in(laws_rt()), "const_union_rejects_dual_union") : String}
def text_rt_const_union_rejects_dual_union():
  {==}

law reads_rt_const_union_rejects_dual_union:
  {is_rt_law(rt_const_union_rejects_dual_union()) == True{} : Bool}
def reads_rt_const_union_rejects_dual_union():
  {==}

def bend_const_union_rejects_dual_union() -> BendLaw:
  BendLaw{"const_union_rejects_dual_union", BLawForVal{BQ1{}, "n", "Nat", BLawForVal{BQ1{}, "all_c", "Bool", BLawForVal{BQ1{}, "dup", "Bool", BLawForVal{BQ1{}, "en", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_collapse_const_union", [], BTMore{Em{}, BVar{"n"}, BTMore{Sp{1n}, BVar{"all_c"}, BTMore{Sp{1n}, BVar{"dup"}, BTMore{Sp{1n}, BVar{"en"}, BTOne{Sp{1n}, BCon{"True", BTNil{}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_const_union_rejects_dual_union:
  {show_bend(bend_const_union_rejects_dual_union()) == "law const_union_rejects_dual_union:\n  for n: Nat\n  for all_c: Bool\n  for dup: Bool\n  for en: Bool\n  {K.can_collapse_const_union(n, all_c, dup, en, True{}) == False{} : Bool}" : String}
def text_bend_const_union_rejects_dual_union():
  {==}

law reads_bend_const_union_rejects_dual_union:
  {is_bend_law(bend_const_union_rejects_dual_union()) == True{} : Bool}
def reads_bend_const_union_rejects_dual_union():
  {==}

law from_rattle_const_union_rejects_dual_union:
  for +ops: Ops
  for proved: says_rt(ops, rt_const_union_rejects_dual_union(), Nil{}, True{})
  says_bend(ops, bend_const_union_rejects_dual_union(), False{})
def from_rattle_const_union_rejects_dual_union(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_const_union_rejects_dual_union:
  for +ops: Ops
  for given: says_bend(ops, bend_const_union_rejects_dual_union(), True{})
  says_rt(ops, rt_const_union_rejects_dual_union(), Nil{}, False{})
def to_rattle_const_union_rejects_dual_union(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_const_union_rejects_dual_union:
  for proved: says_rt(real_ops(), rt_const_union_rejects_dual_union(), Nil{}, True{})
  for n: Nat
  for all_c: Bool
  for dup: Bool
  for en: Bool
  {K.can_collapse_const_union(n, all_c, dup, en, True{}) == False{} : Bool}
def real_from_rattle_const_union_rejects_dual_union(proved, n, all_c, dup, en):
  from_rattle_const_union_rejects_dual_union(real_ops(), proved, n, all_c, dup, en)

law real_to_rattle_const_union_rejects_dual_union:
  for given: @n: Nat -> @all_c: Bool -> @dup: Bool -> @en: Bool -> {K.can_collapse_const_union(n, all_c, dup, en, True{}) == False{} : Bool}
  says_rt(real_ops(), rt_const_union_rejects_dual_union(), Nil{}, False{})
def real_to_rattle_const_union_rejects_dual_union(given):
  to_rattle_const_union_rejects_dual_union(real_ops(), n => all_c => dup => en => given(n, all_c, dup, en))

# --- narrow_blocked_without_additional_true ---
def rt_narrow_blocked_without_additional_true() -> RtLaw:
  RtLaw{"narrow_blocked_without_additional_true", None{}, LFor{["rec_u", "has_id"], "Bool", LClaim{CEq{Ap{Ap{Ap{Nm{"can_narrow_root_branch"}, Nm{"false"}}, Nm{"rec_u"}}, Nm{"has_id"}}, Nm{"false"}}}}}

law text_rt_narrow_blocked_without_additional_true:
  {show_rt(rt_narrow_blocked_without_additional_true()) == law_text(laws_in(laws_rt()), "narrow_blocked_without_additional_true") : String}
def text_rt_narrow_blocked_without_additional_true():
  {==}

law reads_rt_narrow_blocked_without_additional_true:
  {is_rt_law(rt_narrow_blocked_without_additional_true()) == True{} : Bool}
def reads_rt_narrow_blocked_without_additional_true():
  {==}

def bend_narrow_blocked_without_additional_true() -> BendLaw:
  BendLaw{"narrow_blocked_without_additional_true", BLawForVal{BQ1{}, "rec_u", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_narrow_root_branch", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"rec_u"}, BTOne{Sp{1n}, BVar{"has_id"}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_narrow_blocked_without_additional_true:
  {show_bend(bend_narrow_blocked_without_additional_true()) == "law narrow_blocked_without_additional_true:\n  for rec_u: Bool\n  for has_id: Bool\n  {K.can_narrow_root_branch(False{}, rec_u, has_id) == False{} : Bool}" : String}
def text_bend_narrow_blocked_without_additional_true():
  {==}

law reads_bend_narrow_blocked_without_additional_true:
  {is_bend_law(bend_narrow_blocked_without_additional_true()) == True{} : Bool}
def reads_bend_narrow_blocked_without_additional_true():
  {==}

law from_rattle_narrow_blocked_without_additional_true:
  for +ops: Ops
  for proved: says_rt(ops, rt_narrow_blocked_without_additional_true(), Nil{}, True{})
  says_bend(ops, bend_narrow_blocked_without_additional_true(), False{})
def from_rattle_narrow_blocked_without_additional_true(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_narrow_blocked_without_additional_true:
  for +ops: Ops
  for given: says_bend(ops, bend_narrow_blocked_without_additional_true(), True{})
  says_rt(ops, rt_narrow_blocked_without_additional_true(), Nil{}, False{})
def to_rattle_narrow_blocked_without_additional_true(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_narrow_blocked_without_additional_true:
  for proved: says_rt(real_ops(), rt_narrow_blocked_without_additional_true(), Nil{}, True{})
  for rec_u: Bool
  for has_id: Bool
  {K.can_narrow_root_branch(False{}, rec_u, has_id) == False{} : Bool}
def real_from_rattle_narrow_blocked_without_additional_true(proved, rec_u, has_id):
  from_rattle_narrow_blocked_without_additional_true(real_ops(), proved, rec_u, has_id)

law real_to_rattle_narrow_blocked_without_additional_true:
  for given: @rec_u: Bool -> @has_id: Bool -> {K.can_narrow_root_branch(False{}, rec_u, has_id) == False{} : Bool}
  says_rt(real_ops(), rt_narrow_blocked_without_additional_true(), Nil{}, False{})
def real_to_rattle_narrow_blocked_without_additional_true(given):
  to_rattle_narrow_blocked_without_additional_true(real_ops(), rec_u => has_id => given(rec_u, has_id))

# --- narrow_blocked_by_recursive_uneval ---
def rt_narrow_blocked_by_recursive_uneval() -> RtLaw:
  RtLaw{"narrow_blocked_by_recursive_uneval", None{}, LFor{["add_t", "has_id"], "Bool", LClaim{CEq{Ap{Ap{Ap{Nm{"can_narrow_root_branch"}, Nm{"add_t"}}, Nm{"true"}}, Nm{"has_id"}}, Nm{"false"}}}}}

law text_rt_narrow_blocked_by_recursive_uneval:
  {show_rt(rt_narrow_blocked_by_recursive_uneval()) == law_text(laws_in(laws_rt()), "narrow_blocked_by_recursive_uneval") : String}
def text_rt_narrow_blocked_by_recursive_uneval():
  {==}

law reads_rt_narrow_blocked_by_recursive_uneval:
  {is_rt_law(rt_narrow_blocked_by_recursive_uneval()) == True{} : Bool}
def reads_rt_narrow_blocked_by_recursive_uneval():
  {==}

def bend_narrow_blocked_by_recursive_uneval() -> BendLaw:
  BendLaw{"narrow_blocked_by_recursive_uneval", BLawForVal{BQ1{}, "add_t", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_narrow_root_branch", [], BTMore{Em{}, BVar{"add_t"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"has_id"}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_narrow_blocked_by_recursive_uneval:
  {show_bend(bend_narrow_blocked_by_recursive_uneval()) == "law narrow_blocked_by_recursive_uneval:\n  for add_t: Bool\n  for has_id: Bool\n  {K.can_narrow_root_branch(add_t, True{}, has_id) == False{} : Bool}" : String}
def text_bend_narrow_blocked_by_recursive_uneval():
  {==}

law reads_bend_narrow_blocked_by_recursive_uneval:
  {is_bend_law(bend_narrow_blocked_by_recursive_uneval()) == True{} : Bool}
def reads_bend_narrow_blocked_by_recursive_uneval():
  {==}

law from_rattle_narrow_blocked_by_recursive_uneval:
  for +ops: Ops
  for proved: says_rt(ops, rt_narrow_blocked_by_recursive_uneval(), Nil{}, True{})
  says_bend(ops, bend_narrow_blocked_by_recursive_uneval(), False{})
def from_rattle_narrow_blocked_by_recursive_uneval(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_narrow_blocked_by_recursive_uneval:
  for +ops: Ops
  for given: says_bend(ops, bend_narrow_blocked_by_recursive_uneval(), True{})
  says_rt(ops, rt_narrow_blocked_by_recursive_uneval(), Nil{}, False{})
def to_rattle_narrow_blocked_by_recursive_uneval(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_narrow_blocked_by_recursive_uneval:
  for proved: says_rt(real_ops(), rt_narrow_blocked_by_recursive_uneval(), Nil{}, True{})
  for add_t: Bool
  for has_id: Bool
  {K.can_narrow_root_branch(add_t, True{}, has_id) == False{} : Bool}
def real_from_rattle_narrow_blocked_by_recursive_uneval(proved, add_t, has_id):
  from_rattle_narrow_blocked_by_recursive_uneval(real_ops(), proved, add_t, has_id)

law real_to_rattle_narrow_blocked_by_recursive_uneval:
  for given: @add_t: Bool -> @has_id: Bool -> {K.can_narrow_root_branch(add_t, True{}, has_id) == False{} : Bool}
  says_rt(real_ops(), rt_narrow_blocked_by_recursive_uneval(), Nil{}, False{})
def real_to_rattle_narrow_blocked_by_recursive_uneval(given):
  to_rattle_narrow_blocked_by_recursive_uneval(real_ops(), add_t => has_id => given(add_t, has_id))

# --- narrow_blocked_by_id ---
def rt_narrow_blocked_by_id() -> RtLaw:
  RtLaw{"narrow_blocked_by_id", None{}, LFor{["add_t", "rec_u"], "Bool", LClaim{CEq{Ap{Ap{Ap{Nm{"can_narrow_root_branch"}, Nm{"add_t"}}, Nm{"rec_u"}}, Nm{"true"}}, Nm{"false"}}}}}

law text_rt_narrow_blocked_by_id:
  {show_rt(rt_narrow_blocked_by_id()) == law_text(laws_in(laws_rt()), "narrow_blocked_by_id") : String}
def text_rt_narrow_blocked_by_id():
  {==}

law reads_rt_narrow_blocked_by_id:
  {is_rt_law(rt_narrow_blocked_by_id()) == True{} : Bool}
def reads_rt_narrow_blocked_by_id():
  {==}

def bend_narrow_blocked_by_id() -> BendLaw:
  BendLaw{"narrow_blocked_by_id", BLawForVal{BQ1{}, "add_t", "Bool", BLawForVal{BQ1{}, "rec_u", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_narrow_root_branch", [], BTMore{Em{}, BVar{"add_t"}, BTMore{Sp{1n}, BVar{"rec_u"}, BTOne{Sp{1n}, BCon{"True", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_narrow_blocked_by_id:
  {show_bend(bend_narrow_blocked_by_id()) == "law narrow_blocked_by_id:\n  for add_t: Bool\n  for rec_u: Bool\n  {K.can_narrow_root_branch(add_t, rec_u, True{}) == False{} : Bool}" : String}
def text_bend_narrow_blocked_by_id():
  {==}

law reads_bend_narrow_blocked_by_id:
  {is_bend_law(bend_narrow_blocked_by_id()) == True{} : Bool}
def reads_bend_narrow_blocked_by_id():
  {==}

law from_rattle_narrow_blocked_by_id:
  for +ops: Ops
  for proved: says_rt(ops, rt_narrow_blocked_by_id(), Nil{}, True{})
  says_bend(ops, bend_narrow_blocked_by_id(), False{})
def from_rattle_narrow_blocked_by_id(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_narrow_blocked_by_id:
  for +ops: Ops
  for given: says_bend(ops, bend_narrow_blocked_by_id(), True{})
  says_rt(ops, rt_narrow_blocked_by_id(), Nil{}, False{})
def to_rattle_narrow_blocked_by_id(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_narrow_blocked_by_id:
  for proved: says_rt(real_ops(), rt_narrow_blocked_by_id(), Nil{}, True{})
  for add_t: Bool
  for rec_u: Bool
  {K.can_narrow_root_branch(add_t, rec_u, True{}) == False{} : Bool}
def real_from_rattle_narrow_blocked_by_id(proved, add_t, rec_u):
  from_rattle_narrow_blocked_by_id(real_ops(), proved, add_t, rec_u)

law real_to_rattle_narrow_blocked_by_id:
  for given: @add_t: Bool -> @rec_u: Bool -> {K.can_narrow_root_branch(add_t, rec_u, True{}) == False{} : Bool}
  says_rt(real_ops(), rt_narrow_blocked_by_id(), Nil{}, False{})
def real_to_rattle_narrow_blocked_by_id(given):
  to_rattle_narrow_blocked_by_id(real_ops(), add_t => rec_u => given(add_t, rec_u))

# --- literal_keywords_always_verbatim ---
def rt_literal_keywords_always_verbatim() -> RtLaw:
  RtLaw{"literal_keywords_always_verbatim", None{}, LClaim{CEq{Ap{Nm{"should_preserve_verbatim"}, Nm{"KwLiteral"}}, Nm{"true"}}}}

law text_rt_literal_keywords_always_verbatim:
  {show_rt(rt_literal_keywords_always_verbatim()) == law_text(laws_in(laws_rt()), "literal_keywords_always_verbatim") : String}
def text_rt_literal_keywords_always_verbatim():
  {==}

law reads_rt_literal_keywords_always_verbatim:
  {is_rt_law(rt_literal_keywords_always_verbatim()) == True{} : Bool}
def reads_rt_literal_keywords_always_verbatim():
  {==}

def bend_literal_keywords_always_verbatim() -> BendLaw:
  BendLaw{"literal_keywords_always_verbatim", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.should_preserve_verbatim", [], BTOne{Em{}, BCon{"K.KwLiteral", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_literal_keywords_always_verbatim:
  {show_bend(bend_literal_keywords_always_verbatim()) == "law literal_keywords_always_verbatim:\n  {K.should_preserve_verbatim(K.KwLiteral{}) == True{} : Bool}" : String}
def text_bend_literal_keywords_always_verbatim():
  {==}

law reads_bend_literal_keywords_always_verbatim:
  {is_bend_law(bend_literal_keywords_always_verbatim()) == True{} : Bool}
def reads_bend_literal_keywords_always_verbatim():
  {==}

law from_rattle_literal_keywords_always_verbatim:
  for +ops: Ops
  for proved: says_rt(ops, rt_literal_keywords_always_verbatim(), Nil{}, True{})
  says_bend(ops, bend_literal_keywords_always_verbatim(), False{})
def from_rattle_literal_keywords_always_verbatim(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _}:
          proved

law to_rattle_literal_keywords_always_verbatim:
  for +ops: Ops
  for given: says_bend(ops, bend_literal_keywords_always_verbatim(), True{})
  says_rt(ops, rt_literal_keywords_always_verbatim(), Nil{}, False{})
def to_rattle_literal_keywords_always_verbatim(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _}:
          given

law real_from_rattle_literal_keywords_always_verbatim:
  for proved: says_rt(real_ops(), rt_literal_keywords_always_verbatim(), Nil{}, True{})
  {K.should_preserve_verbatim(K.KwLiteral{}) == True{} : Bool}
def real_from_rattle_literal_keywords_always_verbatim(proved):
  from_rattle_literal_keywords_always_verbatim(real_ops(), proved)

law real_to_rattle_literal_keywords_always_verbatim:
  for given: {K.should_preserve_verbatim(K.KwLiteral{}) == True{} : Bool}
  says_rt(real_ops(), rt_literal_keywords_always_verbatim(), Nil{}, False{})
def real_to_rattle_literal_keywords_always_verbatim(given):
  to_rattle_literal_keywords_always_verbatim(real_ops(), given)

# --- history_budget_never_exceeds_total ---
def rt_history_budget_never_exceeds_total() -> RtLaw:
  RtLaw{"history_budget_never_exceeds_total", None{}, LFor{["total_cap", "overhead", "floor_cap"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Ap{Nm{"compute_history_budget"}, Nm{"total_cap"}}, Nm{"overhead"}}, Nm{"floor_cap"}}}}, Nm{"total_cap"}}, Nm{"true"}}}}}

law text_rt_history_budget_never_exceeds_total:
  {show_rt(rt_history_budget_never_exceeds_total()) == law_text(laws_in(laws_rt()), "history_budget_never_exceeds_total") : String}
def text_rt_history_budget_never_exceeds_total():
  {==}

law reads_rt_history_budget_never_exceeds_total:
  {is_rt_law(rt_history_budget_never_exceeds_total()) == True{} : Bool}
def reads_rt_history_budget_never_exceeds_total():
  {==}

def bend_history_budget_never_exceeds_total() -> BendLaw:
  BendLaw{"history_budget_never_exceeds_total", BLawForVal{BQ2{}, "total_cap", "Nat", BLawForVal{BQ2{}, "overhead", "Nat", BLawForVal{BQ2{}, "floor_cap", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.compute_history_budget", [], BTMore{Em{}, BVar{"total_cap"}, BTMore{Sp{1n}, BVar{"overhead"}, BTOne{Sp{1n}, BVar{"floor_cap"}}}}}, BTOne{Sp{1n}, BVar{"total_cap"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_history_budget_never_exceeds_total:
  {show_bend(bend_history_budget_never_exceeds_total()) == "law history_budget_never_exceeds_total:\n  for +total_cap: Nat\n  for +overhead: Nat\n  for +floor_cap: Nat\n  {Nat.is_le(K.compute_history_budget(total_cap, overhead, floor_cap), total_cap) == True{} : Bool}" : String}
def text_bend_history_budget_never_exceeds_total():
  {==}

law reads_bend_history_budget_never_exceeds_total:
  {is_bend_law(bend_history_budget_never_exceeds_total()) == True{} : Bool}
def reads_bend_history_budget_never_exceeds_total():
  {==}

law from_rattle_history_budget_never_exceeds_total:
  for +ops: Ops
  for proved: says_rt(ops, rt_history_budget_never_exceeds_total(), Nil{}, True{})
  says_bend(ops, bend_history_budget_never_exceeds_total(), False{})
def from_rattle_history_budget_never_exceeds_total(ops, proved):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_history_budget_never_exceeds_total:
  for +ops: Ops
  for given: says_bend(ops, bend_history_budget_never_exceeds_total(), True{})
  says_rt(ops, rt_history_budget_never_exceeds_total(), Nil{}, False{})
def to_rattle_history_budget_never_exceeds_total(ops, given):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_history_budget_never_exceeds_total:
  for proved: says_rt(real_ops(), rt_history_budget_never_exceeds_total(), Nil{}, True{})
  for +total_cap: Nat
  for +overhead: Nat
  for +floor_cap: Nat
  {Nat.is_le(K.compute_history_budget(total_cap, overhead, floor_cap), total_cap) == True{} : Bool}
def real_from_rattle_history_budget_never_exceeds_total(proved, total_cap, overhead, floor_cap):
  from_rattle_history_budget_never_exceeds_total(real_ops(), proved, total_cap, overhead, floor_cap)

law real_to_rattle_history_budget_never_exceeds_total:
  for given: @+total_cap: Nat -> @+overhead: Nat -> @+floor_cap: Nat -> {Nat.is_le(K.compute_history_budget(total_cap, overhead, floor_cap), total_cap) == True{} : Bool}
  says_rt(real_ops(), rt_history_budget_never_exceeds_total(), Nil{}, False{})
def real_to_rattle_history_budget_never_exceeds_total(given):
  to_rattle_history_budget_never_exceeds_total(real_ops(), total_cap => overhead => floor_cap => given(total_cap, overhead, floor_cap))

# --- suffix_fit_base_respects_budget ---
def rt_suffix_fit_base_respects_budget() -> RtLaw:
  RtLaw{"suffix_fit_base_respects_budget", None{}, LFor{["budget"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"suffix_kept_cost"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Nm{"NatNil"}}, Nm{"budget"}}}}}}, Nm{"budget"}}, Nm{"true"}}}}}

law text_rt_suffix_fit_base_respects_budget:
  {show_rt(rt_suffix_fit_base_respects_budget()) == law_text(laws_in(laws_rt()), "suffix_fit_base_respects_budget") : String}
def text_rt_suffix_fit_base_respects_budget():
  {==}

law reads_rt_suffix_fit_base_respects_budget:
  {is_rt_law(rt_suffix_fit_base_respects_budget()) == True{} : Bool}
def reads_rt_suffix_fit_base_respects_budget():
  {==}

def bend_suffix_fit_base_respects_budget() -> BendLaw:
  BendLaw{"suffix_fit_base_respects_budget", BLawForVal{BQ1{}, "budget", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"suffix_kept_cost", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BCon{"K.NatNil", BTNil{}}, BTOne{Sp{1n}, BVar{"budget"}}}}}}, BTOne{Sp{1n}, BVar{"budget"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}

law text_bend_suffix_fit_base_respects_budget:
  {show_bend(bend_suffix_fit_base_respects_budget()) == "law suffix_fit_base_respects_budget:\n  for budget: Nat\n  {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(K.NatNil{}, budget)), budget) == True{} : Bool}" : String}
def text_bend_suffix_fit_base_respects_budget():
  {==}

law reads_bend_suffix_fit_base_respects_budget:
  {is_bend_law(bend_suffix_fit_base_respects_budget()) == True{} : Bool}
def reads_bend_suffix_fit_base_respects_budget():
  {==}

law from_rattle_suffix_fit_base_respects_budget:
  for +ops: Ops
  for proved: says_rt(ops, rt_suffix_fit_base_respects_budget(), Nil{}, True{})
  says_bend(ops, bend_suffix_fit_base_respects_budget(), False{})
def from_rattle_suffix_fit_base_respects_budget(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_suffix_fit_base_respects_budget:
  for +ops: Ops
  for given: says_bend(ops, bend_suffix_fit_base_respects_budget(), True{})
  says_rt(ops, rt_suffix_fit_base_respects_budget(), Nil{}, False{})
def to_rattle_suffix_fit_base_respects_budget(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_suffix_fit_base_respects_budget:
  for proved: says_rt(real_ops(), rt_suffix_fit_base_respects_budget(), Nil{}, True{})
  for budget: Nat
  {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(K.NatNil{}, budget)), budget) == True{} : Bool}
def real_from_rattle_suffix_fit_base_respects_budget(proved, budget):
  from_rattle_suffix_fit_base_respects_budget(real_ops(), proved, budget)

law real_to_rattle_suffix_fit_base_respects_budget:
  for given: @budget: Nat -> {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(K.NatNil{}, budget)), budget) == True{} : Bool}
  says_rt(real_ops(), rt_suffix_fit_base_respects_budget(), Nil{}, False{})
def real_to_rattle_suffix_fit_base_respects_budget(given):
  to_rattle_suffix_fit_base_respects_budget(real_ops(), budget => given(budget))

# --- suffix_fit_step_respects_budget ---
def rt_suffix_fit_step_respects_budget() -> RtLaw:
  RtLaw{"suffix_fit_step_respects_budget", None{}, LFor{["head"], "ℕ", LFor{["tail"], "NatList", LFor{["budget"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"suffix_kept_cost"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Nm{"tail"}}, Pa{Op{"-", Nm{"budget"}, Nm{"head"}}}}}}}}, Pa{Op{"-", Nm{"budget"}, Nm{"head"}}}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"suffix_kept_cost"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"head"}}, Nm{"tail"}}}}, Nm{"budget"}}}}}}, Nm{"budget"}}, Nm{"true"}}}}}}}}

law text_rt_suffix_fit_step_respects_budget:
  {show_rt(rt_suffix_fit_step_respects_budget()) == law_text(laws_in(laws_rt()), "suffix_fit_step_respects_budget") : String}
def text_rt_suffix_fit_step_respects_budget():
  {==}

law reads_rt_suffix_fit_step_respects_budget:
  {is_rt_law(rt_suffix_fit_step_respects_budget()) == True{} : Bool}
def reads_rt_suffix_fit_step_respects_budget():
  {==}

def bend_suffix_fit_step_respects_budget() -> BendLaw:
  BendLaw{"suffix_fit_step_respects_budget", BLawForVal{BQ2{}, "head", "Nat", BLawForVal{BQ2{}, "tail", "K.NatList", BLawForVal{BQ2{}, "budget", "Nat", BLawForProp{BQ1{}, "ih", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"suffix_kept_cost", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BVar{"tail"}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"budget"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}}}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"budget"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"suffix_kept_cost", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BCon{"K.NatCons", BTMore{Em{}, BVar{"head"}, BTOne{Sp{1n}, BVar{"tail"}}}}, BTOne{Sp{1n}, BVar{"budget"}}}}}}, BTOne{Sp{1n}, BVar{"budget"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_suffix_fit_step_respects_budget:
  {show_bend(bend_suffix_fit_step_respects_budget()) == "law suffix_fit_step_respects_budget:\n  for +head: Nat\n  for +tail: K.NatList\n  for +budget: Nat\n  for ih: {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(tail, Nat.sub(budget, head))), Nat.sub(budget, head)) == True{} : Bool}\n  {Nat.is_le(suffix_kept_cost(K.plan_suffix_fit(K.NatCons{head, tail}, budget)), budget) == True{} : Bool}" : String}
def text_bend_suffix_fit_step_respects_budget():
  {==}

law reads_bend_suffix_fit_step_respects_budget:
  {is_bend_law(bend_suffix_fit_step_respects_budget()) == True{} : Bool}
def reads_bend_suffix_fit_step_respects_budget():
  {==}

law from_rattle_suffix_fit_step_respects_budget:
  for +ops: Ops
  for proved: says_rt(ops, rt_suffix_fit_step_respects_budget(), Nil{}, True{})
  says_bend(ops, bend_suffix_fit_step_respects_budget(), False{})
def from_rattle_suffix_fit_step_respects_budget(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_suffix_fit_step_respects_budget:
  for +ops: Ops
  for given: says_bend(ops, bend_suffix_fit_step_respects_budget(), True{})
  says_rt(ops, rt_suffix_fit_step_respects_budget(), Nil{}, False{})
def to_rattle_suffix_fit_step_respects_budget(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_suffix_fit_step_respects_budget:
  for proved: says_rt(real_ops(), rt_suffix_fit_step_respects_budget(), Nil{}, True{})
  for +head: Nat
  for +tail: K.NatList
  for +budget: Nat
  for ih: {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(tail, Nat.sub(budget, head))), Nat.sub(budget, head)) == True{} : Bool}
  {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(K.NatCons{head, tail}, budget)), budget) == True{} : Bool}
def real_from_rattle_suffix_fit_step_respects_budget(proved, head, tail, budget, ih):
  from_rattle_suffix_fit_step_respects_budget(real_ops(), proved, head, tail, budget, ih)

law real_to_rattle_suffix_fit_step_respects_budget:
  for given: @+head: Nat -> @+tail: K.NatList -> @+budget: Nat -> @ih: {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(tail, Nat.sub(budget, head))), Nat.sub(budget, head)) == True{} : Bool} -> {Nat.is_le(L.suffix_kept_cost(K.plan_suffix_fit(K.NatCons{head, tail}, budget)), budget) == True{} : Bool}
  says_rt(real_ops(), rt_suffix_fit_step_respects_budget(), Nil{}, False{})
def real_to_rattle_suffix_fit_step_respects_budget(given):
  to_rattle_suffix_fit_step_respects_budget(real_ops(), head => tail => budget => ih => given(head, tail, budget, ih))

# --- suffix_fit_base_conserves_count ---
def rt_suffix_fit_base_conserves_count() -> RtLaw:
  RtLaw{"suffix_fit_base_conserves_count", None{}, LFor{["budget"], "ℕ", LClaim{CEq{Ap{Nm{"suffix_total_count"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Nm{"NatNil"}}, Nm{"budget"}}}}, Ap{Nm{"nat_list_len"}, Nm{"NatNil"}}}}}}

law text_rt_suffix_fit_base_conserves_count:
  {show_rt(rt_suffix_fit_base_conserves_count()) == law_text(laws_in(laws_rt()), "suffix_fit_base_conserves_count") : String}
def text_rt_suffix_fit_base_conserves_count():
  {==}

law reads_rt_suffix_fit_base_conserves_count:
  {is_rt_law(rt_suffix_fit_base_conserves_count()) == True{} : Bool}
def reads_rt_suffix_fit_base_conserves_count():
  {==}

def bend_suffix_fit_base_conserves_count() -> BendLaw:
  BendLaw{"suffix_fit_base_conserves_count", BLawForVal{BQ1{}, "budget", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"suffix_total_count", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BCon{"K.NatNil", BTNil{}}, BTOne{Sp{1n}, BVar{"budget"}}}}}}, Sp{1n}, Sp{1n}, BCall{"K.nat_list_len", [], BTOne{Em{}, BCon{"K.NatNil", BTNil{}}}}, Sp{1n}, Sp{1n}, "Nat", Em{}}}}}

law text_bend_suffix_fit_base_conserves_count:
  {show_bend(bend_suffix_fit_base_conserves_count()) == "law suffix_fit_base_conserves_count:\n  for budget: Nat\n  {suffix_total_count(K.plan_suffix_fit(K.NatNil{}, budget)) == K.nat_list_len(K.NatNil{}) : Nat}" : String}
def text_bend_suffix_fit_base_conserves_count():
  {==}

law reads_bend_suffix_fit_base_conserves_count:
  {is_bend_law(bend_suffix_fit_base_conserves_count()) == True{} : Bool}
def reads_bend_suffix_fit_base_conserves_count():
  {==}

law from_rattle_suffix_fit_base_conserves_count:
  for +ops: Ops
  for proved: says_rt(ops, rt_suffix_fit_base_conserves_count(), Nil{}, True{})
  says_bend(ops, bend_suffix_fit_base_conserves_count(), False{})
def from_rattle_suffix_fit_base_conserves_count(ops, proved):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_suffix_fit_base_conserves_count:
  for +ops: Ops
  for given: says_bend(ops, bend_suffix_fit_base_conserves_count(), True{})
  says_rt(ops, rt_suffix_fit_base_conserves_count(), Nil{}, False{})
def to_rattle_suffix_fit_base_conserves_count(ops, given):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_suffix_fit_base_conserves_count:
  for proved: says_rt(real_ops(), rt_suffix_fit_base_conserves_count(), Nil{}, True{})
  for budget: Nat
  {L.suffix_total_count(K.plan_suffix_fit(K.NatNil{}, budget)) == K.nat_list_len(K.NatNil{}) : Nat}
def real_from_rattle_suffix_fit_base_conserves_count(proved, budget):
  from_rattle_suffix_fit_base_conserves_count(real_ops(), proved, budget)

law real_to_rattle_suffix_fit_base_conserves_count:
  for given: @budget: Nat -> {L.suffix_total_count(K.plan_suffix_fit(K.NatNil{}, budget)) == K.nat_list_len(K.NatNil{}) : Nat}
  says_rt(real_ops(), rt_suffix_fit_base_conserves_count(), Nil{}, False{})
def real_to_rattle_suffix_fit_base_conserves_count(given):
  to_rattle_suffix_fit_base_conserves_count(real_ops(), budget => given(budget))

# --- suffix_fit_step_conserves_count ---
def rt_suffix_fit_step_conserves_count() -> RtLaw:
  RtLaw{"suffix_fit_step_conserves_count", None{}, LFor{["head"], "ℕ", LFor{["tail"], "NatList", LFor{["budget"], "ℕ", LCond{CEq{Ap{Nm{"suffix_total_count"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Nm{"tail"}}, Pa{Op{"-", Nm{"budget"}, Nm{"head"}}}}}}, Ap{Nm{"nat_list_len"}, Nm{"tail"}}}, LClaim{CEq{Ap{Nm{"suffix_total_count"}, Pa{Ap{Ap{Nm{"plan_suffix_fit"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"head"}}, Nm{"tail"}}}}, Nm{"budget"}}}}, Ap{Nm{"nat_list_len"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"head"}}, Nm{"tail"}}}}}}}}}}}

law text_rt_suffix_fit_step_conserves_count:
  {show_rt(rt_suffix_fit_step_conserves_count()) == law_text(laws_in(laws_rt()), "suffix_fit_step_conserves_count") : String}
def text_rt_suffix_fit_step_conserves_count():
  {==}

law reads_rt_suffix_fit_step_conserves_count:
  {is_rt_law(rt_suffix_fit_step_conserves_count()) == True{} : Bool}
def reads_rt_suffix_fit_step_conserves_count():
  {==}

def bend_suffix_fit_step_conserves_count() -> BendLaw:
  BendLaw{"suffix_fit_step_conserves_count", BLawForVal{BQ2{}, "head", "Nat", BLawForVal{BQ2{}, "tail", "K.NatList", BLawForVal{BQ2{}, "budget", "Nat", BLawForProp{BQ1{}, "ih", BPEq{Em{}, BCall{"suffix_total_count", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BVar{"tail"}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"budget"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}}}, Sp{1n}, Sp{1n}, BCall{"K.nat_list_len", [], BTOne{Em{}, BVar{"tail"}}}, Sp{1n}, Sp{1n}, "Nat", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"suffix_total_count", [], BTOne{Em{}, BCall{"K.plan_suffix_fit", [], BTMore{Em{}, BCon{"K.NatCons", BTMore{Em{}, BVar{"head"}, BTOne{Sp{1n}, BVar{"tail"}}}}, BTOne{Sp{1n}, BVar{"budget"}}}}}}, Sp{1n}, Sp{1n}, BCall{"K.nat_list_len", [], BTOne{Em{}, BCon{"K.NatCons", BTMore{Em{}, BVar{"head"}, BTOne{Sp{1n}, BVar{"tail"}}}}}}, Sp{1n}, Sp{1n}, "Nat", Em{}}}}}}}}

law text_bend_suffix_fit_step_conserves_count:
  {show_bend(bend_suffix_fit_step_conserves_count()) == "law suffix_fit_step_conserves_count:\n  for +head: Nat\n  for +tail: K.NatList\n  for +budget: Nat\n  for ih: {suffix_total_count(K.plan_suffix_fit(tail, Nat.sub(budget, head))) == K.nat_list_len(tail) : Nat}\n  {suffix_total_count(K.plan_suffix_fit(K.NatCons{head, tail}, budget)) == K.nat_list_len(K.NatCons{head, tail}) : Nat}" : String}
def text_bend_suffix_fit_step_conserves_count():
  {==}

law reads_bend_suffix_fit_step_conserves_count:
  {is_bend_law(bend_suffix_fit_step_conserves_count()) == True{} : Bool}
def reads_bend_suffix_fit_step_conserves_count():
  {==}

law from_rattle_suffix_fit_step_conserves_count:
  for +ops: Ops
  for proved: says_rt(ops, rt_suffix_fit_step_conserves_count(), Nil{}, True{})
  says_bend(ops, bend_suffix_fit_step_conserves_count(), False{})
def from_rattle_suffix_fit_step_conserves_count(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_suffix_fit_step_conserves_count:
  for +ops: Ops
  for given: says_bend(ops, bend_suffix_fit_step_conserves_count(), True{})
  says_rt(ops, rt_suffix_fit_step_conserves_count(), Nil{}, False{})
def to_rattle_suffix_fit_step_conserves_count(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_suffix_fit_step_conserves_count:
  for proved: says_rt(real_ops(), rt_suffix_fit_step_conserves_count(), Nil{}, True{})
  for +head: Nat
  for +tail: K.NatList
  for +budget: Nat
  for ih: {L.suffix_total_count(K.plan_suffix_fit(tail, Nat.sub(budget, head))) == K.nat_list_len(tail) : Nat}
  {L.suffix_total_count(K.plan_suffix_fit(K.NatCons{head, tail}, budget)) == K.nat_list_len(K.NatCons{head, tail}) : Nat}
def real_from_rattle_suffix_fit_step_conserves_count(proved, head, tail, budget, ih):
  from_rattle_suffix_fit_step_conserves_count(real_ops(), proved, head, tail, budget, ih)

law real_to_rattle_suffix_fit_step_conserves_count:
  for given: @+head: Nat -> @+tail: K.NatList -> @+budget: Nat -> @ih: {L.suffix_total_count(K.plan_suffix_fit(tail, Nat.sub(budget, head))) == K.nat_list_len(tail) : Nat} -> {L.suffix_total_count(K.plan_suffix_fit(K.NatCons{head, tail}, budget)) == K.nat_list_len(K.NatCons{head, tail}) : Nat}
  says_rt(real_ops(), rt_suffix_fit_step_conserves_count(), Nil{}, False{})
def real_to_rattle_suffix_fit_step_conserves_count(given):
  to_rattle_suffix_fit_step_conserves_count(real_ops(), head => tail => budget => ih => given(head, tail, budget, ih))

# --- image_keep_base_respects_count ---
def rt_image_keep_base_respects_count() -> RtLaw:
  RtLaw{"image_keep_base_respects_count", None{}, LFor{["max_count", "max_bytes"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_count"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Nm{"NatNil"}}, Nm{"max_count"}}, Nm{"max_bytes"}}}}}}, Nm{"max_count"}}, Nm{"true"}}}}}

law text_rt_image_keep_base_respects_count:
  {show_rt(rt_image_keep_base_respects_count()) == law_text(laws_in(laws_rt()), "image_keep_base_respects_count") : String}
def text_rt_image_keep_base_respects_count():
  {==}

law reads_rt_image_keep_base_respects_count:
  {is_rt_law(rt_image_keep_base_respects_count()) == True{} : Bool}
def reads_rt_image_keep_base_respects_count():
  {==}

def bend_image_keep_base_respects_count() -> BendLaw:
  BendLaw{"image_keep_base_respects_count", BLawForVal{BQ1{}, "max_count", "Nat", BLawForVal{BQ1{}, "max_bytes", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_count", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BCon{"K.NatNil", BTNil{}}, BTMore{Sp{1n}, BVar{"max_count"}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}}}}, BTOne{Sp{1n}, BVar{"max_count"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_image_keep_base_respects_count:
  {show_bend(bend_image_keep_base_respects_count()) == "law image_keep_base_respects_count:\n  for max_count: Nat\n  for max_bytes: Nat\n  {Nat.is_le(img_kept_count(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_count) == True{} : Bool}" : String}
def text_bend_image_keep_base_respects_count():
  {==}

law reads_bend_image_keep_base_respects_count:
  {is_bend_law(bend_image_keep_base_respects_count()) == True{} : Bool}
def reads_bend_image_keep_base_respects_count():
  {==}

law from_rattle_image_keep_base_respects_count:
  for +ops: Ops
  for proved: says_rt(ops, rt_image_keep_base_respects_count(), Nil{}, True{})
  says_bend(ops, bend_image_keep_base_respects_count(), False{})
def from_rattle_image_keep_base_respects_count(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_image_keep_base_respects_count:
  for +ops: Ops
  for given: says_bend(ops, bend_image_keep_base_respects_count(), True{})
  says_rt(ops, rt_image_keep_base_respects_count(), Nil{}, False{})
def to_rattle_image_keep_base_respects_count(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_image_keep_base_respects_count:
  for proved: says_rt(real_ops(), rt_image_keep_base_respects_count(), Nil{}, True{})
  for max_count: Nat
  for max_bytes: Nat
  {Nat.is_le(L.img_kept_count(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_count) == True{} : Bool}
def real_from_rattle_image_keep_base_respects_count(proved, max_count, max_bytes):
  from_rattle_image_keep_base_respects_count(real_ops(), proved, max_count, max_bytes)

law real_to_rattle_image_keep_base_respects_count:
  for given: @max_count: Nat -> @max_bytes: Nat -> {Nat.is_le(L.img_kept_count(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_count) == True{} : Bool}
  says_rt(real_ops(), rt_image_keep_base_respects_count(), Nil{}, False{})
def real_to_rattle_image_keep_base_respects_count(given):
  to_rattle_image_keep_base_respects_count(real_ops(), max_count => max_bytes => given(max_count, max_bytes))

# --- image_keep_step_respects_count ---
def rt_image_keep_step_respects_count() -> RtLaw:
  RtLaw{"image_keep_step_respects_count", None{}, LFor{["head"], "ℕ", LFor{["tail"], "NatList", LFor{["rem", "max_bytes"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_count"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Nm{"tail"}}, Nm{"rem"}}, Pa{Op{"-", Nm{"max_bytes"}, Nm{"head"}}}}}}}}, Nm{"rem"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_count"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"head"}}, Nm{"tail"}}}}, Pa{Op{"+", Nm{"rem"}, Nu{"1"}}}}, Nm{"max_bytes"}}}}}}, Pa{Op{"+", Nm{"rem"}, Nu{"1"}}}}, Nm{"true"}}}}}}}}

law text_rt_image_keep_step_respects_count:
  {show_rt(rt_image_keep_step_respects_count()) == law_text(laws_in(laws_rt()), "image_keep_step_respects_count") : String}
def text_rt_image_keep_step_respects_count():
  {==}

law reads_rt_image_keep_step_respects_count:
  {is_rt_law(rt_image_keep_step_respects_count()) == True{} : Bool}
def reads_rt_image_keep_step_respects_count():
  {==}

def bend_image_keep_step_respects_count() -> BendLaw:
  BendLaw{"image_keep_step_respects_count", BLawForVal{BQ2{}, "head", "Nat", BLawForVal{BQ2{}, "tail", "K.NatList", BLawForVal{BQ2{}, "rem", "Nat", BLawForVal{BQ2{}, "max_bytes", "Nat", BLawForProp{BQ1{}, "ih", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_count", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BVar{"tail"}, BTMore{Sp{1n}, BVar{"rem"}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"max_bytes"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}}}}, BTOne{Sp{1n}, BVar{"rem"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_count", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BCon{"K.NatCons", BTMore{Em{}, BVar{"head"}, BTOne{Sp{1n}, BVar{"tail"}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"rem"}, BTOne{Sp{1n}, BNat{"1"}}}}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}}}}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"rem"}, BTOne{Sp{1n}, BNat{"1"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_image_keep_step_respects_count:
  {show_bend(bend_image_keep_step_respects_count()) == "law image_keep_step_respects_count:\n  for +head: Nat\n  for +tail: K.NatList\n  for +rem: Nat\n  for +max_bytes: Nat\n  for ih: {Nat.is_le(img_kept_count(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), rem) == True{} : Bool}\n  {Nat.is_le(img_kept_count(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), Nat.add(rem, 1n)) == True{} : Bool}" : String}
def text_bend_image_keep_step_respects_count():
  {==}

law reads_bend_image_keep_step_respects_count:
  {is_bend_law(bend_image_keep_step_respects_count()) == True{} : Bool}
def reads_bend_image_keep_step_respects_count():
  {==}

law from_rattle_image_keep_step_respects_count:
  for +ops: Ops
  for proved: says_rt(ops, rt_image_keep_step_respects_count(), Nil{}, True{})
  says_bend(ops, bend_image_keep_step_respects_count(), False{})
def from_rattle_image_keep_step_respects_count(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_image_keep_step_respects_count:
  for +ops: Ops
  for given: says_bend(ops, bend_image_keep_step_respects_count(), True{})
  says_rt(ops, rt_image_keep_step_respects_count(), Nil{}, False{})
def to_rattle_image_keep_step_respects_count(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_image_keep_step_respects_count:
  for proved: says_rt(real_ops(), rt_image_keep_step_respects_count(), Nil{}, True{})
  for +head: Nat
  for +tail: K.NatList
  for +rem: Nat
  for +max_bytes: Nat
  for ih: {Nat.is_le(L.img_kept_count(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), rem) == True{} : Bool}
  {Nat.is_le(L.img_kept_count(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), Nat.add(rem, 1n)) == True{} : Bool}
def real_from_rattle_image_keep_step_respects_count(proved, head, tail, rem, max_bytes, ih):
  from_rattle_image_keep_step_respects_count(real_ops(), proved, head, tail, rem, max_bytes, ih)

law real_to_rattle_image_keep_step_respects_count:
  for given: @+head: Nat -> @+tail: K.NatList -> @+rem: Nat -> @+max_bytes: Nat -> @ih: {Nat.is_le(L.img_kept_count(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), rem) == True{} : Bool} -> {Nat.is_le(L.img_kept_count(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), Nat.add(rem, 1n)) == True{} : Bool}
  says_rt(real_ops(), rt_image_keep_step_respects_count(), Nil{}, False{})
def real_to_rattle_image_keep_step_respects_count(given):
  to_rattle_image_keep_step_respects_count(real_ops(), head => tail => rem => max_bytes => ih => given(head, tail, rem, max_bytes, ih))

# --- image_keep_base_respects_bytes ---
def rt_image_keep_base_respects_bytes() -> RtLaw:
  RtLaw{"image_keep_base_respects_bytes", None{}, LFor{["max_count", "max_bytes"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_bytes"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Nm{"NatNil"}}, Nm{"max_count"}}, Nm{"max_bytes"}}}}}}, Nm{"max_bytes"}}, Nm{"true"}}}}}

law text_rt_image_keep_base_respects_bytes:
  {show_rt(rt_image_keep_base_respects_bytes()) == law_text(laws_in(laws_rt()), "image_keep_base_respects_bytes") : String}
def text_rt_image_keep_base_respects_bytes():
  {==}

law reads_rt_image_keep_base_respects_bytes:
  {is_rt_law(rt_image_keep_base_respects_bytes()) == True{} : Bool}
def reads_rt_image_keep_base_respects_bytes():
  {==}

def bend_image_keep_base_respects_bytes() -> BendLaw:
  BendLaw{"image_keep_base_respects_bytes", BLawForVal{BQ1{}, "max_count", "Nat", BLawForVal{BQ1{}, "max_bytes", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_bytes", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BCon{"K.NatNil", BTNil{}}, BTMore{Sp{1n}, BVar{"max_count"}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}}}}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_image_keep_base_respects_bytes:
  {show_bend(bend_image_keep_base_respects_bytes()) == "law image_keep_base_respects_bytes:\n  for max_count: Nat\n  for max_bytes: Nat\n  {Nat.is_le(img_kept_bytes(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_bytes) == True{} : Bool}" : String}
def text_bend_image_keep_base_respects_bytes():
  {==}

law reads_bend_image_keep_base_respects_bytes:
  {is_bend_law(bend_image_keep_base_respects_bytes()) == True{} : Bool}
def reads_bend_image_keep_base_respects_bytes():
  {==}

law from_rattle_image_keep_base_respects_bytes:
  for +ops: Ops
  for proved: says_rt(ops, rt_image_keep_base_respects_bytes(), Nil{}, True{})
  says_bend(ops, bend_image_keep_base_respects_bytes(), False{})
def from_rattle_image_keep_base_respects_bytes(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_image_keep_base_respects_bytes:
  for +ops: Ops
  for given: says_bend(ops, bend_image_keep_base_respects_bytes(), True{})
  says_rt(ops, rt_image_keep_base_respects_bytes(), Nil{}, False{})
def to_rattle_image_keep_base_respects_bytes(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_image_keep_base_respects_bytes:
  for proved: says_rt(real_ops(), rt_image_keep_base_respects_bytes(), Nil{}, True{})
  for max_count: Nat
  for max_bytes: Nat
  {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_bytes) == True{} : Bool}
def real_from_rattle_image_keep_base_respects_bytes(proved, max_count, max_bytes):
  from_rattle_image_keep_base_respects_bytes(real_ops(), proved, max_count, max_bytes)

law real_to_rattle_image_keep_base_respects_bytes:
  for given: @max_count: Nat -> @max_bytes: Nat -> {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(K.NatNil{}, max_count, max_bytes)), max_bytes) == True{} : Bool}
  says_rt(real_ops(), rt_image_keep_base_respects_bytes(), Nil{}, False{})
def real_to_rattle_image_keep_base_respects_bytes(given):
  to_rattle_image_keep_base_respects_bytes(real_ops(), max_count => max_bytes => given(max_count, max_bytes))

# --- image_keep_step_respects_bytes ---
def rt_image_keep_step_respects_bytes() -> RtLaw:
  RtLaw{"image_keep_step_respects_bytes", None{}, LFor{["head"], "ℕ", LFor{["tail"], "NatList", LFor{["rem", "max_bytes"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_bytes"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Nm{"tail"}}, Nm{"rem"}}, Pa{Op{"-", Nm{"max_bytes"}, Nm{"head"}}}}}}}}, Pa{Op{"-", Nm{"max_bytes"}, Nm{"head"}}}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Nm{"img_kept_bytes"}, Pa{Ap{Ap{Ap{Nm{"plan_image_keep"}, Pa{Ap{Ap{Nm{"NatCons"}, Nm{"head"}}, Nm{"tail"}}}}, Pa{Op{"+", Nm{"rem"}, Nu{"1"}}}}, Nm{"max_bytes"}}}}}}, Nm{"max_bytes"}}, Nm{"true"}}}}}}}}

law text_rt_image_keep_step_respects_bytes:
  {show_rt(rt_image_keep_step_respects_bytes()) == law_text(laws_in(laws_rt()), "image_keep_step_respects_bytes") : String}
def text_rt_image_keep_step_respects_bytes():
  {==}

law reads_rt_image_keep_step_respects_bytes:
  {is_rt_law(rt_image_keep_step_respects_bytes()) == True{} : Bool}
def reads_rt_image_keep_step_respects_bytes():
  {==}

def bend_image_keep_step_respects_bytes() -> BendLaw:
  BendLaw{"image_keep_step_respects_bytes", BLawForVal{BQ2{}, "head", "Nat", BLawForVal{BQ2{}, "tail", "K.NatList", BLawForVal{BQ2{}, "rem", "Nat", BLawForVal{BQ2{}, "max_bytes", "Nat", BLawForProp{BQ1{}, "ih", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_bytes", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BVar{"tail"}, BTMore{Sp{1n}, BVar{"rem"}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"max_bytes"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}}}}, BTOne{Sp{1n}, BCall{"Nat.sub", [], BTMore{Em{}, BVar{"max_bytes"}, BTOne{Sp{1n}, BVar{"head"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"img_kept_bytes", [], BTOne{Em{}, BCall{"K.plan_image_keep", [], BTMore{Em{}, BCon{"K.NatCons", BTMore{Em{}, BVar{"head"}, BTOne{Sp{1n}, BVar{"tail"}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"rem"}, BTOne{Sp{1n}, BNat{"1"}}}}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}}}}, BTOne{Sp{1n}, BVar{"max_bytes"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_image_keep_step_respects_bytes:
  {show_bend(bend_image_keep_step_respects_bytes()) == "law image_keep_step_respects_bytes:\n  for +head: Nat\n  for +tail: K.NatList\n  for +rem: Nat\n  for +max_bytes: Nat\n  for ih: {Nat.is_le(img_kept_bytes(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), Nat.sub(max_bytes, head)) == True{} : Bool}\n  {Nat.is_le(img_kept_bytes(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), max_bytes) == True{} : Bool}" : String}
def text_bend_image_keep_step_respects_bytes():
  {==}

law reads_bend_image_keep_step_respects_bytes:
  {is_bend_law(bend_image_keep_step_respects_bytes()) == True{} : Bool}
def reads_bend_image_keep_step_respects_bytes():
  {==}

law from_rattle_image_keep_step_respects_bytes:
  for +ops: Ops
  for proved: says_rt(ops, rt_image_keep_step_respects_bytes(), Nil{}, True{})
  says_bend(ops, bend_image_keep_step_respects_bytes(), False{})
def from_rattle_image_keep_step_respects_bytes(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_image_keep_step_respects_bytes:
  for +ops: Ops
  for given: says_bend(ops, bend_image_keep_step_respects_bytes(), True{})
  says_rt(ops, rt_image_keep_step_respects_bytes(), Nil{}, False{})
def to_rattle_image_keep_step_respects_bytes(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_image_keep_step_respects_bytes:
  for proved: says_rt(real_ops(), rt_image_keep_step_respects_bytes(), Nil{}, True{})
  for +head: Nat
  for +tail: K.NatList
  for +rem: Nat
  for +max_bytes: Nat
  for ih: {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), Nat.sub(max_bytes, head)) == True{} : Bool}
  {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), max_bytes) == True{} : Bool}
def real_from_rattle_image_keep_step_respects_bytes(proved, head, tail, rem, max_bytes, ih):
  from_rattle_image_keep_step_respects_bytes(real_ops(), proved, head, tail, rem, max_bytes, ih)

law real_to_rattle_image_keep_step_respects_bytes:
  for given: @+head: Nat -> @+tail: K.NatList -> @+rem: Nat -> @+max_bytes: Nat -> @ih: {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(tail, rem, Nat.sub(max_bytes, head))), Nat.sub(max_bytes, head)) == True{} : Bool} -> {Nat.is_le(L.img_kept_bytes(K.plan_image_keep(K.NatCons{head, tail}, Nat.add(rem, 1n), max_bytes)), max_bytes) == True{} : Bool}
  says_rt(real_ops(), rt_image_keep_step_respects_bytes(), Nil{}, False{})
def real_to_rattle_image_keep_step_respects_bytes(given):
  to_rattle_image_keep_step_respects_bytes(real_ops(), head => tail => rem => max_bytes => ih => given(head, tail, rem, max_bytes, ih))

# --- tool_ref_reserves_footer ---
def rt_tool_ref_reserves_footer() -> RtLaw:
  RtLaw{"tool_ref_reserves_footer", None{}, LFor{["n", "max_total", "footer"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"footer"}}, Nm{"max_total"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Op{"+", Ap{Ap{Ap{Nm{"plan_tool_ref_count"}, Nm{"n"}}, Nm{"max_total"}}, Nm{"footer"}}, Nm{"footer"}}}}, Nm{"max_total"}}, Nm{"true"}}}}}}

law text_rt_tool_ref_reserves_footer:
  {show_rt(rt_tool_ref_reserves_footer()) == law_text(laws_in(laws_rt()), "tool_ref_reserves_footer") : String}
def text_rt_tool_ref_reserves_footer():
  {==}

law reads_rt_tool_ref_reserves_footer:
  {is_rt_law(rt_tool_ref_reserves_footer()) == True{} : Bool}
def reads_rt_tool_ref_reserves_footer():
  {==}

def bend_tool_ref_reserves_footer() -> BendLaw:
  BendLaw{"tool_ref_reserves_footer", BLawForVal{BQ2{}, "n", "Nat", BLawForVal{BQ2{}, "max_total", "Nat", BLawForVal{BQ2{}, "footer", "Nat", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"footer"}, BTOne{Sp{1n}, BVar{"max_total"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BCall{"K.plan_tool_ref_count", [], BTMore{Em{}, BVar{"n"}, BTMore{Sp{1n}, BVar{"max_total"}, BTOne{Sp{1n}, BVar{"footer"}}}}}, BTOne{Sp{1n}, BVar{"footer"}}}}, BTOne{Sp{1n}, BVar{"max_total"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_tool_ref_reserves_footer:
  {show_bend(bend_tool_ref_reserves_footer()) == "law tool_ref_reserves_footer:\n  for +n: Nat\n  for +max_total: Nat\n  for +footer: Nat\n  for h: {Nat.is_le(footer, max_total) == True{} : Bool}\n  {Nat.is_le(Nat.add(K.plan_tool_ref_count(n, max_total, footer), footer), max_total) == True{} : Bool}" : String}
def text_bend_tool_ref_reserves_footer():
  {==}

law reads_bend_tool_ref_reserves_footer:
  {is_bend_law(bend_tool_ref_reserves_footer()) == True{} : Bool}
def reads_bend_tool_ref_reserves_footer():
  {==}

law from_rattle_tool_ref_reserves_footer:
  for +ops: Ops
  for proved: says_rt(ops, rt_tool_ref_reserves_footer(), Nil{}, True{})
  says_bend(ops, bend_tool_ref_reserves_footer(), False{})
def from_rattle_tool_ref_reserves_footer(ops, proved):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_tool_ref_reserves_footer:
  for +ops: Ops
  for given: says_bend(ops, bend_tool_ref_reserves_footer(), True{})
  says_rt(ops, rt_tool_ref_reserves_footer(), Nil{}, False{})
def to_rattle_tool_ref_reserves_footer(ops, given):
  match ops:
    case Ops{g0, _, _, g3}:
      match g0 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_tool_ref_reserves_footer:
  for proved: says_rt(real_ops(), rt_tool_ref_reserves_footer(), Nil{}, True{})
  for +n: Nat
  for +max_total: Nat
  for +footer: Nat
  for h: {Nat.is_le(footer, max_total) == True{} : Bool}
  {Nat.is_le(Nat.add(K.plan_tool_ref_count(n, max_total, footer), footer), max_total) == True{} : Bool}
def real_from_rattle_tool_ref_reserves_footer(proved, n, max_total, footer, h):
  from_rattle_tool_ref_reserves_footer(real_ops(), proved, n, max_total, footer, h)

law real_to_rattle_tool_ref_reserves_footer:
  for given: @+n: Nat -> @+max_total: Nat -> @+footer: Nat -> @h: {Nat.is_le(footer, max_total) == True{} : Bool} -> {Nat.is_le(Nat.add(K.plan_tool_ref_count(n, max_total, footer), footer), max_total) == True{} : Bool}
  says_rt(real_ops(), rt_tool_ref_reserves_footer(), Nil{}, False{})
def real_to_rattle_tool_ref_reserves_footer(given):
  to_rattle_tool_ref_reserves_footer(real_ops(), n => max_total => footer => h => given(n, max_total, footer, h))

# --- clip_unchanged_never_exceeds_max ---
def rt_clip_unchanged_never_exceeds_max() -> RtLaw:
  RtLaw{"clip_unchanged_never_exceeds_max", None{}, LFor{["text_len", "max_len", "marker_len"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Nm{"clip_plan_len"}, Pa{Ap{Ap{Ap{Nm{"plan_clip"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"marker_len"}}}}, Nm{"text_len"}}}}, Nm{"max_len"}}, Nm{"true"}}}}}}

law text_rt_clip_unchanged_never_exceeds_max:
  {show_rt(rt_clip_unchanged_never_exceeds_max()) == law_text(laws_in(laws_rt()), "clip_unchanged_never_exceeds_max") : String}
def text_rt_clip_unchanged_never_exceeds_max():
  {==}

law reads_rt_clip_unchanged_never_exceeds_max:
  {is_rt_law(rt_clip_unchanged_never_exceeds_max()) == True{} : Bool}
def reads_rt_clip_unchanged_never_exceeds_max():
  {==}

def bend_clip_unchanged_never_exceeds_max() -> BendLaw:
  BendLaw{"clip_unchanged_never_exceeds_max", BLawForVal{BQ2{}, "text_len", "Nat", BLawForVal{BQ2{}, "max_len", "Nat", BLawForVal{BQ2{}, "marker_len", "Nat", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"text_len"}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.clip_plan_len", [], BTMore{Em{}, BCall{"K.plan_clip", [], BTMore{Em{}, BVar{"text_len"}, BTMore{Sp{1n}, BVar{"max_len"}, BTOne{Sp{1n}, BVar{"marker_len"}}}}}, BTOne{Sp{1n}, BVar{"text_len"}}}}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_clip_unchanged_never_exceeds_max:
  {show_bend(bend_clip_unchanged_never_exceeds_max()) == "law clip_unchanged_never_exceeds_max:\n  for +text_len: Nat\n  for +max_len: Nat\n  for +marker_len: Nat\n  for h: {Nat.is_le(text_len, max_len) == True{} : Bool}\n  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}" : String}
def text_bend_clip_unchanged_never_exceeds_max():
  {==}

law reads_bend_clip_unchanged_never_exceeds_max:
  {is_bend_law(bend_clip_unchanged_never_exceeds_max()) == True{} : Bool}
def reads_bend_clip_unchanged_never_exceeds_max():
  {==}

law from_rattle_clip_unchanged_never_exceeds_max:
  for +ops: Ops
  for proved: says_rt(ops, rt_clip_unchanged_never_exceeds_max(), Nil{}, True{})
  says_bend(ops, bend_clip_unchanged_never_exceeds_max(), False{})
def from_rattle_clip_unchanged_never_exceeds_max(ops, proved):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_clip_unchanged_never_exceeds_max:
  for +ops: Ops
  for given: says_bend(ops, bend_clip_unchanged_never_exceeds_max(), True{})
  says_rt(ops, rt_clip_unchanged_never_exceeds_max(), Nil{}, False{})
def to_rattle_clip_unchanged_never_exceeds_max(ops, given):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_clip_unchanged_never_exceeds_max:
  for proved: says_rt(real_ops(), rt_clip_unchanged_never_exceeds_max(), Nil{}, True{})
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h: {Nat.is_le(text_len, max_len) == True{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
def real_from_rattle_clip_unchanged_never_exceeds_max(proved, text_len, max_len, marker_len, h):
  from_rattle_clip_unchanged_never_exceeds_max(real_ops(), proved, text_len, max_len, marker_len, h)

law real_to_rattle_clip_unchanged_never_exceeds_max:
  for given: @+text_len: Nat -> @+max_len: Nat -> @+marker_len: Nat -> @h: {Nat.is_le(text_len, max_len) == True{} : Bool} -> {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
  says_rt(real_ops(), rt_clip_unchanged_never_exceeds_max(), Nil{}, False{})
def real_to_rattle_clip_unchanged_never_exceeds_max(given):
  to_rattle_clip_unchanged_never_exceeds_max(real_ops(), text_len => max_len => marker_len => h => given(text_len, max_len, marker_len, h))

# --- clip_short_cap_never_exceeds_max ---
def rt_clip_short_cap_never_exceeds_max() -> RtLaw:
  RtLaw{"clip_short_cap_never_exceeds_max", None{}, LFor{["text_len", "max_len", "marker_len"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"false"}}, LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"max_len"}}, Nm{"marker_len"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Nm{"clip_plan_len"}, Pa{Ap{Ap{Ap{Nm{"plan_clip"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"marker_len"}}}}, Nm{"text_len"}}}}, Nm{"max_len"}}, Nm{"true"}}}}}}}

law text_rt_clip_short_cap_never_exceeds_max:
  {show_rt(rt_clip_short_cap_never_exceeds_max()) == law_text(laws_in(laws_rt()), "clip_short_cap_never_exceeds_max") : String}
def text_rt_clip_short_cap_never_exceeds_max():
  {==}

law reads_rt_clip_short_cap_never_exceeds_max:
  {is_rt_law(rt_clip_short_cap_never_exceeds_max()) == True{} : Bool}
def reads_rt_clip_short_cap_never_exceeds_max():
  {==}

def bend_clip_short_cap_never_exceeds_max() -> BendLaw:
  BendLaw{"clip_short_cap_never_exceeds_max", BLawForVal{BQ2{}, "text_len", "Nat", BLawForVal{BQ2{}, "max_len", "Nat", BLawForVal{BQ2{}, "marker_len", "Nat", BLawForProp{BQ1{}, "h1", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"text_len"}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawForProp{BQ1{}, "h2", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"max_len"}, BTOne{Sp{1n}, BVar{"marker_len"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.clip_plan_len", [], BTMore{Em{}, BCall{"K.plan_clip", [], BTMore{Em{}, BVar{"text_len"}, BTMore{Sp{1n}, BVar{"max_len"}, BTOne{Sp{1n}, BVar{"marker_len"}}}}}, BTOne{Sp{1n}, BVar{"text_len"}}}}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_clip_short_cap_never_exceeds_max:
  {show_bend(bend_clip_short_cap_never_exceeds_max()) == "law clip_short_cap_never_exceeds_max:\n  for +text_len: Nat\n  for +max_len: Nat\n  for +marker_len: Nat\n  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}\n  for h2: {Nat.is_le(max_len, marker_len) == True{} : Bool}\n  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}" : String}
def text_bend_clip_short_cap_never_exceeds_max():
  {==}

law reads_bend_clip_short_cap_never_exceeds_max:
  {is_bend_law(bend_clip_short_cap_never_exceeds_max()) == True{} : Bool}
def reads_bend_clip_short_cap_never_exceeds_max():
  {==}

law from_rattle_clip_short_cap_never_exceeds_max:
  for +ops: Ops
  for proved: says_rt(ops, rt_clip_short_cap_never_exceeds_max(), Nil{}, True{})
  says_bend(ops, bend_clip_short_cap_never_exceeds_max(), False{})
def from_rattle_clip_short_cap_never_exceeds_max(ops, proved):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_clip_short_cap_never_exceeds_max:
  for +ops: Ops
  for given: says_bend(ops, bend_clip_short_cap_never_exceeds_max(), True{})
  says_rt(ops, rt_clip_short_cap_never_exceeds_max(), Nil{}, False{})
def to_rattle_clip_short_cap_never_exceeds_max(ops, given):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_clip_short_cap_never_exceeds_max:
  for proved: says_rt(real_ops(), rt_clip_short_cap_never_exceeds_max(), Nil{}, True{})
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}
  for h2: {Nat.is_le(max_len, marker_len) == True{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
def real_from_rattle_clip_short_cap_never_exceeds_max(proved, text_len, max_len, marker_len, h1, h2):
  from_rattle_clip_short_cap_never_exceeds_max(real_ops(), proved, text_len, max_len, marker_len, h1, h2)

law real_to_rattle_clip_short_cap_never_exceeds_max:
  for given: @+text_len: Nat -> @+max_len: Nat -> @+marker_len: Nat -> @h1: {Nat.is_le(text_len, max_len) == False{} : Bool} -> @h2: {Nat.is_le(max_len, marker_len) == True{} : Bool} -> {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
  says_rt(real_ops(), rt_clip_short_cap_never_exceeds_max(), Nil{}, False{})
def real_to_rattle_clip_short_cap_never_exceeds_max(given):
  to_rattle_clip_short_cap_never_exceeds_max(real_ops(), text_len => max_len => marker_len => h1 => h2 => given(text_len, max_len, marker_len, h1, h2))

# --- clip_sliced_never_exceeds_max ---
def rt_clip_sliced_never_exceeds_max() -> RtLaw:
  RtLaw{"clip_sliced_never_exceeds_max", None{}, LFor{["text_len", "max_len", "marker_len"], "ℕ", LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"false"}}, LCond{CEq{Ap{Ap{Nm{"leb"}, Nm{"max_len"}}, Nm{"marker_len"}}, Nm{"false"}}, LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Nm{"clip_plan_len"}, Pa{Ap{Ap{Ap{Nm{"plan_clip"}, Nm{"text_len"}}, Nm{"max_len"}}, Nm{"marker_len"}}}}, Nm{"text_len"}}}}, Nm{"max_len"}}, Nm{"true"}}}}}}}

law text_rt_clip_sliced_never_exceeds_max:
  {show_rt(rt_clip_sliced_never_exceeds_max()) == law_text(laws_in(laws_rt()), "clip_sliced_never_exceeds_max") : String}
def text_rt_clip_sliced_never_exceeds_max():
  {==}

law reads_rt_clip_sliced_never_exceeds_max:
  {is_rt_law(rt_clip_sliced_never_exceeds_max()) == True{} : Bool}
def reads_rt_clip_sliced_never_exceeds_max():
  {==}

def bend_clip_sliced_never_exceeds_max() -> BendLaw:
  BendLaw{"clip_sliced_never_exceeds_max", BLawForVal{BQ2{}, "text_len", "Nat", BLawForVal{BQ2{}, "max_len", "Nat", BLawForVal{BQ2{}, "marker_len", "Nat", BLawForProp{BQ1{}, "h1", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"text_len"}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawForProp{BQ1{}, "h2", BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BVar{"max_len"}, BTOne{Sp{1n}, BVar{"marker_len"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.clip_plan_len", [], BTMore{Em{}, BCall{"K.plan_clip", [], BTMore{Em{}, BVar{"text_len"}, BTMore{Sp{1n}, BVar{"max_len"}, BTOne{Sp{1n}, BVar{"marker_len"}}}}}, BTOne{Sp{1n}, BVar{"text_len"}}}}, BTOne{Sp{1n}, BVar{"max_len"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_clip_sliced_never_exceeds_max:
  {show_bend(bend_clip_sliced_never_exceeds_max()) == "law clip_sliced_never_exceeds_max:\n  for +text_len: Nat\n  for +max_len: Nat\n  for +marker_len: Nat\n  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}\n  for h2: {Nat.is_le(max_len, marker_len) == False{} : Bool}\n  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}" : String}
def text_bend_clip_sliced_never_exceeds_max():
  {==}

law reads_bend_clip_sliced_never_exceeds_max:
  {is_bend_law(bend_clip_sliced_never_exceeds_max()) == True{} : Bool}
def reads_bend_clip_sliced_never_exceeds_max():
  {==}

law from_rattle_clip_sliced_never_exceeds_max:
  for +ops: Ops
  for proved: says_rt(ops, rt_clip_sliced_never_exceeds_max(), Nil{}, True{})
  says_bend(ops, bend_clip_sliced_never_exceeds_max(), False{})
def from_rattle_clip_sliced_never_exceeds_max(ops, proved):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_clip_sliced_never_exceeds_max:
  for +ops: Ops
  for given: says_bend(ops, bend_clip_sliced_never_exceeds_max(), True{})
  says_rt(ops, rt_clip_sliced_never_exceeds_max(), Nil{}, False{})
def to_rattle_clip_sliced_never_exceeds_max(ops, given):
  match ops:
    case Ops{g0, g1, g2, _}:
      match g0 g1 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_clip_sliced_never_exceeds_max:
  for proved: says_rt(real_ops(), rt_clip_sliced_never_exceeds_max(), Nil{}, True{})
  for +text_len: Nat
  for +max_len: Nat
  for +marker_len: Nat
  for h1: {Nat.is_le(text_len, max_len) == False{} : Bool}
  for h2: {Nat.is_le(max_len, marker_len) == False{} : Bool}
  {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
def real_from_rattle_clip_sliced_never_exceeds_max(proved, text_len, max_len, marker_len, h1, h2):
  from_rattle_clip_sliced_never_exceeds_max(real_ops(), proved, text_len, max_len, marker_len, h1, h2)

law real_to_rattle_clip_sliced_never_exceeds_max:
  for given: @+text_len: Nat -> @+max_len: Nat -> @+marker_len: Nat -> @h1: {Nat.is_le(text_len, max_len) == False{} : Bool} -> @h2: {Nat.is_le(max_len, marker_len) == False{} : Bool} -> {Nat.is_le(K.clip_plan_len(K.plan_clip(text_len, max_len, marker_len), text_len), max_len) == True{} : Bool}
  says_rt(real_ops(), rt_clip_sliced_never_exceeds_max(), Nil{}, False{})
def real_to_rattle_clip_sliced_never_exceeds_max(given):
  to_rattle_clip_sliced_never_exceeds_max(real_ops(), text_len => max_len => marker_len => h1 => h2 => given(text_len, max_len, marker_len, h1, h2))

# --- hidden_not_discoverable ---
def rt_hidden_not_discoverable() -> RtLaw:
  RtLaw{"hidden_not_discoverable", None{}, LClaim{CEq{Ap{Nm{"is_bridge_discoverable"}, Nm{"ExpHidden"}}, Nm{"false"}}}}

law text_rt_hidden_not_discoverable:
  {show_rt(rt_hidden_not_discoverable()) == law_text(laws_in(laws_rt()), "hidden_not_discoverable") : String}
def text_rt_hidden_not_discoverable():
  {==}

law reads_rt_hidden_not_discoverable:
  {is_rt_law(rt_hidden_not_discoverable()) == True{} : Bool}
def reads_rt_hidden_not_discoverable():
  {==}

def bend_hidden_not_discoverable() -> BendLaw:
  BendLaw{"hidden_not_discoverable", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.is_bridge_discoverable", [], BTOne{Em{}, BCon{"K.ExpHidden", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_hidden_not_discoverable:
  {show_bend(bend_hidden_not_discoverable()) == "law hidden_not_discoverable:\n  {K.is_bridge_discoverable(K.ExpHidden{}) == False{} : Bool}" : String}
def text_bend_hidden_not_discoverable():
  {==}

law reads_bend_hidden_not_discoverable:
  {is_bend_law(bend_hidden_not_discoverable()) == True{} : Bool}
def reads_bend_hidden_not_discoverable():
  {==}

law from_rattle_hidden_not_discoverable:
  for +ops: Ops
  for proved: says_rt(ops, rt_hidden_not_discoverable(), Nil{}, True{})
  says_bend(ops, bend_hidden_not_discoverable(), False{})
def from_rattle_hidden_not_discoverable(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_hidden_not_discoverable:
  for +ops: Ops
  for given: says_bend(ops, bend_hidden_not_discoverable(), True{})
  says_rt(ops, rt_hidden_not_discoverable(), Nil{}, False{})
def to_rattle_hidden_not_discoverable(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_hidden_not_discoverable:
  for proved: says_rt(real_ops(), rt_hidden_not_discoverable(), Nil{}, True{})
  {K.is_bridge_discoverable(K.ExpHidden{}) == False{} : Bool}
def real_from_rattle_hidden_not_discoverable(proved):
  from_rattle_hidden_not_discoverable(real_ops(), proved)

law real_to_rattle_hidden_not_discoverable:
  for given: {K.is_bridge_discoverable(K.ExpHidden{}) == False{} : Bool}
  says_rt(real_ops(), rt_hidden_not_discoverable(), Nil{}, False{})
def real_to_rattle_hidden_not_discoverable(given):
  to_rattle_hidden_not_discoverable(real_ops(), given)

# --- siblings_never_exceed_cap ---
def rt_siblings_never_exceed_cap() -> RtLaw:
  RtLaw{"siblings_never_exceed_cap", None{}, LFor{["count", "cap"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Nm{"cap_siblings"}, Nm{"count"}}, Nm{"cap"}}}}, Nm{"cap"}}, Nm{"true"}}}}}

law text_rt_siblings_never_exceed_cap:
  {show_rt(rt_siblings_never_exceed_cap()) == law_text(laws_in(laws_rt()), "siblings_never_exceed_cap") : String}
def text_rt_siblings_never_exceed_cap():
  {==}

law reads_rt_siblings_never_exceed_cap:
  {is_rt_law(rt_siblings_never_exceed_cap()) == True{} : Bool}
def reads_rt_siblings_never_exceed_cap():
  {==}

def bend_siblings_never_exceed_cap() -> BendLaw:
  BendLaw{"siblings_never_exceed_cap", BLawForVal{BQ1{}, "count", "Nat", BLawForVal{BQ2{}, "cap", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.cap_siblings", [], BTMore{Em{}, BVar{"count"}, BTOne{Sp{1n}, BVar{"cap"}}}}, BTOne{Sp{1n}, BVar{"cap"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_siblings_never_exceed_cap:
  {show_bend(bend_siblings_never_exceed_cap()) == "law siblings_never_exceed_cap:\n  for count: Nat\n  for +cap: Nat\n  {Nat.is_le(K.cap_siblings(count, cap), cap) == True{} : Bool}" : String}
def text_bend_siblings_never_exceed_cap():
  {==}

law reads_bend_siblings_never_exceed_cap:
  {is_bend_law(bend_siblings_never_exceed_cap()) == True{} : Bool}
def reads_bend_siblings_never_exceed_cap():
  {==}

law from_rattle_siblings_never_exceed_cap:
  for +ops: Ops
  for proved: says_rt(ops, rt_siblings_never_exceed_cap(), Nil{}, True{})
  says_bend(ops, bend_siblings_never_exceed_cap(), False{})
def from_rattle_siblings_never_exceed_cap(ops, proved):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_siblings_never_exceed_cap:
  for +ops: Ops
  for given: says_bend(ops, bend_siblings_never_exceed_cap(), True{})
  says_rt(ops, rt_siblings_never_exceed_cap(), Nil{}, False{})
def to_rattle_siblings_never_exceed_cap(ops, given):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_siblings_never_exceed_cap:
  for proved: says_rt(real_ops(), rt_siblings_never_exceed_cap(), Nil{}, True{})
  for count: Nat
  for +cap: Nat
  {Nat.is_le(K.cap_siblings(count, cap), cap) == True{} : Bool}
def real_from_rattle_siblings_never_exceed_cap(proved, count, cap):
  from_rattle_siblings_never_exceed_cap(real_ops(), proved, count, cap)

law real_to_rattle_siblings_never_exceed_cap:
  for given: @count: Nat -> @+cap: Nat -> {Nat.is_le(K.cap_siblings(count, cap), cap) == True{} : Bool}
  says_rt(real_ops(), rt_siblings_never_exceed_cap(), Nil{}, False{})
def real_to_rattle_siblings_never_exceed_cap(given):
  to_rattle_siblings_never_exceed_cap(real_ops(), count => cap => given(count, cap))

