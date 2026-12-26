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
type Ty is Data:
  Big{}
  Num{}
  Boo{}
  T_Tier{}
  T_OptTier{}
  T_TierMask{}
  T_FamilyPolicy{}
  T_EffortReq{}
  T_ReconfigPlan{}
  T_CtrlState{}
  T_ReadbackVerdict{}
  T_DriftOutcome{}
  T_ControlLane{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_Tier{}: K.Tier
    case T_OptTier{}: K.OptTier
    case T_TierMask{}: K.TierMask
    case T_FamilyPolicy{}: K.FamilyPolicy
    case T_EffortReq{}: K.EffortReq
    case T_ReconfigPlan{}: K.ReconfigPlan
    case T_CtrlState{}: K.CtrlState
    case T_ReadbackVerdict{}: K.ReadbackVerdict
    case T_DriftOutcome{}: K.DriftOutcome
    case T_ControlLane{}: K.ControlLane

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_Tier{}: K.Tier
    case T_OptTier{}: K.OptTier
    case T_TierMask{}: K.TierMask
    case T_FamilyPolicy{}: K.FamilyPolicy
    case T_EffortReq{}: K.EffortReq
    case T_ReconfigPlan{}: K.ReconfigPlan
    case T_CtrlState{}: K.CtrlState
    case T_ReadbackVerdict{}: K.ReadbackVerdict
    case T_DriftOutcome{}: K.DriftOutcome
    case T_ControlLane{}: K.ControlLane

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_Tier{}: "Tier"
    case T_OptTier{}: "OptTier"
    case T_TierMask{}: "TierMask"
    case T_FamilyPolicy{}: "FamilyPolicy"
    case T_EffortReq{}: "EffortReq"
    case T_ReconfigPlan{}: "ReconfigPlan"
    case T_CtrlState{}: "CtrlState"
    case T_ReadbackVerdict{}: "ReadbackVerdict"
    case T_DriftOutcome{}: "DriftOutcome"
    case T_ControlLane{}: "ControlLane"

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

def fits_opt_tier_to_nat_fits(+a0: K.OptTier) -> Bool:
  match a0:
    case K.NoTier{}:
      True{}
    case K.SomeTier{+b2r_local0}:
      B.fits_u64(Nat.add(K.tier_to_nat(b2r_local0), 1n))

def fits_opt_tier_eq_fits(+a0: K.OptTier, +a1: K.OptTier) -> Bool:
  match a0 a1:
    case +a +b:
      Bool.and(fits_opt_tier_to_nat_fits(a), fits_opt_tier_to_nat_fits(b))

def fits_tier_mask_count_fits(+a0: K.TierMask) -> Bool:
  match a0:
    case K.MkTierMask{+b2r_local5, +b2r_local6, +b2r_local7, +b2r_local8}:
      Bool.and(B.fits_u64(Nat.add(K.bool_to_nat(b2r_local5), K.bool_to_nat(b2r_local6))), Bool.and(B.fits_u64(Nat.add(K.bool_to_nat(b2r_local7), K.bool_to_nat(b2r_local8))), B.fits_u64(Nat.add(Nat.add(K.bool_to_nat(b2r_local5), K.bool_to_nat(b2r_local6)), Nat.add(K.bool_to_nat(b2r_local7), K.bool_to_nat(b2r_local8))))))

def fits_check_want_fits(+a0: K.OptTier, +a1: Bool, +a2: Nat, +a3: Bool, +a4: K.OptTier) -> Bool:
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +model_ok +target_model +has_thought +thought:
      True{}
    case K.SomeTier{+b2r_local11} +model_ok +target_model +has_thought +thought:
      fits_opt_tier_eq_fits(thought, K.SomeTier{b2r_local11})

def fits_check_model_then_thought_fits(+a0: K.CtrlState, +a1: Nat, +a2: K.OptTier) -> Bool:
  match a0 a1 a2:
    case K.MkCtrlState{+b2r_local13, +b2r_local14, +b2r_local15, +b2r_local16, +b2r_local17} +target_model +want:
      fits_check_want_fits(want, Bool.and(b2r_local13, Nat.is_eq(b2r_local14, target_model)), target_model, b2r_local15, b2r_local16)

def fits_plan_reconfig_pref_fits(+a0: K.OptTier, +a1: K.CtrlState, +a2: Nat, +a3: K.TierMask, +a4: Bool) -> Bool:
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +st +target_model +mask +supports_thought:
      fits_check_model_then_thought_fits(st, target_model, K.NoTier{})
    case K.SomeTier{+b2r_local19} +st +target_model +mask +supports_thought:
      Bool.pick(Bool, Bool.and(supports_thought, K.tier_mask_has(mask, b2r_local19)), fits_check_model_then_thought_fits(st, target_model, K.SomeTier{b2r_local19}), True{})

def fits_plan_reconfig_fits(+a0: K.CtrlState, +a1: Nat, +a2: K.EffortReq, +a3: K.TierMask, +a4: Bool) -> Bool:
  match a0 a1 a2 a3 a4:
    case +st +target_model +req +mask +supports_thought:
      fits_plan_reconfig_pref_fits(K.preferred_tier(req), st, target_model, mask, supports_thought)

def fits_check_update_body_fits(+a0: Bool, +a1: Nat, +a2: Bool, +a3: K.OptTier, +a4: Nat, +a5: Bool, +a6: Bool, +a7: Nat, +a8: Bool, +a9: K.OptTier) -> Bool:
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9:
    case +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      Bool.pick(Bool, has_thought, fits_opt_tier_eq_fits(reported_thought, thought), True{})

def fits_check_lane_update_fits(+a0: K.ControlLane, +a1: Bool, +a2: Nat, +a3: Bool, +a4: K.OptTier, +a5: Nat, +a6: Bool, +a7: Bool, +a8: Nat, +a9: Bool, +a10: K.OptTier) -> Bool:
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10:
    case K.CtrlProvider{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      fits_check_update_body_fits(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)
    case K.CtrlSubscription{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      fits_check_update_body_fits(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)

def fits_check_turn_config_update_fits(+a0: K.ControlLane, +a1: K.CtrlState, +a2: Nat, +a3: Bool, +a4: Bool, +a5: Nat, +a6: Bool, +a7: K.OptTier) -> Bool:
  match a0 a1 a2 a3 a4 a5 a6 a7:
    case +lane K.MkCtrlState{+b2r_local41, +b2r_local42, +b2r_local43, +b2r_local44, +b2r_local45} +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      Bool.pick(Bool, Nat.is_lt(update_seq, b2r_local45), True{}, fits_check_lane_update_fits(lane, b2r_local41, b2r_local42, b2r_local43, b2r_local44, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought))

def fits_rb_thought_cleared_fits(+a0: K.ReadbackVerdict) -> Bool:
  match a0:
    case K.RbOk{K.MkCtrlState{+b2r_local144, +b2r_local145, +b2r_local146, +b2r_local147, +b2r_local148}}:
      fits_opt_tier_eq_fits(b2r_local147, K.NoTier{})
    case K.RbRejectModel{}:
      True{}
    case K.RbRejectThought{}:
      True{}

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

def c_TierLow(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_Tier{}, K.TierLow{}}
    case _: Bad{}

def c_TierMed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_Tier{}, K.TierMed{}}
    case _: Bad{}

def c_TierHigh(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_Tier{}, K.TierHigh{}}
    case _: Bad{}

def c_TierXHigh(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_Tier{}, K.TierXHigh{}}
    case _: Bad{}

def c_NoTier(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_OptTier{}, K.NoTier{}}
    case _: Bad{}

def c_SomeTier(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_Tier{}, +a0}, Nil{}}: Ok{T_OptTier{}, K.SomeTier{a0}}
    case _: Bad{}

def c_MkTierMask(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_TierMask{}, K.MkTierMask{a0, a1, a2, a3}}
    case _: Bad{}

def c_EmitNothing(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_FamilyPolicy{}, K.EmitNothing{}}
    case _: Bad{}

def c_EmitBareOnly(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_FamilyPolicy{}, K.EmitBareOnly{}}
    case _: Bad{}

def c_EmitTiersNoBare(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_FamilyPolicy{}, K.EmitTiersNoBare{}}
    case _: Bad{}

def c_EffNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffNone{}}
    case _: Bad{}

def c_EffOff(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffOff{}}
    case _: Bad{}

def c_EffMinimal(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffMinimal{}}
    case _: Bad{}

def c_EffLow(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffLow{}}
    case _: Bad{}

def c_EffMed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffMed{}}
    case _: Bad{}

def c_EffHigh(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffHigh{}}
    case _: Bad{}

def c_EffXHigh(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffXHigh{}}
    case _: Bad{}

def c_EffUnknown(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EffortReq{}, K.EffUnknown{}}
    case _: Bad{}

def c_CtrlReady(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ReconfigPlan{}, K.CtrlReady{}}
    case _: Bad{}

def c_NeedSetModel(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{T_ReconfigPlan{}, K.NeedSetModel{a0}}
    case _: Bad{}

def c_NeedSetThought(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_Tier{}, +a0}, Nil{}}: Ok{T_ReconfigPlan{}, K.NeedSetThought{a0}}
    case _: Bad{}

def c_RejectUnsupportedThought(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_Tier{}, +a0}, Nil{}}: Ok{T_ReconfigPlan{}, K.RejectUnsupportedThought{a0}}
    case _: Bad{}

def c_MkCtrlState(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{T_OptTier{}, +a3}, Con{Ok{Num{}, +a4}, Nil{}}}}}}: Ok{T_CtrlState{}, K.MkCtrlState{a0, a1, a2, a3, a4}}
    case _: Bad{}

def c_RbOk(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Nil{}}: Ok{T_ReadbackVerdict{}, K.RbOk{a0}}
    case _: Bad{}

def c_RbRejectModel(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ReadbackVerdict{}, K.RbRejectModel{}}
    case _: Bad{}

def c_RbRejectThought(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ReadbackVerdict{}, K.RbRejectThought{}}
    case _: Bad{}

def c_DriftOk(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Nil{}}: Ok{T_DriftOutcome{}, K.DriftOk{a0}}
    case _: Bad{}

def c_DriftDetected(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DriftOutcome{}, K.DriftDetected{}}
    case _: Bad{}

def c_StaleInvalidate(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DriftOutcome{}, K.StaleInvalidate{}}
    case _: Bad{}

def c_CtrlProvider(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ControlLane{}, K.CtrlProvider{}}
    case _: Bad{}

def c_CtrlSubscription(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ControlLane{}, K.CtrlSubscription{}}
    case _: Bad{}

def g_opt_tier_to_nat_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Nil{}}: Ok{Boo{}, fits_opt_tier_to_nat_fits(a0)}
    case _: Bad{}

def g_opt_tier_eq_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{T_OptTier{}, +a1}, Nil{}}}: Ok{Boo{}, fits_opt_tier_eq_fits(a0, a1)}
    case _: Bad{}

def g_tier_mask_count_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TierMask{}, +a0}, Nil{}}: Ok{Boo{}, fits_tier_mask_count_fits(a0)}
    case _: Bad{}

def g_check_want_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_OptTier{}, +a4}, Nil{}}}}}}: Ok{Boo{}, fits_check_want_fits(a0, a1, a2, a3, a4)}
    case _: Bad{}

def g_check_model_then_thought_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_OptTier{}, +a2}, Nil{}}}}: Ok{Boo{}, fits_check_model_then_thought_fits(a0, a1, a2)}
    case _: Bad{}

def g_plan_reconfig_pref_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{T_CtrlState{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{T_TierMask{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{Boo{}, fits_plan_reconfig_pref_fits(a0, a1, a2, a3, a4)}
    case _: Bad{}

def g_plan_reconfig_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_EffortReq{}, +a2}, Con{Ok{T_TierMask{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{Boo{}, fits_plan_reconfig_fits(a0, a1, a2, a3, a4)}
    case _: Bad{}

def g_check_update_body_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{T_OptTier{}, +a3}, Con{Ok{Num{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Num{}, +a7}, Con{Ok{Boo{}, +a8}, Con{Ok{T_OptTier{}, +a9}, Nil{}}}}}}}}}}}: Ok{Boo{}, fits_check_update_body_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)}
    case _: Bad{}

def g_check_lane_update_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ControlLane{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_OptTier{}, +a4}, Con{Ok{Num{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Con{Ok{Num{}, +a8}, Con{Ok{Boo{}, +a9}, Con{Ok{T_OptTier{}, +a10}, Nil{}}}}}}}}}}}}: Ok{Boo{}, fits_check_lane_update_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)}
    case _: Bad{}

def g_check_turn_config_update_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ControlLane{}, +a0}, Con{Ok{T_CtrlState{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Num{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{T_OptTier{}, +a7}, Nil{}}}}}}}}}: Ok{Boo{}, fits_check_turn_config_update_fits(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _: Bad{}

def g_rb_thought_cleared_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ReadbackVerdict{}, +a0}, Nil{}}: Ok{Boo{}, fits_rb_thought_cleared_fits(a0)}
    case _: Bad{}

def f_tier_to_nat(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_Tier{}, +a0}, Nil{}}: Ok{Num{}, K.tier_to_nat(a0)}
    case _: Bad{}

def f_tier_eq(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_Tier{}, +a0}, Con{Ok{T_Tier{}, +a1}, Nil{}}}: Ok{Boo{}, K.tier_eq(a0, a1)}
    case _: Bad{}

def f_opt_tier_to_nat(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Nil{}}: Ok{Num{}, K.opt_tier_to_nat(a0)}
    case _: Bad{}

def f_opt_tier_eq(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{T_OptTier{}, +a1}, Nil{}}}: Ok{Boo{}, K.opt_tier_eq(a0, a1)}
    case _: Bad{}

def f_bool_to_nat(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Nil{}}: Ok{Num{}, K.bool_to_nat(a0)}
    case _: Bad{}

def f_tier_mask_has(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TierMask{}, +a0}, Con{Ok{T_Tier{}, +a1}, Nil{}}}: Ok{Boo{}, K.tier_mask_has(a0, a1)}
    case _: Bad{}

def f_tier_mask_count(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TierMask{}, +a0}, Nil{}}: Ok{Num{}, K.tier_mask_count(a0)}
    case _: Bad{}

def f_family_emit_policy(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{T_FamilyPolicy{}, K.family_emit_policy(a0)}
    case _: Bad{}

def f_preferred_tier(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_EffortReq{}, +a0}, Nil{}}: Ok{T_OptTier{}, K.preferred_tier(a0)}
    case _: Bad{}

def f_pick_first_tier(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TierMask{}, +a0}, Con{Ok{T_Tier{}, +a1}, Con{Ok{T_Tier{}, +a2}, Con{Ok{T_Tier{}, +a3}, Con{Ok{T_Tier{}, +a4}, Nil{}}}}}}: Ok{T_OptTier{}, K.pick_first_tier(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_clamp_tier(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TierMask{}, +a0}, Con{Ok{T_Tier{}, +a1}, Nil{}}}: Ok{T_OptTier{}, K.clamp_tier(a0, a1)}
    case _: Bad{}

def f_check_want(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_OptTier{}, +a4}, Nil{}}}}}}: Ok{T_ReconfigPlan{}, K.check_want(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_check_model_then_thought(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_OptTier{}, +a2}, Nil{}}}}: Ok{T_ReconfigPlan{}, K.check_model_then_thought(a0, a1, a2)}
    case _: Bad{}

def f_plan_reconfig_pref(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptTier{}, +a0}, Con{Ok{T_CtrlState{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{T_TierMask{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{T_ReconfigPlan{}, K.plan_reconfig_pref(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_plan_reconfig(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_EffortReq{}, +a2}, Con{Ok{T_TierMask{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{T_ReconfigPlan{}, K.plan_reconfig(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_verify_model_readback(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Num{}, +a3}, Con{Ok{Num{}, +a4}, Nil{}}}}}}: Ok{T_ReadbackVerdict{}, K.verify_model_readback(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_verify_thought_readback(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_Tier{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Num{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{T_Tier{}, +a6}, Con{Ok{Num{}, +a7}, Nil{}}}}}}}}}: Ok{T_ReadbackVerdict{}, K.verify_thought_readback(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _: Bad{}

def f_expected_parked_thought(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Nil{}}: Ok{T_OptTier{}, K.expected_parked_thought(a0)}
    case _: Bad{}

def f_check_update_body(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{T_OptTier{}, +a3}, Con{Ok{Num{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Num{}, +a7}, Con{Ok{Boo{}, +a8}, Con{Ok{T_OptTier{}, +a9}, Nil{}}}}}}}}}}}: Ok{T_DriftOutcome{}, K.check_update_body(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)}
    case _: Bad{}

def f_check_lane_update(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ControlLane{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_OptTier{}, +a4}, Con{Ok{Num{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Con{Ok{Num{}, +a8}, Con{Ok{Boo{}, +a9}, Con{Ok{T_OptTier{}, +a10}, Nil{}}}}}}}}}}}}: Ok{T_DriftOutcome{}, K.check_lane_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)}
    case _: Bad{}

def f_check_turn_config_update(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ControlLane{}, +a0}, Con{Ok{T_CtrlState{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Num{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{T_OptTier{}, +a7}, Nil{}}}}}}}}}: Ok{T_DriftOutcome{}, K.check_turn_config_update(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _: Bad{}

def f_invalidate_controls(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CtrlState{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_CtrlState{}, K.invalidate_controls(a0, a1)}
    case _: Bad{}

def f_provider_cost_is_unknown(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ControlLane{}, +a0}, Nil{}}: Ok{Boo{}, K.provider_cost_is_unknown(a0)}
    case _: Bad{}

def f_rb_thought_cleared(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ReadbackVerdict{}, +a0}, Nil{}}: Ok{Boo{}, L.rb_thought_cleared(a0)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_Tier{}, x}, Con{Ok{T_Tier{}, y}, Nil{}}}}: Ok{T_Tier{}, Bool.pick(K.Tier, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_OptTier{}, x}, Con{Ok{T_OptTier{}, y}, Nil{}}}}: Ok{T_OptTier{}, Bool.pick(K.OptTier, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_TierMask{}, x}, Con{Ok{T_TierMask{}, y}, Nil{}}}}: Ok{T_TierMask{}, Bool.pick(K.TierMask, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_FamilyPolicy{}, x}, Con{Ok{T_FamilyPolicy{}, y}, Nil{}}}}: Ok{T_FamilyPolicy{}, Bool.pick(K.FamilyPolicy, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_EffortReq{}, x}, Con{Ok{T_EffortReq{}, y}, Nil{}}}}: Ok{T_EffortReq{}, Bool.pick(K.EffortReq, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ReconfigPlan{}, x}, Con{Ok{T_ReconfigPlan{}, y}, Nil{}}}}: Ok{T_ReconfigPlan{}, Bool.pick(K.ReconfigPlan, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CtrlState{}, x}, Con{Ok{T_CtrlState{}, y}, Nil{}}}}: Ok{T_CtrlState{}, Bool.pick(K.CtrlState, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ReadbackVerdict{}, x}, Con{Ok{T_ReadbackVerdict{}, y}, Nil{}}}}: Ok{T_ReadbackVerdict{}, Bool.pick(K.ReadbackVerdict, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_DriftOutcome{}, x}, Con{Ok{T_DriftOutcome{}, y}, Nil{}}}}: Ok{T_DriftOutcome{}, Bool.pick(K.DriftOutcome, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ControlLane{}, x}, Con{Ok{T_ControlLane{}, y}, Nil{}}}}: Ok{T_ControlLane{}, Bool.pick(K.ControlLane, c, x, y)}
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
  lazy_val(String.eq(s, "trlReady"), _ => c_CtrlReady(xs), _ => lazy_val(String.eq(s, "trlProvider"), _ => c_CtrlProvider(xs), _ => lazy_val(String.eq(s, "trlSubscription"), _ => c_CtrlSubscription(xs), _ => Bad{})))

def name_t_n_3(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "riftOk"), _ => c_DriftOk(xs), _ => lazy_val(String.eq(s, "riftDetected"), _ => c_DriftDetected(xs), _ => Bad{}))

def name_t_n_10(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "inimal"), _ => c_EffMinimal(xs), _ => lazy_val(String.eq(s, "ed"), _ => c_EffMed(xs), _ => Bad{}))

def name_t_go_9(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 76), _ => lazy_val(U32.is_eq(c, 72), _ => lazy_val(String.eq(r, "igh"), _ => c_EffHigh(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 76), _ => lazy_val(String.eq(r, "ow"), _ => c_EffLow(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_10(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_EffNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ff"), _ => c_EffOff(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 88), _ => lazy_val(U32.is_eq(c, 85), _ => lazy_val(String.eq(r, "nknown"), _ => c_EffUnknown(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 88), _ => lazy_val(String.eq(r, "High"), _ => c_EffXHigh(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_8(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_9(xs, c, r)

def name_t_go_7(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 102), _ => name_t_n_8(xs, r), _ => Bad{})

def name_t_n_6(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_7(xs, c, r)

def name_t_n_11(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "itNothing"), _ => c_EmitNothing(xs), _ => lazy_val(String.eq(s, "itBareOnly"), _ => c_EmitBareOnly(xs), _ => lazy_val(String.eq(s, "itTiersNoBare"), _ => c_EmitTiersNoBare(xs), _ => Bad{})))

def name_t_go_5(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_6(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_11(xs, r), _ => Bad{}))

def name_t_n_4(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_5(xs, c, r)

def name_t_n_12(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "kTierMask"), _ => c_MkTierMask(xs), _ => lazy_val(String.eq(s, "kCtrlState"), _ => c_MkCtrlState(xs), _ => Bad{}))

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "oTier"), _ => c_NoTier(xs), _ => lazy_val(String.eq(s, "eedSetModel"), _ => c_NeedSetModel(xs), _ => lazy_val(String.eq(s, "eedSetThought"), _ => c_NeedSetThought(xs), _ => Bad{})))

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "Ok"), _ => c_RbOk(xs), _ => lazy_val(String.eq(s, "RejectModel"), _ => c_RbRejectModel(xs), _ => lazy_val(String.eq(s, "RejectThought"), _ => c_RbRejectThought(xs), _ => Bad{})))

def name_t_go_15(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_16(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "jectUnsupportedThought"), _ => c_RejectUnsupportedThought(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_15(xs, c, r)

def name_t_n_17(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "omeTier"), _ => c_SomeTier(xs), _ => lazy_val(String.eq(s, "taleInvalidate"), _ => c_StaleInvalidate(xs), _ => Bad{}))

def name_t_go_25(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_lt(c, 76), _ => lazy_val(U32.is_eq(c, 72), _ => lazy_val(String.eq(r, "igh"), _ => c_TierHigh(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 76), _ => lazy_val(String.eq(r, "ow"), _ => c_TierLow(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 88), _ => lazy_val(U32.is_eq(c, 77), _ => lazy_val(String.eq(r, "ed"), _ => c_TierMed(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 88), _ => lazy_val(String.eq(r, "High"), _ => c_TierXHigh(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_25(xs, c, r)

def name_t_go_23(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_24(xs, r), _ => Bad{})

def name_t_n_22(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_23(xs, c, r)

def name_t_go_21(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_22(xs, r), _ => Bad{})

def name_t_n_20(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_21(xs, c, r)

def name_t_go_19(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_20(xs, r), _ => Bad{})

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_n_28(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "t_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "t_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "t_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_go_27(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_28(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "ol_to_nat"), _ => f_bool_to_nat(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_27(xs, c, r)

def name_t_n_41(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ane_update_fits"), _ => g_check_lane_update_fits(xs), _ => lazy_val(String.eq(s, "ane_update"), _ => f_check_lane_update(xs), _ => Bad{}))

def name_t_n_42(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "odel_then_thought_fits"), _ => g_check_model_then_thought_fits(xs), _ => lazy_val(String.eq(s, "odel_then_thought"), _ => f_check_model_then_thought(xs), _ => Bad{}))

def name_t_n_43(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "urn_config_update_fits"), _ => g_check_turn_config_update_fits(xs), _ => lazy_val(String.eq(s, "urn_config_update"), _ => f_check_turn_config_update(xs), _ => Bad{}))

def name_t_n_44(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "pdate_body_fits"), _ => g_check_update_body_fits(xs), _ => lazy_val(String.eq(s, "pdate_body"), _ => f_check_update_body(xs), _ => Bad{}))

def name_t_n_45(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ant_fits"), _ => g_check_want_fits(xs), _ => lazy_val(String.eq(s, "ant"), _ => f_check_want(xs), _ => Bad{}))

def name_t_go_40(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_41(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_42(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 117), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_43(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 119), _ => lazy_val(U32.is_eq(c, 117), _ => name_t_n_44(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 119), _ => name_t_n_45(xs, r), _ => Bad{}))))

def name_t_n_39(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_40(xs, c, r)

def name_t_go_38(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_39(xs, r), _ => Bad{})

def name_t_n_37(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_38(xs, c, r)

def name_t_go_36(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 107), _ => name_t_n_37(xs, r), _ => Bad{})

def name_t_n_35(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_36(xs, c, r)

def name_t_go_34(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_35(xs, r), _ => Bad{})

def name_t_n_33(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_34(xs, c, r)

def name_t_go_32(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_33(xs, r), _ => Bad{})

def name_t_n_31(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_32(xs, c, r)

def name_t_go_30(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 104), _ => name_t_n_31(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 108), _ => lazy_val(String.eq(r, "amp_tier"), _ => f_clamp_tier(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "nd"), _ => p_cond(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_29(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_30(xs, c, r)

def name_t_n_46(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "xpected_parked_thought"), _ => f_expected_parked_thought(xs), _ => lazy_val(String.eq(s, "qb"), _ => p_eqb(xs), _ => Bad{}))

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "alse"), _ => c_false(xs), _ => lazy_val(String.eq(s, "amily_emit_policy"), _ => f_family_emit_policy(xs), _ => Bad{}))

def name_t_n_48(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{}))

def name_t_n_49(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{}))

def name_t_n_68(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "q_fits"), _ => g_opt_tier_eq_fits(xs), _ => lazy_val(String.eq(s, "q"), _ => f_opt_tier_eq(xs), _ => Bad{}))

def name_t_n_69(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "o_nat_fits"), _ => g_opt_tier_to_nat_fits(xs), _ => lazy_val(String.eq(s, "o_nat"), _ => f_opt_tier_to_nat(xs), _ => Bad{}))

def name_t_go_67(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_68(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_69(xs, r), _ => Bad{}))

def name_t_n_66(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_67(xs, c, r)

def name_t_go_65(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_66(xs, r), _ => Bad{})

def name_t_n_64(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_65(xs, c, r)

def name_t_go_63(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_64(xs, r), _ => Bad{})

def name_t_n_62(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_63(xs, c, r)

def name_t_go_61(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_62(xs, r), _ => Bad{})

def name_t_n_60(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_61(xs, c, r)

def name_t_go_59(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_60(xs, r), _ => Bad{})

def name_t_n_58(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_59(xs, c, r)

def name_t_go_57(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_58(xs, r), _ => Bad{})

def name_t_n_56(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_57(xs, c, r)

def name_t_go_55(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_56(xs, r), _ => Bad{})

def name_t_n_54(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_55(xs, c, r)

def name_t_go_53(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_54(xs, r), _ => Bad{})

def name_t_n_52(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_53(xs, c, r)

def name_t_go_51(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 112), _ => name_t_n_52(xs, r), _ => Bad{})

def name_t_n_50(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_51(xs, c, r)

def name_t_n_96(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "pref_fits"), _ => g_plan_reconfig_pref_fits(xs), _ => lazy_val(String.eq(s, "fits"), _ => g_plan_reconfig_fits(xs), _ => lazy_val(String.eq(s, "pref"), _ => f_plan_reconfig_pref(xs), _ => Bad{})))

def name_t_go_95(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_96(xs, r), _ => Bad{})

def name_t_n_94(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: f_plan_reconfig(xs)
    case SCon{Chr{c}, r}: name_t_go_95(xs, c, r)

def name_t_go_93(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 103), _ => name_t_n_94(xs, r), _ => Bad{})

def name_t_n_92(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_93(xs, c, r)

def name_t_go_91(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_92(xs, r), _ => Bad{})

def name_t_n_90(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_91(xs, c, r)

def name_t_go_89(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 102), _ => name_t_n_90(xs, r), _ => Bad{})

def name_t_n_88(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_89(xs, c, r)

def name_t_go_87(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_88(xs, r), _ => Bad{})

def name_t_n_86(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_87(xs, c, r)

def name_t_go_85(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_86(xs, r), _ => Bad{})

def name_t_n_84(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_85(xs, c, r)

def name_t_go_83(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_84(xs, r), _ => Bad{})

def name_t_n_82(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_83(xs, c, r)

def name_t_go_81(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_82(xs, r), _ => Bad{})

def name_t_n_80(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_81(xs, c, r)

def name_t_go_79(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_80(xs, r), _ => Bad{})

def name_t_n_78(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_79(xs, c, r)

def name_t_go_77(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_78(xs, r), _ => Bad{})

def name_t_n_76(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_77(xs, c, r)

def name_t_go_75(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_76(xs, r), _ => Bad{})

def name_t_n_74(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_75(xs, c, r)

def name_t_go_73(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_74(xs, r), _ => Bad{})

def name_t_n_72(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_73(xs, c, r)

def name_t_n_97(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eferred_tier"), _ => f_preferred_tier(xs), _ => lazy_val(String.eq(s, "ovider_cost_is_unknown"), _ => f_provider_cost_is_unknown(xs), _ => Bad{}))

def name_t_go_71(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 105), _ => lazy_val(String.eq(r, "ck_first_tier"), _ => f_pick_first_tier(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_72(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_97(xs, r), _ => Bad{})))

def name_t_n_70(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_71(xs, c, r)

def name_t_n_98(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "b_thought_cleared_fits"), _ => g_rb_thought_cleared_fits(xs), _ => lazy_val(String.eq(s, "b_thought_cleared"), _ => f_rb_thought_cleared(xs), _ => Bad{}))

def name_t_n_109(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ask_count_fits"), _ => g_tier_mask_count_fits(xs), _ => lazy_val(String.eq(s, "ask_has"), _ => f_tier_mask_has(xs), _ => lazy_val(String.eq(s, "ask_count"), _ => f_tier_mask_count(xs), _ => Bad{})))

def name_t_go_108(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "q"), _ => f_tier_eq(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_109(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "o_nat"), _ => f_tier_to_nat(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_107(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_108(xs, c, r)

def name_t_go_106(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_107(xs, r), _ => Bad{})

def name_t_n_105(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_106(xs, c, r)

def name_t_go_104(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_105(xs, r), _ => Bad{})

def name_t_n_103(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_104(xs, c, r)

def name_t_go_102(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_103(xs, r), _ => Bad{})

def name_t_n_101(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_102(xs, c, r)

def name_t_go_100(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_101(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => lazy_val(String.eq(r, "ue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_99(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_100(xs, c, r)

def name_t_n_110(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "erify_model_readback"), _ => f_verify_model_readback(xs), _ => lazy_val(String.eq(s, "erify_thought_readback"), _ => f_verify_thought_readback(xs), _ => Bad{}))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_lt(c, 68), _ => lazy_val(U32.is_eq(c, 67), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 68), _ => name_t_n_3(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 69), _ => name_t_n_4(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_12(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 78), _ => name_t_n_13(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_14(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 83), _ => name_t_n_17(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => name_t_n_18(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_26(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 99), _ => name_t_n_29(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_46(xs, r), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_47(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 105), _ => lazy_val(String.eq(r, "nvalidate_controls"), _ => f_invalidate_controls(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_48(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_49(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 110), _ => lazy_val(String.eq(r, "ot"), _ => p_not(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => name_t_n_50(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_70(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_98(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "uc"), _ => c_suc(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 118), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_99(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 118), _ => name_t_n_110(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_Tier{}, K.TierLow{}}: Some{Open{"TierLow", []}}
    case Ok{T_Tier{}, K.TierMed{}}: Some{Open{"TierMed", []}}
    case Ok{T_Tier{}, K.TierHigh{}}: Some{Open{"TierHigh", []}}
    case Ok{T_Tier{}, K.TierXHigh{}}: Some{Open{"TierXHigh", []}}
    case Ok{T_OptTier{}, K.NoTier{}}: Some{Open{"NoTier", []}}
    case Ok{T_OptTier{}, K.SomeTier{a0}}: Some{Open{"SomeTier", [Ok{T_Tier{}, a0}]}}
    case Ok{T_TierMask{}, K.MkTierMask{a0, a1, a2, a3}}: Some{Open{"MkTierMask", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}]}}
    case Ok{T_FamilyPolicy{}, K.EmitNothing{}}: Some{Open{"EmitNothing", []}}
    case Ok{T_FamilyPolicy{}, K.EmitBareOnly{}}: Some{Open{"EmitBareOnly", []}}
    case Ok{T_FamilyPolicy{}, K.EmitTiersNoBare{}}: Some{Open{"EmitTiersNoBare", []}}
    case Ok{T_EffortReq{}, K.EffNone{}}: Some{Open{"EffNone", []}}
    case Ok{T_EffortReq{}, K.EffOff{}}: Some{Open{"EffOff", []}}
    case Ok{T_EffortReq{}, K.EffMinimal{}}: Some{Open{"EffMinimal", []}}
    case Ok{T_EffortReq{}, K.EffLow{}}: Some{Open{"EffLow", []}}
    case Ok{T_EffortReq{}, K.EffMed{}}: Some{Open{"EffMed", []}}
    case Ok{T_EffortReq{}, K.EffHigh{}}: Some{Open{"EffHigh", []}}
    case Ok{T_EffortReq{}, K.EffXHigh{}}: Some{Open{"EffXHigh", []}}
    case Ok{T_EffortReq{}, K.EffUnknown{}}: Some{Open{"EffUnknown", []}}
    case Ok{T_ReconfigPlan{}, K.CtrlReady{}}: Some{Open{"CtrlReady", []}}
    case Ok{T_ReconfigPlan{}, K.NeedSetModel{a0}}: Some{Open{"NeedSetModel", [Ok{Num{}, a0}]}}
    case Ok{T_ReconfigPlan{}, K.NeedSetThought{a0}}: Some{Open{"NeedSetThought", [Ok{T_Tier{}, a0}]}}
    case Ok{T_ReconfigPlan{}, K.RejectUnsupportedThought{a0}}: Some{Open{"RejectUnsupportedThought", [Ok{T_Tier{}, a0}]}}
    case Ok{T_CtrlState{}, K.MkCtrlState{a0, a1, a2, a3, a4}}: Some{Open{"MkCtrlState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}, Ok{T_OptTier{}, a3}, Ok{Num{}, a4}]}}
    case Ok{T_ReadbackVerdict{}, K.RbOk{a0}}: Some{Open{"RbOk", [Ok{T_CtrlState{}, a0}]}}
    case Ok{T_ReadbackVerdict{}, K.RbRejectModel{}}: Some{Open{"RbRejectModel", []}}
    case Ok{T_ReadbackVerdict{}, K.RbRejectThought{}}: Some{Open{"RbRejectThought", []}}
    case Ok{T_DriftOutcome{}, K.DriftOk{a0}}: Some{Open{"DriftOk", [Ok{T_CtrlState{}, a0}]}}
    case Ok{T_DriftOutcome{}, K.DriftDetected{}}: Some{Open{"DriftDetected", []}}
    case Ok{T_DriftOutcome{}, K.StaleInvalidate{}}: Some{Open{"StaleInvalidate", []}}
    case Ok{T_ControlLane{}, K.CtrlProvider{}}: Some{Open{"CtrlProvider", []}}
    case Ok{T_ControlLane{}, K.CtrlSubscription{}}: Some{Open{"CtrlSubscription", []}}
    case _: None{}

def is_constructor_n_2(+s: String) -> Bool:
  lazy_bool(String.eq(s, "trlReady"), _ => True{}, _ => lazy_bool(String.eq(s, "trlProvider"), _ => True{}, _ => lazy_bool(String.eq(s, "trlSubscription"), _ => True{}, _ => False{})))

def is_constructor_n_3(+s: String) -> Bool:
  lazy_bool(String.eq(s, "riftOk"), _ => True{}, _ => lazy_bool(String.eq(s, "riftDetected"), _ => True{}, _ => False{}))

def is_constructor_n_10(+s: String) -> Bool:
  lazy_bool(String.eq(s, "inimal"), _ => True{}, _ => lazy_bool(String.eq(s, "ed"), _ => True{}, _ => False{}))

def is_constructor_go_9(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_lt(c, 76), _ => lazy_bool(U32.is_eq(c, 72), _ => lazy_bool(String.eq(r, "igh"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_eq(c, 76), _ => lazy_bool(String.eq(r, "ow"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_10(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ff"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 88), _ => lazy_bool(U32.is_eq(c, 85), _ => lazy_bool(String.eq(r, "nknown"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 88), _ => lazy_bool(String.eq(r, "High"), _ => True{}, _ => False{}), _ => False{}))))

def is_constructor_n_8(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_9(c, r)

def is_constructor_go_7(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 102), _ => is_constructor_n_8(r), _ => False{})

def is_constructor_n_6(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_7(c, r)

def is_constructor_n_11(+s: String) -> Bool:
  lazy_bool(String.eq(s, "itNothing"), _ => True{}, _ => lazy_bool(String.eq(s, "itBareOnly"), _ => True{}, _ => lazy_bool(String.eq(s, "itTiersNoBare"), _ => True{}, _ => False{})))

def is_constructor_go_5(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 109), _ => lazy_bool(U32.is_eq(c, 102), _ => is_constructor_n_6(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 109), _ => is_constructor_n_11(r), _ => False{}))

def is_constructor_n_4(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_5(c, r)

def is_constructor_n_12(+s: String) -> Bool:
  lazy_bool(String.eq(s, "kTierMask"), _ => True{}, _ => lazy_bool(String.eq(s, "kCtrlState"), _ => True{}, _ => False{}))

def is_constructor_n_13(+s: String) -> Bool:
  lazy_bool(String.eq(s, "oTier"), _ => True{}, _ => lazy_bool(String.eq(s, "eedSetModel"), _ => True{}, _ => lazy_bool(String.eq(s, "eedSetThought"), _ => True{}, _ => False{})))

def is_constructor_n_16(+s: String) -> Bool:
  lazy_bool(String.eq(s, "Ok"), _ => True{}, _ => lazy_bool(String.eq(s, "RejectModel"), _ => True{}, _ => lazy_bool(String.eq(s, "RejectThought"), _ => True{}, _ => False{})))

def is_constructor_go_15(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 101), _ => lazy_bool(U32.is_eq(c, 98), _ => is_constructor_n_16(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 101), _ => lazy_bool(String.eq(r, "jectUnsupportedThought"), _ => True{}, _ => False{}), _ => False{}))

def is_constructor_n_14(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_15(c, r)

def is_constructor_n_17(+s: String) -> Bool:
  lazy_bool(String.eq(s, "omeTier"), _ => True{}, _ => lazy_bool(String.eq(s, "taleInvalidate"), _ => True{}, _ => False{}))

def is_constructor_go_25(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_lt(c, 76), _ => lazy_bool(U32.is_eq(c, 72), _ => lazy_bool(String.eq(r, "igh"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 76), _ => lazy_bool(String.eq(r, "ow"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 88), _ => lazy_bool(U32.is_eq(c, 77), _ => lazy_bool(String.eq(r, "ed"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 88), _ => lazy_bool(String.eq(r, "High"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_24(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_25(c, r)

def is_constructor_go_23(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_24(r), _ => False{})

def is_constructor_n_22(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_23(c, r)

def is_constructor_go_21(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_22(r), _ => False{})

def is_constructor_n_20(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_21(c, r)

def is_constructor_go_19(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_20(r), _ => False{})

def is_constructor_n_18(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_19(c, r)

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_lt(c, 68), _ => lazy_bool(U32.is_eq(c, 67), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 68), _ => is_constructor_n_3(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => is_constructor_n_4(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_12(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 78), _ => is_constructor_n_13(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_14(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 83), _ => is_constructor_n_17(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_eq(c, 84), _ => is_constructor_n_18(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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




law back_tier_to_nat_1:
  {K.tier_to_nat(K.TierLow{}) == 0n : Nat}
def back_tier_to_nat_1():
  {==}

law back_tier_to_nat_2:
  {K.tier_to_nat(K.TierMed{}) == 1n : Nat}
def back_tier_to_nat_2():
  {==}

law back_tier_to_nat_3:
  {K.tier_to_nat(K.TierHigh{}) == 2n : Nat}
def back_tier_to_nat_3():
  {==}

law back_tier_to_nat_4:
  {K.tier_to_nat(K.TierXHigh{}) == 3n : Nat}
def back_tier_to_nat_4():
  {==}

law back_tier_eq_1:
  for a: K.Tier
  for b: K.Tier
  {K.tier_eq(a, b) == Nat.is_eq(K.tier_to_nat(a), K.tier_to_nat(b)) : Bool}
def back_tier_eq_1(a, b):
  {==}

law back_opt_tier_to_nat_1:
  {K.opt_tier_to_nat(K.NoTier{}) == 0n : Nat}
def back_opt_tier_to_nat_1():
  {==}

law back_opt_tier_to_nat_2:
  for v0: K.Tier
  {K.opt_tier_to_nat(K.SomeTier{v0}) == (1n+K.tier_to_nat(v0)) : Nat}
def back_opt_tier_to_nat_2(v0):
  {==}

law back_opt_tier_eq_1:
  for a: K.OptTier
  for b: K.OptTier
  {K.opt_tier_eq(a, b) == Nat.is_eq(K.opt_tier_to_nat(a), K.opt_tier_to_nat(b)) : Bool}
def back_opt_tier_eq_1(a, b):
  {==}

law back_bool_to_nat_1:
  {K.bool_to_nat(True{}) == 1n : Nat}
def back_bool_to_nat_1():
  {==}

law back_bool_to_nat_2:
  {K.bool_to_nat(False{}) == 0n : Nat}
def back_bool_to_nat_2():
  {==}

law back_tier_mask_has_1:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  for v3: Bool
  {K.tier_mask_has(K.MkTierMask{v0, v1, v2, v3}, K.TierLow{}) == v0 : Bool}
def back_tier_mask_has_1(v0, v1, v2, v3):
  {==}

law back_tier_mask_has_2:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  for v3: Bool
  {K.tier_mask_has(K.MkTierMask{v0, v1, v2, v3}, K.TierMed{}) == v1 : Bool}
def back_tier_mask_has_2(v0, v1, v2, v3):
  {==}

law back_tier_mask_has_3:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  for v3: Bool
  {K.tier_mask_has(K.MkTierMask{v0, v1, v2, v3}, K.TierHigh{}) == v2 : Bool}
def back_tier_mask_has_3(v0, v1, v2, v3):
  {==}

law back_tier_mask_has_4:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  for v3: Bool
  {K.tier_mask_has(K.MkTierMask{v0, v1, v2, v3}, K.TierXHigh{}) == v3 : Bool}
def back_tier_mask_has_4(v0, v1, v2, v3):
  {==}

law back_tier_mask_count_1:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  for v3: Bool
  {K.tier_mask_count(K.MkTierMask{v0, v1, v2, v3}) == Nat.add(Nat.add(K.bool_to_nat(v0), K.bool_to_nat(v1)), Nat.add(K.bool_to_nat(v2), K.bool_to_nat(v3))) : Nat}
def back_tier_mask_count_1(v0, v1, v2, v3):
  {==}

law back_family_emit_policy_1:
  {K.family_emit_policy(0n) == K.EmitNothing{} : K.FamilyPolicy}
def back_family_emit_policy_1():
  {==}

law back_family_emit_policy_2:
  {K.family_emit_policy((1n+0n)) == K.EmitBareOnly{} : K.FamilyPolicy}
def back_family_emit_policy_2():
  {==}

law back_family_emit_policy_3:
  for v0: Nat
  {K.family_emit_policy((1n+(1n+v0))) == K.EmitTiersNoBare{} : K.FamilyPolicy}
def back_family_emit_policy_3(v0):
  {==}

law back_preferred_tier_1:
  {K.preferred_tier(K.EffNone{}) == K.NoTier{} : K.OptTier}
def back_preferred_tier_1():
  {==}

law back_preferred_tier_2:
  {K.preferred_tier(K.EffOff{}) == K.NoTier{} : K.OptTier}
def back_preferred_tier_2():
  {==}

law back_preferred_tier_3:
  {K.preferred_tier(K.EffMinimal{}) == K.SomeTier{K.TierLow{}} : K.OptTier}
def back_preferred_tier_3():
  {==}

law back_preferred_tier_4:
  {K.preferred_tier(K.EffLow{}) == K.SomeTier{K.TierLow{}} : K.OptTier}
def back_preferred_tier_4():
  {==}

law back_preferred_tier_5:
  {K.preferred_tier(K.EffMed{}) == K.SomeTier{K.TierMed{}} : K.OptTier}
def back_preferred_tier_5():
  {==}

law back_preferred_tier_6:
  {K.preferred_tier(K.EffHigh{}) == K.SomeTier{K.TierHigh{}} : K.OptTier}
def back_preferred_tier_6():
  {==}

law back_preferred_tier_7:
  {K.preferred_tier(K.EffXHigh{}) == K.SomeTier{K.TierXHigh{}} : K.OptTier}
def back_preferred_tier_7():
  {==}

law back_preferred_tier_8:
  {K.preferred_tier(K.EffUnknown{}) == K.NoTier{} : K.OptTier}
def back_preferred_tier_8():
  {==}

law back_pick_first_tier_1:
  for mask: K.TierMask
  for t1: K.Tier
  for t2: K.Tier
  for t3: K.Tier
  for t4: K.Tier
  {K.pick_first_tier(mask, t1, t2, t3, t4) == Bool.pick(K.OptTier, K.tier_mask_has(mask, t1), K.SomeTier{t1}, Bool.pick(K.OptTier, K.tier_mask_has(mask, t2), K.SomeTier{t2}, Bool.pick(K.OptTier, K.tier_mask_has(mask, t3), K.SomeTier{t3}, Bool.pick(K.OptTier, K.tier_mask_has(mask, t4), K.SomeTier{t4}, K.NoTier{})))) : K.OptTier}
def back_pick_first_tier_1(mask, t1, t2, t3, t4):
  {==}

law back_clamp_tier_1:
  for mask: K.TierMask
  {K.clamp_tier(mask, K.TierLow{}) == K.pick_first_tier(mask, K.TierLow{}, K.TierMed{}, K.TierHigh{}, K.TierXHigh{}) : K.OptTier}
def back_clamp_tier_1(mask):
  {==}

law back_clamp_tier_2:
  for mask: K.TierMask
  {K.clamp_tier(mask, K.TierMed{}) == K.pick_first_tier(mask, K.TierMed{}, K.TierLow{}, K.TierHigh{}, K.TierXHigh{}) : K.OptTier}
def back_clamp_tier_2(mask):
  {==}

law back_clamp_tier_3:
  for mask: K.TierMask
  {K.clamp_tier(mask, K.TierHigh{}) == K.pick_first_tier(mask, K.TierHigh{}, K.TierMed{}, K.TierLow{}, K.TierXHigh{}) : K.OptTier}
def back_clamp_tier_3(mask):
  {==}

law back_clamp_tier_4:
  for mask: K.TierMask
  {K.clamp_tier(mask, K.TierXHigh{}) == K.pick_first_tier(mask, K.TierXHigh{}, K.TierHigh{}, K.TierMed{}, K.TierLow{}) : K.OptTier}
def back_clamp_tier_4(mask):
  {==}

law back_check_want_1:
  for model_ok: Bool
  for target_model: Nat
  for has_thought: Bool
  for thought: K.OptTier
  {K.check_want(K.NoTier{}, model_ok, target_model, has_thought, thought) == Bool.pick(K.ReconfigPlan, model_ok, K.CtrlReady{}, K.NeedSetModel{target_model}) : K.ReconfigPlan}
def back_check_want_1(model_ok, target_model, has_thought, thought):
  {==}

law back_check_want_2:
  for v0: K.Tier
  for model_ok: Bool
  for target_model: Nat
  for has_thought: Bool
  for thought: K.OptTier
  {K.check_want(K.SomeTier{v0}, model_ok, target_model, has_thought, thought) == Bool.pick(K.ReconfigPlan, model_ok, Bool.pick(K.ReconfigPlan, Bool.and(has_thought, K.opt_tier_eq(thought, K.SomeTier{v0})), K.CtrlReady{}, K.NeedSetThought{v0}), K.NeedSetModel{target_model}) : K.ReconfigPlan}
def back_check_want_2(v0, model_ok, target_model, has_thought, thought):
  {==}

law back_check_model_then_thought_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  for target_model: Nat
  for want: K.OptTier
  {K.check_model_then_thought(K.MkCtrlState{v0, v1, v2, v3, v4}, target_model, want) == K.check_want(want, Bool.and(v0, Nat.is_eq(v1, target_model)), target_model, v2, v3) : K.ReconfigPlan}
def back_check_model_then_thought_1(v0, v1, v2, v3, v4, target_model, want):
  {==}

law back_plan_reconfig_pref_1:
  for st: K.CtrlState
  for target_model: Nat
  for mask: K.TierMask
  for supports_thought: Bool
  {K.plan_reconfig_pref(K.NoTier{}, st, target_model, mask, supports_thought) == K.check_model_then_thought(st, target_model, K.NoTier{}) : K.ReconfigPlan}
def back_plan_reconfig_pref_1(st, target_model, mask, supports_thought):
  {==}

law back_plan_reconfig_pref_2:
  for v0: K.Tier
  for st: K.CtrlState
  for target_model: Nat
  for mask: K.TierMask
  for supports_thought: Bool
  {K.plan_reconfig_pref(K.SomeTier{v0}, st, target_model, mask, supports_thought) == Bool.pick(K.ReconfigPlan, Bool.and(supports_thought, K.tier_mask_has(mask, v0)), K.check_model_then_thought(st, target_model, K.SomeTier{v0}), K.RejectUnsupportedThought{v0}) : K.ReconfigPlan}
def back_plan_reconfig_pref_2(v0, st, target_model, mask, supports_thought):
  {==}

law back_plan_reconfig_1:
  for st: K.CtrlState
  for target_model: Nat
  for req: K.EffortReq
  for mask: K.TierMask
  for supports_thought: Bool
  {K.plan_reconfig(st, target_model, req, mask, supports_thought) == K.plan_reconfig_pref(K.preferred_tier(req), st, target_model, mask, supports_thought) : K.ReconfigPlan}
def back_plan_reconfig_1(st, target_model, req, mask, supports_thought):
  {==}

law back_verify_model_readback_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  for expected_model: Nat
  for readback_ok: Bool
  for readback_model: Nat
  for new_seq: Nat
  {K.verify_model_readback(K.MkCtrlState{v0, v1, v2, v3, v4}, expected_model, readback_ok, readback_model, new_seq) == Bool.pick(K.ReadbackVerdict, Bool.and(readback_ok, Nat.is_eq(readback_model, expected_model)), K.RbOk{K.MkCtrlState{True{}, expected_model, False{}, K.NoTier{}, new_seq}}, K.RbRejectModel{}) : K.ReadbackVerdict}
def back_verify_model_readback_1(v0, v1, v2, v3, v4, expected_model, readback_ok, readback_model, new_seq):
  {==}

law back_verify_thought_readback_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  for expected_model: Nat
  for expected_tier: K.Tier
  for readback_ok: Bool
  for readback_model: Nat
  for readback_has_thought: Bool
  for readback_tier: K.Tier
  for new_seq: Nat
  {K.verify_thought_readback(K.MkCtrlState{v0, v1, v2, v3, v4}, expected_model, expected_tier, readback_ok, readback_model, readback_has_thought, readback_tier, new_seq) == Bool.pick(K.ReadbackVerdict, Bool.and(readback_ok, Nat.is_eq(readback_model, expected_model)), Bool.pick(K.ReadbackVerdict, Bool.and(readback_has_thought, K.tier_eq(readback_tier, expected_tier)), K.RbOk{K.MkCtrlState{True{}, expected_model, True{}, K.SomeTier{expected_tier}, new_seq}}, K.RbRejectThought{}), K.RbRejectModel{}) : K.ReadbackVerdict}
def back_verify_thought_readback_1(v0, v1, v2, v3, v4, expected_model, expected_tier, readback_ok, readback_model, readback_has_thought, readback_tier, new_seq):
  {==}

law back_expected_parked_thought_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  {K.expected_parked_thought(K.MkCtrlState{v0, v1, v2, v3, v4}) == Bool.pick(K.OptTier, v2, v3, K.NoTier{}) : K.OptTier}
def back_expected_parked_thought_1(v0, v1, v2, v3, v4):
  {==}

law back_check_update_body_1:
  for has_model: Bool
  for model_id: Nat
  for has_thought: Bool
  for thought: K.OptTier
  for update_seq: Nat
  for payload_well_formed: Bool
  for has_model_opt: Bool
  for reported_model: Nat
  for has_thought_opt: Bool
  for reported_thought: K.OptTier
  {K.check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) == Bool.pick(K.DriftOutcome, Bool.and(Bool.and(payload_well_formed, Bool.and(has_model_opt, Bool.and(has_model, Nat.is_eq(reported_model, model_id)))), Bool.pick(Bool, has_thought, Bool.and(has_thought_opt, K.opt_tier_eq(reported_thought, thought)), True{})), K.DriftOk{K.MkCtrlState{True{}, model_id, has_thought, thought, update_seq}}, K.DriftDetected{}) : K.DriftOutcome}
def back_check_update_body_1(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought):
  {==}

law back_check_lane_update_1:
  for has_model: Bool
  for model_id: Nat
  for has_thought: Bool
  for thought: K.OptTier
  for update_seq: Nat
  for payload_well_formed: Bool
  for has_model_opt: Bool
  for reported_model: Nat
  for has_thought_opt: Bool
  for reported_thought: K.OptTier
  {K.check_lane_update(K.CtrlProvider{}, has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) == K.check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) : K.DriftOutcome}
def back_check_lane_update_1(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought):
  {==}

law back_check_lane_update_2:
  for has_model: Bool
  for model_id: Nat
  for has_thought: Bool
  for thought: K.OptTier
  for update_seq: Nat
  for payload_well_formed: Bool
  for has_model_opt: Bool
  for reported_model: Nat
  for has_thought_opt: Bool
  for reported_thought: K.OptTier
  {K.check_lane_update(K.CtrlSubscription{}, has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) == K.check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) : K.DriftOutcome}
def back_check_lane_update_2(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought):
  {==}

law back_check_turn_config_update_1:
  for lane: K.ControlLane
  for v1: Bool
  for v2: Nat
  for v3: Bool
  for v4: K.OptTier
  for v5: Nat
  for update_seq: Nat
  for payload_well_formed: Bool
  for has_model_opt: Bool
  for reported_model: Nat
  for has_thought_opt: Bool
  for reported_thought: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{v1, v2, v3, v4, v5}, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought) == Bool.pick(K.DriftOutcome, Nat.is_lt(update_seq, v5), K.StaleInvalidate{}, K.check_lane_update(lane, v1, v2, v3, v4, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)) : K.DriftOutcome}
def back_check_turn_config_update_1(lane, v1, v2, v3, v4, v5, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought):
  {==}

law back_invalidate_controls_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  for next_seq: Nat
  {K.invalidate_controls(K.MkCtrlState{v0, v1, v2, v3, v4}, next_seq) == K.MkCtrlState{False{}, 0n, False{}, K.NoTier{}, next_seq} : K.CtrlState}
def back_invalidate_controls_1(v0, v1, v2, v3, v4, next_seq):
  {==}

law back_provider_cost_is_unknown_1:
  {K.provider_cost_is_unknown(K.CtrlProvider{}) == True{} : Bool}
def back_provider_cost_is_unknown_1():
  {==}

law back_provider_cost_is_unknown_2:
  {K.provider_cost_is_unknown(K.CtrlSubscription{}) == True{} : Bool}
def back_provider_cost_is_unknown_2():
  {==}

law back_rb_thought_cleared_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  for v3: K.OptTier
  for v4: Nat
  {L.rb_thought_cleared(K.RbOk{K.MkCtrlState{v0, v1, v2, v3, v4}}) == Bool.and(Bool.not(v2), K.opt_tier_eq(v3, K.NoTier{})) : Bool}
def back_rb_thought_cleared_1(v0, v1, v2, v3, v4):
  {==}

law back_rb_thought_cleared_2:
  {L.rb_thought_cleared(K.RbRejectModel{}) == False{} : Bool}
def back_rb_thought_cleared_2():
  {==}

law back_rb_thought_cleared_3:
  {L.rb_thought_cleared(K.RbRejectThought{}) == False{} : Bool}
def back_rb_thought_cleared_3():
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_tier_to_nat() -> List<&2, Eq>:
  [Eq{Ap{Nm{"tier_to_nat"}, Nm{"t"}}, Pa{El{Pa{Nm{"t"}}, Ar{"TierLow", [], Nu{"0"}, Ar{"TierMed", [], Nu{"1"}, Ar{"TierHigh", [], Nu{"2"}, Ar{"TierXHigh", [], Nu{"3"}, No{}}}}}}}}]

def d_tier_eq() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"tier_eq"}, Nm{"a"}}, Nm{"b"}}, Pa{Ap{Ap{Nm{"eqb"}, Pa{Pa{Ap{Nm{"tier_to_nat"}, Pa{Nm{"a"}}}}}}, Pa{Pa{Ap{Nm{"tier_to_nat"}, Pa{Nm{"b"}}}}}}}}]

def d_opt_tier_to_nat() -> List<&2, Eq>:
  [Eq{Ap{Nm{"opt_tier_to_nat"}, Nm{"t"}}, Pa{El{Pa{Nm{"t"}}, Ar{"NoTier", [], Nu{"0"}, Ar{"SomeTier", ["b2r_local0"], Pa{Op{"+", Pa{Pa{Ap{Nm{"tier_to_nat"}, Pa{Nm{"b2r_local0"}}}}}, Pa{Nu{"1"}}}}, No{}}}}}}]

def d_opt_tier_to_nat_fits() -> List<&2, Eq>:
  [Eq{Ap{Nm{"opt_tier_to_nat_fits"}, Nm{"t"}}, Pa{El{Pa{Nm{"t"}}, Ar{"NoTier", [], Nm{"true"}, Ar{"SomeTier", ["b2r_local0"], Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"tier_to_nat"}, Pa{Nm{"b2r_local0"}}}}}, Pa{Nu{"1"}}}}}}, Pa{Nu{"18446744073709551616"}}}}, No{}}}}}}]

def d_opt_tier_eq() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"opt_tier_eq"}, Nm{"a"}}, Nm{"b"}}, Pa{Ap{Ap{Nm{"eqb"}, Pa{Pa{Ap{Nm{"opt_tier_to_nat"}, Pa{Nm{"a"}}}}}}, Pa{Pa{Ap{Nm{"opt_tier_to_nat"}, Pa{Nm{"b"}}}}}}}}]

def d_opt_tier_eq_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"opt_tier_eq_fits"}, Nm{"a"}}, Nm{"b"}}, Pa{Op{"&&", Pa{Pa{Ap{Nm{"opt_tier_to_nat_fits"}, Pa{Nm{"a"}}}}}, Pa{Pa{Ap{Nm{"opt_tier_to_nat_fits"}, Pa{Nm{"b"}}}}}}}}]

def d_bool_to_nat() -> List<&2, Eq>:
  [Eq{Ap{Nm{"bool_to_nat"}, Nm{"b"}}, Pa{El{Pa{Nm{"b"}}, Ar{"true", [], Nu{"1"}, Ar{"false", [], Nu{"0"}, No{}}}}}}]

def d_tier_mask_has() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"tier_mask_has"}, Nm{"mask"}}, Nm{"tier"}}, Pa{El{Pa{Nm{"mask"}}, Ar{"MkTierMask", ["b2r_local1", "b2r_local2", "b2r_local3", "b2r_local4"], Pa{El{Pa{Nm{"tier"}}, Ar{"TierLow", [], Nm{"b2r_local1"}, Ar{"TierMed", [], Nm{"b2r_local2"}, Ar{"TierHigh", [], Nm{"b2r_local3"}, Ar{"TierXHigh", [], Nm{"b2r_local4"}, No{}}}}}}}, No{}}}}}]

def d_tier_mask_count() -> List<&2, Eq>:
  [Eq{Ap{Nm{"tier_mask_count"}, Nm{"mask"}}, Pa{El{Pa{Nm{"mask"}}, Ar{"MkTierMask", ["b2r_local5", "b2r_local6", "b2r_local7", "b2r_local8"], Pa{Op{"+", Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local5"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local6"}}}}}}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local7"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local8"}}}}}}}}}}, No{}}}}}]

def d_tier_mask_count_fits() -> List<&2, Eq>:
  [Eq{Ap{Nm{"tier_mask_count_fits"}, Nm{"mask"}}, Pa{El{Pa{Nm{"mask"}}, Ar{"MkTierMask", ["b2r_local5", "b2r_local6", "b2r_local7", "b2r_local8"], Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local5"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local6"}}}}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Op{"&&", Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local7"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local8"}}}}}}}}}, Pa{Nu{"18446744073709551616"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local5"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local6"}}}}}}}}, Pa{Pa{Op{"+", Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local7"}}}}}, Pa{Pa{Ap{Nm{"bool_to_nat"}, Pa{Nm{"b2r_local8"}}}}}}}}}}}}, Pa{Nu{"18446744073709551616"}}}}}}}}}}, No{}}}}}]

def d_family_emit_policy() -> List<&2, Eq>:
  [Eq{Ap{Nm{"family_emit_policy"}, Nm{"tier_count"}}, Pa{El{Pa{Nm{"tier_count"}}, Ar{"zero", [], Nm{"EmitNothing"}, Ar{"suc", ["b2r_local9"], Pa{El{Pa{Nm{"b2r_local9"}}, Ar{"zero", [], Nm{"EmitBareOnly"}, Ar{"suc", ["b2r_local10"], Nm{"EmitTiersNoBare"}, No{}}}}}, No{}}}}}}]

def d_preferred_tier() -> List<&2, Eq>:
  [Eq{Ap{Nm{"preferred_tier"}, Nm{"req"}}, Pa{El{Pa{Nm{"req"}}, Ar{"EffNone", [], Nm{"NoTier"}, Ar{"EffOff", [], Nm{"NoTier"}, Ar{"EffMinimal", [], Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"TierLow"}}}}, Ar{"EffLow", [], Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"TierLow"}}}}, Ar{"EffMed", [], Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"TierMed"}}}}, Ar{"EffHigh", [], Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"TierHigh"}}}}, Ar{"EffXHigh", [], Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"TierXHigh"}}}}, Ar{"EffUnknown", [], Nm{"NoTier"}, No{}}}}}}}}}}}}]

def d_pick_first_tier() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"pick_first_tier"}, Nm{"mask"}}, Nm{"t1"}}, Nm{"t2"}}, Nm{"t3"}}, Nm{"t4"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"t1"}}}}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"t1"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"t2"}}}}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"t2"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"t3"}}}}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"t3"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"t4"}}}}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"t4"}}}}}}, Pa{Nm{"NoTier"}}}}}}}}}}}}}}]

def d_clamp_tier() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"clamp_tier"}, Nm{"mask"}}, Nm{"desired"}}, Pa{El{Pa{Nm{"desired"}}, Ar{"TierLow", [], Pa{Ap{Ap{Ap{Ap{Ap{Nm{"pick_first_tier"}, Pa{Nm{"mask"}}}, Pa{Nm{"TierLow"}}}, Pa{Nm{"TierMed"}}}, Pa{Nm{"TierHigh"}}}, Pa{Nm{"TierXHigh"}}}}, Ar{"TierMed", [], Pa{Ap{Ap{Ap{Ap{Ap{Nm{"pick_first_tier"}, Pa{Nm{"mask"}}}, Pa{Nm{"TierMed"}}}, Pa{Nm{"TierLow"}}}, Pa{Nm{"TierHigh"}}}, Pa{Nm{"TierXHigh"}}}}, Ar{"TierHigh", [], Pa{Ap{Ap{Ap{Ap{Ap{Nm{"pick_first_tier"}, Pa{Nm{"mask"}}}, Pa{Nm{"TierHigh"}}}, Pa{Nm{"TierMed"}}}, Pa{Nm{"TierLow"}}}, Pa{Nm{"TierXHigh"}}}}, Ar{"TierXHigh", [], Pa{Ap{Ap{Ap{Ap{Ap{Nm{"pick_first_tier"}, Pa{Nm{"mask"}}}, Pa{Nm{"TierXHigh"}}}, Pa{Nm{"TierHigh"}}}, Pa{Nm{"TierMed"}}}, Pa{Nm{"TierLow"}}}}, No{}}}}}}}}]

def d_check_want() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"check_want"}, Nm{"want"}}, Nm{"model_ok"}}, Nm{"target_model"}}, Nm{"has_thought"}}, Nm{"thought"}}, Pa{El{Pa{Nm{"want"}}, Ar{"NoTier", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"model_ok"}}}, Pa{Nm{"CtrlReady"}}}, Pa{Pa{Ap{Nm{"NeedSetModel"}, Pa{Nm{"target_model"}}}}}}}, Ar{"SomeTier", ["b2r_local11"], Pa{Le{"b2r_local12", None{}, Pa{Op{"&&", Pa{Nm{"has_thought"}}, Pa{Pa{Ap{Ap{Nm{"opt_tier_eq"}, Pa{Nm{"thought"}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"b2r_local11"}}}}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"model_ok"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local12"}}}, Pa{Nm{"CtrlReady"}}}, Pa{Pa{Ap{Nm{"NeedSetThought"}, Pa{Nm{"b2r_local11"}}}}}}}}}, Pa{Pa{Ap{Nm{"NeedSetModel"}, Pa{Nm{"target_model"}}}}}}}}}, No{}}}}}}]

def d_check_want_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"check_want_fits"}, Nm{"want"}}, Nm{"model_ok"}}, Nm{"target_model"}}, Nm{"has_thought"}}, Nm{"thought"}}, Pa{El{Pa{Nm{"want"}}, Ar{"NoTier", [], Nm{"true"}, Ar{"SomeTier", ["b2r_local11"], Pa{Ap{Ap{Nm{"opt_tier_eq_fits"}, Pa{Nm{"thought"}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"b2r_local11"}}}}}}}, No{}}}}}}]

def d_check_model_then_thought() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"check_model_then_thought"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"want"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local13", "b2r_local14", "b2r_local15", "b2r_local16", "b2r_local17"], Pa{Le{"b2r_local18", None{}, Pa{Op{"&&", Pa{Nm{"b2r_local13"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local14"}}}, Pa{Nm{"target_model"}}}}}}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"check_want"}, Pa{Nm{"want"}}}, Pa{Nm{"b2r_local18"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"b2r_local15"}}}, Pa{Nm{"b2r_local16"}}}}}}, No{}}}}}]

def d_check_model_then_thought_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"check_model_then_thought_fits"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"want"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local13", "b2r_local14", "b2r_local15", "b2r_local16", "b2r_local17"], Pa{Le{"b2r_local18", None{}, Pa{Op{"&&", Pa{Nm{"b2r_local13"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local14"}}}, Pa{Nm{"target_model"}}}}}}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"check_want_fits"}, Pa{Nm{"want"}}}, Pa{Nm{"b2r_local18"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"b2r_local15"}}}, Pa{Nm{"b2r_local16"}}}}}}, No{}}}}}]

def d_plan_reconfig_pref() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig_pref"}, Nm{"pref"}}, Nm{"st"}}, Nm{"target_model"}}, Nm{"mask"}}, Nm{"supports_thought"}}, Pa{El{Pa{Nm{"pref"}}, Ar{"NoTier", [], Pa{Ap{Ap{Ap{Nm{"check_model_then_thought"}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"NoTier"}}}}, Ar{"SomeTier", ["b2r_local19"], Pa{Le{"b2r_local20", None{}, Pa{Op{"&&", Pa{Nm{"supports_thought"}}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"b2r_local19"}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local20"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"check_model_then_thought"}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"b2r_local19"}}}}}}}}}, Pa{Pa{Ap{Nm{"RejectUnsupportedThought"}, Pa{Nm{"b2r_local19"}}}}}}}}}, No{}}}}}}]

def d_plan_reconfig_pref_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig_pref_fits"}, Nm{"pref"}}, Nm{"st"}}, Nm{"target_model"}}, Nm{"mask"}}, Nm{"supports_thought"}}, Pa{El{Pa{Nm{"pref"}}, Ar{"NoTier", [], Pa{Ap{Ap{Ap{Nm{"check_model_then_thought_fits"}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"NoTier"}}}}, Ar{"SomeTier", ["b2r_local19"], Pa{Le{"b2r_local20", None{}, Pa{Op{"&&", Pa{Nm{"supports_thought"}}, Pa{Pa{Ap{Ap{Nm{"tier_mask_has"}, Pa{Nm{"mask"}}}, Pa{Nm{"b2r_local19"}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local20"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"check_model_then_thought_fits"}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"b2r_local19"}}}}}}}}}, Pa{Nm{"true"}}}}}}, No{}}}}}}]

def d_plan_reconfig() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"req"}}, Nm{"mask"}}, Nm{"supports_thought"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig_pref"}, Pa{Pa{Ap{Nm{"preferred_tier"}, Pa{Nm{"req"}}}}}}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"mask"}}}, Pa{Nm{"supports_thought"}}}}}]

def d_plan_reconfig_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig_fits"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"req"}}, Nm{"mask"}}, Nm{"supports_thought"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig_pref_fits"}, Pa{Pa{Ap{Nm{"preferred_tier"}, Pa{Nm{"req"}}}}}}, Pa{Nm{"st"}}}, Pa{Nm{"target_model"}}}, Pa{Nm{"mask"}}}, Pa{Nm{"supports_thought"}}}}}]

def d_verify_model_readback() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"verify_model_readback"}, Nm{"st"}}, Nm{"expected_model"}}, Nm{"readback_ok"}}, Nm{"readback_model"}}, Nm{"new_seq"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local21", "b2r_local22", "b2r_local23", "b2r_local24", "b2r_local25"], Pa{Le{"b2r_local26", None{}, Pa{Op{"&&", Pa{Nm{"readback_ok"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"readback_model"}}}, Pa{Nm{"expected_model"}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local26"}}}, Pa{Pa{Ap{Nm{"RbOk"}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Pa{Nm{"true"}}}, Pa{Nm{"expected_model"}}}, Pa{Nm{"false"}}}, Pa{Nm{"NoTier"}}}, Pa{Nm{"new_seq"}}}}}}}}}, Pa{Nm{"RbRejectModel"}}}}}}, No{}}}}}]

def d_verify_thought_readback() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"verify_thought_readback"}, Nm{"st"}}, Nm{"expected_model"}}, Nm{"expected_tier"}}, Nm{"readback_ok"}}, Nm{"readback_model"}}, Nm{"readback_has_thought"}}, Nm{"readback_tier"}}, Nm{"new_seq"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local27", "b2r_local28", "b2r_local29", "b2r_local30", "b2r_local31"], Pa{Le{"b2r_local32", None{}, Pa{Op{"&&", Pa{Nm{"readback_ok"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"readback_model"}}}, Pa{Nm{"expected_model"}}}}}}}, Pa{Le{"b2r_local33", None{}, Pa{Op{"&&", Pa{Nm{"readback_has_thought"}}, Pa{Pa{Ap{Ap{Nm{"tier_eq"}, Pa{Nm{"readback_tier"}}}, Pa{Nm{"expected_tier"}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local32"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local33"}}}, Pa{Pa{Ap{Nm{"RbOk"}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Pa{Nm{"true"}}}, Pa{Nm{"expected_model"}}}, Pa{Nm{"true"}}}, Pa{Pa{Ap{Nm{"SomeTier"}, Pa{Nm{"expected_tier"}}}}}}, Pa{Nm{"new_seq"}}}}}}}}}, Pa{Nm{"RbRejectThought"}}}}}}, Pa{Nm{"RbRejectModel"}}}}}}}}, No{}}}}}]

def d_expected_parked_thought() -> List<&2, Eq>:
  [Eq{Ap{Nm{"expected_parked_thought"}, Nm{"st"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local34", "b2r_local35", "b2r_local36", "b2r_local37", "b2r_local38"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local36"}}}, Pa{Nm{"b2r_local37"}}}, Pa{Nm{"NoTier"}}}}, No{}}}}}]

def d_check_update_body() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body"}, Nm{"has_model"}}, Nm{"model_id"}}, Nm{"has_thought"}}, Nm{"thought"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{Le{"b2r_local39", None{}, Pa{Op{"&&", Pa{Nm{"payload_well_formed"}}, Pa{Pa{Op{"&&", Pa{Nm{"has_model_opt"}}, Pa{Pa{Op{"&&", Pa{Nm{"has_model"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"reported_model"}}}, Pa{Nm{"model_id"}}}}}}}}}}}}}, Pa{Le{"b2r_local40", None{}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"has_thought"}}}, Pa{Pa{Op{"&&", Pa{Nm{"has_thought_opt"}}, Pa{Pa{Ap{Ap{Nm{"opt_tier_eq"}, Pa{Nm{"reported_thought"}}}, Pa{Nm{"thought"}}}}}}}}}, Pa{Nm{"true"}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"&&", Pa{Nm{"b2r_local39"}}, Pa{Nm{"b2r_local40"}}}}}}, Pa{Pa{Ap{Nm{"DriftOk"}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Pa{Nm{"true"}}}, Pa{Nm{"model_id"}}}, Pa{Nm{"has_thought"}}}, Pa{Nm{"thought"}}}, Pa{Nm{"update_seq"}}}}}}}}}, Pa{Nm{"DriftDetected"}}}}}}}}}]

def d_check_update_body_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body_fits"}, Nm{"has_model"}}, Nm{"model_id"}}, Nm{"has_thought"}}, Nm{"thought"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{Le{"b2r_local39", None{}, Pa{Op{"&&", Pa{Nm{"payload_well_formed"}}, Pa{Pa{Op{"&&", Pa{Nm{"has_model_opt"}}, Pa{Pa{Op{"&&", Pa{Nm{"has_model"}}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"reported_model"}}}, Pa{Nm{"model_id"}}}}}}}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"has_thought"}}}, Pa{Pa{Ap{Ap{Nm{"opt_tier_eq_fits"}, Pa{Nm{"reported_thought"}}}, Pa{Nm{"thought"}}}}}}, Pa{Nm{"true"}}}}}}}]

def d_check_lane_update() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_lane_update"}, Nm{"lane"}}, Nm{"has_model"}}, Nm{"model_id"}}, Nm{"has_thought"}}, Nm{"thought"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"CtrlProvider", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body"}, Pa{Nm{"has_model"}}}, Pa{Nm{"model_id"}}}, Pa{Nm{"has_thought"}}}, Pa{Nm{"thought"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}, Ar{"CtrlSubscription", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body"}, Pa{Nm{"has_model"}}}, Pa{Nm{"model_id"}}}, Pa{Nm{"has_thought"}}}, Pa{Nm{"thought"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}, No{}}}}}}]

def d_check_lane_update_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_lane_update_fits"}, Nm{"lane"}}, Nm{"has_model"}}, Nm{"model_id"}}, Nm{"has_thought"}}, Nm{"thought"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"CtrlProvider", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body_fits"}, Pa{Nm{"has_model"}}}, Pa{Nm{"model_id"}}}, Pa{Nm{"has_thought"}}}, Pa{Nm{"thought"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}, Ar{"CtrlSubscription", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_update_body_fits"}, Pa{Nm{"has_model"}}}, Pa{Nm{"model_id"}}}, Pa{Nm{"has_thought"}}}, Pa{Nm{"thought"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}, No{}}}}}}]

def d_check_turn_config_update() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Nm{"st"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local41", "b2r_local42", "b2r_local43", "b2r_local44", "b2r_local45"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Nm{"update_seq"}}}, Pa{Nm{"b2r_local45"}}}}}}, Pa{Nm{"StaleInvalidate"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_lane_update"}, Pa{Nm{"lane"}}}, Pa{Nm{"b2r_local41"}}}, Pa{Nm{"b2r_local42"}}}, Pa{Nm{"b2r_local43"}}}, Pa{Nm{"b2r_local44"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}}}}, No{}}}}}]

def d_check_turn_config_update_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update_fits"}, Nm{"lane"}}, Nm{"st"}}, Nm{"update_seq"}}, Nm{"payload_well_formed"}}, Nm{"has_model_opt"}}, Nm{"reported_model"}}, Nm{"has_thought_opt"}}, Nm{"reported_thought"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local41", "b2r_local42", "b2r_local43", "b2r_local44", "b2r_local45"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Nm{"update_seq"}}}, Pa{Nm{"b2r_local45"}}}}}}, Pa{Nm{"true"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_lane_update_fits"}, Pa{Nm{"lane"}}}, Pa{Nm{"b2r_local41"}}}, Pa{Nm{"b2r_local42"}}}, Pa{Nm{"b2r_local43"}}}, Pa{Nm{"b2r_local44"}}}, Pa{Nm{"update_seq"}}}, Pa{Nm{"payload_well_formed"}}}, Pa{Nm{"has_model_opt"}}}, Pa{Nm{"reported_model"}}}, Pa{Nm{"has_thought_opt"}}}, Pa{Nm{"reported_thought"}}}}}}}, No{}}}}}]

def d_invalidate_controls() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"invalidate_controls"}, Nm{"st"}}, Nm{"next_seq"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkCtrlState", ["b2r_local46", "b2r_local47", "b2r_local48", "b2r_local49", "b2r_local50"], Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Pa{Nm{"false"}}}, Pa{Nu{"0"}}}, Pa{Nm{"false"}}}, Pa{Nm{"NoTier"}}}, Pa{Nm{"next_seq"}}}}, No{}}}}}]

def d_provider_cost_is_unknown() -> List<&2, Eq>:
  [Eq{Ap{Nm{"provider_cost_is_unknown"}, Nm{"lane"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"CtrlProvider", [], Nm{"true"}, Ar{"CtrlSubscription", [], Nm{"true"}, No{}}}}}}]

def d_rb_thought_cleared() -> List<&2, Eq>:
  [Eq{Ap{Nm{"rb_thought_cleared"}, Nm{"v"}}, Pa{El{Pa{Nm{"v"}}, Ar{"RbOk", ["b2r_local143"], Pa{El{Pa{Nm{"b2r_local143"}}, Ar{"MkCtrlState", ["b2r_local144", "b2r_local145", "b2r_local146", "b2r_local147", "b2r_local148"], Pa{Op{"&&", Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"b2r_local146"}}}}}, Pa{Pa{Ap{Ap{Nm{"opt_tier_eq"}, Pa{Nm{"b2r_local147"}}}, Pa{Nm{"NoTier"}}}}}}}, No{}}}}, Ar{"RbRejectModel", [], Nm{"false"}, Ar{"RbRejectThought", [], Nm{"false"}, No{}}}}}}}]

def d_rb_thought_cleared_fits() -> List<&2, Eq>:
  [Eq{Ap{Nm{"rb_thought_cleared_fits"}, Nm{"v"}}, Pa{El{Pa{Nm{"v"}}, Ar{"RbOk", ["b2r_local143"], Pa{El{Pa{Nm{"b2r_local143"}}, Ar{"MkCtrlState", ["b2r_local144", "b2r_local145", "b2r_local146", "b2r_local147", "b2r_local148"], Pa{Ap{Ap{Nm{"opt_tier_eq_fits"}, Pa{Nm{"b2r_local147"}}}, Pa{Nm{"NoTier"}}}}, No{}}}}, Ar{"RbRejectModel", [], Nm{"true"}, Ar{"RbRejectThought", [], Nm{"true"}, No{}}}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}, ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"Tier", [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}]}},
    IData{DataDecl{"OptTier", [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}]}},
    IData{DataDecl{"TierMask", [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}]}},
    IData{DataDecl{"FamilyPolicy", [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}]}},
    IData{DataDecl{"EffortReq", [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}]}},
    IData{DataDecl{"ReconfigPlan", [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}]}},
    IData{DataDecl{"CtrlState", [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}]}},
    IData{DataDecl{"ReadbackVerdict", [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}]}},
    IData{DataDecl{"DriftOutcome", [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}]}},
    IData{DataDecl{"ControlLane", [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}]}},
    IDef{DefDecl{KAbbrev{}, "tier_to_nat", ["Tier", "ℕ"], d_tier_to_nat()}},
    IDef{DefDecl{KUnfoldable{}, "tier_eq", ["Tier", "Tier", "Bool"], d_tier_eq()}},
    IDef{DefDecl{KUnfoldable{}, "opt_tier_to_nat", ["OptTier", "ℕ"], d_opt_tier_to_nat()}},
    IDef{DefDecl{KAbbrev{}, "opt_tier_to_nat_fits", ["OptTier", "Bool"], d_opt_tier_to_nat_fits()}},
    IDef{DefDecl{KUnfoldable{}, "opt_tier_eq", ["OptTier", "OptTier", "Bool"], d_opt_tier_eq()}},
    IDef{DefDecl{KAbbrev{}, "opt_tier_eq_fits", ["OptTier", "OptTier", "Bool"], d_opt_tier_eq_fits()}},
    IDef{DefDecl{KAbbrev{}, "bool_to_nat", ["Bool", "ℕ"], d_bool_to_nat()}},
    IDef{DefDecl{KAbbrev{}, "tier_mask_has", ["TierMask", "Tier", "Bool"], d_tier_mask_has()}},
    IDef{DefDecl{KUnfoldable{}, "tier_mask_count", ["TierMask", "ℕ"], d_tier_mask_count()}},
    IDef{DefDecl{KAbbrev{}, "tier_mask_count_fits", ["TierMask", "Bool"], d_tier_mask_count_fits()}},
    IDef{DefDecl{KUnfoldable{}, "family_emit_policy", ["ℕ", "FamilyPolicy"], d_family_emit_policy()}},
    IDef{DefDecl{KAbbrev{}, "preferred_tier", ["EffortReq", "OptTier"], d_preferred_tier()}},
    IDef{DefDecl{KUnfoldable{}, "pick_first_tier", ["TierMask", "Tier", "Tier", "Tier", "Tier", "OptTier"], d_pick_first_tier()}},
    IDef{DefDecl{KUnfoldable{}, "clamp_tier", ["TierMask", "Tier", "OptTier"], d_clamp_tier()}},
    IDef{DefDecl{KUnfoldable{}, "check_want", ["OptTier", "Bool", "ℕ", "Bool", "OptTier", "ReconfigPlan"], d_check_want()}},
    IDef{DefDecl{KAbbrev{}, "check_want_fits", ["OptTier", "Bool", "ℕ", "Bool", "OptTier", "Bool"], d_check_want_fits()}},
    IDef{DefDecl{KUnfoldable{}, "check_model_then_thought", ["CtrlState", "ℕ", "OptTier", "ReconfigPlan"], d_check_model_then_thought()}},
    IDef{DefDecl{KAbbrev{}, "check_model_then_thought_fits", ["CtrlState", "ℕ", "OptTier", "Bool"], d_check_model_then_thought_fits()}},
    IDef{DefDecl{KUnfoldable{}, "plan_reconfig_pref", ["OptTier", "CtrlState", "ℕ", "TierMask", "Bool", "ReconfigPlan"], d_plan_reconfig_pref()}},
    IDef{DefDecl{KAbbrev{}, "plan_reconfig_pref_fits", ["OptTier", "CtrlState", "ℕ", "TierMask", "Bool", "Bool"], d_plan_reconfig_pref_fits()}},
    IDef{DefDecl{KUnfoldable{}, "plan_reconfig", ["CtrlState", "ℕ", "EffortReq", "TierMask", "Bool", "ReconfigPlan"], d_plan_reconfig()}},
    IDef{DefDecl{KAbbrev{}, "plan_reconfig_fits", ["CtrlState", "ℕ", "EffortReq", "TierMask", "Bool", "Bool"], d_plan_reconfig_fits()}},
    IDef{DefDecl{KUnfoldable{}, "verify_model_readback", ["CtrlState", "ℕ", "Bool", "ℕ", "ℕ", "ReadbackVerdict"], d_verify_model_readback()}},
    IDef{DefDecl{KUnfoldable{}, "verify_thought_readback", ["CtrlState", "ℕ", "Tier", "Bool", "ℕ", "Bool", "Tier", "ℕ", "ReadbackVerdict"], d_verify_thought_readback()}},
    IDef{DefDecl{KUnfoldable{}, "expected_parked_thought", ["CtrlState", "OptTier"], d_expected_parked_thought()}},
    IDef{DefDecl{KUnfoldable{}, "check_update_body", ["Bool", "ℕ", "Bool", "OptTier", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "DriftOutcome"], d_check_update_body()}},
    IDef{DefDecl{KAbbrev{}, "check_update_body_fits", ["Bool", "ℕ", "Bool", "OptTier", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "Bool"], d_check_update_body_fits()}},
    IDef{DefDecl{KUnfoldable{}, "check_lane_update", ["ControlLane", "Bool", "ℕ", "Bool", "OptTier", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "DriftOutcome"], d_check_lane_update()}},
    IDef{DefDecl{KAbbrev{}, "check_lane_update_fits", ["ControlLane", "Bool", "ℕ", "Bool", "OptTier", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "Bool"], d_check_lane_update_fits()}},
    IDef{DefDecl{KUnfoldable{}, "check_turn_config_update", ["ControlLane", "CtrlState", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "DriftOutcome"], d_check_turn_config_update()}},
    IDef{DefDecl{KAbbrev{}, "check_turn_config_update_fits", ["ControlLane", "CtrlState", "ℕ", "Bool", "Bool", "ℕ", "Bool", "OptTier", "Bool"], d_check_turn_config_update_fits()}},
    IDef{DefDecl{KUnfoldable{}, "invalidate_controls", ["CtrlState", "ℕ", "CtrlState"], d_invalidate_controls()}},
    IDef{DefDecl{KUnfoldable{}, "provider_cost_is_unknown", ["ControlLane", "Bool"], d_provider_cost_is_unknown()}},
    IDef{DefDecl{KUnfoldable{}, "rb_thought_cleared", ["ReadbackVerdict", "Bool"], d_rb_thought_cleared()}},
    IDef{DefDecl{KAbbrev{}, "rb_thought_cleared_fits", ["ReadbackVerdict", "Bool"], d_rb_thought_cleared_fits()}}
  ]
}

law str_app_assoc:
  for a: String
  for b: String
  for c: String
  {String.append(a, String.append(b, c)) == String.append(String.append(a, b), c) : String}
def str_app_assoc(a, b, c):
  match a:
    case SNil{}: {==}
    case SCon{ch, r}:
      %str_app_assoc(r, b, c) : {SCon{ch, String.append(r, String.append(b, c))} == SCon{ch, _} : String}
      {==}

law unlines_append:
  for a: List<&2, String>
  for +b: List<&2, String>
  {unlines(List.append(&2, String, a, b)) == String.append(unlines(a), unlines(b)) : String}
def unlines_append(a, b):
  match a:
    case Nil{}: {==}
    case +l <> +r:
      %str_app_assoc(l, String.append("\n", unlines(r)), unlines(b)) : {String.append(l, String.append("\n", unlines(List.append(&2, String, r, b)))) == _ : String}
      %unlines_append(r, b) : {String.append(l, String.append("\n", unlines(List.append(&2, String, r, b)))) == String.append(l, String.append("\n", _)) : String}
      {==}

law unlines_flatten:
  for cs: List<&2, List<&2, String>>
  {unlines(List.concat(&2, String, cs)) == String.concat(map_unlines(cs)) : String}
def unlines_flatten(cs):
  match cs:
    case Nil{}: {==}
    case +c <> +r:
      %unlines_flatten(r) : {unlines(List.append(&2, String, c, List.concat(&2, String, r))) == String.append(unlines(c), _) : String}
      unlines_append(c, List.concat(&2, String, r))

def file_chunks() -> List<&2, List<&2, String>>:
  [
    ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use zero, suc", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data Tier : Type 0 where", "  TierLow : Tier", "  TierMed : Tier", "  TierHigh : Tier", "  TierXHigh : Tier", "", "pub data OptTier : Type 0 where", "  NoTier : OptTier", "  SomeTier : Tier → OptTier", "", "pub data TierMask : Type 0 where", "  MkTierMask : Bool → Bool → Bool → Bool → TierMask", "", "pub data FamilyPolicy : Type 0 where", "  EmitNothing : FamilyPolicy", "  EmitBareOnly : FamilyPolicy", "  EmitTiersNoBare : FamilyPolicy", "", "pub data EffortReq : Type 0 where", "  EffNone : EffortReq", "  EffOff : EffortReq", "  EffMinimal : EffortReq", "  EffLow : EffortReq", "  EffMed : EffortReq", "  EffHigh : EffortReq", "  EffXHigh : EffortReq", "  EffUnknown : EffortReq", "", "pub data ReconfigPlan : Type 0 where", "  CtrlReady : ReconfigPlan", "  NeedSetModel : ℕ → ReconfigPlan", "  NeedSetThought : Tier → ReconfigPlan", "  RejectUnsupportedThought : Tier → ReconfigPlan", "", "pub data CtrlState : Type 0 where", "  MkCtrlState : Bool → ℕ → Bool → OptTier → ℕ → CtrlState", "", "pub data ReadbackVerdict : Type 0 where", "  RbOk : CtrlState → ReadbackVerdict", "  RbRejectModel : ReadbackVerdict", "  RbRejectThought : ReadbackVerdict", "", "pub data DriftOutcome : Type 0 where", "  DriftOk : CtrlState → DriftOutcome", "  DriftDetected : DriftOutcome", "  StaleInvalidate : DriftOutcome", "", "pub data ControlLane : Type 0 where", "  CtrlProvider : ControlLane", "  CtrlSubscription : ControlLane", "", "abbrev pub tier_to_nat : Tier → ℕ", "tier_to_nat t = (elim (t) [ TierLow ↦ 0 | TierMed ↦ 1 | TierHigh ↦ 2 | TierXHigh ↦ 3 ])", "", "unfoldable pub tier_eq : Tier → Tier → Bool", "tier_eq a b = (eqb ((tier_to_nat (a))) ((tier_to_nat (b))))", "", "unfoldable pub opt_tier_to_nat : OptTier → ℕ", "opt_tier_to_nat t = (elim (t) [ NoTier ↦ 0 | SomeTier b2r_local0 ↦ (((tier_to_nat (b2r_local0))) + (1)) ])", "", "abbrev pub opt_tier_to_nat_fits : OptTier → Bool", "opt_tier_to_nat_fits t = (elim (t) [ NoTier ↦ true | SomeTier b2r_local0 ↦ (ltb ((((tier_to_nat (b2r_local0))) + (1))) (18446744073709551616)) ])", "", "unfoldable pub opt_tier_eq : OptTier → OptTier → Bool", "opt_tier_eq a b = (eqb ((opt_tier_to_nat (a))) ((opt_tier_to_nat (b))))", "", "abbrev pub opt_tier_eq_fits : OptTier → OptTier → Bool", "opt_tier_eq_fits a b = (((opt_tier_to_nat_fits (a))) && ((opt_tier_to_nat_fits (b))))", "", "abbrev pub bool_to_nat : Bool → ℕ", "bool_to_nat b = (elim (b) [ true ↦ 1 | false ↦ 0 ])", "", "abbrev pub tier_mask_has : TierMask → Tier → Bool", "tier_mask_has mask tier = (elim (mask) [ MkTierMask b2r_local1 b2r_local2 b2r_local3 b2r_local4 ↦ (elim (tier) [ TierLow ↦ b2r_local1 | TierMed ↦ b2r_local2 | TierHigh ↦ b2r_local3 | TierXHigh ↦ b2r_local4 ]) ])", "", "unfoldable pub tier_mask_count : TierMask → ℕ", "tier_mask_count mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8)))))) ])", "", "abbrev pub tier_mask_count_fits : TierMask → Bool", "tier_mask_count_fits mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((ltb ((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) (18446744073709551616))) && ((((ltb ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))) (18446744073709551616))) && ((ltb ((((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))))) (18446744073709551616)))))) ])", "", "unfoldable pub family_emit_policy : ℕ → FamilyPolicy", "family_emit_policy tier_count = (elim (tier_count) [ zero ↦ EmitNothing | suc b2r_local9 ↦ (elim (b2r_local9) [ zero ↦ EmitBareOnly | suc b2r_local10 ↦ EmitTiersNoBare ]) ])", "", "abbrev pub preferred_tier : EffortReq → OptTier", "preferred_tier req = (elim (req) [ EffNone ↦ NoTier | EffOff ↦ NoTier | EffMinimal ↦ (SomeTier (TierLow)) | EffLow ↦ (SomeTier (TierLow)) | EffMed ↦ (SomeTier (TierMed)) | EffHigh ↦ (SomeTier (TierHigh)) | EffXHigh ↦ (SomeTier (TierXHigh)) | EffUnknown ↦ NoTier ])", "", "unfoldable pub pick_first_tier : TierMask → Tier → Tier → Tier → Tier → OptTier", "pick_first_tier mask t1 t2 t3 t4 = (cond ((tier_mask_has (mask) (t1))) ((SomeTier (t1))) ((cond ((tier_mask_has (mask) (t2))) ((SomeTier (t2))) ((cond ((tier_mask_has (mask) (t3))) ((SomeTier (t3))) ((cond ((tier_mask_has (mask) (t4))) ((SomeTier (t4))) (NoTier))))))))", "", "unfoldable pub clamp_tier : TierMask → Tier → OptTier", "clamp_tier mask desired = (elim (desired) [ TierLow ↦ (pick_first_tier (mask) (TierLow) (TierMed) (TierHigh) (TierXHigh)) | TierMed ↦ (pick_first_tier (mask) (TierMed) (TierLow) (TierHigh) (TierXHigh)) | TierHigh ↦ (pick_first_tier (mask) (TierHigh) (TierMed) (TierLow) (TierXHigh)) | TierXHigh ↦ (pick_first_tier (mask) (TierXHigh) (TierHigh) (TierMed) (TierLow)) ])", "", "unfoldable pub check_want : OptTier → Bool → ℕ → Bool → OptTier → ReconfigPlan", "check_want want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ (cond (model_ok) (CtrlReady) ((NeedSetModel (target_model)))) | SomeTier b2r_local11 ↦ (let b2r_local12 = ((has_thought) && ((opt_tier_eq (thought) ((SomeTier (b2r_local11)))))) in (cond (model_ok) ((cond (b2r_local12) (CtrlReady) ((NeedSetThought (b2r_local11))))) ((NeedSetModel (target_model))))) ])", "", "abbrev pub check_want_fits : OptTier → Bool → ℕ → Bool → OptTier → Bool", "check_want_fits want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ true | SomeTier b2r_local11 ↦ (opt_tier_eq_fits (thought) ((SomeTier (b2r_local11)))) ])", "", "unfoldable pub check_model_then_thought : CtrlState → ℕ → OptTier → ReconfigPlan", "check_model_then_thought st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])", "", "abbrev pub check_model_then_thought_fits : CtrlState → ℕ → OptTier → Bool", "check_model_then_thought_fits st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want_fits (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])", "", "unfoldable pub plan_reconfig_pref : OptTier → CtrlState → ℕ → TierMask → Bool → ReconfigPlan", "plan_reconfig_pref pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought (st) (target_model) ((SomeTier (b2r_local19))))) ((RejectUnsupportedThought (b2r_local19))))) ])", "", "abbrev pub plan_reconfig_pref_fits : OptTier → CtrlState → ℕ → TierMask → Bool → Bool", "plan_reconfig_pref_fits pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought_fits (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought_fits (st) (target_model) ((SomeTier (b2r_local19))))) (true))) ])", "", "unfoldable pub plan_reconfig : CtrlState → ℕ → EffortReq → TierMask → Bool → ReconfigPlan", "plan_reconfig st target_model req mask supports_thought = (plan_reconfig_pref ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))", "", "abbrev pub plan_reconfig_fits : CtrlState → ℕ → EffortReq → TierMask → Bool → Bool", "plan_reconfig_fits st target_model req mask supports_thought = (plan_reconfig_pref_fits ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))", "", "unfoldable pub verify_model_readback : CtrlState → ℕ → Bool → ℕ → ℕ → ReadbackVerdict"],
    ["verify_model_readback st expected_model readback_ok readback_model new_seq = (elim (st) [ MkCtrlState b2r_local21 b2r_local22 b2r_local23 b2r_local24 b2r_local25 ↦ (let b2r_local26 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (cond (b2r_local26) ((RbOk ((MkCtrlState (true) (expected_model) (false) (NoTier) (new_seq))))) (RbRejectModel))) ])", "", "unfoldable pub verify_thought_readback : CtrlState → ℕ → Tier → Bool → ℕ → Bool → Tier → ℕ → ReadbackVerdict", "verify_thought_readback st expected_model expected_tier readback_ok readback_model readback_has_thought readback_tier new_seq = (elim (st) [ MkCtrlState b2r_local27 b2r_local28 b2r_local29 b2r_local30 b2r_local31 ↦ (let b2r_local32 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (let b2r_local33 = ((readback_has_thought) && ((tier_eq (readback_tier) (expected_tier)))) in (cond (b2r_local32) ((cond (b2r_local33) ((RbOk ((MkCtrlState (true) (expected_model) (true) ((SomeTier (expected_tier))) (new_seq))))) (RbRejectThought))) (RbRejectModel)))) ])", "", "unfoldable pub expected_parked_thought : CtrlState → OptTier", "expected_parked_thought st = (elim (st) [ MkCtrlState b2r_local34 b2r_local35 b2r_local36 b2r_local37 b2r_local38 ↦ (cond (b2r_local36) (b2r_local37) (NoTier)) ])", "", "unfoldable pub check_update_body : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (let b2r_local40 = (cond (has_thought) (((has_thought_opt) && ((opt_tier_eq (reported_thought) (thought))))) (true)) in (cond (((b2r_local39) && (b2r_local40))) ((DriftOk ((MkCtrlState (true) (model_id) (has_thought) (thought) (update_seq))))) (DriftDetected))))", "", "abbrev pub check_update_body_fits : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_update_body_fits has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (cond (has_thought) ((opt_tier_eq_fits (reported_thought) (thought))) (true)))", "", "unfoldable pub check_lane_update : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_lane_update lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])", "", "abbrev pub check_lane_update_fits : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_lane_update_fits lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])", "", "unfoldable pub check_turn_config_update : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_turn_config_update lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (StaleInvalidate) ((check_lane_update (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])", "", "abbrev pub check_turn_config_update_fits : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_turn_config_update_fits lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (true) ((check_lane_update_fits (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])", "", "unfoldable pub invalidate_controls : CtrlState → ℕ → CtrlState", "invalidate_controls st next_seq = (elim (st) [ MkCtrlState b2r_local46 b2r_local47 b2r_local48 b2r_local49 b2r_local50 ↦ (MkCtrlState (false) (0) (false) (NoTier) (next_seq)) ])", "", "unfoldable pub provider_cost_is_unknown : ControlLane → Bool", "provider_cost_is_unknown lane = (elim (lane) [ CtrlProvider ↦ true | CtrlSubscription ↦ true ])", "", "unfoldable pub rb_thought_cleared : ReadbackVerdict → Bool", "rb_thought_cleared v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (((not (b2r_local146))) && ((opt_tier_eq (b2r_local147) (NoTier)))) ]) | RbRejectModel ↦ false | RbRejectThought ↦ false ])", "", "abbrev pub rb_thought_cleared_fits : ReadbackVerdict → Bool", "rb_thought_cleared_fits v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (opt_tier_eq_fits (b2r_local147) (NoTier)) ]) | RbRejectModel ↦ true | RbRejectThought ↦ true ])"]
  ]

def file_text() -> {show_file(spec()) == List.concat(&2, String, file_chunks()) : List<&2, String>}:
  {==}

def file_text_chunks() -> {map_unlines(file_chunks()) == [
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\nfrom Prim.Native.Nat use zero, suc\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data Tier : Type 0 where\n  TierLow : Tier\n  TierMed : Tier\n  TierHigh : Tier\n  TierXHigh : Tier\n\npub data OptTier : Type 0 where\n  NoTier : OptTier\n  SomeTier : Tier → OptTier\n\npub data TierMask : Type 0 where\n  MkTierMask : Bool → Bool → Bool → Bool → TierMask\n\npub data FamilyPolicy : Type 0 where\n  EmitNothing : FamilyPolicy\n  EmitBareOnly : FamilyPolicy\n  EmitTiersNoBare : FamilyPolicy\n\npub data EffortReq : Type 0 where\n  EffNone : EffortReq\n  EffOff : EffortReq\n  EffMinimal : EffortReq\n  EffLow : EffortReq\n  EffMed : EffortReq\n  EffHigh : EffortReq\n  EffXHigh : EffortReq\n  EffUnknown : EffortReq\n\npub data ReconfigPlan : Type 0 where\n  CtrlReady : ReconfigPlan\n  NeedSetModel : ℕ → ReconfigPlan\n  NeedSetThought : Tier → ReconfigPlan\n  RejectUnsupportedThought : Tier → ReconfigPlan\n\npub data CtrlState : Type 0 where\n  MkCtrlState : Bool → ℕ → Bool → OptTier → ℕ → CtrlState\n\npub data ReadbackVerdict : Type 0 where\n  RbOk : CtrlState → ReadbackVerdict\n  RbRejectModel : ReadbackVerdict\n  RbRejectThought : ReadbackVerdict\n\npub data DriftOutcome : Type 0 where\n  DriftOk : CtrlState → DriftOutcome\n  DriftDetected : DriftOutcome\n  StaleInvalidate : DriftOutcome\n\npub data ControlLane : Type 0 where\n  CtrlProvider : ControlLane\n  CtrlSubscription : ControlLane\n\nabbrev pub tier_to_nat : Tier → ℕ\ntier_to_nat t = (elim (t) [ TierLow ↦ 0 | TierMed ↦ 1 | TierHigh ↦ 2 | TierXHigh ↦ 3 ])\n\nunfoldable pub tier_eq : Tier → Tier → Bool\ntier_eq a b = (eqb ((tier_to_nat (a))) ((tier_to_nat (b))))\n\nunfoldable pub opt_tier_to_nat : OptTier → ℕ\nopt_tier_to_nat t = (elim (t) [ NoTier ↦ 0 | SomeTier b2r_local0 ↦ (((tier_to_nat (b2r_local0))) + (1)) ])\n\nabbrev pub opt_tier_to_nat_fits : OptTier → Bool\nopt_tier_to_nat_fits t = (elim (t) [ NoTier ↦ true | SomeTier b2r_local0 ↦ (ltb ((((tier_to_nat (b2r_local0))) + (1))) (18446744073709551616)) ])\n\nunfoldable pub opt_tier_eq : OptTier → OptTier → Bool\nopt_tier_eq a b = (eqb ((opt_tier_to_nat (a))) ((opt_tier_to_nat (b))))\n\nabbrev pub opt_tier_eq_fits : OptTier → OptTier → Bool\nopt_tier_eq_fits a b = (((opt_tier_to_nat_fits (a))) && ((opt_tier_to_nat_fits (b))))\n\nabbrev pub bool_to_nat : Bool → ℕ\nbool_to_nat b = (elim (b) [ true ↦ 1 | false ↦ 0 ])\n\nabbrev pub tier_mask_has : TierMask → Tier → Bool\ntier_mask_has mask tier = (elim (mask) [ MkTierMask b2r_local1 b2r_local2 b2r_local3 b2r_local4 ↦ (elim (tier) [ TierLow ↦ b2r_local1 | TierMed ↦ b2r_local2 | TierHigh ↦ b2r_local3 | TierXHigh ↦ b2r_local4 ]) ])\n\nunfoldable pub tier_mask_count : TierMask → ℕ\ntier_mask_count mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8)))))) ])\n\nabbrev pub tier_mask_count_fits : TierMask → Bool\ntier_mask_count_fits mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((ltb ((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) (18446744073709551616))) && ((((ltb ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))) (18446744073709551616))) && ((ltb ((((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))))) (18446744073709551616)))))) ])\n\nunfoldable pub family_emit_policy : ℕ → FamilyPolicy\nfamily_emit_policy tier_count = (elim (tier_count) [ zero ↦ EmitNothing | suc b2r_local9 ↦ (elim (b2r_local9) [ zero ↦ EmitBareOnly | suc b2r_local10 ↦ EmitTiersNoBare ]) ])\n\nabbrev pub preferred_tier : EffortReq → OptTier\npreferred_tier req = (elim (req) [ EffNone ↦ NoTier | EffOff ↦ NoTier | EffMinimal ↦ (SomeTier (TierLow)) | EffLow ↦ (SomeTier (TierLow)) | EffMed ↦ (SomeTier (TierMed)) | EffHigh ↦ (SomeTier (TierHigh)) | EffXHigh ↦ (SomeTier (TierXHigh)) | EffUnknown ↦ NoTier ])\n\nunfoldable pub pick_first_tier : TierMask → Tier → Tier → Tier → Tier → OptTier\npick_first_tier mask t1 t2 t3 t4 = (cond ((tier_mask_has (mask) (t1))) ((SomeTier (t1))) ((cond ((tier_mask_has (mask) (t2))) ((SomeTier (t2))) ((cond ((tier_mask_has (mask) (t3))) ((SomeTier (t3))) ((cond ((tier_mask_has (mask) (t4))) ((SomeTier (t4))) (NoTier))))))))\n\nunfoldable pub clamp_tier : TierMask → Tier → OptTier\nclamp_tier mask desired = (elim (desired) [ TierLow ↦ (pick_first_tier (mask) (TierLow) (TierMed) (TierHigh) (TierXHigh)) | TierMed ↦ (pick_first_tier (mask) (TierMed) (TierLow) (TierHigh) (TierXHigh)) | TierHigh ↦ (pick_first_tier (mask) (TierHigh) (TierMed) (TierLow) (TierXHigh)) | TierXHigh ↦ (pick_first_tier (mask) (TierXHigh) (TierHigh) (TierMed) (TierLow)) ])\n\nunfoldable pub check_want : OptTier → Bool → ℕ → Bool → OptTier → ReconfigPlan\ncheck_want want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ (cond (model_ok) (CtrlReady) ((NeedSetModel (target_model)))) | SomeTier b2r_local11 ↦ (let b2r_local12 = ((has_thought) && ((opt_tier_eq (thought) ((SomeTier (b2r_local11)))))) in (cond (model_ok) ((cond (b2r_local12) (CtrlReady) ((NeedSetThought (b2r_local11))))) ((NeedSetModel (target_model))))) ])\n\nabbrev pub check_want_fits : OptTier → Bool → ℕ → Bool → OptTier → Bool\ncheck_want_fits want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ true | SomeTier b2r_local11 ↦ (opt_tier_eq_fits (thought) ((SomeTier (b2r_local11)))) ])\n\nunfoldable pub check_model_then_thought : CtrlState → ℕ → OptTier → ReconfigPlan\ncheck_model_then_thought st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])\n\nabbrev pub check_model_then_thought_fits : CtrlState → ℕ → OptTier → Bool\ncheck_model_then_thought_fits st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want_fits (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])\n\nunfoldable pub plan_reconfig_pref : OptTier → CtrlState → ℕ → TierMask → Bool → ReconfigPlan\nplan_reconfig_pref pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought (st) (target_model) ((SomeTier (b2r_local19))))) ((RejectUnsupportedThought (b2r_local19))))) ])\n\nabbrev pub plan_reconfig_pref_fits : OptTier → CtrlState → ℕ → TierMask → Bool → Bool\nplan_reconfig_pref_fits pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought_fits (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought_fits (st) (target_model) ((SomeTier (b2r_local19))))) (true))) ])\n\nunfoldable pub plan_reconfig : CtrlState → ℕ → EffortReq → TierMask → Bool → ReconfigPlan\nplan_reconfig st target_model req mask supports_thought = (plan_reconfig_pref ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))\n\nabbrev pub plan_reconfig_fits : CtrlState → ℕ → EffortReq → TierMask → Bool → Bool\nplan_reconfig_fits st target_model req mask supports_thought = (plan_reconfig_pref_fits ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))\n\nunfoldable pub verify_model_readback : CtrlState → ℕ → Bool → ℕ → ℕ → ReadbackVerdict\n",
    "verify_model_readback st expected_model readback_ok readback_model new_seq = (elim (st) [ MkCtrlState b2r_local21 b2r_local22 b2r_local23 b2r_local24 b2r_local25 ↦ (let b2r_local26 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (cond (b2r_local26) ((RbOk ((MkCtrlState (true) (expected_model) (false) (NoTier) (new_seq))))) (RbRejectModel))) ])\n\nunfoldable pub verify_thought_readback : CtrlState → ℕ → Tier → Bool → ℕ → Bool → Tier → ℕ → ReadbackVerdict\nverify_thought_readback st expected_model expected_tier readback_ok readback_model readback_has_thought readback_tier new_seq = (elim (st) [ MkCtrlState b2r_local27 b2r_local28 b2r_local29 b2r_local30 b2r_local31 ↦ (let b2r_local32 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (let b2r_local33 = ((readback_has_thought) && ((tier_eq (readback_tier) (expected_tier)))) in (cond (b2r_local32) ((cond (b2r_local33) ((RbOk ((MkCtrlState (true) (expected_model) (true) ((SomeTier (expected_tier))) (new_seq))))) (RbRejectThought))) (RbRejectModel)))) ])\n\nunfoldable pub expected_parked_thought : CtrlState → OptTier\nexpected_parked_thought st = (elim (st) [ MkCtrlState b2r_local34 b2r_local35 b2r_local36 b2r_local37 b2r_local38 ↦ (cond (b2r_local36) (b2r_local37) (NoTier)) ])\n\nunfoldable pub check_update_body : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome\ncheck_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (let b2r_local40 = (cond (has_thought) (((has_thought_opt) && ((opt_tier_eq (reported_thought) (thought))))) (true)) in (cond (((b2r_local39) && (b2r_local40))) ((DriftOk ((MkCtrlState (true) (model_id) (has_thought) (thought) (update_seq))))) (DriftDetected))))\n\nabbrev pub check_update_body_fits : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool\ncheck_update_body_fits has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (cond (has_thought) ((opt_tier_eq_fits (reported_thought) (thought))) (true)))\n\nunfoldable pub check_lane_update : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome\ncheck_lane_update lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])\n\nabbrev pub check_lane_update_fits : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool\ncheck_lane_update_fits lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])\n\nunfoldable pub check_turn_config_update : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome\ncheck_turn_config_update lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (StaleInvalidate) ((check_lane_update (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])\n\nabbrev pub check_turn_config_update_fits : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool\ncheck_turn_config_update_fits lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (true) ((check_lane_update_fits (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])\n\nunfoldable pub invalidate_controls : CtrlState → ℕ → CtrlState\ninvalidate_controls st next_seq = (elim (st) [ MkCtrlState b2r_local46 b2r_local47 b2r_local48 b2r_local49 b2r_local50 ↦ (MkCtrlState (false) (0) (false) (NoTier) (next_seq)) ])\n\nunfoldable pub provider_cost_is_unknown : ControlLane → Bool\nprovider_cost_is_unknown lane = (elim (lane) [ CtrlProvider ↦ true | CtrlSubscription ↦ true ])\n\nunfoldable pub rb_thought_cleared : ReadbackVerdict → Bool\nrb_thought_cleared v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (((not (b2r_local146))) && ((opt_tier_eq (b2r_local147) (NoTier)))) ]) | RbRejectModel ↦ false | RbRejectThought ↦ false ])\n\nabbrev pub rb_thought_cleared_fits : ReadbackVerdict → Bool\nrb_thought_cleared_fits v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (opt_tier_eq_fits (b2r_local147) (NoTier)) ]) | RbRejectModel ↦ true | RbRejectThought ↦ true ])\n"
  ] : List<&2, String>}:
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
  lazy_rgs(String.eq(s, "trlReady"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "trlProvider"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "trlSubscription"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_3(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "riftOk"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "riftDetected"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_10(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "inimal"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ed"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_9(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 76), _ => lazy_rgs(U32.is_eq(c, 72), _ => lazy_rgs(String.eq(r, "igh"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 76), _ => lazy_rgs(String.eq(r, "ow"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_10(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ff"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 88), _ => lazy_rgs(U32.is_eq(c, 85), _ => lazy_rgs(String.eq(r, "nknown"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 88), _ => lazy_rgs(String.eq(r, "High"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_8(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_9(c, r)

def rg_of_go_7(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_8(r), _ => None{})

def rg_of_n_6(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_7(c, r)

def rg_of_n_11(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "itNothing"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "itBareOnly"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "itTiersNoBare"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_5(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_6(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_11(r), _ => None{}))

def rg_of_n_4(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_5(c, r)

def rg_of_n_12(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "kTierMask"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [Free{}, Free{}, Free{}, Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "kCtrlState"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Whole{}], [Free{}, Whole{}, Free{}, Free{}, Whole{}], Free{}}}, _ => None{}))

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "oTier"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eedSetModel"), _ => Some{Rgs{[Whole{}], [Whole{}], Free{}}}, _ => lazy_rgs(String.eq(s, "eedSetThought"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => None{})))

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "Ok"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "RejectModel"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "RejectThought"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_15(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_eq(c, 98), _ => rg_of_n_16(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "jectUnsupportedThought"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_15(c, r)

def rg_of_n_17(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "omeTier"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "taleInvalidate"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_25(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_lt(c, 76), _ => lazy_rgs(U32.is_eq(c, 72), _ => lazy_rgs(String.eq(r, "igh"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 76), _ => lazy_rgs(String.eq(r, "ow"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 88), _ => lazy_rgs(U32.is_eq(c, 77), _ => lazy_rgs(String.eq(r, "ed"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 88), _ => lazy_rgs(String.eq(r, "High"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_25(c, r)

def rg_of_go_23(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_24(r), _ => None{})

def rg_of_n_22(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_23(c, r)

def rg_of_go_21(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_22(r), _ => None{})

def rg_of_n_20(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_21(c, r)

def rg_of_go_19(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_20(r), _ => None{})

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_n_38(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ane_update"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ane_update_fits"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_39(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "odel_then_thought"), _ => Some{Rgs{[Free{}, Whole{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "odel_then_thought_fits"), _ => Some{Rgs{[Free{}, Whole{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_40(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "urn_config_update"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urn_config_update_fits"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_41(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "pdate_body"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "pdate_body_fits"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_42(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ant"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ant_fits"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_37(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_38(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_39(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 117), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_40(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 119), _ => lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_41(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 119), _ => rg_of_n_42(r), _ => None{}))))

def rg_of_n_36(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_37(c, r)

def rg_of_go_35(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_36(r), _ => None{})

def rg_of_n_34(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_35(c, r)

def rg_of_go_33(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 107), _ => rg_of_n_34(r), _ => None{})

def rg_of_n_32(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_33(c, r)

def rg_of_go_31(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_32(r), _ => None{})

def rg_of_n_30(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_31(c, r)

def rg_of_go_29(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_30(r), _ => None{})

def rg_of_n_28(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_29(c, r)

def rg_of_go_27(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 104), _ => rg_of_n_28(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 108), _ => lazy_rgs(String.eq(r, "amp_tier"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_26(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_27(c, r)

def rg_of_n_43(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "amily_emit_policy"), _ => Some{Rgs{[Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_62(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "q"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "q_fits"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_63(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "o_nat"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "o_nat_fits"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_61(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_62(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_63(r), _ => None{}))

def rg_of_n_60(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_61(c, r)

def rg_of_go_59(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_60(r), _ => None{})

def rg_of_n_58(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_59(c, r)

def rg_of_go_57(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_58(r), _ => None{})

def rg_of_n_56(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_57(c, r)

def rg_of_go_55(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_56(r), _ => None{})

def rg_of_n_54(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_55(c, r)

def rg_of_go_53(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_54(r), _ => None{})

def rg_of_n_52(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_53(c, r)

def rg_of_go_51(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_52(r), _ => None{})

def rg_of_n_50(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_51(c, r)

def rg_of_go_49(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_50(r), _ => None{})

def rg_of_n_48(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_49(c, r)

def rg_of_go_47(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_48(r), _ => None{})

def rg_of_n_46(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_47(c, r)

def rg_of_go_45(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_46(r), _ => None{})

def rg_of_n_44(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_45(c, r)

def rg_of_n_90(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "pref"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "pref_fits"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "fits"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{})))

def rg_of_go_89(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_90(r), _ => None{})

def rg_of_n_88(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Free{}], [], Free{}}}
    case SCon{Chr{c}, r}: rg_of_go_89(c, r)

def rg_of_go_87(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_88(r), _ => None{})

def rg_of_n_86(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_87(c, r)

def rg_of_go_85(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_86(r), _ => None{})

def rg_of_n_84(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_85(c, r)

def rg_of_go_83(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_84(r), _ => None{})

def rg_of_n_82(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_83(c, r)

def rg_of_go_81(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_82(r), _ => None{})

def rg_of_n_80(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_81(c, r)

def rg_of_go_79(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_80(r), _ => None{})

def rg_of_n_78(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_79(c, r)

def rg_of_go_77(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_78(r), _ => None{})

def rg_of_n_76(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_77(c, r)

def rg_of_go_75(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_76(r), _ => None{})

def rg_of_n_74(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_75(c, r)

def rg_of_go_73(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_74(r), _ => None{})

def rg_of_n_72(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_73(c, r)

def rg_of_go_71(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_72(r), _ => None{})

def rg_of_n_70(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_71(c, r)

def rg_of_go_69(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_70(r), _ => None{})

def rg_of_n_68(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_69(c, r)

def rg_of_go_67(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_68(r), _ => None{})

def rg_of_n_66(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_67(c, r)

def rg_of_n_91(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eferred_tier"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ovider_cost_is_unknown"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_65(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 105), _ => lazy_rgs(String.eq(r, "ck_first_tier"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_66(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_91(r), _ => None{})))

def rg_of_n_64(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_65(c, r)

def rg_of_n_92(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "b_thought_cleared"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "b_thought_cleared_fits"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_103(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ask_has"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ask_count"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "ask_count_fits"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{})))

def rg_of_go_102(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "q"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_103(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "o_nat"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{})))

def rg_of_n_101(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_102(c, r)

def rg_of_go_100(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_101(r), _ => None{})

def rg_of_n_99(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_100(c, r)

def rg_of_go_98(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_99(r), _ => None{})

def rg_of_n_97(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_98(c, r)

def rg_of_go_96(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_97(r), _ => None{})

def rg_of_n_95(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_96(c, r)

def rg_of_go_94(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_95(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => lazy_rgs(String.eq(r, "ue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_93(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_94(c, r)

def rg_of_n_104(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "erify_model_readback"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "erify_thought_readback"), _ => Some{Rgs{[Free{}, Whole{}, Free{}, Free{}, Whole{}, Free{}, Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_lt(c, 68), _ => lazy_rgs(U32.is_eq(c, 67), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 68), _ => rg_of_n_3(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 69), _ => rg_of_n_4(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_12(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 78), _ => rg_of_n_13(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_14(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => rg_of_n_17(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 98), _ => lazy_rgs(U32.is_eq(c, 84), _ => rg_of_n_18(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 99), _ => lazy_rgs(U32.is_eq(c, 98), _ => lazy_rgs(String.eq(r, "ool_to_nat"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_26(r), _ => None{}))))), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "xpected_parked_thought"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_43(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 111), _ => lazy_rgs(U32.is_eq(c, 105), _ => lazy_rgs(String.eq(r, "nvalidate_controls"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_44(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_64(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_92(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "uc"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 118), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_93(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 118), _ => rg_of_n_104(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{}))))))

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
law data_count_Tier:
  {data_ctor_count(spec(), "Tier") == Some{4n} : Maybe<&2, Nat>}
def data_count_Tier():
  {==}

law ctor_sig_TierLow:
  {find_ctor(spec(), "Tier", "TierLow") == Some{CtorDecl{"TierLow", map_antt([]), antt_type(T_Tier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TierLow():
  {==}

law ctor_open_TierLow:
  {open(name("TierLow", [])) == Some{Open{"TierLow", []}} : Maybe<&2, Open>}
def ctor_open_TierLow():
  {==}

law ctor_sig_TierMed:
  {find_ctor(spec(), "Tier", "TierMed") == Some{CtorDecl{"TierMed", map_antt([]), antt_type(T_Tier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TierMed():
  {==}

law ctor_open_TierMed:
  {open(name("TierMed", [])) == Some{Open{"TierMed", []}} : Maybe<&2, Open>}
def ctor_open_TierMed():
  {==}

law ctor_sig_TierHigh:
  {find_ctor(spec(), "Tier", "TierHigh") == Some{CtorDecl{"TierHigh", map_antt([]), antt_type(T_Tier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TierHigh():
  {==}

law ctor_open_TierHigh:
  {open(name("TierHigh", [])) == Some{Open{"TierHigh", []}} : Maybe<&2, Open>}
def ctor_open_TierHigh():
  {==}

law ctor_sig_TierXHigh:
  {find_ctor(spec(), "Tier", "TierXHigh") == Some{CtorDecl{"TierXHigh", map_antt([]), antt_type(T_Tier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TierXHigh():
  {==}

law ctor_open_TierXHigh:
  {open(name("TierXHigh", [])) == Some{Open{"TierXHigh", []}} : Maybe<&2, Open>}
def ctor_open_TierXHigh():
  {==}

law data_roundtrip_Tier:
  for +x: K.Tier
  {apply_open(open(Ok{T_Tier{}, x})) == Ok{T_Tier{}, x} : Val}
def data_roundtrip_Tier(x):
  match x:
    case K.TierLow{}: {==}
    case K.TierMed{}: {==}
    case K.TierHigh{}: {==}
    case K.TierXHigh{}: {==}

law data_closed_Tier:
  for +x: K.Tier
  {ctor_in_data(spec(), "Tier", open_name(open(Ok{T_Tier{}, x}))) == True{} : Bool}
def data_closed_Tier(x):
  match x:
    case K.TierLow{}: {==}
    case K.TierMed{}: {==}
    case K.TierHigh{}: {==}
    case K.TierXHigh{}: {==}

law data_count_OptTier:
  {data_ctor_count(spec(), "OptTier") == Some{2n} : Maybe<&2, Nat>}
def data_count_OptTier():
  {==}

law ctor_sig_NoTier:
  {find_ctor(spec(), "OptTier", "NoTier") == Some{CtorDecl{"NoTier", map_antt([]), antt_type(T_OptTier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoTier():
  {==}

law ctor_open_NoTier:
  {open(name("NoTier", [])) == Some{Open{"NoTier", []}} : Maybe<&2, Open>}
def ctor_open_NoTier():
  {==}

law ctor_sig_SomeTier:
  {find_ctor(spec(), "OptTier", "SomeTier") == Some{CtorDecl{"SomeTier", map_antt([T_Tier{}]), antt_type(T_OptTier{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_SomeTier():
  {==}

law ctor_open_SomeTier:
  for +a0: K.Tier
  {open(name("SomeTier", [Ok{T_Tier{}, a0}])) == Some{Open{"SomeTier", [Ok{T_Tier{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_SomeTier(a0):
  {==}

law data_roundtrip_OptTier:
  for +x: K.OptTier
  {apply_open(open(Ok{T_OptTier{}, x})) == Ok{T_OptTier{}, x} : Val}
def data_roundtrip_OptTier(x):
  match x:
    case K.NoTier{}: {==}
    case K.SomeTier{a0}: {==}

law data_closed_OptTier:
  for +x: K.OptTier
  {ctor_in_data(spec(), "OptTier", open_name(open(Ok{T_OptTier{}, x}))) == True{} : Bool}
def data_closed_OptTier(x):
  match x:
    case K.NoTier{}: {==}
    case K.SomeTier{a0}: {==}

law data_count_TierMask:
  {data_ctor_count(spec(), "TierMask") == Some{1n} : Maybe<&2, Nat>}
def data_count_TierMask():
  {==}

law ctor_sig_MkTierMask:
  {find_ctor(spec(), "TierMask", "MkTierMask") == Some{CtorDecl{"MkTierMask", map_antt([Boo{}, Boo{}, Boo{}, Boo{}]), antt_type(T_TierMask{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkTierMask():
  {==}

law ctor_open_MkTierMask:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  {open(name("MkTierMask", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}])) == Some{Open{"MkTierMask", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}]}} : Maybe<&2, Open>}
def ctor_open_MkTierMask(a0, a1, a2, a3):
  {==}

law data_roundtrip_TierMask:
  for +x: K.TierMask
  {apply_open(open(Ok{T_TierMask{}, x})) == Ok{T_TierMask{}, x} : Val}
def data_roundtrip_TierMask(x):
  match x:
    case K.MkTierMask{a0, a1, a2, a3}: {==}

law data_closed_TierMask:
  for +x: K.TierMask
  {ctor_in_data(spec(), "TierMask", open_name(open(Ok{T_TierMask{}, x}))) == True{} : Bool}
def data_closed_TierMask(x):
  match x:
    case K.MkTierMask{a0, a1, a2, a3}: {==}

law data_count_FamilyPolicy:
  {data_ctor_count(spec(), "FamilyPolicy") == Some{3n} : Maybe<&2, Nat>}
def data_count_FamilyPolicy():
  {==}

law ctor_sig_EmitNothing:
  {find_ctor(spec(), "FamilyPolicy", "EmitNothing") == Some{CtorDecl{"EmitNothing", map_antt([]), antt_type(T_FamilyPolicy{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EmitNothing():
  {==}

law ctor_open_EmitNothing:
  {open(name("EmitNothing", [])) == Some{Open{"EmitNothing", []}} : Maybe<&2, Open>}
def ctor_open_EmitNothing():
  {==}

law ctor_sig_EmitBareOnly:
  {find_ctor(spec(), "FamilyPolicy", "EmitBareOnly") == Some{CtorDecl{"EmitBareOnly", map_antt([]), antt_type(T_FamilyPolicy{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EmitBareOnly():
  {==}

law ctor_open_EmitBareOnly:
  {open(name("EmitBareOnly", [])) == Some{Open{"EmitBareOnly", []}} : Maybe<&2, Open>}
def ctor_open_EmitBareOnly():
  {==}

law ctor_sig_EmitTiersNoBare:
  {find_ctor(spec(), "FamilyPolicy", "EmitTiersNoBare") == Some{CtorDecl{"EmitTiersNoBare", map_antt([]), antt_type(T_FamilyPolicy{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EmitTiersNoBare():
  {==}

law ctor_open_EmitTiersNoBare:
  {open(name("EmitTiersNoBare", [])) == Some{Open{"EmitTiersNoBare", []}} : Maybe<&2, Open>}
def ctor_open_EmitTiersNoBare():
  {==}

law data_roundtrip_FamilyPolicy:
  for +x: K.FamilyPolicy
  {apply_open(open(Ok{T_FamilyPolicy{}, x})) == Ok{T_FamilyPolicy{}, x} : Val}
def data_roundtrip_FamilyPolicy(x):
  match x:
    case K.EmitNothing{}: {==}
    case K.EmitBareOnly{}: {==}
    case K.EmitTiersNoBare{}: {==}

law data_closed_FamilyPolicy:
  for +x: K.FamilyPolicy
  {ctor_in_data(spec(), "FamilyPolicy", open_name(open(Ok{T_FamilyPolicy{}, x}))) == True{} : Bool}
def data_closed_FamilyPolicy(x):
  match x:
    case K.EmitNothing{}: {==}
    case K.EmitBareOnly{}: {==}
    case K.EmitTiersNoBare{}: {==}

law data_count_EffortReq:
  {data_ctor_count(spec(), "EffortReq") == Some{8n} : Maybe<&2, Nat>}
def data_count_EffortReq():
  {==}

law ctor_sig_EffNone:
  {find_ctor(spec(), "EffortReq", "EffNone") == Some{CtorDecl{"EffNone", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffNone():
  {==}

law ctor_open_EffNone:
  {open(name("EffNone", [])) == Some{Open{"EffNone", []}} : Maybe<&2, Open>}
def ctor_open_EffNone():
  {==}

law ctor_sig_EffOff:
  {find_ctor(spec(), "EffortReq", "EffOff") == Some{CtorDecl{"EffOff", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffOff():
  {==}

law ctor_open_EffOff:
  {open(name("EffOff", [])) == Some{Open{"EffOff", []}} : Maybe<&2, Open>}
def ctor_open_EffOff():
  {==}

law ctor_sig_EffMinimal:
  {find_ctor(spec(), "EffortReq", "EffMinimal") == Some{CtorDecl{"EffMinimal", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffMinimal():
  {==}

law ctor_open_EffMinimal:
  {open(name("EffMinimal", [])) == Some{Open{"EffMinimal", []}} : Maybe<&2, Open>}
def ctor_open_EffMinimal():
  {==}

law ctor_sig_EffLow:
  {find_ctor(spec(), "EffortReq", "EffLow") == Some{CtorDecl{"EffLow", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffLow():
  {==}

law ctor_open_EffLow:
  {open(name("EffLow", [])) == Some{Open{"EffLow", []}} : Maybe<&2, Open>}
def ctor_open_EffLow():
  {==}

law ctor_sig_EffMed:
  {find_ctor(spec(), "EffortReq", "EffMed") == Some{CtorDecl{"EffMed", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffMed():
  {==}

law ctor_open_EffMed:
  {open(name("EffMed", [])) == Some{Open{"EffMed", []}} : Maybe<&2, Open>}
def ctor_open_EffMed():
  {==}

law ctor_sig_EffHigh:
  {find_ctor(spec(), "EffortReq", "EffHigh") == Some{CtorDecl{"EffHigh", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffHigh():
  {==}

law ctor_open_EffHigh:
  {open(name("EffHigh", [])) == Some{Open{"EffHigh", []}} : Maybe<&2, Open>}
def ctor_open_EffHigh():
  {==}

law ctor_sig_EffXHigh:
  {find_ctor(spec(), "EffortReq", "EffXHigh") == Some{CtorDecl{"EffXHigh", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffXHigh():
  {==}

law ctor_open_EffXHigh:
  {open(name("EffXHigh", [])) == Some{Open{"EffXHigh", []}} : Maybe<&2, Open>}
def ctor_open_EffXHigh():
  {==}

law ctor_sig_EffUnknown:
  {find_ctor(spec(), "EffortReq", "EffUnknown") == Some{CtorDecl{"EffUnknown", map_antt([]), antt_type(T_EffortReq{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EffUnknown():
  {==}

law ctor_open_EffUnknown:
  {open(name("EffUnknown", [])) == Some{Open{"EffUnknown", []}} : Maybe<&2, Open>}
def ctor_open_EffUnknown():
  {==}

law data_roundtrip_EffortReq:
  for +x: K.EffortReq
  {apply_open(open(Ok{T_EffortReq{}, x})) == Ok{T_EffortReq{}, x} : Val}
def data_roundtrip_EffortReq(x):
  match x:
    case K.EffNone{}: {==}
    case K.EffOff{}: {==}
    case K.EffMinimal{}: {==}
    case K.EffLow{}: {==}
    case K.EffMed{}: {==}
    case K.EffHigh{}: {==}
    case K.EffXHigh{}: {==}
    case K.EffUnknown{}: {==}

law data_closed_EffortReq:
  for +x: K.EffortReq
  {ctor_in_data(spec(), "EffortReq", open_name(open(Ok{T_EffortReq{}, x}))) == True{} : Bool}
def data_closed_EffortReq(x):
  match x:
    case K.EffNone{}: {==}
    case K.EffOff{}: {==}
    case K.EffMinimal{}: {==}
    case K.EffLow{}: {==}
    case K.EffMed{}: {==}
    case K.EffHigh{}: {==}
    case K.EffXHigh{}: {==}
    case K.EffUnknown{}: {==}

def typed_NeedSetModel(x0: rg_type(rg_at(rg_fields("NeedSetModel"), 0n), Nat)) -> K.ReconfigPlan:
  K.NeedSetModel{x0}

law data_count_ReconfigPlan:
  {data_ctor_count(spec(), "ReconfigPlan") == Some{4n} : Maybe<&2, Nat>}
def data_count_ReconfigPlan():
  {==}

law ctor_sig_CtrlReady:
  {find_ctor(spec(), "ReconfigPlan", "CtrlReady") == Some{CtorDecl{"CtrlReady", map_antt([]), antt_type(T_ReconfigPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CtrlReady():
  {==}

law ctor_open_CtrlReady:
  {open(name("CtrlReady", [])) == Some{Open{"CtrlReady", []}} : Maybe<&2, Open>}
def ctor_open_CtrlReady():
  {==}

law ctor_sig_NeedSetModel:
  {find_ctor(spec(), "ReconfigPlan", "NeedSetModel") == Some{CtorDecl{"NeedSetModel", map_antt([Num{}]), antt_type(T_ReconfigPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NeedSetModel():
  {==}

law ctor_open_NeedSetModel:
  for +a0: Nat
  {open(name("NeedSetModel", [Ok{Num{}, a0}])) == Some{Open{"NeedSetModel", [Ok{Num{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_NeedSetModel(a0):
  {==}

law ctor_sig_NeedSetThought:
  {find_ctor(spec(), "ReconfigPlan", "NeedSetThought") == Some{CtorDecl{"NeedSetThought", map_antt([T_Tier{}]), antt_type(T_ReconfigPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NeedSetThought():
  {==}

law ctor_open_NeedSetThought:
  for +a0: K.Tier
  {open(name("NeedSetThought", [Ok{T_Tier{}, a0}])) == Some{Open{"NeedSetThought", [Ok{T_Tier{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_NeedSetThought(a0):
  {==}

law ctor_sig_RejectUnsupportedThought:
  {find_ctor(spec(), "ReconfigPlan", "RejectUnsupportedThought") == Some{CtorDecl{"RejectUnsupportedThought", map_antt([T_Tier{}]), antt_type(T_ReconfigPlan{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RejectUnsupportedThought():
  {==}

law ctor_open_RejectUnsupportedThought:
  for +a0: K.Tier
  {open(name("RejectUnsupportedThought", [Ok{T_Tier{}, a0}])) == Some{Open{"RejectUnsupportedThought", [Ok{T_Tier{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_RejectUnsupportedThought(a0):
  {==}

law data_roundtrip_ReconfigPlan:
  for +x: K.ReconfigPlan
  {apply_open(open(Ok{T_ReconfigPlan{}, x})) == Ok{T_ReconfigPlan{}, x} : Val}
def data_roundtrip_ReconfigPlan(x):
  match x:
    case K.CtrlReady{}: {==}
    case K.NeedSetModel{a0}: {==}
    case K.NeedSetThought{a0}: {==}
    case K.RejectUnsupportedThought{a0}: {==}

law data_closed_ReconfigPlan:
  for +x: K.ReconfigPlan
  {ctor_in_data(spec(), "ReconfigPlan", open_name(open(Ok{T_ReconfigPlan{}, x}))) == True{} : Bool}
def data_closed_ReconfigPlan(x):
  match x:
    case K.CtrlReady{}: {==}
    case K.NeedSetModel{a0}: {==}
    case K.NeedSetThought{a0}: {==}
    case K.RejectUnsupportedThought{a0}: {==}

def typed_MkCtrlState(x0: rg_type(rg_at(rg_fields("MkCtrlState"), 0n), Bool), x1: rg_type(rg_at(rg_fields("MkCtrlState"), 1n), Nat), x2: rg_type(rg_at(rg_fields("MkCtrlState"), 2n), Bool), x3: rg_type(rg_at(rg_fields("MkCtrlState"), 3n), K.OptTier), x4: rg_type(rg_at(rg_fields("MkCtrlState"), 4n), Nat)) -> K.CtrlState:
  K.MkCtrlState{x0, x1, x2, x3, x4}

law data_count_CtrlState:
  {data_ctor_count(spec(), "CtrlState") == Some{1n} : Maybe<&2, Nat>}
def data_count_CtrlState():
  {==}

law ctor_sig_MkCtrlState:
  {find_ctor(spec(), "CtrlState", "MkCtrlState") == Some{CtorDecl{"MkCtrlState", map_antt([Boo{}, Num{}, Boo{}, T_OptTier{}, Num{}]), antt_type(T_CtrlState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkCtrlState():
  {==}

law ctor_open_MkCtrlState:
  for +a0: Bool
  for +a1: Nat
  for +a2: Bool
  for +a3: K.OptTier
  for +a4: Nat
  {open(name("MkCtrlState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}, Ok{T_OptTier{}, a3}, Ok{Num{}, a4}])) == Some{Open{"MkCtrlState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}, Ok{T_OptTier{}, a3}, Ok{Num{}, a4}]}} : Maybe<&2, Open>}
def ctor_open_MkCtrlState(a0, a1, a2, a3, a4):
  {==}

law data_roundtrip_CtrlState:
  for +x: K.CtrlState
  {apply_open(open(Ok{T_CtrlState{}, x})) == Ok{T_CtrlState{}, x} : Val}
def data_roundtrip_CtrlState(x):
  match x:
    case K.MkCtrlState{a0, a1, a2, a3, a4}: {==}

law data_closed_CtrlState:
  for +x: K.CtrlState
  {ctor_in_data(spec(), "CtrlState", open_name(open(Ok{T_CtrlState{}, x}))) == True{} : Bool}
def data_closed_CtrlState(x):
  match x:
    case K.MkCtrlState{a0, a1, a2, a3, a4}: {==}

law data_count_ReadbackVerdict:
  {data_ctor_count(spec(), "ReadbackVerdict") == Some{3n} : Maybe<&2, Nat>}
def data_count_ReadbackVerdict():
  {==}

law ctor_sig_RbOk:
  {find_ctor(spec(), "ReadbackVerdict", "RbOk") == Some{CtorDecl{"RbOk", map_antt([T_CtrlState{}]), antt_type(T_ReadbackVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RbOk():
  {==}

law ctor_open_RbOk:
  for +a0: K.CtrlState
  {open(name("RbOk", [Ok{T_CtrlState{}, a0}])) == Some{Open{"RbOk", [Ok{T_CtrlState{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_RbOk(a0):
  {==}

law ctor_sig_RbRejectModel:
  {find_ctor(spec(), "ReadbackVerdict", "RbRejectModel") == Some{CtorDecl{"RbRejectModel", map_antt([]), antt_type(T_ReadbackVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RbRejectModel():
  {==}

law ctor_open_RbRejectModel:
  {open(name("RbRejectModel", [])) == Some{Open{"RbRejectModel", []}} : Maybe<&2, Open>}
def ctor_open_RbRejectModel():
  {==}

law ctor_sig_RbRejectThought:
  {find_ctor(spec(), "ReadbackVerdict", "RbRejectThought") == Some{CtorDecl{"RbRejectThought", map_antt([]), antt_type(T_ReadbackVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RbRejectThought():
  {==}

law ctor_open_RbRejectThought:
  {open(name("RbRejectThought", [])) == Some{Open{"RbRejectThought", []}} : Maybe<&2, Open>}
def ctor_open_RbRejectThought():
  {==}

law data_roundtrip_ReadbackVerdict:
  for +x: K.ReadbackVerdict
  {apply_open(open(Ok{T_ReadbackVerdict{}, x})) == Ok{T_ReadbackVerdict{}, x} : Val}
def data_roundtrip_ReadbackVerdict(x):
  match x:
    case K.RbOk{a0}: {==}
    case K.RbRejectModel{}: {==}
    case K.RbRejectThought{}: {==}

law data_closed_ReadbackVerdict:
  for +x: K.ReadbackVerdict
  {ctor_in_data(spec(), "ReadbackVerdict", open_name(open(Ok{T_ReadbackVerdict{}, x}))) == True{} : Bool}
def data_closed_ReadbackVerdict(x):
  match x:
    case K.RbOk{a0}: {==}
    case K.RbRejectModel{}: {==}
    case K.RbRejectThought{}: {==}

law data_count_DriftOutcome:
  {data_ctor_count(spec(), "DriftOutcome") == Some{3n} : Maybe<&2, Nat>}
def data_count_DriftOutcome():
  {==}

law ctor_sig_DriftOk:
  {find_ctor(spec(), "DriftOutcome", "DriftOk") == Some{CtorDecl{"DriftOk", map_antt([T_CtrlState{}]), antt_type(T_DriftOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DriftOk():
  {==}

law ctor_open_DriftOk:
  for +a0: K.CtrlState
  {open(name("DriftOk", [Ok{T_CtrlState{}, a0}])) == Some{Open{"DriftOk", [Ok{T_CtrlState{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_DriftOk(a0):
  {==}

law ctor_sig_DriftDetected:
  {find_ctor(spec(), "DriftOutcome", "DriftDetected") == Some{CtorDecl{"DriftDetected", map_antt([]), antt_type(T_DriftOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DriftDetected():
  {==}

law ctor_open_DriftDetected:
  {open(name("DriftDetected", [])) == Some{Open{"DriftDetected", []}} : Maybe<&2, Open>}
def ctor_open_DriftDetected():
  {==}

law ctor_sig_StaleInvalidate:
  {find_ctor(spec(), "DriftOutcome", "StaleInvalidate") == Some{CtorDecl{"StaleInvalidate", map_antt([]), antt_type(T_DriftOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_StaleInvalidate():
  {==}

law ctor_open_StaleInvalidate:
  {open(name("StaleInvalidate", [])) == Some{Open{"StaleInvalidate", []}} : Maybe<&2, Open>}
def ctor_open_StaleInvalidate():
  {==}

law data_roundtrip_DriftOutcome:
  for +x: K.DriftOutcome
  {apply_open(open(Ok{T_DriftOutcome{}, x})) == Ok{T_DriftOutcome{}, x} : Val}
def data_roundtrip_DriftOutcome(x):
  match x:
    case K.DriftOk{a0}: {==}
    case K.DriftDetected{}: {==}
    case K.StaleInvalidate{}: {==}

law data_closed_DriftOutcome:
  for +x: K.DriftOutcome
  {ctor_in_data(spec(), "DriftOutcome", open_name(open(Ok{T_DriftOutcome{}, x}))) == True{} : Bool}
def data_closed_DriftOutcome(x):
  match x:
    case K.DriftOk{a0}: {==}
    case K.DriftDetected{}: {==}
    case K.StaleInvalidate{}: {==}

law data_count_ControlLane:
  {data_ctor_count(spec(), "ControlLane") == Some{2n} : Maybe<&2, Nat>}
def data_count_ControlLane():
  {==}

law ctor_sig_CtrlProvider:
  {find_ctor(spec(), "ControlLane", "CtrlProvider") == Some{CtorDecl{"CtrlProvider", map_antt([]), antt_type(T_ControlLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CtrlProvider():
  {==}

law ctor_open_CtrlProvider:
  {open(name("CtrlProvider", [])) == Some{Open{"CtrlProvider", []}} : Maybe<&2, Open>}
def ctor_open_CtrlProvider():
  {==}

law ctor_sig_CtrlSubscription:
  {find_ctor(spec(), "ControlLane", "CtrlSubscription") == Some{CtorDecl{"CtrlSubscription", map_antt([]), antt_type(T_ControlLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CtrlSubscription():
  {==}

law ctor_open_CtrlSubscription:
  {open(name("CtrlSubscription", [])) == Some{Open{"CtrlSubscription", []}} : Maybe<&2, Open>}
def ctor_open_CtrlSubscription():
  {==}

law data_roundtrip_ControlLane:
  for +x: K.ControlLane
  {apply_open(open(Ok{T_ControlLane{}, x})) == Ok{T_ControlLane{}, x} : Val}
def data_roundtrip_ControlLane(x):
  match x:
    case K.CtrlProvider{}: {==}
    case K.CtrlSubscription{}: {==}

law data_closed_ControlLane:
  for +x: K.ControlLane
  {ctor_in_data(spec(), "ControlLane", open_name(open(Ok{T_ControlLane{}, x}))) == True{} : Bool}
def data_closed_ControlLane(x):
  match x:
    case K.CtrlProvider{}: {==}
    case K.CtrlSubscription{}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_tier_to_nat() -> SigTy:
  SigTy{[T_Tier{}], Num{}}

law sig_match_tier_to_nat:
  {def_sig(spec(), "tier_to_nat") == Some{antt_sig(sig_tier_to_nat())} : Maybe<&2, List<&2, String>>}
def sig_match_tier_to_nat():
  {==}

law def_eqs_tier_to_nat:
  {def_eqs(spec(), "tier_to_nat") == d_tier_to_nat() : List<&2, Eq>}
def def_eqs_tier_to_nat():
  {==}

def sig_type_tier_to_nat() -> fn_type(sig_tier_to_nat()):
  a0 => K.tier_to_nat(a0)

def typed_tier_to_nat(a0: rg_type(rg_at(rg_needs("tier_to_nat"), 0n), K.Tier)) -> rg_type(rg_gives("tier_to_nat"), Nat):
  K.tier_to_nat(a0)

law mean_tier_to_nat:
  for +a0: K.Tier
  {run(d_tier_to_nat(), "tier_to_nat", [Ok{T_Tier{}, a0}]) == Ok{Num{}, K.tier_to_nat(a0)} : Val}
def mean_tier_to_nat(a0):
  match a0:
    case K.TierLow{}:
      {==}
    case K.TierMed{}:
      {==}
    case K.TierHigh{}:
      {==}
    case K.TierXHigh{}:
      {==}

def sig_tier_eq() -> SigTy:
  SigTy{[T_Tier{}, T_Tier{}], Boo{}}

law sig_match_tier_eq:
  {def_sig(spec(), "tier_eq") == Some{antt_sig(sig_tier_eq())} : Maybe<&2, List<&2, String>>}
def sig_match_tier_eq():
  {==}

law def_eqs_tier_eq:
  {def_eqs(spec(), "tier_eq") == d_tier_eq() : List<&2, Eq>}
def def_eqs_tier_eq():
  {==}

def sig_type_tier_eq() -> fn_type(sig_tier_eq()):
  a0 => a1 => K.tier_eq(a0, a1)

law mean_tier_eq:
  for +a0: K.Tier
  for +a1: K.Tier
  {run(d_tier_eq(), "tier_eq", [Ok{T_Tier{}, a1}, Ok{T_Tier{}, a0}]) == Ok{Boo{}, K.tier_eq(a0, a1)} : Val}
def mean_tier_eq(a0, a1):
  match a0 a1:
    case +a +b:
      {==}

def sig_opt_tier_to_nat() -> SigTy:
  SigTy{[T_OptTier{}], Num{}}

law sig_match_opt_tier_to_nat:
  {def_sig(spec(), "opt_tier_to_nat") == Some{antt_sig(sig_opt_tier_to_nat())} : Maybe<&2, List<&2, String>>}
def sig_match_opt_tier_to_nat():
  {==}

law def_eqs_opt_tier_to_nat:
  {def_eqs(spec(), "opt_tier_to_nat") == d_opt_tier_to_nat() : List<&2, Eq>}
def def_eqs_opt_tier_to_nat():
  {==}

def sig_type_opt_tier_to_nat() -> fn_type(sig_opt_tier_to_nat()):
  a0 => K.opt_tier_to_nat(a0)

def typed_opt_tier_to_nat(a0: rg_type(rg_at(rg_needs("opt_tier_to_nat"), 0n), K.OptTier)) -> rg_type(rg_gives("opt_tier_to_nat"), Nat):
  K.opt_tier_to_nat(a0)

law mean_opt_tier_to_nat:
  for +a0: K.OptTier
  {run(d_opt_tier_to_nat(), "opt_tier_to_nat", [Ok{T_OptTier{}, a0}]) == Ok{Num{}, K.opt_tier_to_nat(a0)} : Val}
def mean_opt_tier_to_nat(a0):
  match a0:
    case K.NoTier{}:
      {==}
    case K.SomeTier{+v0}:
      trans(Val, run(d_opt_tier_to_nat(), "opt_tier_to_nat", [Ok{T_OptTier{}, K.SomeTier{v0}}]), Ok{Num{}, Nat.add(K.tier_to_nat(v0), 1n)}, Ok{Num{}, K.opt_tier_to_nat(K.SomeTier{v0})}, {==}, (%succ(K.tier_to_nat(v0)) : {Ok{Num{}, Nat.add(K.tier_to_nat(v0), 1n)} == Ok{Num{}, _} : Val}; {==}))

def sig_opt_tier_eq() -> SigTy:
  SigTy{[T_OptTier{}, T_OptTier{}], Boo{}}

law sig_match_opt_tier_eq:
  {def_sig(spec(), "opt_tier_eq") == Some{antt_sig(sig_opt_tier_eq())} : Maybe<&2, List<&2, String>>}
def sig_match_opt_tier_eq():
  {==}

law def_eqs_opt_tier_eq:
  {def_eqs(spec(), "opt_tier_eq") == d_opt_tier_eq() : List<&2, Eq>}
def def_eqs_opt_tier_eq():
  {==}

def sig_type_opt_tier_eq() -> fn_type(sig_opt_tier_eq()):
  a0 => a1 => K.opt_tier_eq(a0, a1)

law mean_opt_tier_eq:
  for +a0: K.OptTier
  for +a1: K.OptTier
  {run(d_opt_tier_eq(), "opt_tier_eq", [Ok{T_OptTier{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{Boo{}, K.opt_tier_eq(a0, a1)} : Val}
def mean_opt_tier_eq(a0, a1):
  match a0 a1:
    case +a +b:
      {==}

def sig_bool_to_nat() -> SigTy:
  SigTy{[Boo{}], Num{}}

law sig_match_bool_to_nat:
  {def_sig(spec(), "bool_to_nat") == Some{antt_sig(sig_bool_to_nat())} : Maybe<&2, List<&2, String>>}
def sig_match_bool_to_nat():
  {==}

law def_eqs_bool_to_nat:
  {def_eqs(spec(), "bool_to_nat") == d_bool_to_nat() : List<&2, Eq>}
def def_eqs_bool_to_nat():
  {==}

def sig_type_bool_to_nat() -> fn_type(sig_bool_to_nat()):
  a0 => K.bool_to_nat(a0)

def typed_bool_to_nat(a0: rg_type(rg_at(rg_needs("bool_to_nat"), 0n), Bool)) -> rg_type(rg_gives("bool_to_nat"), Nat):
  K.bool_to_nat(a0)

law mean_bool_to_nat:
  for +a0: Bool
  {run(d_bool_to_nat(), "bool_to_nat", [Ok{Boo{}, a0}]) == Ok{Num{}, K.bool_to_nat(a0)} : Val}
def mean_bool_to_nat(a0):
  match a0:
    case True{}:
      {==}
    case False{}:
      {==}

def sig_tier_mask_has() -> SigTy:
  SigTy{[T_TierMask{}, T_Tier{}], Boo{}}

law sig_match_tier_mask_has:
  {def_sig(spec(), "tier_mask_has") == Some{antt_sig(sig_tier_mask_has())} : Maybe<&2, List<&2, String>>}
def sig_match_tier_mask_has():
  {==}

law def_eqs_tier_mask_has:
  {def_eqs(spec(), "tier_mask_has") == d_tier_mask_has() : List<&2, Eq>}
def def_eqs_tier_mask_has():
  {==}

def sig_type_tier_mask_has() -> fn_type(sig_tier_mask_has()):
  a0 => a1 => K.tier_mask_has(a0, a1)

law mean_tier_mask_has:
  for +a0: K.TierMask
  for +a1: K.Tier
  {run(d_tier_mask_has(), "tier_mask_has", [Ok{T_Tier{}, a1}, Ok{T_TierMask{}, a0}]) == Ok{Boo{}, K.tier_mask_has(a0, a1)} : Val}
def mean_tier_mask_has(a0, a1):
  match a0 a1:
    case K.MkTierMask{+v0, +v1, +v2, +v3} K.TierLow{}:
      {==}
    case K.MkTierMask{+v0, +v1, +v2, +v3} K.TierMed{}:
      {==}
    case K.MkTierMask{+v0, +v1, +v2, +v3} K.TierHigh{}:
      {==}
    case K.MkTierMask{+v0, +v1, +v2, +v3} K.TierXHigh{}:
      {==}

def sig_tier_mask_count() -> SigTy:
  SigTy{[T_TierMask{}], Num{}}

law sig_match_tier_mask_count:
  {def_sig(spec(), "tier_mask_count") == Some{antt_sig(sig_tier_mask_count())} : Maybe<&2, List<&2, String>>}
def sig_match_tier_mask_count():
  {==}

law def_eqs_tier_mask_count:
  {def_eqs(spec(), "tier_mask_count") == d_tier_mask_count() : List<&2, Eq>}
def def_eqs_tier_mask_count():
  {==}

def sig_type_tier_mask_count() -> fn_type(sig_tier_mask_count()):
  a0 => K.tier_mask_count(a0)

def typed_tier_mask_count(a0: rg_type(rg_at(rg_needs("tier_mask_count"), 0n), K.TierMask)) -> rg_type(rg_gives("tier_mask_count"), Nat):
  K.tier_mask_count(a0)

law mean_tier_mask_count:
  for +a0: K.TierMask
  {run(d_tier_mask_count(), "tier_mask_count", [Ok{T_TierMask{}, a0}]) == Ok{Num{}, K.tier_mask_count(a0)} : Val}
def mean_tier_mask_count(a0):
  match a0:
    case K.MkTierMask{+v0, +v1, +v2, +v3}:
      {==}

def sig_family_emit_policy() -> SigTy:
  SigTy{[Num{}], T_FamilyPolicy{}}

law sig_match_family_emit_policy:
  {def_sig(spec(), "family_emit_policy") == Some{antt_sig(sig_family_emit_policy())} : Maybe<&2, List<&2, String>>}
def sig_match_family_emit_policy():
  {==}

law def_eqs_family_emit_policy:
  {def_eqs(spec(), "family_emit_policy") == d_family_emit_policy() : List<&2, Eq>}
def def_eqs_family_emit_policy():
  {==}

def sig_type_family_emit_policy() -> fn_type(sig_family_emit_policy()):
  a0 => K.family_emit_policy(a0)

def typed_family_emit_policy(a0: rg_type(rg_at(rg_needs("family_emit_policy"), 0n), Nat)) -> rg_type(rg_gives("family_emit_policy"), K.FamilyPolicy):
  K.family_emit_policy(a0)

law mean_family_emit_policy:
  for +a0: Nat
  {run(d_family_emit_policy(), "family_emit_policy", [Ok{Num{}, a0}]) == Ok{T_FamilyPolicy{}, K.family_emit_policy(a0)} : Val}
def mean_family_emit_policy(a0):
  match a0:
    case Zero{}:
      {==}
    case Succ{Zero{}}:
      {==}
    case Succ{Succ{+v0}}:
      {==}

def sig_preferred_tier() -> SigTy:
  SigTy{[T_EffortReq{}], T_OptTier{}}

law sig_match_preferred_tier:
  {def_sig(spec(), "preferred_tier") == Some{antt_sig(sig_preferred_tier())} : Maybe<&2, List<&2, String>>}
def sig_match_preferred_tier():
  {==}

law def_eqs_preferred_tier:
  {def_eqs(spec(), "preferred_tier") == d_preferred_tier() : List<&2, Eq>}
def def_eqs_preferred_tier():
  {==}

def sig_type_preferred_tier() -> fn_type(sig_preferred_tier()):
  a0 => K.preferred_tier(a0)

law mean_preferred_tier:
  for +a0: K.EffortReq
  {run(d_preferred_tier(), "preferred_tier", [Ok{T_EffortReq{}, a0}]) == Ok{T_OptTier{}, K.preferred_tier(a0)} : Val}
def mean_preferred_tier(a0):
  match a0:
    case K.EffNone{}:
      {==}
    case K.EffOff{}:
      {==}
    case K.EffMinimal{}:
      {==}
    case K.EffLow{}:
      {==}
    case K.EffMed{}:
      {==}
    case K.EffHigh{}:
      {==}
    case K.EffXHigh{}:
      {==}
    case K.EffUnknown{}:
      {==}

def sig_pick_first_tier() -> SigTy:
  SigTy{[T_TierMask{}, T_Tier{}, T_Tier{}, T_Tier{}, T_Tier{}], T_OptTier{}}

law sig_match_pick_first_tier:
  {def_sig(spec(), "pick_first_tier") == Some{antt_sig(sig_pick_first_tier())} : Maybe<&2, List<&2, String>>}
def sig_match_pick_first_tier():
  {==}

law def_eqs_pick_first_tier:
  {def_eqs(spec(), "pick_first_tier") == d_pick_first_tier() : List<&2, Eq>}
def def_eqs_pick_first_tier():
  {==}

def sig_type_pick_first_tier() -> fn_type(sig_pick_first_tier()):
  a0 => a1 => a2 => a3 => a4 => K.pick_first_tier(a0, a1, a2, a3, a4)

law mean_pick_first_tier:
  for +a0: K.TierMask
  for +a1: K.Tier
  for +a2: K.Tier
  for +a3: K.Tier
  for +a4: K.Tier
  {run(d_pick_first_tier(), "pick_first_tier", [Ok{T_Tier{}, a4}, Ok{T_Tier{}, a3}, Ok{T_Tier{}, a2}, Ok{T_Tier{}, a1}, Ok{T_TierMask{}, a0}]) == Ok{T_OptTier{}, K.pick_first_tier(a0, a1, a2, a3, a4)} : Val}
def mean_pick_first_tier(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +mask +t1 +t2 +t3 +t4:
      {==}

def sig_clamp_tier() -> SigTy:
  SigTy{[T_TierMask{}, T_Tier{}], T_OptTier{}}

law sig_match_clamp_tier:
  {def_sig(spec(), "clamp_tier") == Some{antt_sig(sig_clamp_tier())} : Maybe<&2, List<&2, String>>}
def sig_match_clamp_tier():
  {==}

law def_eqs_clamp_tier:
  {def_eqs(spec(), "clamp_tier") == d_clamp_tier() : List<&2, Eq>}
def def_eqs_clamp_tier():
  {==}

def sig_type_clamp_tier() -> fn_type(sig_clamp_tier()):
  a0 => a1 => K.clamp_tier(a0, a1)

law mean_clamp_tier:
  for +a0: K.TierMask
  for +a1: K.Tier
  {run(d_clamp_tier(), "clamp_tier", [Ok{T_Tier{}, a1}, Ok{T_TierMask{}, a0}]) == Ok{T_OptTier{}, K.clamp_tier(a0, a1)} : Val}
def mean_clamp_tier(a0, a1):
  match a0 a1:
    case +mask K.TierLow{}:
      {==}
    case +mask K.TierMed{}:
      {==}
    case +mask K.TierHigh{}:
      {==}
    case +mask K.TierXHigh{}:
      {==}

def sig_check_want() -> SigTy:
  SigTy{[T_OptTier{}, Boo{}, Num{}, Boo{}, T_OptTier{}], T_ReconfigPlan{}}

law sig_match_check_want:
  {def_sig(spec(), "check_want") == Some{antt_sig(sig_check_want())} : Maybe<&2, List<&2, String>>}
def sig_match_check_want():
  {==}

law def_eqs_check_want:
  {def_eqs(spec(), "check_want") == d_check_want() : List<&2, Eq>}
def def_eqs_check_want():
  {==}

def sig_type_check_want() -> fn_type(sig_check_want()):
  a0 => a1 => a2 => a3 => a4 => K.check_want(a0, a1, a2, a3, a4)

def typed_check_want(a0: rg_type(rg_at(rg_needs("check_want"), 0n), K.OptTier), a1: rg_type(rg_at(rg_needs("check_want"), 1n), Bool), a2: rg_type(rg_at(rg_needs("check_want"), 2n), Nat), a3: rg_type(rg_at(rg_needs("check_want"), 3n), Bool), a4: rg_type(rg_at(rg_needs("check_want"), 4n), K.OptTier)) -> rg_type(rg_gives("check_want"), K.ReconfigPlan):
  K.check_want(a0, a1, a2, a3, a4)

law mean_check_want:
  for +a0: K.OptTier
  for +a1: Bool
  for +a2: Nat
  for +a3: Bool
  for +a4: K.OptTier
  {run(d_check_want(), "check_want", [Ok{T_OptTier{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{Boo{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{T_ReconfigPlan{}, K.check_want(a0, a1, a2, a3, a4)} : Val}
def mean_check_want(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +model_ok +target_model +has_thought +thought:
      {==}
    case K.SomeTier{+v0} +model_ok +target_model +has_thought +thought:
      {==}

def sig_check_model_then_thought() -> SigTy:
  SigTy{[T_CtrlState{}, Num{}, T_OptTier{}], T_ReconfigPlan{}}

law sig_match_check_model_then_thought:
  {def_sig(spec(), "check_model_then_thought") == Some{antt_sig(sig_check_model_then_thought())} : Maybe<&2, List<&2, String>>}
def sig_match_check_model_then_thought():
  {==}

law def_eqs_check_model_then_thought:
  {def_eqs(spec(), "check_model_then_thought") == d_check_model_then_thought() : List<&2, Eq>}
def def_eqs_check_model_then_thought():
  {==}

def sig_type_check_model_then_thought() -> fn_type(sig_check_model_then_thought()):
  a0 => a1 => a2 => K.check_model_then_thought(a0, a1, a2)

def typed_check_model_then_thought(a0: rg_type(rg_at(rg_needs("check_model_then_thought"), 0n), K.CtrlState), a1: rg_type(rg_at(rg_needs("check_model_then_thought"), 1n), Nat), a2: rg_type(rg_at(rg_needs("check_model_then_thought"), 2n), K.OptTier)) -> rg_type(rg_gives("check_model_then_thought"), K.ReconfigPlan):
  K.check_model_then_thought(a0, a1, a2)

law mean_check_model_then_thought:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: K.OptTier
  {run(d_check_model_then_thought(), "check_model_then_thought", [Ok{T_OptTier{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{T_ReconfigPlan{}, K.check_model_then_thought(a0, a1, a2)} : Val}
def mean_check_model_then_thought(a0, a1, a2):
  match a0 a1 a2:
    case K.MkCtrlState{+v0, +v1, +v2, +v3, +v4} +target_model +want:
      {==}

def sig_plan_reconfig_pref() -> SigTy:
  SigTy{[T_OptTier{}, T_CtrlState{}, Num{}, T_TierMask{}, Boo{}], T_ReconfigPlan{}}

law sig_match_plan_reconfig_pref:
  {def_sig(spec(), "plan_reconfig_pref") == Some{antt_sig(sig_plan_reconfig_pref())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_reconfig_pref():
  {==}

law def_eqs_plan_reconfig_pref:
  {def_eqs(spec(), "plan_reconfig_pref") == d_plan_reconfig_pref() : List<&2, Eq>}
def def_eqs_plan_reconfig_pref():
  {==}

def sig_type_plan_reconfig_pref() -> fn_type(sig_plan_reconfig_pref()):
  a0 => a1 => a2 => a3 => a4 => K.plan_reconfig_pref(a0, a1, a2, a3, a4)

def typed_plan_reconfig_pref(a0: rg_type(rg_at(rg_needs("plan_reconfig_pref"), 0n), K.OptTier), a1: rg_type(rg_at(rg_needs("plan_reconfig_pref"), 1n), K.CtrlState), a2: rg_type(rg_at(rg_needs("plan_reconfig_pref"), 2n), Nat), a3: rg_type(rg_at(rg_needs("plan_reconfig_pref"), 3n), K.TierMask), a4: rg_type(rg_at(rg_needs("plan_reconfig_pref"), 4n), Bool)) -> rg_type(rg_gives("plan_reconfig_pref"), K.ReconfigPlan):
  K.plan_reconfig_pref(a0, a1, a2, a3, a4)

law mean_plan_reconfig_pref:
  for +a0: K.OptTier
  for +a1: K.CtrlState
  for +a2: Nat
  for +a3: K.TierMask
  for +a4: Bool
  {run(d_plan_reconfig_pref(), "plan_reconfig_pref", [Ok{Boo{}, a4}, Ok{T_TierMask{}, a3}, Ok{Num{}, a2}, Ok{T_CtrlState{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{T_ReconfigPlan{}, K.plan_reconfig_pref(a0, a1, a2, a3, a4)} : Val}
def mean_plan_reconfig_pref(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +st +target_model +mask +supports_thought:
      {==}
    case K.SomeTier{+v0} +st +target_model +mask +supports_thought:
      {==}

def sig_plan_reconfig() -> SigTy:
  SigTy{[T_CtrlState{}, Num{}, T_EffortReq{}, T_TierMask{}, Boo{}], T_ReconfigPlan{}}

law sig_match_plan_reconfig:
  {def_sig(spec(), "plan_reconfig") == Some{antt_sig(sig_plan_reconfig())} : Maybe<&2, List<&2, String>>}
def sig_match_plan_reconfig():
  {==}

law def_eqs_plan_reconfig:
  {def_eqs(spec(), "plan_reconfig") == d_plan_reconfig() : List<&2, Eq>}
def def_eqs_plan_reconfig():
  {==}

def sig_type_plan_reconfig() -> fn_type(sig_plan_reconfig()):
  a0 => a1 => a2 => a3 => a4 => K.plan_reconfig(a0, a1, a2, a3, a4)

def typed_plan_reconfig(a0: rg_type(rg_at(rg_needs("plan_reconfig"), 0n), K.CtrlState), a1: rg_type(rg_at(rg_needs("plan_reconfig"), 1n), Nat), a2: rg_type(rg_at(rg_needs("plan_reconfig"), 2n), K.EffortReq), a3: rg_type(rg_at(rg_needs("plan_reconfig"), 3n), K.TierMask), a4: rg_type(rg_at(rg_needs("plan_reconfig"), 4n), Bool)) -> rg_type(rg_gives("plan_reconfig"), K.ReconfigPlan):
  K.plan_reconfig(a0, a1, a2, a3, a4)

law mean_plan_reconfig:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: K.EffortReq
  for +a3: K.TierMask
  for +a4: Bool
  {run(d_plan_reconfig(), "plan_reconfig", [Ok{Boo{}, a4}, Ok{T_TierMask{}, a3}, Ok{T_EffortReq{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{T_ReconfigPlan{}, K.plan_reconfig(a0, a1, a2, a3, a4)} : Val}
def mean_plan_reconfig(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +st +target_model +req +mask +supports_thought:
      {==}

def sig_verify_model_readback() -> SigTy:
  SigTy{[T_CtrlState{}, Num{}, Boo{}, Num{}, Num{}], T_ReadbackVerdict{}}

law sig_match_verify_model_readback:
  {def_sig(spec(), "verify_model_readback") == Some{antt_sig(sig_verify_model_readback())} : Maybe<&2, List<&2, String>>}
def sig_match_verify_model_readback():
  {==}

law def_eqs_verify_model_readback:
  {def_eqs(spec(), "verify_model_readback") == d_verify_model_readback() : List<&2, Eq>}
def def_eqs_verify_model_readback():
  {==}

def sig_type_verify_model_readback() -> fn_type(sig_verify_model_readback()):
  a0 => a1 => a2 => a3 => a4 => K.verify_model_readback(a0, a1, a2, a3, a4)

def typed_verify_model_readback(a0: rg_type(rg_at(rg_needs("verify_model_readback"), 0n), K.CtrlState), a1: rg_type(rg_at(rg_needs("verify_model_readback"), 1n), Nat), a2: rg_type(rg_at(rg_needs("verify_model_readback"), 2n), Bool), a3: rg_type(rg_at(rg_needs("verify_model_readback"), 3n), Nat), a4: rg_type(rg_at(rg_needs("verify_model_readback"), 4n), Nat)) -> rg_type(rg_gives("verify_model_readback"), K.ReadbackVerdict):
  K.verify_model_readback(a0, a1, a2, a3, a4)

law mean_verify_model_readback:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: Bool
  for +a3: Nat
  for +a4: Nat
  {run(d_verify_model_readback(), "verify_model_readback", [Ok{Num{}, a4}, Ok{Num{}, a3}, Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{T_ReadbackVerdict{}, K.verify_model_readback(a0, a1, a2, a3, a4)} : Val}
def mean_verify_model_readback(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case K.MkCtrlState{+v0, +v1, +v2, +v3, +v4} +expected_model +readback_ok +readback_model +new_seq:
      {==}

def sig_verify_thought_readback() -> SigTy:
  SigTy{[T_CtrlState{}, Num{}, T_Tier{}, Boo{}, Num{}, Boo{}, T_Tier{}, Num{}], T_ReadbackVerdict{}}

law sig_match_verify_thought_readback:
  {def_sig(spec(), "verify_thought_readback") == Some{antt_sig(sig_verify_thought_readback())} : Maybe<&2, List<&2, String>>}
def sig_match_verify_thought_readback():
  {==}

law def_eqs_verify_thought_readback:
  {def_eqs(spec(), "verify_thought_readback") == d_verify_thought_readback() : List<&2, Eq>}
def def_eqs_verify_thought_readback():
  {==}

def sig_type_verify_thought_readback() -> fn_type(sig_verify_thought_readback()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => K.verify_thought_readback(a0, a1, a2, a3, a4, a5, a6, a7)

def typed_verify_thought_readback(a0: rg_type(rg_at(rg_needs("verify_thought_readback"), 0n), K.CtrlState), a1: rg_type(rg_at(rg_needs("verify_thought_readback"), 1n), Nat), a2: rg_type(rg_at(rg_needs("verify_thought_readback"), 2n), K.Tier), a3: rg_type(rg_at(rg_needs("verify_thought_readback"), 3n), Bool), a4: rg_type(rg_at(rg_needs("verify_thought_readback"), 4n), Nat), a5: rg_type(rg_at(rg_needs("verify_thought_readback"), 5n), Bool), a6: rg_type(rg_at(rg_needs("verify_thought_readback"), 6n), K.Tier), a7: rg_type(rg_at(rg_needs("verify_thought_readback"), 7n), Nat)) -> rg_type(rg_gives("verify_thought_readback"), K.ReadbackVerdict):
  K.verify_thought_readback(a0, a1, a2, a3, a4, a5, a6, a7)

law mean_verify_thought_readback:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: K.Tier
  for +a3: Bool
  for +a4: Nat
  for +a5: Bool
  for +a6: K.Tier
  for +a7: Nat
  {run(d_verify_thought_readback(), "verify_thought_readback", [Ok{Num{}, a7}, Ok{T_Tier{}, a6}, Ok{Boo{}, a5}, Ok{Num{}, a4}, Ok{Boo{}, a3}, Ok{T_Tier{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{T_ReadbackVerdict{}, K.verify_thought_readback(a0, a1, a2, a3, a4, a5, a6, a7)} : Val}
def mean_verify_thought_readback(a0, a1, a2, a3, a4, a5, a6, a7):
  match a0 a1 a2 a3 a4 a5 a6 a7:
    case K.MkCtrlState{+v0, +v1, +v2, +v3, +v4} +expected_model +expected_tier +readback_ok +readback_model +readback_has_thought +readback_tier +new_seq:
      {==}

def sig_expected_parked_thought() -> SigTy:
  SigTy{[T_CtrlState{}], T_OptTier{}}

law sig_match_expected_parked_thought:
  {def_sig(spec(), "expected_parked_thought") == Some{antt_sig(sig_expected_parked_thought())} : Maybe<&2, List<&2, String>>}
def sig_match_expected_parked_thought():
  {==}

law def_eqs_expected_parked_thought:
  {def_eqs(spec(), "expected_parked_thought") == d_expected_parked_thought() : List<&2, Eq>}
def def_eqs_expected_parked_thought():
  {==}

def sig_type_expected_parked_thought() -> fn_type(sig_expected_parked_thought()):
  a0 => K.expected_parked_thought(a0)

law mean_expected_parked_thought:
  for +a0: K.CtrlState
  {run(d_expected_parked_thought(), "expected_parked_thought", [Ok{T_CtrlState{}, a0}]) == Ok{T_OptTier{}, K.expected_parked_thought(a0)} : Val}
def mean_expected_parked_thought(a0):
  match a0:
    case K.MkCtrlState{+v0, +v1, +v2, +v3, +v4}:
      {==}

def sig_check_update_body() -> SigTy:
  SigTy{[Boo{}, Num{}, Boo{}, T_OptTier{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], T_DriftOutcome{}}

law sig_match_check_update_body:
  {def_sig(spec(), "check_update_body") == Some{antt_sig(sig_check_update_body())} : Maybe<&2, List<&2, String>>}
def sig_match_check_update_body():
  {==}

law def_eqs_check_update_body:
  {def_eqs(spec(), "check_update_body") == d_check_update_body() : List<&2, Eq>}
def def_eqs_check_update_body():
  {==}

def sig_type_check_update_body() -> fn_type(sig_check_update_body()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => K.check_update_body(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)

def typed_check_update_body(a0: rg_type(rg_at(rg_needs("check_update_body"), 0n), Bool), a1: rg_type(rg_at(rg_needs("check_update_body"), 1n), Nat), a2: rg_type(rg_at(rg_needs("check_update_body"), 2n), Bool), a3: rg_type(rg_at(rg_needs("check_update_body"), 3n), K.OptTier), a4: rg_type(rg_at(rg_needs("check_update_body"), 4n), Nat), a5: rg_type(rg_at(rg_needs("check_update_body"), 5n), Bool), a6: rg_type(rg_at(rg_needs("check_update_body"), 6n), Bool), a7: rg_type(rg_at(rg_needs("check_update_body"), 7n), Nat), a8: rg_type(rg_at(rg_needs("check_update_body"), 8n), Bool), a9: rg_type(rg_at(rg_needs("check_update_body"), 9n), K.OptTier)) -> rg_type(rg_gives("check_update_body"), K.DriftOutcome):
  K.check_update_body(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)

law mean_check_update_body:
  for +a0: Bool
  for +a1: Nat
  for +a2: Bool
  for +a3: K.OptTier
  for +a4: Nat
  for +a5: Bool
  for +a6: Bool
  for +a7: Nat
  for +a8: Bool
  for +a9: K.OptTier
  {run(d_check_update_body(), "check_update_body", [Ok{T_OptTier{}, a9}, Ok{Boo{}, a8}, Ok{Num{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{Num{}, a4}, Ok{T_OptTier{}, a3}, Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{Boo{}, a0}]) == Ok{T_DriftOutcome{}, K.check_update_body(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)} : Val}
def mean_check_update_body(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9:
    case +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

def sig_check_lane_update() -> SigTy:
  SigTy{[T_ControlLane{}, Boo{}, Num{}, Boo{}, T_OptTier{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], T_DriftOutcome{}}

law sig_match_check_lane_update:
  {def_sig(spec(), "check_lane_update") == Some{antt_sig(sig_check_lane_update())} : Maybe<&2, List<&2, String>>}
def sig_match_check_lane_update():
  {==}

law def_eqs_check_lane_update:
  {def_eqs(spec(), "check_lane_update") == d_check_lane_update() : List<&2, Eq>}
def def_eqs_check_lane_update():
  {==}

def sig_type_check_lane_update() -> fn_type(sig_check_lane_update()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => a10 => K.check_lane_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)

def typed_check_lane_update(a0: rg_type(rg_at(rg_needs("check_lane_update"), 0n), K.ControlLane), a1: rg_type(rg_at(rg_needs("check_lane_update"), 1n), Bool), a2: rg_type(rg_at(rg_needs("check_lane_update"), 2n), Nat), a3: rg_type(rg_at(rg_needs("check_lane_update"), 3n), Bool), a4: rg_type(rg_at(rg_needs("check_lane_update"), 4n), K.OptTier), a5: rg_type(rg_at(rg_needs("check_lane_update"), 5n), Nat), a6: rg_type(rg_at(rg_needs("check_lane_update"), 6n), Bool), a7: rg_type(rg_at(rg_needs("check_lane_update"), 7n), Bool), a8: rg_type(rg_at(rg_needs("check_lane_update"), 8n), Nat), a9: rg_type(rg_at(rg_needs("check_lane_update"), 9n), Bool), a10: rg_type(rg_at(rg_needs("check_lane_update"), 10n), K.OptTier)) -> rg_type(rg_gives("check_lane_update"), K.DriftOutcome):
  K.check_lane_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)

law mean_check_lane_update:
  for +a0: K.ControlLane
  for +a1: Bool
  for +a2: Nat
  for +a3: Bool
  for +a4: K.OptTier
  for +a5: Nat
  for +a6: Bool
  for +a7: Bool
  for +a8: Nat
  for +a9: Bool
  for +a10: K.OptTier
  {run(d_check_lane_update(), "check_lane_update", [Ok{T_OptTier{}, a10}, Ok{Boo{}, a9}, Ok{Num{}, a8}, Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{Num{}, a5}, Ok{T_OptTier{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{Boo{}, a1}, Ok{T_ControlLane{}, a0}]) == Ok{T_DriftOutcome{}, K.check_lane_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)} : Val}
def mean_check_lane_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10:
    case K.CtrlProvider{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}
    case K.CtrlSubscription{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

def sig_check_turn_config_update() -> SigTy:
  SigTy{[T_ControlLane{}, T_CtrlState{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], T_DriftOutcome{}}

law sig_match_check_turn_config_update:
  {def_sig(spec(), "check_turn_config_update") == Some{antt_sig(sig_check_turn_config_update())} : Maybe<&2, List<&2, String>>}
def sig_match_check_turn_config_update():
  {==}

law def_eqs_check_turn_config_update:
  {def_eqs(spec(), "check_turn_config_update") == d_check_turn_config_update() : List<&2, Eq>}
def def_eqs_check_turn_config_update():
  {==}

def sig_type_check_turn_config_update() -> fn_type(sig_check_turn_config_update()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => K.check_turn_config_update(a0, a1, a2, a3, a4, a5, a6, a7)

def typed_check_turn_config_update(a0: rg_type(rg_at(rg_needs("check_turn_config_update"), 0n), K.ControlLane), a1: rg_type(rg_at(rg_needs("check_turn_config_update"), 1n), K.CtrlState), a2: rg_type(rg_at(rg_needs("check_turn_config_update"), 2n), Nat), a3: rg_type(rg_at(rg_needs("check_turn_config_update"), 3n), Bool), a4: rg_type(rg_at(rg_needs("check_turn_config_update"), 4n), Bool), a5: rg_type(rg_at(rg_needs("check_turn_config_update"), 5n), Nat), a6: rg_type(rg_at(rg_needs("check_turn_config_update"), 6n), Bool), a7: rg_type(rg_at(rg_needs("check_turn_config_update"), 7n), K.OptTier)) -> rg_type(rg_gives("check_turn_config_update"), K.DriftOutcome):
  K.check_turn_config_update(a0, a1, a2, a3, a4, a5, a6, a7)

law mean_check_turn_config_update:
  for +a0: K.ControlLane
  for +a1: K.CtrlState
  for +a2: Nat
  for +a3: Bool
  for +a4: Bool
  for +a5: Nat
  for +a6: Bool
  for +a7: K.OptTier
  {run(d_check_turn_config_update(), "check_turn_config_update", [Ok{T_OptTier{}, a7}, Ok{Boo{}, a6}, Ok{Num{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{T_CtrlState{}, a1}, Ok{T_ControlLane{}, a0}]) == Ok{T_DriftOutcome{}, K.check_turn_config_update(a0, a1, a2, a3, a4, a5, a6, a7)} : Val}
def mean_check_turn_config_update(a0, a1, a2, a3, a4, a5, a6, a7):
  match a0 a1 a2 a3 a4 a5 a6 a7:
    case +lane K.MkCtrlState{+v1, +v2, +v3, +v4, +v5} +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

def sig_invalidate_controls() -> SigTy:
  SigTy{[T_CtrlState{}, Num{}], T_CtrlState{}}

law sig_match_invalidate_controls:
  {def_sig(spec(), "invalidate_controls") == Some{antt_sig(sig_invalidate_controls())} : Maybe<&2, List<&2, String>>}
def sig_match_invalidate_controls():
  {==}

law def_eqs_invalidate_controls:
  {def_eqs(spec(), "invalidate_controls") == d_invalidate_controls() : List<&2, Eq>}
def def_eqs_invalidate_controls():
  {==}

def sig_type_invalidate_controls() -> fn_type(sig_invalidate_controls()):
  a0 => a1 => K.invalidate_controls(a0, a1)

def typed_invalidate_controls(a0: rg_type(rg_at(rg_needs("invalidate_controls"), 0n), K.CtrlState), a1: rg_type(rg_at(rg_needs("invalidate_controls"), 1n), Nat)) -> rg_type(rg_gives("invalidate_controls"), K.CtrlState):
  K.invalidate_controls(a0, a1)

law mean_invalidate_controls:
  for +a0: K.CtrlState
  for +a1: Nat
  {run(d_invalidate_controls(), "invalidate_controls", [Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{T_CtrlState{}, K.invalidate_controls(a0, a1)} : Val}
def mean_invalidate_controls(a0, a1):
  match a0 a1:
    case K.MkCtrlState{+v0, +v1, +v2, +v3, +v4} +next_seq:
      {==}

def sig_provider_cost_is_unknown() -> SigTy:
  SigTy{[T_ControlLane{}], Boo{}}

law sig_match_provider_cost_is_unknown:
  {def_sig(spec(), "provider_cost_is_unknown") == Some{antt_sig(sig_provider_cost_is_unknown())} : Maybe<&2, List<&2, String>>}
def sig_match_provider_cost_is_unknown():
  {==}

law def_eqs_provider_cost_is_unknown:
  {def_eqs(spec(), "provider_cost_is_unknown") == d_provider_cost_is_unknown() : List<&2, Eq>}
def def_eqs_provider_cost_is_unknown():
  {==}

def sig_type_provider_cost_is_unknown() -> fn_type(sig_provider_cost_is_unknown()):
  a0 => K.provider_cost_is_unknown(a0)

law mean_provider_cost_is_unknown:
  for +a0: K.ControlLane
  {run(d_provider_cost_is_unknown(), "provider_cost_is_unknown", [Ok{T_ControlLane{}, a0}]) == Ok{Boo{}, K.provider_cost_is_unknown(a0)} : Val}
def mean_provider_cost_is_unknown(a0):
  match a0:
    case K.CtrlProvider{}:
      {==}
    case K.CtrlSubscription{}:
      {==}

def sig_rb_thought_cleared() -> SigTy:
  SigTy{[T_ReadbackVerdict{}], Boo{}}

law sig_match_rb_thought_cleared:
  {def_sig(spec(), "rb_thought_cleared") == Some{antt_sig(sig_rb_thought_cleared())} : Maybe<&2, List<&2, String>>}
def sig_match_rb_thought_cleared():
  {==}

law def_eqs_rb_thought_cleared:
  {def_eqs(spec(), "rb_thought_cleared") == d_rb_thought_cleared() : List<&2, Eq>}
def def_eqs_rb_thought_cleared():
  {==}

def sig_type_rb_thought_cleared() -> fn_type(sig_rb_thought_cleared()):
  a0 => L.rb_thought_cleared(a0)

law mean_rb_thought_cleared:
  for +a0: K.ReadbackVerdict
  {run(d_rb_thought_cleared(), "rb_thought_cleared", [Ok{T_ReadbackVerdict{}, a0}]) == Ok{Boo{}, L.rb_thought_cleared(a0)} : Val}
def mean_rb_thought_cleared(a0):
  match a0:
    case K.RbOk{K.MkCtrlState{+v0, +v1, +v2, +v3, +v4}}:
      {==}
    case K.RbRejectModel{}:
      {==}
    case K.RbRejectThought{}:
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

law sig_match_opt_tier_to_nat_fits:
  {def_sig(spec(), "opt_tier_to_nat_fits") == Some{antt_sig(SigTy{[T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_opt_tier_to_nat_fits():
  {==}

law def_eqs_opt_tier_to_nat_fits:
  {def_eqs(spec(), "opt_tier_to_nat_fits") == d_opt_tier_to_nat_fits() : List<&2, Eq>}
def def_eqs_opt_tier_to_nat_fits():
  {==}

law mean_opt_tier_to_nat_fits:
  for +a0: K.OptTier
  {run(d_opt_tier_to_nat_fits(), "opt_tier_to_nat_fits", [Ok{T_OptTier{}, a0}]) == Ok{Boo{}, fits_opt_tier_to_nat_fits(a0)} : Val}
def mean_opt_tier_to_nat_fits(a0):
  match a0:
    case K.NoTier{}:
      {==}
    case K.SomeTier{+b2r_local0}:
      {==}

law sig_match_opt_tier_eq_fits:
  {def_sig(spec(), "opt_tier_eq_fits") == Some{antt_sig(SigTy{[T_OptTier{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_opt_tier_eq_fits():
  {==}

law def_eqs_opt_tier_eq_fits:
  {def_eqs(spec(), "opt_tier_eq_fits") == d_opt_tier_eq_fits() : List<&2, Eq>}
def def_eqs_opt_tier_eq_fits():
  {==}

law mean_opt_tier_eq_fits:
  for +a0: K.OptTier
  for +a1: K.OptTier
  {run(d_opt_tier_eq_fits(), "opt_tier_eq_fits", [Ok{T_OptTier{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{Boo{}, fits_opt_tier_eq_fits(a0, a1)} : Val}
def mean_opt_tier_eq_fits(a0, a1):
  match a0 a1:
    case +a +b:
      {==}

law sig_match_tier_mask_count_fits:
  {def_sig(spec(), "tier_mask_count_fits") == Some{antt_sig(SigTy{[T_TierMask{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_tier_mask_count_fits():
  {==}

law def_eqs_tier_mask_count_fits:
  {def_eqs(spec(), "tier_mask_count_fits") == d_tier_mask_count_fits() : List<&2, Eq>}
def def_eqs_tier_mask_count_fits():
  {==}

law mean_tier_mask_count_fits:
  for +a0: K.TierMask
  {run(d_tier_mask_count_fits(), "tier_mask_count_fits", [Ok{T_TierMask{}, a0}]) == Ok{Boo{}, fits_tier_mask_count_fits(a0)} : Val}
def mean_tier_mask_count_fits(a0):
  match a0:
    case K.MkTierMask{+b2r_local5, +b2r_local6, +b2r_local7, +b2r_local8}:
      {==}

law sig_match_check_want_fits:
  {def_sig(spec(), "check_want_fits") == Some{antt_sig(SigTy{[T_OptTier{}, Boo{}, Num{}, Boo{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_want_fits():
  {==}

law def_eqs_check_want_fits:
  {def_eqs(spec(), "check_want_fits") == d_check_want_fits() : List<&2, Eq>}
def def_eqs_check_want_fits():
  {==}

law mean_check_want_fits:
  for +a0: K.OptTier
  for +a1: Bool
  for +a2: Nat
  for +a3: Bool
  for +a4: K.OptTier
  {run(d_check_want_fits(), "check_want_fits", [Ok{T_OptTier{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{Boo{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{Boo{}, fits_check_want_fits(a0, a1, a2, a3, a4)} : Val}
def mean_check_want_fits(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +model_ok +target_model +has_thought +thought:
      {==}
    case K.SomeTier{+b2r_local11} +model_ok +target_model +has_thought +thought:
      {==}

law sig_match_check_model_then_thought_fits:
  {def_sig(spec(), "check_model_then_thought_fits") == Some{antt_sig(SigTy{[T_CtrlState{}, Num{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_model_then_thought_fits():
  {==}

law def_eqs_check_model_then_thought_fits:
  {def_eqs(spec(), "check_model_then_thought_fits") == d_check_model_then_thought_fits() : List<&2, Eq>}
def def_eqs_check_model_then_thought_fits():
  {==}

law mean_check_model_then_thought_fits:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: K.OptTier
  {run(d_check_model_then_thought_fits(), "check_model_then_thought_fits", [Ok{T_OptTier{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{Boo{}, fits_check_model_then_thought_fits(a0, a1, a2)} : Val}
def mean_check_model_then_thought_fits(a0, a1, a2):
  match a0 a1 a2:
    case K.MkCtrlState{+b2r_local13, +b2r_local14, +b2r_local15, +b2r_local16, +b2r_local17} +target_model +want:
      {==}

law sig_match_plan_reconfig_pref_fits:
  {def_sig(spec(), "plan_reconfig_pref_fits") == Some{antt_sig(SigTy{[T_OptTier{}, T_CtrlState{}, Num{}, T_TierMask{}, Boo{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_plan_reconfig_pref_fits():
  {==}

law def_eqs_plan_reconfig_pref_fits:
  {def_eqs(spec(), "plan_reconfig_pref_fits") == d_plan_reconfig_pref_fits() : List<&2, Eq>}
def def_eqs_plan_reconfig_pref_fits():
  {==}

law mean_plan_reconfig_pref_fits:
  for +a0: K.OptTier
  for +a1: K.CtrlState
  for +a2: Nat
  for +a3: K.TierMask
  for +a4: Bool
  {run(d_plan_reconfig_pref_fits(), "plan_reconfig_pref_fits", [Ok{Boo{}, a4}, Ok{T_TierMask{}, a3}, Ok{Num{}, a2}, Ok{T_CtrlState{}, a1}, Ok{T_OptTier{}, a0}]) == Ok{Boo{}, fits_plan_reconfig_pref_fits(a0, a1, a2, a3, a4)} : Val}
def mean_plan_reconfig_pref_fits(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case K.NoTier{} +st +target_model +mask +supports_thought:
      {==}
    case K.SomeTier{+b2r_local19} +st +target_model +mask +supports_thought:
      {==}

law sig_match_plan_reconfig_fits:
  {def_sig(spec(), "plan_reconfig_fits") == Some{antt_sig(SigTy{[T_CtrlState{}, Num{}, T_EffortReq{}, T_TierMask{}, Boo{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_plan_reconfig_fits():
  {==}

law def_eqs_plan_reconfig_fits:
  {def_eqs(spec(), "plan_reconfig_fits") == d_plan_reconfig_fits() : List<&2, Eq>}
def def_eqs_plan_reconfig_fits():
  {==}

law mean_plan_reconfig_fits:
  for +a0: K.CtrlState
  for +a1: Nat
  for +a2: K.EffortReq
  for +a3: K.TierMask
  for +a4: Bool
  {run(d_plan_reconfig_fits(), "plan_reconfig_fits", [Ok{Boo{}, a4}, Ok{T_TierMask{}, a3}, Ok{T_EffortReq{}, a2}, Ok{Num{}, a1}, Ok{T_CtrlState{}, a0}]) == Ok{Boo{}, fits_plan_reconfig_fits(a0, a1, a2, a3, a4)} : Val}
def mean_plan_reconfig_fits(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +st +target_model +req +mask +supports_thought:
      {==}

law sig_match_check_update_body_fits:
  {def_sig(spec(), "check_update_body_fits") == Some{antt_sig(SigTy{[Boo{}, Num{}, Boo{}, T_OptTier{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_update_body_fits():
  {==}

law def_eqs_check_update_body_fits:
  {def_eqs(spec(), "check_update_body_fits") == d_check_update_body_fits() : List<&2, Eq>}
def def_eqs_check_update_body_fits():
  {==}

law mean_check_update_body_fits:
  for +a0: Bool
  for +a1: Nat
  for +a2: Bool
  for +a3: K.OptTier
  for +a4: Nat
  for +a5: Bool
  for +a6: Bool
  for +a7: Nat
  for +a8: Bool
  for +a9: K.OptTier
  {run(d_check_update_body_fits(), "check_update_body_fits", [Ok{T_OptTier{}, a9}, Ok{Boo{}, a8}, Ok{Num{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{Num{}, a4}, Ok{T_OptTier{}, a3}, Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{Boo{}, a0}]) == Ok{Boo{}, fits_check_update_body_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)} : Val}
def mean_check_update_body_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9:
    case +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

law sig_match_check_lane_update_fits:
  {def_sig(spec(), "check_lane_update_fits") == Some{antt_sig(SigTy{[T_ControlLane{}, Boo{}, Num{}, Boo{}, T_OptTier{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_lane_update_fits():
  {==}

law def_eqs_check_lane_update_fits:
  {def_eqs(spec(), "check_lane_update_fits") == d_check_lane_update_fits() : List<&2, Eq>}
def def_eqs_check_lane_update_fits():
  {==}

law mean_check_lane_update_fits:
  for +a0: K.ControlLane
  for +a1: Bool
  for +a2: Nat
  for +a3: Bool
  for +a4: K.OptTier
  for +a5: Nat
  for +a6: Bool
  for +a7: Bool
  for +a8: Nat
  for +a9: Bool
  for +a10: K.OptTier
  {run(d_check_lane_update_fits(), "check_lane_update_fits", [Ok{T_OptTier{}, a10}, Ok{Boo{}, a9}, Ok{Num{}, a8}, Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{Num{}, a5}, Ok{T_OptTier{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{Boo{}, a1}, Ok{T_ControlLane{}, a0}]) == Ok{Boo{}, fits_check_lane_update_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)} : Val}
def mean_check_lane_update_fits(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10:
    case K.CtrlProvider{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}
    case K.CtrlSubscription{} +has_model +model_id +has_thought +thought +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

law sig_match_check_turn_config_update_fits:
  {def_sig(spec(), "check_turn_config_update_fits") == Some{antt_sig(SigTy{[T_ControlLane{}, T_CtrlState{}, Num{}, Boo{}, Boo{}, Num{}, Boo{}, T_OptTier{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_turn_config_update_fits():
  {==}

law def_eqs_check_turn_config_update_fits:
  {def_eqs(spec(), "check_turn_config_update_fits") == d_check_turn_config_update_fits() : List<&2, Eq>}
def def_eqs_check_turn_config_update_fits():
  {==}

law mean_check_turn_config_update_fits:
  for +a0: K.ControlLane
  for +a1: K.CtrlState
  for +a2: Nat
  for +a3: Bool
  for +a4: Bool
  for +a5: Nat
  for +a6: Bool
  for +a7: K.OptTier
  {run(d_check_turn_config_update_fits(), "check_turn_config_update_fits", [Ok{T_OptTier{}, a7}, Ok{Boo{}, a6}, Ok{Num{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Num{}, a2}, Ok{T_CtrlState{}, a1}, Ok{T_ControlLane{}, a0}]) == Ok{Boo{}, fits_check_turn_config_update_fits(a0, a1, a2, a3, a4, a5, a6, a7)} : Val}
def mean_check_turn_config_update_fits(a0, a1, a2, a3, a4, a5, a6, a7):
  match a0 a1 a2 a3 a4 a5 a6 a7:
    case +lane K.MkCtrlState{+b2r_local41, +b2r_local42, +b2r_local43, +b2r_local44, +b2r_local45} +update_seq +payload_well_formed +has_model_opt +reported_model +has_thought_opt +reported_thought:
      {==}

law sig_match_rb_thought_cleared_fits:
  {def_sig(spec(), "rb_thought_cleared_fits") == Some{antt_sig(SigTy{[T_ReadbackVerdict{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_rb_thought_cleared_fits():
  {==}

law def_eqs_rb_thought_cleared_fits:
  {def_eqs(spec(), "rb_thought_cleared_fits") == d_rb_thought_cleared_fits() : List<&2, Eq>}
def def_eqs_rb_thought_cleared_fits():
  {==}

law mean_rb_thought_cleared_fits:
  for +a0: K.ReadbackVerdict
  {run(d_rb_thought_cleared_fits(), "rb_thought_cleared_fits", [Ok{T_ReadbackVerdict{}, a0}]) == Ok{Boo{}, fits_rb_thought_cleared_fits(a0)} : Val}
def mean_rb_thought_cleared_fits(a0):
  match a0:
    case K.RbOk{K.MkCtrlState{+b2r_local144, +b2r_local145, +b2r_local146, +b2r_local147, +b2r_local148}}:
      {==}
    case K.RbRejectModel{}:
      {==}
    case K.RbRejectThought{}:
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
    KType{["#[derive(Clone, Copy)]"], Enum{}, "Tier", [Member{"TierLow", [], [], "TierLow"}, Member{"TierMed", [], [], "TierMed"}, Member{"TierHigh", [], [], "TierHigh"}, Member{"TierXHigh", [], [], "TierXHigh"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "OptTier", [Member{"NoTier", [], [], "NoTier"}, Member{"SomeTier", ["tier"], ["Tier"], "SomeTier"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "TierMask", [Member{"TierMask", ["has_low", "has_med", "has_high", "has_xhigh"], ["bool", "bool", "bool", "bool"], "MkTierMask"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "FamilyPolicy", [Member{"EmitNothing", [], [], "EmitNothing"}, Member{"EmitBareOnly", [], [], "EmitBareOnly"}, Member{"EmitTiersNoBare", [], [], "EmitTiersNoBare"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "EffortReq", [Member{"EffNone", [], [], "EffNone"}, Member{"EffOff", [], [], "EffOff"}, Member{"EffMinimal", [], [], "EffMinimal"}, Member{"EffLow", [], [], "EffLow"}, Member{"EffMed", [], [], "EffMed"}, Member{"EffHigh", [], [], "EffHigh"}, Member{"EffXHigh", [], [], "EffXHigh"}, Member{"EffUnknown", [], [], "EffUnknown"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ReconfigPlan", [Member{"CtrlReady", [], [], "CtrlReady"}, Member{"NeedSetModel", ["target_model"], ["u64"], "NeedSetModel"}, Member{"NeedSetThought", ["target_thought"], ["Tier"], "NeedSetThought"}, Member{"RejectUnsupportedThought", ["requested"], ["Tier"], "RejectUnsupportedThought"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "CtrlState", [Member{"CtrlState", ["has_model", "model_id", "has_thought", "thought", "seq"], ["bool", "u64", "bool", "OptTier", "u64"], "MkCtrlState"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ReadbackVerdict", [Member{"RbOk", ["state"], ["CtrlState"], "RbOk"}, Member{"RbRejectModel", [], [], "RbRejectModel"}, Member{"RbRejectThought", [], [], "RbRejectThought"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "DriftOutcome", [Member{"DriftOk", ["state"], ["CtrlState"], "DriftOk"}, Member{"DriftDetected", [], [], "DriftDetected"}, Member{"StaleInvalidate", [], [], "StaleInvalidate"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ControlLane", [Member{"CtrlProvider", [], [], "CtrlProvider"}, Member{"CtrlSubscription", [], [], "CtrlSubscription"}], False{}},
    KFn{True{}, [], "tier_to_nat", [Member{"t", [], ["Tier"], ""}], "u64", None{}, "tier_to_nat", ["    match t {", "        Tier::TierLow => 0u64,", "        Tier::TierMed => 1u64,", "        Tier::TierHigh => 2u64,", "        Tier::TierXHigh => 3u64,", "    }"]},
    KFn{True{}, [], "tier_eq", [Member{"a", [], ["Tier"], ""}, Member{"b", [], ["Tier"], ""}], "bool", None{}, "tier_eq", ["    tier_to_nat(a) == tier_to_nat(b)"]},
    KFn{True{}, [], "opt_tier_to_nat", [Member{"t", [], ["OptTier"], ""}], "u64", Some{"opt_tier_to_nat_fits"}, "opt_tier_to_nat", ["    match t {", "        OptTier::NoTier => 0u64,", "        OptTier::SomeTier(b2r_local0) => tier_to_nat(b2r_local0) + 1u64,", "    }"]},
    KFn{True{}, [], "opt_tier_eq", [Member{"a", [], ["OptTier"], ""}, Member{"b", [], ["OptTier"], ""}], "bool", Some{"opt_tier_eq_fits"}, "opt_tier_eq", ["    opt_tier_to_nat(a) == opt_tier_to_nat(b)"]},
    KFn{True{}, [], "bool_to_nat", [Member{"b", [], ["bool"], ""}], "u64", None{}, "bool_to_nat", ["    match b {", "        true => 1u64,", "        false => 0u64,", "    }"]},
    KFn{True{}, [], "tier_mask_has", [Member{"mask", [], ["TierMask"], ""}, Member{"tier", [], ["Tier"], ""}], "bool", None{}, "tier_mask_has", ["    match mask {", "        TierMask { has_low: b2r_local1, has_med: b2r_local2, has_high: b2r_local3, has_xhigh: b2r_local4 } => match tier {", "                Tier::TierLow => b2r_local1,", "                Tier::TierMed => b2r_local2,", "                Tier::TierHigh => b2r_local3,", "                Tier::TierXHigh => b2r_local4,", "            },", "    }"]},
    KFn{True{}, [], "tier_mask_count", [Member{"mask", [], ["TierMask"], ""}], "u64", Some{"tier_mask_count_fits"}, "tier_mask_count", ["    match mask {", "        TierMask { has_low: b2r_local5, has_med: b2r_local6, has_high: b2r_local7, has_xhigh: b2r_local8 } => (bool_to_nat(b2r_local5) + bool_to_nat(b2r_local6)) + (bool_to_nat(b2r_local7) + bool_to_nat(b2r_local8)),", "    }"]},
    KFn{True{}, [], "family_emit_policy", [Member{"tier_count", [], ["u64"], ""}], "FamilyPolicy", None{}, "family_emit_policy", ["    if tier_count == 0 {", "        FamilyPolicy::EmitNothing", "    } else {", "        let b2r_local9 = tier_count - 1;", "        if b2r_local9 == 0 {", "                FamilyPolicy::EmitBareOnly", "            } else {", "                let b2r_local10 = b2r_local9 - 1;", "                FamilyPolicy::EmitTiersNoBare", "            }", "    }"]},
    KFn{True{}, [], "preferred_tier", [Member{"req", [], ["EffortReq"], ""}], "OptTier", None{}, "preferred_tier", ["    match req {", "        EffortReq::EffNone => OptTier::NoTier,", "        EffortReq::EffOff => OptTier::NoTier,", "        EffortReq::EffMinimal => OptTier::SomeTier(Tier::TierLow),", "        EffortReq::EffLow => OptTier::SomeTier(Tier::TierLow),", "        EffortReq::EffMed => OptTier::SomeTier(Tier::TierMed),", "        EffortReq::EffHigh => OptTier::SomeTier(Tier::TierHigh),", "        EffortReq::EffXHigh => OptTier::SomeTier(Tier::TierXHigh),", "        EffortReq::EffUnknown => OptTier::NoTier,", "    }"]},
    KFn{True{}, [], "pick_first_tier", [Member{"mask", [], ["TierMask"], ""}, Member{"t1", [], ["Tier"], ""}, Member{"t2", [], ["Tier"], ""}, Member{"t3", [], ["Tier"], ""}, Member{"t4", [], ["Tier"], ""}], "OptTier", None{}, "pick_first_tier", ["    if tier_mask_has(mask, t1) {", "        OptTier::SomeTier(t1)", "    } else {", "        if tier_mask_has(mask, t2) {", "            OptTier::SomeTier(t2)", "        } else {", "            if tier_mask_has(mask, t3) {", "                OptTier::SomeTier(t3)", "            } else {", "                if tier_mask_has(mask, t4) {", "                    OptTier::SomeTier(t4)", "                } else {", "                    OptTier::NoTier", "                }", "            }", "        }", "    }"]},
    KFn{True{}, [], "clamp_tier", [Member{"mask", [], ["TierMask"], ""}, Member{"desired", [], ["Tier"], ""}], "OptTier", None{}, "clamp_tier", ["    match desired {", "        Tier::TierLow => pick_first_tier(mask, Tier::TierLow, Tier::TierMed, Tier::TierHigh, Tier::TierXHigh),", "        Tier::TierMed => pick_first_tier(mask, Tier::TierMed, Tier::TierLow, Tier::TierHigh, Tier::TierXHigh),", "        Tier::TierHigh => pick_first_tier(mask, Tier::TierHigh, Tier::TierMed, Tier::TierLow, Tier::TierXHigh),", "        Tier::TierXHigh => pick_first_tier(mask, Tier::TierXHigh, Tier::TierHigh, Tier::TierMed, Tier::TierLow),", "    }"]},
    KFn{True{}, [], "check_want", [Member{"want", [], ["OptTier"], ""}, Member{"model_ok", [], ["bool"], ""}, Member{"target_model", [], ["u64"], ""}, Member{"has_thought", [], ["bool"], ""}, Member{"thought", [], ["OptTier"], ""}], "ReconfigPlan", Some{"check_want_fits"}, "check_want", ["    match want {", "        OptTier::NoTier => if model_ok {", "                ReconfigPlan::CtrlReady", "            } else {", "                ReconfigPlan::NeedSetModel(target_model)", "            },", "        OptTier::SomeTier(b2r_local11) => {", "                let b2r_local12 = has_thought && opt_tier_eq(thought, OptTier::SomeTier(b2r_local11));", "                if model_ok {", "                    if b2r_local12 {", "                        ReconfigPlan::CtrlReady", "                    } else {", "                        ReconfigPlan::NeedSetThought(b2r_local11)", "                    }", "                } else {", "                    ReconfigPlan::NeedSetModel(target_model)", "                }", "            },", "    }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum Tier {", "    TierLow,", "    TierMed,", "    TierHigh,", "    TierXHigh,", "}", "", "impl Model for Tier {", "    ghost Value = { specs.Tier };", "    ghost TierLow = { specs.TierLow };", "    ghost TierMed = { specs.TierMed };", "    ghost TierHigh = { specs.TierHigh };", "    ghost TierXHigh = { specs.TierXHigh };", "}", "", "#[derive(Clone, Copy)]", "pub enum OptTier {", "    NoTier,", "    SomeTier(Tier),", "}", "", "impl Model for OptTier {", "    ghost Value = { specs.OptTier };", "    ghost NoTier = { specs.NoTier };", "    ghost SomeTier = { λ tier. specs.SomeTier tier };", "}", "", "#[derive(Clone, Copy)]", "pub struct TierMask {", "    pub has_low: bool,", "    pub has_med: bool,", "    pub has_high: bool,", "    pub has_xhigh: bool,", "}", "", "impl Model for TierMask {", "    ghost Value = { specs.TierMask };", "    ghost TierMask = { λ has_low has_med has_high has_xhigh. specs.MkTierMask has_low has_med has_high has_xhigh };", "}", "", "#[derive(Clone, Copy)]", "pub enum FamilyPolicy {", "    EmitNothing,", "    EmitBareOnly,", "    EmitTiersNoBare,", "}", "", "impl Model for FamilyPolicy {", "    ghost Value = { specs.FamilyPolicy };", "    ghost EmitNothing = { specs.EmitNothing };", "    ghost EmitBareOnly = { specs.EmitBareOnly };", "    ghost EmitTiersNoBare = { specs.EmitTiersNoBare };", "}", "", "#[derive(Clone, Copy)]", "pub enum EffortReq {", "    EffNone,", "    EffOff,", "    EffMinimal,", "    EffLow,", "    EffMed,", "    EffHigh,", "    EffXHigh,", "    EffUnknown,", "}", "", "impl Model for EffortReq {", "    ghost Value = { specs.EffortReq };", "    ghost EffNone = { specs.EffNone };", "    ghost EffOff = { specs.EffOff };", "    ghost EffMinimal = { specs.EffMinimal };", "    ghost EffLow = { specs.EffLow };", "    ghost EffMed = { specs.EffMed };", "    ghost EffHigh = { specs.EffHigh };", "    ghost EffXHigh = { specs.EffXHigh };", "    ghost EffUnknown = { specs.EffUnknown };", "}", "", "#[derive(Clone, Copy)]", "pub enum ReconfigPlan {", "    CtrlReady,", "    NeedSetModel(u64),", "    NeedSetThought(Tier),", "    RejectUnsupportedThought(Tier),", "}", "", "impl Model for ReconfigPlan {", "    ghost Value = { specs.ReconfigPlan };", "    ghost CtrlReady = { specs.CtrlReady };", "    ghost NeedSetModel = { λ target_model. specs.NeedSetModel target_model };", "    ghost NeedSetThought = { λ target_thought. specs.NeedSetThought target_thought };", "    ghost RejectUnsupportedThought = { λ requested. specs.RejectUnsupportedThought requested };", "}", "", "#[derive(Clone, Copy)]", "pub struct CtrlState {", "    pub has_model: bool,", "    pub model_id: u64,", "    pub has_thought: bool,", "    pub thought: OptTier,", "    pub seq: u64,", "}", "", "impl Model for CtrlState {", "    ghost Value = { specs.CtrlState };", "    ghost CtrlState = { λ has_model model_id has_thought thought seq. specs.MkCtrlState has_model model_id has_thought thought seq };", "}", "", "#[derive(Clone, Copy)]", "pub enum ReadbackVerdict {", "    RbOk(CtrlState),", "    RbRejectModel,", "    RbRejectThought,", "}", "", "impl Model for ReadbackVerdict {", "    ghost Value = { specs.ReadbackVerdict };", "    ghost RbOk = { λ state. specs.RbOk state };", "    ghost RbRejectModel = { specs.RbRejectModel };", "    ghost RbRejectThought = { specs.RbRejectThought };", "}", "", "#[derive(Clone, Copy)]", "pub enum DriftOutcome {", "    DriftOk(CtrlState),", "    DriftDetected,", "    StaleInvalidate,", "}", "", "impl Model for DriftOutcome {", "    ghost Value = { specs.DriftOutcome };", "    ghost DriftOk = { λ state. specs.DriftOk state };", "    ghost DriftDetected = { specs.DriftDetected };", "    ghost StaleInvalidate = { specs.StaleInvalidate };", "}", "", "#[derive(Clone, Copy)]", "pub enum ControlLane {", "    CtrlProvider,", "    CtrlSubscription,", "}", "", "impl Model for ControlLane {", "    ghost Value = { specs.ControlLane };", "    ghost CtrlProvider = { specs.CtrlProvider };", "    ghost CtrlSubscription = { specs.CtrlSubscription };", "}", "", "#[total]", "pub fn tier_to_nat(t: Tier) -> u64", "    ensures def_eq { result ≡ specs.tier_to_nat (t) }", "{", "    match t {", "        Tier::TierLow => 0u64,", "        Tier::TierMed => 1u64,", "        Tier::TierHigh => 2u64,", "        Tier::TierXHigh => 3u64,", "    }", "}", "", "#[total]", "pub fn tier_eq(a: Tier, b: Tier) -> bool", "    ensures def_eq { result ≡ specs.tier_eq (a) (b) }", "{", "    tier_to_nat(a) == tier_to_nat(b)", "}", "", "#[total]", "pub fn opt_tier_to_nat(t: OptTier) -> u64", "    requires fits { specs.opt_tier_to_nat_fits (t) ≡ true }", "    ensures def_eq { result ≡ specs.opt_tier_to_nat (t) }", "{", "    match t {", "        OptTier::NoTier => 0u64,", "        OptTier::SomeTier(b2r_local0) => tier_to_nat(b2r_local0) + 1u64,", "    }", "}", "", "#[total]", "pub fn opt_tier_eq(a: OptTier, b: OptTier) -> bool", "    requires fits { specs.opt_tier_eq_fits (a) (b) ≡ true }", "    ensures def_eq { result ≡ specs.opt_tier_eq (a) (b) }", "{", "    opt_tier_to_nat(a) == opt_tier_to_nat(b)", "}", "", "#[total]", "pub fn bool_to_nat(b: bool) -> u64", "    ensures def_eq { result ≡ specs.bool_to_nat (b) }", "{", "    match b {", "        true => 1u64,", "        false => 0u64,", "    }", "}", "", "#[total]", "pub fn tier_mask_has(mask: TierMask, tier: Tier) -> bool", "    ensures def_eq { result ≡ specs.tier_mask_has (mask) (tier) }", "{", "    match mask {", "        TierMask { has_low: b2r_local1, has_med: b2r_local2, has_high: b2r_local3, has_xhigh: b2r_local4 } => match tier {", "                Tier::TierLow => b2r_local1,", "                Tier::TierMed => b2r_local2,", "                Tier::TierHigh => b2r_local3,", "                Tier::TierXHigh => b2r_local4,", "            },", "    }", "}", "", "#[total]", "pub fn tier_mask_count(mask: TierMask) -> u64", "    requires fits { specs.tier_mask_count_fits (mask) ≡ true }", "    ensures def_eq { result ≡ specs.tier_mask_count (mask) }", "{", "    match mask {", "        TierMask { has_low: b2r_local5, has_med: b2r_local6, has_high: b2r_local7, has_xhigh: b2r_local8 } => (bool_to_nat(b2r_local5) + bool_to_nat(b2r_local6)) + (bool_to_nat(b2r_local7) + bool_to_nat(b2r_local8)),", "    }", "}", "", "#[total]", "pub fn family_emit_policy(tier_count: u64) -> FamilyPolicy", "    ensures def_eq { result ≡ specs.family_emit_policy (tier_count) }", "{", "    if tier_count == 0 {", "        FamilyPolicy::EmitNothing", "    } else {", "        let b2r_local9 = tier_count - 1;", "        if b2r_local9 == 0 {", "                FamilyPolicy::EmitBareOnly", "            } else {", "                let b2r_local10 = b2r_local9 - 1;", "                FamilyPolicy::EmitTiersNoBare", "            }", "    }", "}", "", "#[total]", "pub fn preferred_tier(req: EffortReq) -> OptTier", "    ensures def_eq { result ≡ specs.preferred_tier (req) }", "{", "    match req {", "        EffortReq::EffNone => OptTier::NoTier,", "        EffortReq::EffOff => OptTier::NoTier,", "        EffortReq::EffMinimal => OptTier::SomeTier(Tier::TierLow),", "        EffortReq::EffLow => OptTier::SomeTier(Tier::TierLow),", "        EffortReq::EffMed => OptTier::SomeTier(Tier::TierMed),", "        EffortReq::EffHigh => OptTier::SomeTier(Tier::TierHigh),", "        EffortReq::EffXHigh => OptTier::SomeTier(Tier::TierXHigh),", "        EffortReq::EffUnknown => OptTier::NoTier,", "    }", "}", "", "#[total]", "pub fn pick_first_tier(mask: TierMask, t1: Tier, t2: Tier, t3: Tier, t4: Tier) -> OptTier", "    ensures def_eq { result ≡ specs.pick_first_tier (mask) (t1) (t2) (t3) (t4) }", "{", "    if tier_mask_has(mask, t1) {", "        OptTier::SomeTier(t1)", "    } else {", "        if tier_mask_has(mask, t2) {", "            OptTier::SomeTier(t2)", "        } else {", "            if tier_mask_has(mask, t3) {", "                OptTier::SomeTier(t3)", "            } else {", "                if tier_mask_has(mask, t4) {", "                    OptTier::SomeTier(t4)", "                } else {", "                    OptTier::NoTier", "                }", "            }", "        }", "    }", "}", "", "#[total]", "pub fn clamp_tier(mask: TierMask, desired: Tier) -> OptTier", "    ensures def_eq { result ≡ specs.clamp_tier (mask) (desired) }", "{", "    match desired {", "        Tier::TierLow => pick_first_tier(mask, Tier::TierLow, Tier::TierMed, Tier::TierHigh, Tier::TierXHigh),", "        Tier::TierMed => pick_first_tier(mask, Tier::TierMed, Tier::TierLow, Tier::TierHigh, Tier::TierXHigh),", "        Tier::TierHigh => pick_first_tier(mask, Tier::TierHigh, Tier::TierMed, Tier::TierLow, Tier::TierXHigh),", "        Tier::TierXHigh => pick_first_tier(mask, Tier::TierXHigh, Tier::TierHigh, Tier::TierMed, Tier::TierLow),", "    }", "}", "", "#[total]", "pub fn check_want(want: OptTier, model_ok: bool, target_model: u64, has_thought: bool, thought: OptTier) -> ReconfigPlan", "    requires fits { specs.check_want_fits (want) (model_ok) (target_model) (has_thought) (thought) ≡ true }", "    ensures def_eq { result ≡ specs.check_want (want) (model_ok) (target_model) (has_thought) (thought) }", "{", "    match want {", "        OptTier::NoTier => if model_ok {", "                ReconfigPlan::CtrlReady", "            } else {", "                ReconfigPlan::NeedSetModel(target_model)", "            },", "        OptTier::SomeTier(b2r_local11) => {", "                let b2r_local12 = has_thought && opt_tier_eq(thought, OptTier::SomeTier(b2r_local11));", "                if model_ok {", "                    if b2r_local12 {", "                        ReconfigPlan::CtrlReady", "                    } else {", "                        ReconfigPlan::NeedSetThought(b2r_local11)", "                    }", "                } else {", "                    ReconfigPlan::NeedSetModel(target_model)", "                }", "            },", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "check_model_then_thought", [Member{"st", [], ["CtrlState"], ""}, Member{"target_model", [], ["u64"], ""}, Member{"want", [], ["OptTier"], ""}], "ReconfigPlan", Some{"check_model_then_thought_fits"}, "check_model_then_thought", ["    match st {", "        CtrlState { has_model: b2r_local13, model_id: b2r_local14, has_thought: b2r_local15, thought: b2r_local16, seq: b2r_local17 } => {", "                let b2r_local18 = b2r_local13 && (b2r_local14 == target_model);", "                check_want(want, b2r_local18, target_model, b2r_local15, b2r_local16)", "            },", "    }"]},
    KFn{True{}, [], "plan_reconfig_pref", [Member{"pref", [], ["OptTier"], ""}, Member{"st", [], ["CtrlState"], ""}, Member{"target_model", [], ["u64"], ""}, Member{"mask", [], ["TierMask"], ""}, Member{"supports_thought", [], ["bool"], ""}], "ReconfigPlan", Some{"plan_reconfig_pref_fits"}, "plan_reconfig_pref", ["    match pref {", "        OptTier::NoTier => check_model_then_thought(st, target_model, OptTier::NoTier),", "        OptTier::SomeTier(b2r_local19) => {", "                let b2r_local20 = supports_thought && tier_mask_has(mask, b2r_local19);", "                if b2r_local20 {", "                    check_model_then_thought(st, target_model, OptTier::SomeTier(b2r_local19))", "                } else {", "                    ReconfigPlan::RejectUnsupportedThought(b2r_local19)", "                }", "            },", "    }"]},
    KFn{True{}, [], "plan_reconfig", [Member{"st", [], ["CtrlState"], ""}, Member{"target_model", [], ["u64"], ""}, Member{"req", [], ["EffortReq"], ""}, Member{"mask", [], ["TierMask"], ""}, Member{"supports_thought", [], ["bool"], ""}], "ReconfigPlan", Some{"plan_reconfig_fits"}, "plan_reconfig", ["    plan_reconfig_pref(preferred_tier(req), st, target_model, mask, supports_thought)"]},
    KFn{True{}, [], "verify_model_readback", [Member{"st", [], ["CtrlState"], ""}, Member{"expected_model", [], ["u64"], ""}, Member{"readback_ok", [], ["bool"], ""}, Member{"readback_model", [], ["u64"], ""}, Member{"new_seq", [], ["u64"], ""}], "ReadbackVerdict", None{}, "verify_model_readback", ["    match st {", "        CtrlState { has_model: b2r_local21, model_id: b2r_local22, has_thought: b2r_local23, thought: b2r_local24, seq: b2r_local25 } => {", "                let b2r_local26 = readback_ok && (readback_model == expected_model);", "                if b2r_local26 {", "                    ReadbackVerdict::RbOk(CtrlState { has_model: true, model_id: expected_model, has_thought: false, thought: OptTier::NoTier, seq: new_seq })", "                } else {", "                    ReadbackVerdict::RbRejectModel", "                }", "            },", "    }"]},
    KFn{True{}, [], "verify_thought_readback", [Member{"st", [], ["CtrlState"], ""}, Member{"expected_model", [], ["u64"], ""}, Member{"expected_tier", [], ["Tier"], ""}, Member{"readback_ok", [], ["bool"], ""}, Member{"readback_model", [], ["u64"], ""}, Member{"readback_has_thought", [], ["bool"], ""}, Member{"readback_tier", [], ["Tier"], ""}, Member{"new_seq", [], ["u64"], ""}], "ReadbackVerdict", None{}, "verify_thought_readback", ["    match st {", "        CtrlState { has_model: b2r_local27, model_id: b2r_local28, has_thought: b2r_local29, thought: b2r_local30, seq: b2r_local31 } => {", "                let b2r_local32 = readback_ok && (readback_model == expected_model);", "                {", "                    let b2r_local33 = readback_has_thought && tier_eq(readback_tier, expected_tier);", "                    if b2r_local32 {", "                        if b2r_local33 {", "                            ReadbackVerdict::RbOk(CtrlState { has_model: true, model_id: expected_model, has_thought: true, thought: OptTier::SomeTier(expected_tier), seq: new_seq })", "                        } else {", "                            ReadbackVerdict::RbRejectThought", "                        }", "                    } else {", "                        ReadbackVerdict::RbRejectModel", "                    }", "                }", "            },", "    }"]},
    KFn{True{}, [], "expected_parked_thought", [Member{"st", [], ["CtrlState"], ""}], "OptTier", None{}, "expected_parked_thought", ["    match st {", "        CtrlState { has_model: b2r_local34, model_id: b2r_local35, has_thought: b2r_local36, thought: b2r_local37, seq: b2r_local38 } => if b2r_local36 {", "                b2r_local37", "            } else {", "                OptTier::NoTier", "            },", "    }"]},
    KFn{True{}, [], "check_update_body", [Member{"has_model", [], ["bool"], ""}, Member{"model_id", [], ["u64"], ""}, Member{"has_thought", [], ["bool"], ""}, Member{"thought", [], ["OptTier"], ""}, Member{"update_seq", [], ["u64"], ""}, Member{"payload_well_formed", [], ["bool"], ""}, Member{"has_model_opt", [], ["bool"], ""}, Member{"reported_model", [], ["u64"], ""}, Member{"has_thought_opt", [], ["bool"], ""}, Member{"reported_thought", [], ["OptTier"], ""}], "DriftOutcome", Some{"check_update_body_fits"}, "check_update_body", ["    {", "        let b2r_local39 = payload_well_formed && (has_model_opt && (has_model && (reported_model == model_id)));", "        {", "            let b2r_local40 = if has_thought {", "                has_thought_opt && opt_tier_eq(reported_thought, thought)", "            } else {", "                true", "            };", "            if b2r_local39 && b2r_local40 {", "                DriftOutcome::DriftOk(CtrlState { has_model: true, model_id: model_id, has_thought: has_thought, thought: thought, seq: update_seq })", "            } else {", "                DriftOutcome::DriftDetected", "            }", "        }", "    }"]},
    KFn{True{}, [], "check_lane_update", [Member{"lane", [], ["ControlLane"], ""}, Member{"has_model", [], ["bool"], ""}, Member{"model_id", [], ["u64"], ""}, Member{"has_thought", [], ["bool"], ""}, Member{"thought", [], ["OptTier"], ""}, Member{"update_seq", [], ["u64"], ""}, Member{"payload_well_formed", [], ["bool"], ""}, Member{"has_model_opt", [], ["bool"], ""}, Member{"reported_model", [], ["u64"], ""}, Member{"has_thought_opt", [], ["bool"], ""}, Member{"reported_thought", [], ["OptTier"], ""}], "DriftOutcome", Some{"check_lane_update_fits"}, "check_lane_update", ["    match lane {", "        ControlLane::CtrlProvider => check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought),", "        ControlLane::CtrlSubscription => check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought),", "    }"]},
    KFn{True{}, [], "check_turn_config_update", [Member{"lane", [], ["ControlLane"], ""}, Member{"st", [], ["CtrlState"], ""}, Member{"update_seq", [], ["u64"], ""}, Member{"payload_well_formed", [], ["bool"], ""}, Member{"has_model_opt", [], ["bool"], ""}, Member{"reported_model", [], ["u64"], ""}, Member{"has_thought_opt", [], ["bool"], ""}, Member{"reported_thought", [], ["OptTier"], ""}], "DriftOutcome", Some{"check_turn_config_update_fits"}, "check_turn_config_update", ["    match st {", "        CtrlState { has_model: b2r_local41, model_id: b2r_local42, has_thought: b2r_local43, thought: b2r_local44, seq: b2r_local45 } => if update_seq < b2r_local45 {", "                DriftOutcome::StaleInvalidate", "            } else {", "                check_lane_update(lane, b2r_local41, b2r_local42, b2r_local43, b2r_local44, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)", "            },", "    }"]},
    KFn{True{}, [], "invalidate_controls", [Member{"st", [], ["CtrlState"], ""}, Member{"next_seq", [], ["u64"], ""}], "CtrlState", None{}, "invalidate_controls", ["    match st {", "        CtrlState { has_model: b2r_local46, model_id: b2r_local47, has_thought: b2r_local48, thought: b2r_local49, seq: b2r_local50 } => CtrlState { has_model: false, model_id: 0u64, has_thought: false, thought: OptTier::NoTier, seq: next_seq },", "    }"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn check_model_then_thought(st: CtrlState, target_model: u64, want: OptTier) -> ReconfigPlan", "    requires fits { specs.check_model_then_thought_fits (st) (target_model) (want) ≡ true }", "    ensures def_eq { result ≡ specs.check_model_then_thought (st) (target_model) (want) }", "{", "    match st {", "        CtrlState { has_model: b2r_local13, model_id: b2r_local14, has_thought: b2r_local15, thought: b2r_local16, seq: b2r_local17 } => {", "                let b2r_local18 = b2r_local13 && (b2r_local14 == target_model);", "                check_want(want, b2r_local18, target_model, b2r_local15, b2r_local16)", "            },", "    }", "}", "", "#[total]", "pub fn plan_reconfig_pref(pref: OptTier, st: CtrlState, target_model: u64, mask: TierMask, supports_thought: bool) -> ReconfigPlan", "    requires fits { specs.plan_reconfig_pref_fits (pref) (st) (target_model) (mask) (supports_thought) ≡ true }", "    ensures def_eq { result ≡ specs.plan_reconfig_pref (pref) (st) (target_model) (mask) (supports_thought) }", "{", "    match pref {", "        OptTier::NoTier => check_model_then_thought(st, target_model, OptTier::NoTier),", "        OptTier::SomeTier(b2r_local19) => {", "                let b2r_local20 = supports_thought && tier_mask_has(mask, b2r_local19);", "                if b2r_local20 {", "                    check_model_then_thought(st, target_model, OptTier::SomeTier(b2r_local19))", "                } else {", "                    ReconfigPlan::RejectUnsupportedThought(b2r_local19)", "                }", "            },", "    }", "}", "", "#[total]", "pub fn plan_reconfig(st: CtrlState, target_model: u64, req: EffortReq, mask: TierMask, supports_thought: bool) -> ReconfigPlan", "    requires fits { specs.plan_reconfig_fits (st) (target_model) (req) (mask) (supports_thought) ≡ true }", "    ensures def_eq { result ≡ specs.plan_reconfig (st) (target_model) (req) (mask) (supports_thought) }", "{", "    plan_reconfig_pref(preferred_tier(req), st, target_model, mask, supports_thought)", "}", "", "#[total]", "pub fn verify_model_readback(st: CtrlState, expected_model: u64, readback_ok: bool, readback_model: u64, new_seq: u64) -> ReadbackVerdict", "    ensures def_eq { result ≡ specs.verify_model_readback (st) (expected_model) (readback_ok) (readback_model) (new_seq) }", "{", "    match st {", "        CtrlState { has_model: b2r_local21, model_id: b2r_local22, has_thought: b2r_local23, thought: b2r_local24, seq: b2r_local25 } => {", "                let b2r_local26 = readback_ok && (readback_model == expected_model);", "                if b2r_local26 {", "                    ReadbackVerdict::RbOk(CtrlState { has_model: true, model_id: expected_model, has_thought: false, thought: OptTier::NoTier, seq: new_seq })", "                } else {", "                    ReadbackVerdict::RbRejectModel", "                }", "            },", "    }", "}", "", "#[total]", "pub fn verify_thought_readback(st: CtrlState, expected_model: u64, expected_tier: Tier, readback_ok: bool, readback_model: u64, readback_has_thought: bool, readback_tier: Tier, new_seq: u64) -> ReadbackVerdict", "    ensures def_eq { result ≡ specs.verify_thought_readback (st) (expected_model) (expected_tier) (readback_ok) (readback_model) (readback_has_thought) (readback_tier) (new_seq) }", "{", "    match st {", "        CtrlState { has_model: b2r_local27, model_id: b2r_local28, has_thought: b2r_local29, thought: b2r_local30, seq: b2r_local31 } => {", "                let b2r_local32 = readback_ok && (readback_model == expected_model);", "                {", "                    let b2r_local33 = readback_has_thought && tier_eq(readback_tier, expected_tier);", "                    if b2r_local32 {", "                        if b2r_local33 {", "                            ReadbackVerdict::RbOk(CtrlState { has_model: true, model_id: expected_model, has_thought: true, thought: OptTier::SomeTier(expected_tier), seq: new_seq })", "                        } else {", "                            ReadbackVerdict::RbRejectThought", "                        }", "                    } else {", "                        ReadbackVerdict::RbRejectModel", "                    }", "                }", "            },", "    }", "}", "", "#[total]", "pub fn expected_parked_thought(st: CtrlState) -> OptTier", "    ensures def_eq { result ≡ specs.expected_parked_thought (st) }", "{", "    match st {", "        CtrlState { has_model: b2r_local34, model_id: b2r_local35, has_thought: b2r_local36, thought: b2r_local37, seq: b2r_local38 } => if b2r_local36 {", "                b2r_local37", "            } else {", "                OptTier::NoTier", "            },", "    }", "}", "", "#[total]", "pub fn check_update_body(has_model: bool, model_id: u64, has_thought: bool, thought: OptTier, update_seq: u64, payload_well_formed: bool, has_model_opt: bool, reported_model: u64, has_thought_opt: bool, reported_thought: OptTier) -> DriftOutcome", "    requires fits { specs.check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) ≡ true }", "    ensures def_eq { result ≡ specs.check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) }", "{", "    {", "        let b2r_local39 = payload_well_formed && (has_model_opt && (has_model && (reported_model == model_id)));", "        {", "            let b2r_local40 = if has_thought {", "                has_thought_opt && opt_tier_eq(reported_thought, thought)", "            } else {", "                true", "            };", "            if b2r_local39 && b2r_local40 {", "                DriftOutcome::DriftOk(CtrlState { has_model: true, model_id: model_id, has_thought: has_thought, thought: thought, seq: update_seq })", "            } else {", "                DriftOutcome::DriftDetected", "            }", "        }", "    }", "}", "", "#[total]", "pub fn check_lane_update(lane: ControlLane, has_model: bool, model_id: u64, has_thought: bool, thought: OptTier, update_seq: u64, payload_well_formed: bool, has_model_opt: bool, reported_model: u64, has_thought_opt: bool, reported_thought: OptTier) -> DriftOutcome", "    requires fits { specs.check_lane_update_fits (lane) (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) ≡ true }", "    ensures def_eq { result ≡ specs.check_lane_update (lane) (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) }", "{", "    match lane {", "        ControlLane::CtrlProvider => check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought),", "        ControlLane::CtrlSubscription => check_update_body(has_model, model_id, has_thought, thought, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought),", "    }", "}", "", "#[total]", "pub fn check_turn_config_update(lane: ControlLane, st: CtrlState, update_seq: u64, payload_well_formed: bool, has_model_opt: bool, reported_model: u64, has_thought_opt: bool, reported_thought: OptTier) -> DriftOutcome", "    requires fits { specs.check_turn_config_update_fits (lane) (st) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) ≡ true }", "    ensures def_eq { result ≡ specs.check_turn_config_update (lane) (st) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought) }", "{", "    match st {", "        CtrlState { has_model: b2r_local41, model_id: b2r_local42, has_thought: b2r_local43, thought: b2r_local44, seq: b2r_local45 } => if update_seq < b2r_local45 {", "                DriftOutcome::StaleInvalidate", "            } else {", "                check_lane_update(lane, b2r_local41, b2r_local42, b2r_local43, b2r_local44, update_seq, payload_well_formed, has_model_opt, reported_model, has_thought_opt, reported_thought)", "            },", "    }", "}", "", "#[total]", "pub fn invalidate_controls(st: CtrlState, next_seq: u64) -> CtrlState", "    ensures def_eq { result ≡ specs.invalidate_controls (st) (next_seq) }", "{", "    match st {", "        CtrlState { has_model: b2r_local46, model_id: b2r_local47, has_thought: b2r_local48, thought: b2r_local49, seq: b2r_local50 } => CtrlState { has_model: false, model_id: 0u64, has_thought: false, thought: OptTier::NoTier, seq: next_seq },", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_2() -> List<&2, KItem>:
  [
    KFn{True{}, [], "provider_cost_is_unknown", [Member{"lane", [], ["ControlLane"], ""}], "bool", None{}, "provider_cost_is_unknown", ["    match lane {", "        ControlLane::CtrlProvider => true,", "        ControlLane::CtrlSubscription => true,", "    }"]},
    KFn{True{}, [], "rb_thought_cleared", [Member{"v", [], ["ReadbackVerdict"], ""}], "bool", Some{"rb_thought_cleared_fits"}, "rb_thought_cleared", ["    match v {", "        ReadbackVerdict::RbOk(b2r_local143) => match b2r_local143 {", "                CtrlState { has_model: b2r_local144, model_id: b2r_local145, has_thought: b2r_local146, thought: b2r_local147, seq: b2r_local148 } => (!b2r_local146) && opt_tier_eq(b2r_local147, OptTier::NoTier),", "            },", "        b2r_local149 => false,", "    }"]}
  ]

def kernel_text_2() -> {show_kernel(kernel_2()) == ["#[total]", "pub fn provider_cost_is_unknown(lane: ControlLane) -> bool", "    ensures def_eq { result ≡ specs.provider_cost_is_unknown (lane) }", "{", "    match lane {", "        ControlLane::CtrlProvider => true,", "        ControlLane::CtrlSubscription => true,", "    }", "}", "", "#[total]", "pub fn rb_thought_cleared(v: ReadbackVerdict) -> bool", "    requires fits { specs.rb_thought_cleared_fits (v) ≡ true }", "    ensures def_eq { result ≡ specs.rb_thought_cleared (v) }", "{", "    match v {", "        ReadbackVerdict::RbOk(b2r_local143) => match b2r_local143 {", "                CtrlState { has_model: b2r_local144, model_id: b2r_local145, has_thought: b2r_local146, thought: b2r_local147, seq: b2r_local148 } => (!b2r_local146) && opt_tier_eq(b2r_local147, OptTier::NoTier),", "            },", "        b2r_local149 => false,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), List.append(&2, KItem, kernel_1(), kernel_2()))

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["tier_to_nat", "tier_eq", "opt_tier_to_nat", "opt_tier_eq", "bool_to_nat", "tier_mask_has", "tier_mask_count", "family_emit_policy", "preferred_tier", "pick_first_tier", "clamp_tier", "check_want", "check_model_then_thought", "plan_reconfig_pref", "plan_reconfig", "verify_model_readback", "verify_thought_readback", "expected_parked_thought", "check_update_body", "check_lane_update", "check_turn_config_update", "invalidate_controls", "provider_cost_is_unknown", "rb_thought_cleared"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
