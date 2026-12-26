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
    SImp{ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}},
    SOther{""},
    SOther{"abbrev pub str_eq : List ℕ → List ℕ → Bool"},
    SOther{"str_eq a b = text_eq a b"},
    SOther{""},
    SOther{"abbrev pub str_is_empty : List ℕ → Bool"},
    SOther{"str_is_empty [] = true"},
    SOther{"str_is_empty (_ ∷ _) = false"},
    SOther{""},
    SData{DataDecl{"Tier", [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}]}},
    SOther{""},
    SData{DataDecl{"OptTier", [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}]}},
    SOther{""},
    SData{DataDecl{"TierMask", [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}]}},
    SOther{""},
    SData{DataDecl{"FamilyPolicy", [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}]}},
    SOther{""},
    SData{DataDecl{"EffortReq", [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}]}},
    SOther{""},
    SData{DataDecl{"ReconfigPlan", [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}]}},
    SOther{""},
    SData{DataDecl{"CtrlState", [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}]}},
    SOther{""},
    SData{DataDecl{"ReadbackVerdict", [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}]}},
    SOther{""},
    SData{DataDecl{"DriftOutcome", [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}]}},
    SOther{""},
    SData{DataDecl{"ControlLane", [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}]}},
    SOther{""},
    SOther{"abbrev pub tier_to_nat : Tier → ℕ"},
    SOther{"tier_to_nat t = (elim (t) [ TierLow ↦ 0 | TierMed ↦ 1 | TierHigh ↦ 2 | TierXHigh ↦ 3 ])"},
    SOther{""},
    SOther{"unfoldable pub tier_eq : Tier → Tier → Bool"},
    SOther{"tier_eq a b = (eqb ((tier_to_nat (a))) ((tier_to_nat (b))))"},
    SOther{""},
    SOther{"unfoldable pub opt_tier_to_nat : OptTier → ℕ"},
    SOther{"opt_tier_to_nat t = (elim (t) [ NoTier ↦ 0 | SomeTier b2r_local0 ↦ (((tier_to_nat (b2r_local0))) + (1)) ])"},
    SOther{""},
    SOther{"abbrev pub opt_tier_to_nat_fits : OptTier → Bool"},
    SOther{"opt_tier_to_nat_fits t = (elim (t) [ NoTier ↦ true | SomeTier b2r_local0 ↦ (ltb ((((tier_to_nat (b2r_local0))) + (1))) (18446744073709551616)) ])"},
    SOther{""},
    SOther{"unfoldable pub opt_tier_eq : OptTier → OptTier → Bool"},
    SOther{"opt_tier_eq a b = (eqb ((opt_tier_to_nat (a))) ((opt_tier_to_nat (b))))"},
    SOther{""},
    SOther{"abbrev pub opt_tier_eq_fits : OptTier → OptTier → Bool"},
    SOther{"opt_tier_eq_fits a b = (((opt_tier_to_nat_fits (a))) && ((opt_tier_to_nat_fits (b))))"},
    SOther{""},
    SOther{"abbrev pub bool_to_nat : Bool → ℕ"},
    SOther{"bool_to_nat b = (elim (b) [ true ↦ 1 | false ↦ 0 ])"},
    SOther{""},
    SOther{"abbrev pub tier_mask_has : TierMask → Tier → Bool"},
    SOther{"tier_mask_has mask tier = (elim (mask) [ MkTierMask b2r_local1 b2r_local2 b2r_local3 b2r_local4 ↦ (elim (tier) [ TierLow ↦ b2r_local1 | TierMed ↦ b2r_local2 | TierHigh ↦ b2r_local3 | TierXHigh ↦ b2r_local4 ]) ])"},
    SOther{""},
    SOther{"unfoldable pub tier_mask_count : TierMask → ℕ"},
    SOther{"tier_mask_count mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8)))))) ])"},
    SOther{""},
    SOther{"abbrev pub tier_mask_count_fits : TierMask → Bool"},
    SOther{"tier_mask_count_fits mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((ltb ((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) (18446744073709551616))) && ((((ltb ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))) (18446744073709551616))) && ((ltb ((((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))))) (18446744073709551616)))))) ])"},
    SOther{""},
    SOther{"unfoldable pub family_emit_policy : ℕ → FamilyPolicy"},
    SOther{"family_emit_policy tier_count = (elim (tier_count) [ zero ↦ EmitNothing | suc b2r_local9 ↦ (elim (b2r_local9) [ zero ↦ EmitBareOnly | suc b2r_local10 ↦ EmitTiersNoBare ]) ])"},
    SOther{""},
    SOther{"abbrev pub preferred_tier : EffortReq → OptTier"},
    SOther{"preferred_tier req = (elim (req) [ EffNone ↦ NoTier | EffOff ↦ NoTier | EffMinimal ↦ (SomeTier (TierLow)) | EffLow ↦ (SomeTier (TierLow)) | EffMed ↦ (SomeTier (TierMed)) | EffHigh ↦ (SomeTier (TierHigh)) | EffXHigh ↦ (SomeTier (TierXHigh)) | EffUnknown ↦ NoTier ])"},
    SOther{""},
    SOther{"unfoldable pub pick_first_tier : TierMask → Tier → Tier → Tier → Tier → OptTier"},
    SOther{"pick_first_tier mask t1 t2 t3 t4 = (cond ((tier_mask_has (mask) (t1))) ((SomeTier (t1))) ((cond ((tier_mask_has (mask) (t2))) ((SomeTier (t2))) ((cond ((tier_mask_has (mask) (t3))) ((SomeTier (t3))) ((cond ((tier_mask_has (mask) (t4))) ((SomeTier (t4))) (NoTier))))))))"},
    SOther{""},
    SOther{"unfoldable pub clamp_tier : TierMask → Tier → OptTier"},
    SOther{"clamp_tier mask desired = (elim (desired) [ TierLow ↦ (pick_first_tier (mask) (TierLow) (TierMed) (TierHigh) (TierXHigh)) | TierMed ↦ (pick_first_tier (mask) (TierMed) (TierLow) (TierHigh) (TierXHigh)) | TierHigh ↦ (pick_first_tier (mask) (TierHigh) (TierMed) (TierLow) (TierXHigh)) | TierXHigh ↦ (pick_first_tier (mask) (TierXHigh) (TierHigh) (TierMed) (TierLow)) ])"},
    SOther{""},
    SOther{"unfoldable pub check_want : OptTier → Bool → ℕ → Bool → OptTier → ReconfigPlan"},
    SOther{"check_want want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ (cond (model_ok) (CtrlReady) ((NeedSetModel (target_model)))) | SomeTier b2r_local11 ↦ (let b2r_local12 = ((has_thought) && ((opt_tier_eq (thought) ((SomeTier (b2r_local11)))))) in (cond (model_ok) ((cond (b2r_local12) (CtrlReady) ((NeedSetThought (b2r_local11))))) ((NeedSetModel (target_model))))) ])"},
    SOther{""},
    SOther{"abbrev pub check_want_fits : OptTier → Bool → ℕ → Bool → OptTier → Bool"},
    SOther{"check_want_fits want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ true | SomeTier b2r_local11 ↦ (opt_tier_eq_fits (thought) ((SomeTier (b2r_local11)))) ])"},
    SOther{""},
    SOther{"unfoldable pub check_model_then_thought : CtrlState → ℕ → OptTier → ReconfigPlan"},
    SOther{"check_model_then_thought st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])"},
    SOther{""},
    SOther{"abbrev pub check_model_then_thought_fits : CtrlState → ℕ → OptTier → Bool"},
    SOther{"check_model_then_thought_fits st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want_fits (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])"},
    SOther{""},
    SOther{"unfoldable pub plan_reconfig_pref : OptTier → CtrlState → ℕ → TierMask → Bool → ReconfigPlan"},
    SOther{"plan_reconfig_pref pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought (st) (target_model) ((SomeTier (b2r_local19))))) ((RejectUnsupportedThought (b2r_local19))))) ])"},
    SOther{""},
    SOther{"abbrev pub plan_reconfig_pref_fits : OptTier → CtrlState → ℕ → TierMask → Bool → Bool"},
    SOther{"plan_reconfig_pref_fits pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought_fits (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought_fits (st) (target_model) ((SomeTier (b2r_local19))))) (true))) ])"},
    SOther{""},
    SOther{"unfoldable pub plan_reconfig : CtrlState → ℕ → EffortReq → TierMask → Bool → ReconfigPlan"},
    SOther{"plan_reconfig st target_model req mask supports_thought = (plan_reconfig_pref ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))"},
    SOther{""},
    SOther{"abbrev pub plan_reconfig_fits : CtrlState → ℕ → EffortReq → TierMask → Bool → Bool"},
    SOther{"plan_reconfig_fits st target_model req mask supports_thought = (plan_reconfig_pref_fits ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))"},
    SOther{""},
    SOther{"unfoldable pub verify_model_readback : CtrlState → ℕ → Bool → ℕ → ℕ → ReadbackVerdict"},
    SOther{"verify_model_readback st expected_model readback_ok readback_model new_seq = (elim (st) [ MkCtrlState b2r_local21 b2r_local22 b2r_local23 b2r_local24 b2r_local25 ↦ (let b2r_local26 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (cond (b2r_local26) ((RbOk ((MkCtrlState (true) (expected_model) (false) (NoTier) (new_seq))))) (RbRejectModel))) ])"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use zero, suc", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data Tier : Type 0 where", "  TierLow : Tier", "  TierMed : Tier", "  TierHigh : Tier", "  TierXHigh : Tier", "", "pub data OptTier : Type 0 where", "  NoTier : OptTier", "  SomeTier : Tier → OptTier", "", "pub data TierMask : Type 0 where", "  MkTierMask : Bool → Bool → Bool → Bool → TierMask", "", "pub data FamilyPolicy : Type 0 where", "  EmitNothing : FamilyPolicy", "  EmitBareOnly : FamilyPolicy", "  EmitTiersNoBare : FamilyPolicy", "", "pub data EffortReq : Type 0 where", "  EffNone : EffortReq", "  EffOff : EffortReq", "  EffMinimal : EffortReq", "  EffLow : EffortReq", "  EffMed : EffortReq", "  EffHigh : EffortReq", "  EffXHigh : EffortReq", "  EffUnknown : EffortReq", "", "pub data ReconfigPlan : Type 0 where", "  CtrlReady : ReconfigPlan", "  NeedSetModel : ℕ → ReconfigPlan", "  NeedSetThought : Tier → ReconfigPlan", "  RejectUnsupportedThought : Tier → ReconfigPlan", "", "pub data CtrlState : Type 0 where", "  MkCtrlState : Bool → ℕ → Bool → OptTier → ℕ → CtrlState", "", "pub data ReadbackVerdict : Type 0 where", "  RbOk : CtrlState → ReadbackVerdict", "  RbRejectModel : ReadbackVerdict", "  RbRejectThought : ReadbackVerdict", "", "pub data DriftOutcome : Type 0 where", "  DriftOk : CtrlState → DriftOutcome", "  DriftDetected : DriftOutcome", "  StaleInvalidate : DriftOutcome", "", "pub data ControlLane : Type 0 where", "  CtrlProvider : ControlLane", "  CtrlSubscription : ControlLane", "", "abbrev pub tier_to_nat : Tier → ℕ", "tier_to_nat t = (elim (t) [ TierLow ↦ 0 | TierMed ↦ 1 | TierHigh ↦ 2 | TierXHigh ↦ 3 ])", "", "unfoldable pub tier_eq : Tier → Tier → Bool", "tier_eq a b = (eqb ((tier_to_nat (a))) ((tier_to_nat (b))))", "", "unfoldable pub opt_tier_to_nat : OptTier → ℕ", "opt_tier_to_nat t = (elim (t) [ NoTier ↦ 0 | SomeTier b2r_local0 ↦ (((tier_to_nat (b2r_local0))) + (1)) ])", "", "abbrev pub opt_tier_to_nat_fits : OptTier → Bool", "opt_tier_to_nat_fits t = (elim (t) [ NoTier ↦ true | SomeTier b2r_local0 ↦ (ltb ((((tier_to_nat (b2r_local0))) + (1))) (18446744073709551616)) ])", "", "unfoldable pub opt_tier_eq : OptTier → OptTier → Bool", "opt_tier_eq a b = (eqb ((opt_tier_to_nat (a))) ((opt_tier_to_nat (b))))", "", "abbrev pub opt_tier_eq_fits : OptTier → OptTier → Bool", "opt_tier_eq_fits a b = (((opt_tier_to_nat_fits (a))) && ((opt_tier_to_nat_fits (b))))", "", "abbrev pub bool_to_nat : Bool → ℕ", "bool_to_nat b = (elim (b) [ true ↦ 1 | false ↦ 0 ])", "", "abbrev pub tier_mask_has : TierMask → Tier → Bool", "tier_mask_has mask tier = (elim (mask) [ MkTierMask b2r_local1 b2r_local2 b2r_local3 b2r_local4 ↦ (elim (tier) [ TierLow ↦ b2r_local1 | TierMed ↦ b2r_local2 | TierHigh ↦ b2r_local3 | TierXHigh ↦ b2r_local4 ]) ])", "", "unfoldable pub tier_mask_count : TierMask → ℕ", "tier_mask_count mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8)))))) ])", "", "abbrev pub tier_mask_count_fits : TierMask → Bool", "tier_mask_count_fits mask = (elim (mask) [ MkTierMask b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (((ltb ((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) (18446744073709551616))) && ((((ltb ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))) (18446744073709551616))) && ((ltb ((((((bool_to_nat (b2r_local5))) + ((bool_to_nat (b2r_local6))))) + ((((bool_to_nat (b2r_local7))) + ((bool_to_nat (b2r_local8))))))) (18446744073709551616)))))) ])", "", "unfoldable pub family_emit_policy : ℕ → FamilyPolicy", "family_emit_policy tier_count = (elim (tier_count) [ zero ↦ EmitNothing | suc b2r_local9 ↦ (elim (b2r_local9) [ zero ↦ EmitBareOnly | suc b2r_local10 ↦ EmitTiersNoBare ]) ])", "", "abbrev pub preferred_tier : EffortReq → OptTier", "preferred_tier req = (elim (req) [ EffNone ↦ NoTier | EffOff ↦ NoTier | EffMinimal ↦ (SomeTier (TierLow)) | EffLow ↦ (SomeTier (TierLow)) | EffMed ↦ (SomeTier (TierMed)) | EffHigh ↦ (SomeTier (TierHigh)) | EffXHigh ↦ (SomeTier (TierXHigh)) | EffUnknown ↦ NoTier ])", "", "unfoldable pub pick_first_tier : TierMask → Tier → Tier → Tier → Tier → OptTier", "pick_first_tier mask t1 t2 t3 t4 = (cond ((tier_mask_has (mask) (t1))) ((SomeTier (t1))) ((cond ((tier_mask_has (mask) (t2))) ((SomeTier (t2))) ((cond ((tier_mask_has (mask) (t3))) ((SomeTier (t3))) ((cond ((tier_mask_has (mask) (t4))) ((SomeTier (t4))) (NoTier))))))))", "", "unfoldable pub clamp_tier : TierMask → Tier → OptTier", "clamp_tier mask desired = (elim (desired) [ TierLow ↦ (pick_first_tier (mask) (TierLow) (TierMed) (TierHigh) (TierXHigh)) | TierMed ↦ (pick_first_tier (mask) (TierMed) (TierLow) (TierHigh) (TierXHigh)) | TierHigh ↦ (pick_first_tier (mask) (TierHigh) (TierMed) (TierLow) (TierXHigh)) | TierXHigh ↦ (pick_first_tier (mask) (TierXHigh) (TierHigh) (TierMed) (TierLow)) ])", "", "unfoldable pub check_want : OptTier → Bool → ℕ → Bool → OptTier → ReconfigPlan", "check_want want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ (cond (model_ok) (CtrlReady) ((NeedSetModel (target_model)))) | SomeTier b2r_local11 ↦ (let b2r_local12 = ((has_thought) && ((opt_tier_eq (thought) ((SomeTier (b2r_local11)))))) in (cond (model_ok) ((cond (b2r_local12) (CtrlReady) ((NeedSetThought (b2r_local11))))) ((NeedSetModel (target_model))))) ])", "", "abbrev pub check_want_fits : OptTier → Bool → ℕ → Bool → OptTier → Bool", "check_want_fits want model_ok target_model has_thought thought = (elim (want) [ NoTier ↦ true | SomeTier b2r_local11 ↦ (opt_tier_eq_fits (thought) ((SomeTier (b2r_local11)))) ])", "", "unfoldable pub check_model_then_thought : CtrlState → ℕ → OptTier → ReconfigPlan", "check_model_then_thought st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])", "", "abbrev pub check_model_then_thought_fits : CtrlState → ℕ → OptTier → Bool", "check_model_then_thought_fits st target_model want = (elim (st) [ MkCtrlState b2r_local13 b2r_local14 b2r_local15 b2r_local16 b2r_local17 ↦ (let b2r_local18 = ((b2r_local13) && ((eqb (b2r_local14) (target_model)))) in (check_want_fits (want) (b2r_local18) (target_model) (b2r_local15) (b2r_local16))) ])", "", "unfoldable pub plan_reconfig_pref : OptTier → CtrlState → ℕ → TierMask → Bool → ReconfigPlan", "plan_reconfig_pref pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought (st) (target_model) ((SomeTier (b2r_local19))))) ((RejectUnsupportedThought (b2r_local19))))) ])", "", "abbrev pub plan_reconfig_pref_fits : OptTier → CtrlState → ℕ → TierMask → Bool → Bool", "plan_reconfig_pref_fits pref st target_model mask supports_thought = (elim (pref) [ NoTier ↦ (check_model_then_thought_fits (st) (target_model) (NoTier)) | SomeTier b2r_local19 ↦ (let b2r_local20 = ((supports_thought) && ((tier_mask_has (mask) (b2r_local19)))) in (cond (b2r_local20) ((check_model_then_thought_fits (st) (target_model) ((SomeTier (b2r_local19))))) (true))) ])", "", "unfoldable pub plan_reconfig : CtrlState → ℕ → EffortReq → TierMask → Bool → ReconfigPlan", "plan_reconfig st target_model req mask supports_thought = (plan_reconfig_pref ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))", "", "abbrev pub plan_reconfig_fits : CtrlState → ℕ → EffortReq → TierMask → Bool → Bool", "plan_reconfig_fits st target_model req mask supports_thought = (plan_reconfig_pref_fits ((preferred_tier (req))) (st) (target_model) (mask) (supports_thought))", "", "unfoldable pub verify_model_readback : CtrlState → ℕ → Bool → ℕ → ℕ → ReadbackVerdict", "verify_model_readback st expected_model readback_ok readback_model new_seq = (elim (st) [ MkCtrlState b2r_local21 b2r_local22 b2r_local23 b2r_local24 b2r_local25 ↦ (let b2r_local26 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (cond (b2r_local26) ((RbOk ((MkCtrlState (true) (expected_model) (false) (NoTier) (new_seq))))) (RbRejectModel))) ])"] : List<&2, String>}:
  {==}

def spec_parts_1() -> List<&2, SpecPart>:
  [
    SOther{""},
    SOther{"unfoldable pub verify_thought_readback : CtrlState → ℕ → Tier → Bool → ℕ → Bool → Tier → ℕ → ReadbackVerdict"},
    SOther{"verify_thought_readback st expected_model expected_tier readback_ok readback_model readback_has_thought readback_tier new_seq = (elim (st) [ MkCtrlState b2r_local27 b2r_local28 b2r_local29 b2r_local30 b2r_local31 ↦ (let b2r_local32 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (let b2r_local33 = ((readback_has_thought) && ((tier_eq (readback_tier) (expected_tier)))) in (cond (b2r_local32) ((cond (b2r_local33) ((RbOk ((MkCtrlState (true) (expected_model) (true) ((SomeTier (expected_tier))) (new_seq))))) (RbRejectThought))) (RbRejectModel)))) ])"},
    SOther{""},
    SOther{"unfoldable pub expected_parked_thought : CtrlState → OptTier"},
    SOther{"expected_parked_thought st = (elim (st) [ MkCtrlState b2r_local34 b2r_local35 b2r_local36 b2r_local37 b2r_local38 ↦ (cond (b2r_local36) (b2r_local37) (NoTier)) ])"},
    SOther{""},
    SOther{"unfoldable pub check_update_body : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome"},
    SOther{"check_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (let b2r_local40 = (cond (has_thought) (((has_thought_opt) && ((opt_tier_eq (reported_thought) (thought))))) (true)) in (cond (((b2r_local39) && (b2r_local40))) ((DriftOk ((MkCtrlState (true) (model_id) (has_thought) (thought) (update_seq))))) (DriftDetected))))"},
    SOther{""},
    SOther{"abbrev pub check_update_body_fits : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool"},
    SOther{"check_update_body_fits has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (cond (has_thought) ((opt_tier_eq_fits (reported_thought) (thought))) (true)))"},
    SOther{""},
    SOther{"unfoldable pub check_lane_update : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome"},
    SOther{"check_lane_update lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])"},
    SOther{""},
    SOther{"abbrev pub check_lane_update_fits : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool"},
    SOther{"check_lane_update_fits lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])"},
    SOther{""},
    SOther{"unfoldable pub check_turn_config_update : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome"},
    SOther{"check_turn_config_update lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (StaleInvalidate) ((check_lane_update (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])"},
    SOther{""},
    SOther{"abbrev pub check_turn_config_update_fits : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool"},
    SOther{"check_turn_config_update_fits lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (true) ((check_lane_update_fits (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])"},
    SOther{""},
    SOther{"unfoldable pub invalidate_controls : CtrlState → ℕ → CtrlState"},
    SOther{"invalidate_controls st next_seq = (elim (st) [ MkCtrlState b2r_local46 b2r_local47 b2r_local48 b2r_local49 b2r_local50 ↦ (MkCtrlState (false) (0) (false) (NoTier) (next_seq)) ])"},
    SOther{""},
    SOther{"unfoldable pub provider_cost_is_unknown : ControlLane → Bool"},
    SOther{"provider_cost_is_unknown lane = (elim (lane) [ CtrlProvider ↦ true | CtrlSubscription ↦ true ])"},
    SOther{""},
    SOther{"unfoldable pub rb_thought_cleared : ReadbackVerdict → Bool"},
    SOther{"rb_thought_cleared v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (((not (b2r_local146))) && ((opt_tier_eq (b2r_local147) (NoTier)))) ]) | RbRejectModel ↦ false | RbRejectThought ↦ false ])"},
    SOther{""},
    SOther{"abbrev pub rb_thought_cleared_fits : ReadbackVerdict → Bool"},
    SOther{"rb_thought_cleared_fits v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (opt_tier_eq_fits (b2r_local147) (NoTier)) ]) | RbRejectModel ↦ true | RbRejectThought ↦ true ])"}
  ]

def spec_parts_text_1() -> {show_spec_parts(spec_parts_1()) == ["", "unfoldable pub verify_thought_readback : CtrlState → ℕ → Tier → Bool → ℕ → Bool → Tier → ℕ → ReadbackVerdict", "verify_thought_readback st expected_model expected_tier readback_ok readback_model readback_has_thought readback_tier new_seq = (elim (st) [ MkCtrlState b2r_local27 b2r_local28 b2r_local29 b2r_local30 b2r_local31 ↦ (let b2r_local32 = ((readback_ok) && ((eqb (readback_model) (expected_model)))) in (let b2r_local33 = ((readback_has_thought) && ((tier_eq (readback_tier) (expected_tier)))) in (cond (b2r_local32) ((cond (b2r_local33) ((RbOk ((MkCtrlState (true) (expected_model) (true) ((SomeTier (expected_tier))) (new_seq))))) (RbRejectThought))) (RbRejectModel)))) ])", "", "unfoldable pub expected_parked_thought : CtrlState → OptTier", "expected_parked_thought st = (elim (st) [ MkCtrlState b2r_local34 b2r_local35 b2r_local36 b2r_local37 b2r_local38 ↦ (cond (b2r_local36) (b2r_local37) (NoTier)) ])", "", "unfoldable pub check_update_body : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_update_body has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (let b2r_local40 = (cond (has_thought) (((has_thought_opt) && ((opt_tier_eq (reported_thought) (thought))))) (true)) in (cond (((b2r_local39) && (b2r_local40))) ((DriftOk ((MkCtrlState (true) (model_id) (has_thought) (thought) (update_seq))))) (DriftDetected))))", "", "abbrev pub check_update_body_fits : Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_update_body_fits has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (let b2r_local39 = ((payload_well_formed) && (((has_model_opt) && (((has_model) && ((eqb (reported_model) (model_id)))))))) in (cond (has_thought) ((opt_tier_eq_fits (reported_thought) (thought))) (true)))", "", "unfoldable pub check_lane_update : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_lane_update lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])", "", "abbrev pub check_lane_update_fits : ControlLane → Bool → ℕ → Bool → OptTier → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_lane_update_fits lane has_model model_id has_thought thought update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (lane) [ CtrlProvider ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) | CtrlSubscription ↦ (check_update_body_fits (has_model) (model_id) (has_thought) (thought) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)) ])", "", "unfoldable pub check_turn_config_update : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → DriftOutcome", "check_turn_config_update lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (StaleInvalidate) ((check_lane_update (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])", "", "abbrev pub check_turn_config_update_fits : ControlLane → CtrlState → ℕ → Bool → Bool → ℕ → Bool → OptTier → Bool", "check_turn_config_update_fits lane st update_seq payload_well_formed has_model_opt reported_model has_thought_opt reported_thought = (elim (st) [ MkCtrlState b2r_local41 b2r_local42 b2r_local43 b2r_local44 b2r_local45 ↦ (cond ((ltb (update_seq) (b2r_local45))) (true) ((check_lane_update_fits (lane) (b2r_local41) (b2r_local42) (b2r_local43) (b2r_local44) (update_seq) (payload_well_formed) (has_model_opt) (reported_model) (has_thought_opt) (reported_thought)))) ])", "", "unfoldable pub invalidate_controls : CtrlState → ℕ → CtrlState", "invalidate_controls st next_seq = (elim (st) [ MkCtrlState b2r_local46 b2r_local47 b2r_local48 b2r_local49 b2r_local50 ↦ (MkCtrlState (false) (0) (false) (NoTier) (next_seq)) ])", "", "unfoldable pub provider_cost_is_unknown : ControlLane → Bool", "provider_cost_is_unknown lane = (elim (lane) [ CtrlProvider ↦ true | CtrlSubscription ↦ true ])", "", "unfoldable pub rb_thought_cleared : ReadbackVerdict → Bool", "rb_thought_cleared v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (((not (b2r_local146))) && ((opt_tier_eq (b2r_local147) (NoTier)))) ]) | RbRejectModel ↦ false | RbRejectThought ↦ false ])", "", "abbrev pub rb_thought_cleared_fits : ReadbackVerdict → Bool", "rb_thought_cleared_fits v = (elim (v) [ RbOk b2r_local143 ↦ (elim (b2r_local143) [ MkCtrlState b2r_local144 b2r_local145 b2r_local146 b2r_local147 b2r_local148 ↦ (opt_tier_eq_fits (b2r_local147) (NoTier)) ]) | RbRejectModel ↦ true | RbRejectThought ↦ true ])"] : List<&2, String>}:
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
    Note{""},
    Specs{"senpi_controls", [["ControlLane", "CtrlState", "DriftDetected", "EffHigh", "EffXHigh", "EmitBareOnly"], ["EmitNothing", "EmitTiersNoBare", "MkCtrlState", "MkTierMask", "NoTier", "OptTier"], ["RbRejectModel", "RbRejectThought", "RejectUnsupportedThought", "SomeTier"], ["StaleInvalidate", "Tier", "TierHigh", "TierLow", "TierMask", "TierXHigh"], ["check_turn_config_update", "clamp_tier", "expected_parked_thought"], ["family_emit_policy", "invalidate_controls", "plan_reconfig"], ["provider_cost_is_unknown", "rb_thought_cleared", "tier_mask_has"], ["verify_model_readback", "verify_thought_readback"]]},
    Has{KLaw{[], "family_zero_emits_nothing", None{}, ["", "        family_emit_policy 0 ≡ EmitNothing", "    "]}},
    Has{KLaw{[], "family_one_emits_bare_only", None{}, ["", "        family_emit_policy 1 ≡ EmitBareOnly", "    "]}},
    Has{KLaw{[], "family_two_plus_emits_tiers_no_bare", None{}, ["", "        (rest : ℕ) →", "        family_emit_policy (2 + rest) ≡ EmitTiersNoBare", "    "]}},
    Has{KLaw{[], "clamp_tier_keeps_supported", None{}, ["", "        (mask : TierMask) → (t : Tier) →", "        tier_mask_has mask t ≡ true →", "        clamp_tier mask t ≡ SomeTier t", "    "]}},
    Has{KLaw{[], "plan_reconfig_rejects_unsupported_thought", None{}, ["", "        (st : CtrlState) → (target_model : ℕ) → (mask : TierMask) →", "        plan_reconfig st target_model EffHigh mask false", "        ≡ RejectUnsupportedThought TierHigh", "    "]}},
    Has{KLaw{[], "plan_reconfig_rejects_unmasked_tier", None{}, ["", "        (st : CtrlState) → (target_model : ℕ) → (supports : Bool) →", "        plan_reconfig", "            st", "            target_model", "            EffXHigh", "            (MkTierMask true true true false)", "            supports", "        ≡ RejectUnsupportedThought TierXHigh", "    "]}},
    Has{KLaw{[], "model_readback_mismatch_rejected", None{}, ["", "        (st : CtrlState) → (expected gap new_seq : ℕ) →", "        verify_model_readback st expected true (expected + (1 + gap)) new_seq", "        ≡ RbRejectModel", "    "]}},
    Has{KLaw{[], "model_readback_clears_stale_thought", None{}, ["", "        (st : CtrlState) → (expected new_seq : ℕ) →", "        rb_thought_cleared (verify_model_readback st expected true expected new_seq)", "        ≡ true", "    "]}},
    Has{KLaw{[], "thought_readback_checks_model", None{}, ["", "        (st : CtrlState) → (expected_model gap : ℕ) → (expected_tier : Tier) →", "        (has_t : Bool) → (rb_tier : Tier) → (new_seq : ℕ) →", "        verify_thought_readback", "            st", "            expected_model", "            expected_tier", "            true", "            (expected_model + (1 + gap))", "            has_t", "            rb_tier", "            new_seq", "        ≡ RbRejectModel", "    "]}},
    Has{KLaw{[], "thought_readback_checks_thought", None{}, ["", "        (st : CtrlState) → (expected_model : ℕ) → (expected_tier rb_tier : Tier) →", "        (new_seq : ℕ) →", "        verify_thought_readback", "            st", "            expected_model", "            expected_tier", "            true", "            expected_model", "            false", "            rb_tier", "            new_seq", "        ≡ RbRejectThought", "    "]}},
    Has{KLaw{[], "parked_thought_equals_verified_active", None{}, ["", "        (hm : Bool) → (m : ℕ) → (t : OptTier) → (s : ℕ) →", "        expected_parked_thought (MkCtrlState hm m true t s) ≡ t", "    "]}},
    Has{KLaw{[], "parked_thought_none_when_unverified", None{}, ["", "        (hm : Bool) → (m : ℕ) → (t : OptTier) → (s : ℕ) →", "        expected_parked_thought (MkCtrlState hm m false t s) ≡ NoTier", "    "]}},
    Has{KLaw{[], "stale_seq_never_overwrites_controls", None{}, ["", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (update_seq gap : ℕ) → (wf hmo : Bool) → (rm : ℕ) → (hto : Bool) →", "        (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t (update_seq + (1 + gap)))", "            update_seq", "            wf", "            hmo", "            rm", "            hto", "            rt", "        ≡ StaleInvalidate", "    "]}},
    Has{KLaw{[], "malformed_config_update_drifts", None{}, ["", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq gap : ℕ) → (hmo : Bool) → (rm : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t seq)", "            (seq + gap)", "            false", "            hmo", "            rm", "            hto", "            rt", "        ≡ DriftDetected", "    "]}},
    Has{KLaw{[], "empty_model_config_update_drifts", None{}, ["", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq gap rm : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t seq)", "            (seq + gap)", "            true", "            false", "            rm", "            hto", "            rt", "        ≡ DriftDetected", "    "]}},
    Has{KLaw{[], "model_drift_detected_both_lanes", None{}, ["", "        (lane : ControlLane) → (m gap : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq sgap : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m ht t seq)", "            (seq + sgap)", "            true", "            true", "            (m + (1 + gap))", "            hto", "            rt", "        ≡ DriftDetected", "    "]}},
    Has{KLaw{[], "omitted_thought_drifts_both_lanes", None{}, ["", "        (lane : ControlLane) → (m : ℕ) → (t : OptTier) → (seq sgap : ℕ) →", "        (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m true t seq)", "            (seq + sgap)", "            true", "            true", "            m", "            false", "            rt", "        ≡ DriftDetected", "    "]}},
    Has{KLaw{[], "thought_drift_detected_both_lanes", None{}, ["", "        (lane : ControlLane) → (m seq sgap : ℕ) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m true (SomeTier TierHigh) seq)", "            (seq + sgap)", "            true", "            true", "            m", "            true", "            (SomeTier TierLow)", "        ≡ DriftDetected", "    "]}},
    Has{KLaw{[], "invalidate_clears_verified_controls", None{}, ["", "        (st : CtrlState) → (next_seq : ℕ) →", "        invalidate_controls st next_seq ≡ MkCtrlState false 0 false NoTier next_seq", "    "]}},
    Has{KLaw{[], "cost_unknown", None{}, ["", "        (lane : ControlLane) →", "        provider_cost_is_unknown lane ≡ true", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "", "ghost {", "    from Rattle.senpi_controls.specs use", "        ControlLane, CtrlState, DriftDetected, EffHigh, EffXHigh, EmitBareOnly,", "        EmitNothing, EmitTiersNoBare, MkCtrlState, MkTierMask, NoTier, OptTier,", "        RbRejectModel, RbRejectThought, RejectUnsupportedThought, SomeTier,", "        StaleInvalidate, Tier, TierHigh, TierLow, TierMask, TierXHigh,", "        check_turn_config_update, clamp_tier, expected_parked_thought,", "        family_emit_policy, invalidate_controls, plan_reconfig,", "        provider_cost_is_unknown, rb_thought_cleared, tier_mask_has,", "        verify_model_readback, verify_thought_readback", "};", "", "#[total]", "pub fn family_zero_emits_nothing()", "    ensures {", "        family_emit_policy 0 ≡ EmitNothing", "    }", "{}", "", "#[total]", "pub fn family_one_emits_bare_only()", "    ensures {", "        family_emit_policy 1 ≡ EmitBareOnly", "    }", "{}", "", "#[total]", "pub fn family_two_plus_emits_tiers_no_bare()", "    ensures {", "        (rest : ℕ) →", "        family_emit_policy (2 + rest) ≡ EmitTiersNoBare", "    }", "{}", "", "#[total]", "pub fn clamp_tier_keeps_supported()", "    ensures {", "        (mask : TierMask) → (t : Tier) →", "        tier_mask_has mask t ≡ true →", "        clamp_tier mask t ≡ SomeTier t", "    }", "{}", "", "#[total]", "pub fn plan_reconfig_rejects_unsupported_thought()", "    ensures {", "        (st : CtrlState) → (target_model : ℕ) → (mask : TierMask) →", "        plan_reconfig st target_model EffHigh mask false", "        ≡ RejectUnsupportedThought TierHigh", "    }", "{}", "", "#[total]", "pub fn plan_reconfig_rejects_unmasked_tier()", "    ensures {", "        (st : CtrlState) → (target_model : ℕ) → (supports : Bool) →", "        plan_reconfig", "            st", "            target_model", "            EffXHigh", "            (MkTierMask true true true false)", "            supports", "        ≡ RejectUnsupportedThought TierXHigh", "    }", "{}", "", "#[total]", "pub fn model_readback_mismatch_rejected()", "    ensures {", "        (st : CtrlState) → (expected gap new_seq : ℕ) →", "        verify_model_readback st expected true (expected + (1 + gap)) new_seq", "        ≡ RbRejectModel", "    }", "{}", "", "#[total]", "pub fn model_readback_clears_stale_thought()", "    ensures {", "        (st : CtrlState) → (expected new_seq : ℕ) →", "        rb_thought_cleared (verify_model_readback st expected true expected new_seq)", "        ≡ true", "    }", "{}", "", "#[total]", "pub fn thought_readback_checks_model()", "    ensures {", "        (st : CtrlState) → (expected_model gap : ℕ) → (expected_tier : Tier) →", "        (has_t : Bool) → (rb_tier : Tier) → (new_seq : ℕ) →", "        verify_thought_readback", "            st", "            expected_model", "            expected_tier", "            true", "            (expected_model + (1 + gap))", "            has_t", "            rb_tier", "            new_seq", "        ≡ RbRejectModel", "    }", "{}", "", "#[total]", "pub fn thought_readback_checks_thought()", "    ensures {", "        (st : CtrlState) → (expected_model : ℕ) → (expected_tier rb_tier : Tier) →", "        (new_seq : ℕ) →", "        verify_thought_readback", "            st", "            expected_model", "            expected_tier", "            true", "            expected_model", "            false", "            rb_tier", "            new_seq", "        ≡ RbRejectThought", "    }", "{}", "", "#[total]", "pub fn parked_thought_equals_verified_active()", "    ensures {", "        (hm : Bool) → (m : ℕ) → (t : OptTier) → (s : ℕ) →", "        expected_parked_thought (MkCtrlState hm m true t s) ≡ t", "    }", "{}", "", "#[total]", "pub fn parked_thought_none_when_unverified()", "    ensures {", "        (hm : Bool) → (m : ℕ) → (t : OptTier) → (s : ℕ) →", "        expected_parked_thought (MkCtrlState hm m false t s) ≡ NoTier", "    }", "{}", "", "#[total]", "pub fn stale_seq_never_overwrites_controls()", "    ensures {", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (update_seq gap : ℕ) → (wf hmo : Bool) → (rm : ℕ) → (hto : Bool) →", "        (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t (update_seq + (1 + gap)))", "            update_seq", "            wf", "            hmo", "            rm", "            hto", "            rt", "        ≡ StaleInvalidate", "    }", "{}", "", "#[total]", "pub fn malformed_config_update_drifts()", "    ensures {", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq gap : ℕ) → (hmo : Bool) → (rm : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t seq)", "            (seq + gap)", "            false", "            hmo", "            rm", "            hto", "            rt", "        ≡ DriftDetected", "    }", "{}", "", "#[total]", "pub fn empty_model_config_update_drifts()", "    ensures {", "        (lane : ControlLane) → (hm : Bool) → (m : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq gap rm : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState hm m ht t seq)", "            (seq + gap)", "            true", "            false", "            rm", "            hto", "            rt", "        ≡ DriftDetected", "    }", "{}", "", "#[total]", "pub fn model_drift_detected_both_lanes()", "    ensures {", "        (lane : ControlLane) → (m gap : ℕ) → (ht : Bool) → (t : OptTier) →", "        (seq sgap : ℕ) → (hto : Bool) → (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m ht t seq)", "            (seq + sgap)", "            true", "            true", "            (m + (1 + gap))", "            hto", "            rt", "        ≡ DriftDetected", "    }", "{}", "", "#[total]", "pub fn omitted_thought_drifts_both_lanes()", "    ensures {", "        (lane : ControlLane) → (m : ℕ) → (t : OptTier) → (seq sgap : ℕ) →", "        (rt : OptTier) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m true t seq)", "            (seq + sgap)", "            true", "            true", "            m", "            false", "            rt", "        ≡ DriftDetected", "    }", "{}", "", "#[total]", "pub fn thought_drift_detected_both_lanes()", "    ensures {", "        (lane : ControlLane) → (m seq sgap : ℕ) →", "        check_turn_config_update", "            lane", "            (MkCtrlState true m true (SomeTier TierHigh) seq)", "            (seq + sgap)", "            true", "            true", "            m", "            true", "            (SomeTier TierLow)", "        ≡ DriftDetected", "    }", "{}", "", "#[total]", "pub fn invalidate_clears_verified_controls()", "    ensures {", "        (st : CtrlState) → (next_seq : ℕ) →", "        invalidate_controls st next_seq ≡ MkCtrlState false 0 false NoTier next_seq", "    }", "{}", "", "#[total]", "pub fn cost_unknown()", "    ensures {", "        (lane : ControlLane) →", "        provider_cost_is_unknown lane ≡ true", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  laws_rt_0()

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_controls") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["family_zero_emits_nothing", "family_one_emits_bare_only", "family_two_plus_emits_tiers_no_bare", "clamp_tier_keeps_supported", "plan_reconfig_rejects_unsupported_thought", "plan_reconfig_rejects_unmasked_tier", "model_readback_mismatch_rejected", "model_readback_clears_stale_thought", "thought_readback_checks_model", "thought_readback_checks_thought", "parked_thought_equals_verified_active", "parked_thought_none_when_unverified", "stale_seq_never_overwrites_controls", "malformed_config_update_drifts", "empty_model_config_update_drifts", "model_drift_detected_both_lanes", "omitted_thought_drifts_both_lanes", "thought_drift_detected_both_lanes", "invalidate_clears_verified_controls", "cost_unknown"] : List<&2, String>}:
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
    -f_check_turn_config_update: K.ControlLane -> K.CtrlState -> Nat -> Bool -> Bool -> Nat -> Bool -> K.OptTier -> K.DriftOutcome,
    -f_clamp_tier: K.TierMask -> K.Tier -> K.OptTier,
    -f_expected_parked_thought: K.CtrlState -> K.OptTier,
    -f_family_emit_policy: Nat -> K.FamilyPolicy,
    -f_invalidate_controls: K.CtrlState -> Nat -> K.CtrlState
  }

type OpsG2 is Data:
  OpsG2{
    -f_plan_reconfig: K.CtrlState -> Nat -> K.EffortReq -> K.TierMask -> Bool -> K.ReconfigPlan,
    -f_provider_cost_is_unknown: K.ControlLane -> Bool,
    -f_rb_thought_cleared: K.ReadbackVerdict -> Bool,
    -f_tier_mask_has: K.TierMask -> K.Tier -> Bool,
    -f_verify_model_readback: K.CtrlState -> Nat -> Bool -> Nat -> Nat -> K.ReadbackVerdict,
    -f_verify_thought_readback: K.CtrlState -> Nat -> K.Tier -> Bool -> Nat -> Bool -> K.Tier -> Nat -> K.ReadbackVerdict
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => K.check_turn_config_update(v0, v1, v2, v3, v4, v5, v6, v7), v0 => v1 => K.clamp_tier(v0, v1), v0 => K.expected_parked_thought(v0), v0 => K.family_emit_policy(v0), v0 => v1 => K.invalidate_controls(v0, v1)},
    OpsG2{v0 => v1 => v2 => v3 => v4 => K.plan_reconfig(v0, v1, v2, v3, v4), v0 => K.provider_cost_is_unknown(v0), v0 => L.rb_thought_cleared(v0), v0 => v1 => K.tier_mask_has(v0, v1), v0 => v1 => v2 => v3 => v4 => K.verify_model_readback(v0, v1, v2, v3, v4), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => K.verify_thought_readback(v0, v1, v2, v3, v4, v5, v6, v7)}
  }

def AddOne_g(gg: OpsG0) -> Type:
  match gg:
    case OpsG0{_, _, _, _, _, _, add, _}: @-n: Nat -> {add(n, 1n) == 1n+n : Nat}

def AddOne(ops: Ops) -> Type:
  match ops:
    case Ops{gg, _, _}: AddOne_g(gg)

type Ty is Data:
  Bad{}
  Num{}
  Boo{}
  T_ControlLane{}
  T_CtrlState{}
  T_DriftOutcome{}
  T_EffortReq{}
  T_FamilyPolicy{}
  T_OptTier{}
  T_ReadbackVerdict{}
  T_ReconfigPlan{}
  T_Tier{}
  T_TierMask{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_ControlLane{}: K.ControlLane
    case T_CtrlState{}: K.CtrlState
    case T_DriftOutcome{}: K.DriftOutcome
    case T_EffortReq{}: K.EffortReq
    case T_FamilyPolicy{}: K.FamilyPolicy
    case T_OptTier{}: K.OptTier
    case T_ReadbackVerdict{}: K.ReadbackVerdict
    case T_ReconfigPlan{}: K.ReconfigPlan
    case T_Tier{}: K.Tier
    case T_TierMask{}: K.TierMask

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_ControlLane{}: "ControlLane"
    case T_CtrlState{}: "CtrlState"
    case T_DriftOutcome{}: "DriftOutcome"
    case T_EffortReq{}: "EffortReq"
    case T_FamilyPolicy{}: "FamilyPolicy"
    case T_OptTier{}: "OptTier"
    case T_ReadbackVerdict{}: "ReadbackVerdict"
    case T_ReconfigPlan{}: "ReconfigPlan"
    case T_Tier{}: "Tier"
    case T_TierMask{}: "TierMask"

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
  Bool.pick(Ty, String.eq(s, "ontrolLane"), T_ControlLane{}, Bool.pick(Ty, String.eq(s, "trlState"), T_CtrlState{}, Bad{}))

def rt_type_of_n_3(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "eadbackVerdict"), T_ReadbackVerdict{}, Bool.pick(Ty, String.eq(s, "econfigPlan"), T_ReconfigPlan{}, Bad{}))

def rt_type_of_n_4(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ier"), T_Tier{}, Bool.pick(Ty, String.eq(s, "ierMask"), T_TierMask{}, Bad{}))

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 70), Bool.pick(Ty, U32.is_lt(c, 68), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "ool"), Boo{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), rt_type_of_n_2(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "riftOutcome"), T_DriftOutcome{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), Bool.pick(Ty, String.eq(r, "ffortReq"), T_EffortReq{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 70), Bool.pick(Ty, String.eq(r, "amilyPolicy"), T_FamilyPolicy{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "ptTier"), T_OptTier{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 82), rt_type_of_n_3(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 84), rt_type_of_n_4(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{})))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_n_6(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ontrolLane"), T_ControlLane{}, Bool.pick(Ty, String.eq(s, "trlState"), T_CtrlState{}, Bad{}))

def bend_type_of_n_7(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "eadbackVerdict"), T_ReadbackVerdict{}, Bool.pick(Ty, String.eq(s, "econfigPlan"), T_ReconfigPlan{}, Bad{}))

def bend_type_of_n_8(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ier"), T_Tier{}, Bool.pick(Ty, String.eq(s, "ierMask"), T_TierMask{}, Bad{}))

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 70), Bool.pick(Ty, U32.is_lt(c, 68), Bool.pick(Ty, U32.is_eq(c, 67), bend_type_of_n_6(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "riftOutcome"), T_DriftOutcome{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), Bool.pick(Ty, String.eq(r, "ffortReq"), T_EffortReq{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 70), Bool.pick(Ty, String.eq(r, "amilyPolicy"), T_FamilyPolicy{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "ptTier"), T_OptTier{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 82), bend_type_of_n_7(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 84), bend_type_of_n_8(r), Bad{}))))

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

def same_T_ControlLane(-ops: Ops, loose: Bool, -x: K.ControlLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ControlLane{}, y}: {x == y : K.ControlLane}
    case _: bad_prop(loose)

def same_T_CtrlState(-ops: Ops, loose: Bool, -x: K.CtrlState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CtrlState{}, y}: {x == y : K.CtrlState}
    case _: bad_prop(loose)

def same_T_DriftOutcome(-ops: Ops, loose: Bool, -x: K.DriftOutcome, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DriftOutcome{}, y}: {x == y : K.DriftOutcome}
    case _: bad_prop(loose)

def same_T_EffortReq(-ops: Ops, loose: Bool, -x: K.EffortReq, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EffortReq{}, y}: {x == y : K.EffortReq}
    case _: bad_prop(loose)

def same_T_FamilyPolicy(-ops: Ops, loose: Bool, -x: K.FamilyPolicy, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_FamilyPolicy{}, y}: {x == y : K.FamilyPolicy}
    case _: bad_prop(loose)

def same_T_OptTier(-ops: Ops, loose: Bool, -x: K.OptTier, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OptTier{}, y}: {x == y : K.OptTier}
    case _: bad_prop(loose)

def same_T_ReadbackVerdict(-ops: Ops, loose: Bool, -x: K.ReadbackVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ReadbackVerdict{}, y}: {x == y : K.ReadbackVerdict}
    case _: bad_prop(loose)

def same_T_ReconfigPlan(-ops: Ops, loose: Bool, -x: K.ReconfigPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ReconfigPlan{}, y}: {x == y : K.ReconfigPlan}
    case _: bad_prop(loose)

def same_T_Tier(-ops: Ops, loose: Bool, -x: K.Tier, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_Tier{}, y}: {x == y : K.Tier}
    case _: bad_prop(loose)

def same_T_TierMask(-ops: Ops, loose: Bool, -x: K.TierMask, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TierMask{}, y}: {x == y : K.TierMask}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_ControlLane{}, x}: same_T_ControlLane(ops, loose, x, v)
    case Val{T_CtrlState{}, x}: same_T_CtrlState(ops, loose, x, v)
    case Val{T_DriftOutcome{}, x}: same_T_DriftOutcome(ops, loose, x, v)
    case Val{T_EffortReq{}, x}: same_T_EffortReq(ops, loose, x, v)
    case Val{T_FamilyPolicy{}, x}: same_T_FamilyPolicy(ops, loose, x, v)
    case Val{T_OptTier{}, x}: same_T_OptTier(ops, loose, x, v)
    case Val{T_ReadbackVerdict{}, x}: same_T_ReadbackVerdict(ops, loose, x, v)
    case Val{T_ReconfigPlan{}, x}: same_T_ReconfigPlan(ops, loose, x, v)
    case Val{T_Tier{}, x}: same_T_Tier(ops, loose, x, v)
    case Val{T_TierMask{}, x}: same_T_TierMask(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ControlLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ControlLane{}, x}: same_T_ControlLane(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CtrlState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CtrlState{}, x}: same_T_CtrlState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_DriftOutcome(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DriftOutcome{}, x}: same_T_DriftOutcome(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_EffortReq(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EffortReq{}, x}: same_T_EffortReq(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_FamilyPolicy(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_FamilyPolicy{}, x}: same_T_FamilyPolicy(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_OptTier(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OptTier{}, x}: same_T_OptTier(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ReadbackVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ReadbackVerdict{}, x}: same_T_ReadbackVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ReconfigPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ReconfigPlan{}, x}: same_T_ReconfigPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_Tier(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_Tier{}, x}: same_T_Tier(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_TierMask(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TierMask{}, x}: same_T_TierMask(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_ControlLane{}: same_at_T_ControlLane(ops, loose, u, v)
    case T_CtrlState{}: same_at_T_CtrlState(ops, loose, u, v)
    case T_DriftOutcome{}: same_at_T_DriftOutcome(ops, loose, u, v)
    case T_EffortReq{}: same_at_T_EffortReq(ops, loose, u, v)
    case T_FamilyPolicy{}: same_at_T_FamilyPolicy(ops, loose, u, v)
    case T_OptTier{}: same_at_T_OptTier(ops, loose, u, v)
    case T_ReadbackVerdict{}: same_at_T_ReadbackVerdict(ops, loose, u, v)
    case T_ReconfigPlan{}: same_at_T_ReconfigPlan(ops, loose, u, v)
    case T_Tier{}: same_at_T_Tier(ops, loose, u, v)
    case T_TierMask{}: same_at_T_TierMask(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_ControlLane(-ops: Ops, loose: Bool, -x: K.ControlLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ControlLane{}, y}: {x != y : K.ControlLane}
    case _: bad_prop(loose)

def diff_T_CtrlState(-ops: Ops, loose: Bool, -x: K.CtrlState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CtrlState{}, y}: {x != y : K.CtrlState}
    case _: bad_prop(loose)

def diff_T_DriftOutcome(-ops: Ops, loose: Bool, -x: K.DriftOutcome, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DriftOutcome{}, y}: {x != y : K.DriftOutcome}
    case _: bad_prop(loose)

def diff_T_EffortReq(-ops: Ops, loose: Bool, -x: K.EffortReq, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EffortReq{}, y}: {x != y : K.EffortReq}
    case _: bad_prop(loose)

def diff_T_FamilyPolicy(-ops: Ops, loose: Bool, -x: K.FamilyPolicy, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_FamilyPolicy{}, y}: {x != y : K.FamilyPolicy}
    case _: bad_prop(loose)

def diff_T_OptTier(-ops: Ops, loose: Bool, -x: K.OptTier, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OptTier{}, y}: {x != y : K.OptTier}
    case _: bad_prop(loose)

def diff_T_ReadbackVerdict(-ops: Ops, loose: Bool, -x: K.ReadbackVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ReadbackVerdict{}, y}: {x != y : K.ReadbackVerdict}
    case _: bad_prop(loose)

def diff_T_ReconfigPlan(-ops: Ops, loose: Bool, -x: K.ReconfigPlan, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ReconfigPlan{}, y}: {x != y : K.ReconfigPlan}
    case _: bad_prop(loose)

def diff_T_Tier(-ops: Ops, loose: Bool, -x: K.Tier, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_Tier{}, y}: {x != y : K.Tier}
    case _: bad_prop(loose)

def diff_T_TierMask(-ops: Ops, loose: Bool, -x: K.TierMask, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TierMask{}, y}: {x != y : K.TierMask}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_ControlLane{}, x}: diff_T_ControlLane(ops, loose, x, v)
    case Val{T_CtrlState{}, x}: diff_T_CtrlState(ops, loose, x, v)
    case Val{T_DriftOutcome{}, x}: diff_T_DriftOutcome(ops, loose, x, v)
    case Val{T_EffortReq{}, x}: diff_T_EffortReq(ops, loose, x, v)
    case Val{T_FamilyPolicy{}, x}: diff_T_FamilyPolicy(ops, loose, x, v)
    case Val{T_OptTier{}, x}: diff_T_OptTier(ops, loose, x, v)
    case Val{T_ReadbackVerdict{}, x}: diff_T_ReadbackVerdict(ops, loose, x, v)
    case Val{T_ReconfigPlan{}, x}: diff_T_ReconfigPlan(ops, loose, x, v)
    case Val{T_Tier{}, x}: diff_T_Tier(ops, loose, x, v)
    case Val{T_TierMask{}, x}: diff_T_TierMask(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ControlLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ControlLane{}, x}: diff_T_ControlLane(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CtrlState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CtrlState{}, x}: diff_T_CtrlState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_DriftOutcome(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DriftOutcome{}, x}: diff_T_DriftOutcome(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_EffortReq(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EffortReq{}, x}: diff_T_EffortReq(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_FamilyPolicy(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_FamilyPolicy{}, x}: diff_T_FamilyPolicy(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_OptTier(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OptTier{}, x}: diff_T_OptTier(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ReadbackVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ReadbackVerdict{}, x}: diff_T_ReadbackVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ReconfigPlan(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ReconfigPlan{}, x}: diff_T_ReconfigPlan(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_Tier(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_Tier{}, x}: diff_T_Tier(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_TierMask(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TierMask{}, x}: diff_T_TierMask(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_ControlLane{}: diff_at_T_ControlLane(ops, loose, u, v)
    case T_CtrlState{}: diff_at_T_CtrlState(ops, loose, u, v)
    case T_DriftOutcome{}: diff_at_T_DriftOutcome(ops, loose, u, v)
    case T_EffortReq{}: diff_at_T_EffortReq(ops, loose, u, v)
    case T_FamilyPolicy{}: diff_at_T_FamilyPolicy(ops, loose, u, v)
    case T_OptTier{}: diff_at_T_OptTier(ops, loose, u, v)
    case T_ReadbackVerdict{}: diff_at_T_ReadbackVerdict(ops, loose, u, v)
    case T_ReconfigPlan{}: diff_at_T_ReconfigPlan(ops, loose, u, v)
    case T_Tier{}: diff_at_T_Tier(ops, loose, u, v)
    case T_TierMask{}: diff_at_T_TierMask(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_CtrlProvider(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ControlLane{}, K.CtrlProvider{}}
    case _: bad(ops)

def c_CtrlSubscription(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ControlLane{}, K.CtrlSubscription{}}
    case _: bad(ops)

def c_MkCtrlState(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Con{Val{T_OptTier{}, a3}, Con{Val{Num{}, a4}, Nil{}}}}}}: Val{T_CtrlState{}, K.MkCtrlState{a0, a1, a2, a3, a4}}
    case _: bad(ops)

def c_DriftOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_CtrlState{}, a0}, Nil{}}: Val{T_DriftOutcome{}, K.DriftOk{a0}}
    case _: bad(ops)

def c_DriftDetected(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DriftOutcome{}, K.DriftDetected{}}
    case _: bad(ops)

def c_StaleInvalidate(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DriftOutcome{}, K.StaleInvalidate{}}
    case _: bad(ops)

def c_EffNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffNone{}}
    case _: bad(ops)

def c_EffOff(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffOff{}}
    case _: bad(ops)

def c_EffMinimal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffMinimal{}}
    case _: bad(ops)

def c_EffLow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffLow{}}
    case _: bad(ops)

def c_EffMed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffMed{}}
    case _: bad(ops)

def c_EffHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffHigh{}}
    case _: bad(ops)

def c_EffXHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffXHigh{}}
    case _: bad(ops)

def c_EffUnknown(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffUnknown{}}
    case _: bad(ops)

def c_EmitNothing(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitNothing{}}
    case _: bad(ops)

def c_EmitBareOnly(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitBareOnly{}}
    case _: bad(ops)

def c_EmitTiersNoBare(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitTiersNoBare{}}
    case _: bad(ops)

def c_NoTier(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_OptTier{}, K.NoTier{}}
    case _: bad(ops)

def c_SomeTier(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_OptTier{}, K.SomeTier{a0}}
    case _: bad(ops)

def c_RbOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_CtrlState{}, a0}, Nil{}}: Val{T_ReadbackVerdict{}, K.RbOk{a0}}
    case _: bad(ops)

def c_RbRejectModel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReadbackVerdict{}, K.RbRejectModel{}}
    case _: bad(ops)

def c_RbRejectThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReadbackVerdict{}, K.RbRejectThought{}}
    case _: bad(ops)

def c_CtrlReady(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReconfigPlan{}, K.CtrlReady{}}
    case _: bad(ops)

def c_NeedSetModel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.NeedSetModel{a0}}
    case _: bad(ops)

def c_NeedSetThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.NeedSetThought{a0}}
    case _: bad(ops)

def c_RejectUnsupportedThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.RejectUnsupportedThought{a0}}
    case _: bad(ops)

def c_TierLow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierLow{}}
    case _: bad(ops)

def c_TierMed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierMed{}}
    case _: bad(ops)

def c_TierHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierHigh{}}
    case _: bad(ops)

def c_TierXHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierXHigh{}}
    case _: bad(ops)

def c_MkTierMask(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_TierMask{}, K.MkTierMask{a0, a1, a2, a3}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_CtrlProvider(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ControlLane{}, K.CtrlProvider{}}
    case _: bad(ops)

def bc_K_CtrlSubscription(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ControlLane{}, K.CtrlSubscription{}}
    case _: bad(ops)

def bc_K_MkCtrlState(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Con{Val{T_OptTier{}, a3}, Con{Val{Num{}, a4}, Nil{}}}}}}: Val{T_CtrlState{}, K.MkCtrlState{a0, a1, a2, a3, a4}}
    case _: bad(ops)

def bc_K_DriftOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_CtrlState{}, a0}, Nil{}}: Val{T_DriftOutcome{}, K.DriftOk{a0}}
    case _: bad(ops)

def bc_K_DriftDetected(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DriftOutcome{}, K.DriftDetected{}}
    case _: bad(ops)

def bc_K_StaleInvalidate(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DriftOutcome{}, K.StaleInvalidate{}}
    case _: bad(ops)

def bc_K_EffNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffNone{}}
    case _: bad(ops)

def bc_K_EffOff(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffOff{}}
    case _: bad(ops)

def bc_K_EffMinimal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffMinimal{}}
    case _: bad(ops)

def bc_K_EffLow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffLow{}}
    case _: bad(ops)

def bc_K_EffMed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffMed{}}
    case _: bad(ops)

def bc_K_EffHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffHigh{}}
    case _: bad(ops)

def bc_K_EffXHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffXHigh{}}
    case _: bad(ops)

def bc_K_EffUnknown(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EffortReq{}, K.EffUnknown{}}
    case _: bad(ops)

def bc_K_EmitNothing(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitNothing{}}
    case _: bad(ops)

def bc_K_EmitBareOnly(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitBareOnly{}}
    case _: bad(ops)

def bc_K_EmitTiersNoBare(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_FamilyPolicy{}, K.EmitTiersNoBare{}}
    case _: bad(ops)

def bc_K_NoTier(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_OptTier{}, K.NoTier{}}
    case _: bad(ops)

def bc_K_SomeTier(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_OptTier{}, K.SomeTier{a0}}
    case _: bad(ops)

def bc_K_RbOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_CtrlState{}, a0}, Nil{}}: Val{T_ReadbackVerdict{}, K.RbOk{a0}}
    case _: bad(ops)

def bc_K_RbRejectModel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReadbackVerdict{}, K.RbRejectModel{}}
    case _: bad(ops)

def bc_K_RbRejectThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReadbackVerdict{}, K.RbRejectThought{}}
    case _: bad(ops)

def bc_K_CtrlReady(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ReconfigPlan{}, K.CtrlReady{}}
    case _: bad(ops)

def bc_K_NeedSetModel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.NeedSetModel{a0}}
    case _: bad(ops)

def bc_K_NeedSetThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.NeedSetThought{a0}}
    case _: bad(ops)

def bc_K_RejectUnsupportedThought(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_Tier{}, a0}, Nil{}}: Val{T_ReconfigPlan{}, K.RejectUnsupportedThought{a0}}
    case _: bad(ops)

def bc_K_TierLow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierLow{}}
    case _: bad(ops)

def bc_K_TierMed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierMed{}}
    case _: bad(ops)

def bc_K_TierHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierHigh{}}
    case _: bad(ops)

def bc_K_TierXHigh(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_Tier{}, K.TierXHigh{}}
    case _: bad(ops)

def bc_K_MkTierMask(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_TierMask{}, K.MkTierMask{a0, a1, a2, a3}}
    case _: bad(ops)

def p_leb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_leb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_leb_g(ops, gg, xs)

def p_ltb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_ltb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_ltb_g(ops, gg, xs)

def p_eqb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, fn, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_eqb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_eqb_g(ops, gg, xs)

def p_min_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_min(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_min_g(ops, gg, xs)

def p_max_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, fn, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_max(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_max_g(ops, gg, xs)

def p_not_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def p_not(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_not_g(ops, gg, xs)

def p_geb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_geb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_geb_g(ops, gg, xs)

def p_gtb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_gtb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: p_gtb_g(ops, gg, xs)

def opfn_o_add_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, fn, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_add(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: opfn_o_add_g(ops, gg, xs)

def opfn_o_sub_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, _, fn} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_sub(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: opfn_o_sub_g(ops, gg, xs)

def opfn_o_mul_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_mul(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: opfn_o_mul_g(ops, gg, xs)

def opfn_o_and_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, fn, _, _, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_and(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: opfn_o_and_g(ops, gg, xs)

def opfn_o_or_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, fn, _, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_or(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: opfn_o_or_g(ops, gg, xs)

def fn_check_turn_config_update_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{T_ControlLane{}, a0}, Con{Val{T_CtrlState{}, a1}, Con{Val{Num{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Boo{}, a4}, Con{Val{Num{}, a5}, Con{Val{Boo{}, a6}, Con{Val{T_OptTier{}, a7}, Nil{}}}}}}}}}: Val{T_DriftOutcome{}, fn(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _ _: bad(ops)

def fn_check_turn_config_update(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_check_turn_config_update_g(ops, gg, xs)

def fn_clamp_tier_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{T_TierMask{}, a0}, Con{Val{T_Tier{}, a1}, Nil{}}}: Val{T_OptTier{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_clamp_tier(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_clamp_tier_g(ops, gg, xs)

def fn_expected_parked_thought_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{T_CtrlState{}, a0}, Nil{}}: Val{T_OptTier{}, fn(a0)}
    case _ _: bad(ops)

def fn_expected_parked_thought(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_expected_parked_thought_g(ops, gg, xs)

def fn_family_emit_policy_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{Num{}, a0}, Nil{}}: Val{T_FamilyPolicy{}, fn(a0)}
    case _ _: bad(ops)

def fn_family_emit_policy(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_family_emit_policy_g(ops, gg, xs)

def fn_invalidate_controls_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{T_CtrlState{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{T_CtrlState{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_invalidate_controls(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_invalidate_controls_g(ops, gg, xs)

def fn_plan_reconfig_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn, _, _, _, _, _} Con{Val{T_CtrlState{}, a0}, Con{Val{Num{}, a1}, Con{Val{T_EffortReq{}, a2}, Con{Val{T_TierMask{}, a3}, Con{Val{Boo{}, a4}, Nil{}}}}}}: Val{T_ReconfigPlan{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_plan_reconfig(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_plan_reconfig_g(ops, gg, xs)

def fn_provider_cost_is_unknown_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, fn, _, _, _, _} Con{Val{T_ControlLane{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_provider_cost_is_unknown(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_provider_cost_is_unknown_g(ops, gg, xs)

def fn_rb_thought_cleared_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, fn, _, _, _} Con{Val{T_ReadbackVerdict{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_rb_thought_cleared(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_rb_thought_cleared_g(ops, gg, xs)

def fn_tier_mask_has_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, fn, _, _} Con{Val{T_TierMask{}, a0}, Con{Val{T_Tier{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_tier_mask_has(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_tier_mask_has_g(ops, gg, xs)

def fn_verify_model_readback_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, fn, _} Con{Val{T_CtrlState{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Num{}, a3}, Con{Val{Num{}, a4}, Nil{}}}}}}: Val{T_ReadbackVerdict{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_verify_model_readback(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_verify_model_readback_g(ops, gg, xs)

def fn_verify_thought_readback_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, fn} Con{Val{T_CtrlState{}, a0}, Con{Val{Num{}, a1}, Con{Val{T_Tier{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Num{}, a4}, Con{Val{Boo{}, a5}, Con{Val{T_Tier{}, a6}, Con{Val{Num{}, a7}, Nil{}}}}}}}}}: Val{T_ReadbackVerdict{}, fn(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _ _: bad(ops)

def fn_verify_thought_readback(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_verify_thought_readback_g(ops, gg, xs)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rovider"), c_CtrlProvider(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eady"), c_CtrlReady(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ubscription"), c_CtrlSubscription(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_8(ops, xs, r), bad(ops))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_4(ops, xs, r), bad(ops))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "riftOk"), c_DriftOk(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "riftDetected"), c_DriftDetected(ops, xs), bad(ops)))

def name_val_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "inimal"), c_EffMinimal(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ed"), c_EffMed(ops, xs), bad(ops)))

def name_val_t_go_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "igh"), c_EffHigh(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ow"), c_EffLow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_17(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_EffNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ff"), c_EffOff(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 88), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nknown"), c_EffUnknown(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 88), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "High"), c_EffXHigh(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_16(ops, xs, c, r)

def name_val_t_go_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_15(ops, xs, r), bad(ops))

def name_val_t_n_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_14(ops, xs, c, r)

def name_val_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "areOnly"), c_EmitBareOnly(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "othing"), c_EmitNothing(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iersNoBare"), c_EmitTiersNoBare(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_23(ops, xs, c, r)

def name_val_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_22(ops, xs, r), bad(ops))

def name_val_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_21(ops, xs, c, r)

def name_val_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_20(ops, xs, r), bad(ops))

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_19(ops, xs, c, r)

def name_val_t_go_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_13(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_18(ops, xs, r), bad(ops)))

def name_val_t_n_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_12(ops, xs, c, r)

def name_val_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kCtrlState"), c_MkCtrlState(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kTierMask"), c_MkTierMask(ops, xs), bad(ops)))

def name_val_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "edSetModel"), c_NeedSetModel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "edSetThought"), c_NeedSetThought(ops, xs), bad(ops)))

def name_val_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_27(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "Tier"), c_NoTier(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_26(ops, xs, c, r)

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectModel"), c_RbRejectModel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectThought"), c_RbRejectThought(ops, xs), bad(ops)))

def name_val_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "k"), c_RbOk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_32(ops, xs, r), bad(ops)))

def name_val_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_31(ops, xs, c, r)

def name_val_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 98), name_val_t_n_30(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "jectUnsupportedThought"), c_RejectUnsupportedThought(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_29(ops, xs, c, r)

def name_val_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "taleInvalidate"), c_StaleInvalidate(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "omeTier"), c_SomeTier(ops, xs), bad(ops)))

def name_val_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "igh"), c_TierHigh(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ow"), c_TierLow(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 88), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ed"), c_TierMed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 88), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "High"), c_TierXHigh(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_41(ops, xs, c, r)

def name_val_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_40(ops, xs, r), bad(ops))

def name_val_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_39(ops, xs, c, r)

def name_val_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_38(ops, xs, r), bad(ops))

def name_val_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_37(ops, xs, c, r)

def name_val_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_36(ops, xs, r), bad(ops))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_35(ops, xs, c, r)

def name_val_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "heck_turn_config_update"), fn_check_turn_config_update(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lamp_tier"), fn_clamp_tier(ops, xs), bad(ops)))

def name_val_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "qb"), p_eqb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "xpected_parked_thought"), fn_expected_parked_thought(ops, xs), bad(ops)))

def name_val_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "alse"), c_false(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "amily_emit_policy"), fn_family_emit_policy(ops, xs), bad(ops)))

def name_val_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eb"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tb"), p_ltb(ops, xs), bad(ops)))

def name_val_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lan_reconfig"), fn_plan_reconfig(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rovider_cost_is_unknown"), fn_provider_cost_is_unknown(ops, xs), bad(ops)))

def name_val_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rue"), c_true(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ier_mask_has"), fn_tier_mask_has(ops, xs), bad(ops)))

def name_val_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "erify_model_readback"), fn_verify_model_readback(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "erify_thought_readback"), fn_verify_thought_readback(ops, xs), bad(ops)))

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), name_val_t_n_10(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), name_val_t_n_11(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_24(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), name_val_t_n_25(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_28(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), name_val_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), name_val_t_n_34(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_42(ops, xs, r), bad(ops)))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_43(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_44(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalidate_controls"), fn_invalidate_controls(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_46(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_47(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b_thought_cleared"), fn_rb_thought_cleared(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 118), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_48(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), name_val_t_n_49(ops, xs, r), bad(ops)))))))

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
    case Ops{gg, _, _}: do_o_add_g(ops, gg, x, y)

def do_o_sub_g(-ops: Ops, gg: OpsG0, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG0{_, _, _, _, _, _, _, fn} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_sub(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _, _}: do_o_sub_g(ops, gg, x, y)

def do_o_mul_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{fn, _, _, _, _, _, _, _} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_mul(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: do_o_mul_g(ops, gg, x, y)

def do_o_and_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, fn, _, _, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_and(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: do_o_and_g(ops, gg, x, y)

def do_o_or_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, _, fn, _, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_or(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: do_o_or_g(ops, gg, x, y)

def op_val(+ops: Ops, +o: String, +x: Val<Ty, El(ops)>, +y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(o, "+"), do_o_add(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "-"), do_o_sub(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "*"), do_o_mul(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "&&"), do_o_and(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "||"), do_o_or(ops, x, y), bad(ops))))))

def bend_str(-ops: Ops, s: String) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_cons(-ops: Ops, h: Val<Ty, El(ops)>, tl: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_list(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_ctr_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rovider"), bc_K_CtrlProvider(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eady"), bc_K_CtrlReady(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ubscription"), bc_K_CtrlSubscription(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_12(ops, xs, r), bad(ops))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_8(ops, xs, r), bad(ops))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "riftOk"), bc_K_DriftOk(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "riftDetected"), bc_K_DriftDetected(ops, xs), bad(ops)))

def bend_ctr_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "inimal"), bc_K_EffMinimal(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ed"), bc_K_EffMed(ops, xs), bad(ops)))

def bend_ctr_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "igh"), bc_K_EffHigh(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ow"), bc_K_EffLow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_21(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_EffNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ff"), bc_K_EffOff(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 88), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nknown"), bc_K_EffUnknown(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 88), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "High"), bc_K_EffXHigh(ops, xs), bad(ops)), bad(ops)))))

def bend_ctr_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_20(ops, xs, c, r)

def bend_ctr_t_go_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), bend_ctr_t_n_19(ops, xs, r), bad(ops))

def bend_ctr_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_18(ops, xs, c, r)

def bend_ctr_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "areOnly"), bc_K_EmitBareOnly(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "othing"), bc_K_EmitNothing(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iersNoBare"), bc_K_EmitTiersNoBare(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_27(ops, xs, c, r)

def bend_ctr_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_26(ops, xs, r), bad(ops))

def bend_ctr_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_25(ops, xs, c, r)

def bend_ctr_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_24(ops, xs, r), bad(ops))

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_23(ops, xs, c, r)

def bend_ctr_t_go_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), bend_ctr_t_n_17(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_ctr_t_n_22(ops, xs, r), bad(ops)))

def bend_ctr_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_16(ops, xs, c, r)

def bend_ctr_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kCtrlState"), bc_K_MkCtrlState(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kTierMask"), bc_K_MkTierMask(ops, xs), bad(ops)))

def bend_ctr_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "edSetModel"), bc_K_NeedSetModel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "edSetThought"), bc_K_NeedSetThought(ops, xs), bad(ops)))

def bend_ctr_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_31(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "Tier"), bc_K_NoTier(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_30(ops, xs, c, r)

def bend_ctr_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectModel"), bc_K_RbRejectModel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectThought"), bc_K_RbRejectThought(ops, xs), bad(ops)))

def bend_ctr_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "k"), bc_K_RbOk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_36(ops, xs, r), bad(ops)))

def bend_ctr_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_35(ops, xs, c, r)

def bend_ctr_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 98), bend_ctr_t_n_34(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "jectUnsupportedThought"), bc_K_RejectUnsupportedThought(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_33(ops, xs, c, r)

def bend_ctr_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "taleInvalidate"), bc_K_StaleInvalidate(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "omeTier"), bc_K_SomeTier(ops, xs), bad(ops)))

def bend_ctr_t_go_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "igh"), bc_K_TierHigh(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ow"), bc_K_TierLow(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 88), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ed"), bc_K_TierMed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 88), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "High"), bc_K_TierXHigh(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_45(ops, xs, c, r)

def bend_ctr_t_go_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_44(ops, xs, r), bad(ops))

def bend_ctr_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_43(ops, xs, c, r)

def bend_ctr_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_42(ops, xs, r), bad(ops))

def bend_ctr_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_41(ops, xs, c, r)

def bend_ctr_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_40(ops, xs, r), bad(ops))

def bend_ctr_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_39(ops, xs, c, r)

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), bend_ctr_t_n_14(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), bend_ctr_t_n_15(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_28(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_ctr_t_n_29(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_32(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), bend_ctr_t_n_37(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), bend_ctr_t_n_38(ops, xs, r), bad(ops)))))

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

def bend_call_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "heck_turn_config_update"), fn_check_turn_config_update(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lamp_tier"), fn_clamp_tier(ops, xs), bad(ops)))

def bend_call_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "lan_reconfig"), fn_plan_reconfig(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rovider_cost_is_unknown"), fn_provider_cost_is_unknown(ops, xs), bad(ops)))

def bend_call_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "erify_model_readback"), fn_verify_model_readback(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "erify_thought_readback"), fn_verify_thought_readback(ops, xs), bad(ops)))

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "xpected_parked_thought"), fn_expected_parked_thought(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "amily_emit_policy"), fn_family_emit_policy(ops, xs), bad(ops)), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalidate_controls"), fn_invalidate_controls(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_call_t_n_17(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 118), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ier_mask_has"), fn_tier_mask_has(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), bend_call_t_n_18(ops, xs, r), bad(ops)))))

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

def bend_call_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_geb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_gtb(ops, xs), bad(ops)))

def bend_call_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_ltb(ops, xs), bad(ops)))

def bend_call_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "q"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_call_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_34(ops, xs, r), bad(ops))))

def bend_call_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_32(ops, xs, c, r)

def bend_call_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_31(ops, xs, r), bad(ops))

def bend_call_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_30(ops, xs, c, r)

def bend_call_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_29(ops, xs, r), bad(ops))

def bend_call_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_28(ops, xs, c, r)

def bend_call_t_go_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "x"), p_max(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n"), p_min(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "l"), opfn_o_mul(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_36(ops, xs, c, r)

def bend_call_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dd"), opfn_o_add(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_27(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_35(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), opfn_o_sub(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_26(ops, xs, c, r)

def bend_call_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_25(ops, xs, r), bad(ops))

def bend_call_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_24(ops, xs, c, r)

def bend_call_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_23(ops, xs, r), bad(ops))

def bend_call_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_22(ops, xs, c, r)

def bend_call_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_21(ops, xs, r), bad(ops))

def bend_call_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_20(ops, xs, c, r)

def bend_call_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_19(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b_thought_cleared"), fn_rb_thought_cleared(ops, xs), bad(ops)), bad(ops))))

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
def fold_T_ControlLane_go(-R: Type, -a_0: ctor_alg(real_ops(), "ControlLane", R, []), -a_1: ctor_alg(real_ops(), "ControlLane", R, []), x: K.ControlLane) -> Boxed<R>:
  match x:
    case K.CtrlProvider{}: Boxed{a_0}
    case K.CtrlSubscription{}: Boxed{a_1}

def fold_T_ControlLane(-R: Type, algs: data_algs(real_ops(), "ControlLane", R, [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}]), x: K.ControlLane) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_ControlLane_go(R, a_0, a_1, x)

def in_T_ControlLane() -> data_algs(real_ops(), "ControlLane", K.ControlLane, [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}]):
  AlgCons{K.CtrlProvider{}, AlgCons{K.CtrlSubscription{}, AlgNil{}}}

law in_fold_T_ControlLane:
  for x: K.ControlLane
  {fold_T_ControlLane_go(K.ControlLane, (K.CtrlProvider{}), (K.CtrlSubscription{}), x) == Boxed{x} : Boxed<K.ControlLane>}
def in_fold_T_ControlLane(x):
  match x:
    case K.CtrlProvider{}: {==}
    case K.CtrlSubscription{}: {==}

law iso_T_ControlLane_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ControlLane", R, [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}])
  ctors_step(real_ops(), "ControlLane", T_ControlLane{}, R, fold_T_ControlLane(R, algs), [CtorDecl{"CtrlProvider", [], "ControlLane"}, CtorDecl{"CtrlSubscription", [], "ControlLane"}], algs, in_T_ControlLane())
def iso_T_ControlLane_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_ControlLane:
  data_iso(real_ops(), spec_datas(), ty_name(T_ControlLane{}), T_ControlLane{}, fold_T_ControlLane, in_T_ControlLane())
def data_iso_T_ControlLane():
  Tuple{iso_T_ControlLane_step, in_fold_T_ControlLane}

def fold_T_CtrlState_go(-R: Type, -a_0: ctor_alg(real_ops(), "CtrlState", R, ["Bool", "ℕ", "Bool", "OptTier", "ℕ"]), x: K.CtrlState) -> Boxed<R>:
  match x:
    case K.MkCtrlState{x0, x1, x2, x3, x4}: Boxed{a_0(x0, x1, x2, x3, x4)}

def fold_T_CtrlState(-R: Type, algs: data_algs(real_ops(), "CtrlState", R, [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}]), x: K.CtrlState) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_CtrlState_go(R, a_0, x)

def in_T_CtrlState() -> data_algs(real_ops(), "CtrlState", K.CtrlState, [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}]):
  AlgCons{x0 => x1 => x2 => x3 => x4 => K.MkCtrlState{x0, x1, x2, x3, x4}, AlgNil{}}

law in_fold_T_CtrlState:
  for x: K.CtrlState
  {fold_T_CtrlState_go(K.CtrlState, (x0 => x1 => x2 => x3 => x4 => K.MkCtrlState{x0, x1, x2, x3, x4}), x) == Boxed{x} : Boxed<K.CtrlState>}
def in_fold_T_CtrlState(x):
  match x:
    case K.MkCtrlState{x0, x1, x2, x3, x4}: {==}

law iso_T_CtrlState_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CtrlState", R, [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}])
  ctors_step(real_ops(), "CtrlState", T_CtrlState{}, R, fold_T_CtrlState(R, algs), [CtorDecl{"MkCtrlState", ["Bool", "ℕ", "Bool", "OptTier", "ℕ"], "CtrlState"}], algs, in_T_CtrlState())
def iso_T_CtrlState_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => x3 => x4 => {==}, Unit{}}

law data_iso_T_CtrlState:
  data_iso(real_ops(), spec_datas(), ty_name(T_CtrlState{}), T_CtrlState{}, fold_T_CtrlState, in_T_CtrlState())
def data_iso_T_CtrlState():
  Tuple{iso_T_CtrlState_step, in_fold_T_CtrlState}

def fold_T_DriftOutcome_go(-R: Type, -a_0: ctor_alg(real_ops(), "DriftOutcome", R, ["CtrlState"]), -a_1: ctor_alg(real_ops(), "DriftOutcome", R, []), -a_2: ctor_alg(real_ops(), "DriftOutcome", R, []), x: K.DriftOutcome) -> Boxed<R>:
  match x:
    case K.DriftOk{x0}: Boxed{a_0(x0)}
    case K.DriftDetected{}: Boxed{a_1}
    case K.StaleInvalidate{}: Boxed{a_2}

def fold_T_DriftOutcome(-R: Type, algs: data_algs(real_ops(), "DriftOutcome", R, [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}]), x: K.DriftOutcome) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_DriftOutcome_go(R, a_0, a_1, a_2, x)

def in_T_DriftOutcome() -> data_algs(real_ops(), "DriftOutcome", K.DriftOutcome, [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}]):
  AlgCons{x0 => K.DriftOk{x0}, AlgCons{K.DriftDetected{}, AlgCons{K.StaleInvalidate{}, AlgNil{}}}}

law in_fold_T_DriftOutcome:
  for x: K.DriftOutcome
  {fold_T_DriftOutcome_go(K.DriftOutcome, (x0 => K.DriftOk{x0}), (K.DriftDetected{}), (K.StaleInvalidate{}), x) == Boxed{x} : Boxed<K.DriftOutcome>}
def in_fold_T_DriftOutcome(x):
  match x:
    case K.DriftOk{x0}: {==}
    case K.DriftDetected{}: {==}
    case K.StaleInvalidate{}: {==}

law iso_T_DriftOutcome_step:
  for -R: Type
  for algs: data_algs(real_ops(), "DriftOutcome", R, [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}])
  ctors_step(real_ops(), "DriftOutcome", T_DriftOutcome{}, R, fold_T_DriftOutcome(R, algs), [CtorDecl{"DriftOk", ["CtrlState"], "DriftOutcome"}, CtorDecl{"DriftDetected", [], "DriftOutcome"}, CtorDecl{"StaleInvalidate", [], "DriftOutcome"}], algs, in_T_DriftOutcome())
def iso_T_DriftOutcome_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{x0 => {==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_DriftOutcome:
  data_iso(real_ops(), spec_datas(), ty_name(T_DriftOutcome{}), T_DriftOutcome{}, fold_T_DriftOutcome, in_T_DriftOutcome())
def data_iso_T_DriftOutcome():
  Tuple{iso_T_DriftOutcome_step, in_fold_T_DriftOutcome}

def fold_T_EffortReq_go(-R: Type, -a_0: ctor_alg(real_ops(), "EffortReq", R, []), -a_1: ctor_alg(real_ops(), "EffortReq", R, []), -a_2: ctor_alg(real_ops(), "EffortReq", R, []), -a_3: ctor_alg(real_ops(), "EffortReq", R, []), -a_4: ctor_alg(real_ops(), "EffortReq", R, []), -a_5: ctor_alg(real_ops(), "EffortReq", R, []), -a_6: ctor_alg(real_ops(), "EffortReq", R, []), -a_7: ctor_alg(real_ops(), "EffortReq", R, []), x: K.EffortReq) -> Boxed<R>:
  match x:
    case K.EffNone{}: Boxed{a_0}
    case K.EffOff{}: Boxed{a_1}
    case K.EffMinimal{}: Boxed{a_2}
    case K.EffLow{}: Boxed{a_3}
    case K.EffMed{}: Boxed{a_4}
    case K.EffHigh{}: Boxed{a_5}
    case K.EffXHigh{}: Boxed{a_6}
    case K.EffUnknown{}: Boxed{a_7}

def fold_T_EffortReq(-R: Type, algs: data_algs(real_ops(), "EffortReq", R, [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}]), x: K.EffortReq) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgNil{}}}}}}}}}: fold_T_EffortReq_go(R, a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, x)

def in_T_EffortReq() -> data_algs(real_ops(), "EffortReq", K.EffortReq, [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}]):
  AlgCons{K.EffNone{}, AlgCons{K.EffOff{}, AlgCons{K.EffMinimal{}, AlgCons{K.EffLow{}, AlgCons{K.EffMed{}, AlgCons{K.EffHigh{}, AlgCons{K.EffXHigh{}, AlgCons{K.EffUnknown{}, AlgNil{}}}}}}}}}

law in_fold_T_EffortReq:
  for x: K.EffortReq
  {fold_T_EffortReq_go(K.EffortReq, (K.EffNone{}), (K.EffOff{}), (K.EffMinimal{}), (K.EffLow{}), (K.EffMed{}), (K.EffHigh{}), (K.EffXHigh{}), (K.EffUnknown{}), x) == Boxed{x} : Boxed<K.EffortReq>}
def in_fold_T_EffortReq(x):
  match x:
    case K.EffNone{}: {==}
    case K.EffOff{}: {==}
    case K.EffMinimal{}: {==}
    case K.EffLow{}: {==}
    case K.EffMed{}: {==}
    case K.EffHigh{}: {==}
    case K.EffXHigh{}: {==}
    case K.EffUnknown{}: {==}

law iso_T_EffortReq_step:
  for -R: Type
  for algs: data_algs(real_ops(), "EffortReq", R, [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}])
  ctors_step(real_ops(), "EffortReq", T_EffortReq{}, R, fold_T_EffortReq(R, algs), [CtorDecl{"EffNone", [], "EffortReq"}, CtorDecl{"EffOff", [], "EffortReq"}, CtorDecl{"EffMinimal", [], "EffortReq"}, CtorDecl{"EffLow", [], "EffortReq"}, CtorDecl{"EffMed", [], "EffortReq"}, CtorDecl{"EffHigh", [], "EffortReq"}, CtorDecl{"EffXHigh", [], "EffortReq"}, CtorDecl{"EffUnknown", [], "EffortReq"}], algs, in_T_EffortReq())
def iso_T_EffortReq_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgNil{}}}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}

law data_iso_T_EffortReq:
  data_iso(real_ops(), spec_datas(), ty_name(T_EffortReq{}), T_EffortReq{}, fold_T_EffortReq, in_T_EffortReq())
def data_iso_T_EffortReq():
  Tuple{iso_T_EffortReq_step, in_fold_T_EffortReq}

def fold_T_FamilyPolicy_go(-R: Type, -a_0: ctor_alg(real_ops(), "FamilyPolicy", R, []), -a_1: ctor_alg(real_ops(), "FamilyPolicy", R, []), -a_2: ctor_alg(real_ops(), "FamilyPolicy", R, []), x: K.FamilyPolicy) -> Boxed<R>:
  match x:
    case K.EmitNothing{}: Boxed{a_0}
    case K.EmitBareOnly{}: Boxed{a_1}
    case K.EmitTiersNoBare{}: Boxed{a_2}

def fold_T_FamilyPolicy(-R: Type, algs: data_algs(real_ops(), "FamilyPolicy", R, [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}]), x: K.FamilyPolicy) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_FamilyPolicy_go(R, a_0, a_1, a_2, x)

def in_T_FamilyPolicy() -> data_algs(real_ops(), "FamilyPolicy", K.FamilyPolicy, [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}]):
  AlgCons{K.EmitNothing{}, AlgCons{K.EmitBareOnly{}, AlgCons{K.EmitTiersNoBare{}, AlgNil{}}}}

law in_fold_T_FamilyPolicy:
  for x: K.FamilyPolicy
  {fold_T_FamilyPolicy_go(K.FamilyPolicy, (K.EmitNothing{}), (K.EmitBareOnly{}), (K.EmitTiersNoBare{}), x) == Boxed{x} : Boxed<K.FamilyPolicy>}
def in_fold_T_FamilyPolicy(x):
  match x:
    case K.EmitNothing{}: {==}
    case K.EmitBareOnly{}: {==}
    case K.EmitTiersNoBare{}: {==}

law iso_T_FamilyPolicy_step:
  for -R: Type
  for algs: data_algs(real_ops(), "FamilyPolicy", R, [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}])
  ctors_step(real_ops(), "FamilyPolicy", T_FamilyPolicy{}, R, fold_T_FamilyPolicy(R, algs), [CtorDecl{"EmitNothing", [], "FamilyPolicy"}, CtorDecl{"EmitBareOnly", [], "FamilyPolicy"}, CtorDecl{"EmitTiersNoBare", [], "FamilyPolicy"}], algs, in_T_FamilyPolicy())
def iso_T_FamilyPolicy_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_FamilyPolicy:
  data_iso(real_ops(), spec_datas(), ty_name(T_FamilyPolicy{}), T_FamilyPolicy{}, fold_T_FamilyPolicy, in_T_FamilyPolicy())
def data_iso_T_FamilyPolicy():
  Tuple{iso_T_FamilyPolicy_step, in_fold_T_FamilyPolicy}

def fold_T_OptTier_go(-R: Type, -a_0: ctor_alg(real_ops(), "OptTier", R, []), -a_1: ctor_alg(real_ops(), "OptTier", R, ["Tier"]), x: K.OptTier) -> Boxed<R>:
  match x:
    case K.NoTier{}: Boxed{a_0}
    case K.SomeTier{x0}: Boxed{a_1(x0)}

def fold_T_OptTier(-R: Type, algs: data_algs(real_ops(), "OptTier", R, [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}]), x: K.OptTier) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_OptTier_go(R, a_0, a_1, x)

def in_T_OptTier() -> data_algs(real_ops(), "OptTier", K.OptTier, [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}]):
  AlgCons{K.NoTier{}, AlgCons{x0 => K.SomeTier{x0}, AlgNil{}}}

law in_fold_T_OptTier:
  for x: K.OptTier
  {fold_T_OptTier_go(K.OptTier, (K.NoTier{}), (x0 => K.SomeTier{x0}), x) == Boxed{x} : Boxed<K.OptTier>}
def in_fold_T_OptTier(x):
  match x:
    case K.NoTier{}: {==}
    case K.SomeTier{x0}: {==}

law iso_T_OptTier_step:
  for -R: Type
  for algs: data_algs(real_ops(), "OptTier", R, [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}])
  ctors_step(real_ops(), "OptTier", T_OptTier{}, R, fold_T_OptTier(R, algs), [CtorDecl{"NoTier", [], "OptTier"}, CtorDecl{"SomeTier", ["Tier"], "OptTier"}], algs, in_T_OptTier())
def iso_T_OptTier_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => {==}, Unit{}}}

law data_iso_T_OptTier:
  data_iso(real_ops(), spec_datas(), ty_name(T_OptTier{}), T_OptTier{}, fold_T_OptTier, in_T_OptTier())
def data_iso_T_OptTier():
  Tuple{iso_T_OptTier_step, in_fold_T_OptTier}

def fold_T_ReadbackVerdict_go(-R: Type, -a_0: ctor_alg(real_ops(), "ReadbackVerdict", R, ["CtrlState"]), -a_1: ctor_alg(real_ops(), "ReadbackVerdict", R, []), -a_2: ctor_alg(real_ops(), "ReadbackVerdict", R, []), x: K.ReadbackVerdict) -> Boxed<R>:
  match x:
    case K.RbOk{x0}: Boxed{a_0(x0)}
    case K.RbRejectModel{}: Boxed{a_1}
    case K.RbRejectThought{}: Boxed{a_2}

def fold_T_ReadbackVerdict(-R: Type, algs: data_algs(real_ops(), "ReadbackVerdict", R, [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}]), x: K.ReadbackVerdict) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ReadbackVerdict_go(R, a_0, a_1, a_2, x)

def in_T_ReadbackVerdict() -> data_algs(real_ops(), "ReadbackVerdict", K.ReadbackVerdict, [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}]):
  AlgCons{x0 => K.RbOk{x0}, AlgCons{K.RbRejectModel{}, AlgCons{K.RbRejectThought{}, AlgNil{}}}}

law in_fold_T_ReadbackVerdict:
  for x: K.ReadbackVerdict
  {fold_T_ReadbackVerdict_go(K.ReadbackVerdict, (x0 => K.RbOk{x0}), (K.RbRejectModel{}), (K.RbRejectThought{}), x) == Boxed{x} : Boxed<K.ReadbackVerdict>}
def in_fold_T_ReadbackVerdict(x):
  match x:
    case K.RbOk{x0}: {==}
    case K.RbRejectModel{}: {==}
    case K.RbRejectThought{}: {==}

law iso_T_ReadbackVerdict_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ReadbackVerdict", R, [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}])
  ctors_step(real_ops(), "ReadbackVerdict", T_ReadbackVerdict{}, R, fold_T_ReadbackVerdict(R, algs), [CtorDecl{"RbOk", ["CtrlState"], "ReadbackVerdict"}, CtorDecl{"RbRejectModel", [], "ReadbackVerdict"}, CtorDecl{"RbRejectThought", [], "ReadbackVerdict"}], algs, in_T_ReadbackVerdict())
def iso_T_ReadbackVerdict_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{x0 => {==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ReadbackVerdict:
  data_iso(real_ops(), spec_datas(), ty_name(T_ReadbackVerdict{}), T_ReadbackVerdict{}, fold_T_ReadbackVerdict, in_T_ReadbackVerdict())
def data_iso_T_ReadbackVerdict():
  Tuple{iso_T_ReadbackVerdict_step, in_fold_T_ReadbackVerdict}

def fold_T_ReconfigPlan_go(-R: Type, -a_0: ctor_alg(real_ops(), "ReconfigPlan", R, []), -a_1: ctor_alg(real_ops(), "ReconfigPlan", R, ["ℕ"]), -a_2: ctor_alg(real_ops(), "ReconfigPlan", R, ["Tier"]), -a_3: ctor_alg(real_ops(), "ReconfigPlan", R, ["Tier"]), x: K.ReconfigPlan) -> Boxed<R>:
  match x:
    case K.CtrlReady{}: Boxed{a_0}
    case K.NeedSetModel{x0}: Boxed{a_1(x0)}
    case K.NeedSetThought{x0}: Boxed{a_2(x0)}
    case K.RejectUnsupportedThought{x0}: Boxed{a_3(x0)}

def fold_T_ReconfigPlan(-R: Type, algs: data_algs(real_ops(), "ReconfigPlan", R, [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}]), x: K.ReconfigPlan) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ReconfigPlan_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ReconfigPlan() -> data_algs(real_ops(), "ReconfigPlan", K.ReconfigPlan, [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}]):
  AlgCons{K.CtrlReady{}, AlgCons{x0 => K.NeedSetModel{x0}, AlgCons{x0 => K.NeedSetThought{x0}, AlgCons{x0 => K.RejectUnsupportedThought{x0}, AlgNil{}}}}}

law in_fold_T_ReconfigPlan:
  for x: K.ReconfigPlan
  {fold_T_ReconfigPlan_go(K.ReconfigPlan, (K.CtrlReady{}), (x0 => K.NeedSetModel{x0}), (x0 => K.NeedSetThought{x0}), (x0 => K.RejectUnsupportedThought{x0}), x) == Boxed{x} : Boxed<K.ReconfigPlan>}
def in_fold_T_ReconfigPlan(x):
  match x:
    case K.CtrlReady{}: {==}
    case K.NeedSetModel{x0}: {==}
    case K.NeedSetThought{x0}: {==}
    case K.RejectUnsupportedThought{x0}: {==}

law iso_T_ReconfigPlan_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ReconfigPlan", R, [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}])
  ctors_step(real_ops(), "ReconfigPlan", T_ReconfigPlan{}, R, fold_T_ReconfigPlan(R, algs), [CtorDecl{"CtrlReady", [], "ReconfigPlan"}, CtorDecl{"NeedSetModel", ["ℕ"], "ReconfigPlan"}, CtorDecl{"NeedSetThought", ["Tier"], "ReconfigPlan"}, CtorDecl{"RejectUnsupportedThought", ["Tier"], "ReconfigPlan"}], algs, in_T_ReconfigPlan())
def iso_T_ReconfigPlan_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{x0 => {==}, Tuple{x0 => {==}, Tuple{x0 => {==}, Unit{}}}}}

law data_iso_T_ReconfigPlan:
  data_iso(real_ops(), spec_datas(), ty_name(T_ReconfigPlan{}), T_ReconfigPlan{}, fold_T_ReconfigPlan, in_T_ReconfigPlan())
def data_iso_T_ReconfigPlan():
  Tuple{iso_T_ReconfigPlan_step, in_fold_T_ReconfigPlan}

def fold_T_Tier_go(-R: Type, -a_0: ctor_alg(real_ops(), "Tier", R, []), -a_1: ctor_alg(real_ops(), "Tier", R, []), -a_2: ctor_alg(real_ops(), "Tier", R, []), -a_3: ctor_alg(real_ops(), "Tier", R, []), x: K.Tier) -> Boxed<R>:
  match x:
    case K.TierLow{}: Boxed{a_0}
    case K.TierMed{}: Boxed{a_1}
    case K.TierHigh{}: Boxed{a_2}
    case K.TierXHigh{}: Boxed{a_3}

def fold_T_Tier(-R: Type, algs: data_algs(real_ops(), "Tier", R, [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}]), x: K.Tier) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_Tier_go(R, a_0, a_1, a_2, a_3, x)

def in_T_Tier() -> data_algs(real_ops(), "Tier", K.Tier, [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}]):
  AlgCons{K.TierLow{}, AlgCons{K.TierMed{}, AlgCons{K.TierHigh{}, AlgCons{K.TierXHigh{}, AlgNil{}}}}}

law in_fold_T_Tier:
  for x: K.Tier
  {fold_T_Tier_go(K.Tier, (K.TierLow{}), (K.TierMed{}), (K.TierHigh{}), (K.TierXHigh{}), x) == Boxed{x} : Boxed<K.Tier>}
def in_fold_T_Tier(x):
  match x:
    case K.TierLow{}: {==}
    case K.TierMed{}: {==}
    case K.TierHigh{}: {==}
    case K.TierXHigh{}: {==}

law iso_T_Tier_step:
  for -R: Type
  for algs: data_algs(real_ops(), "Tier", R, [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}])
  ctors_step(real_ops(), "Tier", T_Tier{}, R, fold_T_Tier(R, algs), [CtorDecl{"TierLow", [], "Tier"}, CtorDecl{"TierMed", [], "Tier"}, CtorDecl{"TierHigh", [], "Tier"}, CtorDecl{"TierXHigh", [], "Tier"}], algs, in_T_Tier())
def iso_T_Tier_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_Tier:
  data_iso(real_ops(), spec_datas(), ty_name(T_Tier{}), T_Tier{}, fold_T_Tier, in_T_Tier())
def data_iso_T_Tier():
  Tuple{iso_T_Tier_step, in_fold_T_Tier}

def fold_T_TierMask_go(-R: Type, -a_0: ctor_alg(real_ops(), "TierMask", R, ["Bool", "Bool", "Bool", "Bool"]), x: K.TierMask) -> Boxed<R>:
  match x:
    case K.MkTierMask{x0, x1, x2, x3}: Boxed{a_0(x0, x1, x2, x3)}

def fold_T_TierMask(-R: Type, algs: data_algs(real_ops(), "TierMask", R, [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}]), x: K.TierMask) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_TierMask_go(R, a_0, x)

def in_T_TierMask() -> data_algs(real_ops(), "TierMask", K.TierMask, [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}]):
  AlgCons{x0 => x1 => x2 => x3 => K.MkTierMask{x0, x1, x2, x3}, AlgNil{}}

law in_fold_T_TierMask:
  for x: K.TierMask
  {fold_T_TierMask_go(K.TierMask, (x0 => x1 => x2 => x3 => K.MkTierMask{x0, x1, x2, x3}), x) == Boxed{x} : Boxed<K.TierMask>}
def in_fold_T_TierMask(x):
  match x:
    case K.MkTierMask{x0, x1, x2, x3}: {==}

law iso_T_TierMask_step:
  for -R: Type
  for algs: data_algs(real_ops(), "TierMask", R, [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}])
  ctors_step(real_ops(), "TierMask", T_TierMask{}, R, fold_T_TierMask(R, algs), [CtorDecl{"MkTierMask", ["Bool", "Bool", "Bool", "Bool"], "TierMask"}], algs, in_T_TierMask())
def iso_T_TierMask_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => x3 => {==}, Unit{}}

law data_iso_T_TierMask:
  data_iso(real_ops(), spec_datas(), ty_name(T_TierMask{}), T_TierMask{}, fold_T_TierMask, in_T_TierMask())
def data_iso_T_TierMask():
  Tuple{iso_T_TierMask_step, in_fold_T_TierMask}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- family_zero_emits_nothing ---
def rt_family_zero_emits_nothing() -> RtLaw:
  RtLaw{"family_zero_emits_nothing", None{}, LClaim{CEq{Ap{Nm{"family_emit_policy"}, Nu{"0"}}, Nm{"EmitNothing"}}}}

law text_rt_family_zero_emits_nothing:
  {show_rt(rt_family_zero_emits_nothing()) == law_text(laws_in(laws_rt()), "family_zero_emits_nothing") : String}
def text_rt_family_zero_emits_nothing():
  {==}

law reads_rt_family_zero_emits_nothing:
  {is_rt_law(rt_family_zero_emits_nothing()) == True{} : Bool}
def reads_rt_family_zero_emits_nothing():
  {==}

def bend_family_zero_emits_nothing() -> BendLaw:
  BendLaw{"family_zero_emits_nothing", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.family_emit_policy", [], BTOne{Em{}, BNat{"0"}}}, Sp{1n}, Sp{1n}, BCon{"K.EmitNothing", BTNil{}}, Sp{1n}, Sp{1n}, "K.FamilyPolicy", Em{}}}}

law text_bend_family_zero_emits_nothing:
  {show_bend(bend_family_zero_emits_nothing()) == "law family_zero_emits_nothing:\n  {K.family_emit_policy(0n) == K.EmitNothing{} : K.FamilyPolicy}" : String}
def text_bend_family_zero_emits_nothing():
  {==}

law reads_bend_family_zero_emits_nothing:
  {is_bend_law(bend_family_zero_emits_nothing()) == True{} : Bool}
def reads_bend_family_zero_emits_nothing():
  {==}

law from_rattle_family_zero_emits_nothing:
  for +ops: Ops
  for proved: says_rt(ops, rt_family_zero_emits_nothing(), Nil{}, True{})
  says_bend(ops, bend_family_zero_emits_nothing(), False{})
def from_rattle_family_zero_emits_nothing(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_family_zero_emits_nothing:
  for +ops: Ops
  for given: says_bend(ops, bend_family_zero_emits_nothing(), True{})
  says_rt(ops, rt_family_zero_emits_nothing(), Nil{}, False{})
def to_rattle_family_zero_emits_nothing(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_family_zero_emits_nothing:
  for proved: says_rt(real_ops(), rt_family_zero_emits_nothing(), Nil{}, True{})
  {K.family_emit_policy(0n) == K.EmitNothing{} : K.FamilyPolicy}
def real_from_rattle_family_zero_emits_nothing(proved):
  from_rattle_family_zero_emits_nothing(real_ops(), proved)

law real_to_rattle_family_zero_emits_nothing:
  for given: {K.family_emit_policy(0n) == K.EmitNothing{} : K.FamilyPolicy}
  says_rt(real_ops(), rt_family_zero_emits_nothing(), Nil{}, False{})
def real_to_rattle_family_zero_emits_nothing(given):
  to_rattle_family_zero_emits_nothing(real_ops(), given)

# --- family_one_emits_bare_only ---
def rt_family_one_emits_bare_only() -> RtLaw:
  RtLaw{"family_one_emits_bare_only", None{}, LClaim{CEq{Ap{Nm{"family_emit_policy"}, Nu{"1"}}, Nm{"EmitBareOnly"}}}}

law text_rt_family_one_emits_bare_only:
  {show_rt(rt_family_one_emits_bare_only()) == law_text(laws_in(laws_rt()), "family_one_emits_bare_only") : String}
def text_rt_family_one_emits_bare_only():
  {==}

law reads_rt_family_one_emits_bare_only:
  {is_rt_law(rt_family_one_emits_bare_only()) == True{} : Bool}
def reads_rt_family_one_emits_bare_only():
  {==}

def bend_family_one_emits_bare_only() -> BendLaw:
  BendLaw{"family_one_emits_bare_only", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.family_emit_policy", [], BTOne{Em{}, BNat{"1"}}}, Sp{1n}, Sp{1n}, BCon{"K.EmitBareOnly", BTNil{}}, Sp{1n}, Sp{1n}, "K.FamilyPolicy", Em{}}}}

law text_bend_family_one_emits_bare_only:
  {show_bend(bend_family_one_emits_bare_only()) == "law family_one_emits_bare_only:\n  {K.family_emit_policy(1n) == K.EmitBareOnly{} : K.FamilyPolicy}" : String}
def text_bend_family_one_emits_bare_only():
  {==}

law reads_bend_family_one_emits_bare_only:
  {is_bend_law(bend_family_one_emits_bare_only()) == True{} : Bool}
def reads_bend_family_one_emits_bare_only():
  {==}

law from_rattle_family_one_emits_bare_only:
  for +ops: Ops
  for proved: says_rt(ops, rt_family_one_emits_bare_only(), Nil{}, True{})
  says_bend(ops, bend_family_one_emits_bare_only(), False{})
def from_rattle_family_one_emits_bare_only(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_family_one_emits_bare_only:
  for +ops: Ops
  for given: says_bend(ops, bend_family_one_emits_bare_only(), True{})
  says_rt(ops, rt_family_one_emits_bare_only(), Nil{}, False{})
def to_rattle_family_one_emits_bare_only(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_family_one_emits_bare_only:
  for proved: says_rt(real_ops(), rt_family_one_emits_bare_only(), Nil{}, True{})
  {K.family_emit_policy(1n) == K.EmitBareOnly{} : K.FamilyPolicy}
def real_from_rattle_family_one_emits_bare_only(proved):
  from_rattle_family_one_emits_bare_only(real_ops(), proved)

law real_to_rattle_family_one_emits_bare_only:
  for given: {K.family_emit_policy(1n) == K.EmitBareOnly{} : K.FamilyPolicy}
  says_rt(real_ops(), rt_family_one_emits_bare_only(), Nil{}, False{})
def real_to_rattle_family_one_emits_bare_only(given):
  to_rattle_family_one_emits_bare_only(real_ops(), given)

# --- family_two_plus_emits_tiers_no_bare ---
def rt_family_two_plus_emits_tiers_no_bare() -> RtLaw:
  RtLaw{"family_two_plus_emits_tiers_no_bare", None{}, LFor{["rest"], "ℕ", LClaim{CEq{Ap{Nm{"family_emit_policy"}, Pa{Op{"+", Nu{"2"}, Nm{"rest"}}}}, Nm{"EmitTiersNoBare"}}}}}

law text_rt_family_two_plus_emits_tiers_no_bare:
  {show_rt(rt_family_two_plus_emits_tiers_no_bare()) == law_text(laws_in(laws_rt()), "family_two_plus_emits_tiers_no_bare") : String}
def text_rt_family_two_plus_emits_tiers_no_bare():
  {==}

law reads_rt_family_two_plus_emits_tiers_no_bare:
  {is_rt_law(rt_family_two_plus_emits_tiers_no_bare()) == True{} : Bool}
def reads_rt_family_two_plus_emits_tiers_no_bare():
  {==}

def bend_family_two_plus_emits_tiers_no_bare() -> BendLaw:
  BendLaw{"family_two_plus_emits_tiers_no_bare", BLawForVal{BQ1{}, "rest", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.family_emit_policy", [], BTOne{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"2"}, BTOne{Sp{1n}, BVar{"rest"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.EmitTiersNoBare", BTNil{}}, Sp{1n}, Sp{1n}, "K.FamilyPolicy", Em{}}}}}

law text_bend_family_two_plus_emits_tiers_no_bare:
  {show_bend(bend_family_two_plus_emits_tiers_no_bare()) == "law family_two_plus_emits_tiers_no_bare:\n  for rest: Nat\n  {K.family_emit_policy(Nat.add(2n, rest)) == K.EmitTiersNoBare{} : K.FamilyPolicy}" : String}
def text_bend_family_two_plus_emits_tiers_no_bare():
  {==}

law reads_bend_family_two_plus_emits_tiers_no_bare:
  {is_bend_law(bend_family_two_plus_emits_tiers_no_bare()) == True{} : Bool}
def reads_bend_family_two_plus_emits_tiers_no_bare():
  {==}

law from_rattle_family_two_plus_emits_tiers_no_bare:
  for +ops: Ops
  for proved: says_rt(ops, rt_family_two_plus_emits_tiers_no_bare(), Nil{}, True{})
  says_bend(ops, bend_family_two_plus_emits_tiers_no_bare(), False{})
def from_rattle_family_two_plus_emits_tiers_no_bare(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_family_two_plus_emits_tiers_no_bare:
  for +ops: Ops
  for given: says_bend(ops, bend_family_two_plus_emits_tiers_no_bare(), True{})
  says_rt(ops, rt_family_two_plus_emits_tiers_no_bare(), Nil{}, False{})
def to_rattle_family_two_plus_emits_tiers_no_bare(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_family_two_plus_emits_tiers_no_bare:
  for proved: says_rt(real_ops(), rt_family_two_plus_emits_tiers_no_bare(), Nil{}, True{})
  for rest: Nat
  {K.family_emit_policy(Nat.add(2n, rest)) == K.EmitTiersNoBare{} : K.FamilyPolicy}
def real_from_rattle_family_two_plus_emits_tiers_no_bare(proved, rest):
  from_rattle_family_two_plus_emits_tiers_no_bare(real_ops(), proved, rest)

law real_to_rattle_family_two_plus_emits_tiers_no_bare:
  for given: @rest: Nat -> {K.family_emit_policy(Nat.add(2n, rest)) == K.EmitTiersNoBare{} : K.FamilyPolicy}
  says_rt(real_ops(), rt_family_two_plus_emits_tiers_no_bare(), Nil{}, False{})
def real_to_rattle_family_two_plus_emits_tiers_no_bare(given):
  to_rattle_family_two_plus_emits_tiers_no_bare(real_ops(), rest => given(rest))

# --- clamp_tier_keeps_supported ---
def rt_clamp_tier_keeps_supported() -> RtLaw:
  RtLaw{"clamp_tier_keeps_supported", None{}, LFor{["mask"], "TierMask", LFor{["t"], "Tier", LCond{CEq{Ap{Ap{Nm{"tier_mask_has"}, Nm{"mask"}}, Nm{"t"}}, Nm{"true"}}, LClaim{CEq{Ap{Ap{Nm{"clamp_tier"}, Nm{"mask"}}, Nm{"t"}}, Ap{Nm{"SomeTier"}, Nm{"t"}}}}}}}}

law text_rt_clamp_tier_keeps_supported:
  {show_rt(rt_clamp_tier_keeps_supported()) == law_text(laws_in(laws_rt()), "clamp_tier_keeps_supported") : String}
def text_rt_clamp_tier_keeps_supported():
  {==}

law reads_rt_clamp_tier_keeps_supported:
  {is_rt_law(rt_clamp_tier_keeps_supported()) == True{} : Bool}
def reads_rt_clamp_tier_keeps_supported():
  {==}

def bend_clamp_tier_keeps_supported() -> BendLaw:
  BendLaw{"clamp_tier_keeps_supported", BLawForVal{BQ2{}, "mask", "K.TierMask", BLawForVal{BQ2{}, "t", "K.Tier", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"K.tier_mask_has", [], BTMore{Em{}, BVar{"mask"}, BTOne{Sp{1n}, BVar{"t"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.clamp_tier", [], BTMore{Em{}, BVar{"mask"}, BTOne{Sp{1n}, BVar{"t"}}}}, Sp{1n}, Sp{1n}, BCon{"K.SomeTier", BTOne{Em{}, BVar{"t"}}}, Sp{1n}, Sp{1n}, "K.OptTier", Em{}}}}}}}

law text_bend_clamp_tier_keeps_supported:
  {show_bend(bend_clamp_tier_keeps_supported()) == "law clamp_tier_keeps_supported:\n  for +mask: K.TierMask\n  for +t: K.Tier\n  for h: {K.tier_mask_has(mask, t) == True{} : Bool}\n  {K.clamp_tier(mask, t) == K.SomeTier{t} : K.OptTier}" : String}
def text_bend_clamp_tier_keeps_supported():
  {==}

law reads_bend_clamp_tier_keeps_supported:
  {is_bend_law(bend_clamp_tier_keeps_supported()) == True{} : Bool}
def reads_bend_clamp_tier_keeps_supported():
  {==}

law from_rattle_clamp_tier_keeps_supported:
  for +ops: Ops
  for proved: says_rt(ops, rt_clamp_tier_keeps_supported(), Nil{}, True{})
  says_bend(ops, bend_clamp_tier_keeps_supported(), False{})
def from_rattle_clamp_tier_keeps_supported(ops, proved):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_clamp_tier_keeps_supported:
  for +ops: Ops
  for given: says_bend(ops, bend_clamp_tier_keeps_supported(), True{})
  says_rt(ops, rt_clamp_tier_keeps_supported(), Nil{}, False{})
def to_rattle_clamp_tier_keeps_supported(ops, given):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_clamp_tier_keeps_supported:
  for proved: says_rt(real_ops(), rt_clamp_tier_keeps_supported(), Nil{}, True{})
  for +mask: K.TierMask
  for +t: K.Tier
  for h: {K.tier_mask_has(mask, t) == True{} : Bool}
  {K.clamp_tier(mask, t) == K.SomeTier{t} : K.OptTier}
def real_from_rattle_clamp_tier_keeps_supported(proved, mask, t, h):
  from_rattle_clamp_tier_keeps_supported(real_ops(), proved, mask, t, h)

law real_to_rattle_clamp_tier_keeps_supported:
  for given: @+mask: K.TierMask -> @+t: K.Tier -> @h: {K.tier_mask_has(mask, t) == True{} : Bool} -> {K.clamp_tier(mask, t) == K.SomeTier{t} : K.OptTier}
  says_rt(real_ops(), rt_clamp_tier_keeps_supported(), Nil{}, False{})
def real_to_rattle_clamp_tier_keeps_supported(given):
  to_rattle_clamp_tier_keeps_supported(real_ops(), mask => t => h => given(mask, t, h))

# --- plan_reconfig_rejects_unsupported_thought ---
def rt_plan_reconfig_rejects_unsupported_thought() -> RtLaw:
  RtLaw{"plan_reconfig_rejects_unsupported_thought", None{}, LFor{["st"], "CtrlState", LFor{["target_model"], "ℕ", LFor{["mask"], "TierMask", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"EffHigh"}}, Nm{"mask"}}, Nm{"false"}}, Ap{Nm{"RejectUnsupportedThought"}, Nm{"TierHigh"}}}}}}}}

law text_rt_plan_reconfig_rejects_unsupported_thought:
  {show_rt(rt_plan_reconfig_rejects_unsupported_thought()) == law_text(laws_in(laws_rt()), "plan_reconfig_rejects_unsupported_thought") : String}
def text_rt_plan_reconfig_rejects_unsupported_thought():
  {==}

law reads_rt_plan_reconfig_rejects_unsupported_thought:
  {is_rt_law(rt_plan_reconfig_rejects_unsupported_thought()) == True{} : Bool}
def reads_rt_plan_reconfig_rejects_unsupported_thought():
  {==}

def bend_plan_reconfig_rejects_unsupported_thought() -> BendLaw:
  BendLaw{"plan_reconfig_rejects_unsupported_thought", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ1{}, "target_model", "Nat", BLawForVal{BQ1{}, "mask", "K.TierMask", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.plan_reconfig", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"target_model"}, BTMore{Sp{1n}, BCon{"K.EffHigh", BTNil{}}, BTMore{Sp{1n}, BVar{"mask"}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RejectUnsupportedThought", BTOne{Em{}, BCon{"K.TierHigh", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.ReconfigPlan", Em{}}}}}}}

law text_bend_plan_reconfig_rejects_unsupported_thought:
  {show_bend(bend_plan_reconfig_rejects_unsupported_thought()) == "law plan_reconfig_rejects_unsupported_thought:\n  for st: K.CtrlState\n  for target_model: Nat\n  for mask: K.TierMask\n  {K.plan_reconfig(st, target_model, K.EffHigh{}, mask, False{}) == K.RejectUnsupportedThought{K.TierHigh{}} : K.ReconfigPlan}" : String}
def text_bend_plan_reconfig_rejects_unsupported_thought():
  {==}

law reads_bend_plan_reconfig_rejects_unsupported_thought:
  {is_bend_law(bend_plan_reconfig_rejects_unsupported_thought()) == True{} : Bool}
def reads_bend_plan_reconfig_rejects_unsupported_thought():
  {==}

law from_rattle_plan_reconfig_rejects_unsupported_thought:
  for +ops: Ops
  for proved: says_rt(ops, rt_plan_reconfig_rejects_unsupported_thought(), Nil{}, True{})
  says_bend(ops, bend_plan_reconfig_rejects_unsupported_thought(), False{})
def from_rattle_plan_reconfig_rejects_unsupported_thought(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_plan_reconfig_rejects_unsupported_thought:
  for +ops: Ops
  for given: says_bend(ops, bend_plan_reconfig_rejects_unsupported_thought(), True{})
  says_rt(ops, rt_plan_reconfig_rejects_unsupported_thought(), Nil{}, False{})
def to_rattle_plan_reconfig_rejects_unsupported_thought(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_plan_reconfig_rejects_unsupported_thought:
  for proved: says_rt(real_ops(), rt_plan_reconfig_rejects_unsupported_thought(), Nil{}, True{})
  for st: K.CtrlState
  for target_model: Nat
  for mask: K.TierMask
  {K.plan_reconfig(st, target_model, K.EffHigh{}, mask, False{}) == K.RejectUnsupportedThought{K.TierHigh{}} : K.ReconfigPlan}
def real_from_rattle_plan_reconfig_rejects_unsupported_thought(proved, st, target_model, mask):
  from_rattle_plan_reconfig_rejects_unsupported_thought(real_ops(), proved, st, target_model, mask)

law real_to_rattle_plan_reconfig_rejects_unsupported_thought:
  for given: @st: K.CtrlState -> @target_model: Nat -> @mask: K.TierMask -> {K.plan_reconfig(st, target_model, K.EffHigh{}, mask, False{}) == K.RejectUnsupportedThought{K.TierHigh{}} : K.ReconfigPlan}
  says_rt(real_ops(), rt_plan_reconfig_rejects_unsupported_thought(), Nil{}, False{})
def real_to_rattle_plan_reconfig_rejects_unsupported_thought(given):
  to_rattle_plan_reconfig_rejects_unsupported_thought(real_ops(), st => target_model => mask => given(st, target_model, mask))

# --- plan_reconfig_rejects_unmasked_tier ---
def rt_plan_reconfig_rejects_unmasked_tier() -> RtLaw:
  RtLaw{"plan_reconfig_rejects_unmasked_tier", None{}, LFor{["st"], "CtrlState", LFor{["target_model"], "ℕ", LFor{["supports"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"plan_reconfig"}, Nm{"st"}}, Nm{"target_model"}}, Nm{"EffXHigh"}}, Pa{Ap{Ap{Ap{Ap{Nm{"MkTierMask"}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"false"}}}}, Nm{"supports"}}, Ap{Nm{"RejectUnsupportedThought"}, Nm{"TierXHigh"}}}}}}}}

law text_rt_plan_reconfig_rejects_unmasked_tier:
  {show_rt(rt_plan_reconfig_rejects_unmasked_tier()) == law_text(laws_in(laws_rt()), "plan_reconfig_rejects_unmasked_tier") : String}
def text_rt_plan_reconfig_rejects_unmasked_tier():
  {==}

law reads_rt_plan_reconfig_rejects_unmasked_tier:
  {is_rt_law(rt_plan_reconfig_rejects_unmasked_tier()) == True{} : Bool}
def reads_rt_plan_reconfig_rejects_unmasked_tier():
  {==}

def bend_plan_reconfig_rejects_unmasked_tier() -> BendLaw:
  BendLaw{"plan_reconfig_rejects_unmasked_tier", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ1{}, "target_model", "Nat", BLawForVal{BQ1{}, "supports", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.plan_reconfig", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"target_model"}, BTMore{Sp{1n}, BCon{"K.EffXHigh", BTNil{}}, BTMore{Sp{1n}, BCon{"K.MkTierMask", BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}}, BTOne{Sp{1n}, BVar{"supports"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RejectUnsupportedThought", BTOne{Em{}, BCon{"K.TierXHigh", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.ReconfigPlan", Em{}}}}}}}

law text_bend_plan_reconfig_rejects_unmasked_tier:
  {show_bend(bend_plan_reconfig_rejects_unmasked_tier()) == "law plan_reconfig_rejects_unmasked_tier:\n  for st: K.CtrlState\n  for target_model: Nat\n  for supports: Bool\n  {K.plan_reconfig(st, target_model, K.EffXHigh{}, K.MkTierMask{True{}, True{}, True{}, False{}}, supports) == K.RejectUnsupportedThought{K.TierXHigh{}} : K.ReconfigPlan}" : String}
def text_bend_plan_reconfig_rejects_unmasked_tier():
  {==}

law reads_bend_plan_reconfig_rejects_unmasked_tier:
  {is_bend_law(bend_plan_reconfig_rejects_unmasked_tier()) == True{} : Bool}
def reads_bend_plan_reconfig_rejects_unmasked_tier():
  {==}

law from_rattle_plan_reconfig_rejects_unmasked_tier:
  for +ops: Ops
  for proved: says_rt(ops, rt_plan_reconfig_rejects_unmasked_tier(), Nil{}, True{})
  says_bend(ops, bend_plan_reconfig_rejects_unmasked_tier(), False{})
def from_rattle_plan_reconfig_rejects_unmasked_tier(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_plan_reconfig_rejects_unmasked_tier:
  for +ops: Ops
  for given: says_bend(ops, bend_plan_reconfig_rejects_unmasked_tier(), True{})
  says_rt(ops, rt_plan_reconfig_rejects_unmasked_tier(), Nil{}, False{})
def to_rattle_plan_reconfig_rejects_unmasked_tier(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_plan_reconfig_rejects_unmasked_tier:
  for proved: says_rt(real_ops(), rt_plan_reconfig_rejects_unmasked_tier(), Nil{}, True{})
  for st: K.CtrlState
  for target_model: Nat
  for supports: Bool
  {K.plan_reconfig(st, target_model, K.EffXHigh{}, K.MkTierMask{True{}, True{}, True{}, False{}}, supports) == K.RejectUnsupportedThought{K.TierXHigh{}} : K.ReconfigPlan}
def real_from_rattle_plan_reconfig_rejects_unmasked_tier(proved, st, target_model, supports):
  from_rattle_plan_reconfig_rejects_unmasked_tier(real_ops(), proved, st, target_model, supports)

law real_to_rattle_plan_reconfig_rejects_unmasked_tier:
  for given: @st: K.CtrlState -> @target_model: Nat -> @supports: Bool -> {K.plan_reconfig(st, target_model, K.EffXHigh{}, K.MkTierMask{True{}, True{}, True{}, False{}}, supports) == K.RejectUnsupportedThought{K.TierXHigh{}} : K.ReconfigPlan}
  says_rt(real_ops(), rt_plan_reconfig_rejects_unmasked_tier(), Nil{}, False{})
def real_to_rattle_plan_reconfig_rejects_unmasked_tier(given):
  to_rattle_plan_reconfig_rejects_unmasked_tier(real_ops(), st => target_model => supports => given(st, target_model, supports))

# --- model_readback_mismatch_rejected ---
def rt_model_readback_mismatch_rejected() -> RtLaw:
  RtLaw{"model_readback_mismatch_rejected", None{}, LFor{["st"], "CtrlState", LFor{["expected", "gap", "new_seq"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"verify_model_readback"}, Nm{"st"}}, Nm{"expected"}}, Nm{"true"}}, Pa{Op{"+", Nm{"expected"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"new_seq"}}, Nm{"RbRejectModel"}}}}}}

law text_rt_model_readback_mismatch_rejected:
  {show_rt(rt_model_readback_mismatch_rejected()) == law_text(laws_in(laws_rt()), "model_readback_mismatch_rejected") : String}
def text_rt_model_readback_mismatch_rejected():
  {==}

law reads_rt_model_readback_mismatch_rejected:
  {is_rt_law(rt_model_readback_mismatch_rejected()) == True{} : Bool}
def reads_rt_model_readback_mismatch_rejected():
  {==}

def bend_model_readback_mismatch_rejected() -> BendLaw:
  BendLaw{"model_readback_mismatch_rejected", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ2{}, "expected", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "new_seq", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.verify_model_readback", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"expected"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"expected"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTOne{Sp{1n}, BVar{"new_seq"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RbRejectModel", BTNil{}}, Sp{1n}, Sp{1n}, "K.ReadbackVerdict", Em{}}}}}}}}

law text_bend_model_readback_mismatch_rejected:
  {show_bend(bend_model_readback_mismatch_rejected()) == "law model_readback_mismatch_rejected:\n  for st: K.CtrlState\n  for +expected: Nat\n  for gap: Nat\n  for new_seq: Nat\n  {K.verify_model_readback(st, expected, True{}, Nat.add(expected, Nat.add(1n, gap)), new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}" : String}
def text_bend_model_readback_mismatch_rejected():
  {==}

law reads_bend_model_readback_mismatch_rejected:
  {is_bend_law(bend_model_readback_mismatch_rejected()) == True{} : Bool}
def reads_bend_model_readback_mismatch_rejected():
  {==}

law from_rattle_model_readback_mismatch_rejected:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_readback_mismatch_rejected(), Nil{}, True{})
  says_bend(ops, bend_model_readback_mismatch_rejected(), False{})
def from_rattle_model_readback_mismatch_rejected(ops, proved):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_model_readback_mismatch_rejected:
  for +ops: Ops
  for given: says_bend(ops, bend_model_readback_mismatch_rejected(), True{})
  says_rt(ops, rt_model_readback_mismatch_rejected(), Nil{}, False{})
def to_rattle_model_readback_mismatch_rejected(ops, given):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_model_readback_mismatch_rejected:
  for proved: says_rt(real_ops(), rt_model_readback_mismatch_rejected(), Nil{}, True{})
  for st: K.CtrlState
  for +expected: Nat
  for gap: Nat
  for new_seq: Nat
  {K.verify_model_readback(st, expected, True{}, Nat.add(expected, Nat.add(1n, gap)), new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}
def real_from_rattle_model_readback_mismatch_rejected(proved, st, expected, gap, new_seq):
  from_rattle_model_readback_mismatch_rejected(real_ops(), proved, st, expected, gap, new_seq)

law real_to_rattle_model_readback_mismatch_rejected:
  for given: @st: K.CtrlState -> @+expected: Nat -> @gap: Nat -> @new_seq: Nat -> {K.verify_model_readback(st, expected, True{}, Nat.add(expected, Nat.add(1n, gap)), new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}
  says_rt(real_ops(), rt_model_readback_mismatch_rejected(), Nil{}, False{})
def real_to_rattle_model_readback_mismatch_rejected(given):
  to_rattle_model_readback_mismatch_rejected(real_ops(), st => expected => gap => new_seq => given(st, expected, gap, new_seq))

# --- model_readback_clears_stale_thought ---
def rt_model_readback_clears_stale_thought() -> RtLaw:
  RtLaw{"model_readback_clears_stale_thought", None{}, LFor{["st"], "CtrlState", LFor{["expected", "new_seq"], "ℕ", LClaim{CEq{Ap{Nm{"rb_thought_cleared"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"verify_model_readback"}, Nm{"st"}}, Nm{"expected"}}, Nm{"true"}}, Nm{"expected"}}, Nm{"new_seq"}}}}, Nm{"true"}}}}}}

law text_rt_model_readback_clears_stale_thought:
  {show_rt(rt_model_readback_clears_stale_thought()) == law_text(laws_in(laws_rt()), "model_readback_clears_stale_thought") : String}
def text_rt_model_readback_clears_stale_thought():
  {==}

law reads_rt_model_readback_clears_stale_thought:
  {is_rt_law(rt_model_readback_clears_stale_thought()) == True{} : Bool}
def reads_rt_model_readback_clears_stale_thought():
  {==}

def bend_model_readback_clears_stale_thought() -> BendLaw:
  BendLaw{"model_readback_clears_stale_thought", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ2{}, "expected", "Nat", BLawForVal{BQ1{}, "new_seq", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"rb_thought_cleared", [], BTOne{Em{}, BCall{"K.verify_model_readback", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"expected"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"expected"}, BTOne{Sp{1n}, BVar{"new_seq"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_model_readback_clears_stale_thought:
  {show_bend(bend_model_readback_clears_stale_thought()) == "law model_readback_clears_stale_thought:\n  for st: K.CtrlState\n  for +expected: Nat\n  for new_seq: Nat\n  {rb_thought_cleared(K.verify_model_readback(st, expected, True{}, expected, new_seq)) == True{} : Bool}" : String}
def text_bend_model_readback_clears_stale_thought():
  {==}

law reads_bend_model_readback_clears_stale_thought:
  {is_bend_law(bend_model_readback_clears_stale_thought()) == True{} : Bool}
def reads_bend_model_readback_clears_stale_thought():
  {==}

law from_rattle_model_readback_clears_stale_thought:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_readback_clears_stale_thought(), Nil{}, True{})
  says_bend(ops, bend_model_readback_clears_stale_thought(), False{})
def from_rattle_model_readback_clears_stale_thought(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_model_readback_clears_stale_thought:
  for +ops: Ops
  for given: says_bend(ops, bend_model_readback_clears_stale_thought(), True{})
  says_rt(ops, rt_model_readback_clears_stale_thought(), Nil{}, False{})
def to_rattle_model_readback_clears_stale_thought(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_model_readback_clears_stale_thought:
  for proved: says_rt(real_ops(), rt_model_readback_clears_stale_thought(), Nil{}, True{})
  for st: K.CtrlState
  for +expected: Nat
  for new_seq: Nat
  {L.rb_thought_cleared(K.verify_model_readback(st, expected, True{}, expected, new_seq)) == True{} : Bool}
def real_from_rattle_model_readback_clears_stale_thought(proved, st, expected, new_seq):
  from_rattle_model_readback_clears_stale_thought(real_ops(), proved, st, expected, new_seq)

law real_to_rattle_model_readback_clears_stale_thought:
  for given: @st: K.CtrlState -> @+expected: Nat -> @new_seq: Nat -> {L.rb_thought_cleared(K.verify_model_readback(st, expected, True{}, expected, new_seq)) == True{} : Bool}
  says_rt(real_ops(), rt_model_readback_clears_stale_thought(), Nil{}, False{})
def real_to_rattle_model_readback_clears_stale_thought(given):
  to_rattle_model_readback_clears_stale_thought(real_ops(), st => expected => new_seq => given(st, expected, new_seq))

# --- thought_readback_checks_model ---
def rt_thought_readback_checks_model() -> RtLaw:
  RtLaw{"thought_readback_checks_model", None{}, LFor{["st"], "CtrlState", LFor{["expected_model", "gap"], "ℕ", LFor{["expected_tier"], "Tier", LFor{["has_t"], "Bool", LFor{["rb_tier"], "Tier", LFor{["new_seq"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"verify_thought_readback"}, Nm{"st"}}, Nm{"expected_model"}}, Nm{"expected_tier"}}, Nm{"true"}}, Pa{Op{"+", Nm{"expected_model"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"has_t"}}, Nm{"rb_tier"}}, Nm{"new_seq"}}, Nm{"RbRejectModel"}}}}}}}}}}

law text_rt_thought_readback_checks_model:
  {show_rt(rt_thought_readback_checks_model()) == law_text(laws_in(laws_rt()), "thought_readback_checks_model") : String}
def text_rt_thought_readback_checks_model():
  {==}

law reads_rt_thought_readback_checks_model:
  {is_rt_law(rt_thought_readback_checks_model()) == True{} : Bool}
def reads_rt_thought_readback_checks_model():
  {==}

def bend_thought_readback_checks_model() -> BendLaw:
  BendLaw{"thought_readback_checks_model", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ2{}, "expected_model", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "expected_tier", "K.Tier", BLawForVal{BQ1{}, "has_t", "Bool", BLawForVal{BQ1{}, "rb_tier", "K.Tier", BLawForVal{BQ1{}, "new_seq", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.verify_thought_readback", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"expected_model"}, BTMore{Sp{1n}, BVar{"expected_tier"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"expected_model"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTMore{Sp{1n}, BVar{"has_t"}, BTMore{Sp{1n}, BVar{"rb_tier"}, BTOne{Sp{1n}, BVar{"new_seq"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RbRejectModel", BTNil{}}, Sp{1n}, Sp{1n}, "K.ReadbackVerdict", Em{}}}}}}}}}}}

law text_bend_thought_readback_checks_model:
  {show_bend(bend_thought_readback_checks_model()) == "law thought_readback_checks_model:\n  for st: K.CtrlState\n  for +expected_model: Nat\n  for gap: Nat\n  for expected_tier: K.Tier\n  for has_t: Bool\n  for rb_tier: K.Tier\n  for new_seq: Nat\n  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, Nat.add(expected_model, Nat.add(1n, gap)), has_t, rb_tier, new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}" : String}
def text_bend_thought_readback_checks_model():
  {==}

law reads_bend_thought_readback_checks_model:
  {is_bend_law(bend_thought_readback_checks_model()) == True{} : Bool}
def reads_bend_thought_readback_checks_model():
  {==}

law from_rattle_thought_readback_checks_model:
  for +ops: Ops
  for proved: says_rt(ops, rt_thought_readback_checks_model(), Nil{}, True{})
  says_bend(ops, bend_thought_readback_checks_model(), False{})
def from_rattle_thought_readback_checks_model(ops, proved):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => proved(v0, v1, v2, v3, v4, v5, v6)

law to_rattle_thought_readback_checks_model:
  for +ops: Ops
  for given: says_bend(ops, bend_thought_readback_checks_model(), True{})
  says_rt(ops, rt_thought_readback_checks_model(), Nil{}, False{})
def to_rattle_thought_readback_checks_model(ops, given):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => given(v0, v1, v2, v3, v4, v5, v6)

law real_from_rattle_thought_readback_checks_model:
  for proved: says_rt(real_ops(), rt_thought_readback_checks_model(), Nil{}, True{})
  for st: K.CtrlState
  for +expected_model: Nat
  for gap: Nat
  for expected_tier: K.Tier
  for has_t: Bool
  for rb_tier: K.Tier
  for new_seq: Nat
  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, Nat.add(expected_model, Nat.add(1n, gap)), has_t, rb_tier, new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}
def real_from_rattle_thought_readback_checks_model(proved, st, expected_model, gap, expected_tier, has_t, rb_tier, new_seq):
  from_rattle_thought_readback_checks_model(real_ops(), proved, st, expected_model, gap, expected_tier, has_t, rb_tier, new_seq)

law real_to_rattle_thought_readback_checks_model:
  for given: @st: K.CtrlState -> @+expected_model: Nat -> @gap: Nat -> @expected_tier: K.Tier -> @has_t: Bool -> @rb_tier: K.Tier -> @new_seq: Nat -> {K.verify_thought_readback(st, expected_model, expected_tier, True{}, Nat.add(expected_model, Nat.add(1n, gap)), has_t, rb_tier, new_seq) == K.RbRejectModel{} : K.ReadbackVerdict}
  says_rt(real_ops(), rt_thought_readback_checks_model(), Nil{}, False{})
def real_to_rattle_thought_readback_checks_model(given):
  to_rattle_thought_readback_checks_model(real_ops(), st => expected_model => gap => expected_tier => has_t => rb_tier => new_seq => given(st, expected_model, gap, expected_tier, has_t, rb_tier, new_seq))

# --- thought_readback_checks_thought ---
def rt_thought_readback_checks_thought() -> RtLaw:
  RtLaw{"thought_readback_checks_thought", None{}, LFor{["st"], "CtrlState", LFor{["expected_model"], "ℕ", LFor{["expected_tier", "rb_tier"], "Tier", LFor{["new_seq"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"verify_thought_readback"}, Nm{"st"}}, Nm{"expected_model"}}, Nm{"expected_tier"}}, Nm{"true"}}, Nm{"expected_model"}}, Nm{"false"}}, Nm{"rb_tier"}}, Nm{"new_seq"}}, Nm{"RbRejectThought"}}}}}}}}

law text_rt_thought_readback_checks_thought:
  {show_rt(rt_thought_readback_checks_thought()) == law_text(laws_in(laws_rt()), "thought_readback_checks_thought") : String}
def text_rt_thought_readback_checks_thought():
  {==}

law reads_rt_thought_readback_checks_thought:
  {is_rt_law(rt_thought_readback_checks_thought()) == True{} : Bool}
def reads_rt_thought_readback_checks_thought():
  {==}

def bend_thought_readback_checks_thought() -> BendLaw:
  BendLaw{"thought_readback_checks_thought", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ2{}, "expected_model", "Nat", BLawForVal{BQ1{}, "expected_tier", "K.Tier", BLawForVal{BQ1{}, "rb_tier", "K.Tier", BLawForVal{BQ1{}, "new_seq", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.verify_thought_readback", [], BTMore{Em{}, BVar{"st"}, BTMore{Sp{1n}, BVar{"expected_model"}, BTMore{Sp{1n}, BVar{"expected_tier"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"expected_model"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"rb_tier"}, BTOne{Sp{1n}, BVar{"new_seq"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RbRejectThought", BTNil{}}, Sp{1n}, Sp{1n}, "K.ReadbackVerdict", Em{}}}}}}}}}

law text_bend_thought_readback_checks_thought:
  {show_bend(bend_thought_readback_checks_thought()) == "law thought_readback_checks_thought:\n  for st: K.CtrlState\n  for +expected_model: Nat\n  for expected_tier: K.Tier\n  for rb_tier: K.Tier\n  for new_seq: Nat\n  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, expected_model, False{}, rb_tier, new_seq) == K.RbRejectThought{} : K.ReadbackVerdict}" : String}
def text_bend_thought_readback_checks_thought():
  {==}

law reads_bend_thought_readback_checks_thought:
  {is_bend_law(bend_thought_readback_checks_thought()) == True{} : Bool}
def reads_bend_thought_readback_checks_thought():
  {==}

law from_rattle_thought_readback_checks_thought:
  for +ops: Ops
  for proved: says_rt(ops, rt_thought_readback_checks_thought(), Nil{}, True{})
  says_bend(ops, bend_thought_readback_checks_thought(), False{})
def from_rattle_thought_readback_checks_thought(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_thought_readback_checks_thought:
  for +ops: Ops
  for given: says_bend(ops, bend_thought_readback_checks_thought(), True{})
  says_rt(ops, rt_thought_readback_checks_thought(), Nil{}, False{})
def to_rattle_thought_readback_checks_thought(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_thought_readback_checks_thought:
  for proved: says_rt(real_ops(), rt_thought_readback_checks_thought(), Nil{}, True{})
  for st: K.CtrlState
  for +expected_model: Nat
  for expected_tier: K.Tier
  for rb_tier: K.Tier
  for new_seq: Nat
  {K.verify_thought_readback(st, expected_model, expected_tier, True{}, expected_model, False{}, rb_tier, new_seq) == K.RbRejectThought{} : K.ReadbackVerdict}
def real_from_rattle_thought_readback_checks_thought(proved, st, expected_model, expected_tier, rb_tier, new_seq):
  from_rattle_thought_readback_checks_thought(real_ops(), proved, st, expected_model, expected_tier, rb_tier, new_seq)

law real_to_rattle_thought_readback_checks_thought:
  for given: @st: K.CtrlState -> @+expected_model: Nat -> @expected_tier: K.Tier -> @rb_tier: K.Tier -> @new_seq: Nat -> {K.verify_thought_readback(st, expected_model, expected_tier, True{}, expected_model, False{}, rb_tier, new_seq) == K.RbRejectThought{} : K.ReadbackVerdict}
  says_rt(real_ops(), rt_thought_readback_checks_thought(), Nil{}, False{})
def real_to_rattle_thought_readback_checks_thought(given):
  to_rattle_thought_readback_checks_thought(real_ops(), st => expected_model => expected_tier => rb_tier => new_seq => given(st, expected_model, expected_tier, rb_tier, new_seq))

# --- parked_thought_equals_verified_active ---
def rt_parked_thought_equals_verified_active() -> RtLaw:
  RtLaw{"parked_thought_equals_verified_active", None{}, LFor{["hm"], "Bool", LFor{["m"], "ℕ", LFor{["t"], "OptTier", LFor{["s"], "ℕ", LClaim{CEq{Ap{Nm{"expected_parked_thought"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"hm"}}, Nm{"m"}}, Nm{"true"}}, Nm{"t"}}, Nm{"s"}}}}, Nm{"t"}}}}}}}}

law text_rt_parked_thought_equals_verified_active:
  {show_rt(rt_parked_thought_equals_verified_active()) == law_text(laws_in(laws_rt()), "parked_thought_equals_verified_active") : String}
def text_rt_parked_thought_equals_verified_active():
  {==}

law reads_rt_parked_thought_equals_verified_active:
  {is_rt_law(rt_parked_thought_equals_verified_active()) == True{} : Bool}
def reads_rt_parked_thought_equals_verified_active():
  {==}

def bend_parked_thought_equals_verified_active() -> BendLaw:
  BendLaw{"parked_thought_equals_verified_active", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "m", "Nat", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ1{}, "s", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.expected_parked_thought", [], BTOne{Em{}, BCon{"K.MkCtrlState", BTMore{Em{}, BVar{"hm"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"s"}}}}}}}}}, Sp{1n}, Sp{1n}, BVar{"t"}, Sp{1n}, Sp{1n}, "K.OptTier", Em{}}}}}}}}

law text_bend_parked_thought_equals_verified_active:
  {show_bend(bend_parked_thought_equals_verified_active()) == "law parked_thought_equals_verified_active:\n  for hm: Bool\n  for m: Nat\n  for t: K.OptTier\n  for s: Nat\n  {K.expected_parked_thought(K.MkCtrlState{hm, m, True{}, t, s}) == t : K.OptTier}" : String}
def text_bend_parked_thought_equals_verified_active():
  {==}

law reads_bend_parked_thought_equals_verified_active:
  {is_bend_law(bend_parked_thought_equals_verified_active()) == True{} : Bool}
def reads_bend_parked_thought_equals_verified_active():
  {==}

law from_rattle_parked_thought_equals_verified_active:
  for +ops: Ops
  for proved: says_rt(ops, rt_parked_thought_equals_verified_active(), Nil{}, True{})
  says_bend(ops, bend_parked_thought_equals_verified_active(), False{})
def from_rattle_parked_thought_equals_verified_active(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_parked_thought_equals_verified_active:
  for +ops: Ops
  for given: says_bend(ops, bend_parked_thought_equals_verified_active(), True{})
  says_rt(ops, rt_parked_thought_equals_verified_active(), Nil{}, False{})
def to_rattle_parked_thought_equals_verified_active(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_parked_thought_equals_verified_active:
  for proved: says_rt(real_ops(), rt_parked_thought_equals_verified_active(), Nil{}, True{})
  for hm: Bool
  for m: Nat
  for t: K.OptTier
  for s: Nat
  {K.expected_parked_thought(K.MkCtrlState{hm, m, True{}, t, s}) == t : K.OptTier}
def real_from_rattle_parked_thought_equals_verified_active(proved, hm, m, t, s):
  from_rattle_parked_thought_equals_verified_active(real_ops(), proved, hm, m, t, s)

law real_to_rattle_parked_thought_equals_verified_active:
  for given: @hm: Bool -> @m: Nat -> @t: K.OptTier -> @s: Nat -> {K.expected_parked_thought(K.MkCtrlState{hm, m, True{}, t, s}) == t : K.OptTier}
  says_rt(real_ops(), rt_parked_thought_equals_verified_active(), Nil{}, False{})
def real_to_rattle_parked_thought_equals_verified_active(given):
  to_rattle_parked_thought_equals_verified_active(real_ops(), hm => m => t => s => given(hm, m, t, s))

# --- parked_thought_none_when_unverified ---
def rt_parked_thought_none_when_unverified() -> RtLaw:
  RtLaw{"parked_thought_none_when_unverified", None{}, LFor{["hm"], "Bool", LFor{["m"], "ℕ", LFor{["t"], "OptTier", LFor{["s"], "ℕ", LClaim{CEq{Ap{Nm{"expected_parked_thought"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"hm"}}, Nm{"m"}}, Nm{"false"}}, Nm{"t"}}, Nm{"s"}}}}, Nm{"NoTier"}}}}}}}}

law text_rt_parked_thought_none_when_unverified:
  {show_rt(rt_parked_thought_none_when_unverified()) == law_text(laws_in(laws_rt()), "parked_thought_none_when_unverified") : String}
def text_rt_parked_thought_none_when_unverified():
  {==}

law reads_rt_parked_thought_none_when_unverified:
  {is_rt_law(rt_parked_thought_none_when_unverified()) == True{} : Bool}
def reads_rt_parked_thought_none_when_unverified():
  {==}

def bend_parked_thought_none_when_unverified() -> BendLaw:
  BendLaw{"parked_thought_none_when_unverified", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "m", "Nat", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ1{}, "s", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.expected_parked_thought", [], BTOne{Em{}, BCon{"K.MkCtrlState", BTMore{Em{}, BVar{"hm"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"s"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.NoTier", BTNil{}}, Sp{1n}, Sp{1n}, "K.OptTier", Em{}}}}}}}}

law text_bend_parked_thought_none_when_unverified:
  {show_bend(bend_parked_thought_none_when_unverified()) == "law parked_thought_none_when_unverified:\n  for hm: Bool\n  for m: Nat\n  for t: K.OptTier\n  for s: Nat\n  {K.expected_parked_thought(K.MkCtrlState{hm, m, False{}, t, s}) == K.NoTier{} : K.OptTier}" : String}
def text_bend_parked_thought_none_when_unverified():
  {==}

law reads_bend_parked_thought_none_when_unverified:
  {is_bend_law(bend_parked_thought_none_when_unverified()) == True{} : Bool}
def reads_bend_parked_thought_none_when_unverified():
  {==}

law from_rattle_parked_thought_none_when_unverified:
  for +ops: Ops
  for proved: says_rt(ops, rt_parked_thought_none_when_unverified(), Nil{}, True{})
  says_bend(ops, bend_parked_thought_none_when_unverified(), False{})
def from_rattle_parked_thought_none_when_unverified(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_parked_thought_none_when_unverified:
  for +ops: Ops
  for given: says_bend(ops, bend_parked_thought_none_when_unverified(), True{})
  says_rt(ops, rt_parked_thought_none_when_unverified(), Nil{}, False{})
def to_rattle_parked_thought_none_when_unverified(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_parked_thought_none_when_unverified:
  for proved: says_rt(real_ops(), rt_parked_thought_none_when_unverified(), Nil{}, True{})
  for hm: Bool
  for m: Nat
  for t: K.OptTier
  for s: Nat
  {K.expected_parked_thought(K.MkCtrlState{hm, m, False{}, t, s}) == K.NoTier{} : K.OptTier}
def real_from_rattle_parked_thought_none_when_unverified(proved, hm, m, t, s):
  from_rattle_parked_thought_none_when_unverified(real_ops(), proved, hm, m, t, s)

law real_to_rattle_parked_thought_none_when_unverified:
  for given: @hm: Bool -> @m: Nat -> @t: K.OptTier -> @s: Nat -> {K.expected_parked_thought(K.MkCtrlState{hm, m, False{}, t, s}) == K.NoTier{} : K.OptTier}
  says_rt(real_ops(), rt_parked_thought_none_when_unverified(), Nil{}, False{})
def real_to_rattle_parked_thought_none_when_unverified(given):
  to_rattle_parked_thought_none_when_unverified(real_ops(), hm => m => t => s => given(hm, m, t, s))

# --- stale_seq_never_overwrites_controls ---
def rt_stale_seq_never_overwrites_controls() -> RtLaw:
  RtLaw{"stale_seq_never_overwrites_controls", None{}, LFor{["lane"], "ControlLane", LFor{["hm"], "Bool", LFor{["m"], "ℕ", LFor{["ht"], "Bool", LFor{["t"], "OptTier", LFor{["update_seq", "gap"], "ℕ", LFor{["wf", "hmo"], "Bool", LFor{["rm"], "ℕ", LFor{["hto"], "Bool", LFor{["rt"], "OptTier", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"hm"}}, Nm{"m"}}, Nm{"ht"}}, Nm{"t"}}, Pa{Op{"+", Nm{"update_seq"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}}}, Nm{"update_seq"}}, Nm{"wf"}}, Nm{"hmo"}}, Nm{"rm"}}, Nm{"hto"}}, Nm{"rt"}}, Nm{"StaleInvalidate"}}}}}}}}}}}}}}

law text_rt_stale_seq_never_overwrites_controls:
  {show_rt(rt_stale_seq_never_overwrites_controls()) == law_text(laws_in(laws_rt()), "stale_seq_never_overwrites_controls") : String}
def text_rt_stale_seq_never_overwrites_controls():
  {==}

law reads_rt_stale_seq_never_overwrites_controls:
  {is_rt_law(rt_stale_seq_never_overwrites_controls()) == True{} : Bool}
def reads_rt_stale_seq_never_overwrites_controls():
  {==}

def bend_stale_seq_never_overwrites_controls() -> BendLaw:
  BendLaw{"stale_seq_never_overwrites_controls", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "m", "Nat", BLawForVal{BQ1{}, "ht", "Bool", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ2{}, "update_seq", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "wf", "Bool", BLawForVal{BQ1{}, "hmo", "Bool", BLawForVal{BQ1{}, "rm", "Nat", BLawForVal{BQ1{}, "hto", "Bool", BLawForVal{BQ1{}, "rt", "K.OptTier", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BVar{"hm"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"ht"}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"update_seq"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}}}}}}}, BTMore{Sp{1n}, BVar{"update_seq"}, BTMore{Sp{1n}, BVar{"wf"}, BTMore{Sp{1n}, BVar{"hmo"}, BTMore{Sp{1n}, BVar{"rm"}, BTMore{Sp{1n}, BVar{"hto"}, BTOne{Sp{1n}, BVar{"rt"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.StaleInvalidate", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}}}}}}}}}

law text_bend_stale_seq_never_overwrites_controls:
  {show_bend(bend_stale_seq_never_overwrites_controls()) == "law stale_seq_never_overwrites_controls:\n  for lane: K.ControlLane\n  for hm: Bool\n  for m: Nat\n  for ht: Bool\n  for t: K.OptTier\n  for +update_seq: Nat\n  for gap: Nat\n  for wf: Bool\n  for hmo: Bool\n  for rm: Nat\n  for hto: Bool\n  for rt: K.OptTier\n  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, Nat.add(update_seq, Nat.add(1n, gap))}, update_seq, wf, hmo, rm, hto, rt) == K.StaleInvalidate{} : K.DriftOutcome}" : String}
def text_bend_stale_seq_never_overwrites_controls():
  {==}

law reads_bend_stale_seq_never_overwrites_controls:
  {is_bend_law(bend_stale_seq_never_overwrites_controls()) == True{} : Bool}
def reads_bend_stale_seq_never_overwrites_controls():
  {==}

law from_rattle_stale_seq_never_overwrites_controls:
  for +ops: Ops
  for proved: says_rt(ops, rt_stale_seq_never_overwrites_controls(), Nil{}, True{})
  says_bend(ops, bend_stale_seq_never_overwrites_controls(), False{})
def from_rattle_stale_seq_never_overwrites_controls(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11)

law to_rattle_stale_seq_never_overwrites_controls:
  for +ops: Ops
  for given: says_bend(ops, bend_stale_seq_never_overwrites_controls(), True{})
  says_rt(ops, rt_stale_seq_never_overwrites_controls(), Nil{}, False{})
def to_rattle_stale_seq_never_overwrites_controls(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11)

law real_from_rattle_stale_seq_never_overwrites_controls:
  for proved: says_rt(real_ops(), rt_stale_seq_never_overwrites_controls(), Nil{}, True{})
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +update_seq: Nat
  for gap: Nat
  for wf: Bool
  for hmo: Bool
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, Nat.add(update_seq, Nat.add(1n, gap))}, update_seq, wf, hmo, rm, hto, rt) == K.StaleInvalidate{} : K.DriftOutcome}
def real_from_rattle_stale_seq_never_overwrites_controls(proved, lane, hm, m, ht, t, update_seq, gap, wf, hmo, rm, hto, rt):
  from_rattle_stale_seq_never_overwrites_controls(real_ops(), proved, lane, hm, m, ht, t, update_seq, gap, wf, hmo, rm, hto, rt)

law real_to_rattle_stale_seq_never_overwrites_controls:
  for given: @lane: K.ControlLane -> @hm: Bool -> @m: Nat -> @ht: Bool -> @t: K.OptTier -> @+update_seq: Nat -> @gap: Nat -> @wf: Bool -> @hmo: Bool -> @rm: Nat -> @hto: Bool -> @rt: K.OptTier -> {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, Nat.add(update_seq, Nat.add(1n, gap))}, update_seq, wf, hmo, rm, hto, rt) == K.StaleInvalidate{} : K.DriftOutcome}
  says_rt(real_ops(), rt_stale_seq_never_overwrites_controls(), Nil{}, False{})
def real_to_rattle_stale_seq_never_overwrites_controls(given):
  to_rattle_stale_seq_never_overwrites_controls(real_ops(), lane => hm => m => ht => t => update_seq => gap => wf => hmo => rm => hto => rt => given(lane, hm, m, ht, t, update_seq, gap, wf, hmo, rm, hto, rt))

# --- malformed_config_update_drifts ---
def rt_malformed_config_update_drifts() -> RtLaw:
  RtLaw{"malformed_config_update_drifts", None{}, LFor{["lane"], "ControlLane", LFor{["hm"], "Bool", LFor{["m"], "ℕ", LFor{["ht"], "Bool", LFor{["t"], "OptTier", LFor{["seq", "gap"], "ℕ", LFor{["hmo"], "Bool", LFor{["rm"], "ℕ", LFor{["hto"], "Bool", LFor{["rt"], "OptTier", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"hm"}}, Nm{"m"}}, Nm{"ht"}}, Nm{"t"}}, Nm{"seq"}}}}, Pa{Op{"+", Nm{"seq"}, Nm{"gap"}}}}, Nm{"false"}}, Nm{"hmo"}}, Nm{"rm"}}, Nm{"hto"}}, Nm{"rt"}}, Nm{"DriftDetected"}}}}}}}}}}}}}}

law text_rt_malformed_config_update_drifts:
  {show_rt(rt_malformed_config_update_drifts()) == law_text(laws_in(laws_rt()), "malformed_config_update_drifts") : String}
def text_rt_malformed_config_update_drifts():
  {==}

law reads_rt_malformed_config_update_drifts:
  {is_rt_law(rt_malformed_config_update_drifts()) == True{} : Bool}
def reads_rt_malformed_config_update_drifts():
  {==}

def bend_malformed_config_update_drifts() -> BendLaw:
  BendLaw{"malformed_config_update_drifts", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "m", "Nat", BLawForVal{BQ1{}, "ht", "Bool", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ2{}, "seq", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "hmo", "Bool", BLawForVal{BQ1{}, "rm", "Nat", BLawForVal{BQ1{}, "hto", "Bool", BLawForVal{BQ1{}, "rt", "K.OptTier", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BVar{"hm"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"ht"}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"seq"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"seq"}, BTOne{Sp{1n}, BVar{"gap"}}}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"hmo"}, BTMore{Sp{1n}, BVar{"rm"}, BTMore{Sp{1n}, BVar{"hto"}, BTOne{Sp{1n}, BVar{"rt"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DriftDetected", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}}}}}}}}

law text_bend_malformed_config_update_drifts:
  {show_bend(bend_malformed_config_update_drifts()) == "law malformed_config_update_drifts:\n  for lane: K.ControlLane\n  for hm: Bool\n  for m: Nat\n  for ht: Bool\n  for t: K.OptTier\n  for +seq: Nat\n  for gap: Nat\n  for hmo: Bool\n  for rm: Nat\n  for hto: Bool\n  for rt: K.OptTier\n  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), False{}, hmo, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}" : String}
def text_bend_malformed_config_update_drifts():
  {==}

law reads_bend_malformed_config_update_drifts:
  {is_bend_law(bend_malformed_config_update_drifts()) == True{} : Bool}
def reads_bend_malformed_config_update_drifts():
  {==}

law from_rattle_malformed_config_update_drifts:
  for +ops: Ops
  for proved: says_rt(ops, rt_malformed_config_update_drifts(), Nil{}, True{})
  says_bend(ops, bend_malformed_config_update_drifts(), False{})
def from_rattle_malformed_config_update_drifts(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_malformed_config_update_drifts:
  for +ops: Ops
  for given: says_bend(ops, bend_malformed_config_update_drifts(), True{})
  says_rt(ops, rt_malformed_config_update_drifts(), Nil{}, False{})
def to_rattle_malformed_config_update_drifts(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_malformed_config_update_drifts:
  for proved: says_rt(real_ops(), rt_malformed_config_update_drifts(), Nil{}, True{})
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for gap: Nat
  for hmo: Bool
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), False{}, hmo, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}
def real_from_rattle_malformed_config_update_drifts(proved, lane, hm, m, ht, t, seq, gap, hmo, rm, hto, rt):
  from_rattle_malformed_config_update_drifts(real_ops(), proved, lane, hm, m, ht, t, seq, gap, hmo, rm, hto, rt)

law real_to_rattle_malformed_config_update_drifts:
  for given: @lane: K.ControlLane -> @hm: Bool -> @m: Nat -> @ht: Bool -> @t: K.OptTier -> @+seq: Nat -> @gap: Nat -> @hmo: Bool -> @rm: Nat -> @hto: Bool -> @rt: K.OptTier -> {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), False{}, hmo, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}
  says_rt(real_ops(), rt_malformed_config_update_drifts(), Nil{}, False{})
def real_to_rattle_malformed_config_update_drifts(given):
  to_rattle_malformed_config_update_drifts(real_ops(), lane => hm => m => ht => t => seq => gap => hmo => rm => hto => rt => given(lane, hm, m, ht, t, seq, gap, hmo, rm, hto, rt))

# --- empty_model_config_update_drifts ---
def rt_empty_model_config_update_drifts() -> RtLaw:
  RtLaw{"empty_model_config_update_drifts", None{}, LFor{["lane"], "ControlLane", LFor{["hm"], "Bool", LFor{["m"], "ℕ", LFor{["ht"], "Bool", LFor{["t"], "OptTier", LFor{["seq", "gap", "rm"], "ℕ", LFor{["hto"], "Bool", LFor{["rt"], "OptTier", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"hm"}}, Nm{"m"}}, Nm{"ht"}}, Nm{"t"}}, Nm{"seq"}}}}, Pa{Op{"+", Nm{"seq"}, Nm{"gap"}}}}, Nm{"true"}}, Nm{"false"}}, Nm{"rm"}}, Nm{"hto"}}, Nm{"rt"}}, Nm{"DriftDetected"}}}}}}}}}}}}

law text_rt_empty_model_config_update_drifts:
  {show_rt(rt_empty_model_config_update_drifts()) == law_text(laws_in(laws_rt()), "empty_model_config_update_drifts") : String}
def text_rt_empty_model_config_update_drifts():
  {==}

law reads_rt_empty_model_config_update_drifts:
  {is_rt_law(rt_empty_model_config_update_drifts()) == True{} : Bool}
def reads_rt_empty_model_config_update_drifts():
  {==}

def bend_empty_model_config_update_drifts() -> BendLaw:
  BendLaw{"empty_model_config_update_drifts", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "m", "Nat", BLawForVal{BQ1{}, "ht", "Bool", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ2{}, "seq", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "rm", "Nat", BLawForVal{BQ1{}, "hto", "Bool", BLawForVal{BQ1{}, "rt", "K.OptTier", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BVar{"hm"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"ht"}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"seq"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"seq"}, BTOne{Sp{1n}, BVar{"gap"}}}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"rm"}, BTMore{Sp{1n}, BVar{"hto"}, BTOne{Sp{1n}, BVar{"rt"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DriftDetected", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}}}}}}}

law text_bend_empty_model_config_update_drifts:
  {show_bend(bend_empty_model_config_update_drifts()) == "law empty_model_config_update_drifts:\n  for lane: K.ControlLane\n  for hm: Bool\n  for m: Nat\n  for ht: Bool\n  for t: K.OptTier\n  for +seq: Nat\n  for gap: Nat\n  for rm: Nat\n  for hto: Bool\n  for rt: K.OptTier\n  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), True{}, False{}, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}" : String}
def text_bend_empty_model_config_update_drifts():
  {==}

law reads_bend_empty_model_config_update_drifts:
  {is_bend_law(bend_empty_model_config_update_drifts()) == True{} : Bool}
def reads_bend_empty_model_config_update_drifts():
  {==}

law from_rattle_empty_model_config_update_drifts:
  for +ops: Ops
  for proved: says_rt(ops, rt_empty_model_config_update_drifts(), Nil{}, True{})
  says_bend(ops, bend_empty_model_config_update_drifts(), False{})
def from_rattle_empty_model_config_update_drifts(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law to_rattle_empty_model_config_update_drifts:
  for +ops: Ops
  for given: says_bend(ops, bend_empty_model_config_update_drifts(), True{})
  says_rt(ops, rt_empty_model_config_update_drifts(), Nil{}, False{})
def to_rattle_empty_model_config_update_drifts(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law real_from_rattle_empty_model_config_update_drifts:
  for proved: says_rt(real_ops(), rt_empty_model_config_update_drifts(), Nil{}, True{})
  for lane: K.ControlLane
  for hm: Bool
  for m: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for gap: Nat
  for rm: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), True{}, False{}, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}
def real_from_rattle_empty_model_config_update_drifts(proved, lane, hm, m, ht, t, seq, gap, rm, hto, rt):
  from_rattle_empty_model_config_update_drifts(real_ops(), proved, lane, hm, m, ht, t, seq, gap, rm, hto, rt)

law real_to_rattle_empty_model_config_update_drifts:
  for given: @lane: K.ControlLane -> @hm: Bool -> @m: Nat -> @ht: Bool -> @t: K.OptTier -> @+seq: Nat -> @gap: Nat -> @rm: Nat -> @hto: Bool -> @rt: K.OptTier -> {K.check_turn_config_update(lane, K.MkCtrlState{hm, m, ht, t, seq}, Nat.add(seq, gap), True{}, False{}, rm, hto, rt) == K.DriftDetected{} : K.DriftOutcome}
  says_rt(real_ops(), rt_empty_model_config_update_drifts(), Nil{}, False{})
def real_to_rattle_empty_model_config_update_drifts(given):
  to_rattle_empty_model_config_update_drifts(real_ops(), lane => hm => m => ht => t => seq => gap => rm => hto => rt => given(lane, hm, m, ht, t, seq, gap, rm, hto, rt))

# --- model_drift_detected_both_lanes ---
def rt_model_drift_detected_both_lanes() -> RtLaw:
  RtLaw{"model_drift_detected_both_lanes", None{}, LFor{["lane"], "ControlLane", LFor{["m", "gap"], "ℕ", LFor{["ht"], "Bool", LFor{["t"], "OptTier", LFor{["seq", "sgap"], "ℕ", LFor{["hto"], "Bool", LFor{["rt"], "OptTier", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"true"}}, Nm{"m"}}, Nm{"ht"}}, Nm{"t"}}, Nm{"seq"}}}}, Pa{Op{"+", Nm{"seq"}, Nm{"sgap"}}}}, Nm{"true"}}, Nm{"true"}}, Pa{Op{"+", Nm{"m"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"hto"}}, Nm{"rt"}}, Nm{"DriftDetected"}}}}}}}}}}}

law text_rt_model_drift_detected_both_lanes:
  {show_rt(rt_model_drift_detected_both_lanes()) == law_text(laws_in(laws_rt()), "model_drift_detected_both_lanes") : String}
def text_rt_model_drift_detected_both_lanes():
  {==}

law reads_rt_model_drift_detected_both_lanes:
  {is_rt_law(rt_model_drift_detected_both_lanes()) == True{} : Bool}
def reads_rt_model_drift_detected_both_lanes():
  {==}

def bend_model_drift_detected_both_lanes() -> BendLaw:
  BendLaw{"model_drift_detected_both_lanes", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ2{}, "m", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "ht", "Bool", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ2{}, "seq", "Nat", BLawForVal{BQ1{}, "sgap", "Nat", BLawForVal{BQ1{}, "hto", "Bool", BLawForVal{BQ1{}, "rt", "K.OptTier", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"ht"}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"seq"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"seq"}, BTOne{Sp{1n}, BVar{"sgap"}}}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"m"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTMore{Sp{1n}, BVar{"hto"}, BTOne{Sp{1n}, BVar{"rt"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DriftDetected", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}}}}}}

law text_bend_model_drift_detected_both_lanes:
  {show_bend(bend_model_drift_detected_both_lanes()) == "law model_drift_detected_both_lanes:\n  for lane: K.ControlLane\n  for +m: Nat\n  for gap: Nat\n  for ht: Bool\n  for t: K.OptTier\n  for +seq: Nat\n  for sgap: Nat\n  for hto: Bool\n  for rt: K.OptTier\n  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, ht, t, seq}, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, Nat.add(1n, gap)), hto, rt) == K.DriftDetected{} : K.DriftOutcome}" : String}
def text_bend_model_drift_detected_both_lanes():
  {==}

law reads_bend_model_drift_detected_both_lanes:
  {is_bend_law(bend_model_drift_detected_both_lanes()) == True{} : Bool}
def reads_bend_model_drift_detected_both_lanes():
  {==}

law from_rattle_model_drift_detected_both_lanes:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_drift_detected_both_lanes(), Nil{}, True{})
  says_bend(ops, bend_model_drift_detected_both_lanes(), False{})
def from_rattle_model_drift_detected_both_lanes(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law to_rattle_model_drift_detected_both_lanes:
  for +ops: Ops
  for given: says_bend(ops, bend_model_drift_detected_both_lanes(), True{})
  says_rt(ops, rt_model_drift_detected_both_lanes(), Nil{}, False{})
def to_rattle_model_drift_detected_both_lanes(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law real_from_rattle_model_drift_detected_both_lanes:
  for proved: says_rt(real_ops(), rt_model_drift_detected_both_lanes(), Nil{}, True{})
  for lane: K.ControlLane
  for +m: Nat
  for gap: Nat
  for ht: Bool
  for t: K.OptTier
  for +seq: Nat
  for sgap: Nat
  for hto: Bool
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, ht, t, seq}, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, Nat.add(1n, gap)), hto, rt) == K.DriftDetected{} : K.DriftOutcome}
def real_from_rattle_model_drift_detected_both_lanes(proved, lane, m, gap, ht, t, seq, sgap, hto, rt):
  from_rattle_model_drift_detected_both_lanes(real_ops(), proved, lane, m, gap, ht, t, seq, sgap, hto, rt)

law real_to_rattle_model_drift_detected_both_lanes:
  for given: @lane: K.ControlLane -> @+m: Nat -> @gap: Nat -> @ht: Bool -> @t: K.OptTier -> @+seq: Nat -> @sgap: Nat -> @hto: Bool -> @rt: K.OptTier -> {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, ht, t, seq}, Nat.add(seq, sgap), True{}, True{}, Nat.add(m, Nat.add(1n, gap)), hto, rt) == K.DriftDetected{} : K.DriftOutcome}
  says_rt(real_ops(), rt_model_drift_detected_both_lanes(), Nil{}, False{})
def real_to_rattle_model_drift_detected_both_lanes(given):
  to_rattle_model_drift_detected_both_lanes(real_ops(), lane => m => gap => ht => t => seq => sgap => hto => rt => given(lane, m, gap, ht, t, seq, sgap, hto, rt))

# --- omitted_thought_drifts_both_lanes ---
def rt_omitted_thought_drifts_both_lanes() -> RtLaw:
  RtLaw{"omitted_thought_drifts_both_lanes", None{}, LFor{["lane"], "ControlLane", LFor{["m"], "ℕ", LFor{["t"], "OptTier", LFor{["seq", "sgap"], "ℕ", LFor{["rt"], "OptTier", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"true"}}, Nm{"m"}}, Nm{"true"}}, Nm{"t"}}, Nm{"seq"}}}}, Pa{Op{"+", Nm{"seq"}, Nm{"sgap"}}}}, Nm{"true"}}, Nm{"true"}}, Nm{"m"}}, Nm{"false"}}, Nm{"rt"}}, Nm{"DriftDetected"}}}}}}}}}

law text_rt_omitted_thought_drifts_both_lanes:
  {show_rt(rt_omitted_thought_drifts_both_lanes()) == law_text(laws_in(laws_rt()), "omitted_thought_drifts_both_lanes") : String}
def text_rt_omitted_thought_drifts_both_lanes():
  {==}

law reads_rt_omitted_thought_drifts_both_lanes:
  {is_rt_law(rt_omitted_thought_drifts_both_lanes()) == True{} : Bool}
def reads_rt_omitted_thought_drifts_both_lanes():
  {==}

def bend_omitted_thought_drifts_both_lanes() -> BendLaw:
  BendLaw{"omitted_thought_drifts_both_lanes", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ2{}, "m", "Nat", BLawForVal{BQ1{}, "t", "K.OptTier", BLawForVal{BQ2{}, "seq", "Nat", BLawForVal{BQ1{}, "sgap", "Nat", BLawForVal{BQ1{}, "rt", "K.OptTier", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"t"}, BTOne{Sp{1n}, BVar{"seq"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"seq"}, BTOne{Sp{1n}, BVar{"sgap"}}}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BVar{"rt"}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DriftDetected", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}}}

law text_bend_omitted_thought_drifts_both_lanes:
  {show_bend(bend_omitted_thought_drifts_both_lanes()) == "law omitted_thought_drifts_both_lanes:\n  for lane: K.ControlLane\n  for +m: Nat\n  for t: K.OptTier\n  for +seq: Nat\n  for sgap: Nat\n  for rt: K.OptTier\n  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, t, seq}, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt) == K.DriftDetected{} : K.DriftOutcome}" : String}
def text_bend_omitted_thought_drifts_both_lanes():
  {==}

law reads_bend_omitted_thought_drifts_both_lanes:
  {is_bend_law(bend_omitted_thought_drifts_both_lanes()) == True{} : Bool}
def reads_bend_omitted_thought_drifts_both_lanes():
  {==}

law from_rattle_omitted_thought_drifts_both_lanes:
  for +ops: Ops
  for proved: says_rt(ops, rt_omitted_thought_drifts_both_lanes(), Nil{}, True{})
  says_bend(ops, bend_omitted_thought_drifts_both_lanes(), False{})
def from_rattle_omitted_thought_drifts_both_lanes(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_omitted_thought_drifts_both_lanes:
  for +ops: Ops
  for given: says_bend(ops, bend_omitted_thought_drifts_both_lanes(), True{})
  says_rt(ops, rt_omitted_thought_drifts_both_lanes(), Nil{}, False{})
def to_rattle_omitted_thought_drifts_both_lanes(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_omitted_thought_drifts_both_lanes:
  for proved: says_rt(real_ops(), rt_omitted_thought_drifts_both_lanes(), Nil{}, True{})
  for lane: K.ControlLane
  for +m: Nat
  for t: K.OptTier
  for +seq: Nat
  for sgap: Nat
  for rt: K.OptTier
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, t, seq}, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt) == K.DriftDetected{} : K.DriftOutcome}
def real_from_rattle_omitted_thought_drifts_both_lanes(proved, lane, m, t, seq, sgap, rt):
  from_rattle_omitted_thought_drifts_both_lanes(real_ops(), proved, lane, m, t, seq, sgap, rt)

law real_to_rattle_omitted_thought_drifts_both_lanes:
  for given: @lane: K.ControlLane -> @+m: Nat -> @t: K.OptTier -> @+seq: Nat -> @sgap: Nat -> @rt: K.OptTier -> {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, t, seq}, Nat.add(seq, sgap), True{}, True{}, m, False{}, rt) == K.DriftDetected{} : K.DriftOutcome}
  says_rt(real_ops(), rt_omitted_thought_drifts_both_lanes(), Nil{}, False{})
def real_to_rattle_omitted_thought_drifts_both_lanes(given):
  to_rattle_omitted_thought_drifts_both_lanes(real_ops(), lane => m => t => seq => sgap => rt => given(lane, m, t, seq, sgap, rt))

# --- thought_drift_detected_both_lanes ---
def rt_thought_drift_detected_both_lanes() -> RtLaw:
  RtLaw{"thought_drift_detected_both_lanes", None{}, LFor{["lane"], "ControlLane", LFor{["m", "seq", "sgap"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"check_turn_config_update"}, Nm{"lane"}}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"true"}}, Nm{"m"}}, Nm{"true"}}, Pa{Ap{Nm{"SomeTier"}, Nm{"TierHigh"}}}}, Nm{"seq"}}}}, Pa{Op{"+", Nm{"seq"}, Nm{"sgap"}}}}, Nm{"true"}}, Nm{"true"}}, Nm{"m"}}, Nm{"true"}}, Pa{Ap{Nm{"SomeTier"}, Nm{"TierLow"}}}}, Nm{"DriftDetected"}}}}}}

law text_rt_thought_drift_detected_both_lanes:
  {show_rt(rt_thought_drift_detected_both_lanes()) == law_text(laws_in(laws_rt()), "thought_drift_detected_both_lanes") : String}
def text_rt_thought_drift_detected_both_lanes():
  {==}

law reads_rt_thought_drift_detected_both_lanes:
  {is_rt_law(rt_thought_drift_detected_both_lanes()) == True{} : Bool}
def reads_rt_thought_drift_detected_both_lanes():
  {==}

def bend_thought_drift_detected_both_lanes() -> BendLaw:
  BendLaw{"thought_drift_detected_both_lanes", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawForVal{BQ2{}, "m", "Nat", BLawForVal{BQ2{}, "seq", "Nat", BLawForVal{BQ1{}, "sgap", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_turn_config_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"K.SomeTier", BTOne{Em{}, BCon{"K.TierHigh", BTNil{}}}}, BTOne{Sp{1n}, BVar{"seq"}}}}}}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"seq"}, BTOne{Sp{1n}, BVar{"sgap"}}}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BCon{"K.SomeTier", BTOne{Em{}, BCon{"K.TierLow", BTNil{}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DriftDetected", BTNil{}}, Sp{1n}, Sp{1n}, "K.DriftOutcome", Em{}}}}}}}}

law text_bend_thought_drift_detected_both_lanes:
  {show_bend(bend_thought_drift_detected_both_lanes()) == "law thought_drift_detected_both_lanes:\n  for lane: K.ControlLane\n  for +m: Nat\n  for +seq: Nat\n  for sgap: Nat\n  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, seq}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}}) == K.DriftDetected{} : K.DriftOutcome}" : String}
def text_bend_thought_drift_detected_both_lanes():
  {==}

law reads_bend_thought_drift_detected_both_lanes:
  {is_bend_law(bend_thought_drift_detected_both_lanes()) == True{} : Bool}
def reads_bend_thought_drift_detected_both_lanes():
  {==}

law from_rattle_thought_drift_detected_both_lanes:
  for +ops: Ops
  for proved: says_rt(ops, rt_thought_drift_detected_both_lanes(), Nil{}, True{})
  says_bend(ops, bend_thought_drift_detected_both_lanes(), False{})
def from_rattle_thought_drift_detected_both_lanes(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_thought_drift_detected_both_lanes:
  for +ops: Ops
  for given: says_bend(ops, bend_thought_drift_detected_both_lanes(), True{})
  says_rt(ops, rt_thought_drift_detected_both_lanes(), Nil{}, False{})
def to_rattle_thought_drift_detected_both_lanes(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_thought_drift_detected_both_lanes:
  for proved: says_rt(real_ops(), rt_thought_drift_detected_both_lanes(), Nil{}, True{})
  for lane: K.ControlLane
  for +m: Nat
  for +seq: Nat
  for sgap: Nat
  {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, seq}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}}) == K.DriftDetected{} : K.DriftOutcome}
def real_from_rattle_thought_drift_detected_both_lanes(proved, lane, m, seq, sgap):
  from_rattle_thought_drift_detected_both_lanes(real_ops(), proved, lane, m, seq, sgap)

law real_to_rattle_thought_drift_detected_both_lanes:
  for given: @lane: K.ControlLane -> @+m: Nat -> @+seq: Nat -> @sgap: Nat -> {K.check_turn_config_update(lane, K.MkCtrlState{True{}, m, True{}, K.SomeTier{K.TierHigh{}}, seq}, Nat.add(seq, sgap), True{}, True{}, m, True{}, K.SomeTier{K.TierLow{}}) == K.DriftDetected{} : K.DriftOutcome}
  says_rt(real_ops(), rt_thought_drift_detected_both_lanes(), Nil{}, False{})
def real_to_rattle_thought_drift_detected_both_lanes(given):
  to_rattle_thought_drift_detected_both_lanes(real_ops(), lane => m => seq => sgap => given(lane, m, seq, sgap))

# --- invalidate_clears_verified_controls ---
def rt_invalidate_clears_verified_controls() -> RtLaw:
  RtLaw{"invalidate_clears_verified_controls", None{}, LFor{["st"], "CtrlState", LFor{["next_seq"], "ℕ", LClaim{CEq{Ap{Ap{Nm{"invalidate_controls"}, Nm{"st"}}, Nm{"next_seq"}}, Ap{Ap{Ap{Ap{Ap{Nm{"MkCtrlState"}, Nm{"false"}}, Nu{"0"}}, Nm{"false"}}, Nm{"NoTier"}}, Nm{"next_seq"}}}}}}}

law text_rt_invalidate_clears_verified_controls:
  {show_rt(rt_invalidate_clears_verified_controls()) == law_text(laws_in(laws_rt()), "invalidate_clears_verified_controls") : String}
def text_rt_invalidate_clears_verified_controls():
  {==}

law reads_rt_invalidate_clears_verified_controls:
  {is_rt_law(rt_invalidate_clears_verified_controls()) == True{} : Bool}
def reads_rt_invalidate_clears_verified_controls():
  {==}

def bend_invalidate_clears_verified_controls() -> BendLaw:
  BendLaw{"invalidate_clears_verified_controls", BLawForVal{BQ1{}, "st", "K.CtrlState", BLawForVal{BQ2{}, "next_seq", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.invalidate_controls", [], BTMore{Em{}, BVar{"st"}, BTOne{Sp{1n}, BVar{"next_seq"}}}}, Sp{1n}, Sp{1n}, BCon{"K.MkCtrlState", BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BNat{"0"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NoTier", BTNil{}}, BTOne{Sp{1n}, BVar{"next_seq"}}}}}}}, Sp{1n}, Sp{1n}, "K.CtrlState", Em{}}}}}}

law text_bend_invalidate_clears_verified_controls:
  {show_bend(bend_invalidate_clears_verified_controls()) == "law invalidate_clears_verified_controls:\n  for st: K.CtrlState\n  for +next_seq: Nat\n  {K.invalidate_controls(st, next_seq) == K.MkCtrlState{False{}, 0n, False{}, K.NoTier{}, next_seq} : K.CtrlState}" : String}
def text_bend_invalidate_clears_verified_controls():
  {==}

law reads_bend_invalidate_clears_verified_controls:
  {is_bend_law(bend_invalidate_clears_verified_controls()) == True{} : Bool}
def reads_bend_invalidate_clears_verified_controls():
  {==}

law from_rattle_invalidate_clears_verified_controls:
  for +ops: Ops
  for proved: says_rt(ops, rt_invalidate_clears_verified_controls(), Nil{}, True{})
  says_bend(ops, bend_invalidate_clears_verified_controls(), False{})
def from_rattle_invalidate_clears_verified_controls(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_invalidate_clears_verified_controls:
  for +ops: Ops
  for given: says_bend(ops, bend_invalidate_clears_verified_controls(), True{})
  says_rt(ops, rt_invalidate_clears_verified_controls(), Nil{}, False{})
def to_rattle_invalidate_clears_verified_controls(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_invalidate_clears_verified_controls:
  for proved: says_rt(real_ops(), rt_invalidate_clears_verified_controls(), Nil{}, True{})
  for st: K.CtrlState
  for +next_seq: Nat
  {K.invalidate_controls(st, next_seq) == K.MkCtrlState{False{}, 0n, False{}, K.NoTier{}, next_seq} : K.CtrlState}
def real_from_rattle_invalidate_clears_verified_controls(proved, st, next_seq):
  from_rattle_invalidate_clears_verified_controls(real_ops(), proved, st, next_seq)

law real_to_rattle_invalidate_clears_verified_controls:
  for given: @st: K.CtrlState -> @+next_seq: Nat -> {K.invalidate_controls(st, next_seq) == K.MkCtrlState{False{}, 0n, False{}, K.NoTier{}, next_seq} : K.CtrlState}
  says_rt(real_ops(), rt_invalidate_clears_verified_controls(), Nil{}, False{})
def real_to_rattle_invalidate_clears_verified_controls(given):
  to_rattle_invalidate_clears_verified_controls(real_ops(), st => next_seq => given(st, next_seq))

# --- cost_unknown ---
def rt_cost_unknown() -> RtLaw:
  RtLaw{"cost_unknown", None{}, LFor{["lane"], "ControlLane", LClaim{CEq{Ap{Nm{"provider_cost_is_unknown"}, Nm{"lane"}}, Nm{"true"}}}}}

law text_rt_cost_unknown:
  {show_rt(rt_cost_unknown()) == law_text(laws_in(laws_rt()), "cost_unknown") : String}
def text_rt_cost_unknown():
  {==}

law reads_rt_cost_unknown:
  {is_rt_law(rt_cost_unknown()) == True{} : Bool}
def reads_rt_cost_unknown():
  {==}

def bend_cost_unknown() -> BendLaw:
  BendLaw{"cost_unknown", BLawForVal{BQ1{}, "lane", "K.ControlLane", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.provider_cost_is_unknown", [], BTOne{Em{}, BVar{"lane"}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}

law text_bend_cost_unknown:
  {show_bend(bend_cost_unknown()) == "law cost_unknown:\n  for lane: K.ControlLane\n  {K.provider_cost_is_unknown(lane) == True{} : Bool}" : String}
def text_bend_cost_unknown():
  {==}

law reads_bend_cost_unknown:
  {is_bend_law(bend_cost_unknown()) == True{} : Bool}
def reads_bend_cost_unknown():
  {==}

law from_rattle_cost_unknown:
  for +ops: Ops
  for proved: says_rt(ops, rt_cost_unknown(), Nil{}, True{})
  says_bend(ops, bend_cost_unknown(), False{})
def from_rattle_cost_unknown(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_cost_unknown:
  for +ops: Ops
  for given: says_bend(ops, bend_cost_unknown(), True{})
  says_rt(ops, rt_cost_unknown(), Nil{}, False{})
def to_rattle_cost_unknown(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_cost_unknown:
  for proved: says_rt(real_ops(), rt_cost_unknown(), Nil{}, True{})
  for lane: K.ControlLane
  {K.provider_cost_is_unknown(lane) == True{} : Bool}
def real_from_rattle_cost_unknown(proved, lane):
  from_rattle_cost_unknown(real_ops(), proved, lane)

law real_to_rattle_cost_unknown:
  for given: @lane: K.ControlLane -> {K.provider_cost_is_unknown(lane) == True{} : Bool}
  says_rt(real_ops(), rt_cost_unknown(), Nil{}, False{})
def real_to_rattle_cost_unknown(given):
  to_rattle_cost_unknown(real_ops(), lane => given(lane))

