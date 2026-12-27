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
  T_SessPhase{}
  T_TurnTransitionResult{}
  T_TurnTransitionEvent{}
  T_ContDecision{}
  T_PendingMix{}
  T_ToolResAction{}
  T_CallEvent{}
  T_CallState{}
  T_BranchEntryKind{}
  T_BranchList{}
  T_BindLookup{}
  T_CleanupDecision{}
  T_BridgeStopDecision{}
  T_BridgeState{}
  T_HostReg{}
  T_OwnerLookup{}
  T_HostEvent{}
  T_HostHistory{}
  T_ClaimDecision{}
  T_ShutdownAction{}
  T_BindingTarget{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_SessPhase{}: K.SessPhase
    case T_TurnTransitionResult{}: K.TurnTransitionResult
    case T_TurnTransitionEvent{}: K.TurnTransitionEvent
    case T_ContDecision{}: K.ContDecision
    case T_PendingMix{}: K.PendingMix
    case T_ToolResAction{}: K.ToolResAction
    case T_CallEvent{}: K.CallEvent
    case T_CallState{}: K.CallState
    case T_BranchEntryKind{}: K.BranchEntryKind
    case T_BranchList{}: K.BranchList
    case T_BindLookup{}: K.BindLookup
    case T_CleanupDecision{}: K.CleanupDecision
    case T_BridgeStopDecision{}: K.BridgeStopDecision
    case T_BridgeState{}: K.BridgeState
    case T_HostReg{}: K.HostReg
    case T_OwnerLookup{}: K.OwnerLookup
    case T_HostEvent{}: K.HostEvent
    case T_HostHistory{}: K.HostHistory
    case T_ClaimDecision{}: K.ClaimDecision
    case T_ShutdownAction{}: K.ShutdownAction
    case T_BindingTarget{}: K.BindingTarget

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_SessPhase{}: K.SessPhase
    case T_TurnTransitionResult{}: K.TurnTransitionResult
    case T_TurnTransitionEvent{}: K.TurnTransitionEvent
    case T_ContDecision{}: K.ContDecision
    case T_PendingMix{}: K.PendingMix
    case T_ToolResAction{}: K.ToolResAction
    case T_CallEvent{}: K.CallEvent
    case T_CallState{}: K.CallState
    case T_BranchEntryKind{}: K.BranchEntryKind
    case T_BranchList{}: K.BranchList
    case T_BindLookup{}: K.BindLookup
    case T_CleanupDecision{}: K.CleanupDecision
    case T_BridgeStopDecision{}: K.BridgeStopDecision
    case T_BridgeState{}: K.BridgeState
    case T_HostReg{}: K.HostReg
    case T_OwnerLookup{}: K.OwnerLookup
    case T_HostEvent{}: K.HostEvent
    case T_HostHistory{}: K.HostHistory
    case T_ClaimDecision{}: K.ClaimDecision
    case T_ShutdownAction{}: K.ShutdownAction
    case T_BindingTarget{}: K.BindingTarget

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_SessPhase{}: "SessPhase"
    case T_TurnTransitionResult{}: "TurnTransitionResult"
    case T_TurnTransitionEvent{}: "TurnTransitionEvent"
    case T_ContDecision{}: "ContDecision"
    case T_PendingMix{}: "PendingMix"
    case T_ToolResAction{}: "ToolResAction"
    case T_CallEvent{}: "CallEvent"
    case T_CallState{}: "CallState"
    case T_BranchEntryKind{}: "BranchEntryKind"
    case T_BranchList{}: "BranchList"
    case T_BindLookup{}: "BindLookup"
    case T_CleanupDecision{}: "CleanupDecision"
    case T_BridgeStopDecision{}: "BridgeStopDecision"
    case T_BridgeState{}: "BridgeState"
    case T_HostReg{}: "HostReg"
    case T_OwnerLookup{}: "OwnerLookup"
    case T_HostEvent{}: "HostEvent"
    case T_HostHistory{}: "HostHistory"
    case T_ClaimDecision{}: "ClaimDecision"
    case T_ShutdownAction{}: "ShutdownAction"
    case T_BindingTarget{}: "BindingTarget"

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

def size_BranchList(x: K.BranchList) -> Nat:
  match x:
    case K.BranchNil{}: 1n
    case K.BranchCons{f0, f1}: Nat.add(1n, size_BranchList(f1))

def size_HostReg(x: K.HostReg) -> Nat:
  match x:
    case K.RegNil{}: 1n
    case K.RegCons{f0, f1, f2}: Nat.add(1n, size_HostReg(f2))

def size_HostHistory(x: K.HostHistory) -> Nat:
  match x:
    case K.HistNil{}: 1n
    case K.HistCons{f0, f1}: Nat.add(1n, size_HostHistory(f1))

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

def c_PhaseIdle(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseIdle{}}
    case _: Bad{}

def c_PhaseStarting(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseStarting{}}
    case _: Bad{}

def c_PhaseActive(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseActive{}}
    case _: Bad{}

def c_PhaseParked(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseParked{}}
    case _: Bad{}

def c_PhaseDetaching(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseDetaching{}}
    case _: Bad{}

def c_PhaseDetachedReady(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseDetachedReady{}}
    case _: Bad{}

def c_PhaseClosed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SessPhase{}, K.PhaseClosed{}}
    case _: Bad{}

def c_MkTurnTransition(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{T_SessPhase{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{T_TurnTransitionResult{}, K.MkTurnTransition{a0, a1, a2}}
    case _: Bad{}

def c_TurnBeginDispatch(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TurnTransitionEvent{}, K.TurnBeginDispatch{}}
    case _: Bad{}

def c_TurnResumeParked(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TurnTransitionEvent{}, K.TurnResumeParked{}}
    case _: Bad{}

def c_TurnEndOrCancel(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TurnTransitionEvent{}, K.TurnEndOrCancel{}}
    case _: Bad{}

def c_ContResume(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ContDecision{}, K.ContResume{}}
    case _: Bad{}

def c_ContDeltaIdle(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ContDecision{}, K.ContDeltaIdle{}}
    case _: Bad{}

def c_ContFreshSpawn(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ContDecision{}, K.ContFreshSpawn{}}
    case _: Bad{}

def c_ContBusyError(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ContDecision{}, K.ContBusyError{}}
    case _: Bad{}

def c_MixNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PendingMix{}, K.MixNone{}}
    case _: Bad{}

def c_MixAllParked(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PendingMix{}, K.MixAllParked{}}
    case _: Bad{}

def c_MixAllDetached(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PendingMix{}, K.MixAllDetached{}}
    case _: Bad{}

def c_MixPartial(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PendingMix{}, K.MixPartial{}}
    case _: Bad{}

def c_ResNoOp(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolResAction{}, K.ResNoOp{}}
    case _: Bad{}

def c_ResReplyParked(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolResAction{}, K.ResReplyParked{}}
    case _: Bad{}

def c_ResDetachFirst(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolResAction{}, K.ResDetachFirst{}}
    case _: Bad{}

def c_ResReplyDetached(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolResAction{}, K.ResReplyDetached{}}
    case _: Bad{}

def c_EvClaim(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvClaim{}}
    case _: Bad{}

def c_EvPark(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvPark{}}
    case _: Bad{}

def c_EvBeginDetach(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvBeginDetach{}}
    case _: Bad{}

def c_EvAbort(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvAbort{}}
    case _: Bad{}

def c_EvFinishDetach(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvFinishDetach{}}
    case _: Bad{}

def c_EvComplete(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvComplete{}}
    case _: Bad{}

def c_EvReset(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallEvent{}, K.EvReset{}}
    case _: Bad{}

def c_CallQueued(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallState{}, K.CallQueued{}}
    case _: Bad{}

def c_CallActive(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallState{}, K.CallActive{}}
    case _: Bad{}

def c_CallParked(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallState{}, K.CallParked{}}
    case _: Bad{}

def c_CallDetaching(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Nil{}}: Ok{T_CallState{}, K.CallDetaching{a0}}
    case _: Bad{}

def c_CallDetached(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallState{}, K.CallDetached{}}
    case _: Bad{}

def c_CallAborted(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallState{}, K.CallAborted{}}
    case _: Bad{}

def c_BrNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BranchEntryKind{}, K.BrNone{}}
    case _: Bad{}

def c_BrBindingValid(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BranchEntryKind{}, K.BrBindingValid{}}
    case _: Bad{}

def c_BrBindingCorrupt(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BranchEntryKind{}, K.BrBindingCorrupt{}}
    case _: Bad{}

def c_BrCompaction(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BranchEntryKind{}, K.BrCompaction{}}
    case _: Bad{}

def c_BranchNil(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BranchList{}, K.BranchNil{}}
    case _: Bad{}

def c_BranchCons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BranchEntryKind{}, +a0}, Con{Ok{T_BranchList{}, +a1}, Nil{}}}: Ok{T_BranchList{}, K.BranchCons{a0, a1}}
    case _: Bad{}

def c_BindNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BindLookup{}, K.BindNone{}}
    case _: Bad{}

def c_BindFound(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BindLookup{}, K.BindFound{}}
    case _: Bad{}

def c_RemoveNow(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CleanupDecision{}, K.RemoveNow{}}
    case _: Bad{}

def c_PreserveLiveOwner(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CleanupDecision{}, K.PreserveLiveOwner{}}
    case _: Bad{}

def c_PreserveGenMismatch(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CleanupDecision{}, K.PreserveGenMismatch{}}
    case _: Bad{}

def c_PreserveInUse(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CleanupDecision{}, K.PreserveInUse{}}
    case _: Bad{}

def c_KeepBridge(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BridgeStopDecision{}, K.KeepBridge{}}
    case _: Bad{}

def c_StopBridge(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BridgeStopDecision{}, K.StopBridge{}}
    case _: Bad{}

def c_MkBridgeState(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{T_BridgeState{}, K.MkBridgeState{a0, a1, a2}}
    case _: Bad{}

def c_RegNil(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HostReg{}, K.RegNil{}}
    case _: Bad{}

def c_RegCons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{T_HostReg{}, +a2}, Nil{}}}}: Ok{T_HostReg{}, K.RegCons{a0, a1, a2}}
    case _: Bad{}

def c_OwnerNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_OwnerLookup{}, K.OwnerNone{}}
    case _: Bad{}

def c_OwnerSome(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{T_OwnerLookup{}, K.OwnerSome{a0}}
    case _: Bad{}

def c_HostRegister(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_HostEvent{}, K.HostRegister{a0, a1}}
    case _: Bad{}

def c_HostClaim(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_HostEvent{}, K.HostClaim{a0, a1}}
    case _: Bad{}

def c_HostShutdown(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{T_HostEvent{}, K.HostShutdown{a0}}
    case _: Bad{}

def c_HistNil(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HostHistory{}, K.HistNil{}}
    case _: Bad{}

def c_HistCons(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostEvent{}, +a0}, Con{Ok{T_HostHistory{}, +a1}, Nil{}}}: Ok{T_HostHistory{}, K.HistCons{a0, a1}}
    case _: Bad{}

def c_ClaimAllow(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ClaimDecision{}, K.ClaimAllow{}}
    case _: Bad{}

def c_ClaimDeny(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ClaimDecision{}, K.ClaimDeny{}}
    case _: Bad{}

def c_KeepSession(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ShutdownAction{}, K.KeepSession{}}
    case _: Bad{}

def c_CloseSession(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ShutdownAction{}, K.CloseSession{}}
    case _: Bad{}

def c_BindDrop(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BindingTarget{}, K.BindDrop{}}
    case _: Bad{}

def c_BindToOwner(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Nil{}}: Ok{T_BindingTarget{}, K.BindToOwner{a0}}
    case _: Bad{}

def s_b2r_size_BranchList(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BranchList{}, +a0}, Nil{}}: Ok{Num{}, size_BranchList(a0)}
    case _: Bad{}

def s_b2r_size_HostReg(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Nil{}}: Ok{Num{}, size_HostReg(a0)}
    case _: Bad{}

def s_b2r_size_HostHistory(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostHistory{}, +a0}, Nil{}}: Ok{Num{}, size_HostHistory(a0)}
    case _: Bad{}

def f_can_dispatch_prompt(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SessPhase{}, +a0}, Nil{}}: Ok{Boo{}, K.can_dispatch_prompt(a0)}
    case _: Bad{}

def f_turn_transition_allowed(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TurnTransitionResult{}, +a0}, Nil{}}: Ok{Boo{}, K.turn_transition_allowed(a0)}
    case _: Bad{}

def f_turn_transition_active(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TurnTransitionResult{}, +a0}, Nil{}}: Ok{Boo{}, K.turn_transition_active(a0)}
    case _: Bad{}

def f_step_turn_ev(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TurnTransitionEvent{}, +a0}, Con{Ok{T_SessPhase{}, +a1}, Nil{}}}: Ok{T_TurnTransitionResult{}, K.step_turn_ev(a0, a1)}
    case _: Bad{}

def f_step_turn_phase(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SessPhase{}, +a0}, Con{Ok{T_TurnTransitionEvent{}, +a1}, Nil{}}}: Ok{T_TurnTransitionResult{}, K.step_turn_phase(a0, a1)}
    case _: Bad{}

def f_decide_continuity(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SessPhase{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_ContDecision{}, K.decide_continuity(a0, a1, a2, a3)}
    case _: Bad{}

def f_decide_tool_resolution(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PendingMix{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_ToolResAction{}, K.decide_tool_resolution(a0, a1, a2, a3)}
    case _: Bad{}

def f_step_call_ev(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CallEvent{}, +a0}, Con{Ok{T_CallState{}, +a1}, Nil{}}}: Ok{T_CallState{}, K.step_call_ev(a0, a1)}
    case _: Bad{}

def f_step_call_state(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CallState{}, +a0}, Con{Ok{T_CallEvent{}, +a1}, Nil{}}}: Ok{T_CallState{}, K.step_call_state(a0, a1)}
    case _: Bad{}

def f_call_is_detached_visible(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_CallState{}, +a0}, Nil{}}: Ok{Boo{}, K.call_is_detached_visible(a0)}
    case _: Bad{}

def f_scan_newest_binding(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BranchList{}, +a0}, Nil{}}: Ok{T_BindLookup{}, K.scan_newest_binding(a0)}
    case _: Bad{}

def f_is_evictable(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SessPhase{}, +a0}, Con{Ok{Boo{}, +a1}, Nil{}}}: Ok{Boo{}, K.is_evictable(a0, a1)}
    case _: Bad{}

def f_decide_workspace_remove(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_CleanupDecision{}, K.decide_workspace_remove(a0, a1, a2, a3)}
    case _: Bad{}

def f_decide_workspace_prune(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_CleanupDecision{}, K.decide_workspace_prune(a0, a1, a2, a3)}
    case _: Bad{}

def f_bridge_stop_check(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{T_BridgeStopDecision{}, K.bridge_stop_check(a0, a1, a2)}
    case _: Bad{}

def f_decide_bridge_stop_if_idle(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BridgeState{}, +a0}, Nil{}}: Ok{T_BridgeStopDecision{}, K.decide_bridge_stop_if_idle(a0)}
    case _: Bad{}

def f_lookup_session_owner(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_OwnerLookup{}, K.lookup_session_owner(a0, a1)}
    case _: Bad{}

def f_remove_owner_step(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{T_HostReg{}, +a3}, Nil{}}}}}: Ok{T_HostReg{}, K.remove_owner_step(a0, a1, a2, a3)}
    case _: Bad{}

def f_remove_owner_sessions(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_HostReg{}, K.remove_owner_sessions(a0, a1)}
    case _: Bad{}

def f_register_with_lookup(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OwnerLookup{}, +a0}, Con{Ok{T_HostReg{}, +a1}, Con{Ok{Num{}, +a2}, Con{Ok{Num{}, +a3}, Nil{}}}}}: Ok{T_HostReg{}, K.register_with_lookup(a0, a1, a2, a3)}
    case _: Bad{}

def f_register_if_unowned(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_HostReg{}, K.register_if_unowned(a0, a1, a2)}
    case _: Bad{}

def f_step_host_event(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{T_HostEvent{}, +a1}, Nil{}}}: Ok{T_HostReg{}, K.step_host_event(a0, a1)}
    case _: Bad{}

def f_replay_host_history_on(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostHistory{}, +a0}, Con{Ok{T_HostReg{}, +a1}, Nil{}}}: Ok{T_HostReg{}, K.replay_host_history_on(a0, a1)}
    case _: Bad{}

def f_replay_host_history(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostHistory{}, +a0}, Nil{}}: Ok{T_HostReg{}, K.replay_host_history(a0)}
    case _: Bad{}

def f_allows_claim_for_lookup(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OwnerLookup{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_ClaimDecision{}, K.allows_claim_for_lookup(a0, a1)}
    case _: Bad{}

def f_host_allows_claim(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ClaimDecision{}, K.host_allows_claim(a0, a1, a2)}
    case _: Bad{}

def f_closes_for_lookup(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OwnerLookup{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_ShutdownAction{}, K.closes_for_lookup(a0, a1)}
    case _: Bad{}

def f_host_session_closes_on_shutdown(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_ShutdownAction{}, K.host_session_closes_on_shutdown(a0, a1, a2)}
    case _: Bad{}

def f_binding_target_for_unowned(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{T_BindingTarget{}, K.binding_target_for_unowned(a0, a1)}
    case _: Bad{}

def f_binding_target_for_lookup(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OwnerLookup{}, +a0}, Con{Ok{T_HostReg{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_BindingTarget{}, K.binding_target_for_lookup(a0, a1, a2)}
    case _: Bad{}

def f_decide_host_binding_target(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostReg{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_BindingTarget{}, K.decide_host_binding_target(a0, a1, a2)}
    case _: Bad{}

def f_host_event_is_shutdown_of(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostEvent{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, K.host_event_is_shutdown_of(a0, a1)}
    case _: Bad{}

def f_host_history_avoids_shutdown(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_HostHistory{}, +a0}, Con{Ok{Num{}, +a1}, Nil{}}}: Ok{Boo{}, K.host_history_avoids_shutdown(a0, a1)}
    case _: Bad{}

def f_is_delta_decision(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ContDecision{}, +a0}, Nil{}}: Ok{Boo{}, L.is_delta_decision(a0)}
    case _: Bad{}

def f_is_idle_phase(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_SessPhase{}, +a0}, Nil{}}: Ok{Boo{}, L.is_idle_phase(a0)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_SessPhase{}, x}, Con{Ok{T_SessPhase{}, y}, Nil{}}}}: Ok{T_SessPhase{}, Bool.pick(K.SessPhase, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_TurnTransitionResult{}, x}, Con{Ok{T_TurnTransitionResult{}, y}, Nil{}}}}: Ok{T_TurnTransitionResult{}, Bool.pick(K.TurnTransitionResult, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_TurnTransitionEvent{}, x}, Con{Ok{T_TurnTransitionEvent{}, y}, Nil{}}}}: Ok{T_TurnTransitionEvent{}, Bool.pick(K.TurnTransitionEvent, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ContDecision{}, x}, Con{Ok{T_ContDecision{}, y}, Nil{}}}}: Ok{T_ContDecision{}, Bool.pick(K.ContDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PendingMix{}, x}, Con{Ok{T_PendingMix{}, y}, Nil{}}}}: Ok{T_PendingMix{}, Bool.pick(K.PendingMix, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ToolResAction{}, x}, Con{Ok{T_ToolResAction{}, y}, Nil{}}}}: Ok{T_ToolResAction{}, Bool.pick(K.ToolResAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CallEvent{}, x}, Con{Ok{T_CallEvent{}, y}, Nil{}}}}: Ok{T_CallEvent{}, Bool.pick(K.CallEvent, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CallState{}, x}, Con{Ok{T_CallState{}, y}, Nil{}}}}: Ok{T_CallState{}, Bool.pick(K.CallState, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BranchEntryKind{}, x}, Con{Ok{T_BranchEntryKind{}, y}, Nil{}}}}: Ok{T_BranchEntryKind{}, Bool.pick(K.BranchEntryKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BranchList{}, x}, Con{Ok{T_BranchList{}, y}, Nil{}}}}: Ok{T_BranchList{}, Bool.pick(K.BranchList, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BindLookup{}, x}, Con{Ok{T_BindLookup{}, y}, Nil{}}}}: Ok{T_BindLookup{}, Bool.pick(K.BindLookup, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CleanupDecision{}, x}, Con{Ok{T_CleanupDecision{}, y}, Nil{}}}}: Ok{T_CleanupDecision{}, Bool.pick(K.CleanupDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BridgeStopDecision{}, x}, Con{Ok{T_BridgeStopDecision{}, y}, Nil{}}}}: Ok{T_BridgeStopDecision{}, Bool.pick(K.BridgeStopDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BridgeState{}, x}, Con{Ok{T_BridgeState{}, y}, Nil{}}}}: Ok{T_BridgeState{}, Bool.pick(K.BridgeState, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HostReg{}, x}, Con{Ok{T_HostReg{}, y}, Nil{}}}}: Ok{T_HostReg{}, Bool.pick(K.HostReg, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_OwnerLookup{}, x}, Con{Ok{T_OwnerLookup{}, y}, Nil{}}}}: Ok{T_OwnerLookup{}, Bool.pick(K.OwnerLookup, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HostEvent{}, x}, Con{Ok{T_HostEvent{}, y}, Nil{}}}}: Ok{T_HostEvent{}, Bool.pick(K.HostEvent, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HostHistory{}, x}, Con{Ok{T_HostHistory{}, y}, Nil{}}}}: Ok{T_HostHistory{}, Bool.pick(K.HostHistory, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ClaimDecision{}, x}, Con{Ok{T_ClaimDecision{}, y}, Nil{}}}}: Ok{T_ClaimDecision{}, Bool.pick(K.ClaimDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ShutdownAction{}, x}, Con{Ok{T_ShutdownAction{}, y}, Nil{}}}}: Ok{T_ShutdownAction{}, Bool.pick(K.ShutdownAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BindingTarget{}, x}, Con{Ok{T_BindingTarget{}, y}, Nil{}}}}: Ok{T_BindingTarget{}, Bool.pick(K.BindingTarget, c, x, y)}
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

def name_t_go_9(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "rop"), _ => c_BindDrop(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "ound"), _ => c_BindFound(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_BindNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => lazy_val(String.eq(r, "oOwner"), _ => c_BindToOwner(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_8(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_9(xs, c, r)

def name_t_go_7(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_8(xs, r), _ => Bad{})

def name_t_n_6(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_7(xs, c, r)

def name_t_go_5(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_6(xs, r), _ => Bad{})

def name_t_n_4(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_5(xs, c, r)

def name_t_n_12(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "indingValid"), _ => c_BrBindingValid(xs), _ => lazy_val(String.eq(s, "indingCorrupt"), _ => c_BrBindingCorrupt(xs), _ => Bad{}))

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "nchNil"), _ => c_BranchNil(xs), _ => lazy_val(String.eq(s, "nchCons"), _ => c_BranchCons(xs), _ => Bad{}))

def name_t_go_11(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => name_t_n_12(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "ompaction"), _ => c_BrCompaction(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 97), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_BrNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_13(xs, r), _ => Bad{})))

def name_t_n_10(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_11(xs, c, r)

def name_t_go_3(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_4(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_10(xs, r), _ => Bad{}))

def name_t_n_2(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_3(xs, c, r)

def name_t_n_22(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ctive"), _ => c_CallActive(xs), _ => lazy_val(String.eq(s, "borted"), _ => c_CallAborted(xs), _ => Bad{}))

def name_t_n_23(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "etaching"), _ => c_CallDetaching(xs), _ => lazy_val(String.eq(s, "etached"), _ => c_CallDetached(xs), _ => Bad{}))

def name_t_go_21(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_lt(c, 68), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_22(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 68), _ => name_t_n_23(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 81), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "arked"), _ => c_CallParked(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 81), _ => lazy_val(String.eq(r, "ueued"), _ => c_CallQueued(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_20(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_21(xs, c, r)

def name_t_go_19(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 108), _ => name_t_n_20(xs, r), _ => Bad{})

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_go_17(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 108), _ => name_t_n_18(xs, r), _ => Bad{})

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_17(xs, c, r)

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "aimAllow"), _ => c_ClaimAllow(xs), _ => lazy_val(String.eq(s, "aimDeny"), _ => c_ClaimDeny(xs), _ => lazy_val(String.eq(s, "oseSession"), _ => c_CloseSession(xs), _ => Bad{})))

def name_t_go_30(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_lt(c, 68), _ => lazy_val(U32.is_eq(c, 66), _ => lazy_val(String.eq(r, "usyError"), _ => c_ContBusyError(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "eltaIdle"), _ => c_ContDeltaIdle(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "reshSpawn"), _ => c_ContFreshSpawn(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => lazy_val(String.eq(r, "esume"), _ => c_ContResume(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_29(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_30(xs, c, r)

def name_t_go_28(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_29(xs, r), _ => Bad{})

def name_t_n_27(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_28(xs, c, r)

def name_t_go_26(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_27(xs, r), _ => Bad{})

def name_t_n_25(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_26(xs, c, r)

def name_t_go_15(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_16(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_24(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => name_t_n_25(xs, r), _ => Bad{})))

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_15(xs, c, r)

def name_t_n_35(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "laim"), _ => c_EvClaim(xs), _ => lazy_val(String.eq(s, "omplete"), _ => c_EvComplete(xs), _ => Bad{}))

def name_t_go_34(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_lt(c, 66), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "bort"), _ => c_EvAbort(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => lazy_val(String.eq(r, "eginDetach"), _ => c_EvBeginDetach(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => name_t_n_35(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "inishDetach"), _ => c_EvFinishDetach(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "ark"), _ => c_EvPark(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => lazy_val(String.eq(r, "eset"), _ => c_EvReset(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_33(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_34(xs, c, r)

def name_t_go_32(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 118), _ => name_t_n_33(xs, r), _ => Bad{})

def name_t_n_31(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_32(xs, c, r)

def name_t_n_38(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "stNil"), _ => c_HistNil(xs), _ => lazy_val(String.eq(s, "stCons"), _ => c_HistCons(xs), _ => Bad{}))

def name_t_n_39(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "stRegister"), _ => c_HostRegister(xs), _ => lazy_val(String.eq(s, "stClaim"), _ => c_HostClaim(xs), _ => lazy_val(String.eq(s, "stShutdown"), _ => c_HostShutdown(xs), _ => Bad{})))

def name_t_go_37(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_38(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => name_t_n_39(xs, r), _ => Bad{}))

def name_t_n_36(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_37(xs, c, r)

def name_t_n_40(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eepBridge"), _ => c_KeepBridge(xs), _ => lazy_val(String.eq(s, "eepSession"), _ => c_KeepSession(xs), _ => Bad{}))

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "llParked"), _ => c_MixAllParked(xs), _ => lazy_val(String.eq(s, "llDetached"), _ => c_MixAllDetached(xs), _ => Bad{}))

def name_t_go_46(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_47(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_MixNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "artial"), _ => c_MixPartial(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_45(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_46(xs, c, r)

def name_t_go_44(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 120), _ => name_t_n_45(xs, r), _ => Bad{})

def name_t_n_43(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_44(xs, c, r)

def name_t_n_48(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "TurnTransition"), _ => c_MkTurnTransition(xs), _ => lazy_val(String.eq(s, "BridgeState"), _ => c_MkBridgeState(xs), _ => Bad{}))

def name_t_go_42(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 107), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_43(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 107), _ => name_t_n_48(xs, r), _ => Bad{}))

def name_t_n_41(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_42(xs, c, r)

def name_t_n_49(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "wnerNone"), _ => c_OwnerNone(xs), _ => lazy_val(String.eq(s, "wnerSome"), _ => c_OwnerSome(xs), _ => Bad{}))

def name_t_n_60(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "etaching"), _ => c_PhaseDetaching(xs), _ => lazy_val(String.eq(s, "etachedReady"), _ => c_PhaseDetachedReady(xs), _ => Bad{}))

def name_t_go_59(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 73), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "ctive"), _ => c_PhaseActive(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 68), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "losed"), _ => c_PhaseClosed(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 68), _ => name_t_n_60(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "dle"), _ => c_PhaseIdle(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "arked"), _ => c_PhaseParked(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "tarting"), _ => c_PhaseStarting(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_58(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_59(xs, c, r)

def name_t_go_57(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_58(xs, r), _ => Bad{})

def name_t_n_56(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_57(xs, c, r)

def name_t_go_55(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 115), _ => name_t_n_56(xs, r), _ => Bad{})

def name_t_n_54(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_55(xs, c, r)

def name_t_go_53(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_54(xs, r), _ => Bad{})

def name_t_n_52(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_53(xs, c, r)

def name_t_n_61(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eserveLiveOwner"), _ => c_PreserveLiveOwner(xs), _ => lazy_val(String.eq(s, "eserveGenMismatch"), _ => c_PreserveGenMismatch(xs), _ => lazy_val(String.eq(s, "eserveInUse"), _ => c_PreserveInUse(xs), _ => Bad{})))

def name_t_go_51(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 104), _ => name_t_n_52(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_61(xs, r), _ => Bad{}))

def name_t_n_50(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_51(xs, c, r)

def name_t_n_66(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "Nil"), _ => c_RegNil(xs), _ => lazy_val(String.eq(s, "Cons"), _ => c_RegCons(xs), _ => Bad{}))

def name_t_n_69(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eplyParked"), _ => c_ResReplyParked(xs), _ => lazy_val(String.eq(s, "eplyDetached"), _ => c_ResReplyDetached(xs), _ => Bad{}))

def name_t_go_68(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "etachFirst"), _ => c_ResDetachFirst(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "oOp"), _ => c_ResNoOp(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_69(xs, r), _ => Bad{})))

def name_t_n_67(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_68(xs, c, r)

def name_t_go_65(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 103), _ => name_t_n_66(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 109), _ => lazy_val(String.eq(r, "oveNow"), _ => c_RemoveNow(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_67(xs, r), _ => Bad{})))

def name_t_n_64(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_65(xs, c, r)

def name_t_go_63(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_64(xs, r), _ => Bad{})

def name_t_n_62(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_63(xs, c, r)

def name_t_n_70(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "urnBeginDispatch"), _ => c_TurnBeginDispatch(xs), _ => lazy_val(String.eq(s, "urnResumeParked"), _ => c_TurnResumeParked(xs), _ => lazy_val(String.eq(s, "urnEndOrCancel"), _ => c_TurnEndOrCancel(xs), _ => Bad{})))

def name_t_n_73(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "r_size_BranchList"), _ => s_b2r_size_BranchList(xs), _ => lazy_val(String.eq(s, "r_size_HostReg"), _ => s_b2r_size_HostReg(xs), _ => lazy_val(String.eq(s, "r_size_HostHistory"), _ => s_b2r_size_HostHistory(xs), _ => Bad{})))

def name_t_n_76(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ding_target_for_unowned"), _ => f_binding_target_for_unowned(xs), _ => lazy_val(String.eq(s, "ding_target_for_lookup"), _ => f_binding_target_for_lookup(xs), _ => Bad{}))

def name_t_n_77(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_go_75(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 110), _ => name_t_n_76(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_77(xs, r), _ => Bad{}))

def name_t_n_74(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_75(xs, c, r)

def name_t_go_72(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 50), _ => name_t_n_73(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_74(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => lazy_val(String.eq(r, "idge_stop_check"), _ => f_bridge_stop_check(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_71(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_72(xs, c, r)

def name_t_n_80(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "n_dispatch_prompt"), _ => f_can_dispatch_prompt(xs), _ => lazy_val(String.eq(s, "ll_is_detached_visible"), _ => f_call_is_detached_visible(xs), _ => Bad{}))

def name_t_go_79(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_80(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 108), _ => lazy_val(String.eq(r, "oses_for_lookup"), _ => f_closes_for_lookup(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "nd"), _ => p_cond(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_78(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_79(xs, c, r)

def name_t_n_95(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "orkspace_remove"), _ => f_decide_workspace_remove(xs), _ => lazy_val(String.eq(s, "orkspace_prune"), _ => f_decide_workspace_prune(xs), _ => Bad{}))

def name_t_go_94(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => lazy_val(String.eq(r, "ridge_stop_if_idle"), _ => f_decide_bridge_stop_if_idle(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "ontinuity"), _ => f_decide_continuity(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 104), _ => lazy_val(String.eq(r, "ost_binding_target"), _ => f_decide_host_binding_target(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 119), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "ool_resolution"), _ => f_decide_tool_resolution(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 119), _ => name_t_n_95(xs, r), _ => Bad{}))))

def name_t_n_93(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_94(xs, c, r)

def name_t_go_92(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_93(xs, r), _ => Bad{})

def name_t_n_91(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_92(xs, c, r)

def name_t_go_90(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_91(xs, r), _ => Bad{})

def name_t_n_89(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_90(xs, c, r)

def name_t_go_88(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_89(xs, r), _ => Bad{})

def name_t_n_87(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_88(xs, c, r)

def name_t_go_86(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_87(xs, r), _ => Bad{})

def name_t_n_85(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_86(xs, c, r)

def name_t_go_84(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_85(xs, r), _ => Bad{})

def name_t_n_83(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_84(xs, c, r)

def name_t_go_82(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_83(xs, r), _ => Bad{})

def name_t_n_81(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_82(xs, c, r)

def name_t_go_105(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 97), _ => lazy_val(String.eq(r, "llows_claim"), _ => f_host_allows_claim(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "vent_is_shutdown_of"), _ => f_host_event_is_shutdown_of(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 104), _ => lazy_val(String.eq(r, "istory_avoids_shutdown"), _ => f_host_history_avoids_shutdown(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "ession_closes_on_shutdown"), _ => f_host_session_closes_on_shutdown(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_104(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_105(xs, c, r)

def name_t_go_103(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_104(xs, r), _ => Bad{})

def name_t_n_102(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_103(xs, c, r)

def name_t_go_101(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_102(xs, r), _ => Bad{})

def name_t_n_100(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_101(xs, c, r)

def name_t_go_99(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 115), _ => name_t_n_100(xs, r), _ => Bad{})

def name_t_n_98(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_99(xs, c, r)

def name_t_go_97(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_98(xs, r), _ => Bad{})

def name_t_n_96(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_97(xs, c, r)

def name_t_n_106(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "s_evictable"), _ => f_is_evictable(xs), _ => lazy_val(String.eq(s, "s_delta_decision"), _ => f_is_delta_decision(xs), _ => lazy_val(String.eq(s, "s_idle_phase"), _ => f_is_idle_phase(xs), _ => Bad{})))

def name_t_n_107(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ookup_session_owner"), _ => f_lookup_session_owner(xs), _ => lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{})))

def name_t_n_108(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{}))

def name_t_n_113(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ister_with_lookup"), _ => f_register_with_lookup(xs), _ => lazy_val(String.eq(s, "ister_if_unowned"), _ => f_register_if_unowned(xs), _ => Bad{}))

def name_t_n_114(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ove_owner_step"), _ => f_remove_owner_step(xs), _ => lazy_val(String.eq(s, "ove_owner_sessions"), _ => f_remove_owner_sessions(xs), _ => Bad{}))

def name_t_n_115(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "lay_host_history_on"), _ => f_replay_host_history_on(xs), _ => lazy_val(String.eq(s, "lay_host_history"), _ => f_replay_host_history(xs), _ => Bad{}))

def name_t_go_112(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 103), _ => name_t_n_113(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_114(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_115(xs, r), _ => Bad{})))

def name_t_n_111(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_112(xs, c, r)

def name_t_go_110(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_111(xs, r), _ => Bad{})

def name_t_n_109(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_110(xs, c, r)

def name_t_n_126(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "all_ev"), _ => f_step_call_ev(xs), _ => lazy_val(String.eq(s, "all_state"), _ => f_step_call_state(xs), _ => Bad{}))

def name_t_n_127(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "urn_ev"), _ => f_step_turn_ev(xs), _ => lazy_val(String.eq(s, "urn_phase"), _ => f_step_turn_phase(xs), _ => Bad{}))

def name_t_go_125(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_eq(c, 99), _ => name_t_n_126(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 104), _ => lazy_val(String.eq(r, "ost_event"), _ => f_step_host_event(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_127(xs, r), _ => Bad{})))

def name_t_n_124(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_125(xs, c, r)

def name_t_go_123(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_124(xs, r), _ => Bad{})

def name_t_n_122(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_123(xs, c, r)

def name_t_go_121(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 112), _ => name_t_n_122(xs, r), _ => Bad{})

def name_t_n_120(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_121(xs, c, r)

def name_t_go_119(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_120(xs, r), _ => Bad{})

def name_t_n_118(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_119(xs, c, r)

def name_t_go_117(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "an_newest_binding"), _ => f_scan_newest_binding(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 117), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_118(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 117), _ => lazy_val(String.eq(r, "c"), _ => c_suc(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_116(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_117(xs, c, r)

def name_t_n_128(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "rue"), _ => c_true(xs), _ => lazy_val(String.eq(s, "urn_transition_allowed"), _ => f_turn_transition_allowed(xs), _ => lazy_val(String.eq(s, "urn_transition_active"), _ => f_turn_transition_active(xs), _ => Bad{})))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_lt(c, 72), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_eq(c, 67), _ => name_t_n_14(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 69), _ => name_t_n_31(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 75), _ => lazy_val(U32.is_eq(c, 72), _ => name_t_n_36(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 75), _ => name_t_n_40(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_41(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 79), _ => name_t_n_49(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 80), _ => name_t_n_50(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_62(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 97), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "topBridge"), _ => c_StopBridge(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => name_t_n_70(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_eq(c, 97), _ => lazy_val(String.eq(r, "llows_claim_for_lookup"), _ => f_allows_claim_for_lookup(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_71(xs, r), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_lt(c, 100), _ => lazy_val(U32.is_eq(c, 99), _ => name_t_n_78(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 100), _ => name_t_n_81(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "qb"), _ => p_eqb(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_eq(c, 102), _ => lazy_val(String.eq(r, "alse"), _ => c_false(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 104), _ => name_t_n_96(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_106(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_107(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_108(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 110), _ => lazy_val(String.eq(r, "ot"), _ => p_not(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_109(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_116(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => name_t_n_128(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_SessPhase{}, K.PhaseIdle{}}: Some{Open{"PhaseIdle", []}}
    case Ok{T_SessPhase{}, K.PhaseStarting{}}: Some{Open{"PhaseStarting", []}}
    case Ok{T_SessPhase{}, K.PhaseActive{}}: Some{Open{"PhaseActive", []}}
    case Ok{T_SessPhase{}, K.PhaseParked{}}: Some{Open{"PhaseParked", []}}
    case Ok{T_SessPhase{}, K.PhaseDetaching{}}: Some{Open{"PhaseDetaching", []}}
    case Ok{T_SessPhase{}, K.PhaseDetachedReady{}}: Some{Open{"PhaseDetachedReady", []}}
    case Ok{T_SessPhase{}, K.PhaseClosed{}}: Some{Open{"PhaseClosed", []}}
    case Ok{T_TurnTransitionResult{}, K.MkTurnTransition{a0, a1, a2}}: Some{Open{"MkTurnTransition", [Ok{Boo{}, a0}, Ok{T_SessPhase{}, a1}, Ok{Boo{}, a2}]}}
    case Ok{T_TurnTransitionEvent{}, K.TurnBeginDispatch{}}: Some{Open{"TurnBeginDispatch", []}}
    case Ok{T_TurnTransitionEvent{}, K.TurnResumeParked{}}: Some{Open{"TurnResumeParked", []}}
    case Ok{T_TurnTransitionEvent{}, K.TurnEndOrCancel{}}: Some{Open{"TurnEndOrCancel", []}}
    case Ok{T_ContDecision{}, K.ContResume{}}: Some{Open{"ContResume", []}}
    case Ok{T_ContDecision{}, K.ContDeltaIdle{}}: Some{Open{"ContDeltaIdle", []}}
    case Ok{T_ContDecision{}, K.ContFreshSpawn{}}: Some{Open{"ContFreshSpawn", []}}
    case Ok{T_ContDecision{}, K.ContBusyError{}}: Some{Open{"ContBusyError", []}}
    case Ok{T_PendingMix{}, K.MixNone{}}: Some{Open{"MixNone", []}}
    case Ok{T_PendingMix{}, K.MixAllParked{}}: Some{Open{"MixAllParked", []}}
    case Ok{T_PendingMix{}, K.MixAllDetached{}}: Some{Open{"MixAllDetached", []}}
    case Ok{T_PendingMix{}, K.MixPartial{}}: Some{Open{"MixPartial", []}}
    case Ok{T_ToolResAction{}, K.ResNoOp{}}: Some{Open{"ResNoOp", []}}
    case Ok{T_ToolResAction{}, K.ResReplyParked{}}: Some{Open{"ResReplyParked", []}}
    case Ok{T_ToolResAction{}, K.ResDetachFirst{}}: Some{Open{"ResDetachFirst", []}}
    case Ok{T_ToolResAction{}, K.ResReplyDetached{}}: Some{Open{"ResReplyDetached", []}}
    case Ok{T_CallEvent{}, K.EvClaim{}}: Some{Open{"EvClaim", []}}
    case Ok{T_CallEvent{}, K.EvPark{}}: Some{Open{"EvPark", []}}
    case Ok{T_CallEvent{}, K.EvBeginDetach{}}: Some{Open{"EvBeginDetach", []}}
    case Ok{T_CallEvent{}, K.EvAbort{}}: Some{Open{"EvAbort", []}}
    case Ok{T_CallEvent{}, K.EvFinishDetach{}}: Some{Open{"EvFinishDetach", []}}
    case Ok{T_CallEvent{}, K.EvComplete{}}: Some{Open{"EvComplete", []}}
    case Ok{T_CallEvent{}, K.EvReset{}}: Some{Open{"EvReset", []}}
    case Ok{T_CallState{}, K.CallQueued{}}: Some{Open{"CallQueued", []}}
    case Ok{T_CallState{}, K.CallActive{}}: Some{Open{"CallActive", []}}
    case Ok{T_CallState{}, K.CallParked{}}: Some{Open{"CallParked", []}}
    case Ok{T_CallState{}, K.CallDetaching{a0}}: Some{Open{"CallDetaching", [Ok{Boo{}, a0}]}}
    case Ok{T_CallState{}, K.CallDetached{}}: Some{Open{"CallDetached", []}}
    case Ok{T_CallState{}, K.CallAborted{}}: Some{Open{"CallAborted", []}}
    case Ok{T_BranchEntryKind{}, K.BrNone{}}: Some{Open{"BrNone", []}}
    case Ok{T_BranchEntryKind{}, K.BrBindingValid{}}: Some{Open{"BrBindingValid", []}}
    case Ok{T_BranchEntryKind{}, K.BrBindingCorrupt{}}: Some{Open{"BrBindingCorrupt", []}}
    case Ok{T_BranchEntryKind{}, K.BrCompaction{}}: Some{Open{"BrCompaction", []}}
    case Ok{T_BranchList{}, K.BranchNil{}}: Some{Open{"BranchNil", []}}
    case Ok{T_BranchList{}, K.BranchCons{a0, a1}}: Some{Open{"BranchCons", [Ok{T_BranchEntryKind{}, a0}, Ok{T_BranchList{}, a1}]}}
    case Ok{T_BindLookup{}, K.BindNone{}}: Some{Open{"BindNone", []}}
    case Ok{T_BindLookup{}, K.BindFound{}}: Some{Open{"BindFound", []}}
    case Ok{T_CleanupDecision{}, K.RemoveNow{}}: Some{Open{"RemoveNow", []}}
    case Ok{T_CleanupDecision{}, K.PreserveLiveOwner{}}: Some{Open{"PreserveLiveOwner", []}}
    case Ok{T_CleanupDecision{}, K.PreserveGenMismatch{}}: Some{Open{"PreserveGenMismatch", []}}
    case Ok{T_CleanupDecision{}, K.PreserveInUse{}}: Some{Open{"PreserveInUse", []}}
    case Ok{T_BridgeStopDecision{}, K.KeepBridge{}}: Some{Open{"KeepBridge", []}}
    case Ok{T_BridgeStopDecision{}, K.StopBridge{}}: Some{Open{"StopBridge", []}}
    case Ok{T_BridgeState{}, K.MkBridgeState{a0, a1, a2}}: Some{Open{"MkBridgeState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}]}}
    case Ok{T_HostReg{}, K.RegNil{}}: Some{Open{"RegNil", []}}
    case Ok{T_HostReg{}, K.RegCons{a0, a1, a2}}: Some{Open{"RegCons", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{T_HostReg{}, a2}]}}
    case Ok{T_OwnerLookup{}, K.OwnerNone{}}: Some{Open{"OwnerNone", []}}
    case Ok{T_OwnerLookup{}, K.OwnerSome{a0}}: Some{Open{"OwnerSome", [Ok{Num{}, a0}]}}
    case Ok{T_HostEvent{}, K.HostRegister{a0, a1}}: Some{Open{"HostRegister", [Ok{Num{}, a0}, Ok{Num{}, a1}]}}
    case Ok{T_HostEvent{}, K.HostClaim{a0, a1}}: Some{Open{"HostClaim", [Ok{Num{}, a0}, Ok{Num{}, a1}]}}
    case Ok{T_HostEvent{}, K.HostShutdown{a0}}: Some{Open{"HostShutdown", [Ok{Num{}, a0}]}}
    case Ok{T_HostHistory{}, K.HistNil{}}: Some{Open{"HistNil", []}}
    case Ok{T_HostHistory{}, K.HistCons{a0, a1}}: Some{Open{"HistCons", [Ok{T_HostEvent{}, a0}, Ok{T_HostHistory{}, a1}]}}
    case Ok{T_ClaimDecision{}, K.ClaimAllow{}}: Some{Open{"ClaimAllow", []}}
    case Ok{T_ClaimDecision{}, K.ClaimDeny{}}: Some{Open{"ClaimDeny", []}}
    case Ok{T_ShutdownAction{}, K.KeepSession{}}: Some{Open{"KeepSession", []}}
    case Ok{T_ShutdownAction{}, K.CloseSession{}}: Some{Open{"CloseSession", []}}
    case Ok{T_BindingTarget{}, K.BindDrop{}}: Some{Open{"BindDrop", []}}
    case Ok{T_BindingTarget{}, K.BindToOwner{a0}}: Some{Open{"BindToOwner", [Ok{Num{}, a0}]}}
    case _: None{}

def is_constructor_go_9(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "rop"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "ound"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 84), _ => lazy_bool(String.eq(r, "oOwner"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_8(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_9(c, r)

def is_constructor_go_7(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 100), _ => is_constructor_n_8(r), _ => False{})

def is_constructor_n_6(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_7(c, r)

def is_constructor_go_5(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 110), _ => is_constructor_n_6(r), _ => False{})

def is_constructor_n_4(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_5(c, r)

def is_constructor_n_12(+s: String) -> Bool:
  lazy_bool(String.eq(s, "indingValid"), _ => True{}, _ => lazy_bool(String.eq(s, "indingCorrupt"), _ => True{}, _ => False{}))

def is_constructor_n_13(+s: String) -> Bool:
  lazy_bool(String.eq(s, "nchNil"), _ => True{}, _ => lazy_bool(String.eq(s, "nchCons"), _ => True{}, _ => False{}))

def is_constructor_go_11(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => is_constructor_n_12(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "ompaction"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 97), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_13(r), _ => False{})))

def is_constructor_n_10(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_11(c, r)

def is_constructor_go_3(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 114), _ => lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_4(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_10(r), _ => False{}))

def is_constructor_n_2(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_3(c, r)

def is_constructor_n_22(+s: String) -> Bool:
  lazy_bool(String.eq(s, "ctive"), _ => True{}, _ => lazy_bool(String.eq(s, "borted"), _ => True{}, _ => False{}))

def is_constructor_n_23(+s: String) -> Bool:
  lazy_bool(String.eq(s, "etaching"), _ => True{}, _ => lazy_bool(String.eq(s, "etached"), _ => True{}, _ => False{}))

def is_constructor_go_21(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_lt(c, 68), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_22(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 68), _ => is_constructor_n_23(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 81), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "arked"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 81), _ => lazy_bool(String.eq(r, "ueued"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_20(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_21(c, r)

def is_constructor_go_19(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 108), _ => is_constructor_n_20(r), _ => False{})

def is_constructor_n_18(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_19(c, r)

def is_constructor_go_17(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 108), _ => is_constructor_n_18(r), _ => False{})

def is_constructor_n_16(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_17(c, r)

def is_constructor_n_24(+s: String) -> Bool:
  lazy_bool(String.eq(s, "aimAllow"), _ => True{}, _ => lazy_bool(String.eq(s, "aimDeny"), _ => True{}, _ => lazy_bool(String.eq(s, "oseSession"), _ => True{}, _ => False{})))

def is_constructor_go_30(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_lt(c, 68), _ => lazy_bool(U32.is_eq(c, 66), _ => lazy_bool(String.eq(r, "usyError"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "eltaIdle"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "reshSpawn"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => lazy_bool(String.eq(r, "esume"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_29(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_30(c, r)

def is_constructor_go_28(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_29(r), _ => False{})

def is_constructor_n_27(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_28(c, r)

def is_constructor_go_26(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 110), _ => is_constructor_n_27(r), _ => False{})

def is_constructor_n_25(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_26(c, r)

def is_constructor_go_15(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 108), _ => lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_16(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 111), _ => lazy_bool(U32.is_eq(c, 108), _ => is_constructor_n_24(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 111), _ => is_constructor_n_25(r), _ => False{})))

def is_constructor_n_14(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_15(c, r)

def is_constructor_n_35(+s: String) -> Bool:
  lazy_bool(String.eq(s, "laim"), _ => True{}, _ => lazy_bool(String.eq(s, "omplete"), _ => True{}, _ => False{}))

def is_constructor_go_34(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_lt(c, 66), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "bort"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => lazy_bool(String.eq(r, "eginDetach"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => is_constructor_n_35(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "inishDetach"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "ark"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => lazy_bool(String.eq(r, "eset"), _ => True{}, _ => False{}), _ => False{}))))

def is_constructor_n_33(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_34(c, r)

def is_constructor_go_32(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 118), _ => is_constructor_n_33(r), _ => False{})

def is_constructor_n_31(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_32(c, r)

def is_constructor_n_38(+s: String) -> Bool:
  lazy_bool(String.eq(s, "stNil"), _ => True{}, _ => lazy_bool(String.eq(s, "stCons"), _ => True{}, _ => False{}))

def is_constructor_n_39(+s: String) -> Bool:
  lazy_bool(String.eq(s, "stRegister"), _ => True{}, _ => lazy_bool(String.eq(s, "stClaim"), _ => True{}, _ => lazy_bool(String.eq(s, "stShutdown"), _ => True{}, _ => False{})))

def is_constructor_go_37(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 111), _ => lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_38(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 111), _ => is_constructor_n_39(r), _ => False{}))

def is_constructor_n_36(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_37(c, r)

def is_constructor_n_40(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eepBridge"), _ => True{}, _ => lazy_bool(String.eq(s, "eepSession"), _ => True{}, _ => False{}))

def is_constructor_n_47(+s: String) -> Bool:
  lazy_bool(String.eq(s, "llParked"), _ => True{}, _ => lazy_bool(String.eq(s, "llDetached"), _ => True{}, _ => False{}))

def is_constructor_go_46(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_47(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "artial"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_45(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_46(c, r)

def is_constructor_go_44(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 120), _ => is_constructor_n_45(r), _ => False{})

def is_constructor_n_43(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_44(c, r)

def is_constructor_n_48(+s: String) -> Bool:
  lazy_bool(String.eq(s, "TurnTransition"), _ => True{}, _ => lazy_bool(String.eq(s, "BridgeState"), _ => True{}, _ => False{}))

def is_constructor_go_42(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 107), _ => lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_43(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 107), _ => is_constructor_n_48(r), _ => False{}))

def is_constructor_n_41(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_42(c, r)

def is_constructor_n_49(+s: String) -> Bool:
  lazy_bool(String.eq(s, "wnerNone"), _ => True{}, _ => lazy_bool(String.eq(s, "wnerSome"), _ => True{}, _ => False{}))

def is_constructor_n_60(+s: String) -> Bool:
  lazy_bool(String.eq(s, "etaching"), _ => True{}, _ => lazy_bool(String.eq(s, "etachedReady"), _ => True{}, _ => False{}))

def is_constructor_go_59(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 73), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "ctive"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 68), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "losed"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 68), _ => is_constructor_n_60(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "dle"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "arked"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "tarting"), _ => True{}, _ => False{}), _ => False{}))))

def is_constructor_n_58(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_59(c, r)

def is_constructor_go_57(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_58(r), _ => False{})

def is_constructor_n_56(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_57(c, r)

def is_constructor_go_55(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 115), _ => is_constructor_n_56(r), _ => False{})

def is_constructor_n_54(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_55(c, r)

def is_constructor_go_53(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_54(r), _ => False{})

def is_constructor_n_52(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_53(c, r)

def is_constructor_n_61(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eserveLiveOwner"), _ => True{}, _ => lazy_bool(String.eq(s, "eserveGenMismatch"), _ => True{}, _ => lazy_bool(String.eq(s, "eserveInUse"), _ => True{}, _ => False{})))

def is_constructor_go_51(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 114), _ => lazy_bool(U32.is_eq(c, 104), _ => is_constructor_n_52(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_61(r), _ => False{}))

def is_constructor_n_50(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_51(c, r)

def is_constructor_n_66(+s: String) -> Bool:
  lazy_bool(String.eq(s, "Nil"), _ => True{}, _ => lazy_bool(String.eq(s, "Cons"), _ => True{}, _ => False{}))

def is_constructor_n_69(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eplyParked"), _ => True{}, _ => lazy_bool(String.eq(s, "eplyDetached"), _ => True{}, _ => False{}))

def is_constructor_go_68(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "etachFirst"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "oOp"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_69(r), _ => False{})))

def is_constructor_n_67(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_68(c, r)

def is_constructor_go_65(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 109), _ => lazy_bool(U32.is_eq(c, 103), _ => is_constructor_n_66(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 109), _ => lazy_bool(String.eq(r, "oveNow"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => is_constructor_n_67(r), _ => False{})))

def is_constructor_n_64(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_65(c, r)

def is_constructor_go_63(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_64(r), _ => False{})

def is_constructor_n_62(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_63(c, r)

def is_constructor_n_70(+s: String) -> Bool:
  lazy_bool(String.eq(s, "urnBeginDispatch"), _ => True{}, _ => lazy_bool(String.eq(s, "urnResumeParked"), _ => True{}, _ => lazy_bool(String.eq(s, "urnEndOrCancel"), _ => True{}, _ => False{})))

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_lt(c, 72), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 67), _ => is_constructor_n_14(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => is_constructor_n_31(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_lt(c, 75), _ => lazy_bool(U32.is_eq(c, 72), _ => is_constructor_n_36(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 75), _ => is_constructor_n_40(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_41(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 79), _ => is_constructor_n_49(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 80), _ => is_constructor_n_50(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_62(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "topBridge"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 84), _ => is_constructor_n_70(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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




law back_can_dispatch_prompt_1:
  {K.can_dispatch_prompt(K.PhaseIdle{}) == True{} : Bool}
def back_can_dispatch_prompt_1():
  {==}

law back_can_dispatch_prompt_2:
  {K.can_dispatch_prompt(K.PhaseDetachedReady{}) == True{} : Bool}
def back_can_dispatch_prompt_2():
  {==}

law back_can_dispatch_prompt_3:
  {K.can_dispatch_prompt(K.PhaseStarting{}) == False{} : Bool}
def back_can_dispatch_prompt_3():
  {==}

law back_can_dispatch_prompt_4:
  {K.can_dispatch_prompt(K.PhaseActive{}) == False{} : Bool}
def back_can_dispatch_prompt_4():
  {==}

law back_can_dispatch_prompt_5:
  {K.can_dispatch_prompt(K.PhaseParked{}) == False{} : Bool}
def back_can_dispatch_prompt_5():
  {==}

law back_can_dispatch_prompt_6:
  {K.can_dispatch_prompt(K.PhaseDetaching{}) == False{} : Bool}
def back_can_dispatch_prompt_6():
  {==}

law back_can_dispatch_prompt_7:
  {K.can_dispatch_prompt(K.PhaseClosed{}) == False{} : Bool}
def back_can_dispatch_prompt_7():
  {==}

law back_turn_transition_allowed_1:
  for v0: Bool
  for v1: K.SessPhase
  for v2: Bool
  {K.turn_transition_allowed(K.MkTurnTransition{v0, v1, v2}) == v0 : Bool}
def back_turn_transition_allowed_1(v0, v1, v2):
  {==}

law back_turn_transition_active_1:
  for v0: Bool
  for v1: K.SessPhase
  for v2: Bool
  {K.turn_transition_active(K.MkTurnTransition{v0, v1, v2}) == v2 : Bool}
def back_turn_transition_active_1(v0, v1, v2):
  {==}

law back_step_turn_ev_1:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseIdle{}) == K.MkTurnTransition{True{}, K.PhaseActive{}, True{}} : K.TurnTransitionResult}
def back_step_turn_ev_1():
  {==}

law back_step_turn_ev_2:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseDetachedReady{}) == K.MkTurnTransition{True{}, K.PhaseActive{}, True{}} : K.TurnTransitionResult}
def back_step_turn_ev_2():
  {==}

law back_step_turn_ev_3:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseStarting{}) == K.MkTurnTransition{False{}, K.PhaseStarting{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_3():
  {==}

law back_step_turn_ev_4:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseActive{}) == K.MkTurnTransition{False{}, K.PhaseActive{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_4():
  {==}

law back_step_turn_ev_5:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseParked{}) == K.MkTurnTransition{False{}, K.PhaseParked{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_5():
  {==}

law back_step_turn_ev_6:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseDetaching{}) == K.MkTurnTransition{False{}, K.PhaseDetaching{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_6():
  {==}

law back_step_turn_ev_7:
  {K.step_turn_ev(K.TurnBeginDispatch{}, K.PhaseClosed{}) == K.MkTurnTransition{False{}, K.PhaseClosed{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_7():
  {==}

law back_step_turn_ev_8:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseParked{}) == K.MkTurnTransition{True{}, K.PhaseParked{}, True{}} : K.TurnTransitionResult}
def back_step_turn_ev_8():
  {==}

law back_step_turn_ev_9:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseIdle{}) == K.MkTurnTransition{False{}, K.PhaseIdle{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_9():
  {==}

law back_step_turn_ev_10:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseStarting{}) == K.MkTurnTransition{False{}, K.PhaseStarting{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_10():
  {==}

law back_step_turn_ev_11:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseActive{}) == K.MkTurnTransition{False{}, K.PhaseActive{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_11():
  {==}

law back_step_turn_ev_12:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseDetaching{}) == K.MkTurnTransition{False{}, K.PhaseDetaching{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_12():
  {==}

law back_step_turn_ev_13:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseDetachedReady{}) == K.MkTurnTransition{False{}, K.PhaseDetachedReady{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_13():
  {==}

law back_step_turn_ev_14:
  {K.step_turn_ev(K.TurnResumeParked{}, K.PhaseClosed{}) == K.MkTurnTransition{False{}, K.PhaseClosed{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_14():
  {==}

law back_step_turn_ev_15:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseActive{}) == K.MkTurnTransition{False{}, K.PhaseIdle{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_15():
  {==}

law back_step_turn_ev_16:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseParked{}) == K.MkTurnTransition{False{}, K.PhaseIdle{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_16():
  {==}

law back_step_turn_ev_17:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseIdle{}) == K.MkTurnTransition{False{}, K.PhaseIdle{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_17():
  {==}

law back_step_turn_ev_18:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseStarting{}) == K.MkTurnTransition{False{}, K.PhaseStarting{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_18():
  {==}

law back_step_turn_ev_19:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseDetaching{}) == K.MkTurnTransition{False{}, K.PhaseDetaching{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_19():
  {==}

law back_step_turn_ev_20:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseDetachedReady{}) == K.MkTurnTransition{False{}, K.PhaseDetachedReady{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_20():
  {==}

law back_step_turn_ev_21:
  {K.step_turn_ev(K.TurnEndOrCancel{}, K.PhaseClosed{}) == K.MkTurnTransition{False{}, K.PhaseClosed{}, False{}} : K.TurnTransitionResult}
def back_step_turn_ev_21():
  {==}

law back_step_turn_phase_1:
  for phase: K.SessPhase
  for ev: K.TurnTransitionEvent
  {K.step_turn_phase(phase, ev) == K.step_turn_ev(ev, phase) : K.TurnTransitionResult}
def back_step_turn_phase_1(phase, ev):
  {==}

law back_decide_continuity_1:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseIdle{}, has_binding, history_matches, is_new_branch) == Bool.pick(K.ContDecision, Bool.and(has_binding, Bool.and(history_matches, Bool.not(is_new_branch))), K.ContDeltaIdle{}, K.ContFreshSpawn{}) : K.ContDecision}
def back_decide_continuity_1(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_2:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseDetachedReady{}, has_binding, history_matches, is_new_branch) == K.ContResume{} : K.ContDecision}
def back_decide_continuity_2(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_3:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseClosed{}, has_binding, history_matches, is_new_branch) == K.ContFreshSpawn{} : K.ContDecision}
def back_decide_continuity_3(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_4:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseStarting{}, has_binding, history_matches, is_new_branch) == K.ContBusyError{} : K.ContDecision}
def back_decide_continuity_4(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_5:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseActive{}, has_binding, history_matches, is_new_branch) == K.ContBusyError{} : K.ContDecision}
def back_decide_continuity_5(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_6:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseParked{}, has_binding, history_matches, is_new_branch) == K.ContBusyError{} : K.ContDecision}
def back_decide_continuity_6(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_continuity_7:
  for has_binding: Bool
  for history_matches: Bool
  for is_new_branch: Bool
  {K.decide_continuity(K.PhaseDetaching{}, has_binding, history_matches, is_new_branch) == K.ContBusyError{} : K.ContDecision}
def back_decide_continuity_7(has_binding, history_matches, is_new_branch):
  {==}

law back_decide_tool_resolution_1:
  for tools_changed: Bool
  for controls_changed: Bool
  for system_prompt_changed: Bool
  {K.decide_tool_resolution(K.MixNone{}, tools_changed, controls_changed, system_prompt_changed) == K.ResNoOp{} : K.ToolResAction}
def back_decide_tool_resolution_1(tools_changed, controls_changed, system_prompt_changed):
  {==}

law back_decide_tool_resolution_2:
  for tools_changed: Bool
  for controls_changed: Bool
  for system_prompt_changed: Bool
  {K.decide_tool_resolution(K.MixAllDetached{}, tools_changed, controls_changed, system_prompt_changed) == K.ResReplyDetached{} : K.ToolResAction}
def back_decide_tool_resolution_2(tools_changed, controls_changed, system_prompt_changed):
  {==}

law back_decide_tool_resolution_3:
  for tools_changed: Bool
  for controls_changed: Bool
  for system_prompt_changed: Bool
  {K.decide_tool_resolution(K.MixPartial{}, tools_changed, controls_changed, system_prompt_changed) == K.ResDetachFirst{} : K.ToolResAction}
def back_decide_tool_resolution_3(tools_changed, controls_changed, system_prompt_changed):
  {==}

law back_decide_tool_resolution_4:
  for tools_changed: Bool
  for controls_changed: Bool
  for system_prompt_changed: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, tools_changed, controls_changed, system_prompt_changed) == Bool.pick(K.ToolResAction, Bool.or(tools_changed, controls_changed), K.ResDetachFirst{}, K.ResReplyParked{}) : K.ToolResAction}
def back_decide_tool_resolution_4(tools_changed, controls_changed, system_prompt_changed):
  {==}

law back_step_call_ev_1:
  for st: K.CallState
  {K.step_call_ev(K.EvReset{}, st) == K.CallQueued{} : K.CallState}
def back_step_call_ev_1(st):
  {==}

law back_step_call_ev_2:
  {K.step_call_ev(K.EvClaim{}, K.CallQueued{}) == K.CallActive{} : K.CallState}
def back_step_call_ev_2():
  {==}

law back_step_call_ev_3:
  {K.step_call_ev(K.EvClaim{}, K.CallActive{}) == K.CallActive{} : K.CallState}
def back_step_call_ev_3():
  {==}

law back_step_call_ev_4:
  {K.step_call_ev(K.EvClaim{}, K.CallParked{}) == K.CallParked{} : K.CallState}
def back_step_call_ev_4():
  {==}

law back_step_call_ev_5:
  for aborted_0: Bool
  {K.step_call_ev(K.EvClaim{}, K.CallDetaching{aborted_0}) == K.CallDetaching{aborted_0} : K.CallState}
def back_step_call_ev_5(aborted_0):
  {==}

law back_step_call_ev_6:
  {K.step_call_ev(K.EvClaim{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_6():
  {==}

law back_step_call_ev_7:
  {K.step_call_ev(K.EvClaim{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_7():
  {==}

law back_step_call_ev_8:
  {K.step_call_ev(K.EvPark{}, K.CallActive{}) == K.CallParked{} : K.CallState}
def back_step_call_ev_8():
  {==}

law back_step_call_ev_9:
  {K.step_call_ev(K.EvPark{}, K.CallQueued{}) == K.CallQueued{} : K.CallState}
def back_step_call_ev_9():
  {==}

law back_step_call_ev_10:
  {K.step_call_ev(K.EvPark{}, K.CallParked{}) == K.CallParked{} : K.CallState}
def back_step_call_ev_10():
  {==}

law back_step_call_ev_11:
  for aborted_0: Bool
  {K.step_call_ev(K.EvPark{}, K.CallDetaching{aborted_0}) == K.CallDetaching{aborted_0} : K.CallState}
def back_step_call_ev_11(aborted_0):
  {==}

law back_step_call_ev_12:
  {K.step_call_ev(K.EvPark{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_12():
  {==}

law back_step_call_ev_13:
  {K.step_call_ev(K.EvPark{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_13():
  {==}

law back_step_call_ev_14:
  {K.step_call_ev(K.EvBeginDetach{}, K.CallQueued{}) == K.CallDetaching{False{}} : K.CallState}
def back_step_call_ev_14():
  {==}

law back_step_call_ev_15:
  {K.step_call_ev(K.EvBeginDetach{}, K.CallActive{}) == K.CallDetaching{False{}} : K.CallState}
def back_step_call_ev_15():
  {==}

law back_step_call_ev_16:
  {K.step_call_ev(K.EvBeginDetach{}, K.CallParked{}) == K.CallDetaching{False{}} : K.CallState}
def back_step_call_ev_16():
  {==}

law back_step_call_ev_17:
  for aborted_0: Bool
  {K.step_call_ev(K.EvBeginDetach{}, K.CallDetaching{aborted_0}) == K.CallDetaching{aborted_0} : K.CallState}
def back_step_call_ev_17(aborted_0):
  {==}

law back_step_call_ev_18:
  {K.step_call_ev(K.EvBeginDetach{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_18():
  {==}

law back_step_call_ev_19:
  {K.step_call_ev(K.EvBeginDetach{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_19():
  {==}

law back_step_call_ev_20:
  for v0: Bool
  {K.step_call_ev(K.EvAbort{}, K.CallDetaching{v0}) == K.CallDetaching{True{}} : K.CallState}
def back_step_call_ev_20(v0):
  {==}

law back_step_call_ev_21:
  {K.step_call_ev(K.EvAbort{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_21():
  {==}

law back_step_call_ev_22:
  {K.step_call_ev(K.EvAbort{}, K.CallQueued{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_22():
  {==}

law back_step_call_ev_23:
  {K.step_call_ev(K.EvAbort{}, K.CallActive{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_23():
  {==}

law back_step_call_ev_24:
  {K.step_call_ev(K.EvAbort{}, K.CallParked{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_24():
  {==}

law back_step_call_ev_25:
  {K.step_call_ev(K.EvAbort{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_25():
  {==}

law back_step_call_ev_26:
  for v0: Bool
  {K.step_call_ev(K.EvFinishDetach{}, K.CallDetaching{v0}) == Bool.pick(K.CallState, v0, K.CallAborted{}, K.CallDetached{}) : K.CallState}
def back_step_call_ev_26(v0):
  {==}

law back_step_call_ev_27:
  {K.step_call_ev(K.EvFinishDetach{}, K.CallQueued{}) == K.CallQueued{} : K.CallState}
def back_step_call_ev_27():
  {==}

law back_step_call_ev_28:
  {K.step_call_ev(K.EvFinishDetach{}, K.CallActive{}) == K.CallActive{} : K.CallState}
def back_step_call_ev_28():
  {==}

law back_step_call_ev_29:
  {K.step_call_ev(K.EvFinishDetach{}, K.CallParked{}) == K.CallParked{} : K.CallState}
def back_step_call_ev_29():
  {==}

law back_step_call_ev_30:
  {K.step_call_ev(K.EvFinishDetach{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_30():
  {==}

law back_step_call_ev_31:
  {K.step_call_ev(K.EvFinishDetach{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_31():
  {==}

law back_step_call_ev_32:
  {K.step_call_ev(K.EvComplete{}, K.CallActive{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_32():
  {==}

law back_step_call_ev_33:
  {K.step_call_ev(K.EvComplete{}, K.CallParked{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_33():
  {==}

law back_step_call_ev_34:
  {K.step_call_ev(K.EvComplete{}, K.CallQueued{}) == K.CallQueued{} : K.CallState}
def back_step_call_ev_34():
  {==}

law back_step_call_ev_35:
  for aborted_0: Bool
  {K.step_call_ev(K.EvComplete{}, K.CallDetaching{aborted_0}) == K.CallDetaching{aborted_0} : K.CallState}
def back_step_call_ev_35(aborted_0):
  {==}

law back_step_call_ev_36:
  {K.step_call_ev(K.EvComplete{}, K.CallDetached{}) == K.CallDetached{} : K.CallState}
def back_step_call_ev_36():
  {==}

law back_step_call_ev_37:
  {K.step_call_ev(K.EvComplete{}, K.CallAborted{}) == K.CallAborted{} : K.CallState}
def back_step_call_ev_37():
  {==}

law back_step_call_state_1:
  for st: K.CallState
  for ev: K.CallEvent
  {K.step_call_state(st, ev) == K.step_call_ev(ev, st) : K.CallState}
def back_step_call_state_1(st, ev):
  {==}

law back_call_is_detached_visible_1:
  {K.call_is_detached_visible(K.CallDetached{}) == True{} : Bool}
def back_call_is_detached_visible_1():
  {==}

law back_call_is_detached_visible_2:
  {K.call_is_detached_visible(K.CallAborted{}) == True{} : Bool}
def back_call_is_detached_visible_2():
  {==}

law back_call_is_detached_visible_3:
  {K.call_is_detached_visible(K.CallQueued{}) == False{} : Bool}
def back_call_is_detached_visible_3():
  {==}

law back_call_is_detached_visible_4:
  {K.call_is_detached_visible(K.CallActive{}) == False{} : Bool}
def back_call_is_detached_visible_4():
  {==}

law back_call_is_detached_visible_5:
  {K.call_is_detached_visible(K.CallParked{}) == False{} : Bool}
def back_call_is_detached_visible_5():
  {==}

law back_call_is_detached_visible_6:
  for aborted_0: Bool
  {K.call_is_detached_visible(K.CallDetaching{aborted_0}) == False{} : Bool}
def back_call_is_detached_visible_6(aborted_0):
  {==}

law back_scan_newest_binding_1:
  {K.scan_newest_binding(K.BranchNil{}) == K.BindNone{} : K.BindLookup}
def back_scan_newest_binding_1():
  {==}

law back_scan_newest_binding_2:
  for v0: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrNone{}, v0}) == K.scan_newest_binding(v0) : K.BindLookup}
def back_scan_newest_binding_2(v0):
  {==}

law back_scan_newest_binding_3:
  for v0: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrBindingValid{}, v0}) == K.BindFound{} : K.BindLookup}
def back_scan_newest_binding_3(v0):
  {==}

law back_scan_newest_binding_4:
  for v0: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrBindingCorrupt{}, v0}) == K.BindNone{} : K.BindLookup}
def back_scan_newest_binding_4(v0):
  {==}

law back_scan_newest_binding_5:
  for v0: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrCompaction{}, v0}) == K.BindNone{} : K.BindLookup}
def back_scan_newest_binding_5(v0):
  {==}

law back_is_evictable_1:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseIdle{}, has_pending_tools) == Bool.not(has_pending_tools) : Bool}
def back_is_evictable_1(has_pending_tools):
  {==}

law back_is_evictable_2:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseStarting{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_2(has_pending_tools):
  {==}

law back_is_evictable_3:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseActive{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_3(has_pending_tools):
  {==}

law back_is_evictable_4:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseParked{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_4(has_pending_tools):
  {==}

law back_is_evictable_5:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseDetaching{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_5(has_pending_tools):
  {==}

law back_is_evictable_6:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseDetachedReady{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_6(has_pending_tools):
  {==}

law back_is_evictable_7:
  for has_pending_tools: Bool
  {K.is_evictable(K.PhaseClosed{}, has_pending_tools) == False{} : Bool}
def back_is_evictable_7(has_pending_tools):
  {==}

law back_decide_workspace_remove_1:
  for expected_gen: Nat
  for current_gen: Nat
  for has_live_owner: Bool
  for in_use: Bool
  {K.decide_workspace_remove(expected_gen, current_gen, has_live_owner, in_use) == Bool.pick(K.CleanupDecision, Nat.is_eq(expected_gen, current_gen), Bool.pick(K.CleanupDecision, has_live_owner, K.PreserveLiveOwner{}, Bool.pick(K.CleanupDecision, in_use, K.PreserveInUse{}, K.RemoveNow{})), K.PreserveGenMismatch{}) : K.CleanupDecision}
def back_decide_workspace_remove_1(expected_gen, current_gen, has_live_owner, in_use):
  {==}

law back_decide_workspace_prune_1:
  for expected_gen: Nat
  for current_gen: Nat
  for has_live_owner: Bool
  for is_expired: Bool
  {K.decide_workspace_prune(expected_gen, current_gen, has_live_owner, is_expired) == Bool.pick(K.CleanupDecision, Nat.is_eq(expected_gen, current_gen), Bool.pick(K.CleanupDecision, has_live_owner, K.PreserveLiveOwner{}, Bool.pick(K.CleanupDecision, is_expired, K.RemoveNow{}, K.PreserveInUse{})), K.PreserveGenMismatch{}) : K.CleanupDecision}
def back_decide_workspace_prune_1(expected_gen, current_gen, has_live_owner, is_expired):
  {==}

law back_bridge_stop_check_1:
  for active_leases: Nat
  for has_pending_io: Bool
  {K.bridge_stop_check(False{}, active_leases, has_pending_io) == K.KeepBridge{} : K.BridgeStopDecision}
def back_bridge_stop_check_1(active_leases, has_pending_io):
  {==}

law back_bridge_stop_check_2:
  for has_pending_io: Bool
  {K.bridge_stop_check(True{}, 0n, has_pending_io) == Bool.pick(K.BridgeStopDecision, has_pending_io, K.KeepBridge{}, K.StopBridge{}) : K.BridgeStopDecision}
def back_bridge_stop_check_2(has_pending_io):
  {==}

law back_bridge_stop_check_3:
  for v0: Nat
  for has_pending_io: Bool
  {K.bridge_stop_check(True{}, (1n+v0), has_pending_io) == K.KeepBridge{} : K.BridgeStopDecision}
def back_bridge_stop_check_3(v0, has_pending_io):
  {==}

law back_decide_bridge_stop_if_idle_1:
  for v0: Bool
  for v1: Nat
  for v2: Bool
  {K.decide_bridge_stop_if_idle(K.MkBridgeState{v0, v1, v2}) == K.bridge_stop_check(v0, v1, v2) : K.BridgeStopDecision}
def back_decide_bridge_stop_if_idle_1(v0, v1, v2):
  {==}

law back_lookup_session_owner_1:
  for sid: Nat
  {K.lookup_session_owner(K.RegNil{}, sid) == K.OwnerNone{} : K.OwnerLookup}
def back_lookup_session_owner_1(sid):
  {==}

law back_lookup_session_owner_2:
  for v0: Nat
  for v1: Nat
  for v2: K.HostReg
  for sid: Nat
  {K.lookup_session_owner(K.RegCons{v0, v1, v2}, sid) == Bool.pick(K.OwnerLookup, Nat.is_eq(v0, sid), K.OwnerSome{v1}, K.lookup_session_owner(v2, sid)) : K.OwnerLookup}
def back_lookup_session_owner_2(v0, v1, v2, sid):
  {==}

law back_remove_owner_step_1:
  for session: Nat
  for owner: Nat
  for rest: K.HostReg
  {K.remove_owner_step(True{}, session, owner, rest) == rest : K.HostReg}
def back_remove_owner_step_1(session, owner, rest):
  {==}

law back_remove_owner_step_2:
  for session: Nat
  for owner: Nat
  for rest: K.HostReg
  {K.remove_owner_step(False{}, session, owner, rest) == K.RegCons{session, owner, rest} : K.HostReg}
def back_remove_owner_step_2(session, owner, rest):
  {==}

law back_remove_owner_sessions_1:
  for closing_owner: Nat
  {K.remove_owner_sessions(K.RegNil{}, closing_owner) == K.RegNil{} : K.HostReg}
def back_remove_owner_sessions_1(closing_owner):
  {==}

law back_remove_owner_sessions_2:
  for v0: Nat
  for v1: Nat
  for v2: K.HostReg
  for closing_owner: Nat
  {K.remove_owner_sessions(K.RegCons{v0, v1, v2}, closing_owner) == K.remove_owner_step(Nat.is_eq(v1, closing_owner), v0, v1, K.remove_owner_sessions(v2, closing_owner)) : K.HostReg}
def back_remove_owner_sessions_2(v0, v1, v2, closing_owner):
  {==}

law back_register_with_lookup_1:
  for reg: K.HostReg
  for sid: Nat
  for owner: Nat
  {K.register_with_lookup(K.OwnerNone{}, reg, sid, owner) == K.RegCons{sid, owner, reg} : K.HostReg}
def back_register_with_lookup_1(reg, sid, owner):
  {==}

law back_register_with_lookup_2:
  for v0: Nat
  for reg: K.HostReg
  for sid: Nat
  for owner: Nat
  {K.register_with_lookup(K.OwnerSome{v0}, reg, sid, owner) == reg : K.HostReg}
def back_register_with_lookup_2(v0, reg, sid, owner):
  {==}

law back_register_if_unowned_1:
  for reg: K.HostReg
  for sid: Nat
  for owner: Nat
  {K.register_if_unowned(reg, sid, owner) == K.register_with_lookup(K.lookup_session_owner(reg, sid), reg, sid, owner) : K.HostReg}
def back_register_if_unowned_1(reg, sid, owner):
  {==}

law back_step_host_event_1:
  for reg: K.HostReg
  for v1: Nat
  for v2: Nat
  {K.step_host_event(reg, K.HostRegister{v1, v2}) == K.register_if_unowned(reg, v1, v2) : K.HostReg}
def back_step_host_event_1(reg, v1, v2):
  {==}

law back_step_host_event_2:
  for reg: K.HostReg
  for v1: Nat
  for v2: Nat
  {K.step_host_event(reg, K.HostClaim{v1, v2}) == K.register_if_unowned(reg, v1, v2) : K.HostReg}
def back_step_host_event_2(reg, v1, v2):
  {==}

law back_step_host_event_3:
  for reg: K.HostReg
  for v1: Nat
  {K.step_host_event(reg, K.HostShutdown{v1}) == K.remove_owner_sessions(reg, v1) : K.HostReg}
def back_step_host_event_3(reg, v1):
  {==}

law back_replay_host_history_on_1:
  for base: K.HostReg
  {K.replay_host_history_on(K.HistNil{}, base) == base : K.HostReg}
def back_replay_host_history_on_1(base):
  {==}

law back_replay_host_history_on_2:
  for v0: K.HostEvent
  for v1: K.HostHistory
  for base: K.HostReg
  {K.replay_host_history_on(K.HistCons{v0, v1}, base) == K.step_host_event(K.replay_host_history_on(v1, base), v0) : K.HostReg}
def back_replay_host_history_on_2(v0, v1, base):
  {==}

law back_replay_host_history_1:
  for hist: K.HostHistory
  {K.replay_host_history(hist) == K.replay_host_history_on(hist, K.RegNil{}) : K.HostReg}
def back_replay_host_history_1(hist):
  {==}

law back_allows_claim_for_lookup_1:
  for caller: Nat
  {K.allows_claim_for_lookup(K.OwnerNone{}, caller) == K.ClaimAllow{} : K.ClaimDecision}
def back_allows_claim_for_lookup_1(caller):
  {==}

law back_allows_claim_for_lookup_2:
  for v0: Nat
  for caller: Nat
  {K.allows_claim_for_lookup(K.OwnerSome{v0}, caller) == Bool.pick(K.ClaimDecision, Nat.is_eq(v0, caller), K.ClaimAllow{}, K.ClaimDeny{}) : K.ClaimDecision}
def back_allows_claim_for_lookup_2(v0, caller):
  {==}

law back_host_allows_claim_1:
  for reg: K.HostReg
  for sid: Nat
  for caller: Nat
  {K.host_allows_claim(reg, sid, caller) == K.allows_claim_for_lookup(K.lookup_session_owner(reg, sid), caller) : K.ClaimDecision}
def back_host_allows_claim_1(reg, sid, caller):
  {==}

law back_closes_for_lookup_1:
  for closing_owner: Nat
  {K.closes_for_lookup(K.OwnerNone{}, closing_owner) == K.KeepSession{} : K.ShutdownAction}
def back_closes_for_lookup_1(closing_owner):
  {==}

law back_closes_for_lookup_2:
  for v0: Nat
  for closing_owner: Nat
  {K.closes_for_lookup(K.OwnerSome{v0}, closing_owner) == Bool.pick(K.ShutdownAction, Nat.is_eq(v0, closing_owner), K.CloseSession{}, K.KeepSession{}) : K.ShutdownAction}
def back_closes_for_lookup_2(v0, closing_owner):
  {==}

law back_host_session_closes_on_shutdown_1:
  for reg: K.HostReg
  for closing_owner: Nat
  for sid: Nat
  {K.host_session_closes_on_shutdown(reg, closing_owner, sid) == K.closes_for_lookup(K.lookup_session_owner(reg, sid), closing_owner) : K.ShutdownAction}
def back_host_session_closes_on_shutdown_1(reg, closing_owner, sid):
  {==}

law back_binding_target_for_unowned_1:
  for caller: Nat
  {K.binding_target_for_unowned(K.RegNil{}, caller) == K.BindToOwner{caller} : K.BindingTarget}
def back_binding_target_for_unowned_1(caller):
  {==}

law back_binding_target_for_unowned_2:
  for v0: Nat
  for v1: Nat
  for v2: K.HostReg
  for caller: Nat
  {K.binding_target_for_unowned(K.RegCons{v0, v1, v2}, caller) == K.BindDrop{} : K.BindingTarget}
def back_binding_target_for_unowned_2(v0, v1, v2, caller):
  {==}

law back_binding_target_for_lookup_1:
  for v0: Nat
  for reg: K.HostReg
  for caller: Nat
  {K.binding_target_for_lookup(K.OwnerSome{v0}, reg, caller) == K.BindToOwner{v0} : K.BindingTarget}
def back_binding_target_for_lookup_1(v0, reg, caller):
  {==}

law back_binding_target_for_lookup_2:
  for reg: K.HostReg
  for caller: Nat
  {K.binding_target_for_lookup(K.OwnerNone{}, reg, caller) == K.binding_target_for_unowned(reg, caller) : K.BindingTarget}
def back_binding_target_for_lookup_2(reg, caller):
  {==}

law back_decide_host_binding_target_1:
  for reg: K.HostReg
  for sid: Nat
  for caller: Nat
  {K.decide_host_binding_target(reg, sid, caller) == K.binding_target_for_lookup(K.lookup_session_owner(reg, sid), reg, caller) : K.BindingTarget}
def back_decide_host_binding_target_1(reg, sid, caller):
  {==}

law back_host_event_is_shutdown_of_1:
  for v0: Nat
  for v1: Nat
  for target_owner: Nat
  {K.host_event_is_shutdown_of(K.HostRegister{v0, v1}, target_owner) == False{} : Bool}
def back_host_event_is_shutdown_of_1(v0, v1, target_owner):
  {==}

law back_host_event_is_shutdown_of_2:
  for v0: Nat
  for v1: Nat
  for target_owner: Nat
  {K.host_event_is_shutdown_of(K.HostClaim{v0, v1}, target_owner) == False{} : Bool}
def back_host_event_is_shutdown_of_2(v0, v1, target_owner):
  {==}

law back_host_event_is_shutdown_of_3:
  for v0: Nat
  for target_owner: Nat
  {K.host_event_is_shutdown_of(K.HostShutdown{v0}, target_owner) == Nat.is_eq(v0, target_owner) : Bool}
def back_host_event_is_shutdown_of_3(v0, target_owner):
  {==}

law back_host_history_avoids_shutdown_1:
  for target_owner: Nat
  {K.host_history_avoids_shutdown(K.HistNil{}, target_owner) == True{} : Bool}
def back_host_history_avoids_shutdown_1(target_owner):
  {==}

law back_host_history_avoids_shutdown_2:
  for v0: K.HostEvent
  for v1: K.HostHistory
  for target_owner: Nat
  {K.host_history_avoids_shutdown(K.HistCons{v0, v1}, target_owner) == Bool.and(Bool.not(K.host_event_is_shutdown_of(v0, target_owner)), K.host_history_avoids_shutdown(v1, target_owner)) : Bool}
def back_host_history_avoids_shutdown_2(v0, v1, target_owner):
  {==}

law back_is_delta_decision_1:
  {L.is_delta_decision(K.ContDeltaIdle{}) == True{} : Bool}
def back_is_delta_decision_1():
  {==}

law back_is_delta_decision_2:
  {L.is_delta_decision(K.ContResume{}) == False{} : Bool}
def back_is_delta_decision_2():
  {==}

law back_is_delta_decision_3:
  {L.is_delta_decision(K.ContFreshSpawn{}) == False{} : Bool}
def back_is_delta_decision_3():
  {==}

law back_is_delta_decision_4:
  {L.is_delta_decision(K.ContBusyError{}) == False{} : Bool}
def back_is_delta_decision_4():
  {==}

law back_is_idle_phase_1:
  {L.is_idle_phase(K.PhaseIdle{}) == True{} : Bool}
def back_is_idle_phase_1():
  {==}

law back_is_idle_phase_2:
  {L.is_idle_phase(K.PhaseStarting{}) == False{} : Bool}
def back_is_idle_phase_2():
  {==}

law back_is_idle_phase_3:
  {L.is_idle_phase(K.PhaseActive{}) == False{} : Bool}
def back_is_idle_phase_3():
  {==}

law back_is_idle_phase_4:
  {L.is_idle_phase(K.PhaseParked{}) == False{} : Bool}
def back_is_idle_phase_4():
  {==}

law back_is_idle_phase_5:
  {L.is_idle_phase(K.PhaseDetaching{}) == False{} : Bool}
def back_is_idle_phase_5():
  {==}

law back_is_idle_phase_6:
  {L.is_idle_phase(K.PhaseDetachedReady{}) == False{} : Bool}
def back_is_idle_phase_6():
  {==}

law back_is_idle_phase_7:
  {L.is_idle_phase(K.PhaseClosed{}) == False{} : Bool}
def back_is_idle_phase_7():
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_b2r_size_BranchList() -> List<&2, Eq>:
  [Eq{Ap{Nm{"b2r_size_BranchList"}, Nm{"BranchNil"}}, Nu{"1"}}, Eq{Ap{Nm{"b2r_size_BranchList"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"_"}}, Nm{"child1"}}}}, Op{"+", Nu{"1"}, Pa{Ap{Nm{"b2r_size_BranchList"}, Nm{"child1"}}}}}]

def d_b2r_size_HostReg() -> List<&2, Eq>:
  [Eq{Ap{Nm{"b2r_size_HostReg"}, Nm{"RegNil"}}, Nu{"1"}}, Eq{Ap{Nm{"b2r_size_HostReg"}, Pa{Ap{Ap{Ap{Nm{"RegCons"}, Nm{"_"}}, Nm{"_"}}, Nm{"child2"}}}}, Op{"+", Nu{"1"}, Pa{Ap{Nm{"b2r_size_HostReg"}, Nm{"child2"}}}}}]

def d_b2r_size_HostHistory() -> List<&2, Eq>:
  [Eq{Ap{Nm{"b2r_size_HostHistory"}, Nm{"HistNil"}}, Nu{"1"}}, Eq{Ap{Nm{"b2r_size_HostHistory"}, Pa{Ap{Ap{Nm{"HistCons"}, Nm{"_"}}, Nm{"child1"}}}}, Op{"+", Nu{"1"}, Pa{Ap{Nm{"b2r_size_HostHistory"}, Nm{"child1"}}}}}]

def d_can_dispatch_prompt() -> List<&2, Eq>:
  [Eq{Ap{Nm{"can_dispatch_prompt"}, Nm{"phase"}}, Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseIdle", [], Nm{"true"}, Ar{"PhaseDetachedReady", [], Nm{"true"}, Ar{"PhaseStarting", [], Nm{"false"}, Ar{"PhaseActive", [], Nm{"false"}, Ar{"PhaseParked", [], Nm{"false"}, Ar{"PhaseDetaching", [], Nm{"false"}, Ar{"PhaseClosed", [], Nm{"false"}, No{}}}}}}}}}}}]

def d_turn_transition_allowed() -> List<&2, Eq>:
  [Eq{Ap{Nm{"turn_transition_allowed"}, Nm{"res"}}, Pa{El{Pa{Nm{"res"}}, Ar{"MkTurnTransition", ["b2r_local1", "b2r_local2", "b2r_local3"], Nm{"b2r_local1"}, No{}}}}}]

def d_turn_transition_active() -> List<&2, Eq>:
  [Eq{Ap{Nm{"turn_transition_active"}, Nm{"res"}}, Pa{El{Pa{Nm{"res"}}, Ar{"MkTurnTransition", ["b2r_local4", "b2r_local5", "b2r_local6"], Nm{"b2r_local6"}, No{}}}}}]

def d_step_turn_ev() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"step_turn_ev"}, Nm{"ev"}}, Nm{"phase"}}, Pa{El{Pa{Nm{"ev"}}, Ar{"TurnBeginDispatch", [], Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseIdle", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"true"}}}, Pa{Nm{"PhaseActive"}}}, Pa{Nm{"true"}}}}, Ar{"PhaseDetachedReady", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"true"}}}, Pa{Nm{"PhaseActive"}}}, Pa{Nm{"true"}}}}, Ar{"PhaseStarting", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseStarting"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseActive", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseActive"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseParked", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseParked"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseDetaching", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseDetaching"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseClosed", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseClosed"}}}, Pa{Nm{"false"}}}}, No{}}}}}}}}}}, Ar{"TurnResumeParked", [], Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseParked", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"true"}}}, Pa{Nm{"PhaseParked"}}}, Pa{Nm{"true"}}}}, Ar{"PhaseIdle", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseIdle"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseStarting", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseStarting"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseActive", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseActive"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseDetaching", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseDetaching"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseDetachedReady", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseDetachedReady"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseClosed", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseClosed"}}}, Pa{Nm{"false"}}}}, No{}}}}}}}}}}, Ar{"TurnEndOrCancel", [], Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseActive", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseIdle"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseParked", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseIdle"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseIdle", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseIdle"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseStarting", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseStarting"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseDetaching", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseDetaching"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseDetachedReady", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseDetachedReady"}}}, Pa{Nm{"false"}}}}, Ar{"PhaseClosed", [], Pa{Ap{Ap{Ap{Nm{"MkTurnTransition"}, Pa{Nm{"false"}}}, Pa{Nm{"PhaseClosed"}}}, Pa{Nm{"false"}}}}, No{}}}}}}}}}}, No{}}}}}}}]

def d_step_turn_phase() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"step_turn_phase"}, Nm{"phase"}}, Nm{"ev"}}, Pa{Ap{Ap{Nm{"step_turn_ev"}, Pa{Nm{"ev"}}}, Pa{Nm{"phase"}}}}}]

def d_decide_continuity() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"decide_continuity"}, Nm{"phase"}}, Nm{"has_binding"}}, Nm{"history_matches"}}, Nm{"is_new_branch"}}, Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseIdle", [], Pa{Le{"b2r_local10", None{}, Pa{Op{"&&", Pa{Nm{"has_binding"}}, Pa{Pa{Op{"&&", Pa{Nm{"history_matches"}}, Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"is_new_branch"}}}}}}}}}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local10"}}}, Pa{Nm{"ContDeltaIdle"}}}, Pa{Nm{"ContFreshSpawn"}}}}}}, Ar{"PhaseDetachedReady", [], Nm{"ContResume"}, Ar{"PhaseClosed", [], Nm{"ContFreshSpawn"}, Ar{"PhaseStarting", [], Nm{"ContBusyError"}, Ar{"PhaseActive", [], Nm{"ContBusyError"}, Ar{"PhaseParked", [], Nm{"ContBusyError"}, Ar{"PhaseDetaching", [], Nm{"ContBusyError"}, No{}}}}}}}}}}}]

def d_decide_tool_resolution() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"decide_tool_resolution"}, Nm{"mix"}}, Nm{"tools_changed"}}, Nm{"controls_changed"}}, Nm{"system_prompt_changed"}}, Pa{El{Pa{Nm{"mix"}}, Ar{"MixNone", [], Nm{"ResNoOp"}, Ar{"MixAllDetached", [], Nm{"ResReplyDetached"}, Ar{"MixPartial", [], Nm{"ResDetachFirst"}, Ar{"MixAllParked", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"||", Pa{Nm{"tools_changed"}}, Pa{Nm{"controls_changed"}}}}}}, Pa{Nm{"ResDetachFirst"}}}, Pa{Nm{"ResReplyParked"}}}}, No{}}}}}}}}]

def d_step_call_ev() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"step_call_ev"}, Nm{"ev"}}, Nm{"st"}}, Pa{El{Pa{Nm{"ev"}}, Ar{"EvReset", [], Nm{"CallQueued"}, Ar{"EvClaim", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallQueued", [], Nm{"CallActive"}, Ar{"CallActive", [], Nm{"CallActive"}, Ar{"CallParked", [], Nm{"CallParked"}, Ar{"CallDetaching", ["aborted_0"], Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted_0"}}}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, Ar{"EvPark", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallActive", [], Nm{"CallParked"}, Ar{"CallQueued", [], Nm{"CallQueued"}, Ar{"CallParked", [], Nm{"CallParked"}, Ar{"CallDetaching", ["aborted_0"], Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted_0"}}}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, Ar{"EvBeginDetach", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallQueued", [], Pa{Ap{Nm{"CallDetaching"}, Pa{Nm{"false"}}}}, Ar{"CallActive", [], Pa{Ap{Nm{"CallDetaching"}, Pa{Nm{"false"}}}}, Ar{"CallParked", [], Pa{Ap{Nm{"CallDetaching"}, Pa{Nm{"false"}}}}, Ar{"CallDetaching", ["aborted_0"], Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted_0"}}}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, Ar{"EvAbort", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallDetaching", ["b2r_local15"], Pa{Ap{Nm{"CallDetaching"}, Pa{Nm{"true"}}}}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallQueued", [], Nm{"CallAborted"}, Ar{"CallActive", [], Nm{"CallAborted"}, Ar{"CallParked", [], Nm{"CallAborted"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, Ar{"EvFinishDetach", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallDetaching", ["b2r_local17"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"b2r_local17"}}}, Pa{Nm{"CallAborted"}}}, Pa{Nm{"CallDetached"}}}}, Ar{"CallQueued", [], Nm{"CallQueued"}, Ar{"CallActive", [], Nm{"CallActive"}, Ar{"CallParked", [], Nm{"CallParked"}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, Ar{"EvComplete", [], Pa{El{Pa{Nm{"st"}}, Ar{"CallActive", [], Nm{"CallDetached"}, Ar{"CallParked", [], Nm{"CallDetached"}, Ar{"CallQueued", [], Nm{"CallQueued"}, Ar{"CallDetaching", ["aborted_0"], Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted_0"}}}, Ar{"CallDetached", [], Nm{"CallDetached"}, Ar{"CallAborted", [], Nm{"CallAborted"}, No{}}}}}}}}}, No{}}}}}}}}}}}]

def d_step_call_state() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"step_call_state"}, Nm{"st"}}, Nm{"ev"}}, Pa{Ap{Ap{Nm{"step_call_ev"}, Pa{Nm{"ev"}}}, Pa{Nm{"st"}}}}}]

def d_call_is_detached_visible() -> List<&2, Eq>:
  [Eq{Ap{Nm{"call_is_detached_visible"}, Nm{"st"}}, Pa{El{Pa{Nm{"st"}}, Ar{"CallDetached", [], Nm{"true"}, Ar{"CallAborted", [], Nm{"true"}, Ar{"CallQueued", [], Nm{"false"}, Ar{"CallActive", [], Nm{"false"}, Ar{"CallParked", [], Nm{"false"}, Ar{"CallDetaching", ["aborted_0"], Nm{"false"}, No{}}}}}}}}}}]

def d_scan_newest_binding() -> List<&2, Eq>:
  [Eq{Ap{Nm{"scan_newest_binding"}, Nm{"BranchNil"}}, Nm{"BindNone"}}, Eq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrNone"}}, Nm{"b2r_local22"}}}}, Pa{Ap{Nm{"scan_newest_binding"}, Pa{Nm{"b2r_local22"}}}}}, Eq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrBindingValid"}}, Nm{"b2r_local22"}}}}, Nm{"BindFound"}}, Eq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrBindingCorrupt"}}, Nm{"b2r_local22"}}}}, Nm{"BindNone"}}, Eq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrCompaction"}}, Nm{"b2r_local22"}}}}, Nm{"BindNone"}}]

def d_is_evictable() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"is_evictable"}, Nm{"phase"}}, Nm{"has_pending_tools"}}, Pa{El{Pa{Nm{"phase"}}, Ar{"PhaseIdle", [], Pa{Ap{Nm{"not"}, Pa{Nm{"has_pending_tools"}}}}, Ar{"PhaseStarting", [], Nm{"false"}, Ar{"PhaseActive", [], Nm{"false"}, Ar{"PhaseParked", [], Nm{"false"}, Ar{"PhaseDetaching", [], Nm{"false"}, Ar{"PhaseDetachedReady", [], Nm{"false"}, Ar{"PhaseClosed", [], Nm{"false"}, No{}}}}}}}}}}}]

def d_decide_workspace_remove() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_remove"}, Nm{"expected_gen"}}, Nm{"current_gen"}}, Nm{"has_live_owner"}}, Nm{"in_use"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"expected_gen"}}}, Pa{Nm{"current_gen"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"has_live_owner"}}}, Pa{Nm{"PreserveLiveOwner"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"in_use"}}}, Pa{Nm{"PreserveInUse"}}}, Pa{Nm{"RemoveNow"}}}}}}}}}, Pa{Nm{"PreserveGenMismatch"}}}}}]

def d_decide_workspace_prune() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_prune"}, Nm{"expected_gen"}}, Nm{"current_gen"}}, Nm{"has_live_owner"}}, Nm{"is_expired"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"expected_gen"}}}, Pa{Nm{"current_gen"}}}}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"has_live_owner"}}}, Pa{Nm{"PreserveLiveOwner"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"is_expired"}}}, Pa{Nm{"RemoveNow"}}}, Pa{Nm{"PreserveInUse"}}}}}}}}}, Pa{Nm{"PreserveGenMismatch"}}}}}]

def d_bridge_stop_check() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"bridge_stop_check"}, Nm{"is_running"}}, Nm{"active_leases"}}, Nm{"has_pending_io"}}, Pa{El{Pa{Nm{"is_running"}}, Ar{"false", [], Nm{"KeepBridge"}, Ar{"true", [], Pa{El{Pa{Nm{"active_leases"}}, Ar{"zero", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Nm{"has_pending_io"}}}, Pa{Nm{"KeepBridge"}}}, Pa{Nm{"StopBridge"}}}}, Ar{"suc", ["b2r_local24"], Nm{"KeepBridge"}, No{}}}}}, No{}}}}}}]

def d_decide_bridge_stop_if_idle() -> List<&2, Eq>:
  [Eq{Ap{Nm{"decide_bridge_stop_if_idle"}, Nm{"st"}}, Pa{El{Pa{Nm{"st"}}, Ar{"MkBridgeState", ["b2r_local25", "b2r_local26", "b2r_local27"], Pa{Ap{Ap{Ap{Nm{"bridge_stop_check"}, Pa{Nm{"b2r_local25"}}}, Pa{Nm{"b2r_local26"}}}, Pa{Nm{"b2r_local27"}}}}, No{}}}}}]

def d_lookup_session_owner() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"RegNil"}}, Nm{"sid"}}, Nm{"OwnerNone"}}, Eq{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Ap{Ap{Ap{Nm{"RegCons"}, Nm{"b2r_local28"}}, Nm{"b2r_local29"}}, Nm{"b2r_local30"}}}}, Nm{"sid"}}, Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local28"}}}, Pa{Nm{"sid"}}}}}}, Pa{Pa{Ap{Nm{"OwnerSome"}, Pa{Nm{"b2r_local29"}}}}}}, Pa{Pa{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Nm{"b2r_local30"}}}, Pa{Nm{"sid"}}}}}}}}]

def d_remove_owner_step() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"remove_owner_step"}, Nm{"eq"}}, Nm{"session"}}, Nm{"owner"}}, Nm{"rest"}}, Pa{El{Pa{Nm{"eq"}}, Ar{"true", [], Nm{"rest"}, Ar{"false", [], Pa{Ap{Ap{Ap{Nm{"RegCons"}, Pa{Nm{"session"}}}, Pa{Nm{"owner"}}}, Pa{Nm{"rest"}}}}, No{}}}}}}]

def d_remove_owner_sessions() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"remove_owner_sessions"}, Nm{"RegNil"}}, Nm{"closing_owner"}}, Nm{"RegNil"}}, Eq{Ap{Ap{Nm{"remove_owner_sessions"}, Pa{Ap{Ap{Ap{Nm{"RegCons"}, Nm{"b2r_local31"}}, Nm{"b2r_local32"}}, Nm{"b2r_local33"}}}}, Nm{"closing_owner"}}, Pa{Ap{Ap{Ap{Ap{Nm{"remove_owner_step"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local32"}}}, Pa{Nm{"closing_owner"}}}}}}, Pa{Nm{"b2r_local31"}}}, Pa{Nm{"b2r_local32"}}}, Pa{Pa{Ap{Ap{Nm{"remove_owner_sessions"}, Pa{Nm{"b2r_local33"}}}, Pa{Nm{"closing_owner"}}}}}}}}]

def d_register_with_lookup() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"register_with_lookup"}, Nm{"lk"}}, Nm{"reg"}}, Nm{"sid"}}, Nm{"owner"}}, Pa{El{Pa{Nm{"lk"}}, Ar{"OwnerNone", [], Pa{Ap{Ap{Ap{Nm{"RegCons"}, Pa{Nm{"sid"}}}, Pa{Nm{"owner"}}}, Pa{Nm{"reg"}}}}, Ar{"OwnerSome", ["b2r_local34"], Nm{"reg"}, No{}}}}}}]

def d_register_if_unowned() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"register_if_unowned"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"owner"}}, Pa{Ap{Ap{Ap{Ap{Nm{"register_with_lookup"}, Pa{Pa{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Nm{"reg"}}}, Pa{Nm{"sid"}}}}}}, Pa{Nm{"reg"}}}, Pa{Nm{"sid"}}}, Pa{Nm{"owner"}}}}}]

def d_step_host_event() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"step_host_event"}, Nm{"reg"}}, Nm{"ev"}}, Pa{El{Pa{Nm{"ev"}}, Ar{"HostRegister", ["b2r_local35", "b2r_local36"], Pa{Ap{Ap{Ap{Nm{"register_if_unowned"}, Pa{Nm{"reg"}}}, Pa{Nm{"b2r_local35"}}}, Pa{Nm{"b2r_local36"}}}}, Ar{"HostClaim", ["b2r_local37", "b2r_local38"], Pa{Ap{Ap{Ap{Nm{"register_if_unowned"}, Pa{Nm{"reg"}}}, Pa{Nm{"b2r_local37"}}}, Pa{Nm{"b2r_local38"}}}}, Ar{"HostShutdown", ["b2r_local39"], Pa{Ap{Ap{Nm{"remove_owner_sessions"}, Pa{Nm{"reg"}}}, Pa{Nm{"b2r_local39"}}}}, No{}}}}}}}]

def d_replay_host_history_on() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"replay_host_history_on"}, Nm{"HistNil"}}, Nm{"base"}}, Nm{"base"}}, Eq{Ap{Ap{Nm{"replay_host_history_on"}, Pa{Ap{Ap{Nm{"HistCons"}, Nm{"b2r_local40"}}, Nm{"b2r_local41"}}}}, Nm{"base"}}, Pa{Ap{Ap{Nm{"step_host_event"}, Pa{Pa{Ap{Ap{Nm{"replay_host_history_on"}, Pa{Nm{"b2r_local41"}}}, Pa{Nm{"base"}}}}}}, Pa{Nm{"b2r_local40"}}}}}]

def d_replay_host_history() -> List<&2, Eq>:
  [Eq{Ap{Nm{"replay_host_history"}, Nm{"hist"}}, Pa{Ap{Ap{Nm{"replay_host_history_on"}, Pa{Nm{"hist"}}}, Pa{Nm{"RegNil"}}}}}]

def d_allows_claim_for_lookup() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"allows_claim_for_lookup"}, Nm{"lk"}}, Nm{"caller"}}, Pa{El{Pa{Nm{"lk"}}, Ar{"OwnerNone", [], Nm{"ClaimAllow"}, Ar{"OwnerSome", ["b2r_local42"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local42"}}}, Pa{Nm{"caller"}}}}}}, Pa{Nm{"ClaimAllow"}}}, Pa{Nm{"ClaimDeny"}}}}, No{}}}}}}]

def d_host_allows_claim() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"host_allows_claim"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"caller"}}, Pa{Ap{Ap{Nm{"allows_claim_for_lookup"}, Pa{Pa{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Nm{"reg"}}}, Pa{Nm{"sid"}}}}}}, Pa{Nm{"caller"}}}}}]

def d_closes_for_lookup() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"closes_for_lookup"}, Nm{"lk"}}, Nm{"closing_owner"}}, Pa{El{Pa{Nm{"lk"}}, Ar{"OwnerNone", [], Nm{"KeepSession"}, Ar{"OwnerSome", ["b2r_local43"], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local43"}}}, Pa{Nm{"closing_owner"}}}}}}, Pa{Nm{"CloseSession"}}}, Pa{Nm{"KeepSession"}}}}, No{}}}}}}]

def d_host_session_closes_on_shutdown() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"host_session_closes_on_shutdown"}, Nm{"reg"}}, Nm{"closing_owner"}}, Nm{"sid"}}, Pa{Ap{Ap{Nm{"closes_for_lookup"}, Pa{Pa{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Nm{"reg"}}}, Pa{Nm{"sid"}}}}}}, Pa{Nm{"closing_owner"}}}}}]

def d_binding_target_for_unowned() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"binding_target_for_unowned"}, Nm{"reg"}}, Nm{"caller"}}, Pa{El{Pa{Nm{"reg"}}, Ar{"RegNil", [], Pa{Ap{Nm{"BindToOwner"}, Pa{Nm{"caller"}}}}, Ar{"RegCons", ["b2r_local44", "b2r_local45", "b2r_local46"], Nm{"BindDrop"}, No{}}}}}}]

def d_binding_target_for_lookup() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"binding_target_for_lookup"}, Nm{"lk"}}, Nm{"reg"}}, Nm{"caller"}}, Pa{El{Pa{Nm{"lk"}}, Ar{"OwnerSome", ["b2r_local47"], Pa{Ap{Nm{"BindToOwner"}, Pa{Nm{"b2r_local47"}}}}, Ar{"OwnerNone", [], Pa{Ap{Ap{Nm{"binding_target_for_unowned"}, Pa{Nm{"reg"}}}, Pa{Nm{"caller"}}}}, No{}}}}}}]

def d_decide_host_binding_target() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"decide_host_binding_target"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"caller"}}, Pa{Ap{Ap{Ap{Nm{"binding_target_for_lookup"}, Pa{Pa{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Nm{"reg"}}}, Pa{Nm{"sid"}}}}}}, Pa{Nm{"reg"}}}, Pa{Nm{"caller"}}}}}]

def d_host_event_is_shutdown_of() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"host_event_is_shutdown_of"}, Nm{"ev"}}, Nm{"target_owner"}}, Pa{El{Pa{Nm{"ev"}}, Ar{"HostRegister", ["b2r_local48", "b2r_local49"], Nm{"false"}, Ar{"HostClaim", ["b2r_local50", "b2r_local51"], Nm{"false"}, Ar{"HostShutdown", ["b2r_local52"], Pa{Ap{Ap{Nm{"eqb"}, Pa{Nm{"b2r_local52"}}}, Pa{Nm{"target_owner"}}}}, No{}}}}}}}]

def d_host_history_avoids_shutdown() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"host_history_avoids_shutdown"}, Nm{"HistNil"}}, Nm{"target_owner"}}, Nm{"true"}}, Eq{Ap{Ap{Nm{"host_history_avoids_shutdown"}, Pa{Ap{Ap{Nm{"HistCons"}, Nm{"b2r_local53"}}, Nm{"b2r_local54"}}}}, Nm{"target_owner"}}, Pa{Op{"&&", Pa{Pa{Ap{Nm{"not"}, Pa{Pa{Ap{Ap{Nm{"host_event_is_shutdown_of"}, Pa{Nm{"b2r_local53"}}}, Pa{Nm{"target_owner"}}}}}}}}, Pa{Pa{Ap{Ap{Nm{"host_history_avoids_shutdown"}, Pa{Nm{"b2r_local54"}}}, Pa{Nm{"target_owner"}}}}}}}}]

def d_is_delta_decision() -> List<&2, Eq>:
  [Eq{Ap{Nm{"is_delta_decision"}, Nm{"d"}}, Pa{El{Pa{Nm{"d"}}, Ar{"ContDeltaIdle", [], Nm{"true"}, Ar{"ContResume", [], Nm{"false"}, Ar{"ContFreshSpawn", [], Nm{"false"}, Ar{"ContBusyError", [], Nm{"false"}, No{}}}}}}}}]

def d_is_idle_phase() -> List<&2, Eq>:
  [Eq{Ap{Nm{"is_idle_phase"}, Nm{"p"}}, Pa{El{Pa{Nm{"p"}}, Ar{"PhaseIdle", [], Nm{"true"}, Ar{"PhaseStarting", [], Nm{"false"}, Ar{"PhaseActive", [], Nm{"false"}, Ar{"PhaseParked", [], Nm{"false"}, Ar{"PhaseDetaching", [], Nm{"false"}, Ar{"PhaseDetachedReady", [], Nm{"false"}, Ar{"PhaseClosed", [], Nm{"false"}, No{}}}}}}}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}, ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"SessPhase", [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}]}},
    IData{DataDecl{"TurnTransitionResult", [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}]}},
    IData{DataDecl{"TurnTransitionEvent", [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}]}},
    IData{DataDecl{"ContDecision", [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}]}},
    IData{DataDecl{"PendingMix", [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}]}},
    IData{DataDecl{"ToolResAction", [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}]}},
    IData{DataDecl{"CallEvent", [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}]}},
    IData{DataDecl{"CallState", [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}]}},
    IData{DataDecl{"BranchEntryKind", [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}]}},
    IData{DataDecl{"BranchList", [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}]}},
    IData{DataDecl{"BindLookup", [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}]}},
    IData{DataDecl{"CleanupDecision", [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}]}},
    IData{DataDecl{"BridgeStopDecision", [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}]}},
    IData{DataDecl{"BridgeState", [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}]}},
    IData{DataDecl{"HostReg", [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}]}},
    IData{DataDecl{"OwnerLookup", [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}]}},
    IData{DataDecl{"HostEvent", [CtorDecl{"HostRegister", ["ℕ", "ℕ"], "HostEvent"}, CtorDecl{"HostClaim", ["ℕ", "ℕ"], "HostEvent"}, CtorDecl{"HostShutdown", ["ℕ"], "HostEvent"}]}},
    IData{DataDecl{"HostHistory", [CtorDecl{"HistNil", [], "HostHistory"}, CtorDecl{"HistCons", ["HostEvent", "HostHistory"], "HostHistory"}]}},
    IData{DataDecl{"ClaimDecision", [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}]}},
    IData{DataDecl{"ShutdownAction", [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}]}},
    IData{DataDecl{"BindingTarget", [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}]}},
    IDef{DefDecl{KAbbrev{}, "b2r_size_BranchList", ["BranchList", "ℕ"], d_b2r_size_BranchList()}},
    IDef{DefDecl{KAbbrev{}, "b2r_size_HostReg", ["HostReg", "ℕ"], d_b2r_size_HostReg()}},
    IDef{DefDecl{KAbbrev{}, "b2r_size_HostHistory", ["HostHistory", "ℕ"], d_b2r_size_HostHistory()}},
    IDef{DefDecl{KUnfoldable{}, "can_dispatch_prompt", ["SessPhase", "Bool"], d_can_dispatch_prompt()}},
    IDef{DefDecl{KUnfoldable{}, "turn_transition_allowed", ["TurnTransitionResult", "Bool"], d_turn_transition_allowed()}},
    IDef{DefDecl{KUnfoldable{}, "turn_transition_active", ["TurnTransitionResult", "Bool"], d_turn_transition_active()}},
    IDef{DefDecl{KUnfoldable{}, "step_turn_ev", ["TurnTransitionEvent", "SessPhase", "TurnTransitionResult"], d_step_turn_ev()}},
    IDef{DefDecl{KUnfoldable{}, "step_turn_phase", ["SessPhase", "TurnTransitionEvent", "TurnTransitionResult"], d_step_turn_phase()}},
    IDef{DefDecl{KUnfoldable{}, "decide_continuity", ["SessPhase", "Bool", "Bool", "Bool", "ContDecision"], d_decide_continuity()}},
    IDef{DefDecl{KUnfoldable{}, "decide_tool_resolution", ["PendingMix", "Bool", "Bool", "Bool", "ToolResAction"], d_decide_tool_resolution()}},
    IDef{DefDecl{KUnfoldable{}, "step_call_ev", ["CallEvent", "CallState", "CallState"], d_step_call_ev()}},
    IDef{DefDecl{KUnfoldable{}, "step_call_state", ["CallState", "CallEvent", "CallState"], d_step_call_state()}},
    IDef{DefDecl{KUnfoldable{}, "call_is_detached_visible", ["CallState", "Bool"], d_call_is_detached_visible()}},
    IDef{DefDecl{KUnfoldable{}, "scan_newest_binding", ["BranchList", "BindLookup"], d_scan_newest_binding()}},
    IDef{DefDecl{KUnfoldable{}, "is_evictable", ["SessPhase", "Bool", "Bool"], d_is_evictable()}},
    IDef{DefDecl{KUnfoldable{}, "decide_workspace_remove", ["ℕ", "ℕ", "Bool", "Bool", "CleanupDecision"], d_decide_workspace_remove()}},
    IDef{DefDecl{KUnfoldable{}, "decide_workspace_prune", ["ℕ", "ℕ", "Bool", "Bool", "CleanupDecision"], d_decide_workspace_prune()}},
    IDef{DefDecl{KUnfoldable{}, "bridge_stop_check", ["Bool", "ℕ", "Bool", "BridgeStopDecision"], d_bridge_stop_check()}},
    IDef{DefDecl{KUnfoldable{}, "decide_bridge_stop_if_idle", ["BridgeState", "BridgeStopDecision"], d_decide_bridge_stop_if_idle()}},
    IDef{DefDecl{KUnfoldable{}, "lookup_session_owner", ["HostReg", "ℕ", "OwnerLookup"], d_lookup_session_owner()}},
    IDef{DefDecl{KUnfoldable{}, "remove_owner_step", ["Bool", "ℕ", "ℕ", "HostReg", "HostReg"], d_remove_owner_step()}},
    IDef{DefDecl{KUnfoldable{}, "remove_owner_sessions", ["HostReg", "ℕ", "HostReg"], d_remove_owner_sessions()}},
    IDef{DefDecl{KUnfoldable{}, "register_with_lookup", ["OwnerLookup", "HostReg", "ℕ", "ℕ", "HostReg"], d_register_with_lookup()}},
    IDef{DefDecl{KUnfoldable{}, "register_if_unowned", ["HostReg", "ℕ", "ℕ", "HostReg"], d_register_if_unowned()}},
    IDef{DefDecl{KUnfoldable{}, "step_host_event", ["HostReg", "HostEvent", "HostReg"], d_step_host_event()}},
    IDef{DefDecl{KUnfoldable{}, "replay_host_history_on", ["HostHistory", "HostReg", "HostReg"], d_replay_host_history_on()}},
    IDef{DefDecl{KUnfoldable{}, "replay_host_history", ["HostHistory", "HostReg"], d_replay_host_history()}},
    IDef{DefDecl{KUnfoldable{}, "allows_claim_for_lookup", ["OwnerLookup", "ℕ", "ClaimDecision"], d_allows_claim_for_lookup()}},
    IDef{DefDecl{KUnfoldable{}, "host_allows_claim", ["HostReg", "ℕ", "ℕ", "ClaimDecision"], d_host_allows_claim()}},
    IDef{DefDecl{KUnfoldable{}, "closes_for_lookup", ["OwnerLookup", "ℕ", "ShutdownAction"], d_closes_for_lookup()}},
    IDef{DefDecl{KUnfoldable{}, "host_session_closes_on_shutdown", ["HostReg", "ℕ", "ℕ", "ShutdownAction"], d_host_session_closes_on_shutdown()}},
    IDef{DefDecl{KUnfoldable{}, "binding_target_for_unowned", ["HostReg", "ℕ", "BindingTarget"], d_binding_target_for_unowned()}},
    IDef{DefDecl{KUnfoldable{}, "binding_target_for_lookup", ["OwnerLookup", "HostReg", "ℕ", "BindingTarget"], d_binding_target_for_lookup()}},
    IDef{DefDecl{KUnfoldable{}, "decide_host_binding_target", ["HostReg", "ℕ", "ℕ", "BindingTarget"], d_decide_host_binding_target()}},
    IDef{DefDecl{KUnfoldable{}, "host_event_is_shutdown_of", ["HostEvent", "ℕ", "Bool"], d_host_event_is_shutdown_of()}},
    IDef{DefDecl{KUnfoldable{}, "host_history_avoids_shutdown", ["HostHistory", "ℕ", "Bool"], d_host_history_avoids_shutdown()}},
    IDef{DefDecl{KUnfoldable{}, "is_delta_decision", ["ContDecision", "Bool"], d_is_delta_decision()}},
    IDef{DefDecl{KUnfoldable{}, "is_idle_phase", ["SessPhase", "Bool"], d_is_idle_phase()}}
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
    ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use zero, suc", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data SessPhase : Type 0 where", "  PhaseIdle : SessPhase", "  PhaseStarting : SessPhase", "  PhaseActive : SessPhase", "  PhaseParked : SessPhase", "  PhaseDetaching : SessPhase", "  PhaseDetachedReady : SessPhase", "  PhaseClosed : SessPhase", "", "pub data TurnTransitionResult : Type 0 where", "  MkTurnTransition : Bool → SessPhase → Bool → TurnTransitionResult", "", "pub data TurnTransitionEvent : Type 0 where", "  TurnBeginDispatch : TurnTransitionEvent", "  TurnResumeParked : TurnTransitionEvent", "  TurnEndOrCancel : TurnTransitionEvent", "", "pub data ContDecision : Type 0 where", "  ContResume : ContDecision", "  ContDeltaIdle : ContDecision", "  ContFreshSpawn : ContDecision", "  ContBusyError : ContDecision", "", "pub data PendingMix : Type 0 where", "  MixNone : PendingMix", "  MixAllParked : PendingMix", "  MixAllDetached : PendingMix", "  MixPartial : PendingMix", "", "pub data ToolResAction : Type 0 where", "  ResNoOp : ToolResAction", "  ResReplyParked : ToolResAction", "  ResDetachFirst : ToolResAction", "  ResReplyDetached : ToolResAction", "", "pub data CallEvent : Type 0 where", "  EvClaim : CallEvent", "  EvPark : CallEvent", "  EvBeginDetach : CallEvent", "  EvAbort : CallEvent", "  EvFinishDetach : CallEvent", "  EvComplete : CallEvent", "  EvReset : CallEvent", "", "pub data CallState : Type 0 where", "  CallQueued : CallState", "  CallActive : CallState", "  CallParked : CallState", "  CallDetaching : Bool → CallState", "  CallDetached : CallState", "  CallAborted : CallState", "", "pub data BranchEntryKind : Type 0 where", "  BrNone : BranchEntryKind", "  BrBindingValid : BranchEntryKind", "  BrBindingCorrupt : BranchEntryKind", "  BrCompaction : BranchEntryKind", "", "pub data BranchList : Type 0 where", "  BranchNil : BranchList", "  BranchCons : BranchEntryKind → BranchList → BranchList", "", "pub data BindLookup : Type 0 where", "  BindNone : BindLookup", "  BindFound : BindLookup", "", "pub data CleanupDecision : Type 0 where", "  RemoveNow : CleanupDecision", "  PreserveLiveOwner : CleanupDecision", "  PreserveGenMismatch : CleanupDecision", "  PreserveInUse : CleanupDecision", "", "pub data BridgeStopDecision : Type 0 where", "  KeepBridge : BridgeStopDecision", "  StopBridge : BridgeStopDecision", "", "pub data BridgeState : Type 0 where", "  MkBridgeState : Bool → ℕ → Bool → BridgeState", "", "pub data HostReg : Type 0 where", "  RegNil : HostReg", "  RegCons : ℕ → ℕ → HostReg → HostReg", "", "pub data OwnerLookup : Type 0 where", "  OwnerNone : OwnerLookup", "  OwnerSome : ℕ → OwnerLookup", "", "pub data HostEvent : Type 0 where", "  HostRegister : ℕ → ℕ → HostEvent", "  HostClaim : ℕ → ℕ → HostEvent", "  HostShutdown : ℕ → HostEvent", "", "pub data HostHistory : Type 0 where", "  HistNil : HostHistory", "  HistCons : HostEvent → HostHistory → HostHistory", "", "pub data ClaimDecision : Type 0 where", "  ClaimAllow : ClaimDecision", "  ClaimDeny : ClaimDecision", "", "pub data ShutdownAction : Type 0 where", "  KeepSession : ShutdownAction", "  CloseSession : ShutdownAction", "", "pub data BindingTarget : Type 0 where", "  BindDrop : BindingTarget", "  BindToOwner : ℕ → BindingTarget", "", "abbrev pub b2r_size_BranchList : BranchList → ℕ", "b2r_size_BranchList BranchNil = 1", "b2r_size_BranchList (BranchCons _ child1) = 1 + (b2r_size_BranchList child1)", "", "abbrev pub b2r_size_HostReg : HostReg → ℕ", "b2r_size_HostReg RegNil = 1", "b2r_size_HostReg (RegCons _ _ child2) = 1 + (b2r_size_HostReg child2)", "", "abbrev pub b2r_size_HostHistory : HostHistory → ℕ", "b2r_size_HostHistory HistNil = 1", "b2r_size_HostHistory (HistCons _ child1) = 1 + (b2r_size_HostHistory child1)", "", "unfoldable pub can_dispatch_prompt : SessPhase → Bool", "can_dispatch_prompt phase = (elim (phase) [ PhaseIdle ↦ true | PhaseDetachedReady ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseClosed ↦ false ])", "", "unfoldable pub turn_transition_allowed : TurnTransitionResult → Bool", "turn_transition_allowed res = (elim (res) [ MkTurnTransition b2r_local1 b2r_local2 b2r_local3 ↦ b2r_local1 ])", "", "unfoldable pub turn_transition_active : TurnTransitionResult → Bool", "turn_transition_active res = (elim (res) [ MkTurnTransition b2r_local4 b2r_local5 b2r_local6 ↦ b2r_local6 ])", "", "unfoldable pub step_turn_ev : TurnTransitionEvent → SessPhase → TurnTransitionResult", "step_turn_ev ev phase = (elim (ev) [ TurnBeginDispatch ↦ (elim (phase) [ PhaseIdle ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseDetachedReady ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseParked) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnResumeParked ↦ (elim (phase) [ PhaseParked ↦ (MkTurnTransition (true) (PhaseParked) (true)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnEndOrCancel ↦ (elim (phase) [ PhaseActive ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) ])", "", "unfoldable pub step_turn_phase : SessPhase → TurnTransitionEvent → TurnTransitionResult", "step_turn_phase phase ev = (step_turn_ev (ev) (phase))", "", "unfoldable pub decide_continuity : SessPhase → Bool → Bool → Bool → ContDecision", "decide_continuity phase has_binding history_matches is_new_branch = (elim (phase) [ PhaseIdle ↦ (let b2r_local10 = ((has_binding) && (((history_matches) && ((not (is_new_branch)))))) in (cond (b2r_local10) (ContDeltaIdle) (ContFreshSpawn))) | PhaseDetachedReady ↦ ContResume | PhaseClosed ↦ ContFreshSpawn | PhaseStarting ↦ ContBusyError | PhaseActive ↦ ContBusyError | PhaseParked ↦ ContBusyError | PhaseDetaching ↦ ContBusyError ])", "", "unfoldable pub decide_tool_resolution : PendingMix → Bool → Bool → Bool → ToolResAction", "decide_tool_resolution mix tools_changed controls_changed system_prompt_changed = (elim (mix) [ MixNone ↦ ResNoOp | MixAllDetached ↦ ResReplyDetached | MixPartial ↦ ResDetachFirst | MixAllParked ↦ (cond (((tools_changed) || (controls_changed))) (ResDetachFirst) (ResReplyParked)) ])", "", "unfoldable pub step_call_ev : CallEvent → CallState → CallState"],
    ["step_call_ev ev st = (elim (ev) [ EvReset ↦ CallQueued | EvClaim ↦ (elim (st) [ CallQueued ↦ CallActive | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvPark ↦ (elim (st) [ CallActive ↦ CallParked | CallQueued ↦ CallQueued | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvBeginDetach ↦ (elim (st) [ CallQueued ↦ (CallDetaching (false)) | CallActive ↦ (CallDetaching (false)) | CallParked ↦ (CallDetaching (false)) | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvAbort ↦ (elim (st) [ CallDetaching b2r_local15 ↦ (CallDetaching (true)) | CallDetached ↦ CallDetached | CallQueued ↦ CallAborted | CallActive ↦ CallAborted | CallParked ↦ CallAborted | CallAborted ↦ CallAborted ]) | EvFinishDetach ↦ (elim (st) [ CallDetaching b2r_local17 ↦ (cond (b2r_local17) (CallAborted) (CallDetached)) | CallQueued ↦ CallQueued | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvComplete ↦ (elim (st) [ CallActive ↦ CallDetached | CallParked ↦ CallDetached | CallQueued ↦ CallQueued | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) ])", "", "unfoldable pub step_call_state : CallState → CallEvent → CallState", "step_call_state st ev = (step_call_ev (ev) (st))", "", "unfoldable pub call_is_detached_visible : CallState → Bool", "call_is_detached_visible st = (elim (st) [ CallDetached ↦ true | CallAborted ↦ true | CallQueued ↦ false | CallActive ↦ false | CallParked ↦ false | CallDetaching aborted_0 ↦ false ])", "", "unfoldable pub scan_newest_binding : BranchList → BindLookup", "scan_newest_binding BranchNil = BindNone", "scan_newest_binding (BranchCons BrNone b2r_local22) = (scan_newest_binding (b2r_local22))", "scan_newest_binding (BranchCons BrBindingValid b2r_local22) = BindFound", "scan_newest_binding (BranchCons BrBindingCorrupt b2r_local22) = BindNone", "scan_newest_binding (BranchCons BrCompaction b2r_local22) = BindNone", "", "unfoldable pub is_evictable : SessPhase → Bool → Bool", "is_evictable phase has_pending_tools = (elim (phase) [ PhaseIdle ↦ (not (has_pending_tools)) | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])", "", "unfoldable pub decide_workspace_remove : ℕ → ℕ → Bool → Bool → CleanupDecision", "decide_workspace_remove expected_gen current_gen has_live_owner in_use = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (in_use) (PreserveInUse) (RemoveNow))))) (PreserveGenMismatch))", "", "unfoldable pub decide_workspace_prune : ℕ → ℕ → Bool → Bool → CleanupDecision", "decide_workspace_prune expected_gen current_gen has_live_owner is_expired = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (is_expired) (RemoveNow) (PreserveInUse))))) (PreserveGenMismatch))", "", "unfoldable pub bridge_stop_check : Bool → ℕ → Bool → BridgeStopDecision", "bridge_stop_check is_running active_leases has_pending_io = (elim (is_running) [ false ↦ KeepBridge | true ↦ (elim (active_leases) [ zero ↦ (cond (has_pending_io) (KeepBridge) (StopBridge)) | suc b2r_local24 ↦ KeepBridge ]) ])", "", "unfoldable pub decide_bridge_stop_if_idle : BridgeState → BridgeStopDecision", "decide_bridge_stop_if_idle st = (elim (st) [ MkBridgeState b2r_local25 b2r_local26 b2r_local27 ↦ (bridge_stop_check (b2r_local25) (b2r_local26) (b2r_local27)) ])", "", "unfoldable pub lookup_session_owner : HostReg → ℕ → OwnerLookup", "lookup_session_owner RegNil sid = OwnerNone", "lookup_session_owner (RegCons b2r_local28 b2r_local29 b2r_local30) sid = (cond ((eqb (b2r_local28) (sid))) ((OwnerSome (b2r_local29))) ((lookup_session_owner (b2r_local30) (sid))))", "", "unfoldable pub remove_owner_step : Bool → ℕ → ℕ → HostReg → HostReg", "remove_owner_step eq session owner rest = (elim (eq) [ true ↦ rest | false ↦ (RegCons (session) (owner) (rest)) ])", "", "unfoldable pub remove_owner_sessions : HostReg → ℕ → HostReg", "remove_owner_sessions RegNil closing_owner = RegNil", "remove_owner_sessions (RegCons b2r_local31 b2r_local32 b2r_local33) closing_owner = (remove_owner_step ((eqb (b2r_local32) (closing_owner))) (b2r_local31) (b2r_local32) ((remove_owner_sessions (b2r_local33) (closing_owner))))", "", "unfoldable pub register_with_lookup : OwnerLookup → HostReg → ℕ → ℕ → HostReg", "register_with_lookup lk reg sid owner = (elim (lk) [ OwnerNone ↦ (RegCons (sid) (owner) (reg)) | OwnerSome b2r_local34 ↦ reg ])", "", "unfoldable pub register_if_unowned : HostReg → ℕ → ℕ → HostReg", "register_if_unowned reg sid owner = (register_with_lookup ((lookup_session_owner (reg) (sid))) (reg) (sid) (owner))", "", "unfoldable pub step_host_event : HostReg → HostEvent → HostReg", "step_host_event reg ev = (elim (ev) [ HostRegister b2r_local35 b2r_local36 ↦ (register_if_unowned (reg) (b2r_local35) (b2r_local36)) | HostClaim b2r_local37 b2r_local38 ↦ (register_if_unowned (reg) (b2r_local37) (b2r_local38)) | HostShutdown b2r_local39 ↦ (remove_owner_sessions (reg) (b2r_local39)) ])", "", "unfoldable pub replay_host_history_on : HostHistory → HostReg → HostReg", "replay_host_history_on HistNil base = base", "replay_host_history_on (HistCons b2r_local40 b2r_local41) base = (step_host_event ((replay_host_history_on (b2r_local41) (base))) (b2r_local40))", "", "unfoldable pub replay_host_history : HostHistory → HostReg", "replay_host_history hist = (replay_host_history_on (hist) (RegNil))", "", "unfoldable pub allows_claim_for_lookup : OwnerLookup → ℕ → ClaimDecision", "allows_claim_for_lookup lk caller = (elim (lk) [ OwnerNone ↦ ClaimAllow | OwnerSome b2r_local42 ↦ (cond ((eqb (b2r_local42) (caller))) (ClaimAllow) (ClaimDeny)) ])", "", "unfoldable pub host_allows_claim : HostReg → ℕ → ℕ → ClaimDecision", "host_allows_claim reg sid caller = (allows_claim_for_lookup ((lookup_session_owner (reg) (sid))) (caller))", "", "unfoldable pub closes_for_lookup : OwnerLookup → ℕ → ShutdownAction", "closes_for_lookup lk closing_owner = (elim (lk) [ OwnerNone ↦ KeepSession | OwnerSome b2r_local43 ↦ (cond ((eqb (b2r_local43) (closing_owner))) (CloseSession) (KeepSession)) ])", "", "unfoldable pub host_session_closes_on_shutdown : HostReg → ℕ → ℕ → ShutdownAction", "host_session_closes_on_shutdown reg closing_owner sid = (closes_for_lookup ((lookup_session_owner (reg) (sid))) (closing_owner))", "", "unfoldable pub binding_target_for_unowned : HostReg → ℕ → BindingTarget", "binding_target_for_unowned reg caller = (elim (reg) [ RegNil ↦ (BindToOwner (caller)) | RegCons b2r_local44 b2r_local45 b2r_local46 ↦ BindDrop ])", "", "unfoldable pub binding_target_for_lookup : OwnerLookup → HostReg → ℕ → BindingTarget", "binding_target_for_lookup lk reg caller = (elim (lk) [ OwnerSome b2r_local47 ↦ (BindToOwner (b2r_local47)) | OwnerNone ↦ (binding_target_for_unowned (reg) (caller)) ])", "", "unfoldable pub decide_host_binding_target : HostReg → ℕ → ℕ → BindingTarget", "decide_host_binding_target reg sid caller = (binding_target_for_lookup ((lookup_session_owner (reg) (sid))) (reg) (caller))", "", "unfoldable pub host_event_is_shutdown_of : HostEvent → ℕ → Bool", "host_event_is_shutdown_of ev target_owner = (elim (ev) [ HostRegister b2r_local48 b2r_local49 ↦ false | HostClaim b2r_local50 b2r_local51 ↦ false | HostShutdown b2r_local52 ↦ (eqb (b2r_local52) (target_owner)) ])", "", "unfoldable pub host_history_avoids_shutdown : HostHistory → ℕ → Bool", "host_history_avoids_shutdown HistNil target_owner = true", "host_history_avoids_shutdown (HistCons b2r_local53 b2r_local54) target_owner = (((not ((host_event_is_shutdown_of (b2r_local53) (target_owner))))) && ((host_history_avoids_shutdown (b2r_local54) (target_owner))))", "", "unfoldable pub is_delta_decision : ContDecision → Bool", "is_delta_decision d = (elim (d) [ ContDeltaIdle ↦ true | ContResume ↦ false | ContFreshSpawn ↦ false | ContBusyError ↦ false ])", ""],
    ["unfoldable pub is_idle_phase : SessPhase → Bool", "is_idle_phase p = (elim (p) [ PhaseIdle ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])"]
  ]

def file_text() -> {show_file(spec()) == List.concat(&2, String, file_chunks()) : List<&2, String>}:
  {==}

def file_text_chunks() -> {map_unlines(file_chunks()) == [
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\nfrom Prim.Native.Nat use zero, suc\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data SessPhase : Type 0 where\n  PhaseIdle : SessPhase\n  PhaseStarting : SessPhase\n  PhaseActive : SessPhase\n  PhaseParked : SessPhase\n  PhaseDetaching : SessPhase\n  PhaseDetachedReady : SessPhase\n  PhaseClosed : SessPhase\n\npub data TurnTransitionResult : Type 0 where\n  MkTurnTransition : Bool → SessPhase → Bool → TurnTransitionResult\n\npub data TurnTransitionEvent : Type 0 where\n  TurnBeginDispatch : TurnTransitionEvent\n  TurnResumeParked : TurnTransitionEvent\n  TurnEndOrCancel : TurnTransitionEvent\n\npub data ContDecision : Type 0 where\n  ContResume : ContDecision\n  ContDeltaIdle : ContDecision\n  ContFreshSpawn : ContDecision\n  ContBusyError : ContDecision\n\npub data PendingMix : Type 0 where\n  MixNone : PendingMix\n  MixAllParked : PendingMix\n  MixAllDetached : PendingMix\n  MixPartial : PendingMix\n\npub data ToolResAction : Type 0 where\n  ResNoOp : ToolResAction\n  ResReplyParked : ToolResAction\n  ResDetachFirst : ToolResAction\n  ResReplyDetached : ToolResAction\n\npub data CallEvent : Type 0 where\n  EvClaim : CallEvent\n  EvPark : CallEvent\n  EvBeginDetach : CallEvent\n  EvAbort : CallEvent\n  EvFinishDetach : CallEvent\n  EvComplete : CallEvent\n  EvReset : CallEvent\n\npub data CallState : Type 0 where\n  CallQueued : CallState\n  CallActive : CallState\n  CallParked : CallState\n  CallDetaching : Bool → CallState\n  CallDetached : CallState\n  CallAborted : CallState\n\npub data BranchEntryKind : Type 0 where\n  BrNone : BranchEntryKind\n  BrBindingValid : BranchEntryKind\n  BrBindingCorrupt : BranchEntryKind\n  BrCompaction : BranchEntryKind\n\npub data BranchList : Type 0 where\n  BranchNil : BranchList\n  BranchCons : BranchEntryKind → BranchList → BranchList\n\npub data BindLookup : Type 0 where\n  BindNone : BindLookup\n  BindFound : BindLookup\n\npub data CleanupDecision : Type 0 where\n  RemoveNow : CleanupDecision\n  PreserveLiveOwner : CleanupDecision\n  PreserveGenMismatch : CleanupDecision\n  PreserveInUse : CleanupDecision\n\npub data BridgeStopDecision : Type 0 where\n  KeepBridge : BridgeStopDecision\n  StopBridge : BridgeStopDecision\n\npub data BridgeState : Type 0 where\n  MkBridgeState : Bool → ℕ → Bool → BridgeState\n\npub data HostReg : Type 0 where\n  RegNil : HostReg\n  RegCons : ℕ → ℕ → HostReg → HostReg\n\npub data OwnerLookup : Type 0 where\n  OwnerNone : OwnerLookup\n  OwnerSome : ℕ → OwnerLookup\n\npub data HostEvent : Type 0 where\n  HostRegister : ℕ → ℕ → HostEvent\n  HostClaim : ℕ → ℕ → HostEvent\n  HostShutdown : ℕ → HostEvent\n\npub data HostHistory : Type 0 where\n  HistNil : HostHistory\n  HistCons : HostEvent → HostHistory → HostHistory\n\npub data ClaimDecision : Type 0 where\n  ClaimAllow : ClaimDecision\n  ClaimDeny : ClaimDecision\n\npub data ShutdownAction : Type 0 where\n  KeepSession : ShutdownAction\n  CloseSession : ShutdownAction\n\npub data BindingTarget : Type 0 where\n  BindDrop : BindingTarget\n  BindToOwner : ℕ → BindingTarget\n\nabbrev pub b2r_size_BranchList : BranchList → ℕ\nb2r_size_BranchList BranchNil = 1\nb2r_size_BranchList (BranchCons _ child1) = 1 + (b2r_size_BranchList child1)\n\nabbrev pub b2r_size_HostReg : HostReg → ℕ\nb2r_size_HostReg RegNil = 1\nb2r_size_HostReg (RegCons _ _ child2) = 1 + (b2r_size_HostReg child2)\n\nabbrev pub b2r_size_HostHistory : HostHistory → ℕ\nb2r_size_HostHistory HistNil = 1\nb2r_size_HostHistory (HistCons _ child1) = 1 + (b2r_size_HostHistory child1)\n\nunfoldable pub can_dispatch_prompt : SessPhase → Bool\ncan_dispatch_prompt phase = (elim (phase) [ PhaseIdle ↦ true | PhaseDetachedReady ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseClosed ↦ false ])\n\nunfoldable pub turn_transition_allowed : TurnTransitionResult → Bool\nturn_transition_allowed res = (elim (res) [ MkTurnTransition b2r_local1 b2r_local2 b2r_local3 ↦ b2r_local1 ])\n\nunfoldable pub turn_transition_active : TurnTransitionResult → Bool\nturn_transition_active res = (elim (res) [ MkTurnTransition b2r_local4 b2r_local5 b2r_local6 ↦ b2r_local6 ])\n\nunfoldable pub step_turn_ev : TurnTransitionEvent → SessPhase → TurnTransitionResult\nstep_turn_ev ev phase = (elim (ev) [ TurnBeginDispatch ↦ (elim (phase) [ PhaseIdle ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseDetachedReady ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseParked) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnResumeParked ↦ (elim (phase) [ PhaseParked ↦ (MkTurnTransition (true) (PhaseParked) (true)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnEndOrCancel ↦ (elim (phase) [ PhaseActive ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) ])\n\nunfoldable pub step_turn_phase : SessPhase → TurnTransitionEvent → TurnTransitionResult\nstep_turn_phase phase ev = (step_turn_ev (ev) (phase))\n\nunfoldable pub decide_continuity : SessPhase → Bool → Bool → Bool → ContDecision\ndecide_continuity phase has_binding history_matches is_new_branch = (elim (phase) [ PhaseIdle ↦ (let b2r_local10 = ((has_binding) && (((history_matches) && ((not (is_new_branch)))))) in (cond (b2r_local10) (ContDeltaIdle) (ContFreshSpawn))) | PhaseDetachedReady ↦ ContResume | PhaseClosed ↦ ContFreshSpawn | PhaseStarting ↦ ContBusyError | PhaseActive ↦ ContBusyError | PhaseParked ↦ ContBusyError | PhaseDetaching ↦ ContBusyError ])\n\nunfoldable pub decide_tool_resolution : PendingMix → Bool → Bool → Bool → ToolResAction\ndecide_tool_resolution mix tools_changed controls_changed system_prompt_changed = (elim (mix) [ MixNone ↦ ResNoOp | MixAllDetached ↦ ResReplyDetached | MixPartial ↦ ResDetachFirst | MixAllParked ↦ (cond (((tools_changed) || (controls_changed))) (ResDetachFirst) (ResReplyParked)) ])\n\nunfoldable pub step_call_ev : CallEvent → CallState → CallState\n",
    "step_call_ev ev st = (elim (ev) [ EvReset ↦ CallQueued | EvClaim ↦ (elim (st) [ CallQueued ↦ CallActive | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvPark ↦ (elim (st) [ CallActive ↦ CallParked | CallQueued ↦ CallQueued | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvBeginDetach ↦ (elim (st) [ CallQueued ↦ (CallDetaching (false)) | CallActive ↦ (CallDetaching (false)) | CallParked ↦ (CallDetaching (false)) | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvAbort ↦ (elim (st) [ CallDetaching b2r_local15 ↦ (CallDetaching (true)) | CallDetached ↦ CallDetached | CallQueued ↦ CallAborted | CallActive ↦ CallAborted | CallParked ↦ CallAborted | CallAborted ↦ CallAborted ]) | EvFinishDetach ↦ (elim (st) [ CallDetaching b2r_local17 ↦ (cond (b2r_local17) (CallAborted) (CallDetached)) | CallQueued ↦ CallQueued | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvComplete ↦ (elim (st) [ CallActive ↦ CallDetached | CallParked ↦ CallDetached | CallQueued ↦ CallQueued | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) ])\n\nunfoldable pub step_call_state : CallState → CallEvent → CallState\nstep_call_state st ev = (step_call_ev (ev) (st))\n\nunfoldable pub call_is_detached_visible : CallState → Bool\ncall_is_detached_visible st = (elim (st) [ CallDetached ↦ true | CallAborted ↦ true | CallQueued ↦ false | CallActive ↦ false | CallParked ↦ false | CallDetaching aborted_0 ↦ false ])\n\nunfoldable pub scan_newest_binding : BranchList → BindLookup\nscan_newest_binding BranchNil = BindNone\nscan_newest_binding (BranchCons BrNone b2r_local22) = (scan_newest_binding (b2r_local22))\nscan_newest_binding (BranchCons BrBindingValid b2r_local22) = BindFound\nscan_newest_binding (BranchCons BrBindingCorrupt b2r_local22) = BindNone\nscan_newest_binding (BranchCons BrCompaction b2r_local22) = BindNone\n\nunfoldable pub is_evictable : SessPhase → Bool → Bool\nis_evictable phase has_pending_tools = (elim (phase) [ PhaseIdle ↦ (not (has_pending_tools)) | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])\n\nunfoldable pub decide_workspace_remove : ℕ → ℕ → Bool → Bool → CleanupDecision\ndecide_workspace_remove expected_gen current_gen has_live_owner in_use = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (in_use) (PreserveInUse) (RemoveNow))))) (PreserveGenMismatch))\n\nunfoldable pub decide_workspace_prune : ℕ → ℕ → Bool → Bool → CleanupDecision\ndecide_workspace_prune expected_gen current_gen has_live_owner is_expired = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (is_expired) (RemoveNow) (PreserveInUse))))) (PreserveGenMismatch))\n\nunfoldable pub bridge_stop_check : Bool → ℕ → Bool → BridgeStopDecision\nbridge_stop_check is_running active_leases has_pending_io = (elim (is_running) [ false ↦ KeepBridge | true ↦ (elim (active_leases) [ zero ↦ (cond (has_pending_io) (KeepBridge) (StopBridge)) | suc b2r_local24 ↦ KeepBridge ]) ])\n\nunfoldable pub decide_bridge_stop_if_idle : BridgeState → BridgeStopDecision\ndecide_bridge_stop_if_idle st = (elim (st) [ MkBridgeState b2r_local25 b2r_local26 b2r_local27 ↦ (bridge_stop_check (b2r_local25) (b2r_local26) (b2r_local27)) ])\n\nunfoldable pub lookup_session_owner : HostReg → ℕ → OwnerLookup\nlookup_session_owner RegNil sid = OwnerNone\nlookup_session_owner (RegCons b2r_local28 b2r_local29 b2r_local30) sid = (cond ((eqb (b2r_local28) (sid))) ((OwnerSome (b2r_local29))) ((lookup_session_owner (b2r_local30) (sid))))\n\nunfoldable pub remove_owner_step : Bool → ℕ → ℕ → HostReg → HostReg\nremove_owner_step eq session owner rest = (elim (eq) [ true ↦ rest | false ↦ (RegCons (session) (owner) (rest)) ])\n\nunfoldable pub remove_owner_sessions : HostReg → ℕ → HostReg\nremove_owner_sessions RegNil closing_owner = RegNil\nremove_owner_sessions (RegCons b2r_local31 b2r_local32 b2r_local33) closing_owner = (remove_owner_step ((eqb (b2r_local32) (closing_owner))) (b2r_local31) (b2r_local32) ((remove_owner_sessions (b2r_local33) (closing_owner))))\n\nunfoldable pub register_with_lookup : OwnerLookup → HostReg → ℕ → ℕ → HostReg\nregister_with_lookup lk reg sid owner = (elim (lk) [ OwnerNone ↦ (RegCons (sid) (owner) (reg)) | OwnerSome b2r_local34 ↦ reg ])\n\nunfoldable pub register_if_unowned : HostReg → ℕ → ℕ → HostReg\nregister_if_unowned reg sid owner = (register_with_lookup ((lookup_session_owner (reg) (sid))) (reg) (sid) (owner))\n\nunfoldable pub step_host_event : HostReg → HostEvent → HostReg\nstep_host_event reg ev = (elim (ev) [ HostRegister b2r_local35 b2r_local36 ↦ (register_if_unowned (reg) (b2r_local35) (b2r_local36)) | HostClaim b2r_local37 b2r_local38 ↦ (register_if_unowned (reg) (b2r_local37) (b2r_local38)) | HostShutdown b2r_local39 ↦ (remove_owner_sessions (reg) (b2r_local39)) ])\n\nunfoldable pub replay_host_history_on : HostHistory → HostReg → HostReg\nreplay_host_history_on HistNil base = base\nreplay_host_history_on (HistCons b2r_local40 b2r_local41) base = (step_host_event ((replay_host_history_on (b2r_local41) (base))) (b2r_local40))\n\nunfoldable pub replay_host_history : HostHistory → HostReg\nreplay_host_history hist = (replay_host_history_on (hist) (RegNil))\n\nunfoldable pub allows_claim_for_lookup : OwnerLookup → ℕ → ClaimDecision\nallows_claim_for_lookup lk caller = (elim (lk) [ OwnerNone ↦ ClaimAllow | OwnerSome b2r_local42 ↦ (cond ((eqb (b2r_local42) (caller))) (ClaimAllow) (ClaimDeny)) ])\n\nunfoldable pub host_allows_claim : HostReg → ℕ → ℕ → ClaimDecision\nhost_allows_claim reg sid caller = (allows_claim_for_lookup ((lookup_session_owner (reg) (sid))) (caller))\n\nunfoldable pub closes_for_lookup : OwnerLookup → ℕ → ShutdownAction\ncloses_for_lookup lk closing_owner = (elim (lk) [ OwnerNone ↦ KeepSession | OwnerSome b2r_local43 ↦ (cond ((eqb (b2r_local43) (closing_owner))) (CloseSession) (KeepSession)) ])\n\nunfoldable pub host_session_closes_on_shutdown : HostReg → ℕ → ℕ → ShutdownAction\nhost_session_closes_on_shutdown reg closing_owner sid = (closes_for_lookup ((lookup_session_owner (reg) (sid))) (closing_owner))\n\nunfoldable pub binding_target_for_unowned : HostReg → ℕ → BindingTarget\nbinding_target_for_unowned reg caller = (elim (reg) [ RegNil ↦ (BindToOwner (caller)) | RegCons b2r_local44 b2r_local45 b2r_local46 ↦ BindDrop ])\n\nunfoldable pub binding_target_for_lookup : OwnerLookup → HostReg → ℕ → BindingTarget\nbinding_target_for_lookup lk reg caller = (elim (lk) [ OwnerSome b2r_local47 ↦ (BindToOwner (b2r_local47)) | OwnerNone ↦ (binding_target_for_unowned (reg) (caller)) ])\n\nunfoldable pub decide_host_binding_target : HostReg → ℕ → ℕ → BindingTarget\ndecide_host_binding_target reg sid caller = (binding_target_for_lookup ((lookup_session_owner (reg) (sid))) (reg) (caller))\n\nunfoldable pub host_event_is_shutdown_of : HostEvent → ℕ → Bool\nhost_event_is_shutdown_of ev target_owner = (elim (ev) [ HostRegister b2r_local48 b2r_local49 ↦ false | HostClaim b2r_local50 b2r_local51 ↦ false | HostShutdown b2r_local52 ↦ (eqb (b2r_local52) (target_owner)) ])\n\nunfoldable pub host_history_avoids_shutdown : HostHistory → ℕ → Bool\nhost_history_avoids_shutdown HistNil target_owner = true\nhost_history_avoids_shutdown (HistCons b2r_local53 b2r_local54) target_owner = (((not ((host_event_is_shutdown_of (b2r_local53) (target_owner))))) && ((host_history_avoids_shutdown (b2r_local54) (target_owner))))\n\nunfoldable pub is_delta_decision : ContDecision → Bool\nis_delta_decision d = (elim (d) [ ContDeltaIdle ↦ true | ContResume ↦ false | ContFreshSpawn ↦ false | ContBusyError ↦ false ])\n\n",
    "unfoldable pub is_idle_phase : SessPhase → Bool\nis_idle_phase p = (elim (p) [ PhaseIdle ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])\n"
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

def rg_of_go_9(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "rop"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "ound"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 84), _ => lazy_rgs(String.eq(r, "oOwner"), _ => Some{Rgs{[Whole{}], [Whole{}], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_8(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_9(c, r)

def rg_of_go_7(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_8(r), _ => None{})

def rg_of_n_6(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_7(c, r)

def rg_of_go_5(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_6(r), _ => None{})

def rg_of_n_4(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_5(c, r)

def rg_of_n_12(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "indingValid"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "indingCorrupt"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "nchNil"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "nchCons"), _ => Some{Rgs{[Free{}, Free{}], [Free{}, Free{}], Free{}}}, _ => None{}))

def rg_of_go_11(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => rg_of_n_12(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "ompaction"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 97), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_13(r), _ => None{})))

def rg_of_n_10(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_11(c, r)

def rg_of_go_3(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_4(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_10(r), _ => None{}))

def rg_of_n_2(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_3(c, r)

def rg_of_n_22(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ctive"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "borted"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_23(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "etaching"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "etached"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_21(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_lt(c, 68), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_22(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 68), _ => rg_of_n_23(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 81), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "arked"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 81), _ => lazy_rgs(String.eq(r, "ueued"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_20(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_21(c, r)

def rg_of_go_19(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_20(r), _ => None{})

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_go_17(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_18(r), _ => None{})

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_17(c, r)

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "aimAllow"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "aimDeny"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "oseSession"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_30(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_lt(c, 68), _ => lazy_rgs(U32.is_eq(c, 66), _ => lazy_rgs(String.eq(r, "usyError"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "eltaIdle"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "reshSpawn"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => lazy_rgs(String.eq(r, "esume"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_29(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_30(c, r)

def rg_of_go_28(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_29(r), _ => None{})

def rg_of_n_27(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_28(c, r)

def rg_of_go_26(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_27(r), _ => None{})

def rg_of_n_25(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_26(c, r)

def rg_of_go_15(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_16(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 111), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_24(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_25(r), _ => None{})))

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_15(c, r)

def rg_of_n_35(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "laim"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "omplete"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_34(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_lt(c, 66), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "bort"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => lazy_rgs(String.eq(r, "eginDetach"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => rg_of_n_35(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "inishDetach"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "ark"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => lazy_rgs(String.eq(r, "eset"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_33(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_34(c, r)

def rg_of_go_32(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 118), _ => rg_of_n_33(r), _ => None{})

def rg_of_n_31(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_32(c, r)

def rg_of_n_38(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "stNil"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "stCons"), _ => Some{Rgs{[Free{}, Free{}], [Free{}, Free{}], Free{}}}, _ => None{}))

def rg_of_n_39(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "stRegister"), _ => Some{Rgs{[Whole{}, Whole{}], [Whole{}, Whole{}], Free{}}}, _ => lazy_rgs(String.eq(s, "stClaim"), _ => Some{Rgs{[Whole{}, Whole{}], [Whole{}, Whole{}], Free{}}}, _ => lazy_rgs(String.eq(s, "stShutdown"), _ => Some{Rgs{[Whole{}], [Whole{}], Free{}}}, _ => None{})))

def rg_of_go_37(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 111), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_38(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_39(r), _ => None{}))

def rg_of_n_36(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_37(c, r)

def rg_of_n_40(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eepBridge"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eepSession"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_47(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "llParked"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "llDetached"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_46(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_47(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "artial"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_45(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_46(c, r)

def rg_of_go_44(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 120), _ => rg_of_n_45(r), _ => None{})

def rg_of_n_43(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_44(c, r)

def rg_of_n_48(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "TurnTransition"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [Free{}, Free{}, Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "BridgeState"), _ => Some{Rgs{[Free{}, Whole{}, Free{}], [Free{}, Whole{}, Free{}], Free{}}}, _ => None{}))

def rg_of_go_42(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 107), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_43(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 107), _ => rg_of_n_48(r), _ => None{}))

def rg_of_n_41(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_42(c, r)

def rg_of_n_49(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "wnerNone"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "wnerSome"), _ => Some{Rgs{[Whole{}], [Whole{}], Free{}}}, _ => None{}))

def rg_of_n_60(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "etaching"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "etachedReady"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_59(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 73), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "ctive"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 68), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "losed"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 68), _ => rg_of_n_60(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "dle"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "arked"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "tarting"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_58(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_59(c, r)

def rg_of_go_57(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_58(r), _ => None{})

def rg_of_n_56(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_57(c, r)

def rg_of_go_55(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_56(r), _ => None{})

def rg_of_n_54(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_55(c, r)

def rg_of_go_53(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_54(r), _ => None{})

def rg_of_n_52(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_53(c, r)

def rg_of_n_61(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eserveLiveOwner"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eserveGenMismatch"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eserveInUse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_51(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 104), _ => rg_of_n_52(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_61(r), _ => None{}))

def rg_of_n_50(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_51(c, r)

def rg_of_n_66(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "Nil"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "Cons"), _ => Some{Rgs{[Whole{}, Whole{}, Free{}], [Whole{}, Whole{}, Free{}], Free{}}}, _ => None{}))

def rg_of_n_69(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eplyParked"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eplyDetached"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_68(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "etachFirst"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "oOp"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_69(r), _ => None{})))

def rg_of_n_67(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_68(c, r)

def rg_of_go_65(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_66(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 109), _ => lazy_rgs(String.eq(r, "oveNow"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_67(r), _ => None{})))

def rg_of_n_64(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_65(c, r)

def rg_of_go_63(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_64(r), _ => None{})

def rg_of_n_62(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_63(c, r)

def rg_of_n_70(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "urnBeginDispatch"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urnResumeParked"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urnEndOrCancel"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_73(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "r_size_BranchList"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "r_size_HostReg"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => lazy_rgs(String.eq(s, "r_size_HostHistory"), _ => Some{Rgs{[Free{}], [], Whole{}}}, _ => None{})))

def rg_of_n_74(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "nding_target_for_unowned"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "nding_target_for_lookup"), _ => Some{Rgs{[Free{}, Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_go_72(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_eq(c, 50), _ => rg_of_n_73(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_74(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => lazy_rgs(String.eq(r, "idge_stop_check"), _ => Some{Rgs{[Free{}, Whole{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_71(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_72(c, r)

def rg_of_n_75(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "an_dispatch_prompt"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "all_is_detached_visible"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "loses_for_lookup"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{})))

def rg_of_n_90(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "orkspace_remove"), _ => Some{Rgs{[Whole{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "orkspace_prune"), _ => Some{Rgs{[Whole{}, Whole{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_89(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_lt(c, 99), _ => lazy_rgs(U32.is_eq(c, 98), _ => lazy_rgs(String.eq(r, "ridge_stop_if_idle"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 99), _ => lazy_rgs(String.eq(r, "ontinuity"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 104), _ => lazy_rgs(String.eq(r, "ost_binding_target"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 119), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "ool_resolution"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 119), _ => rg_of_n_90(r), _ => None{}))))

def rg_of_n_88(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_89(c, r)

def rg_of_go_87(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_88(r), _ => None{})

def rg_of_n_86(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_87(c, r)

def rg_of_go_85(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_86(r), _ => None{})

def rg_of_n_84(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_85(c, r)

def rg_of_go_83(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_84(r), _ => None{})

def rg_of_n_82(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_83(c, r)

def rg_of_go_81(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_82(r), _ => None{})

def rg_of_n_80(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_81(c, r)

def rg_of_go_79(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_80(r), _ => None{})

def rg_of_n_78(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_79(c, r)

def rg_of_go_77(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_78(r), _ => None{})

def rg_of_n_76(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_77(c, r)

def rg_of_go_100(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_eq(c, 97), _ => lazy_rgs(String.eq(r, "llows_claim"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "vent_is_shutdown_of"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 104), _ => lazy_rgs(String.eq(r, "istory_avoids_shutdown"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "ession_closes_on_shutdown"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_99(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_100(c, r)

def rg_of_go_98(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_99(r), _ => None{})

def rg_of_n_97(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_98(c, r)

def rg_of_go_96(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_97(r), _ => None{})

def rg_of_n_95(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_96(c, r)

def rg_of_go_94(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_95(r), _ => None{})

def rg_of_n_93(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_94(c, r)

def rg_of_go_92(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_93(r), _ => None{})

def rg_of_n_91(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_92(c, r)

def rg_of_n_101(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "s_evictable"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "s_delta_decision"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "s_idle_phase"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{})))

def rg_of_n_106(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ister_with_lookup"), _ => Some{Rgs{[Free{}, Free{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ister_if_unowned"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_107(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ove_owner_step"), _ => Some{Rgs{[Free{}, Whole{}, Whole{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ove_owner_sessions"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_108(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "lay_host_history_on"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "lay_host_history"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_105(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_106(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_107(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_108(r), _ => None{})))

def rg_of_n_104(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_105(c, r)

def rg_of_go_103(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_104(r), _ => None{})

def rg_of_n_102(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_103(c, r)

def rg_of_n_119(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "all_ev"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "all_state"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_120(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "urn_ev"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urn_phase"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_118(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_119(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 104), _ => lazy_rgs(String.eq(r, "ost_event"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_120(r), _ => None{})))

def rg_of_n_117(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_118(c, r)

def rg_of_go_116(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_117(r), _ => None{})

def rg_of_n_115(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_116(c, r)

def rg_of_go_114(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_115(r), _ => None{})

def rg_of_n_113(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_114(c, r)

def rg_of_go_112(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_113(r), _ => None{})

def rg_of_n_111(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_112(c, r)

def rg_of_go_110(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 99), _ => lazy_rgs(String.eq(r, "an_newest_binding"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 117), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_111(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 117), _ => lazy_rgs(String.eq(r, "c"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => None{}), _ => None{})))

def rg_of_n_109(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_110(c, r)

def rg_of_n_121(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urn_transition_allowed"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "urn_transition_active"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{})))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 97), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => rg_of_n_14(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 72), _ => lazy_rgs(U32.is_eq(c, 69), _ => rg_of_n_31(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 75), _ => lazy_rgs(U32.is_eq(c, 72), _ => rg_of_n_36(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 75), _ => rg_of_n_40(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_41(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 79), _ => rg_of_n_49(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => rg_of_n_50(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_62(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "topBridge"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 84), _ => rg_of_n_70(r), _ => None{}))))), _ => lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_lt(c, 100), _ => lazy_rgs(U32.is_lt(c, 98), _ => lazy_rgs(U32.is_eq(c, 97), _ => lazy_rgs(String.eq(r, "llows_claim_for_lookup"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 99), _ => lazy_rgs(U32.is_eq(c, 98), _ => rg_of_n_71(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_75(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_76(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_eq(c, 102), _ => lazy_rgs(String.eq(r, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 104), _ => rg_of_n_91(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_101(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 108), _ => lazy_rgs(String.eq(r, "ookup_session_owner"), _ => Some{Rgs{[Free{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_102(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_109(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_121(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{}))))))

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
law data_count_SessPhase:
  {data_ctor_count(spec(), "SessPhase") == Some{7n} : Maybe<&2, Nat>}
def data_count_SessPhase():
  {==}

law ctor_sig_PhaseIdle:
  {find_ctor(spec(), "SessPhase", "PhaseIdle") == Some{CtorDecl{"PhaseIdle", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseIdle():
  {==}

law ctor_open_PhaseIdle:
  {open(name("PhaseIdle", [])) == Some{Open{"PhaseIdle", []}} : Maybe<&2, Open>}
def ctor_open_PhaseIdle():
  {==}

law ctor_sig_PhaseStarting:
  {find_ctor(spec(), "SessPhase", "PhaseStarting") == Some{CtorDecl{"PhaseStarting", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseStarting():
  {==}

law ctor_open_PhaseStarting:
  {open(name("PhaseStarting", [])) == Some{Open{"PhaseStarting", []}} : Maybe<&2, Open>}
def ctor_open_PhaseStarting():
  {==}

law ctor_sig_PhaseActive:
  {find_ctor(spec(), "SessPhase", "PhaseActive") == Some{CtorDecl{"PhaseActive", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseActive():
  {==}

law ctor_open_PhaseActive:
  {open(name("PhaseActive", [])) == Some{Open{"PhaseActive", []}} : Maybe<&2, Open>}
def ctor_open_PhaseActive():
  {==}

law ctor_sig_PhaseParked:
  {find_ctor(spec(), "SessPhase", "PhaseParked") == Some{CtorDecl{"PhaseParked", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseParked():
  {==}

law ctor_open_PhaseParked:
  {open(name("PhaseParked", [])) == Some{Open{"PhaseParked", []}} : Maybe<&2, Open>}
def ctor_open_PhaseParked():
  {==}

law ctor_sig_PhaseDetaching:
  {find_ctor(spec(), "SessPhase", "PhaseDetaching") == Some{CtorDecl{"PhaseDetaching", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseDetaching():
  {==}

law ctor_open_PhaseDetaching:
  {open(name("PhaseDetaching", [])) == Some{Open{"PhaseDetaching", []}} : Maybe<&2, Open>}
def ctor_open_PhaseDetaching():
  {==}

law ctor_sig_PhaseDetachedReady:
  {find_ctor(spec(), "SessPhase", "PhaseDetachedReady") == Some{CtorDecl{"PhaseDetachedReady", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseDetachedReady():
  {==}

law ctor_open_PhaseDetachedReady:
  {open(name("PhaseDetachedReady", [])) == Some{Open{"PhaseDetachedReady", []}} : Maybe<&2, Open>}
def ctor_open_PhaseDetachedReady():
  {==}

law ctor_sig_PhaseClosed:
  {find_ctor(spec(), "SessPhase", "PhaseClosed") == Some{CtorDecl{"PhaseClosed", map_antt([]), antt_type(T_SessPhase{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PhaseClosed():
  {==}

law ctor_open_PhaseClosed:
  {open(name("PhaseClosed", [])) == Some{Open{"PhaseClosed", []}} : Maybe<&2, Open>}
def ctor_open_PhaseClosed():
  {==}

law data_roundtrip_SessPhase:
  for +x: K.SessPhase
  {apply_open(open(Ok{T_SessPhase{}, x})) == Ok{T_SessPhase{}, x} : Val}
def data_roundtrip_SessPhase(x):
  match x:
    case K.PhaseIdle{}: {==}
    case K.PhaseStarting{}: {==}
    case K.PhaseActive{}: {==}
    case K.PhaseParked{}: {==}
    case K.PhaseDetaching{}: {==}
    case K.PhaseDetachedReady{}: {==}
    case K.PhaseClosed{}: {==}

law data_closed_SessPhase:
  for +x: K.SessPhase
  {ctor_in_data(spec(), "SessPhase", open_name(open(Ok{T_SessPhase{}, x}))) == True{} : Bool}
def data_closed_SessPhase(x):
  match x:
    case K.PhaseIdle{}: {==}
    case K.PhaseStarting{}: {==}
    case K.PhaseActive{}: {==}
    case K.PhaseParked{}: {==}
    case K.PhaseDetaching{}: {==}
    case K.PhaseDetachedReady{}: {==}
    case K.PhaseClosed{}: {==}

law data_count_TurnTransitionResult:
  {data_ctor_count(spec(), "TurnTransitionResult") == Some{1n} : Maybe<&2, Nat>}
def data_count_TurnTransitionResult():
  {==}

law ctor_sig_MkTurnTransition:
  {find_ctor(spec(), "TurnTransitionResult", "MkTurnTransition") == Some{CtorDecl{"MkTurnTransition", map_antt([Boo{}, T_SessPhase{}, Boo{}]), antt_type(T_TurnTransitionResult{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkTurnTransition():
  {==}

law ctor_open_MkTurnTransition:
  for +a0: Bool
  for +a1: K.SessPhase
  for +a2: Bool
  {open(name("MkTurnTransition", [Ok{Boo{}, a0}, Ok{T_SessPhase{}, a1}, Ok{Boo{}, a2}])) == Some{Open{"MkTurnTransition", [Ok{Boo{}, a0}, Ok{T_SessPhase{}, a1}, Ok{Boo{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_MkTurnTransition(a0, a1, a2):
  {==}

law data_roundtrip_TurnTransitionResult:
  for +x: K.TurnTransitionResult
  {apply_open(open(Ok{T_TurnTransitionResult{}, x})) == Ok{T_TurnTransitionResult{}, x} : Val}
def data_roundtrip_TurnTransitionResult(x):
  match x:
    case K.MkTurnTransition{a0, a1, a2}: {==}

law data_closed_TurnTransitionResult:
  for +x: K.TurnTransitionResult
  {ctor_in_data(spec(), "TurnTransitionResult", open_name(open(Ok{T_TurnTransitionResult{}, x}))) == True{} : Bool}
def data_closed_TurnTransitionResult(x):
  match x:
    case K.MkTurnTransition{a0, a1, a2}: {==}

law data_count_TurnTransitionEvent:
  {data_ctor_count(spec(), "TurnTransitionEvent") == Some{3n} : Maybe<&2, Nat>}
def data_count_TurnTransitionEvent():
  {==}

law ctor_sig_TurnBeginDispatch:
  {find_ctor(spec(), "TurnTransitionEvent", "TurnBeginDispatch") == Some{CtorDecl{"TurnBeginDispatch", map_antt([]), antt_type(T_TurnTransitionEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TurnBeginDispatch():
  {==}

law ctor_open_TurnBeginDispatch:
  {open(name("TurnBeginDispatch", [])) == Some{Open{"TurnBeginDispatch", []}} : Maybe<&2, Open>}
def ctor_open_TurnBeginDispatch():
  {==}

law ctor_sig_TurnResumeParked:
  {find_ctor(spec(), "TurnTransitionEvent", "TurnResumeParked") == Some{CtorDecl{"TurnResumeParked", map_antt([]), antt_type(T_TurnTransitionEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TurnResumeParked():
  {==}

law ctor_open_TurnResumeParked:
  {open(name("TurnResumeParked", [])) == Some{Open{"TurnResumeParked", []}} : Maybe<&2, Open>}
def ctor_open_TurnResumeParked():
  {==}

law ctor_sig_TurnEndOrCancel:
  {find_ctor(spec(), "TurnTransitionEvent", "TurnEndOrCancel") == Some{CtorDecl{"TurnEndOrCancel", map_antt([]), antt_type(T_TurnTransitionEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TurnEndOrCancel():
  {==}

law ctor_open_TurnEndOrCancel:
  {open(name("TurnEndOrCancel", [])) == Some{Open{"TurnEndOrCancel", []}} : Maybe<&2, Open>}
def ctor_open_TurnEndOrCancel():
  {==}

law data_roundtrip_TurnTransitionEvent:
  for +x: K.TurnTransitionEvent
  {apply_open(open(Ok{T_TurnTransitionEvent{}, x})) == Ok{T_TurnTransitionEvent{}, x} : Val}
def data_roundtrip_TurnTransitionEvent(x):
  match x:
    case K.TurnBeginDispatch{}: {==}
    case K.TurnResumeParked{}: {==}
    case K.TurnEndOrCancel{}: {==}

law data_closed_TurnTransitionEvent:
  for +x: K.TurnTransitionEvent
  {ctor_in_data(spec(), "TurnTransitionEvent", open_name(open(Ok{T_TurnTransitionEvent{}, x}))) == True{} : Bool}
def data_closed_TurnTransitionEvent(x):
  match x:
    case K.TurnBeginDispatch{}: {==}
    case K.TurnResumeParked{}: {==}
    case K.TurnEndOrCancel{}: {==}

law data_count_ContDecision:
  {data_ctor_count(spec(), "ContDecision") == Some{4n} : Maybe<&2, Nat>}
def data_count_ContDecision():
  {==}

law ctor_sig_ContResume:
  {find_ctor(spec(), "ContDecision", "ContResume") == Some{CtorDecl{"ContResume", map_antt([]), antt_type(T_ContDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ContResume():
  {==}

law ctor_open_ContResume:
  {open(name("ContResume", [])) == Some{Open{"ContResume", []}} : Maybe<&2, Open>}
def ctor_open_ContResume():
  {==}

law ctor_sig_ContDeltaIdle:
  {find_ctor(spec(), "ContDecision", "ContDeltaIdle") == Some{CtorDecl{"ContDeltaIdle", map_antt([]), antt_type(T_ContDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ContDeltaIdle():
  {==}

law ctor_open_ContDeltaIdle:
  {open(name("ContDeltaIdle", [])) == Some{Open{"ContDeltaIdle", []}} : Maybe<&2, Open>}
def ctor_open_ContDeltaIdle():
  {==}

law ctor_sig_ContFreshSpawn:
  {find_ctor(spec(), "ContDecision", "ContFreshSpawn") == Some{CtorDecl{"ContFreshSpawn", map_antt([]), antt_type(T_ContDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ContFreshSpawn():
  {==}

law ctor_open_ContFreshSpawn:
  {open(name("ContFreshSpawn", [])) == Some{Open{"ContFreshSpawn", []}} : Maybe<&2, Open>}
def ctor_open_ContFreshSpawn():
  {==}

law ctor_sig_ContBusyError:
  {find_ctor(spec(), "ContDecision", "ContBusyError") == Some{CtorDecl{"ContBusyError", map_antt([]), antt_type(T_ContDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ContBusyError():
  {==}

law ctor_open_ContBusyError:
  {open(name("ContBusyError", [])) == Some{Open{"ContBusyError", []}} : Maybe<&2, Open>}
def ctor_open_ContBusyError():
  {==}

law data_roundtrip_ContDecision:
  for +x: K.ContDecision
  {apply_open(open(Ok{T_ContDecision{}, x})) == Ok{T_ContDecision{}, x} : Val}
def data_roundtrip_ContDecision(x):
  match x:
    case K.ContResume{}: {==}
    case K.ContDeltaIdle{}: {==}
    case K.ContFreshSpawn{}: {==}
    case K.ContBusyError{}: {==}

law data_closed_ContDecision:
  for +x: K.ContDecision
  {ctor_in_data(spec(), "ContDecision", open_name(open(Ok{T_ContDecision{}, x}))) == True{} : Bool}
def data_closed_ContDecision(x):
  match x:
    case K.ContResume{}: {==}
    case K.ContDeltaIdle{}: {==}
    case K.ContFreshSpawn{}: {==}
    case K.ContBusyError{}: {==}

law data_count_PendingMix:
  {data_ctor_count(spec(), "PendingMix") == Some{4n} : Maybe<&2, Nat>}
def data_count_PendingMix():
  {==}

law ctor_sig_MixNone:
  {find_ctor(spec(), "PendingMix", "MixNone") == Some{CtorDecl{"MixNone", map_antt([]), antt_type(T_PendingMix{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MixNone():
  {==}

law ctor_open_MixNone:
  {open(name("MixNone", [])) == Some{Open{"MixNone", []}} : Maybe<&2, Open>}
def ctor_open_MixNone():
  {==}

law ctor_sig_MixAllParked:
  {find_ctor(spec(), "PendingMix", "MixAllParked") == Some{CtorDecl{"MixAllParked", map_antt([]), antt_type(T_PendingMix{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MixAllParked():
  {==}

law ctor_open_MixAllParked:
  {open(name("MixAllParked", [])) == Some{Open{"MixAllParked", []}} : Maybe<&2, Open>}
def ctor_open_MixAllParked():
  {==}

law ctor_sig_MixAllDetached:
  {find_ctor(spec(), "PendingMix", "MixAllDetached") == Some{CtorDecl{"MixAllDetached", map_antt([]), antt_type(T_PendingMix{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MixAllDetached():
  {==}

law ctor_open_MixAllDetached:
  {open(name("MixAllDetached", [])) == Some{Open{"MixAllDetached", []}} : Maybe<&2, Open>}
def ctor_open_MixAllDetached():
  {==}

law ctor_sig_MixPartial:
  {find_ctor(spec(), "PendingMix", "MixPartial") == Some{CtorDecl{"MixPartial", map_antt([]), antt_type(T_PendingMix{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MixPartial():
  {==}

law ctor_open_MixPartial:
  {open(name("MixPartial", [])) == Some{Open{"MixPartial", []}} : Maybe<&2, Open>}
def ctor_open_MixPartial():
  {==}

law data_roundtrip_PendingMix:
  for +x: K.PendingMix
  {apply_open(open(Ok{T_PendingMix{}, x})) == Ok{T_PendingMix{}, x} : Val}
def data_roundtrip_PendingMix(x):
  match x:
    case K.MixNone{}: {==}
    case K.MixAllParked{}: {==}
    case K.MixAllDetached{}: {==}
    case K.MixPartial{}: {==}

law data_closed_PendingMix:
  for +x: K.PendingMix
  {ctor_in_data(spec(), "PendingMix", open_name(open(Ok{T_PendingMix{}, x}))) == True{} : Bool}
def data_closed_PendingMix(x):
  match x:
    case K.MixNone{}: {==}
    case K.MixAllParked{}: {==}
    case K.MixAllDetached{}: {==}
    case K.MixPartial{}: {==}

law data_count_ToolResAction:
  {data_ctor_count(spec(), "ToolResAction") == Some{4n} : Maybe<&2, Nat>}
def data_count_ToolResAction():
  {==}

law ctor_sig_ResNoOp:
  {find_ctor(spec(), "ToolResAction", "ResNoOp") == Some{CtorDecl{"ResNoOp", map_antt([]), antt_type(T_ToolResAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResNoOp():
  {==}

law ctor_open_ResNoOp:
  {open(name("ResNoOp", [])) == Some{Open{"ResNoOp", []}} : Maybe<&2, Open>}
def ctor_open_ResNoOp():
  {==}

law ctor_sig_ResReplyParked:
  {find_ctor(spec(), "ToolResAction", "ResReplyParked") == Some{CtorDecl{"ResReplyParked", map_antt([]), antt_type(T_ToolResAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResReplyParked():
  {==}

law ctor_open_ResReplyParked:
  {open(name("ResReplyParked", [])) == Some{Open{"ResReplyParked", []}} : Maybe<&2, Open>}
def ctor_open_ResReplyParked():
  {==}

law ctor_sig_ResDetachFirst:
  {find_ctor(spec(), "ToolResAction", "ResDetachFirst") == Some{CtorDecl{"ResDetachFirst", map_antt([]), antt_type(T_ToolResAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResDetachFirst():
  {==}

law ctor_open_ResDetachFirst:
  {open(name("ResDetachFirst", [])) == Some{Open{"ResDetachFirst", []}} : Maybe<&2, Open>}
def ctor_open_ResDetachFirst():
  {==}

law ctor_sig_ResReplyDetached:
  {find_ctor(spec(), "ToolResAction", "ResReplyDetached") == Some{CtorDecl{"ResReplyDetached", map_antt([]), antt_type(T_ToolResAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResReplyDetached():
  {==}

law ctor_open_ResReplyDetached:
  {open(name("ResReplyDetached", [])) == Some{Open{"ResReplyDetached", []}} : Maybe<&2, Open>}
def ctor_open_ResReplyDetached():
  {==}

law data_roundtrip_ToolResAction:
  for +x: K.ToolResAction
  {apply_open(open(Ok{T_ToolResAction{}, x})) == Ok{T_ToolResAction{}, x} : Val}
def data_roundtrip_ToolResAction(x):
  match x:
    case K.ResNoOp{}: {==}
    case K.ResReplyParked{}: {==}
    case K.ResDetachFirst{}: {==}
    case K.ResReplyDetached{}: {==}

law data_closed_ToolResAction:
  for +x: K.ToolResAction
  {ctor_in_data(spec(), "ToolResAction", open_name(open(Ok{T_ToolResAction{}, x}))) == True{} : Bool}
def data_closed_ToolResAction(x):
  match x:
    case K.ResNoOp{}: {==}
    case K.ResReplyParked{}: {==}
    case K.ResDetachFirst{}: {==}
    case K.ResReplyDetached{}: {==}

law data_count_CallEvent:
  {data_ctor_count(spec(), "CallEvent") == Some{7n} : Maybe<&2, Nat>}
def data_count_CallEvent():
  {==}

law ctor_sig_EvClaim:
  {find_ctor(spec(), "CallEvent", "EvClaim") == Some{CtorDecl{"EvClaim", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvClaim():
  {==}

law ctor_open_EvClaim:
  {open(name("EvClaim", [])) == Some{Open{"EvClaim", []}} : Maybe<&2, Open>}
def ctor_open_EvClaim():
  {==}

law ctor_sig_EvPark:
  {find_ctor(spec(), "CallEvent", "EvPark") == Some{CtorDecl{"EvPark", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvPark():
  {==}

law ctor_open_EvPark:
  {open(name("EvPark", [])) == Some{Open{"EvPark", []}} : Maybe<&2, Open>}
def ctor_open_EvPark():
  {==}

law ctor_sig_EvBeginDetach:
  {find_ctor(spec(), "CallEvent", "EvBeginDetach") == Some{CtorDecl{"EvBeginDetach", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvBeginDetach():
  {==}

law ctor_open_EvBeginDetach:
  {open(name("EvBeginDetach", [])) == Some{Open{"EvBeginDetach", []}} : Maybe<&2, Open>}
def ctor_open_EvBeginDetach():
  {==}

law ctor_sig_EvAbort:
  {find_ctor(spec(), "CallEvent", "EvAbort") == Some{CtorDecl{"EvAbort", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvAbort():
  {==}

law ctor_open_EvAbort:
  {open(name("EvAbort", [])) == Some{Open{"EvAbort", []}} : Maybe<&2, Open>}
def ctor_open_EvAbort():
  {==}

law ctor_sig_EvFinishDetach:
  {find_ctor(spec(), "CallEvent", "EvFinishDetach") == Some{CtorDecl{"EvFinishDetach", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvFinishDetach():
  {==}

law ctor_open_EvFinishDetach:
  {open(name("EvFinishDetach", [])) == Some{Open{"EvFinishDetach", []}} : Maybe<&2, Open>}
def ctor_open_EvFinishDetach():
  {==}

law ctor_sig_EvComplete:
  {find_ctor(spec(), "CallEvent", "EvComplete") == Some{CtorDecl{"EvComplete", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvComplete():
  {==}

law ctor_open_EvComplete:
  {open(name("EvComplete", [])) == Some{Open{"EvComplete", []}} : Maybe<&2, Open>}
def ctor_open_EvComplete():
  {==}

law ctor_sig_EvReset:
  {find_ctor(spec(), "CallEvent", "EvReset") == Some{CtorDecl{"EvReset", map_antt([]), antt_type(T_CallEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EvReset():
  {==}

law ctor_open_EvReset:
  {open(name("EvReset", [])) == Some{Open{"EvReset", []}} : Maybe<&2, Open>}
def ctor_open_EvReset():
  {==}

law data_roundtrip_CallEvent:
  for +x: K.CallEvent
  {apply_open(open(Ok{T_CallEvent{}, x})) == Ok{T_CallEvent{}, x} : Val}
def data_roundtrip_CallEvent(x):
  match x:
    case K.EvClaim{}: {==}
    case K.EvPark{}: {==}
    case K.EvBeginDetach{}: {==}
    case K.EvAbort{}: {==}
    case K.EvFinishDetach{}: {==}
    case K.EvComplete{}: {==}
    case K.EvReset{}: {==}

law data_closed_CallEvent:
  for +x: K.CallEvent
  {ctor_in_data(spec(), "CallEvent", open_name(open(Ok{T_CallEvent{}, x}))) == True{} : Bool}
def data_closed_CallEvent(x):
  match x:
    case K.EvClaim{}: {==}
    case K.EvPark{}: {==}
    case K.EvBeginDetach{}: {==}
    case K.EvAbort{}: {==}
    case K.EvFinishDetach{}: {==}
    case K.EvComplete{}: {==}
    case K.EvReset{}: {==}

law data_count_CallState:
  {data_ctor_count(spec(), "CallState") == Some{6n} : Maybe<&2, Nat>}
def data_count_CallState():
  {==}

law ctor_sig_CallQueued:
  {find_ctor(spec(), "CallState", "CallQueued") == Some{CtorDecl{"CallQueued", map_antt([]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallQueued():
  {==}

law ctor_open_CallQueued:
  {open(name("CallQueued", [])) == Some{Open{"CallQueued", []}} : Maybe<&2, Open>}
def ctor_open_CallQueued():
  {==}

law ctor_sig_CallActive:
  {find_ctor(spec(), "CallState", "CallActive") == Some{CtorDecl{"CallActive", map_antt([]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallActive():
  {==}

law ctor_open_CallActive:
  {open(name("CallActive", [])) == Some{Open{"CallActive", []}} : Maybe<&2, Open>}
def ctor_open_CallActive():
  {==}

law ctor_sig_CallParked:
  {find_ctor(spec(), "CallState", "CallParked") == Some{CtorDecl{"CallParked", map_antt([]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallParked():
  {==}

law ctor_open_CallParked:
  {open(name("CallParked", [])) == Some{Open{"CallParked", []}} : Maybe<&2, Open>}
def ctor_open_CallParked():
  {==}

law ctor_sig_CallDetaching:
  {find_ctor(spec(), "CallState", "CallDetaching") == Some{CtorDecl{"CallDetaching", map_antt([Boo{}]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallDetaching():
  {==}

law ctor_open_CallDetaching:
  for +a0: Bool
  {open(name("CallDetaching", [Ok{Boo{}, a0}])) == Some{Open{"CallDetaching", [Ok{Boo{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_CallDetaching(a0):
  {==}

law ctor_sig_CallDetached:
  {find_ctor(spec(), "CallState", "CallDetached") == Some{CtorDecl{"CallDetached", map_antt([]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallDetached():
  {==}

law ctor_open_CallDetached:
  {open(name("CallDetached", [])) == Some{Open{"CallDetached", []}} : Maybe<&2, Open>}
def ctor_open_CallDetached():
  {==}

law ctor_sig_CallAborted:
  {find_ctor(spec(), "CallState", "CallAborted") == Some{CtorDecl{"CallAborted", map_antt([]), antt_type(T_CallState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CallAborted():
  {==}

law ctor_open_CallAborted:
  {open(name("CallAborted", [])) == Some{Open{"CallAborted", []}} : Maybe<&2, Open>}
def ctor_open_CallAborted():
  {==}

law data_roundtrip_CallState:
  for +x: K.CallState
  {apply_open(open(Ok{T_CallState{}, x})) == Ok{T_CallState{}, x} : Val}
def data_roundtrip_CallState(x):
  match x:
    case K.CallQueued{}: {==}
    case K.CallActive{}: {==}
    case K.CallParked{}: {==}
    case K.CallDetaching{a0}: {==}
    case K.CallDetached{}: {==}
    case K.CallAborted{}: {==}

law data_closed_CallState:
  for +x: K.CallState
  {ctor_in_data(spec(), "CallState", open_name(open(Ok{T_CallState{}, x}))) == True{} : Bool}
def data_closed_CallState(x):
  match x:
    case K.CallQueued{}: {==}
    case K.CallActive{}: {==}
    case K.CallParked{}: {==}
    case K.CallDetaching{a0}: {==}
    case K.CallDetached{}: {==}
    case K.CallAborted{}: {==}

law data_count_BranchEntryKind:
  {data_ctor_count(spec(), "BranchEntryKind") == Some{4n} : Maybe<&2, Nat>}
def data_count_BranchEntryKind():
  {==}

law ctor_sig_BrNone:
  {find_ctor(spec(), "BranchEntryKind", "BrNone") == Some{CtorDecl{"BrNone", map_antt([]), antt_type(T_BranchEntryKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BrNone():
  {==}

law ctor_open_BrNone:
  {open(name("BrNone", [])) == Some{Open{"BrNone", []}} : Maybe<&2, Open>}
def ctor_open_BrNone():
  {==}

law ctor_sig_BrBindingValid:
  {find_ctor(spec(), "BranchEntryKind", "BrBindingValid") == Some{CtorDecl{"BrBindingValid", map_antt([]), antt_type(T_BranchEntryKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BrBindingValid():
  {==}

law ctor_open_BrBindingValid:
  {open(name("BrBindingValid", [])) == Some{Open{"BrBindingValid", []}} : Maybe<&2, Open>}
def ctor_open_BrBindingValid():
  {==}

law ctor_sig_BrBindingCorrupt:
  {find_ctor(spec(), "BranchEntryKind", "BrBindingCorrupt") == Some{CtorDecl{"BrBindingCorrupt", map_antt([]), antt_type(T_BranchEntryKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BrBindingCorrupt():
  {==}

law ctor_open_BrBindingCorrupt:
  {open(name("BrBindingCorrupt", [])) == Some{Open{"BrBindingCorrupt", []}} : Maybe<&2, Open>}
def ctor_open_BrBindingCorrupt():
  {==}

law ctor_sig_BrCompaction:
  {find_ctor(spec(), "BranchEntryKind", "BrCompaction") == Some{CtorDecl{"BrCompaction", map_antt([]), antt_type(T_BranchEntryKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BrCompaction():
  {==}

law ctor_open_BrCompaction:
  {open(name("BrCompaction", [])) == Some{Open{"BrCompaction", []}} : Maybe<&2, Open>}
def ctor_open_BrCompaction():
  {==}

law data_roundtrip_BranchEntryKind:
  for +x: K.BranchEntryKind
  {apply_open(open(Ok{T_BranchEntryKind{}, x})) == Ok{T_BranchEntryKind{}, x} : Val}
def data_roundtrip_BranchEntryKind(x):
  match x:
    case K.BrNone{}: {==}
    case K.BrBindingValid{}: {==}
    case K.BrBindingCorrupt{}: {==}
    case K.BrCompaction{}: {==}

law data_closed_BranchEntryKind:
  for +x: K.BranchEntryKind
  {ctor_in_data(spec(), "BranchEntryKind", open_name(open(Ok{T_BranchEntryKind{}, x}))) == True{} : Bool}
def data_closed_BranchEntryKind(x):
  match x:
    case K.BrNone{}: {==}
    case K.BrBindingValid{}: {==}
    case K.BrBindingCorrupt{}: {==}
    case K.BrCompaction{}: {==}

law data_count_BranchList:
  {data_ctor_count(spec(), "BranchList") == Some{2n} : Maybe<&2, Nat>}
def data_count_BranchList():
  {==}

law ctor_sig_BranchNil:
  {find_ctor(spec(), "BranchList", "BranchNil") == Some{CtorDecl{"BranchNil", map_antt([]), antt_type(T_BranchList{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BranchNil():
  {==}

law ctor_open_BranchNil:
  {open(name("BranchNil", [])) == Some{Open{"BranchNil", []}} : Maybe<&2, Open>}
def ctor_open_BranchNil():
  {==}

law ctor_sig_BranchCons:
  {find_ctor(spec(), "BranchList", "BranchCons") == Some{CtorDecl{"BranchCons", map_antt([T_BranchEntryKind{}, T_BranchList{}]), antt_type(T_BranchList{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BranchCons():
  {==}

law ctor_open_BranchCons:
  for +a0: K.BranchEntryKind
  for +a1: K.BranchList
  {open(name("BranchCons", [Ok{T_BranchEntryKind{}, a0}, Ok{T_BranchList{}, a1}])) == Some{Open{"BranchCons", [Ok{T_BranchEntryKind{}, a0}, Ok{T_BranchList{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_BranchCons(a0, a1):
  {==}

law data_roundtrip_BranchList:
  for +x: K.BranchList
  {apply_open(open(Ok{T_BranchList{}, x})) == Ok{T_BranchList{}, x} : Val}
def data_roundtrip_BranchList(x):
  match x:
    case K.BranchNil{}: {==}
    case K.BranchCons{a0, a1}: {==}

law data_closed_BranchList:
  for +x: K.BranchList
  {ctor_in_data(spec(), "BranchList", open_name(open(Ok{T_BranchList{}, x}))) == True{} : Bool}
def data_closed_BranchList(x):
  match x:
    case K.BranchNil{}: {==}
    case K.BranchCons{a0, a1}: {==}

law data_count_BindLookup:
  {data_ctor_count(spec(), "BindLookup") == Some{2n} : Maybe<&2, Nat>}
def data_count_BindLookup():
  {==}

law ctor_sig_BindNone:
  {find_ctor(spec(), "BindLookup", "BindNone") == Some{CtorDecl{"BindNone", map_antt([]), antt_type(T_BindLookup{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BindNone():
  {==}

law ctor_open_BindNone:
  {open(name("BindNone", [])) == Some{Open{"BindNone", []}} : Maybe<&2, Open>}
def ctor_open_BindNone():
  {==}

law ctor_sig_BindFound:
  {find_ctor(spec(), "BindLookup", "BindFound") == Some{CtorDecl{"BindFound", map_antt([]), antt_type(T_BindLookup{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BindFound():
  {==}

law ctor_open_BindFound:
  {open(name("BindFound", [])) == Some{Open{"BindFound", []}} : Maybe<&2, Open>}
def ctor_open_BindFound():
  {==}

law data_roundtrip_BindLookup:
  for +x: K.BindLookup
  {apply_open(open(Ok{T_BindLookup{}, x})) == Ok{T_BindLookup{}, x} : Val}
def data_roundtrip_BindLookup(x):
  match x:
    case K.BindNone{}: {==}
    case K.BindFound{}: {==}

law data_closed_BindLookup:
  for +x: K.BindLookup
  {ctor_in_data(spec(), "BindLookup", open_name(open(Ok{T_BindLookup{}, x}))) == True{} : Bool}
def data_closed_BindLookup(x):
  match x:
    case K.BindNone{}: {==}
    case K.BindFound{}: {==}

law data_count_CleanupDecision:
  {data_ctor_count(spec(), "CleanupDecision") == Some{4n} : Maybe<&2, Nat>}
def data_count_CleanupDecision():
  {==}

law ctor_sig_RemoveNow:
  {find_ctor(spec(), "CleanupDecision", "RemoveNow") == Some{CtorDecl{"RemoveNow", map_antt([]), antt_type(T_CleanupDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RemoveNow():
  {==}

law ctor_open_RemoveNow:
  {open(name("RemoveNow", [])) == Some{Open{"RemoveNow", []}} : Maybe<&2, Open>}
def ctor_open_RemoveNow():
  {==}

law ctor_sig_PreserveLiveOwner:
  {find_ctor(spec(), "CleanupDecision", "PreserveLiveOwner") == Some{CtorDecl{"PreserveLiveOwner", map_antt([]), antt_type(T_CleanupDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PreserveLiveOwner():
  {==}

law ctor_open_PreserveLiveOwner:
  {open(name("PreserveLiveOwner", [])) == Some{Open{"PreserveLiveOwner", []}} : Maybe<&2, Open>}
def ctor_open_PreserveLiveOwner():
  {==}

law ctor_sig_PreserveGenMismatch:
  {find_ctor(spec(), "CleanupDecision", "PreserveGenMismatch") == Some{CtorDecl{"PreserveGenMismatch", map_antt([]), antt_type(T_CleanupDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PreserveGenMismatch():
  {==}

law ctor_open_PreserveGenMismatch:
  {open(name("PreserveGenMismatch", [])) == Some{Open{"PreserveGenMismatch", []}} : Maybe<&2, Open>}
def ctor_open_PreserveGenMismatch():
  {==}

law ctor_sig_PreserveInUse:
  {find_ctor(spec(), "CleanupDecision", "PreserveInUse") == Some{CtorDecl{"PreserveInUse", map_antt([]), antt_type(T_CleanupDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PreserveInUse():
  {==}

law ctor_open_PreserveInUse:
  {open(name("PreserveInUse", [])) == Some{Open{"PreserveInUse", []}} : Maybe<&2, Open>}
def ctor_open_PreserveInUse():
  {==}

law data_roundtrip_CleanupDecision:
  for +x: K.CleanupDecision
  {apply_open(open(Ok{T_CleanupDecision{}, x})) == Ok{T_CleanupDecision{}, x} : Val}
def data_roundtrip_CleanupDecision(x):
  match x:
    case K.RemoveNow{}: {==}
    case K.PreserveLiveOwner{}: {==}
    case K.PreserveGenMismatch{}: {==}
    case K.PreserveInUse{}: {==}

law data_closed_CleanupDecision:
  for +x: K.CleanupDecision
  {ctor_in_data(spec(), "CleanupDecision", open_name(open(Ok{T_CleanupDecision{}, x}))) == True{} : Bool}
def data_closed_CleanupDecision(x):
  match x:
    case K.RemoveNow{}: {==}
    case K.PreserveLiveOwner{}: {==}
    case K.PreserveGenMismatch{}: {==}
    case K.PreserveInUse{}: {==}

law data_count_BridgeStopDecision:
  {data_ctor_count(spec(), "BridgeStopDecision") == Some{2n} : Maybe<&2, Nat>}
def data_count_BridgeStopDecision():
  {==}

law ctor_sig_KeepBridge:
  {find_ctor(spec(), "BridgeStopDecision", "KeepBridge") == Some{CtorDecl{"KeepBridge", map_antt([]), antt_type(T_BridgeStopDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KeepBridge():
  {==}

law ctor_open_KeepBridge:
  {open(name("KeepBridge", [])) == Some{Open{"KeepBridge", []}} : Maybe<&2, Open>}
def ctor_open_KeepBridge():
  {==}

law ctor_sig_StopBridge:
  {find_ctor(spec(), "BridgeStopDecision", "StopBridge") == Some{CtorDecl{"StopBridge", map_antt([]), antt_type(T_BridgeStopDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_StopBridge():
  {==}

law ctor_open_StopBridge:
  {open(name("StopBridge", [])) == Some{Open{"StopBridge", []}} : Maybe<&2, Open>}
def ctor_open_StopBridge():
  {==}

law data_roundtrip_BridgeStopDecision:
  for +x: K.BridgeStopDecision
  {apply_open(open(Ok{T_BridgeStopDecision{}, x})) == Ok{T_BridgeStopDecision{}, x} : Val}
def data_roundtrip_BridgeStopDecision(x):
  match x:
    case K.KeepBridge{}: {==}
    case K.StopBridge{}: {==}

law data_closed_BridgeStopDecision:
  for +x: K.BridgeStopDecision
  {ctor_in_data(spec(), "BridgeStopDecision", open_name(open(Ok{T_BridgeStopDecision{}, x}))) == True{} : Bool}
def data_closed_BridgeStopDecision(x):
  match x:
    case K.KeepBridge{}: {==}
    case K.StopBridge{}: {==}

def typed_MkBridgeState(x0: rg_type(rg_at(rg_fields("MkBridgeState"), 0n), Bool), x1: rg_type(rg_at(rg_fields("MkBridgeState"), 1n), Nat), x2: rg_type(rg_at(rg_fields("MkBridgeState"), 2n), Bool)) -> K.BridgeState:
  K.MkBridgeState{x0, x1, x2}

law data_count_BridgeState:
  {data_ctor_count(spec(), "BridgeState") == Some{1n} : Maybe<&2, Nat>}
def data_count_BridgeState():
  {==}

law ctor_sig_MkBridgeState:
  {find_ctor(spec(), "BridgeState", "MkBridgeState") == Some{CtorDecl{"MkBridgeState", map_antt([Boo{}, Num{}, Boo{}]), antt_type(T_BridgeState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkBridgeState():
  {==}

law ctor_open_MkBridgeState:
  for +a0: Bool
  for +a1: Nat
  for +a2: Bool
  {open(name("MkBridgeState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}])) == Some{Open{"MkBridgeState", [Ok{Boo{}, a0}, Ok{Num{}, a1}, Ok{Boo{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_MkBridgeState(a0, a1, a2):
  {==}

law data_roundtrip_BridgeState:
  for +x: K.BridgeState
  {apply_open(open(Ok{T_BridgeState{}, x})) == Ok{T_BridgeState{}, x} : Val}
def data_roundtrip_BridgeState(x):
  match x:
    case K.MkBridgeState{a0, a1, a2}: {==}

law data_closed_BridgeState:
  for +x: K.BridgeState
  {ctor_in_data(spec(), "BridgeState", open_name(open(Ok{T_BridgeState{}, x}))) == True{} : Bool}
def data_closed_BridgeState(x):
  match x:
    case K.MkBridgeState{a0, a1, a2}: {==}

def typed_RegCons(x0: rg_type(rg_at(rg_fields("RegCons"), 0n), Nat), x1: rg_type(rg_at(rg_fields("RegCons"), 1n), Nat), x2: rg_type(rg_at(rg_fields("RegCons"), 2n), K.HostReg)) -> K.HostReg:
  K.RegCons{x0, x1, x2}

law data_count_HostReg:
  {data_ctor_count(spec(), "HostReg") == Some{2n} : Maybe<&2, Nat>}
def data_count_HostReg():
  {==}

law ctor_sig_RegNil:
  {find_ctor(spec(), "HostReg", "RegNil") == Some{CtorDecl{"RegNil", map_antt([]), antt_type(T_HostReg{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RegNil():
  {==}

law ctor_open_RegNil:
  {open(name("RegNil", [])) == Some{Open{"RegNil", []}} : Maybe<&2, Open>}
def ctor_open_RegNil():
  {==}

law ctor_sig_RegCons:
  {find_ctor(spec(), "HostReg", "RegCons") == Some{CtorDecl{"RegCons", map_antt([Num{}, Num{}, T_HostReg{}]), antt_type(T_HostReg{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RegCons():
  {==}

law ctor_open_RegCons:
  for +a0: Nat
  for +a1: Nat
  for +a2: K.HostReg
  {open(name("RegCons", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{T_HostReg{}, a2}])) == Some{Open{"RegCons", [Ok{Num{}, a0}, Ok{Num{}, a1}, Ok{T_HostReg{}, a2}]}} : Maybe<&2, Open>}
def ctor_open_RegCons(a0, a1, a2):
  {==}

law data_roundtrip_HostReg:
  for +x: K.HostReg
  {apply_open(open(Ok{T_HostReg{}, x})) == Ok{T_HostReg{}, x} : Val}
def data_roundtrip_HostReg(x):
  match x:
    case K.RegNil{}: {==}
    case K.RegCons{a0, a1, a2}: {==}

law data_closed_HostReg:
  for +x: K.HostReg
  {ctor_in_data(spec(), "HostReg", open_name(open(Ok{T_HostReg{}, x}))) == True{} : Bool}
def data_closed_HostReg(x):
  match x:
    case K.RegNil{}: {==}
    case K.RegCons{a0, a1, a2}: {==}

def typed_OwnerSome(x0: rg_type(rg_at(rg_fields("OwnerSome"), 0n), Nat)) -> K.OwnerLookup:
  K.OwnerSome{x0}

law data_count_OwnerLookup:
  {data_ctor_count(spec(), "OwnerLookup") == Some{2n} : Maybe<&2, Nat>}
def data_count_OwnerLookup():
  {==}

law ctor_sig_OwnerNone:
  {find_ctor(spec(), "OwnerLookup", "OwnerNone") == Some{CtorDecl{"OwnerNone", map_antt([]), antt_type(T_OwnerLookup{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OwnerNone():
  {==}

law ctor_open_OwnerNone:
  {open(name("OwnerNone", [])) == Some{Open{"OwnerNone", []}} : Maybe<&2, Open>}
def ctor_open_OwnerNone():
  {==}

law ctor_sig_OwnerSome:
  {find_ctor(spec(), "OwnerLookup", "OwnerSome") == Some{CtorDecl{"OwnerSome", map_antt([Num{}]), antt_type(T_OwnerLookup{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OwnerSome():
  {==}

law ctor_open_OwnerSome:
  for +a0: Nat
  {open(name("OwnerSome", [Ok{Num{}, a0}])) == Some{Open{"OwnerSome", [Ok{Num{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_OwnerSome(a0):
  {==}

law data_roundtrip_OwnerLookup:
  for +x: K.OwnerLookup
  {apply_open(open(Ok{T_OwnerLookup{}, x})) == Ok{T_OwnerLookup{}, x} : Val}
def data_roundtrip_OwnerLookup(x):
  match x:
    case K.OwnerNone{}: {==}
    case K.OwnerSome{a0}: {==}

law data_closed_OwnerLookup:
  for +x: K.OwnerLookup
  {ctor_in_data(spec(), "OwnerLookup", open_name(open(Ok{T_OwnerLookup{}, x}))) == True{} : Bool}
def data_closed_OwnerLookup(x):
  match x:
    case K.OwnerNone{}: {==}
    case K.OwnerSome{a0}: {==}

def typed_HostRegister(x0: rg_type(rg_at(rg_fields("HostRegister"), 0n), Nat), x1: rg_type(rg_at(rg_fields("HostRegister"), 1n), Nat)) -> K.HostEvent:
  K.HostRegister{x0, x1}

def typed_HostClaim(x0: rg_type(rg_at(rg_fields("HostClaim"), 0n), Nat), x1: rg_type(rg_at(rg_fields("HostClaim"), 1n), Nat)) -> K.HostEvent:
  K.HostClaim{x0, x1}

def typed_HostShutdown(x0: rg_type(rg_at(rg_fields("HostShutdown"), 0n), Nat)) -> K.HostEvent:
  K.HostShutdown{x0}

law data_count_HostEvent:
  {data_ctor_count(spec(), "HostEvent") == Some{3n} : Maybe<&2, Nat>}
def data_count_HostEvent():
  {==}

law ctor_sig_HostRegister:
  {find_ctor(spec(), "HostEvent", "HostRegister") == Some{CtorDecl{"HostRegister", map_antt([Num{}, Num{}]), antt_type(T_HostEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HostRegister():
  {==}

law ctor_open_HostRegister:
  for +a0: Nat
  for +a1: Nat
  {open(name("HostRegister", [Ok{Num{}, a0}, Ok{Num{}, a1}])) == Some{Open{"HostRegister", [Ok{Num{}, a0}, Ok{Num{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_HostRegister(a0, a1):
  {==}

law ctor_sig_HostClaim:
  {find_ctor(spec(), "HostEvent", "HostClaim") == Some{CtorDecl{"HostClaim", map_antt([Num{}, Num{}]), antt_type(T_HostEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HostClaim():
  {==}

law ctor_open_HostClaim:
  for +a0: Nat
  for +a1: Nat
  {open(name("HostClaim", [Ok{Num{}, a0}, Ok{Num{}, a1}])) == Some{Open{"HostClaim", [Ok{Num{}, a0}, Ok{Num{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_HostClaim(a0, a1):
  {==}

law ctor_sig_HostShutdown:
  {find_ctor(spec(), "HostEvent", "HostShutdown") == Some{CtorDecl{"HostShutdown", map_antt([Num{}]), antt_type(T_HostEvent{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HostShutdown():
  {==}

law ctor_open_HostShutdown:
  for +a0: Nat
  {open(name("HostShutdown", [Ok{Num{}, a0}])) == Some{Open{"HostShutdown", [Ok{Num{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_HostShutdown(a0):
  {==}

law data_roundtrip_HostEvent:
  for +x: K.HostEvent
  {apply_open(open(Ok{T_HostEvent{}, x})) == Ok{T_HostEvent{}, x} : Val}
def data_roundtrip_HostEvent(x):
  match x:
    case K.HostRegister{a0, a1}: {==}
    case K.HostClaim{a0, a1}: {==}
    case K.HostShutdown{a0}: {==}

law data_closed_HostEvent:
  for +x: K.HostEvent
  {ctor_in_data(spec(), "HostEvent", open_name(open(Ok{T_HostEvent{}, x}))) == True{} : Bool}
def data_closed_HostEvent(x):
  match x:
    case K.HostRegister{a0, a1}: {==}
    case K.HostClaim{a0, a1}: {==}
    case K.HostShutdown{a0}: {==}

law data_count_HostHistory:
  {data_ctor_count(spec(), "HostHistory") == Some{2n} : Maybe<&2, Nat>}
def data_count_HostHistory():
  {==}

law ctor_sig_HistNil:
  {find_ctor(spec(), "HostHistory", "HistNil") == Some{CtorDecl{"HistNil", map_antt([]), antt_type(T_HostHistory{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HistNil():
  {==}

law ctor_open_HistNil:
  {open(name("HistNil", [])) == Some{Open{"HistNil", []}} : Maybe<&2, Open>}
def ctor_open_HistNil():
  {==}

law ctor_sig_HistCons:
  {find_ctor(spec(), "HostHistory", "HistCons") == Some{CtorDecl{"HistCons", map_antt([T_HostEvent{}, T_HostHistory{}]), antt_type(T_HostHistory{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HistCons():
  {==}

law ctor_open_HistCons:
  for +a0: K.HostEvent
  for +a1: K.HostHistory
  {open(name("HistCons", [Ok{T_HostEvent{}, a0}, Ok{T_HostHistory{}, a1}])) == Some{Open{"HistCons", [Ok{T_HostEvent{}, a0}, Ok{T_HostHistory{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_HistCons(a0, a1):
  {==}

law data_roundtrip_HostHistory:
  for +x: K.HostHistory
  {apply_open(open(Ok{T_HostHistory{}, x})) == Ok{T_HostHistory{}, x} : Val}
def data_roundtrip_HostHistory(x):
  match x:
    case K.HistNil{}: {==}
    case K.HistCons{a0, a1}: {==}

law data_closed_HostHistory:
  for +x: K.HostHistory
  {ctor_in_data(spec(), "HostHistory", open_name(open(Ok{T_HostHistory{}, x}))) == True{} : Bool}
def data_closed_HostHistory(x):
  match x:
    case K.HistNil{}: {==}
    case K.HistCons{a0, a1}: {==}

law data_count_ClaimDecision:
  {data_ctor_count(spec(), "ClaimDecision") == Some{2n} : Maybe<&2, Nat>}
def data_count_ClaimDecision():
  {==}

law ctor_sig_ClaimAllow:
  {find_ctor(spec(), "ClaimDecision", "ClaimAllow") == Some{CtorDecl{"ClaimAllow", map_antt([]), antt_type(T_ClaimDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ClaimAllow():
  {==}

law ctor_open_ClaimAllow:
  {open(name("ClaimAllow", [])) == Some{Open{"ClaimAllow", []}} : Maybe<&2, Open>}
def ctor_open_ClaimAllow():
  {==}

law ctor_sig_ClaimDeny:
  {find_ctor(spec(), "ClaimDecision", "ClaimDeny") == Some{CtorDecl{"ClaimDeny", map_antt([]), antt_type(T_ClaimDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ClaimDeny():
  {==}

law ctor_open_ClaimDeny:
  {open(name("ClaimDeny", [])) == Some{Open{"ClaimDeny", []}} : Maybe<&2, Open>}
def ctor_open_ClaimDeny():
  {==}

law data_roundtrip_ClaimDecision:
  for +x: K.ClaimDecision
  {apply_open(open(Ok{T_ClaimDecision{}, x})) == Ok{T_ClaimDecision{}, x} : Val}
def data_roundtrip_ClaimDecision(x):
  match x:
    case K.ClaimAllow{}: {==}
    case K.ClaimDeny{}: {==}

law data_closed_ClaimDecision:
  for +x: K.ClaimDecision
  {ctor_in_data(spec(), "ClaimDecision", open_name(open(Ok{T_ClaimDecision{}, x}))) == True{} : Bool}
def data_closed_ClaimDecision(x):
  match x:
    case K.ClaimAllow{}: {==}
    case K.ClaimDeny{}: {==}

law data_count_ShutdownAction:
  {data_ctor_count(spec(), "ShutdownAction") == Some{2n} : Maybe<&2, Nat>}
def data_count_ShutdownAction():
  {==}

law ctor_sig_KeepSession:
  {find_ctor(spec(), "ShutdownAction", "KeepSession") == Some{CtorDecl{"KeepSession", map_antt([]), antt_type(T_ShutdownAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KeepSession():
  {==}

law ctor_open_KeepSession:
  {open(name("KeepSession", [])) == Some{Open{"KeepSession", []}} : Maybe<&2, Open>}
def ctor_open_KeepSession():
  {==}

law ctor_sig_CloseSession:
  {find_ctor(spec(), "ShutdownAction", "CloseSession") == Some{CtorDecl{"CloseSession", map_antt([]), antt_type(T_ShutdownAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_CloseSession():
  {==}

law ctor_open_CloseSession:
  {open(name("CloseSession", [])) == Some{Open{"CloseSession", []}} : Maybe<&2, Open>}
def ctor_open_CloseSession():
  {==}

law data_roundtrip_ShutdownAction:
  for +x: K.ShutdownAction
  {apply_open(open(Ok{T_ShutdownAction{}, x})) == Ok{T_ShutdownAction{}, x} : Val}
def data_roundtrip_ShutdownAction(x):
  match x:
    case K.KeepSession{}: {==}
    case K.CloseSession{}: {==}

law data_closed_ShutdownAction:
  for +x: K.ShutdownAction
  {ctor_in_data(spec(), "ShutdownAction", open_name(open(Ok{T_ShutdownAction{}, x}))) == True{} : Bool}
def data_closed_ShutdownAction(x):
  match x:
    case K.KeepSession{}: {==}
    case K.CloseSession{}: {==}

def typed_BindToOwner(x0: rg_type(rg_at(rg_fields("BindToOwner"), 0n), Nat)) -> K.BindingTarget:
  K.BindToOwner{x0}

law data_count_BindingTarget:
  {data_ctor_count(spec(), "BindingTarget") == Some{2n} : Maybe<&2, Nat>}
def data_count_BindingTarget():
  {==}

law ctor_sig_BindDrop:
  {find_ctor(spec(), "BindingTarget", "BindDrop") == Some{CtorDecl{"BindDrop", map_antt([]), antt_type(T_BindingTarget{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BindDrop():
  {==}

law ctor_open_BindDrop:
  {open(name("BindDrop", [])) == Some{Open{"BindDrop", []}} : Maybe<&2, Open>}
def ctor_open_BindDrop():
  {==}

law ctor_sig_BindToOwner:
  {find_ctor(spec(), "BindingTarget", "BindToOwner") == Some{CtorDecl{"BindToOwner", map_antt([Num{}]), antt_type(T_BindingTarget{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BindToOwner():
  {==}

law ctor_open_BindToOwner:
  for +a0: Nat
  {open(name("BindToOwner", [Ok{Num{}, a0}])) == Some{Open{"BindToOwner", [Ok{Num{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_BindToOwner(a0):
  {==}

law data_roundtrip_BindingTarget:
  for +x: K.BindingTarget
  {apply_open(open(Ok{T_BindingTarget{}, x})) == Ok{T_BindingTarget{}, x} : Val}
def data_roundtrip_BindingTarget(x):
  match x:
    case K.BindDrop{}: {==}
    case K.BindToOwner{a0}: {==}

law data_closed_BindingTarget:
  for +x: K.BindingTarget
  {ctor_in_data(spec(), "BindingTarget", open_name(open(Ok{T_BindingTarget{}, x}))) == True{} : Bool}
def data_closed_BindingTarget(x):
  match x:
    case K.BindDrop{}: {==}
    case K.BindToOwner{a0}: {==}

law sig_match_b2r_size_BranchList:
  {def_sig(spec(), "b2r_size_BranchList") == Some{[antt_type(T_BranchList{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}
def sig_match_b2r_size_BranchList():
  {==}

law def_eqs_b2r_size_BranchList:
  {def_eqs(spec(), "b2r_size_BranchList") == d_b2r_size_BranchList() : List<&2, Eq>}
def def_eqs_b2r_size_BranchList():
  {==}

law mean_b2r_size_BranchList:
  for +x: K.BranchList
  {run(d_b2r_size_BranchList(), "b2r_size_BranchList", [Ok{T_BranchList{}, x}]) == Ok{Num{}, size_BranchList(x)} : Val}
def mean_b2r_size_BranchList(x):
  match x:
    case K.BranchNil{}: {==}
    case K.BranchCons{a0, a1}: {==}

law size_BranchList_pos:
  for +x: K.BranchList
  {Nat.is_lt(0n, size_BranchList(x)) == True{} : Bool}
def size_BranchList_pos(x):
  match x:
    case K.BranchNil{}: {==}
    case K.BranchCons{a0, a1}: {==}

law sig_match_b2r_size_HostReg:
  {def_sig(spec(), "b2r_size_HostReg") == Some{[antt_type(T_HostReg{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}
def sig_match_b2r_size_HostReg():
  {==}

law def_eqs_b2r_size_HostReg:
  {def_eqs(spec(), "b2r_size_HostReg") == d_b2r_size_HostReg() : List<&2, Eq>}
def def_eqs_b2r_size_HostReg():
  {==}

law mean_b2r_size_HostReg:
  for +x: K.HostReg
  {run(d_b2r_size_HostReg(), "b2r_size_HostReg", [Ok{T_HostReg{}, x}]) == Ok{Num{}, size_HostReg(x)} : Val}
def mean_b2r_size_HostReg(x):
  match x:
    case K.RegNil{}: {==}
    case K.RegCons{a0, a1, a2}: {==}

law size_HostReg_pos:
  for +x: K.HostReg
  {Nat.is_lt(0n, size_HostReg(x)) == True{} : Bool}
def size_HostReg_pos(x):
  match x:
    case K.RegNil{}: {==}
    case K.RegCons{a0, a1, a2}: {==}

law sig_match_b2r_size_HostHistory:
  {def_sig(spec(), "b2r_size_HostHistory") == Some{[antt_type(T_HostHistory{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}
def sig_match_b2r_size_HostHistory():
  {==}

law def_eqs_b2r_size_HostHistory:
  {def_eqs(spec(), "b2r_size_HostHistory") == d_b2r_size_HostHistory() : List<&2, Eq>}
def def_eqs_b2r_size_HostHistory():
  {==}

law mean_b2r_size_HostHistory:
  for +x: K.HostHistory
  {run(d_b2r_size_HostHistory(), "b2r_size_HostHistory", [Ok{T_HostHistory{}, x}]) == Ok{Num{}, size_HostHistory(x)} : Val}
def mean_b2r_size_HostHistory(x):
  match x:
    case K.HistNil{}: {==}
    case K.HistCons{a0, a1}: {==}

law size_HostHistory_pos:
  for +x: K.HostHistory
  {Nat.is_lt(0n, size_HostHistory(x)) == True{} : Bool}
def size_HostHistory_pos(x):
  match x:
    case K.HistNil{}: {==}
    case K.HistCons{a0, a1}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_can_dispatch_prompt() -> SigTy:
  SigTy{[T_SessPhase{}], Boo{}}

law sig_match_can_dispatch_prompt:
  {def_sig(spec(), "can_dispatch_prompt") == Some{antt_sig(sig_can_dispatch_prompt())} : Maybe<&2, List<&2, String>>}
def sig_match_can_dispatch_prompt():
  {==}

law def_eqs_can_dispatch_prompt:
  {def_eqs(spec(), "can_dispatch_prompt") == d_can_dispatch_prompt() : List<&2, Eq>}
def def_eqs_can_dispatch_prompt():
  {==}

def sig_type_can_dispatch_prompt() -> fn_type(sig_can_dispatch_prompt()):
  a0 => K.can_dispatch_prompt(a0)

law mean_can_dispatch_prompt:
  for +a0: K.SessPhase
  {run(d_can_dispatch_prompt(), "can_dispatch_prompt", [Ok{T_SessPhase{}, a0}]) == Ok{Boo{}, K.can_dispatch_prompt(a0)} : Val}
def mean_can_dispatch_prompt(a0):
  match a0:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseStarting{}:
      {==}
    case K.PhaseActive{}:
      {==}
    case K.PhaseParked{}:
      {==}
    case K.PhaseDetaching{}:
      {==}
    case K.PhaseClosed{}:
      {==}

def sig_turn_transition_allowed() -> SigTy:
  SigTy{[T_TurnTransitionResult{}], Boo{}}

law sig_match_turn_transition_allowed:
  {def_sig(spec(), "turn_transition_allowed") == Some{antt_sig(sig_turn_transition_allowed())} : Maybe<&2, List<&2, String>>}
def sig_match_turn_transition_allowed():
  {==}

law def_eqs_turn_transition_allowed:
  {def_eqs(spec(), "turn_transition_allowed") == d_turn_transition_allowed() : List<&2, Eq>}
def def_eqs_turn_transition_allowed():
  {==}

def sig_type_turn_transition_allowed() -> fn_type(sig_turn_transition_allowed()):
  a0 => K.turn_transition_allowed(a0)

law mean_turn_transition_allowed:
  for +a0: K.TurnTransitionResult
  {run(d_turn_transition_allowed(), "turn_transition_allowed", [Ok{T_TurnTransitionResult{}, a0}]) == Ok{Boo{}, K.turn_transition_allowed(a0)} : Val}
def mean_turn_transition_allowed(a0):
  match a0:
    case K.MkTurnTransition{+v0, +v1, +v2}:
      {==}

def sig_turn_transition_active() -> SigTy:
  SigTy{[T_TurnTransitionResult{}], Boo{}}

law sig_match_turn_transition_active:
  {def_sig(spec(), "turn_transition_active") == Some{antt_sig(sig_turn_transition_active())} : Maybe<&2, List<&2, String>>}
def sig_match_turn_transition_active():
  {==}

law def_eqs_turn_transition_active:
  {def_eqs(spec(), "turn_transition_active") == d_turn_transition_active() : List<&2, Eq>}
def def_eqs_turn_transition_active():
  {==}

def sig_type_turn_transition_active() -> fn_type(sig_turn_transition_active()):
  a0 => K.turn_transition_active(a0)

law mean_turn_transition_active:
  for +a0: K.TurnTransitionResult
  {run(d_turn_transition_active(), "turn_transition_active", [Ok{T_TurnTransitionResult{}, a0}]) == Ok{Boo{}, K.turn_transition_active(a0)} : Val}
def mean_turn_transition_active(a0):
  match a0:
    case K.MkTurnTransition{+v0, +v1, +v2}:
      {==}

def sig_step_turn_ev() -> SigTy:
  SigTy{[T_TurnTransitionEvent{}, T_SessPhase{}], T_TurnTransitionResult{}}

law sig_match_step_turn_ev:
  {def_sig(spec(), "step_turn_ev") == Some{antt_sig(sig_step_turn_ev())} : Maybe<&2, List<&2, String>>}
def sig_match_step_turn_ev():
  {==}

law def_eqs_step_turn_ev:
  {def_eqs(spec(), "step_turn_ev") == d_step_turn_ev() : List<&2, Eq>}
def def_eqs_step_turn_ev():
  {==}

def sig_type_step_turn_ev() -> fn_type(sig_step_turn_ev()):
  a0 => a1 => K.step_turn_ev(a0, a1)

law mean_step_turn_ev:
  for +a0: K.TurnTransitionEvent
  for +a1: K.SessPhase
  {run(d_step_turn_ev(), "step_turn_ev", [Ok{T_SessPhase{}, a1}, Ok{T_TurnTransitionEvent{}, a0}]) == Ok{T_TurnTransitionResult{}, K.step_turn_ev(a0, a1)} : Val}
def mean_step_turn_ev(a0, a1):
  match a0 a1:
    case K.TurnBeginDispatch{} K.PhaseIdle{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseDetachedReady{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseStarting{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseActive{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseParked{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseDetaching{}:
      {==}
    case K.TurnBeginDispatch{} K.PhaseClosed{}:
      {==}
    case K.TurnResumeParked{} K.PhaseParked{}:
      {==}
    case K.TurnResumeParked{} K.PhaseIdle{}:
      {==}
    case K.TurnResumeParked{} K.PhaseStarting{}:
      {==}
    case K.TurnResumeParked{} K.PhaseActive{}:
      {==}
    case K.TurnResumeParked{} K.PhaseDetaching{}:
      {==}
    case K.TurnResumeParked{} K.PhaseDetachedReady{}:
      {==}
    case K.TurnResumeParked{} K.PhaseClosed{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseActive{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseParked{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseIdle{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseStarting{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseDetaching{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseDetachedReady{}:
      {==}
    case K.TurnEndOrCancel{} K.PhaseClosed{}:
      {==}

def sig_step_turn_phase() -> SigTy:
  SigTy{[T_SessPhase{}, T_TurnTransitionEvent{}], T_TurnTransitionResult{}}

law sig_match_step_turn_phase:
  {def_sig(spec(), "step_turn_phase") == Some{antt_sig(sig_step_turn_phase())} : Maybe<&2, List<&2, String>>}
def sig_match_step_turn_phase():
  {==}

law def_eqs_step_turn_phase:
  {def_eqs(spec(), "step_turn_phase") == d_step_turn_phase() : List<&2, Eq>}
def def_eqs_step_turn_phase():
  {==}

def sig_type_step_turn_phase() -> fn_type(sig_step_turn_phase()):
  a0 => a1 => K.step_turn_phase(a0, a1)

law mean_step_turn_phase:
  for +a0: K.SessPhase
  for +a1: K.TurnTransitionEvent
  {run(d_step_turn_phase(), "step_turn_phase", [Ok{T_TurnTransitionEvent{}, a1}, Ok{T_SessPhase{}, a0}]) == Ok{T_TurnTransitionResult{}, K.step_turn_phase(a0, a1)} : Val}
def mean_step_turn_phase(a0, a1):
  match a0 a1:
    case +phase +ev:
      {==}

def sig_decide_continuity() -> SigTy:
  SigTy{[T_SessPhase{}, Boo{}, Boo{}, Boo{}], T_ContDecision{}}

law sig_match_decide_continuity:
  {def_sig(spec(), "decide_continuity") == Some{antt_sig(sig_decide_continuity())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_continuity():
  {==}

law def_eqs_decide_continuity:
  {def_eqs(spec(), "decide_continuity") == d_decide_continuity() : List<&2, Eq>}
def def_eqs_decide_continuity():
  {==}

def sig_type_decide_continuity() -> fn_type(sig_decide_continuity()):
  a0 => a1 => a2 => a3 => K.decide_continuity(a0, a1, a2, a3)

law mean_decide_continuity:
  for +a0: K.SessPhase
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  {run(d_decide_continuity(), "decide_continuity", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{T_SessPhase{}, a0}]) == Ok{T_ContDecision{}, K.decide_continuity(a0, a1, a2, a3)} : Val}
def mean_decide_continuity(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.PhaseIdle{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseDetachedReady{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseClosed{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseStarting{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseActive{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseParked{} +has_binding +history_matches +is_new_branch:
      {==}
    case K.PhaseDetaching{} +has_binding +history_matches +is_new_branch:
      {==}

def sig_decide_tool_resolution() -> SigTy:
  SigTy{[T_PendingMix{}, Boo{}, Boo{}, Boo{}], T_ToolResAction{}}

law sig_match_decide_tool_resolution:
  {def_sig(spec(), "decide_tool_resolution") == Some{antt_sig(sig_decide_tool_resolution())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_tool_resolution():
  {==}

law def_eqs_decide_tool_resolution:
  {def_eqs(spec(), "decide_tool_resolution") == d_decide_tool_resolution() : List<&2, Eq>}
def def_eqs_decide_tool_resolution():
  {==}

def sig_type_decide_tool_resolution() -> fn_type(sig_decide_tool_resolution()):
  a0 => a1 => a2 => a3 => K.decide_tool_resolution(a0, a1, a2, a3)

law mean_decide_tool_resolution:
  for +a0: K.PendingMix
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  {run(d_decide_tool_resolution(), "decide_tool_resolution", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{T_PendingMix{}, a0}]) == Ok{T_ToolResAction{}, K.decide_tool_resolution(a0, a1, a2, a3)} : Val}
def mean_decide_tool_resolution(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.MixNone{} +tools_changed +controls_changed +system_prompt_changed:
      {==}
    case K.MixAllDetached{} +tools_changed +controls_changed +system_prompt_changed:
      {==}
    case K.MixPartial{} +tools_changed +controls_changed +system_prompt_changed:
      {==}
    case K.MixAllParked{} +tools_changed +controls_changed +system_prompt_changed:
      {==}

def sig_step_call_ev() -> SigTy:
  SigTy{[T_CallEvent{}, T_CallState{}], T_CallState{}}

law sig_match_step_call_ev:
  {def_sig(spec(), "step_call_ev") == Some{antt_sig(sig_step_call_ev())} : Maybe<&2, List<&2, String>>}
def sig_match_step_call_ev():
  {==}

law def_eqs_step_call_ev:
  {def_eqs(spec(), "step_call_ev") == d_step_call_ev() : List<&2, Eq>}
def def_eqs_step_call_ev():
  {==}

def sig_type_step_call_ev() -> fn_type(sig_step_call_ev()):
  a0 => a1 => K.step_call_ev(a0, a1)

law mean_step_call_ev:
  for +a0: K.CallEvent
  for +a1: K.CallState
  {run(d_step_call_ev(), "step_call_ev", [Ok{T_CallState{}, a1}, Ok{T_CallEvent{}, a0}]) == Ok{T_CallState{}, K.step_call_ev(a0, a1)} : Val}
def mean_step_call_ev(a0, a1):
  match a0 a1:
    case K.EvReset{} +st:
      match st:
        case K.CallQueued{}:
          {==}
        case K.CallActive{}:
          {==}
        case K.CallParked{}:
          {==}
        case K.CallDetaching{+es_st_0}:
          {==}
        case K.CallDetached{}:
          {==}
        case K.CallAborted{}:
          {==}
    case K.EvClaim{} K.CallQueued{}:
      {==}
    case K.EvClaim{} K.CallActive{}:
      {==}
    case K.EvClaim{} K.CallParked{}:
      {==}
    case K.EvClaim{} K.CallDetaching{+aborted_0}:
      {==}
    case K.EvClaim{} K.CallDetached{}:
      {==}
    case K.EvClaim{} K.CallAborted{}:
      {==}
    case K.EvPark{} K.CallActive{}:
      {==}
    case K.EvPark{} K.CallQueued{}:
      {==}
    case K.EvPark{} K.CallParked{}:
      {==}
    case K.EvPark{} K.CallDetaching{+aborted_0}:
      {==}
    case K.EvPark{} K.CallDetached{}:
      {==}
    case K.EvPark{} K.CallAborted{}:
      {==}
    case K.EvBeginDetach{} K.CallQueued{}:
      {==}
    case K.EvBeginDetach{} K.CallActive{}:
      {==}
    case K.EvBeginDetach{} K.CallParked{}:
      {==}
    case K.EvBeginDetach{} K.CallDetaching{+aborted_0}:
      {==}
    case K.EvBeginDetach{} K.CallDetached{}:
      {==}
    case K.EvBeginDetach{} K.CallAborted{}:
      {==}
    case K.EvAbort{} K.CallDetaching{+v0}:
      {==}
    case K.EvAbort{} K.CallDetached{}:
      {==}
    case K.EvAbort{} K.CallQueued{}:
      {==}
    case K.EvAbort{} K.CallActive{}:
      {==}
    case K.EvAbort{} K.CallParked{}:
      {==}
    case K.EvAbort{} K.CallAborted{}:
      {==}
    case K.EvFinishDetach{} K.CallDetaching{+v0}:
      {==}
    case K.EvFinishDetach{} K.CallQueued{}:
      {==}
    case K.EvFinishDetach{} K.CallActive{}:
      {==}
    case K.EvFinishDetach{} K.CallParked{}:
      {==}
    case K.EvFinishDetach{} K.CallDetached{}:
      {==}
    case K.EvFinishDetach{} K.CallAborted{}:
      {==}
    case K.EvComplete{} K.CallActive{}:
      {==}
    case K.EvComplete{} K.CallParked{}:
      {==}
    case K.EvComplete{} K.CallQueued{}:
      {==}
    case K.EvComplete{} K.CallDetaching{+aborted_0}:
      {==}
    case K.EvComplete{} K.CallDetached{}:
      {==}
    case K.EvComplete{} K.CallAborted{}:
      {==}

def sig_step_call_state() -> SigTy:
  SigTy{[T_CallState{}, T_CallEvent{}], T_CallState{}}

law sig_match_step_call_state:
  {def_sig(spec(), "step_call_state") == Some{antt_sig(sig_step_call_state())} : Maybe<&2, List<&2, String>>}
def sig_match_step_call_state():
  {==}

law def_eqs_step_call_state:
  {def_eqs(spec(), "step_call_state") == d_step_call_state() : List<&2, Eq>}
def def_eqs_step_call_state():
  {==}

def sig_type_step_call_state() -> fn_type(sig_step_call_state()):
  a0 => a1 => K.step_call_state(a0, a1)

law mean_step_call_state:
  for +a0: K.CallState
  for +a1: K.CallEvent
  {run(d_step_call_state(), "step_call_state", [Ok{T_CallEvent{}, a1}, Ok{T_CallState{}, a0}]) == Ok{T_CallState{}, K.step_call_state(a0, a1)} : Val}
def mean_step_call_state(a0, a1):
  match a0 a1:
    case +st +ev:
      {==}

def sig_call_is_detached_visible() -> SigTy:
  SigTy{[T_CallState{}], Boo{}}

law sig_match_call_is_detached_visible:
  {def_sig(spec(), "call_is_detached_visible") == Some{antt_sig(sig_call_is_detached_visible())} : Maybe<&2, List<&2, String>>}
def sig_match_call_is_detached_visible():
  {==}

law def_eqs_call_is_detached_visible:
  {def_eqs(spec(), "call_is_detached_visible") == d_call_is_detached_visible() : List<&2, Eq>}
def def_eqs_call_is_detached_visible():
  {==}

def sig_type_call_is_detached_visible() -> fn_type(sig_call_is_detached_visible()):
  a0 => K.call_is_detached_visible(a0)

law mean_call_is_detached_visible:
  for +a0: K.CallState
  {run(d_call_is_detached_visible(), "call_is_detached_visible", [Ok{T_CallState{}, a0}]) == Ok{Boo{}, K.call_is_detached_visible(a0)} : Val}
def mean_call_is_detached_visible(a0):
  match a0:
    case K.CallDetached{}:
      {==}
    case K.CallAborted{}:
      {==}
    case K.CallQueued{}:
      {==}
    case K.CallActive{}:
      {==}
    case K.CallParked{}:
      {==}
    case K.CallDetaching{+aborted_0}:
      {==}

def sig_scan_newest_binding() -> SigTy:
  SigTy{[T_BranchList{}], T_BindLookup{}}

law sig_match_scan_newest_binding:
  {def_sig(spec(), "scan_newest_binding") == Some{antt_sig(sig_scan_newest_binding())} : Maybe<&2, List<&2, String>>}
def sig_match_scan_newest_binding():
  {==}

law def_eqs_scan_newest_binding:
  {def_eqs(spec(), "scan_newest_binding") == d_scan_newest_binding() : List<&2, Eq>}
def def_eqs_scan_newest_binding():
  {==}

def sig_type_scan_newest_binding() -> fn_type(sig_scan_newest_binding()):
  a0 => K.scan_newest_binding(a0)

def decided_scan_newest_binding() -> {all_decided(d_scan_newest_binding()) == True{} : Bool}:
  {==}

law mean_fast_scan_newest_binding:
  for +a0: K.BranchList
  {run_fast(d_scan_newest_binding(), "scan_newest_binding", [Ok{T_BranchList{}, a0}]) == Ok{T_BindLookup{}, K.scan_newest_binding(a0)} : Val}
def mean_fast_scan_newest_binding(a0):
  match a0:
    case K.BranchNil{}:
      {==}
    case K.BranchCons{K.BrNone{}, +v0}:
      {==}
    case K.BranchCons{K.BrBindingValid{}, +v0}:
      {==}
    case K.BranchCons{K.BrBindingCorrupt{}, +v0}:
      {==}
    case K.BranchCons{K.BrCompaction{}, +v0}:
      {==}

law mean_scan_newest_binding:
  for +a0: K.BranchList
  {run(d_scan_newest_binding(), "scan_newest_binding", [Ok{T_BranchList{}, a0}]) == Ok{T_BindLookup{}, K.scan_newest_binding(a0)} : Val}
def mean_scan_newest_binding(a0):
  trans(Val, run(d_scan_newest_binding(), "scan_newest_binding", [Ok{T_BranchList{}, a0}]), run_fast(d_scan_newest_binding(), "scan_newest_binding", [Ok{T_BranchList{}, a0}]), Ok{T_BindLookup{}, K.scan_newest_binding(a0)}, run_of_decided(d_scan_newest_binding(), "scan_newest_binding", [Ok{T_BranchList{}, a0}], decided_scan_newest_binding()), mean_fast_scan_newest_binding(a0))

def sig_is_evictable() -> SigTy:
  SigTy{[T_SessPhase{}, Boo{}], Boo{}}

law sig_match_is_evictable:
  {def_sig(spec(), "is_evictable") == Some{antt_sig(sig_is_evictable())} : Maybe<&2, List<&2, String>>}
def sig_match_is_evictable():
  {==}

law def_eqs_is_evictable:
  {def_eqs(spec(), "is_evictable") == d_is_evictable() : List<&2, Eq>}
def def_eqs_is_evictable():
  {==}

def sig_type_is_evictable() -> fn_type(sig_is_evictable()):
  a0 => a1 => K.is_evictable(a0, a1)

law mean_is_evictable:
  for +a0: K.SessPhase
  for +a1: Bool
  {run(d_is_evictable(), "is_evictable", [Ok{Boo{}, a1}, Ok{T_SessPhase{}, a0}]) == Ok{Boo{}, K.is_evictable(a0, a1)} : Val}
def mean_is_evictable(a0, a1):
  match a0 a1:
    case K.PhaseIdle{} +has_pending_tools:
      {==}
    case K.PhaseStarting{} +has_pending_tools:
      {==}
    case K.PhaseActive{} +has_pending_tools:
      {==}
    case K.PhaseParked{} +has_pending_tools:
      {==}
    case K.PhaseDetaching{} +has_pending_tools:
      {==}
    case K.PhaseDetachedReady{} +has_pending_tools:
      {==}
    case K.PhaseClosed{} +has_pending_tools:
      {==}

def sig_decide_workspace_remove() -> SigTy:
  SigTy{[Num{}, Num{}, Boo{}, Boo{}], T_CleanupDecision{}}

law sig_match_decide_workspace_remove:
  {def_sig(spec(), "decide_workspace_remove") == Some{antt_sig(sig_decide_workspace_remove())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_workspace_remove():
  {==}

law def_eqs_decide_workspace_remove:
  {def_eqs(spec(), "decide_workspace_remove") == d_decide_workspace_remove() : List<&2, Eq>}
def def_eqs_decide_workspace_remove():
  {==}

def sig_type_decide_workspace_remove() -> fn_type(sig_decide_workspace_remove()):
  a0 => a1 => a2 => a3 => K.decide_workspace_remove(a0, a1, a2, a3)

def typed_decide_workspace_remove(a0: rg_type(rg_at(rg_needs("decide_workspace_remove"), 0n), Nat), a1: rg_type(rg_at(rg_needs("decide_workspace_remove"), 1n), Nat), a2: rg_type(rg_at(rg_needs("decide_workspace_remove"), 2n), Bool), a3: rg_type(rg_at(rg_needs("decide_workspace_remove"), 3n), Bool)) -> rg_type(rg_gives("decide_workspace_remove"), K.CleanupDecision):
  K.decide_workspace_remove(a0, a1, a2, a3)

law mean_decide_workspace_remove:
  for +a0: Nat
  for +a1: Nat
  for +a2: Bool
  for +a3: Bool
  {run(d_decide_workspace_remove(), "decide_workspace_remove", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{T_CleanupDecision{}, K.decide_workspace_remove(a0, a1, a2, a3)} : Val}
def mean_decide_workspace_remove(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case +expected_gen +current_gen +has_live_owner +in_use:
      {==}

def sig_decide_workspace_prune() -> SigTy:
  SigTy{[Num{}, Num{}, Boo{}, Boo{}], T_CleanupDecision{}}

law sig_match_decide_workspace_prune:
  {def_sig(spec(), "decide_workspace_prune") == Some{antt_sig(sig_decide_workspace_prune())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_workspace_prune():
  {==}

law def_eqs_decide_workspace_prune:
  {def_eqs(spec(), "decide_workspace_prune") == d_decide_workspace_prune() : List<&2, Eq>}
def def_eqs_decide_workspace_prune():
  {==}

def sig_type_decide_workspace_prune() -> fn_type(sig_decide_workspace_prune()):
  a0 => a1 => a2 => a3 => K.decide_workspace_prune(a0, a1, a2, a3)

def typed_decide_workspace_prune(a0: rg_type(rg_at(rg_needs("decide_workspace_prune"), 0n), Nat), a1: rg_type(rg_at(rg_needs("decide_workspace_prune"), 1n), Nat), a2: rg_type(rg_at(rg_needs("decide_workspace_prune"), 2n), Bool), a3: rg_type(rg_at(rg_needs("decide_workspace_prune"), 3n), Bool)) -> rg_type(rg_gives("decide_workspace_prune"), K.CleanupDecision):
  K.decide_workspace_prune(a0, a1, a2, a3)

law mean_decide_workspace_prune:
  for +a0: Nat
  for +a1: Nat
  for +a2: Bool
  for +a3: Bool
  {run(d_decide_workspace_prune(), "decide_workspace_prune", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{T_CleanupDecision{}, K.decide_workspace_prune(a0, a1, a2, a3)} : Val}
def mean_decide_workspace_prune(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case +expected_gen +current_gen +has_live_owner +is_expired:
      {==}

def sig_bridge_stop_check() -> SigTy:
  SigTy{[Boo{}, Num{}, Boo{}], T_BridgeStopDecision{}}

law sig_match_bridge_stop_check:
  {def_sig(spec(), "bridge_stop_check") == Some{antt_sig(sig_bridge_stop_check())} : Maybe<&2, List<&2, String>>}
def sig_match_bridge_stop_check():
  {==}

law def_eqs_bridge_stop_check:
  {def_eqs(spec(), "bridge_stop_check") == d_bridge_stop_check() : List<&2, Eq>}
def def_eqs_bridge_stop_check():
  {==}

def sig_type_bridge_stop_check() -> fn_type(sig_bridge_stop_check()):
  a0 => a1 => a2 => K.bridge_stop_check(a0, a1, a2)

def typed_bridge_stop_check(a0: rg_type(rg_at(rg_needs("bridge_stop_check"), 0n), Bool), a1: rg_type(rg_at(rg_needs("bridge_stop_check"), 1n), Nat), a2: rg_type(rg_at(rg_needs("bridge_stop_check"), 2n), Bool)) -> rg_type(rg_gives("bridge_stop_check"), K.BridgeStopDecision):
  K.bridge_stop_check(a0, a1, a2)

law mean_bridge_stop_check:
  for +a0: Bool
  for +a1: Nat
  for +a2: Bool
  {run(d_bridge_stop_check(), "bridge_stop_check", [Ok{Boo{}, a2}, Ok{Num{}, a1}, Ok{Boo{}, a0}]) == Ok{T_BridgeStopDecision{}, K.bridge_stop_check(a0, a1, a2)} : Val}
def mean_bridge_stop_check(a0, a1, a2):
  match a0 a1 a2:
    case False{} +active_leases +has_pending_io:
      {==}
    case True{} Zero{} +has_pending_io:
      {==}
    case True{} Succ{+v0} +has_pending_io:
      {==}

def sig_decide_bridge_stop_if_idle() -> SigTy:
  SigTy{[T_BridgeState{}], T_BridgeStopDecision{}}

law sig_match_decide_bridge_stop_if_idle:
  {def_sig(spec(), "decide_bridge_stop_if_idle") == Some{antt_sig(sig_decide_bridge_stop_if_idle())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_bridge_stop_if_idle():
  {==}

law def_eqs_decide_bridge_stop_if_idle:
  {def_eqs(spec(), "decide_bridge_stop_if_idle") == d_decide_bridge_stop_if_idle() : List<&2, Eq>}
def def_eqs_decide_bridge_stop_if_idle():
  {==}

def sig_type_decide_bridge_stop_if_idle() -> fn_type(sig_decide_bridge_stop_if_idle()):
  a0 => K.decide_bridge_stop_if_idle(a0)

law mean_decide_bridge_stop_if_idle:
  for +a0: K.BridgeState
  {run(d_decide_bridge_stop_if_idle(), "decide_bridge_stop_if_idle", [Ok{T_BridgeState{}, a0}]) == Ok{T_BridgeStopDecision{}, K.decide_bridge_stop_if_idle(a0)} : Val}
def mean_decide_bridge_stop_if_idle(a0):
  match a0:
    case K.MkBridgeState{+v0, +v1, +v2}:
      {==}

def sig_lookup_session_owner() -> SigTy:
  SigTy{[T_HostReg{}, Num{}], T_OwnerLookup{}}

law sig_match_lookup_session_owner:
  {def_sig(spec(), "lookup_session_owner") == Some{antt_sig(sig_lookup_session_owner())} : Maybe<&2, List<&2, String>>}
def sig_match_lookup_session_owner():
  {==}

law def_eqs_lookup_session_owner:
  {def_eqs(spec(), "lookup_session_owner") == d_lookup_session_owner() : List<&2, Eq>}
def def_eqs_lookup_session_owner():
  {==}

def sig_type_lookup_session_owner() -> fn_type(sig_lookup_session_owner()):
  a0 => a1 => K.lookup_session_owner(a0, a1)

def typed_lookup_session_owner(a0: rg_type(rg_at(rg_needs("lookup_session_owner"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("lookup_session_owner"), 1n), Nat)) -> rg_type(rg_gives("lookup_session_owner"), K.OwnerLookup):
  K.lookup_session_owner(a0, a1)

law mean_lookup_session_owner:
  for +a0: K.HostReg
  for +a1: Nat
  {run(d_lookup_session_owner(), "lookup_session_owner", [Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_OwnerLookup{}, K.lookup_session_owner(a0, a1)} : Val}
def mean_lookup_session_owner(a0, a1):
  match a0 a1:
    case K.RegNil{} +sid:
      {==}
    case K.RegCons{+v0, +v1, +v2} +sid:
      {==}

def sig_remove_owner_step() -> SigTy:
  SigTy{[Boo{}, Num{}, Num{}, T_HostReg{}], T_HostReg{}}

law sig_match_remove_owner_step:
  {def_sig(spec(), "remove_owner_step") == Some{antt_sig(sig_remove_owner_step())} : Maybe<&2, List<&2, String>>}
def sig_match_remove_owner_step():
  {==}

law def_eqs_remove_owner_step:
  {def_eqs(spec(), "remove_owner_step") == d_remove_owner_step() : List<&2, Eq>}
def def_eqs_remove_owner_step():
  {==}

def sig_type_remove_owner_step() -> fn_type(sig_remove_owner_step()):
  a0 => a1 => a2 => a3 => K.remove_owner_step(a0, a1, a2, a3)

def typed_remove_owner_step(a0: rg_type(rg_at(rg_needs("remove_owner_step"), 0n), Bool), a1: rg_type(rg_at(rg_needs("remove_owner_step"), 1n), Nat), a2: rg_type(rg_at(rg_needs("remove_owner_step"), 2n), Nat), a3: rg_type(rg_at(rg_needs("remove_owner_step"), 3n), K.HostReg)) -> rg_type(rg_gives("remove_owner_step"), K.HostReg):
  K.remove_owner_step(a0, a1, a2, a3)

law mean_remove_owner_step:
  for +a0: Bool
  for +a1: Nat
  for +a2: Nat
  for +a3: K.HostReg
  {run(d_remove_owner_step(), "remove_owner_step", [Ok{T_HostReg{}, a3}, Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Boo{}, a0}]) == Ok{T_HostReg{}, K.remove_owner_step(a0, a1, a2, a3)} : Val}
def mean_remove_owner_step(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case True{} +session +owner +rest:
      {==}
    case False{} +session +owner +rest:
      {==}

def sig_remove_owner_sessions() -> SigTy:
  SigTy{[T_HostReg{}, Num{}], T_HostReg{}}

law sig_match_remove_owner_sessions:
  {def_sig(spec(), "remove_owner_sessions") == Some{antt_sig(sig_remove_owner_sessions())} : Maybe<&2, List<&2, String>>}
def sig_match_remove_owner_sessions():
  {==}

law def_eqs_remove_owner_sessions:
  {def_eqs(spec(), "remove_owner_sessions") == d_remove_owner_sessions() : List<&2, Eq>}
def def_eqs_remove_owner_sessions():
  {==}

def sig_type_remove_owner_sessions() -> fn_type(sig_remove_owner_sessions()):
  a0 => a1 => K.remove_owner_sessions(a0, a1)

def typed_remove_owner_sessions(a0: rg_type(rg_at(rg_needs("remove_owner_sessions"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("remove_owner_sessions"), 1n), Nat)) -> rg_type(rg_gives("remove_owner_sessions"), K.HostReg):
  K.remove_owner_sessions(a0, a1)

law mean_remove_owner_sessions:
  for +a0: K.HostReg
  for +a1: Nat
  {run(d_remove_owner_sessions(), "remove_owner_sessions", [Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_HostReg{}, K.remove_owner_sessions(a0, a1)} : Val}
def mean_remove_owner_sessions(a0, a1):
  match a0 a1:
    case K.RegNil{} +closing_owner:
      {==}
    case K.RegCons{+v0, +v1, +v2} +closing_owner:
      {==}

def sig_register_with_lookup() -> SigTy:
  SigTy{[T_OwnerLookup{}, T_HostReg{}, Num{}, Num{}], T_HostReg{}}

law sig_match_register_with_lookup:
  {def_sig(spec(), "register_with_lookup") == Some{antt_sig(sig_register_with_lookup())} : Maybe<&2, List<&2, String>>}
def sig_match_register_with_lookup():
  {==}

law def_eqs_register_with_lookup:
  {def_eqs(spec(), "register_with_lookup") == d_register_with_lookup() : List<&2, Eq>}
def def_eqs_register_with_lookup():
  {==}

def sig_type_register_with_lookup() -> fn_type(sig_register_with_lookup()):
  a0 => a1 => a2 => a3 => K.register_with_lookup(a0, a1, a2, a3)

def typed_register_with_lookup(a0: rg_type(rg_at(rg_needs("register_with_lookup"), 0n), K.OwnerLookup), a1: rg_type(rg_at(rg_needs("register_with_lookup"), 1n), K.HostReg), a2: rg_type(rg_at(rg_needs("register_with_lookup"), 2n), Nat), a3: rg_type(rg_at(rg_needs("register_with_lookup"), 3n), Nat)) -> rg_type(rg_gives("register_with_lookup"), K.HostReg):
  K.register_with_lookup(a0, a1, a2, a3)

law mean_register_with_lookup:
  for +a0: K.OwnerLookup
  for +a1: K.HostReg
  for +a2: Nat
  for +a3: Nat
  {run(d_register_with_lookup(), "register_with_lookup", [Ok{Num{}, a3}, Ok{Num{}, a2}, Ok{T_HostReg{}, a1}, Ok{T_OwnerLookup{}, a0}]) == Ok{T_HostReg{}, K.register_with_lookup(a0, a1, a2, a3)} : Val}
def mean_register_with_lookup(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.OwnerNone{} +reg +sid +owner:
      {==}
    case K.OwnerSome{+v0} +reg +sid +owner:
      {==}

def sig_register_if_unowned() -> SigTy:
  SigTy{[T_HostReg{}, Num{}, Num{}], T_HostReg{}}

law sig_match_register_if_unowned:
  {def_sig(spec(), "register_if_unowned") == Some{antt_sig(sig_register_if_unowned())} : Maybe<&2, List<&2, String>>}
def sig_match_register_if_unowned():
  {==}

law def_eqs_register_if_unowned:
  {def_eqs(spec(), "register_if_unowned") == d_register_if_unowned() : List<&2, Eq>}
def def_eqs_register_if_unowned():
  {==}

def sig_type_register_if_unowned() -> fn_type(sig_register_if_unowned()):
  a0 => a1 => a2 => K.register_if_unowned(a0, a1, a2)

def typed_register_if_unowned(a0: rg_type(rg_at(rg_needs("register_if_unowned"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("register_if_unowned"), 1n), Nat), a2: rg_type(rg_at(rg_needs("register_if_unowned"), 2n), Nat)) -> rg_type(rg_gives("register_if_unowned"), K.HostReg):
  K.register_if_unowned(a0, a1, a2)

law mean_register_if_unowned:
  for +a0: K.HostReg
  for +a1: Nat
  for +a2: Nat
  {run(d_register_if_unowned(), "register_if_unowned", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_HostReg{}, K.register_if_unowned(a0, a1, a2)} : Val}
def mean_register_if_unowned(a0, a1, a2):
  match a0 a1 a2:
    case +reg +sid +owner:
      {==}

def sig_step_host_event() -> SigTy:
  SigTy{[T_HostReg{}, T_HostEvent{}], T_HostReg{}}

law sig_match_step_host_event:
  {def_sig(spec(), "step_host_event") == Some{antt_sig(sig_step_host_event())} : Maybe<&2, List<&2, String>>}
def sig_match_step_host_event():
  {==}

law def_eqs_step_host_event:
  {def_eqs(spec(), "step_host_event") == d_step_host_event() : List<&2, Eq>}
def def_eqs_step_host_event():
  {==}

def sig_type_step_host_event() -> fn_type(sig_step_host_event()):
  a0 => a1 => K.step_host_event(a0, a1)

law mean_step_host_event:
  for +a0: K.HostReg
  for +a1: K.HostEvent
  {run(d_step_host_event(), "step_host_event", [Ok{T_HostEvent{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_HostReg{}, K.step_host_event(a0, a1)} : Val}
def mean_step_host_event(a0, a1):
  match a0 a1:
    case +reg K.HostRegister{+v1, +v2}:
      {==}
    case +reg K.HostClaim{+v1, +v2}:
      {==}
    case +reg K.HostShutdown{+v1}:
      {==}

def sig_replay_host_history_on() -> SigTy:
  SigTy{[T_HostHistory{}, T_HostReg{}], T_HostReg{}}

law sig_match_replay_host_history_on:
  {def_sig(spec(), "replay_host_history_on") == Some{antt_sig(sig_replay_host_history_on())} : Maybe<&2, List<&2, String>>}
def sig_match_replay_host_history_on():
  {==}

law def_eqs_replay_host_history_on:
  {def_eqs(spec(), "replay_host_history_on") == d_replay_host_history_on() : List<&2, Eq>}
def def_eqs_replay_host_history_on():
  {==}

def sig_type_replay_host_history_on() -> fn_type(sig_replay_host_history_on()):
  a0 => a1 => K.replay_host_history_on(a0, a1)

law mean_replay_host_history_on:
  for +a0: K.HostHistory
  for +a1: K.HostReg
  {run(d_replay_host_history_on(), "replay_host_history_on", [Ok{T_HostReg{}, a1}, Ok{T_HostHistory{}, a0}]) == Ok{T_HostReg{}, K.replay_host_history_on(a0, a1)} : Val}
def mean_replay_host_history_on(a0, a1):
  match a0 a1:
    case K.HistNil{} +base:
      {==}
    case K.HistCons{+v0, +v1} +base:
      {==}

def sig_replay_host_history() -> SigTy:
  SigTy{[T_HostHistory{}], T_HostReg{}}

law sig_match_replay_host_history:
  {def_sig(spec(), "replay_host_history") == Some{antt_sig(sig_replay_host_history())} : Maybe<&2, List<&2, String>>}
def sig_match_replay_host_history():
  {==}

law def_eqs_replay_host_history:
  {def_eqs(spec(), "replay_host_history") == d_replay_host_history() : List<&2, Eq>}
def def_eqs_replay_host_history():
  {==}

def sig_type_replay_host_history() -> fn_type(sig_replay_host_history()):
  a0 => K.replay_host_history(a0)

law mean_replay_host_history:
  for +a0: K.HostHistory
  {run(d_replay_host_history(), "replay_host_history", [Ok{T_HostHistory{}, a0}]) == Ok{T_HostReg{}, K.replay_host_history(a0)} : Val}
def mean_replay_host_history(a0):
  match a0:
    case +hist:
      {==}

def sig_allows_claim_for_lookup() -> SigTy:
  SigTy{[T_OwnerLookup{}, Num{}], T_ClaimDecision{}}

law sig_match_allows_claim_for_lookup:
  {def_sig(spec(), "allows_claim_for_lookup") == Some{antt_sig(sig_allows_claim_for_lookup())} : Maybe<&2, List<&2, String>>}
def sig_match_allows_claim_for_lookup():
  {==}

law def_eqs_allows_claim_for_lookup:
  {def_eqs(spec(), "allows_claim_for_lookup") == d_allows_claim_for_lookup() : List<&2, Eq>}
def def_eqs_allows_claim_for_lookup():
  {==}

def sig_type_allows_claim_for_lookup() -> fn_type(sig_allows_claim_for_lookup()):
  a0 => a1 => K.allows_claim_for_lookup(a0, a1)

def typed_allows_claim_for_lookup(a0: rg_type(rg_at(rg_needs("allows_claim_for_lookup"), 0n), K.OwnerLookup), a1: rg_type(rg_at(rg_needs("allows_claim_for_lookup"), 1n), Nat)) -> rg_type(rg_gives("allows_claim_for_lookup"), K.ClaimDecision):
  K.allows_claim_for_lookup(a0, a1)

law mean_allows_claim_for_lookup:
  for +a0: K.OwnerLookup
  for +a1: Nat
  {run(d_allows_claim_for_lookup(), "allows_claim_for_lookup", [Ok{Num{}, a1}, Ok{T_OwnerLookup{}, a0}]) == Ok{T_ClaimDecision{}, K.allows_claim_for_lookup(a0, a1)} : Val}
def mean_allows_claim_for_lookup(a0, a1):
  match a0 a1:
    case K.OwnerNone{} +caller:
      {==}
    case K.OwnerSome{+v0} +caller:
      {==}

def sig_host_allows_claim() -> SigTy:
  SigTy{[T_HostReg{}, Num{}, Num{}], T_ClaimDecision{}}

law sig_match_host_allows_claim:
  {def_sig(spec(), "host_allows_claim") == Some{antt_sig(sig_host_allows_claim())} : Maybe<&2, List<&2, String>>}
def sig_match_host_allows_claim():
  {==}

law def_eqs_host_allows_claim:
  {def_eqs(spec(), "host_allows_claim") == d_host_allows_claim() : List<&2, Eq>}
def def_eqs_host_allows_claim():
  {==}

def sig_type_host_allows_claim() -> fn_type(sig_host_allows_claim()):
  a0 => a1 => a2 => K.host_allows_claim(a0, a1, a2)

def typed_host_allows_claim(a0: rg_type(rg_at(rg_needs("host_allows_claim"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("host_allows_claim"), 1n), Nat), a2: rg_type(rg_at(rg_needs("host_allows_claim"), 2n), Nat)) -> rg_type(rg_gives("host_allows_claim"), K.ClaimDecision):
  K.host_allows_claim(a0, a1, a2)

law mean_host_allows_claim:
  for +a0: K.HostReg
  for +a1: Nat
  for +a2: Nat
  {run(d_host_allows_claim(), "host_allows_claim", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_ClaimDecision{}, K.host_allows_claim(a0, a1, a2)} : Val}
def mean_host_allows_claim(a0, a1, a2):
  match a0 a1 a2:
    case +reg +sid +caller:
      {==}

def sig_closes_for_lookup() -> SigTy:
  SigTy{[T_OwnerLookup{}, Num{}], T_ShutdownAction{}}

law sig_match_closes_for_lookup:
  {def_sig(spec(), "closes_for_lookup") == Some{antt_sig(sig_closes_for_lookup())} : Maybe<&2, List<&2, String>>}
def sig_match_closes_for_lookup():
  {==}

law def_eqs_closes_for_lookup:
  {def_eqs(spec(), "closes_for_lookup") == d_closes_for_lookup() : List<&2, Eq>}
def def_eqs_closes_for_lookup():
  {==}

def sig_type_closes_for_lookup() -> fn_type(sig_closes_for_lookup()):
  a0 => a1 => K.closes_for_lookup(a0, a1)

def typed_closes_for_lookup(a0: rg_type(rg_at(rg_needs("closes_for_lookup"), 0n), K.OwnerLookup), a1: rg_type(rg_at(rg_needs("closes_for_lookup"), 1n), Nat)) -> rg_type(rg_gives("closes_for_lookup"), K.ShutdownAction):
  K.closes_for_lookup(a0, a1)

law mean_closes_for_lookup:
  for +a0: K.OwnerLookup
  for +a1: Nat
  {run(d_closes_for_lookup(), "closes_for_lookup", [Ok{Num{}, a1}, Ok{T_OwnerLookup{}, a0}]) == Ok{T_ShutdownAction{}, K.closes_for_lookup(a0, a1)} : Val}
def mean_closes_for_lookup(a0, a1):
  match a0 a1:
    case K.OwnerNone{} +closing_owner:
      {==}
    case K.OwnerSome{+v0} +closing_owner:
      {==}

def sig_host_session_closes_on_shutdown() -> SigTy:
  SigTy{[T_HostReg{}, Num{}, Num{}], T_ShutdownAction{}}

law sig_match_host_session_closes_on_shutdown:
  {def_sig(spec(), "host_session_closes_on_shutdown") == Some{antt_sig(sig_host_session_closes_on_shutdown())} : Maybe<&2, List<&2, String>>}
def sig_match_host_session_closes_on_shutdown():
  {==}

law def_eqs_host_session_closes_on_shutdown:
  {def_eqs(spec(), "host_session_closes_on_shutdown") == d_host_session_closes_on_shutdown() : List<&2, Eq>}
def def_eqs_host_session_closes_on_shutdown():
  {==}

def sig_type_host_session_closes_on_shutdown() -> fn_type(sig_host_session_closes_on_shutdown()):
  a0 => a1 => a2 => K.host_session_closes_on_shutdown(a0, a1, a2)

def typed_host_session_closes_on_shutdown(a0: rg_type(rg_at(rg_needs("host_session_closes_on_shutdown"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("host_session_closes_on_shutdown"), 1n), Nat), a2: rg_type(rg_at(rg_needs("host_session_closes_on_shutdown"), 2n), Nat)) -> rg_type(rg_gives("host_session_closes_on_shutdown"), K.ShutdownAction):
  K.host_session_closes_on_shutdown(a0, a1, a2)

law mean_host_session_closes_on_shutdown:
  for +a0: K.HostReg
  for +a1: Nat
  for +a2: Nat
  {run(d_host_session_closes_on_shutdown(), "host_session_closes_on_shutdown", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_ShutdownAction{}, K.host_session_closes_on_shutdown(a0, a1, a2)} : Val}
def mean_host_session_closes_on_shutdown(a0, a1, a2):
  match a0 a1 a2:
    case +reg +closing_owner +sid:
      {==}

def sig_binding_target_for_unowned() -> SigTy:
  SigTy{[T_HostReg{}, Num{}], T_BindingTarget{}}

law sig_match_binding_target_for_unowned:
  {def_sig(spec(), "binding_target_for_unowned") == Some{antt_sig(sig_binding_target_for_unowned())} : Maybe<&2, List<&2, String>>}
def sig_match_binding_target_for_unowned():
  {==}

law def_eqs_binding_target_for_unowned:
  {def_eqs(spec(), "binding_target_for_unowned") == d_binding_target_for_unowned() : List<&2, Eq>}
def def_eqs_binding_target_for_unowned():
  {==}

def sig_type_binding_target_for_unowned() -> fn_type(sig_binding_target_for_unowned()):
  a0 => a1 => K.binding_target_for_unowned(a0, a1)

def typed_binding_target_for_unowned(a0: rg_type(rg_at(rg_needs("binding_target_for_unowned"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("binding_target_for_unowned"), 1n), Nat)) -> rg_type(rg_gives("binding_target_for_unowned"), K.BindingTarget):
  K.binding_target_for_unowned(a0, a1)

law mean_binding_target_for_unowned:
  for +a0: K.HostReg
  for +a1: Nat
  {run(d_binding_target_for_unowned(), "binding_target_for_unowned", [Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_BindingTarget{}, K.binding_target_for_unowned(a0, a1)} : Val}
def mean_binding_target_for_unowned(a0, a1):
  match a0 a1:
    case K.RegNil{} +caller:
      {==}
    case K.RegCons{+v0, +v1, +v2} +caller:
      {==}

def sig_binding_target_for_lookup() -> SigTy:
  SigTy{[T_OwnerLookup{}, T_HostReg{}, Num{}], T_BindingTarget{}}

law sig_match_binding_target_for_lookup:
  {def_sig(spec(), "binding_target_for_lookup") == Some{antt_sig(sig_binding_target_for_lookup())} : Maybe<&2, List<&2, String>>}
def sig_match_binding_target_for_lookup():
  {==}

law def_eqs_binding_target_for_lookup:
  {def_eqs(spec(), "binding_target_for_lookup") == d_binding_target_for_lookup() : List<&2, Eq>}
def def_eqs_binding_target_for_lookup():
  {==}

def sig_type_binding_target_for_lookup() -> fn_type(sig_binding_target_for_lookup()):
  a0 => a1 => a2 => K.binding_target_for_lookup(a0, a1, a2)

def typed_binding_target_for_lookup(a0: rg_type(rg_at(rg_needs("binding_target_for_lookup"), 0n), K.OwnerLookup), a1: rg_type(rg_at(rg_needs("binding_target_for_lookup"), 1n), K.HostReg), a2: rg_type(rg_at(rg_needs("binding_target_for_lookup"), 2n), Nat)) -> rg_type(rg_gives("binding_target_for_lookup"), K.BindingTarget):
  K.binding_target_for_lookup(a0, a1, a2)

law mean_binding_target_for_lookup:
  for +a0: K.OwnerLookup
  for +a1: K.HostReg
  for +a2: Nat
  {run(d_binding_target_for_lookup(), "binding_target_for_lookup", [Ok{Num{}, a2}, Ok{T_HostReg{}, a1}, Ok{T_OwnerLookup{}, a0}]) == Ok{T_BindingTarget{}, K.binding_target_for_lookup(a0, a1, a2)} : Val}
def mean_binding_target_for_lookup(a0, a1, a2):
  match a0 a1 a2:
    case K.OwnerSome{+v0} +reg +caller:
      {==}
    case K.OwnerNone{} +reg +caller:
      {==}

def sig_decide_host_binding_target() -> SigTy:
  SigTy{[T_HostReg{}, Num{}, Num{}], T_BindingTarget{}}

law sig_match_decide_host_binding_target:
  {def_sig(spec(), "decide_host_binding_target") == Some{antt_sig(sig_decide_host_binding_target())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_host_binding_target():
  {==}

law def_eqs_decide_host_binding_target:
  {def_eqs(spec(), "decide_host_binding_target") == d_decide_host_binding_target() : List<&2, Eq>}
def def_eqs_decide_host_binding_target():
  {==}

def sig_type_decide_host_binding_target() -> fn_type(sig_decide_host_binding_target()):
  a0 => a1 => a2 => K.decide_host_binding_target(a0, a1, a2)

def typed_decide_host_binding_target(a0: rg_type(rg_at(rg_needs("decide_host_binding_target"), 0n), K.HostReg), a1: rg_type(rg_at(rg_needs("decide_host_binding_target"), 1n), Nat), a2: rg_type(rg_at(rg_needs("decide_host_binding_target"), 2n), Nat)) -> rg_type(rg_gives("decide_host_binding_target"), K.BindingTarget):
  K.decide_host_binding_target(a0, a1, a2)

law mean_decide_host_binding_target:
  for +a0: K.HostReg
  for +a1: Nat
  for +a2: Nat
  {run(d_decide_host_binding_target(), "decide_host_binding_target", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{T_HostReg{}, a0}]) == Ok{T_BindingTarget{}, K.decide_host_binding_target(a0, a1, a2)} : Val}
def mean_decide_host_binding_target(a0, a1, a2):
  match a0 a1 a2:
    case +reg +sid +caller:
      {==}

def sig_host_event_is_shutdown_of() -> SigTy:
  SigTy{[T_HostEvent{}, Num{}], Boo{}}

law sig_match_host_event_is_shutdown_of:
  {def_sig(spec(), "host_event_is_shutdown_of") == Some{antt_sig(sig_host_event_is_shutdown_of())} : Maybe<&2, List<&2, String>>}
def sig_match_host_event_is_shutdown_of():
  {==}

law def_eqs_host_event_is_shutdown_of:
  {def_eqs(spec(), "host_event_is_shutdown_of") == d_host_event_is_shutdown_of() : List<&2, Eq>}
def def_eqs_host_event_is_shutdown_of():
  {==}

def sig_type_host_event_is_shutdown_of() -> fn_type(sig_host_event_is_shutdown_of()):
  a0 => a1 => K.host_event_is_shutdown_of(a0, a1)

def typed_host_event_is_shutdown_of(a0: rg_type(rg_at(rg_needs("host_event_is_shutdown_of"), 0n), K.HostEvent), a1: rg_type(rg_at(rg_needs("host_event_is_shutdown_of"), 1n), Nat)) -> rg_type(rg_gives("host_event_is_shutdown_of"), Bool):
  K.host_event_is_shutdown_of(a0, a1)

law mean_host_event_is_shutdown_of:
  for +a0: K.HostEvent
  for +a1: Nat
  {run(d_host_event_is_shutdown_of(), "host_event_is_shutdown_of", [Ok{Num{}, a1}, Ok{T_HostEvent{}, a0}]) == Ok{Boo{}, K.host_event_is_shutdown_of(a0, a1)} : Val}
def mean_host_event_is_shutdown_of(a0, a1):
  match a0 a1:
    case K.HostRegister{+v0, +v1} +target_owner:
      {==}
    case K.HostClaim{+v0, +v1} +target_owner:
      {==}
    case K.HostShutdown{+v0} +target_owner:
      {==}

def sig_host_history_avoids_shutdown() -> SigTy:
  SigTy{[T_HostHistory{}, Num{}], Boo{}}

law sig_match_host_history_avoids_shutdown:
  {def_sig(spec(), "host_history_avoids_shutdown") == Some{antt_sig(sig_host_history_avoids_shutdown())} : Maybe<&2, List<&2, String>>}
def sig_match_host_history_avoids_shutdown():
  {==}

law def_eqs_host_history_avoids_shutdown:
  {def_eqs(spec(), "host_history_avoids_shutdown") == d_host_history_avoids_shutdown() : List<&2, Eq>}
def def_eqs_host_history_avoids_shutdown():
  {==}

def sig_type_host_history_avoids_shutdown() -> fn_type(sig_host_history_avoids_shutdown()):
  a0 => a1 => K.host_history_avoids_shutdown(a0, a1)

def typed_host_history_avoids_shutdown(a0: rg_type(rg_at(rg_needs("host_history_avoids_shutdown"), 0n), K.HostHistory), a1: rg_type(rg_at(rg_needs("host_history_avoids_shutdown"), 1n), Nat)) -> rg_type(rg_gives("host_history_avoids_shutdown"), Bool):
  K.host_history_avoids_shutdown(a0, a1)

law mean_host_history_avoids_shutdown:
  for +a0: K.HostHistory
  for +a1: Nat
  {run(d_host_history_avoids_shutdown(), "host_history_avoids_shutdown", [Ok{Num{}, a1}, Ok{T_HostHistory{}, a0}]) == Ok{Boo{}, K.host_history_avoids_shutdown(a0, a1)} : Val}
def mean_host_history_avoids_shutdown(a0, a1):
  match a0 a1:
    case K.HistNil{} +target_owner:
      {==}
    case K.HistCons{+v0, +v1} +target_owner:
      {==}

def sig_is_delta_decision() -> SigTy:
  SigTy{[T_ContDecision{}], Boo{}}

law sig_match_is_delta_decision:
  {def_sig(spec(), "is_delta_decision") == Some{antt_sig(sig_is_delta_decision())} : Maybe<&2, List<&2, String>>}
def sig_match_is_delta_decision():
  {==}

law def_eqs_is_delta_decision:
  {def_eqs(spec(), "is_delta_decision") == d_is_delta_decision() : List<&2, Eq>}
def def_eqs_is_delta_decision():
  {==}

def sig_type_is_delta_decision() -> fn_type(sig_is_delta_decision()):
  a0 => L.is_delta_decision(a0)

law mean_is_delta_decision:
  for +a0: K.ContDecision
  {run(d_is_delta_decision(), "is_delta_decision", [Ok{T_ContDecision{}, a0}]) == Ok{Boo{}, L.is_delta_decision(a0)} : Val}
def mean_is_delta_decision(a0):
  match a0:
    case K.ContDeltaIdle{}:
      {==}
    case K.ContResume{}:
      {==}
    case K.ContFreshSpawn{}:
      {==}
    case K.ContBusyError{}:
      {==}

def sig_is_idle_phase() -> SigTy:
  SigTy{[T_SessPhase{}], Boo{}}

law sig_match_is_idle_phase:
  {def_sig(spec(), "is_idle_phase") == Some{antt_sig(sig_is_idle_phase())} : Maybe<&2, List<&2, String>>}
def sig_match_is_idle_phase():
  {==}

law def_eqs_is_idle_phase:
  {def_eqs(spec(), "is_idle_phase") == d_is_idle_phase() : List<&2, Eq>}
def def_eqs_is_idle_phase():
  {==}

def sig_type_is_idle_phase() -> fn_type(sig_is_idle_phase()):
  a0 => L.is_idle_phase(a0)

law mean_is_idle_phase:
  for +a0: K.SessPhase
  {run(d_is_idle_phase(), "is_idle_phase", [Ok{T_SessPhase{}, a0}]) == Ok{Boo{}, L.is_idle_phase(a0)} : Val}
def mean_is_idle_phase(a0):
  match a0:
    case K.PhaseIdle{}:
      {==}
    case K.PhaseStarting{}:
      {==}
    case K.PhaseActive{}:
      {==}
    case K.PhaseParked{}:
      {==}
    case K.PhaseDetaching{}:
      {==}
    case K.PhaseDetachedReady{}:
      {==}
    case K.PhaseClosed{}:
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
    KType{["#[derive(Clone, Copy)]"], Enum{}, "SessPhase", [Member{"PhaseIdle", [], [], "PhaseIdle"}, Member{"PhaseStarting", [], [], "PhaseStarting"}, Member{"PhaseActive", [], [], "PhaseActive"}, Member{"PhaseParked", [], [], "PhaseParked"}, Member{"PhaseDetaching", [], [], "PhaseDetaching"}, Member{"PhaseDetachedReady", [], [], "PhaseDetachedReady"}, Member{"PhaseClosed", [], [], "PhaseClosed"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "TurnTransitionResult", [Member{"TurnTransitionResult", ["allowed", "next_phase", "turn_active"], ["bool", "SessPhase", "bool"], "MkTurnTransition"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "TurnTransitionEvent", [Member{"TurnBeginDispatch", [], [], "TurnBeginDispatch"}, Member{"TurnResumeParked", [], [], "TurnResumeParked"}, Member{"TurnEndOrCancel", [], [], "TurnEndOrCancel"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ContDecision", [Member{"ContResume", [], [], "ContResume"}, Member{"ContDeltaIdle", [], [], "ContDeltaIdle"}, Member{"ContFreshSpawn", [], [], "ContFreshSpawn"}, Member{"ContBusyError", [], [], "ContBusyError"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "PendingMix", [Member{"MixNone", [], [], "MixNone"}, Member{"MixAllParked", [], [], "MixAllParked"}, Member{"MixAllDetached", [], [], "MixAllDetached"}, Member{"MixPartial", [], [], "MixPartial"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ToolResAction", [Member{"ResNoOp", [], [], "ResNoOp"}, Member{"ResReplyParked", [], [], "ResReplyParked"}, Member{"ResDetachFirst", [], [], "ResDetachFirst"}, Member{"ResReplyDetached", [], [], "ResReplyDetached"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "CallEvent", [Member{"EvClaim", [], [], "EvClaim"}, Member{"EvPark", [], [], "EvPark"}, Member{"EvBeginDetach", [], [], "EvBeginDetach"}, Member{"EvAbort", [], [], "EvAbort"}, Member{"EvFinishDetach", [], [], "EvFinishDetach"}, Member{"EvComplete", [], [], "EvComplete"}, Member{"EvReset", [], [], "EvReset"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "CallState", [Member{"CallQueued", [], [], "CallQueued"}, Member{"CallActive", [], [], "CallActive"}, Member{"CallParked", [], [], "CallParked"}, Member{"CallDetaching", ["aborted"], ["bool"], "CallDetaching"}, Member{"CallDetached", [], [], "CallDetached"}, Member{"CallAborted", [], [], "CallAborted"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BranchEntryKind", [Member{"BrNone", [], [], "BrNone"}, Member{"BrBindingValid", [], [], "BrBindingValid"}, Member{"BrBindingCorrupt", [], [], "BrBindingCorrupt"}, Member{"BrCompaction", [], [], "BrCompaction"}], False{}},
    KType{["#[derive(Clone, Drop)]", "#[total]"], Enum{}, "BranchList", [Member{"BranchNil", [], [], "BranchNil"}, Member{"BranchCons", ["head", "tail"], ["BranchEntryKind", "Box<BranchList>"], "BranchCons"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BindLookup", [Member{"BindNone", [], [], "BindNone"}, Member{"BindFound", [], [], "BindFound"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "CleanupDecision", [Member{"RemoveNow", [], [], "RemoveNow"}, Member{"PreserveLiveOwner", [], [], "PreserveLiveOwner"}, Member{"PreserveGenMismatch", [], [], "PreserveGenMismatch"}, Member{"PreserveInUse", [], [], "PreserveInUse"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BridgeStopDecision", [Member{"KeepBridge", [], [], "KeepBridge"}, Member{"StopBridge", [], [], "StopBridge"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "BridgeState", [Member{"BridgeState", ["is_running", "active_leases", "has_pending_io"], ["bool", "u64", "bool"], "MkBridgeState"}], False{}},
    KType{["#[derive(Clone, Drop)]", "#[total]"], Enum{}, "HostReg", [Member{"RegNil", [], [], "RegNil"}, Member{"RegCons", ["session", "owner", "tail"], ["u64", "u64", "Box<HostReg>"], "RegCons"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "OwnerLookup", [Member{"OwnerNone", [], [], "OwnerNone"}, Member{"OwnerSome", ["owner"], ["u64"], "OwnerSome"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "HostEvent", [Member{"HostRegister", ["session", "owner"], ["u64", "u64"], "HostRegister"}, Member{"HostClaim", ["session", "owner"], ["u64", "u64"], "HostClaim"}, Member{"HostShutdown", ["owner"], ["u64"], "HostShutdown"}], False{}},
    KType{["#[derive(Clone, Drop)]", "#[total]"], Enum{}, "HostHistory", [Member{"HistNil", [], [], "HistNil"}, Member{"HistCons", ["ev", "tail"], ["HostEvent", "Box<HostHistory>"], "HistCons"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ClaimDecision", [Member{"ClaimAllow", [], [], "ClaimAllow"}, Member{"ClaimDeny", [], [], "ClaimDeny"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ShutdownAction", [Member{"KeepSession", [], [], "KeepSession"}, Member{"CloseSession", [], [], "CloseSession"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BindingTarget", [Member{"BindDrop", [], [], "BindDrop"}, Member{"BindToOwner", ["owner"], ["u64"], "BindToOwner"}], False{}},
    KFn{True{}, [], "can_dispatch_prompt", [Member{"phase", [], ["SessPhase"], ""}], "bool", None{}, "can_dispatch_prompt", ["    match phase {", "        SessPhase::PhaseIdle => true,", "        SessPhase::PhaseDetachedReady => true,", "        b2r_local0 => false,", "    }"]},
    KFn{True{}, [], "turn_transition_allowed", [Member{"res", [], ["TurnTransitionResult"], ""}], "bool", None{}, "turn_transition_allowed", ["    match res {", "        TurnTransitionResult { allowed: b2r_local1, next_phase: b2r_local2, turn_active: b2r_local3 } => b2r_local1,", "    }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum SessPhase {", "    PhaseIdle,", "    PhaseStarting,", "    PhaseActive,", "    PhaseParked,", "    PhaseDetaching,", "    PhaseDetachedReady,", "    PhaseClosed,", "}", "", "impl Model for SessPhase {", "    ghost Value = { specs.SessPhase };", "    ghost PhaseIdle = { specs.PhaseIdle };", "    ghost PhaseStarting = { specs.PhaseStarting };", "    ghost PhaseActive = { specs.PhaseActive };", "    ghost PhaseParked = { specs.PhaseParked };", "    ghost PhaseDetaching = { specs.PhaseDetaching };", "    ghost PhaseDetachedReady = { specs.PhaseDetachedReady };", "    ghost PhaseClosed = { specs.PhaseClosed };", "}", "", "#[derive(Clone, Copy)]", "pub struct TurnTransitionResult {", "    pub allowed: bool,", "    pub next_phase: SessPhase,", "    pub turn_active: bool,", "}", "", "impl Model for TurnTransitionResult {", "    ghost Value = { specs.TurnTransitionResult };", "    ghost TurnTransitionResult = { λ allowed next_phase turn_active. specs.MkTurnTransition allowed next_phase turn_active };", "}", "", "#[derive(Clone, Copy)]", "pub enum TurnTransitionEvent {", "    TurnBeginDispatch,", "    TurnResumeParked,", "    TurnEndOrCancel,", "}", "", "impl Model for TurnTransitionEvent {", "    ghost Value = { specs.TurnTransitionEvent };", "    ghost TurnBeginDispatch = { specs.TurnBeginDispatch };", "    ghost TurnResumeParked = { specs.TurnResumeParked };", "    ghost TurnEndOrCancel = { specs.TurnEndOrCancel };", "}", "", "#[derive(Clone, Copy)]", "pub enum ContDecision {", "    ContResume,", "    ContDeltaIdle,", "    ContFreshSpawn,", "    ContBusyError,", "}", "", "impl Model for ContDecision {", "    ghost Value = { specs.ContDecision };", "    ghost ContResume = { specs.ContResume };", "    ghost ContDeltaIdle = { specs.ContDeltaIdle };", "    ghost ContFreshSpawn = { specs.ContFreshSpawn };", "    ghost ContBusyError = { specs.ContBusyError };", "}", "", "#[derive(Clone, Copy)]", "pub enum PendingMix {", "    MixNone,", "    MixAllParked,", "    MixAllDetached,", "    MixPartial,", "}", "", "impl Model for PendingMix {", "    ghost Value = { specs.PendingMix };", "    ghost MixNone = { specs.MixNone };", "    ghost MixAllParked = { specs.MixAllParked };", "    ghost MixAllDetached = { specs.MixAllDetached };", "    ghost MixPartial = { specs.MixPartial };", "}", "", "#[derive(Clone, Copy)]", "pub enum ToolResAction {", "    ResNoOp,", "    ResReplyParked,", "    ResDetachFirst,", "    ResReplyDetached,", "}", "", "impl Model for ToolResAction {", "    ghost Value = { specs.ToolResAction };", "    ghost ResNoOp = { specs.ResNoOp };", "    ghost ResReplyParked = { specs.ResReplyParked };", "    ghost ResDetachFirst = { specs.ResDetachFirst };", "    ghost ResReplyDetached = { specs.ResReplyDetached };", "}", "", "#[derive(Clone, Copy)]", "pub enum CallEvent {", "    EvClaim,", "    EvPark,", "    EvBeginDetach,", "    EvAbort,", "    EvFinishDetach,", "    EvComplete,", "    EvReset,", "}", "", "impl Model for CallEvent {", "    ghost Value = { specs.CallEvent };", "    ghost EvClaim = { specs.EvClaim };", "    ghost EvPark = { specs.EvPark };", "    ghost EvBeginDetach = { specs.EvBeginDetach };", "    ghost EvAbort = { specs.EvAbort };", "    ghost EvFinishDetach = { specs.EvFinishDetach };", "    ghost EvComplete = { specs.EvComplete };", "    ghost EvReset = { specs.EvReset };", "}", "", "#[derive(Clone, Copy)]", "pub enum CallState {", "    CallQueued,", "    CallActive,", "    CallParked,", "    CallDetaching(bool),", "    CallDetached,", "    CallAborted,", "}", "", "impl Model for CallState {", "    ghost Value = { specs.CallState };", "    ghost CallQueued = { specs.CallQueued };", "    ghost CallActive = { specs.CallActive };", "    ghost CallParked = { specs.CallParked };", "    ghost CallDetaching = { λ aborted. specs.CallDetaching aborted };", "    ghost CallDetached = { specs.CallDetached };", "    ghost CallAborted = { specs.CallAborted };", "}", "", "#[derive(Clone, Copy)]", "pub enum BranchEntryKind {", "    BrNone,", "    BrBindingValid,", "    BrBindingCorrupt,", "    BrCompaction,", "}", "", "impl Model for BranchEntryKind {", "    ghost Value = { specs.BranchEntryKind };", "    ghost BrNone = { specs.BrNone };", "    ghost BrBindingValid = { specs.BrBindingValid };", "    ghost BrBindingCorrupt = { specs.BrBindingCorrupt };", "    ghost BrCompaction = { specs.BrCompaction };", "}", "", "#[derive(Clone, Drop)]", "#[total]", "pub enum BranchList {", "    BranchNil,", "    BranchCons(BranchEntryKind, Box<BranchList>),", "}", "", "impl Model for BranchList {", "    ghost Value = { specs.BranchList };", "    ghost BranchNil = { specs.BranchNil };", "    ghost BranchCons = { λ head tail. specs.BranchCons head tail };", "}", "", "#[derive(Clone, Copy)]", "pub enum BindLookup {", "    BindNone,", "    BindFound,", "}", "", "impl Model for BindLookup {", "    ghost Value = { specs.BindLookup };", "    ghost BindNone = { specs.BindNone };", "    ghost BindFound = { specs.BindFound };", "}", "", "#[derive(Clone, Copy)]", "pub enum CleanupDecision {", "    RemoveNow,", "    PreserveLiveOwner,", "    PreserveGenMismatch,", "    PreserveInUse,", "}", "", "impl Model for CleanupDecision {", "    ghost Value = { specs.CleanupDecision };", "    ghost RemoveNow = { specs.RemoveNow };", "    ghost PreserveLiveOwner = { specs.PreserveLiveOwner };", "    ghost PreserveGenMismatch = { specs.PreserveGenMismatch };", "    ghost PreserveInUse = { specs.PreserveInUse };", "}", "", "#[derive(Clone, Copy)]", "pub enum BridgeStopDecision {", "    KeepBridge,", "    StopBridge,", "}", "", "impl Model for BridgeStopDecision {", "    ghost Value = { specs.BridgeStopDecision };", "    ghost KeepBridge = { specs.KeepBridge };", "    ghost StopBridge = { specs.StopBridge };", "}", "", "#[derive(Clone, Copy)]", "pub struct BridgeState {", "    pub is_running: bool,", "    pub active_leases: u64,", "    pub has_pending_io: bool,", "}", "", "impl Model for BridgeState {", "    ghost Value = { specs.BridgeState };", "    ghost BridgeState = { λ is_running active_leases has_pending_io. specs.MkBridgeState is_running active_leases has_pending_io };", "}", "", "#[derive(Clone, Drop)]", "#[total]", "pub enum HostReg {", "    RegNil,", "    RegCons(u64, u64, Box<HostReg>),", "}", "", "impl Model for HostReg {", "    ghost Value = { specs.HostReg };", "    ghost RegNil = { specs.RegNil };", "    ghost RegCons = { λ session owner tail. specs.RegCons session owner tail };", "}", "", "#[derive(Clone, Copy)]", "pub enum OwnerLookup {", "    OwnerNone,", "    OwnerSome(u64),", "}", "", "impl Model for OwnerLookup {", "    ghost Value = { specs.OwnerLookup };", "    ghost OwnerNone = { specs.OwnerNone };", "    ghost OwnerSome = { λ owner. specs.OwnerSome owner };", "}", "", "#[derive(Clone, Copy)]", "pub enum HostEvent {", "    HostRegister(u64, u64),", "    HostClaim(u64, u64),", "    HostShutdown(u64),", "}", "", "impl Model for HostEvent {", "    ghost Value = { specs.HostEvent };", "    ghost HostRegister = { λ session owner. specs.HostRegister session owner };", "    ghost HostClaim = { λ session owner. specs.HostClaim session owner };", "    ghost HostShutdown = { λ owner. specs.HostShutdown owner };", "}", "", "#[derive(Clone, Drop)]", "#[total]", "pub enum HostHistory {", "    HistNil,", "    HistCons(HostEvent, Box<HostHistory>),", "}", "", "impl Model for HostHistory {", "    ghost Value = { specs.HostHistory };", "    ghost HistNil = { specs.HistNil };", "    ghost HistCons = { λ ev tail. specs.HistCons ev tail };", "}", "", "#[derive(Clone, Copy)]", "pub enum ClaimDecision {", "    ClaimAllow,", "    ClaimDeny,", "}", "", "impl Model for ClaimDecision {", "    ghost Value = { specs.ClaimDecision };", "    ghost ClaimAllow = { specs.ClaimAllow };", "    ghost ClaimDeny = { specs.ClaimDeny };", "}", "", "#[derive(Clone, Copy)]", "pub enum ShutdownAction {", "    KeepSession,", "    CloseSession,", "}", "", "impl Model for ShutdownAction {", "    ghost Value = { specs.ShutdownAction };", "    ghost KeepSession = { specs.KeepSession };", "    ghost CloseSession = { specs.CloseSession };", "}", "", "#[derive(Clone, Copy)]", "pub enum BindingTarget {", "    BindDrop,", "    BindToOwner(u64),", "}", "", "impl Model for BindingTarget {", "    ghost Value = { specs.BindingTarget };", "    ghost BindDrop = { specs.BindDrop };", "    ghost BindToOwner = { λ owner. specs.BindToOwner owner };", "}", "", "#[total]", "pub fn can_dispatch_prompt(phase: SessPhase) -> bool", "    ensures def_eq { result ≡ specs.can_dispatch_prompt (phase) }", "{", "    match phase {", "        SessPhase::PhaseIdle => true,", "        SessPhase::PhaseDetachedReady => true,", "        b2r_local0 => false,", "    }", "}", "", "#[total]", "pub fn turn_transition_allowed(res: TurnTransitionResult) -> bool", "    ensures def_eq { result ≡ specs.turn_transition_allowed (res) }", "{", "    match res {", "        TurnTransitionResult { allowed: b2r_local1, next_phase: b2r_local2, turn_active: b2r_local3 } => b2r_local1,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "turn_transition_active", [Member{"res", [], ["TurnTransitionResult"], ""}], "bool", None{}, "turn_transition_active", ["    match res {", "        TurnTransitionResult { allowed: b2r_local4, next_phase: b2r_local5, turn_active: b2r_local6 } => b2r_local6,", "    }"]},
    KFn{True{}, [], "step_turn_ev", [Member{"ev", [], ["TurnTransitionEvent"], ""}, Member{"phase", [], ["SessPhase"], ""}], "TurnTransitionResult", None{}, "step_turn_ev", ["    match ev {", "        TurnTransitionEvent::TurnBeginDispatch => match phase {", "                SessPhase::PhaseIdle => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseActive, turn_active: true },", "                SessPhase::PhaseDetachedReady => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseActive, turn_active: true },", "                b2r_local7 => TurnTransitionResult { allowed: false, next_phase: b2r_local7, turn_active: false },", "            },", "        TurnTransitionEvent::TurnResumeParked => match phase {", "                SessPhase::PhaseParked => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseParked, turn_active: true },", "                b2r_local8 => TurnTransitionResult { allowed: false, next_phase: b2r_local8, turn_active: false },", "            },", "        TurnTransitionEvent::TurnEndOrCancel => match phase {", "                SessPhase::PhaseActive => TurnTransitionResult { allowed: false, next_phase: SessPhase::PhaseIdle, turn_active: false },", "                SessPhase::PhaseParked => TurnTransitionResult { allowed: false, next_phase: SessPhase::PhaseIdle, turn_active: false },", "                b2r_local9 => TurnTransitionResult { allowed: false, next_phase: b2r_local9, turn_active: false },", "            },", "    }"]},
    KFn{True{}, [], "step_turn_phase", [Member{"phase", [], ["SessPhase"], ""}, Member{"ev", [], ["TurnTransitionEvent"], ""}], "TurnTransitionResult", None{}, "step_turn_phase", ["    step_turn_ev(ev, phase)"]},
    KFn{True{}, [], "decide_continuity", [Member{"phase", [], ["SessPhase"], ""}, Member{"has_binding", [], ["bool"], ""}, Member{"history_matches", [], ["bool"], ""}, Member{"is_new_branch", [], ["bool"], ""}], "ContDecision", None{}, "decide_continuity", ["    match phase {", "        SessPhase::PhaseIdle => {", "                let b2r_local10 = has_binding && (history_matches && (!is_new_branch));", "                if b2r_local10 {", "                    ContDecision::ContDeltaIdle", "                } else {", "                    ContDecision::ContFreshSpawn", "                }", "            },", "        SessPhase::PhaseDetachedReady => ContDecision::ContResume,", "        SessPhase::PhaseClosed => ContDecision::ContFreshSpawn,", "        b2r_local11 => ContDecision::ContBusyError,", "    }"]},
    KFn{True{}, [], "decide_tool_resolution", [Member{"mix", [], ["PendingMix"], ""}, Member{"tools_changed", [], ["bool"], ""}, Member{"controls_changed", [], ["bool"], ""}, Member{"system_prompt_changed", [], ["bool"], ""}], "ToolResAction", None{}, "decide_tool_resolution", ["    match mix {", "        PendingMix::MixNone => ToolResAction::ResNoOp,", "        PendingMix::MixAllDetached => ToolResAction::ResReplyDetached,", "        PendingMix::MixPartial => ToolResAction::ResDetachFirst,", "        PendingMix::MixAllParked => if tools_changed || controls_changed {", "                ToolResAction::ResDetachFirst", "            } else {", "                ToolResAction::ResReplyParked", "            },", "    }"]},
    KFn{True{}, [], "step_call_ev", [Member{"ev", [], ["CallEvent"], ""}, Member{"st", [], ["CallState"], ""}], "CallState", None{}, "step_call_ev", ["    match ev {", "        CallEvent::EvReset => CallState::CallQueued,", "        CallEvent::EvClaim => match st {", "                CallState::CallQueued => CallState::CallActive,", "                b2r_local12 => b2r_local12,", "            },", "        CallEvent::EvPark => match st {", "                CallState::CallActive => CallState::CallParked,", "                b2r_local13 => b2r_local13,", "            },", "        CallEvent::EvBeginDetach => match st {", "                CallState::CallQueued => CallState::CallDetaching(false),", "                CallState::CallActive => CallState::CallDetaching(false),", "                CallState::CallParked => CallState::CallDetaching(false),", "                b2r_local14 => b2r_local14,", "            },", "        CallEvent::EvAbort => match st {", "                CallState::CallDetaching(b2r_local15) => CallState::CallDetaching(true),", "                CallState::CallDetached => CallState::CallDetached,", "                b2r_local16 => CallState::CallAborted,", "            },", "        CallEvent::EvFinishDetach => match st {", "                CallState::CallDetaching(b2r_local17) => if b2r_local17 {", "                        CallState::CallAborted", "                    } else {", "                        CallState::CallDetached", "                    },", "                b2r_local18 => b2r_local18,", "            },", "        CallEvent::EvComplete => match st {", "                CallState::CallActive => CallState::CallDetached,", "                CallState::CallParked => CallState::CallDetached,", "                b2r_local19 => b2r_local19,", "            },", "    }"]},
    KFn{True{}, [], "step_call_state", [Member{"st", [], ["CallState"], ""}, Member{"ev", [], ["CallEvent"], ""}], "CallState", None{}, "step_call_state", ["    step_call_ev(ev, st)"]},
    KFn{True{}, [], "call_is_detached_visible", [Member{"st", [], ["CallState"], ""}], "bool", None{}, "call_is_detached_visible", ["    match st {", "        CallState::CallDetached => true,", "        CallState::CallAborted => true,", "        b2r_local20 => false,", "    }"]},
    KFn{True{}, [], "scan_newest_binding", [Member{"entries", [], ["BranchList"], ""}], "BindLookup", None{}, "scan_newest_binding", ["    match entries {", "        BranchList::BranchNil => BindLookup::BindNone,", "        BranchList::BranchCons(b2r_local21, b2r_local22) => {", "            let b2r_local22 = *b2r_local22;", "            match b2r_local21 {", "                BranchEntryKind::BrBindingValid => BindLookup::BindFound,", "                BranchEntryKind::BrBindingCorrupt => BindLookup::BindNone,", "                BranchEntryKind::BrCompaction => BindLookup::BindNone,", "                BranchEntryKind::BrNone => scan_newest_binding(b2r_local22),", "            }", "        },", "    }"]},
    KFn{True{}, [], "is_evictable", [Member{"phase", [], ["SessPhase"], ""}, Member{"has_pending_tools", [], ["bool"], ""}], "bool", None{}, "is_evictable", ["    match phase {", "        SessPhase::PhaseIdle => !has_pending_tools,", "        b2r_local23 => false,", "    }"]},
    KFn{True{}, [], "decide_workspace_remove", [Member{"expected_gen", [], ["u64"], ""}, Member{"current_gen", [], ["u64"], ""}, Member{"has_live_owner", [], ["bool"], ""}, Member{"in_use", [], ["bool"], ""}], "CleanupDecision", None{}, "decide_workspace_remove", ["    if expected_gen == current_gen {", "        if has_live_owner {", "            CleanupDecision::PreserveLiveOwner", "        } else {", "            if in_use {", "                CleanupDecision::PreserveInUse", "            } else {", "                CleanupDecision::RemoveNow", "            }", "        }", "    } else {", "        CleanupDecision::PreserveGenMismatch", "    }"]},
    KFn{True{}, [], "decide_workspace_prune", [Member{"expected_gen", [], ["u64"], ""}, Member{"current_gen", [], ["u64"], ""}, Member{"has_live_owner", [], ["bool"], ""}, Member{"is_expired", [], ["bool"], ""}], "CleanupDecision", None{}, "decide_workspace_prune", ["    if expected_gen == current_gen {", "        if has_live_owner {", "            CleanupDecision::PreserveLiveOwner", "        } else {", "            if is_expired {", "                CleanupDecision::RemoveNow", "            } else {", "                CleanupDecision::PreserveInUse", "            }", "        }", "    } else {", "        CleanupDecision::PreserveGenMismatch", "    }"]},
    KFn{True{}, [], "bridge_stop_check", [Member{"is_running", [], ["bool"], ""}, Member{"active_leases", [], ["u64"], ""}, Member{"has_pending_io", [], ["bool"], ""}], "BridgeStopDecision", None{}, "bridge_stop_check", ["    match is_running {", "        false => BridgeStopDecision::KeepBridge,", "        true => if active_leases == 0 {", "                if has_pending_io {", "                        BridgeStopDecision::KeepBridge", "                    } else {", "                        BridgeStopDecision::StopBridge", "                    }", "            } else {", "                let b2r_local24 = active_leases - 1;", "                BridgeStopDecision::KeepBridge", "            },", "    }"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn turn_transition_active(res: TurnTransitionResult) -> bool", "    ensures def_eq { result ≡ specs.turn_transition_active (res) }", "{", "    match res {", "        TurnTransitionResult { allowed: b2r_local4, next_phase: b2r_local5, turn_active: b2r_local6 } => b2r_local6,", "    }", "}", "", "#[total]", "pub fn step_turn_ev(ev: TurnTransitionEvent, phase: SessPhase) -> TurnTransitionResult", "    ensures def_eq { result ≡ specs.step_turn_ev (ev) (phase) }", "{", "    match ev {", "        TurnTransitionEvent::TurnBeginDispatch => match phase {", "                SessPhase::PhaseIdle => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseActive, turn_active: true },", "                SessPhase::PhaseDetachedReady => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseActive, turn_active: true },", "                b2r_local7 => TurnTransitionResult { allowed: false, next_phase: b2r_local7, turn_active: false },", "            },", "        TurnTransitionEvent::TurnResumeParked => match phase {", "                SessPhase::PhaseParked => TurnTransitionResult { allowed: true, next_phase: SessPhase::PhaseParked, turn_active: true },", "                b2r_local8 => TurnTransitionResult { allowed: false, next_phase: b2r_local8, turn_active: false },", "            },", "        TurnTransitionEvent::TurnEndOrCancel => match phase {", "                SessPhase::PhaseActive => TurnTransitionResult { allowed: false, next_phase: SessPhase::PhaseIdle, turn_active: false },", "                SessPhase::PhaseParked => TurnTransitionResult { allowed: false, next_phase: SessPhase::PhaseIdle, turn_active: false },", "                b2r_local9 => TurnTransitionResult { allowed: false, next_phase: b2r_local9, turn_active: false },", "            },", "    }", "}", "", "#[total]", "pub fn step_turn_phase(phase: SessPhase, ev: TurnTransitionEvent) -> TurnTransitionResult", "    ensures def_eq { result ≡ specs.step_turn_phase (phase) (ev) }", "{", "    step_turn_ev(ev, phase)", "}", "", "#[total]", "pub fn decide_continuity(phase: SessPhase, has_binding: bool, history_matches: bool, is_new_branch: bool) -> ContDecision", "    ensures def_eq { result ≡ specs.decide_continuity (phase) (has_binding) (history_matches) (is_new_branch) }", "{", "    match phase {", "        SessPhase::PhaseIdle => {", "                let b2r_local10 = has_binding && (history_matches && (!is_new_branch));", "                if b2r_local10 {", "                    ContDecision::ContDeltaIdle", "                } else {", "                    ContDecision::ContFreshSpawn", "                }", "            },", "        SessPhase::PhaseDetachedReady => ContDecision::ContResume,", "        SessPhase::PhaseClosed => ContDecision::ContFreshSpawn,", "        b2r_local11 => ContDecision::ContBusyError,", "    }", "}", "", "#[total]", "pub fn decide_tool_resolution(mix: PendingMix, tools_changed: bool, controls_changed: bool, system_prompt_changed: bool) -> ToolResAction", "    ensures def_eq { result ≡ specs.decide_tool_resolution (mix) (tools_changed) (controls_changed) (system_prompt_changed) }", "{", "    match mix {", "        PendingMix::MixNone => ToolResAction::ResNoOp,", "        PendingMix::MixAllDetached => ToolResAction::ResReplyDetached,", "        PendingMix::MixPartial => ToolResAction::ResDetachFirst,", "        PendingMix::MixAllParked => if tools_changed || controls_changed {", "                ToolResAction::ResDetachFirst", "            } else {", "                ToolResAction::ResReplyParked", "            },", "    }", "}", "", "#[total]", "pub fn step_call_ev(ev: CallEvent, st: CallState) -> CallState", "    ensures def_eq { result ≡ specs.step_call_ev (ev) (st) }", "{", "    match ev {", "        CallEvent::EvReset => CallState::CallQueued,", "        CallEvent::EvClaim => match st {", "                CallState::CallQueued => CallState::CallActive,", "                b2r_local12 => b2r_local12,", "            },", "        CallEvent::EvPark => match st {", "                CallState::CallActive => CallState::CallParked,", "                b2r_local13 => b2r_local13,", "            },", "        CallEvent::EvBeginDetach => match st {", "                CallState::CallQueued => CallState::CallDetaching(false),", "                CallState::CallActive => CallState::CallDetaching(false),", "                CallState::CallParked => CallState::CallDetaching(false),", "                b2r_local14 => b2r_local14,", "            },", "        CallEvent::EvAbort => match st {", "                CallState::CallDetaching(b2r_local15) => CallState::CallDetaching(true),", "                CallState::CallDetached => CallState::CallDetached,", "                b2r_local16 => CallState::CallAborted,", "            },", "        CallEvent::EvFinishDetach => match st {", "                CallState::CallDetaching(b2r_local17) => if b2r_local17 {", "                        CallState::CallAborted", "                    } else {", "                        CallState::CallDetached", "                    },", "                b2r_local18 => b2r_local18,", "            },", "        CallEvent::EvComplete => match st {", "                CallState::CallActive => CallState::CallDetached,", "                CallState::CallParked => CallState::CallDetached,", "                b2r_local19 => b2r_local19,", "            },", "    }", "}", "", "#[total]", "pub fn step_call_state(st: CallState, ev: CallEvent) -> CallState", "    ensures def_eq { result ≡ specs.step_call_state (st) (ev) }", "{", "    step_call_ev(ev, st)", "}", "", "#[total]", "pub fn call_is_detached_visible(st: CallState) -> bool", "    ensures def_eq { result ≡ specs.call_is_detached_visible (st) }", "{", "    match st {", "        CallState::CallDetached => true,", "        CallState::CallAborted => true,", "        b2r_local20 => false,", "    }", "}", "", "#[total]", "pub fn scan_newest_binding(entries: BranchList) -> BindLookup", "    ensures def_eq { result ≡ specs.scan_newest_binding (entries) }", "{", "    match entries {", "        BranchList::BranchNil => BindLookup::BindNone,", "        BranchList::BranchCons(b2r_local21, b2r_local22) => {", "            let b2r_local22 = *b2r_local22;", "            match b2r_local21 {", "                BranchEntryKind::BrBindingValid => BindLookup::BindFound,", "                BranchEntryKind::BrBindingCorrupt => BindLookup::BindNone,", "                BranchEntryKind::BrCompaction => BindLookup::BindNone,", "                BranchEntryKind::BrNone => scan_newest_binding(b2r_local22),", "            }", "        },", "    }", "}", "", "#[total]", "pub fn is_evictable(phase: SessPhase, has_pending_tools: bool) -> bool", "    ensures def_eq { result ≡ specs.is_evictable (phase) (has_pending_tools) }", "{", "    match phase {", "        SessPhase::PhaseIdle => !has_pending_tools,", "        b2r_local23 => false,", "    }", "}", "", "#[total]", "pub fn decide_workspace_remove(expected_gen: u64, current_gen: u64, has_live_owner: bool, in_use: bool) -> CleanupDecision", "    ensures def_eq { result ≡ specs.decide_workspace_remove (expected_gen) (current_gen) (has_live_owner) (in_use) }", "{", "    if expected_gen == current_gen {", "        if has_live_owner {", "            CleanupDecision::PreserveLiveOwner", "        } else {", "            if in_use {", "                CleanupDecision::PreserveInUse", "            } else {", "                CleanupDecision::RemoveNow", "            }", "        }", "    } else {", "        CleanupDecision::PreserveGenMismatch", "    }", "}", "", "#[total]", "pub fn decide_workspace_prune(expected_gen: u64, current_gen: u64, has_live_owner: bool, is_expired: bool) -> CleanupDecision", "    ensures def_eq { result ≡ specs.decide_workspace_prune (expected_gen) (current_gen) (has_live_owner) (is_expired) }", "{", "    if expected_gen == current_gen {", "        if has_live_owner {", "            CleanupDecision::PreserveLiveOwner", "        } else {", "            if is_expired {", "                CleanupDecision::RemoveNow", "            } else {", "                CleanupDecision::PreserveInUse", "            }", "        }", "    } else {", "        CleanupDecision::PreserveGenMismatch", "    }", "}", "", "#[total]", "pub fn bridge_stop_check(is_running: bool, active_leases: u64, has_pending_io: bool) -> BridgeStopDecision", "    ensures def_eq { result ≡ specs.bridge_stop_check (is_running) (active_leases) (has_pending_io) }", "{", "    match is_running {", "        false => BridgeStopDecision::KeepBridge,", "        true => if active_leases == 0 {", "                if has_pending_io {", "                        BridgeStopDecision::KeepBridge", "                    } else {", "                        BridgeStopDecision::StopBridge", "                    }", "            } else {", "                let b2r_local24 = active_leases - 1;", "                BridgeStopDecision::KeepBridge", "            },", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_2() -> List<&2, KItem>:
  [
    KFn{True{}, [], "decide_bridge_stop_if_idle", [Member{"st", [], ["BridgeState"], ""}], "BridgeStopDecision", None{}, "decide_bridge_stop_if_idle", ["    match st {", "        BridgeState { is_running: b2r_local25, active_leases: b2r_local26, has_pending_io: b2r_local27 } => bridge_stop_check(b2r_local25, b2r_local26, b2r_local27),", "    }"]},
    KFn{True{}, [], "lookup_session_owner", [Member{"reg", [], ["HostReg"], ""}, Member{"sid", [], ["u64"], ""}], "OwnerLookup", None{}, "lookup_session_owner", ["    match reg {", "        HostReg::RegNil => OwnerLookup::OwnerNone,", "        HostReg::RegCons(b2r_local28, b2r_local29, b2r_local30) => {", "            let b2r_local30 = *b2r_local30;", "            if b2r_local28 == sid {", "                OwnerLookup::OwnerSome(b2r_local29)", "            } else {", "                lookup_session_owner(b2r_local30, sid)", "            }", "        },", "    }"]},
    KFn{True{}, [], "remove_owner_step", [Member{"eq", [], ["bool"], ""}, Member{"session", [], ["u64"], ""}, Member{"owner", [], ["u64"], ""}, Member{"rest", [], ["HostReg"], ""}], "HostReg", None{}, "remove_owner_step", ["    match eq {", "        true => rest,", "        false => HostReg::RegCons(session, owner, Box::new(rest)),", "    }"]},
    KFn{True{}, [], "remove_owner_sessions", [Member{"reg", [], ["HostReg"], ""}, Member{"closing_owner", [], ["u64"], ""}], "HostReg", None{}, "remove_owner_sessions", ["    match reg {", "        HostReg::RegNil => HostReg::RegNil,", "        HostReg::RegCons(b2r_local31, b2r_local32, b2r_local33) => {", "            let b2r_local33 = *b2r_local33;", "            remove_owner_step(b2r_local32 == closing_owner, b2r_local31, b2r_local32, remove_owner_sessions(b2r_local33, closing_owner))", "        },", "    }"]},
    KFn{True{}, [], "register_with_lookup", [Member{"lk", [], ["OwnerLookup"], ""}, Member{"reg", [], ["HostReg"], ""}, Member{"sid", [], ["u64"], ""}, Member{"owner", [], ["u64"], ""}], "HostReg", None{}, "register_with_lookup", ["    match lk {", "        OwnerLookup::OwnerNone => HostReg::RegCons(sid, owner, Box::new(reg)),", "        OwnerLookup::OwnerSome(b2r_local34) => reg,", "    }"]},
    KFn{True{}, [], "register_if_unowned", [Member{"reg", [], ["HostReg"], ""}, Member{"sid", [], ["u64"], ""}, Member{"owner", [], ["u64"], ""}], "HostReg", None{}, "register_if_unowned", ["    register_with_lookup(lookup_session_owner(reg.clone(), sid), reg, sid, owner)"]},
    KFn{True{}, [], "step_host_event", [Member{"reg", [], ["HostReg"], ""}, Member{"ev", [], ["HostEvent"], ""}], "HostReg", None{}, "step_host_event", ["    match ev {", "        HostEvent::HostRegister(b2r_local35, b2r_local36) => register_if_unowned(reg, b2r_local35, b2r_local36),", "        HostEvent::HostClaim(b2r_local37, b2r_local38) => register_if_unowned(reg, b2r_local37, b2r_local38),", "        HostEvent::HostShutdown(b2r_local39) => remove_owner_sessions(reg, b2r_local39),", "    }"]},
    KFn{True{}, [], "replay_host_history_on", [Member{"hist", [], ["HostHistory"], ""}, Member{"base", [], ["HostReg"], ""}], "HostReg", None{}, "replay_host_history_on", ["    match hist {", "        HostHistory::HistNil => base,", "        HostHistory::HistCons(b2r_local40, b2r_local41) => {", "            let b2r_local41 = *b2r_local41;", "            step_host_event(replay_host_history_on(b2r_local41, base), b2r_local40)", "        },", "    }"]},
    KFn{True{}, [], "replay_host_history", [Member{"hist", [], ["HostHistory"], ""}], "HostReg", None{}, "replay_host_history", ["    replay_host_history_on(hist, HostReg::RegNil)"]},
    KFn{True{}, [], "allows_claim_for_lookup", [Member{"lk", [], ["OwnerLookup"], ""}, Member{"caller", [], ["u64"], ""}], "ClaimDecision", None{}, "allows_claim_for_lookup", ["    match lk {", "        OwnerLookup::OwnerNone => ClaimDecision::ClaimAllow,", "        OwnerLookup::OwnerSome(b2r_local42) => if b2r_local42 == caller {", "                ClaimDecision::ClaimAllow", "            } else {", "                ClaimDecision::ClaimDeny", "            },", "    }"]},
    KFn{True{}, [], "host_allows_claim", [Member{"reg", [], ["HostReg"], ""}, Member{"sid", [], ["u64"], ""}, Member{"caller", [], ["u64"], ""}], "ClaimDecision", None{}, "host_allows_claim", ["    allows_claim_for_lookup(lookup_session_owner(reg, sid), caller)"]},
    KFn{True{}, [], "closes_for_lookup", [Member{"lk", [], ["OwnerLookup"], ""}, Member{"closing_owner", [], ["u64"], ""}], "ShutdownAction", None{}, "closes_for_lookup", ["    match lk {", "        OwnerLookup::OwnerNone => ShutdownAction::KeepSession,", "        OwnerLookup::OwnerSome(b2r_local43) => if b2r_local43 == closing_owner {", "                ShutdownAction::CloseSession", "            } else {", "                ShutdownAction::KeepSession", "            },", "    }"]},
    KFn{True{}, [], "host_session_closes_on_shutdown", [Member{"reg", [], ["HostReg"], ""}, Member{"closing_owner", [], ["u64"], ""}, Member{"sid", [], ["u64"], ""}], "ShutdownAction", None{}, "host_session_closes_on_shutdown", ["    closes_for_lookup(lookup_session_owner(reg, sid), closing_owner)"]},
    KFn{True{}, [], "binding_target_for_unowned", [Member{"reg", [], ["HostReg"], ""}, Member{"caller", [], ["u64"], ""}], "BindingTarget", None{}, "binding_target_for_unowned", ["    match reg {", "        HostReg::RegNil => BindingTarget::BindToOwner(caller),", "        HostReg::RegCons(b2r_local44, b2r_local45, b2r_local46) => {", "            let b2r_local46 = *b2r_local46;", "            BindingTarget::BindDrop", "        },", "    }"]},
    KFn{True{}, [], "binding_target_for_lookup", [Member{"lk", [], ["OwnerLookup"], ""}, Member{"reg", [], ["HostReg"], ""}, Member{"caller", [], ["u64"], ""}], "BindingTarget", None{}, "binding_target_for_lookup", ["    match lk {", "        OwnerLookup::OwnerSome(b2r_local47) => BindingTarget::BindToOwner(b2r_local47),", "        OwnerLookup::OwnerNone => binding_target_for_unowned(reg, caller),", "    }"]},
    KFn{True{}, [], "decide_host_binding_target", [Member{"reg", [], ["HostReg"], ""}, Member{"sid", [], ["u64"], ""}, Member{"caller", [], ["u64"], ""}], "BindingTarget", None{}, "decide_host_binding_target", ["    binding_target_for_lookup(lookup_session_owner(reg.clone(), sid), reg, caller)"]},
    KFn{True{}, [], "host_event_is_shutdown_of", [Member{"ev", [], ["HostEvent"], ""}, Member{"target_owner", [], ["u64"], ""}], "bool", None{}, "host_event_is_shutdown_of", ["    match ev {", "        HostEvent::HostRegister(b2r_local48, b2r_local49) => false,", "        HostEvent::HostClaim(b2r_local50, b2r_local51) => false,", "        HostEvent::HostShutdown(b2r_local52) => b2r_local52 == target_owner,", "    }"]},
    KFn{True{}, [], "host_history_avoids_shutdown", [Member{"hist", [], ["HostHistory"], ""}, Member{"target_owner", [], ["u64"], ""}], "bool", None{}, "host_history_avoids_shutdown", ["    match hist {", "        HostHistory::HistNil => true,", "        HostHistory::HistCons(b2r_local53, b2r_local54) => {", "            let b2r_local54 = *b2r_local54;", "            (!host_event_is_shutdown_of(b2r_local53, target_owner)) && host_history_avoids_shutdown(b2r_local54, target_owner)", "        },", "    }"]},
    KFn{True{}, [], "is_delta_decision", [Member{"d", [], ["ContDecision"], ""}], "bool", None{}, "is_delta_decision", ["    match d {", "        ContDecision::ContDeltaIdle => true,", "        b2r_local146 => false,", "    }"]},
    KFn{True{}, [], "is_idle_phase", [Member{"p", [], ["SessPhase"], ""}], "bool", None{}, "is_idle_phase", ["    match p {", "        SessPhase::PhaseIdle => true,", "        b2r_local147 => false,", "    }"]}
  ]

def kernel_text_2() -> {show_kernel(kernel_2()) == ["#[total]", "pub fn decide_bridge_stop_if_idle(st: BridgeState) -> BridgeStopDecision", "    ensures def_eq { result ≡ specs.decide_bridge_stop_if_idle (st) }", "{", "    match st {", "        BridgeState { is_running: b2r_local25, active_leases: b2r_local26, has_pending_io: b2r_local27 } => bridge_stop_check(b2r_local25, b2r_local26, b2r_local27),", "    }", "}", "", "#[total]", "pub fn lookup_session_owner(reg: HostReg, sid: u64) -> OwnerLookup", "    ensures def_eq { result ≡ specs.lookup_session_owner (reg) (sid) }", "{", "    match reg {", "        HostReg::RegNil => OwnerLookup::OwnerNone,", "        HostReg::RegCons(b2r_local28, b2r_local29, b2r_local30) => {", "            let b2r_local30 = *b2r_local30;", "            if b2r_local28 == sid {", "                OwnerLookup::OwnerSome(b2r_local29)", "            } else {", "                lookup_session_owner(b2r_local30, sid)", "            }", "        },", "    }", "}", "", "#[total]", "pub fn remove_owner_step(eq: bool, session: u64, owner: u64, rest: HostReg) -> HostReg", "    ensures def_eq { result ≡ specs.remove_owner_step (eq) (session) (owner) (rest) }", "{", "    match eq {", "        true => rest,", "        false => HostReg::RegCons(session, owner, Box::new(rest)),", "    }", "}", "", "#[total]", "pub fn remove_owner_sessions(reg: HostReg, closing_owner: u64) -> HostReg", "    ensures def_eq { result ≡ specs.remove_owner_sessions (reg) (closing_owner) }", "{", "    match reg {", "        HostReg::RegNil => HostReg::RegNil,", "        HostReg::RegCons(b2r_local31, b2r_local32, b2r_local33) => {", "            let b2r_local33 = *b2r_local33;", "            remove_owner_step(b2r_local32 == closing_owner, b2r_local31, b2r_local32, remove_owner_sessions(b2r_local33, closing_owner))", "        },", "    }", "}", "", "#[total]", "pub fn register_with_lookup(lk: OwnerLookup, reg: HostReg, sid: u64, owner: u64) -> HostReg", "    ensures def_eq { result ≡ specs.register_with_lookup (lk) (reg) (sid) (owner) }", "{", "    match lk {", "        OwnerLookup::OwnerNone => HostReg::RegCons(sid, owner, Box::new(reg)),", "        OwnerLookup::OwnerSome(b2r_local34) => reg,", "    }", "}", "", "#[total]", "pub fn register_if_unowned(reg: HostReg, sid: u64, owner: u64) -> HostReg", "    ensures def_eq { result ≡ specs.register_if_unowned (reg) (sid) (owner) }", "{", "    register_with_lookup(lookup_session_owner(reg.clone(), sid), reg, sid, owner)", "}", "", "#[total]", "pub fn step_host_event(reg: HostReg, ev: HostEvent) -> HostReg", "    ensures def_eq { result ≡ specs.step_host_event (reg) (ev) }", "{", "    match ev {", "        HostEvent::HostRegister(b2r_local35, b2r_local36) => register_if_unowned(reg, b2r_local35, b2r_local36),", "        HostEvent::HostClaim(b2r_local37, b2r_local38) => register_if_unowned(reg, b2r_local37, b2r_local38),", "        HostEvent::HostShutdown(b2r_local39) => remove_owner_sessions(reg, b2r_local39),", "    }", "}", "", "#[total]", "pub fn replay_host_history_on(hist: HostHistory, base: HostReg) -> HostReg", "    ensures def_eq { result ≡ specs.replay_host_history_on (hist) (base) }", "{", "    match hist {", "        HostHistory::HistNil => base,", "        HostHistory::HistCons(b2r_local40, b2r_local41) => {", "            let b2r_local41 = *b2r_local41;", "            step_host_event(replay_host_history_on(b2r_local41, base), b2r_local40)", "        },", "    }", "}", "", "#[total]", "pub fn replay_host_history(hist: HostHistory) -> HostReg", "    ensures def_eq { result ≡ specs.replay_host_history (hist) }", "{", "    replay_host_history_on(hist, HostReg::RegNil)", "}", "", "#[total]", "pub fn allows_claim_for_lookup(lk: OwnerLookup, caller: u64) -> ClaimDecision", "    ensures def_eq { result ≡ specs.allows_claim_for_lookup (lk) (caller) }", "{", "    match lk {", "        OwnerLookup::OwnerNone => ClaimDecision::ClaimAllow,", "        OwnerLookup::OwnerSome(b2r_local42) => if b2r_local42 == caller {", "                ClaimDecision::ClaimAllow", "            } else {", "                ClaimDecision::ClaimDeny", "            },", "    }", "}", "", "#[total]", "pub fn host_allows_claim(reg: HostReg, sid: u64, caller: u64) -> ClaimDecision", "    ensures def_eq { result ≡ specs.host_allows_claim (reg) (sid) (caller) }", "{", "    allows_claim_for_lookup(lookup_session_owner(reg, sid), caller)", "}", "", "#[total]", "pub fn closes_for_lookup(lk: OwnerLookup, closing_owner: u64) -> ShutdownAction", "    ensures def_eq { result ≡ specs.closes_for_lookup (lk) (closing_owner) }", "{", "    match lk {", "        OwnerLookup::OwnerNone => ShutdownAction::KeepSession,", "        OwnerLookup::OwnerSome(b2r_local43) => if b2r_local43 == closing_owner {", "                ShutdownAction::CloseSession", "            } else {", "                ShutdownAction::KeepSession", "            },", "    }", "}", "", "#[total]", "pub fn host_session_closes_on_shutdown(reg: HostReg, closing_owner: u64, sid: u64) -> ShutdownAction", "    ensures def_eq { result ≡ specs.host_session_closes_on_shutdown (reg) (closing_owner) (sid) }", "{", "    closes_for_lookup(lookup_session_owner(reg, sid), closing_owner)", "}", "", "#[total]", "pub fn binding_target_for_unowned(reg: HostReg, caller: u64) -> BindingTarget", "    ensures def_eq { result ≡ specs.binding_target_for_unowned (reg) (caller) }", "{", "    match reg {", "        HostReg::RegNil => BindingTarget::BindToOwner(caller),", "        HostReg::RegCons(b2r_local44, b2r_local45, b2r_local46) => {", "            let b2r_local46 = *b2r_local46;", "            BindingTarget::BindDrop", "        },", "    }", "}", "", "#[total]", "pub fn binding_target_for_lookup(lk: OwnerLookup, reg: HostReg, caller: u64) -> BindingTarget", "    ensures def_eq { result ≡ specs.binding_target_for_lookup (lk) (reg) (caller) }", "{", "    match lk {", "        OwnerLookup::OwnerSome(b2r_local47) => BindingTarget::BindToOwner(b2r_local47),", "        OwnerLookup::OwnerNone => binding_target_for_unowned(reg, caller),", "    }", "}", "", "#[total]", "pub fn decide_host_binding_target(reg: HostReg, sid: u64, caller: u64) -> BindingTarget", "    ensures def_eq { result ≡ specs.decide_host_binding_target (reg) (sid) (caller) }", "{", "    binding_target_for_lookup(lookup_session_owner(reg.clone(), sid), reg, caller)", "}", "", "#[total]", "pub fn host_event_is_shutdown_of(ev: HostEvent, target_owner: u64) -> bool", "    ensures def_eq { result ≡ specs.host_event_is_shutdown_of (ev) (target_owner) }", "{", "    match ev {", "        HostEvent::HostRegister(b2r_local48, b2r_local49) => false,", "        HostEvent::HostClaim(b2r_local50, b2r_local51) => false,", "        HostEvent::HostShutdown(b2r_local52) => b2r_local52 == target_owner,", "    }", "}", "", "#[total]", "pub fn host_history_avoids_shutdown(hist: HostHistory, target_owner: u64) -> bool", "    ensures def_eq { result ≡ specs.host_history_avoids_shutdown (hist) (target_owner) }", "{", "    match hist {", "        HostHistory::HistNil => true,", "        HostHistory::HistCons(b2r_local53, b2r_local54) => {", "            let b2r_local54 = *b2r_local54;", "            (!host_event_is_shutdown_of(b2r_local53, target_owner)) && host_history_avoids_shutdown(b2r_local54, target_owner)", "        },", "    }", "}", "", "#[total]", "pub fn is_delta_decision(d: ContDecision) -> bool", "    ensures def_eq { result ≡ specs.is_delta_decision (d) }", "{", "    match d {", "        ContDecision::ContDeltaIdle => true,", "        b2r_local146 => false,", "    }", "}", "", "#[total]", "pub fn is_idle_phase(p: SessPhase) -> bool", "    ensures def_eq { result ≡ specs.is_idle_phase (p) }", "{", "    match p {", "        SessPhase::PhaseIdle => true,", "        b2r_local147 => false,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), List.append(&2, KItem, kernel_1(), kernel_2()))

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["can_dispatch_prompt", "turn_transition_allowed", "turn_transition_active", "step_turn_ev", "step_turn_phase", "decide_continuity", "decide_tool_resolution", "step_call_ev", "step_call_state", "call_is_detached_visible", "scan_newest_binding", "is_evictable", "decide_workspace_remove", "decide_workspace_prune", "bridge_stop_check", "decide_bridge_stop_if_idle", "lookup_session_owner", "remove_owner_step", "remove_owner_sessions", "register_with_lookup", "register_if_unowned", "step_host_event", "replay_host_history_on", "replay_host_history", "allows_claim_for_lookup", "host_allows_claim", "closes_for_lookup", "host_session_closes_on_shutdown", "binding_target_for_unowned", "binding_target_for_lookup", "decide_host_binding_target", "host_event_is_shutdown_of", "host_history_avoids_shutdown", "is_delta_decision", "is_idle_phase"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
