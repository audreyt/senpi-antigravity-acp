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
    SData{DataDecl{"SessPhase", [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}]}},
    SOther{""},
    SData{DataDecl{"TurnTransitionResult", [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}]}},
    SOther{""},
    SData{DataDecl{"TurnTransitionEvent", [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}]}},
    SOther{""},
    SData{DataDecl{"ContDecision", [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}]}},
    SOther{""},
    SData{DataDecl{"PendingMix", [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}]}},
    SOther{""},
    SData{DataDecl{"ToolResAction", [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}]}},
    SOther{""},
    SData{DataDecl{"CallEvent", [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}]}},
    SOther{""},
    SData{DataDecl{"CallState", [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}]}},
    SOther{""},
    SData{DataDecl{"BranchEntryKind", [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}]}},
    SOther{""},
    SData{DataDecl{"BranchList", [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}]}},
    SOther{""},
    SData{DataDecl{"BindLookup", [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}]}},
    SOther{""},
    SData{DataDecl{"CleanupDecision", [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}]}},
    SOther{""},
    SData{DataDecl{"BridgeStopDecision", [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}]}},
    SOther{""},
    SData{DataDecl{"BridgeState", [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}]}},
    SOther{""},
    SData{DataDecl{"HostReg", [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}]}},
    SOther{""},
    SData{DataDecl{"OwnerLookup", [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}]}},
    SOther{""},
    SData{DataDecl{"HostEvent", [CtorDecl{"HostRegister", ["ℕ", "ℕ"], "HostEvent"}, CtorDecl{"HostClaim", ["ℕ", "ℕ"], "HostEvent"}, CtorDecl{"HostShutdown", ["ℕ"], "HostEvent"}]}},
    SOther{""},
    SData{DataDecl{"HostHistory", [CtorDecl{"HistNil", [], "HostHistory"}, CtorDecl{"HistCons", ["HostEvent", "HostHistory"], "HostHistory"}]}},
    SOther{""},
    SData{DataDecl{"ClaimDecision", [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}]}},
    SOther{""},
    SData{DataDecl{"ShutdownAction", [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}]}},
    SOther{""},
    SData{DataDecl{"BindingTarget", [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}]}},
    SOther{""},
    SOther{"abbrev pub b2r_size_BranchList : BranchList → ℕ"},
    SOther{"b2r_size_BranchList BranchNil = 1"},
    SOther{"b2r_size_BranchList (BranchCons _ child1) = 1 + (b2r_size_BranchList child1)"},
    SOther{""},
    SOther{"abbrev pub b2r_size_HostReg : HostReg → ℕ"},
    SOther{"b2r_size_HostReg RegNil = 1"},
    SOther{"b2r_size_HostReg (RegCons _ _ child2) = 1 + (b2r_size_HostReg child2)"},
    SOther{""},
    SOther{"abbrev pub b2r_size_HostHistory : HostHistory → ℕ"},
    SOther{"b2r_size_HostHistory HistNil = 1"},
    SOther{"b2r_size_HostHistory (HistCons _ child1) = 1 + (b2r_size_HostHistory child1)"},
    SOther{""},
    SOther{"unfoldable pub can_dispatch_prompt : SessPhase → Bool"},
    SOther{"can_dispatch_prompt phase = (elim (phase) [ PhaseIdle ↦ true | PhaseDetachedReady ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseClosed ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub turn_transition_allowed : TurnTransitionResult → Bool"},
    SOther{"turn_transition_allowed res = (elim (res) [ MkTurnTransition b2r_local1 b2r_local2 b2r_local3 ↦ b2r_local1 ])"},
    SOther{""},
    SOther{"unfoldable pub turn_transition_active : TurnTransitionResult → Bool"},
    SOther{"turn_transition_active res = (elim (res) [ MkTurnTransition b2r_local4 b2r_local5 b2r_local6 ↦ b2r_local6 ])"},
    SOther{""},
    SOther{"unfoldable pub step_turn_ev : TurnTransitionEvent → SessPhase → TurnTransitionResult"},
    SOther{"step_turn_ev ev phase = (elim (ev) [ TurnBeginDispatch ↦ (elim (phase) [ PhaseIdle ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseDetachedReady ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseParked) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnResumeParked ↦ (elim (phase) [ PhaseParked ↦ (MkTurnTransition (true) (PhaseParked) (true)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnEndOrCancel ↦ (elim (phase) [ PhaseActive ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub step_turn_phase : SessPhase → TurnTransitionEvent → TurnTransitionResult"},
    SOther{"step_turn_phase phase ev = (step_turn_ev (ev) (phase))"},
    SOther{""},
    SOther{"unfoldable pub decide_continuity : SessPhase → Bool → Bool → Bool → ContDecision"},
    SOther{"decide_continuity phase has_binding history_matches is_new_branch = (elim (phase) [ PhaseIdle ↦ (let b2r_local10 = ((has_binding) && (((history_matches) && ((not (is_new_branch)))))) in (cond (b2r_local10) (ContDeltaIdle) (ContFreshSpawn))) | PhaseDetachedReady ↦ ContResume | PhaseClosed ↦ ContFreshSpawn | PhaseStarting ↦ ContBusyError | PhaseActive ↦ ContBusyError | PhaseParked ↦ ContBusyError | PhaseDetaching ↦ ContBusyError ])"},
    SOther{""},
    SOther{"unfoldable pub decide_tool_resolution : PendingMix → Bool → Bool → Bool → ToolResAction"},
    SOther{"decide_tool_resolution mix tools_changed controls_changed system_prompt_changed = (elim (mix) [ MixNone ↦ ResNoOp | MixAllDetached ↦ ResReplyDetached | MixPartial ↦ ResDetachFirst | MixAllParked ↦ (cond (((tools_changed) || (controls_changed))) (ResDetachFirst) (ResReplyParked)) ])"},
    SOther{""},
    SOther{"unfoldable pub step_call_ev : CallEvent → CallState → CallState"},
    SOther{"step_call_ev ev st = (elim (ev) [ EvReset ↦ CallQueued | EvClaim ↦ (elim (st) [ CallQueued ↦ CallActive | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvPark ↦ (elim (st) [ CallActive ↦ CallParked | CallQueued ↦ CallQueued | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvBeginDetach ↦ (elim (st) [ CallQueued ↦ (CallDetaching (false)) | CallActive ↦ (CallDetaching (false)) | CallParked ↦ (CallDetaching (false)) | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvAbort ↦ (elim (st) [ CallDetaching b2r_local15 ↦ (CallDetaching (true)) | CallDetached ↦ CallDetached | CallQueued ↦ CallAborted | CallActive ↦ CallAborted | CallParked ↦ CallAborted | CallAborted ↦ CallAborted ]) | EvFinishDetach ↦ (elim (st) [ CallDetaching b2r_local17 ↦ (cond (b2r_local17) (CallAborted) (CallDetached)) | CallQueued ↦ CallQueued | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvComplete ↦ (elim (st) [ CallActive ↦ CallDetached | CallParked ↦ CallDetached | CallQueued ↦ CallQueued | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) ])"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use zero, suc", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data SessPhase : Type 0 where", "  PhaseIdle : SessPhase", "  PhaseStarting : SessPhase", "  PhaseActive : SessPhase", "  PhaseParked : SessPhase", "  PhaseDetaching : SessPhase", "  PhaseDetachedReady : SessPhase", "  PhaseClosed : SessPhase", "", "pub data TurnTransitionResult : Type 0 where", "  MkTurnTransition : Bool → SessPhase → Bool → TurnTransitionResult", "", "pub data TurnTransitionEvent : Type 0 where", "  TurnBeginDispatch : TurnTransitionEvent", "  TurnResumeParked : TurnTransitionEvent", "  TurnEndOrCancel : TurnTransitionEvent", "", "pub data ContDecision : Type 0 where", "  ContResume : ContDecision", "  ContDeltaIdle : ContDecision", "  ContFreshSpawn : ContDecision", "  ContBusyError : ContDecision", "", "pub data PendingMix : Type 0 where", "  MixNone : PendingMix", "  MixAllParked : PendingMix", "  MixAllDetached : PendingMix", "  MixPartial : PendingMix", "", "pub data ToolResAction : Type 0 where", "  ResNoOp : ToolResAction", "  ResReplyParked : ToolResAction", "  ResDetachFirst : ToolResAction", "  ResReplyDetached : ToolResAction", "", "pub data CallEvent : Type 0 where", "  EvClaim : CallEvent", "  EvPark : CallEvent", "  EvBeginDetach : CallEvent", "  EvAbort : CallEvent", "  EvFinishDetach : CallEvent", "  EvComplete : CallEvent", "  EvReset : CallEvent", "", "pub data CallState : Type 0 where", "  CallQueued : CallState", "  CallActive : CallState", "  CallParked : CallState", "  CallDetaching : Bool → CallState", "  CallDetached : CallState", "  CallAborted : CallState", "", "pub data BranchEntryKind : Type 0 where", "  BrNone : BranchEntryKind", "  BrBindingValid : BranchEntryKind", "  BrBindingCorrupt : BranchEntryKind", "  BrCompaction : BranchEntryKind", "", "pub data BranchList : Type 0 where", "  BranchNil : BranchList", "  BranchCons : BranchEntryKind → BranchList → BranchList", "", "pub data BindLookup : Type 0 where", "  BindNone : BindLookup", "  BindFound : BindLookup", "", "pub data CleanupDecision : Type 0 where", "  RemoveNow : CleanupDecision", "  PreserveLiveOwner : CleanupDecision", "  PreserveGenMismatch : CleanupDecision", "  PreserveInUse : CleanupDecision", "", "pub data BridgeStopDecision : Type 0 where", "  KeepBridge : BridgeStopDecision", "  StopBridge : BridgeStopDecision", "", "pub data BridgeState : Type 0 where", "  MkBridgeState : Bool → ℕ → Bool → BridgeState", "", "pub data HostReg : Type 0 where", "  RegNil : HostReg", "  RegCons : ℕ → ℕ → HostReg → HostReg", "", "pub data OwnerLookup : Type 0 where", "  OwnerNone : OwnerLookup", "  OwnerSome : ℕ → OwnerLookup", "", "pub data HostEvent : Type 0 where", "  HostRegister : ℕ → ℕ → HostEvent", "  HostClaim : ℕ → ℕ → HostEvent", "  HostShutdown : ℕ → HostEvent", "", "pub data HostHistory : Type 0 where", "  HistNil : HostHistory", "  HistCons : HostEvent → HostHistory → HostHistory", "", "pub data ClaimDecision : Type 0 where", "  ClaimAllow : ClaimDecision", "  ClaimDeny : ClaimDecision", "", "pub data ShutdownAction : Type 0 where", "  KeepSession : ShutdownAction", "  CloseSession : ShutdownAction", "", "pub data BindingTarget : Type 0 where", "  BindDrop : BindingTarget", "  BindToOwner : ℕ → BindingTarget", "", "abbrev pub b2r_size_BranchList : BranchList → ℕ", "b2r_size_BranchList BranchNil = 1", "b2r_size_BranchList (BranchCons _ child1) = 1 + (b2r_size_BranchList child1)", "", "abbrev pub b2r_size_HostReg : HostReg → ℕ", "b2r_size_HostReg RegNil = 1", "b2r_size_HostReg (RegCons _ _ child2) = 1 + (b2r_size_HostReg child2)", "", "abbrev pub b2r_size_HostHistory : HostHistory → ℕ", "b2r_size_HostHistory HistNil = 1", "b2r_size_HostHistory (HistCons _ child1) = 1 + (b2r_size_HostHistory child1)", "", "unfoldable pub can_dispatch_prompt : SessPhase → Bool", "can_dispatch_prompt phase = (elim (phase) [ PhaseIdle ↦ true | PhaseDetachedReady ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseClosed ↦ false ])", "", "unfoldable pub turn_transition_allowed : TurnTransitionResult → Bool", "turn_transition_allowed res = (elim (res) [ MkTurnTransition b2r_local1 b2r_local2 b2r_local3 ↦ b2r_local1 ])", "", "unfoldable pub turn_transition_active : TurnTransitionResult → Bool", "turn_transition_active res = (elim (res) [ MkTurnTransition b2r_local4 b2r_local5 b2r_local6 ↦ b2r_local6 ])", "", "unfoldable pub step_turn_ev : TurnTransitionEvent → SessPhase → TurnTransitionResult", "step_turn_ev ev phase = (elim (ev) [ TurnBeginDispatch ↦ (elim (phase) [ PhaseIdle ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseDetachedReady ↦ (MkTurnTransition (true) (PhaseActive) (true)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseParked) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnResumeParked ↦ (elim (phase) [ PhaseParked ↦ (MkTurnTransition (true) (PhaseParked) (true)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseActive ↦ (MkTurnTransition (false) (PhaseActive) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) | TurnEndOrCancel ↦ (elim (phase) [ PhaseActive ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseParked ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseIdle ↦ (MkTurnTransition (false) (PhaseIdle) (false)) | PhaseStarting ↦ (MkTurnTransition (false) (PhaseStarting) (false)) | PhaseDetaching ↦ (MkTurnTransition (false) (PhaseDetaching) (false)) | PhaseDetachedReady ↦ (MkTurnTransition (false) (PhaseDetachedReady) (false)) | PhaseClosed ↦ (MkTurnTransition (false) (PhaseClosed) (false)) ]) ])", "", "unfoldable pub step_turn_phase : SessPhase → TurnTransitionEvent → TurnTransitionResult", "step_turn_phase phase ev = (step_turn_ev (ev) (phase))", "", "unfoldable pub decide_continuity : SessPhase → Bool → Bool → Bool → ContDecision", "decide_continuity phase has_binding history_matches is_new_branch = (elim (phase) [ PhaseIdle ↦ (let b2r_local10 = ((has_binding) && (((history_matches) && ((not (is_new_branch)))))) in (cond (b2r_local10) (ContDeltaIdle) (ContFreshSpawn))) | PhaseDetachedReady ↦ ContResume | PhaseClosed ↦ ContFreshSpawn | PhaseStarting ↦ ContBusyError | PhaseActive ↦ ContBusyError | PhaseParked ↦ ContBusyError | PhaseDetaching ↦ ContBusyError ])", "", "unfoldable pub decide_tool_resolution : PendingMix → Bool → Bool → Bool → ToolResAction", "decide_tool_resolution mix tools_changed controls_changed system_prompt_changed = (elim (mix) [ MixNone ↦ ResNoOp | MixAllDetached ↦ ResReplyDetached | MixPartial ↦ ResDetachFirst | MixAllParked ↦ (cond (((tools_changed) || (controls_changed))) (ResDetachFirst) (ResReplyParked)) ])", "", "unfoldable pub step_call_ev : CallEvent → CallState → CallState", "step_call_ev ev st = (elim (ev) [ EvReset ↦ CallQueued | EvClaim ↦ (elim (st) [ CallQueued ↦ CallActive | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvPark ↦ (elim (st) [ CallActive ↦ CallParked | CallQueued ↦ CallQueued | CallParked ↦ CallParked | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvBeginDetach ↦ (elim (st) [ CallQueued ↦ (CallDetaching (false)) | CallActive ↦ (CallDetaching (false)) | CallParked ↦ (CallDetaching (false)) | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvAbort ↦ (elim (st) [ CallDetaching b2r_local15 ↦ (CallDetaching (true)) | CallDetached ↦ CallDetached | CallQueued ↦ CallAborted | CallActive ↦ CallAborted | CallParked ↦ CallAborted | CallAborted ↦ CallAborted ]) | EvFinishDetach ↦ (elim (st) [ CallDetaching b2r_local17 ↦ (cond (b2r_local17) (CallAborted) (CallDetached)) | CallQueued ↦ CallQueued | CallActive ↦ CallActive | CallParked ↦ CallParked | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) | EvComplete ↦ (elim (st) [ CallActive ↦ CallDetached | CallParked ↦ CallDetached | CallQueued ↦ CallQueued | CallDetaching aborted_0 ↦ (CallDetaching aborted_0) | CallDetached ↦ CallDetached | CallAborted ↦ CallAborted ]) ])"] : List<&2, String>}:
  {==}

def spec_parts_1() -> List<&2, SpecPart>:
  [
    SOther{""},
    SOther{"unfoldable pub step_call_state : CallState → CallEvent → CallState"},
    SOther{"step_call_state st ev = (step_call_ev (ev) (st))"},
    SOther{""},
    SOther{"unfoldable pub call_is_detached_visible : CallState → Bool"},
    SOther{"call_is_detached_visible st = (elim (st) [ CallDetached ↦ true | CallAborted ↦ true | CallQueued ↦ false | CallActive ↦ false | CallParked ↦ false | CallDetaching aborted_0 ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub scan_newest_binding : BranchList → BindLookup"},
    SOther{"scan_newest_binding BranchNil = BindNone"},
    SOther{"scan_newest_binding (BranchCons BrNone b2r_local22) = (scan_newest_binding (b2r_local22))"},
    SOther{"scan_newest_binding (BranchCons BrBindingValid b2r_local22) = BindFound"},
    SOther{"scan_newest_binding (BranchCons BrBindingCorrupt b2r_local22) = BindNone"},
    SOther{"scan_newest_binding (BranchCons BrCompaction b2r_local22) = BindNone"},
    SOther{""},
    SOther{"unfoldable pub is_evictable : SessPhase → Bool → Bool"},
    SOther{"is_evictable phase has_pending_tools = (elim (phase) [ PhaseIdle ↦ (not (has_pending_tools)) | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub decide_workspace_remove : ℕ → ℕ → Bool → Bool → CleanupDecision"},
    SOther{"decide_workspace_remove expected_gen current_gen has_live_owner in_use = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (in_use) (PreserveInUse) (RemoveNow))))) (PreserveGenMismatch))"},
    SOther{""},
    SOther{"unfoldable pub decide_workspace_prune : ℕ → ℕ → Bool → Bool → CleanupDecision"},
    SOther{"decide_workspace_prune expected_gen current_gen has_live_owner is_expired = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (is_expired) (RemoveNow) (PreserveInUse))))) (PreserveGenMismatch))"},
    SOther{""},
    SOther{"unfoldable pub bridge_stop_check : Bool → ℕ → Bool → BridgeStopDecision"},
    SOther{"bridge_stop_check is_running active_leases has_pending_io = (elim (is_running) [ false ↦ KeepBridge | true ↦ (elim (active_leases) [ zero ↦ (cond (has_pending_io) (KeepBridge) (StopBridge)) | suc b2r_local24 ↦ KeepBridge ]) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_bridge_stop_if_idle : BridgeState → BridgeStopDecision"},
    SOther{"decide_bridge_stop_if_idle st = (elim (st) [ MkBridgeState b2r_local25 b2r_local26 b2r_local27 ↦ (bridge_stop_check (b2r_local25) (b2r_local26) (b2r_local27)) ])"},
    SOther{""},
    SOther{"unfoldable pub lookup_session_owner : HostReg → ℕ → OwnerLookup"},
    SOther{"lookup_session_owner RegNil sid = OwnerNone"},
    SOther{"lookup_session_owner (RegCons b2r_local28 b2r_local29 b2r_local30) sid = (cond ((eqb (b2r_local28) (sid))) ((OwnerSome (b2r_local29))) ((lookup_session_owner (b2r_local30) (sid))))"},
    SOther{""},
    SOther{"unfoldable pub remove_owner_step : Bool → ℕ → ℕ → HostReg → HostReg"},
    SOther{"remove_owner_step eq session owner rest = (elim (eq) [ true ↦ rest | false ↦ (RegCons (session) (owner) (rest)) ])"},
    SOther{""},
    SOther{"unfoldable pub remove_owner_sessions : HostReg → ℕ → HostReg"},
    SOther{"remove_owner_sessions RegNil closing_owner = RegNil"},
    SOther{"remove_owner_sessions (RegCons b2r_local31 b2r_local32 b2r_local33) closing_owner = (remove_owner_step ((eqb (b2r_local32) (closing_owner))) (b2r_local31) (b2r_local32) ((remove_owner_sessions (b2r_local33) (closing_owner))))"},
    SOther{""},
    SOther{"unfoldable pub register_with_lookup : OwnerLookup → HostReg → ℕ → ℕ → HostReg"},
    SOther{"register_with_lookup lk reg sid owner = (elim (lk) [ OwnerNone ↦ (RegCons (sid) (owner) (reg)) | OwnerSome b2r_local34 ↦ reg ])"},
    SOther{""},
    SOther{"unfoldable pub register_if_unowned : HostReg → ℕ → ℕ → HostReg"},
    SOther{"register_if_unowned reg sid owner = (register_with_lookup ((lookup_session_owner (reg) (sid))) (reg) (sid) (owner))"},
    SOther{""},
    SOther{"unfoldable pub step_host_event : HostReg → HostEvent → HostReg"},
    SOther{"step_host_event reg ev = (elim (ev) [ HostRegister b2r_local35 b2r_local36 ↦ (register_if_unowned (reg) (b2r_local35) (b2r_local36)) | HostClaim b2r_local37 b2r_local38 ↦ (register_if_unowned (reg) (b2r_local37) (b2r_local38)) | HostShutdown b2r_local39 ↦ (remove_owner_sessions (reg) (b2r_local39)) ])"},
    SOther{""},
    SOther{"unfoldable pub replay_host_history_on : HostHistory → HostReg → HostReg"},
    SOther{"replay_host_history_on HistNil base = base"},
    SOther{"replay_host_history_on (HistCons b2r_local40 b2r_local41) base = (step_host_event ((replay_host_history_on (b2r_local41) (base))) (b2r_local40))"},
    SOther{""},
    SOther{"unfoldable pub replay_host_history : HostHistory → HostReg"},
    SOther{"replay_host_history hist = (replay_host_history_on (hist) (RegNil))"},
    SOther{""},
    SOther{"unfoldable pub allows_claim_for_lookup : OwnerLookup → ℕ → ClaimDecision"},
    SOther{"allows_claim_for_lookup lk caller = (elim (lk) [ OwnerNone ↦ ClaimAllow | OwnerSome b2r_local42 ↦ (cond ((eqb (b2r_local42) (caller))) (ClaimAllow) (ClaimDeny)) ])"},
    SOther{""},
    SOther{"unfoldable pub host_allows_claim : HostReg → ℕ → ℕ → ClaimDecision"},
    SOther{"host_allows_claim reg sid caller = (allows_claim_for_lookup ((lookup_session_owner (reg) (sid))) (caller))"},
    SOther{""},
    SOther{"unfoldable pub closes_for_lookup : OwnerLookup → ℕ → ShutdownAction"},
    SOther{"closes_for_lookup lk closing_owner = (elim (lk) [ OwnerNone ↦ KeepSession | OwnerSome b2r_local43 ↦ (cond ((eqb (b2r_local43) (closing_owner))) (CloseSession) (KeepSession)) ])"},
    SOther{""},
    SOther{"unfoldable pub host_session_closes_on_shutdown : HostReg → ℕ → ℕ → ShutdownAction"},
    SOther{"host_session_closes_on_shutdown reg closing_owner sid = (closes_for_lookup ((lookup_session_owner (reg) (sid))) (closing_owner))"},
    SOther{""},
    SOther{"unfoldable pub binding_target_for_unowned : HostReg → ℕ → BindingTarget"},
    SOther{"binding_target_for_unowned reg caller = (elim (reg) [ RegNil ↦ (BindToOwner (caller)) | RegCons b2r_local44 b2r_local45 b2r_local46 ↦ BindDrop ])"},
    SOther{""},
    SOther{"unfoldable pub binding_target_for_lookup : OwnerLookup → HostReg → ℕ → BindingTarget"},
    SOther{"binding_target_for_lookup lk reg caller = (elim (lk) [ OwnerSome b2r_local47 ↦ (BindToOwner (b2r_local47)) | OwnerNone ↦ (binding_target_for_unowned (reg) (caller)) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_host_binding_target : HostReg → ℕ → ℕ → BindingTarget"},
    SOther{"decide_host_binding_target reg sid caller = (binding_target_for_lookup ((lookup_session_owner (reg) (sid))) (reg) (caller))"},
    SOther{""},
    SOther{"unfoldable pub host_event_is_shutdown_of : HostEvent → ℕ → Bool"},
    SOther{"host_event_is_shutdown_of ev target_owner = (elim (ev) [ HostRegister b2r_local48 b2r_local49 ↦ false | HostClaim b2r_local50 b2r_local51 ↦ false | HostShutdown b2r_local52 ↦ (eqb (b2r_local52) (target_owner)) ])"},
    SOther{""},
    SOther{"unfoldable pub host_history_avoids_shutdown : HostHistory → ℕ → Bool"},
    SOther{"host_history_avoids_shutdown HistNil target_owner = true"},
    SOther{"host_history_avoids_shutdown (HistCons b2r_local53 b2r_local54) target_owner = (((not ((host_event_is_shutdown_of (b2r_local53) (target_owner))))) && ((host_history_avoids_shutdown (b2r_local54) (target_owner))))"},
    SOther{""},
    SOther{"unfoldable pub is_delta_decision : ContDecision → Bool"},
    SOther{"is_delta_decision d = (elim (d) [ ContDeltaIdle ↦ true | ContResume ↦ false | ContFreshSpawn ↦ false | ContBusyError ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub is_idle_phase : SessPhase → Bool"},
    SOther{"is_idle_phase p = (elim (p) [ PhaseIdle ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])"}
  ]

def spec_parts_text_1() -> {show_spec_parts(spec_parts_1()) == ["", "unfoldable pub step_call_state : CallState → CallEvent → CallState", "step_call_state st ev = (step_call_ev (ev) (st))", "", "unfoldable pub call_is_detached_visible : CallState → Bool", "call_is_detached_visible st = (elim (st) [ CallDetached ↦ true | CallAborted ↦ true | CallQueued ↦ false | CallActive ↦ false | CallParked ↦ false | CallDetaching aborted_0 ↦ false ])", "", "unfoldable pub scan_newest_binding : BranchList → BindLookup", "scan_newest_binding BranchNil = BindNone", "scan_newest_binding (BranchCons BrNone b2r_local22) = (scan_newest_binding (b2r_local22))", "scan_newest_binding (BranchCons BrBindingValid b2r_local22) = BindFound", "scan_newest_binding (BranchCons BrBindingCorrupt b2r_local22) = BindNone", "scan_newest_binding (BranchCons BrCompaction b2r_local22) = BindNone", "", "unfoldable pub is_evictable : SessPhase → Bool → Bool", "is_evictable phase has_pending_tools = (elim (phase) [ PhaseIdle ↦ (not (has_pending_tools)) | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])", "", "unfoldable pub decide_workspace_remove : ℕ → ℕ → Bool → Bool → CleanupDecision", "decide_workspace_remove expected_gen current_gen has_live_owner in_use = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (in_use) (PreserveInUse) (RemoveNow))))) (PreserveGenMismatch))", "", "unfoldable pub decide_workspace_prune : ℕ → ℕ → Bool → Bool → CleanupDecision", "decide_workspace_prune expected_gen current_gen has_live_owner is_expired = (cond ((eqb (expected_gen) (current_gen))) ((cond (has_live_owner) (PreserveLiveOwner) ((cond (is_expired) (RemoveNow) (PreserveInUse))))) (PreserveGenMismatch))", "", "unfoldable pub bridge_stop_check : Bool → ℕ → Bool → BridgeStopDecision", "bridge_stop_check is_running active_leases has_pending_io = (elim (is_running) [ false ↦ KeepBridge | true ↦ (elim (active_leases) [ zero ↦ (cond (has_pending_io) (KeepBridge) (StopBridge)) | suc b2r_local24 ↦ KeepBridge ]) ])", "", "unfoldable pub decide_bridge_stop_if_idle : BridgeState → BridgeStopDecision", "decide_bridge_stop_if_idle st = (elim (st) [ MkBridgeState b2r_local25 b2r_local26 b2r_local27 ↦ (bridge_stop_check (b2r_local25) (b2r_local26) (b2r_local27)) ])", "", "unfoldable pub lookup_session_owner : HostReg → ℕ → OwnerLookup", "lookup_session_owner RegNil sid = OwnerNone", "lookup_session_owner (RegCons b2r_local28 b2r_local29 b2r_local30) sid = (cond ((eqb (b2r_local28) (sid))) ((OwnerSome (b2r_local29))) ((lookup_session_owner (b2r_local30) (sid))))", "", "unfoldable pub remove_owner_step : Bool → ℕ → ℕ → HostReg → HostReg", "remove_owner_step eq session owner rest = (elim (eq) [ true ↦ rest | false ↦ (RegCons (session) (owner) (rest)) ])", "", "unfoldable pub remove_owner_sessions : HostReg → ℕ → HostReg", "remove_owner_sessions RegNil closing_owner = RegNil", "remove_owner_sessions (RegCons b2r_local31 b2r_local32 b2r_local33) closing_owner = (remove_owner_step ((eqb (b2r_local32) (closing_owner))) (b2r_local31) (b2r_local32) ((remove_owner_sessions (b2r_local33) (closing_owner))))", "", "unfoldable pub register_with_lookup : OwnerLookup → HostReg → ℕ → ℕ → HostReg", "register_with_lookup lk reg sid owner = (elim (lk) [ OwnerNone ↦ (RegCons (sid) (owner) (reg)) | OwnerSome b2r_local34 ↦ reg ])", "", "unfoldable pub register_if_unowned : HostReg → ℕ → ℕ → HostReg", "register_if_unowned reg sid owner = (register_with_lookup ((lookup_session_owner (reg) (sid))) (reg) (sid) (owner))", "", "unfoldable pub step_host_event : HostReg → HostEvent → HostReg", "step_host_event reg ev = (elim (ev) [ HostRegister b2r_local35 b2r_local36 ↦ (register_if_unowned (reg) (b2r_local35) (b2r_local36)) | HostClaim b2r_local37 b2r_local38 ↦ (register_if_unowned (reg) (b2r_local37) (b2r_local38)) | HostShutdown b2r_local39 ↦ (remove_owner_sessions (reg) (b2r_local39)) ])", "", "unfoldable pub replay_host_history_on : HostHistory → HostReg → HostReg", "replay_host_history_on HistNil base = base", "replay_host_history_on (HistCons b2r_local40 b2r_local41) base = (step_host_event ((replay_host_history_on (b2r_local41) (base))) (b2r_local40))", "", "unfoldable pub replay_host_history : HostHistory → HostReg", "replay_host_history hist = (replay_host_history_on (hist) (RegNil))", "", "unfoldable pub allows_claim_for_lookup : OwnerLookup → ℕ → ClaimDecision", "allows_claim_for_lookup lk caller = (elim (lk) [ OwnerNone ↦ ClaimAllow | OwnerSome b2r_local42 ↦ (cond ((eqb (b2r_local42) (caller))) (ClaimAllow) (ClaimDeny)) ])", "", "unfoldable pub host_allows_claim : HostReg → ℕ → ℕ → ClaimDecision", "host_allows_claim reg sid caller = (allows_claim_for_lookup ((lookup_session_owner (reg) (sid))) (caller))", "", "unfoldable pub closes_for_lookup : OwnerLookup → ℕ → ShutdownAction", "closes_for_lookup lk closing_owner = (elim (lk) [ OwnerNone ↦ KeepSession | OwnerSome b2r_local43 ↦ (cond ((eqb (b2r_local43) (closing_owner))) (CloseSession) (KeepSession)) ])", "", "unfoldable pub host_session_closes_on_shutdown : HostReg → ℕ → ℕ → ShutdownAction", "host_session_closes_on_shutdown reg closing_owner sid = (closes_for_lookup ((lookup_session_owner (reg) (sid))) (closing_owner))", "", "unfoldable pub binding_target_for_unowned : HostReg → ℕ → BindingTarget", "binding_target_for_unowned reg caller = (elim (reg) [ RegNil ↦ (BindToOwner (caller)) | RegCons b2r_local44 b2r_local45 b2r_local46 ↦ BindDrop ])", "", "unfoldable pub binding_target_for_lookup : OwnerLookup → HostReg → ℕ → BindingTarget", "binding_target_for_lookup lk reg caller = (elim (lk) [ OwnerSome b2r_local47 ↦ (BindToOwner (b2r_local47)) | OwnerNone ↦ (binding_target_for_unowned (reg) (caller)) ])", "", "unfoldable pub decide_host_binding_target : HostReg → ℕ → ℕ → BindingTarget", "decide_host_binding_target reg sid caller = (binding_target_for_lookup ((lookup_session_owner (reg) (sid))) (reg) (caller))", "", "unfoldable pub host_event_is_shutdown_of : HostEvent → ℕ → Bool", "host_event_is_shutdown_of ev target_owner = (elim (ev) [ HostRegister b2r_local48 b2r_local49 ↦ false | HostClaim b2r_local50 b2r_local51 ↦ false | HostShutdown b2r_local52 ↦ (eqb (b2r_local52) (target_owner)) ])", "", "unfoldable pub host_history_avoids_shutdown : HostHistory → ℕ → Bool", "host_history_avoids_shutdown HistNil target_owner = true", "host_history_avoids_shutdown (HistCons b2r_local53 b2r_local54) target_owner = (((not ((host_event_is_shutdown_of (b2r_local53) (target_owner))))) && ((host_history_avoids_shutdown (b2r_local54) (target_owner))))", "", "unfoldable pub is_delta_decision : ContDecision → Bool", "is_delta_decision d = (elim (d) [ ContDeltaIdle ↦ true | ContResume ↦ false | ContFreshSpawn ↦ false | ContBusyError ↦ false ])", "", "unfoldable pub is_idle_phase : SessPhase → Bool", "is_idle_phase p = (elim (p) [ PhaseIdle ↦ true | PhaseStarting ↦ false | PhaseActive ↦ false | PhaseParked ↦ false | PhaseDetaching ↦ false | PhaseDetachedReady ↦ false | PhaseClosed ↦ false ])"] : List<&2, String>}:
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
    Specs{"senpi_lifecycle", [["BindDrop", "BindNone", "BindToOwner", "BrBindingCorrupt", "BrCompaction", "BranchCons"], ["BranchList", "CallAborted", "CallDetached", "CallDetaching", "ClaimAllow", "ClaimDeny"], ["CloseSession", "EvAbort", "EvFinishDetach", "HostReg", "KeepBridge", "KeepSession"], ["MixAllParked", "MixPartial", "MkBridgeState", "OwnerNone", "OwnerSome", "PhaseActive"], ["PhaseDetaching", "PhaseParked", "PreserveGenMismatch", "PreserveLiveOwner", "RegCons"], ["ResDetachFirst", "ResReplyParked", "SessPhase", "StopBridge", "TurnBeginDispatch"], ["TurnEndOrCancel", "call_is_detached_visible", "can_dispatch_prompt"], ["decide_bridge_stop_if_idle", "decide_continuity", "decide_host_binding_target"], ["decide_tool_resolution", "decide_workspace_prune", "decide_workspace_remove"], ["host_allows_claim", "host_session_closes_on_shutdown", "is_delta_decision"], ["is_evictable", "is_idle_phase", "lookup_session_owner", "scan_newest_binding"], ["step_call_state", "step_turn_phase", "turn_transition_active"], ["turn_transition_allowed"]]},
    Has{KLaw{[], "delta_implies_idle_phase", None{}, ["", "        (p : SessPhase) → (hb hm nb : Bool) →", "        is_delta_decision (decide_continuity p hb hm nb) ≡ true →", "        is_idle_phase p ≡ true", "    "]}},
    Has{KLaw{[], "delta_implies_dispatchable", None{}, ["", "        (p : SessPhase) → (hb hm nb : Bool) →", "        is_delta_decision (decide_continuity p hb hm nb) ≡ true →", "        can_dispatch_prompt p ≡ true", "    "]}},
    Has{KLaw{[], "active_never_dispatches", None{}, ["", "        can_dispatch_prompt PhaseActive ≡ false", "    "]}},
    Has{KLaw{[], "parked_never_dispatches", None{}, ["", "        can_dispatch_prompt PhaseParked ≡ false", "    "]}},
    Has{KLaw{[], "detaching_never_dispatches", None{}, ["", "        can_dispatch_prompt PhaseDetaching ≡ false", "    "]}},
    Has{KLaw{[], "dispatch_begin_matches_can_dispatch", None{}, ["", "        (p : SessPhase) →", "        turn_transition_allowed (step_turn_phase p TurnBeginDispatch)", "        ≡ can_dispatch_prompt p", "    "]}},
    Has{KLaw{[], "dispatch_begin_sets_turn_active", None{}, ["", "        (p : SessPhase) →", "        can_dispatch_prompt p ≡ true →", "        turn_transition_active (step_turn_phase p TurnBeginDispatch) ≡ true", "    "]}},
    Has{KLaw{[], "dispatch_begin_active_refused", None{}, ["", "        turn_transition_allowed (step_turn_phase PhaseActive TurnBeginDispatch)", "        ≡ false", "    "]}},
    Has{KLaw{[], "cancel_always_clears_turn_active", None{}, ["", "        (p : SessPhase) →", "        turn_transition_active (step_turn_phase p TurnEndOrCancel) ≡ false", "    "]}},
    Has{KLaw{[], "mixed_results_always_detach_first", None{}, ["", "        (tc cc sc : Bool) →", "        decide_tool_resolution MixPartial tc cc sc ≡ ResDetachFirst", "    "]}},
    Has{KLaw{[], "tools_change_detaches_parked", None{}, ["", "        (cc sc : Bool) →", "        decide_tool_resolution MixAllParked true cc sc ≡ ResDetachFirst", "    "]}},
    Has{KLaw{[], "controls_change_detaches_parked", None{}, ["", "        (tc sc : Bool) →", "        decide_tool_resolution MixAllParked tc true sc ≡ ResDetachFirst", "    "]}},
    Has{KLaw{[], "system_prompt_alone_keeps_parked", None{}, ["", "        (sc : Bool) →", "        decide_tool_resolution MixAllParked false false sc ≡ ResReplyParked", "    "]}},
    Has{KLaw{[], "abort_mid_detach_stays_private", None{}, ["", "        (aborted : Bool) →", "        call_is_detached_visible (step_call_state (CallDetaching aborted) EvAbort)", "        ≡ false", "    "]}},
    Has{KLaw{[], "finish_detach_publishes_aborted", None{}, ["", "        (aborted : Bool) →", "        step_call_state", "            (step_call_state (CallDetaching aborted) EvAbort)", "            EvFinishDetach", "        ≡ CallAborted", "    "]}},
    Has{KLaw{[], "finish_detach_publishes_detached", None{}, ["", "        step_call_state (CallDetaching false) EvFinishDetach ≡ CallDetached", "    "]}},
    Has{KLaw{[], "compaction_blocks_binding", None{}, ["", "        (rest : BranchList) →", "        scan_newest_binding (BranchCons BrCompaction rest) ≡ BindNone", "    "]}},
    Has{KLaw{[], "corrupt_binding_fails_closed", None{}, ["", "        (rest : BranchList) →", "        scan_newest_binding (BranchCons BrBindingCorrupt rest) ≡ BindNone", "    "]}},
    Has{KLaw{[], "non_idle_never_evicted", None{}, ["", "        (p : SessPhase) → (pending : Bool) →", "        is_idle_phase p ≡ false →", "        is_evictable p pending ≡ false", "    "]}},
    Has{KLaw{[], "remove_gen_mismatch_preserves", None{}, ["", "        (exp gap : ℕ) → (live in_use : Bool) →", "        decide_workspace_remove exp (exp + (1 + gap)) live in_use", "        ≡ PreserveGenMismatch", "    "]}},
    Has{KLaw{[], "remove_live_owner_preserves", None{}, ["", "        (gen : ℕ) → (in_use : Bool) →", "        decide_workspace_remove gen gen true in_use ≡ PreserveLiveOwner", "    "]}},
    Has{KLaw{[], "prune_gen_mismatch_preserves", None{}, ["", "        (exp gap : ℕ) → (live expired : Bool) →", "        decide_workspace_prune exp (exp + (1 + gap)) live expired", "        ≡ PreserveGenMismatch", "    "]}},
    Has{KLaw{[], "prune_live_owner_preserves", None{}, ["", "        (gen : ℕ) → (expired : Bool) →", "        decide_workspace_prune gen gen true expired ≡ PreserveLiveOwner", "    "]}},
    Has{KLaw{[], "active_lease_blocks_bridge_stop", None{}, ["", "        (running : Bool) → (rest : ℕ) → (io : Bool) →", "        decide_bridge_stop_if_idle (MkBridgeState running (1 + rest) io)", "        ≡ KeepBridge", "    "]}},
    Has{KLaw{[], "idle_bridge_with_zero_leases_stops", None{}, ["", "        decide_bridge_stop_if_idle (MkBridgeState true 0 false) ≡ StopBridge", "    "]}},
    Has{KLaw{[], "host_shutdown_never_closes_other_owner_gt", None{}, ["", "        (reg : HostReg) → (sid owner gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_session_closes_on_shutdown reg (owner + (1 + gap)) sid ≡ KeepSession", "    "]}},
    Has{KLaw{[], "host_shutdown_never_closes_other_owner_lt", None{}, ["", "        (reg : HostReg) → (sid other gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome (other + (1 + gap)) →", "        host_session_closes_on_shutdown reg other sid ≡ KeepSession", "    "]}},
    Has{KLaw{[], "host_shutdown_never_closes_unowned", None{}, ["", "        (reg : HostReg) → (sid closing : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerNone →", "        host_session_closes_on_shutdown reg closing sid ≡ KeepSession", "    "]}},
    Has{KLaw{[], "host_own_shutdown_closes_own_session", None{}, ["", "        (reg : HostReg) → (sid owner : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_session_closes_on_shutdown reg owner sid ≡ CloseSession", "    "]}},
    Has{KLaw{[], "host_binding_never_writes_other_log", None{}, ["", "        (reg : HostReg) → (sid owner caller : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        decide_host_binding_target reg sid caller ≡ BindToOwner owner", "    "]}},
    Has{KLaw{[], "host_unowned_in_populated_drops_binding", None{}, ["", "        (s0 o0 : ℕ) → (tail : HostReg) → (sid caller : ℕ) →", "        lookup_session_owner (RegCons s0 o0 tail) sid ≡ OwnerNone →", "        decide_host_binding_target (RegCons s0 o0 tail) sid caller ≡ BindDrop", "    "]}},
    Has{KLaw{[], "host_claim_never_hijacks_owner_gt", None{}, ["", "        (reg : HostReg) → (sid owner gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_allows_claim reg sid (owner + (1 + gap)) ≡ ClaimDeny", "    "]}},
    Has{KLaw{[], "host_claim_never_hijacks_owner_lt", None{}, ["", "        (reg : HostReg) → (sid other gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome (other + (1 + gap)) →", "        host_allows_claim reg sid other ≡ ClaimDeny", "    "]}},
    Has{KLaw{[], "host_own_claim_allowed", None{}, ["", "        (reg : HostReg) → (sid owner : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_allows_claim reg sid owner ≡ ClaimAllow", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "", "ghost {", "    from Rattle.senpi_lifecycle.specs use", "        BindDrop, BindNone, BindToOwner, BrBindingCorrupt, BrCompaction, BranchCons,", "        BranchList, CallAborted, CallDetached, CallDetaching, ClaimAllow, ClaimDeny,", "        CloseSession, EvAbort, EvFinishDetach, HostReg, KeepBridge, KeepSession,", "        MixAllParked, MixPartial, MkBridgeState, OwnerNone, OwnerSome, PhaseActive,", "        PhaseDetaching, PhaseParked, PreserveGenMismatch, PreserveLiveOwner, RegCons,", "        ResDetachFirst, ResReplyParked, SessPhase, StopBridge, TurnBeginDispatch,", "        TurnEndOrCancel, call_is_detached_visible, can_dispatch_prompt,", "        decide_bridge_stop_if_idle, decide_continuity, decide_host_binding_target,", "        decide_tool_resolution, decide_workspace_prune, decide_workspace_remove,", "        host_allows_claim, host_session_closes_on_shutdown, is_delta_decision,", "        is_evictable, is_idle_phase, lookup_session_owner, scan_newest_binding,", "        step_call_state, step_turn_phase, turn_transition_active,", "        turn_transition_allowed", "};", "", "#[total]", "pub fn delta_implies_idle_phase()", "    ensures {", "        (p : SessPhase) → (hb hm nb : Bool) →", "        is_delta_decision (decide_continuity p hb hm nb) ≡ true →", "        is_idle_phase p ≡ true", "    }", "{}", "", "#[total]", "pub fn delta_implies_dispatchable()", "    ensures {", "        (p : SessPhase) → (hb hm nb : Bool) →", "        is_delta_decision (decide_continuity p hb hm nb) ≡ true →", "        can_dispatch_prompt p ≡ true", "    }", "{}", "", "#[total]", "pub fn active_never_dispatches()", "    ensures {", "        can_dispatch_prompt PhaseActive ≡ false", "    }", "{}", "", "#[total]", "pub fn parked_never_dispatches()", "    ensures {", "        can_dispatch_prompt PhaseParked ≡ false", "    }", "{}", "", "#[total]", "pub fn detaching_never_dispatches()", "    ensures {", "        can_dispatch_prompt PhaseDetaching ≡ false", "    }", "{}", "", "#[total]", "pub fn dispatch_begin_matches_can_dispatch()", "    ensures {", "        (p : SessPhase) →", "        turn_transition_allowed (step_turn_phase p TurnBeginDispatch)", "        ≡ can_dispatch_prompt p", "    }", "{}", "", "#[total]", "pub fn dispatch_begin_sets_turn_active()", "    ensures {", "        (p : SessPhase) →", "        can_dispatch_prompt p ≡ true →", "        turn_transition_active (step_turn_phase p TurnBeginDispatch) ≡ true", "    }", "{}", "", "#[total]", "pub fn dispatch_begin_active_refused()", "    ensures {", "        turn_transition_allowed (step_turn_phase PhaseActive TurnBeginDispatch)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn cancel_always_clears_turn_active()", "    ensures {", "        (p : SessPhase) →", "        turn_transition_active (step_turn_phase p TurnEndOrCancel) ≡ false", "    }", "{}", "", "#[total]", "pub fn mixed_results_always_detach_first()", "    ensures {", "        (tc cc sc : Bool) →", "        decide_tool_resolution MixPartial tc cc sc ≡ ResDetachFirst", "    }", "{}", "", "#[total]", "pub fn tools_change_detaches_parked()", "    ensures {", "        (cc sc : Bool) →", "        decide_tool_resolution MixAllParked true cc sc ≡ ResDetachFirst", "    }", "{}", "", "#[total]", "pub fn controls_change_detaches_parked()", "    ensures {", "        (tc sc : Bool) →", "        decide_tool_resolution MixAllParked tc true sc ≡ ResDetachFirst", "    }", "{}", "", "#[total]", "pub fn system_prompt_alone_keeps_parked()", "    ensures {", "        (sc : Bool) →", "        decide_tool_resolution MixAllParked false false sc ≡ ResReplyParked", "    }", "{}", "", "#[total]", "pub fn abort_mid_detach_stays_private()", "    ensures {", "        (aborted : Bool) →", "        call_is_detached_visible (step_call_state (CallDetaching aborted) EvAbort)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn finish_detach_publishes_aborted()", "    ensures {", "        (aborted : Bool) →", "        step_call_state", "            (step_call_state (CallDetaching aborted) EvAbort)", "            EvFinishDetach", "        ≡ CallAborted", "    }", "{}", "", "#[total]", "pub fn finish_detach_publishes_detached()", "    ensures {", "        step_call_state (CallDetaching false) EvFinishDetach ≡ CallDetached", "    }", "{}", "", "#[total]", "pub fn compaction_blocks_binding()", "    ensures {", "        (rest : BranchList) →", "        scan_newest_binding (BranchCons BrCompaction rest) ≡ BindNone", "    }", "{}", "", "#[total]", "pub fn corrupt_binding_fails_closed()", "    ensures {", "        (rest : BranchList) →", "        scan_newest_binding (BranchCons BrBindingCorrupt rest) ≡ BindNone", "    }", "{}", "", "#[total]", "pub fn non_idle_never_evicted()", "    ensures {", "        (p : SessPhase) → (pending : Bool) →", "        is_idle_phase p ≡ false →", "        is_evictable p pending ≡ false", "    }", "{}", "", "#[total]", "pub fn remove_gen_mismatch_preserves()", "    ensures {", "        (exp gap : ℕ) → (live in_use : Bool) →", "        decide_workspace_remove exp (exp + (1 + gap)) live in_use", "        ≡ PreserveGenMismatch", "    }", "{}", "", "#[total]", "pub fn remove_live_owner_preserves()", "    ensures {", "        (gen : ℕ) → (in_use : Bool) →", "        decide_workspace_remove gen gen true in_use ≡ PreserveLiveOwner", "    }", "{}", "", "#[total]", "pub fn prune_gen_mismatch_preserves()", "    ensures {", "        (exp gap : ℕ) → (live expired : Bool) →", "        decide_workspace_prune exp (exp + (1 + gap)) live expired", "        ≡ PreserveGenMismatch", "    }", "{}", "", "#[total]", "pub fn prune_live_owner_preserves()", "    ensures {", "        (gen : ℕ) → (expired : Bool) →", "        decide_workspace_prune gen gen true expired ≡ PreserveLiveOwner", "    }", "{}", "", "#[total]", "pub fn active_lease_blocks_bridge_stop()", "    ensures {", "        (running : Bool) → (rest : ℕ) → (io : Bool) →", "        decide_bridge_stop_if_idle (MkBridgeState running (1 + rest) io)", "        ≡ KeepBridge", "    }", "{}", "", "#[total]", "pub fn idle_bridge_with_zero_leases_stops()", "    ensures {", "        decide_bridge_stop_if_idle (MkBridgeState true 0 false) ≡ StopBridge", "    }", "{}", "", "#[total]", "pub fn host_shutdown_never_closes_other_owner_gt()", "    ensures {", "        (reg : HostReg) → (sid owner gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_session_closes_on_shutdown reg (owner + (1 + gap)) sid ≡ KeepSession", "    }", "{}", "", "#[total]", "pub fn host_shutdown_never_closes_other_owner_lt()", "    ensures {", "        (reg : HostReg) → (sid other gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome (other + (1 + gap)) →", "        host_session_closes_on_shutdown reg other sid ≡ KeepSession", "    }", "{}", "", "#[total]", "pub fn host_shutdown_never_closes_unowned()", "    ensures {", "        (reg : HostReg) → (sid closing : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerNone →", "        host_session_closes_on_shutdown reg closing sid ≡ KeepSession", "    }", "{}", "", "#[total]", "pub fn host_own_shutdown_closes_own_session()", "    ensures {", "        (reg : HostReg) → (sid owner : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_session_closes_on_shutdown reg owner sid ≡ CloseSession", "    }", "{}", "", "#[total]", "pub fn host_binding_never_writes_other_log()", "    ensures {", "        (reg : HostReg) → (sid owner caller : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        decide_host_binding_target reg sid caller ≡ BindToOwner owner", "    }", "{}", "", "#[total]", "pub fn host_unowned_in_populated_drops_binding()", "    ensures {", "        (s0 o0 : ℕ) → (tail : HostReg) → (sid caller : ℕ) →", "        lookup_session_owner (RegCons s0 o0 tail) sid ≡ OwnerNone →", "        decide_host_binding_target (RegCons s0 o0 tail) sid caller ≡ BindDrop", "    }", "{}", "", "#[total]", "pub fn host_claim_never_hijacks_owner_gt()", "    ensures {", "        (reg : HostReg) → (sid owner gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_allows_claim reg sid (owner + (1 + gap)) ≡ ClaimDeny", "    }", "{}", "", "#[total]", "pub fn host_claim_never_hijacks_owner_lt()", "    ensures {", "        (reg : HostReg) → (sid other gap : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome (other + (1 + gap)) →", "        host_allows_claim reg sid other ≡ ClaimDeny", "    }", "{}", "", "#[total]", "pub fn host_own_claim_allowed()", "    ensures {", "        (reg : HostReg) → (sid owner : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerSome owner →", "        host_allows_claim reg sid owner ≡ ClaimAllow", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt_1() -> List<&2, Part>:
  [
    Has{KLaw{[], "host_unowned_claim_allowed", None{}, ["", "        (reg : HostReg) → (sid caller : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerNone →", "        host_allows_claim reg sid caller ≡ ClaimAllow", "    "]}}
  ]

def laws_rt_text_1() -> {show_parts(laws_rt_1()) == ["#[total]", "pub fn host_unowned_claim_allowed()", "    ensures {", "        (reg : HostReg) → (sid caller : ℕ) →", "        lookup_session_owner reg sid ≡ OwnerNone →", "        host_allows_claim reg sid caller ≡ ClaimAllow", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  List.append(&2, Part, laws_rt_0(), laws_rt_1())

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_lifecycle") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["delta_implies_idle_phase", "delta_implies_dispatchable", "active_never_dispatches", "parked_never_dispatches", "detaching_never_dispatches", "dispatch_begin_matches_can_dispatch", "dispatch_begin_sets_turn_active", "dispatch_begin_active_refused", "cancel_always_clears_turn_active", "mixed_results_always_detach_first", "tools_change_detaches_parked", "controls_change_detaches_parked", "system_prompt_alone_keeps_parked", "abort_mid_detach_stays_private", "finish_detach_publishes_aborted", "finish_detach_publishes_detached", "compaction_blocks_binding", "corrupt_binding_fails_closed", "non_idle_never_evicted", "remove_gen_mismatch_preserves", "remove_live_owner_preserves", "prune_gen_mismatch_preserves", "prune_live_owner_preserves", "active_lease_blocks_bridge_stop", "idle_bridge_with_zero_leases_stops", "host_shutdown_never_closes_other_owner_gt", "host_shutdown_never_closes_other_owner_lt", "host_shutdown_never_closes_unowned", "host_own_shutdown_closes_own_session", "host_binding_never_writes_other_log", "host_unowned_in_populated_drops_binding", "host_claim_never_hijacks_owner_gt", "host_claim_never_hijacks_owner_lt", "host_own_claim_allowed", "host_unowned_claim_allowed"] : List<&2, String>}:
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
    -f_call_is_detached_visible: K.CallState -> Bool,
    -f_can_dispatch_prompt: K.SessPhase -> Bool,
    -f_decide_bridge_stop_if_idle: K.BridgeState -> K.BridgeStopDecision,
    -f_decide_continuity: K.SessPhase -> Bool -> Bool -> Bool -> K.ContDecision,
    -f_decide_host_binding_target: K.HostReg -> Nat -> Nat -> K.BindingTarget
  }

type OpsG2 is Data:
  OpsG2{
    -f_decide_tool_resolution: K.PendingMix -> Bool -> Bool -> Bool -> K.ToolResAction,
    -f_decide_workspace_prune: Nat -> Nat -> Bool -> Bool -> K.CleanupDecision,
    -f_decide_workspace_remove: Nat -> Nat -> Bool -> Bool -> K.CleanupDecision,
    -f_host_allows_claim: K.HostReg -> Nat -> Nat -> K.ClaimDecision,
    -f_host_session_closes_on_shutdown: K.HostReg -> Nat -> Nat -> K.ShutdownAction,
    -f_is_delta_decision: K.ContDecision -> Bool,
    -f_is_evictable: K.SessPhase -> Bool -> Bool,
    -f_is_idle_phase: K.SessPhase -> Bool
  }

type OpsG3 is Data:
  OpsG3{
    -f_lookup_session_owner: K.HostReg -> Nat -> K.OwnerLookup,
    -f_scan_newest_binding: K.BranchList -> K.BindLookup,
    -f_step_call_state: K.CallState -> K.CallEvent -> K.CallState,
    -f_step_turn_phase: K.SessPhase -> K.TurnTransitionEvent -> K.TurnTransitionResult,
    -f_turn_transition_active: K.TurnTransitionResult -> Bool,
    -f_turn_transition_allowed: K.TurnTransitionResult -> Bool
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2, g3: OpsG3}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => K.call_is_detached_visible(v0), v0 => K.can_dispatch_prompt(v0), v0 => K.decide_bridge_stop_if_idle(v0), v0 => v1 => v2 => v3 => K.decide_continuity(v0, v1, v2, v3), v0 => v1 => v2 => K.decide_host_binding_target(v0, v1, v2)},
    OpsG2{v0 => v1 => v2 => v3 => K.decide_tool_resolution(v0, v1, v2, v3), v0 => v1 => v2 => v3 => K.decide_workspace_prune(v0, v1, v2, v3), v0 => v1 => v2 => v3 => K.decide_workspace_remove(v0, v1, v2, v3), v0 => v1 => v2 => K.host_allows_claim(v0, v1, v2), v0 => v1 => v2 => K.host_session_closes_on_shutdown(v0, v1, v2), v0 => L.is_delta_decision(v0), v0 => v1 => K.is_evictable(v0, v1), v0 => L.is_idle_phase(v0)},
    OpsG3{v0 => v1 => K.lookup_session_owner(v0, v1), v0 => K.scan_newest_binding(v0), v0 => v1 => K.step_call_state(v0, v1), v0 => v1 => K.step_turn_phase(v0, v1), v0 => K.turn_transition_active(v0), v0 => K.turn_transition_allowed(v0)}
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
  T_BindLookup{}
  T_BindingTarget{}
  T_BranchEntryKind{}
  T_BranchList{}
  T_BridgeState{}
  T_BridgeStopDecision{}
  T_CallEvent{}
  T_CallState{}
  T_ClaimDecision{}
  T_CleanupDecision{}
  T_ContDecision{}
  T_HostReg{}
  T_OwnerLookup{}
  T_PendingMix{}
  T_SessPhase{}
  T_ShutdownAction{}
  T_ToolResAction{}
  T_TurnTransitionEvent{}
  T_TurnTransitionResult{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_BindLookup{}: K.BindLookup
    case T_BindingTarget{}: K.BindingTarget
    case T_BranchEntryKind{}: K.BranchEntryKind
    case T_BranchList{}: K.BranchList
    case T_BridgeState{}: K.BridgeState
    case T_BridgeStopDecision{}: K.BridgeStopDecision
    case T_CallEvent{}: K.CallEvent
    case T_CallState{}: K.CallState
    case T_ClaimDecision{}: K.ClaimDecision
    case T_CleanupDecision{}: K.CleanupDecision
    case T_ContDecision{}: K.ContDecision
    case T_HostReg{}: K.HostReg
    case T_OwnerLookup{}: K.OwnerLookup
    case T_PendingMix{}: K.PendingMix
    case T_SessPhase{}: K.SessPhase
    case T_ShutdownAction{}: K.ShutdownAction
    case T_ToolResAction{}: K.ToolResAction
    case T_TurnTransitionEvent{}: K.TurnTransitionEvent
    case T_TurnTransitionResult{}: K.TurnTransitionResult

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_BindLookup{}: "BindLookup"
    case T_BindingTarget{}: "BindingTarget"
    case T_BranchEntryKind{}: "BranchEntryKind"
    case T_BranchList{}: "BranchList"
    case T_BridgeState{}: "BridgeState"
    case T_BridgeStopDecision{}: "BridgeStopDecision"
    case T_CallEvent{}: "CallEvent"
    case T_CallState{}: "CallState"
    case T_ClaimDecision{}: "ClaimDecision"
    case T_CleanupDecision{}: "CleanupDecision"
    case T_ContDecision{}: "ContDecision"
    case T_HostReg{}: "HostReg"
    case T_OwnerLookup{}: "OwnerLookup"
    case T_PendingMix{}: "PendingMix"
    case T_SessPhase{}: "SessPhase"
    case T_ShutdownAction{}: "ShutdownAction"
    case T_ToolResAction{}: "ToolResAction"
    case T_TurnTransitionEvent{}: "TurnTransitionEvent"
    case T_TurnTransitionResult{}: "TurnTransitionResult"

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

def rt_type_of_n_4(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ndLookup"), T_BindLookup{}, Bool.pick(Ty, String.eq(s, "ndingTarget"), T_BindingTarget{}, Bad{}))

def rt_type_of_n_7(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "nchEntryKind"), T_BranchEntryKind{}, Bool.pick(Ty, String.eq(s, "nchList"), T_BranchList{}, Bad{}))

def rt_type_of_n_8(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "dgeState"), T_BridgeState{}, Bool.pick(Ty, String.eq(s, "dgeStopDecision"), T_BridgeStopDecision{}, Bad{}))

def rt_type_of_go_6(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 105), Bool.pick(Ty, U32.is_eq(c, 97), rt_type_of_n_7(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 105), rt_type_of_n_8(r), Bad{}))

def rt_type_of_n_5(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_6(c, r)

def rt_type_of_go_3(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 111), Bool.pick(Ty, U32.is_eq(c, 105), rt_type_of_n_4(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 114), Bool.pick(Ty, U32.is_eq(c, 111), Bool.pick(Ty, String.eq(r, "ol"), Boo{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 114), rt_type_of_n_5(r), Bad{})))

def rt_type_of_n_2(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_3(c, r)

def rt_type_of_n_11(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "llEvent"), T_CallEvent{}, Bool.pick(Ty, String.eq(s, "llState"), T_CallState{}, Bad{}))

def rt_type_of_n_12(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "aimDecision"), T_ClaimDecision{}, Bool.pick(Ty, String.eq(s, "eanupDecision"), T_CleanupDecision{}, Bad{}))

def rt_type_of_go_10(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 108), Bool.pick(Ty, U32.is_eq(c, 97), rt_type_of_n_11(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 111), Bool.pick(Ty, U32.is_eq(c, 108), rt_type_of_n_12(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 111), Bool.pick(Ty, String.eq(r, "ntDecision"), T_ContDecision{}, Bad{}), Bad{})))

def rt_type_of_n_9(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_10(c, r)

def rt_type_of_n_13(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "essPhase"), T_SessPhase{}, Bool.pick(Ty, String.eq(s, "hutdownAction"), T_ShutdownAction{}, Bad{}))

def rt_type_of_n_16(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "rnTransitionEvent"), T_TurnTransitionEvent{}, Bool.pick(Ty, String.eq(s, "rnTransitionResult"), T_TurnTransitionResult{}, Bad{}))

def rt_type_of_go_15(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 117), Bool.pick(Ty, U32.is_eq(c, 111), Bool.pick(Ty, String.eq(r, "olResAction"), T_ToolResAction{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 117), rt_type_of_n_16(r), Bad{}))

def rt_type_of_n_14(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_15(c, r)

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), rt_type_of_n_2(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), rt_type_of_n_9(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 72), Bool.pick(Ty, String.eq(r, "ostReg"), T_HostReg{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "wnerLookup"), T_OwnerLookup{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "endingMix"), T_PendingMix{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 83), rt_type_of_n_13(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 84), rt_type_of_n_14(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{}))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_n_8(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ndLookup"), T_BindLookup{}, Bool.pick(Ty, String.eq(s, "ndingTarget"), T_BindingTarget{}, Bad{}))

def bend_type_of_n_11(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "nchEntryKind"), T_BranchEntryKind{}, Bool.pick(Ty, String.eq(s, "nchList"), T_BranchList{}, Bad{}))

def bend_type_of_n_12(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "dgeState"), T_BridgeState{}, Bool.pick(Ty, String.eq(s, "dgeStopDecision"), T_BridgeStopDecision{}, Bad{}))

def bend_type_of_go_10(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 105), Bool.pick(Ty, U32.is_eq(c, 97), bend_type_of_n_11(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 105), bend_type_of_n_12(r), Bad{}))

def bend_type_of_n_9(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_10(c, r)

def bend_type_of_go_7(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 114), Bool.pick(Ty, U32.is_eq(c, 105), bend_type_of_n_8(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 114), bend_type_of_n_9(r), Bad{}))

def bend_type_of_n_6(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_7(c, r)

def bend_type_of_n_15(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "llEvent"), T_CallEvent{}, Bool.pick(Ty, String.eq(s, "llState"), T_CallState{}, Bad{}))

def bend_type_of_n_16(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "aimDecision"), T_ClaimDecision{}, Bool.pick(Ty, String.eq(s, "eanupDecision"), T_CleanupDecision{}, Bad{}))

def bend_type_of_go_14(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 108), Bool.pick(Ty, U32.is_eq(c, 97), bend_type_of_n_15(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 111), Bool.pick(Ty, U32.is_eq(c, 108), bend_type_of_n_16(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 111), Bool.pick(Ty, String.eq(r, "ntDecision"), T_ContDecision{}, Bad{}), Bad{})))

def bend_type_of_n_13(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_14(c, r)

def bend_type_of_n_17(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "essPhase"), T_SessPhase{}, Bool.pick(Ty, String.eq(s, "hutdownAction"), T_ShutdownAction{}, Bad{}))

def bend_type_of_n_20(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "rnTransitionEvent"), T_TurnTransitionEvent{}, Bool.pick(Ty, String.eq(s, "rnTransitionResult"), T_TurnTransitionResult{}, Bad{}))

def bend_type_of_go_19(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 117), Bool.pick(Ty, U32.is_eq(c, 111), Bool.pick(Ty, String.eq(r, "olResAction"), T_ToolResAction{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 117), bend_type_of_n_20(r), Bad{}))

def bend_type_of_n_18(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_19(c, r)

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), bend_type_of_n_6(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_eq(c, 67), bend_type_of_n_13(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 72), Bool.pick(Ty, String.eq(r, "ostReg"), T_HostReg{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "wnerLookup"), T_OwnerLookup{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "endingMix"), T_PendingMix{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 83), bend_type_of_n_17(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 84), bend_type_of_n_18(r), Bad{}))))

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

def same_T_BindLookup(-ops: Ops, loose: Bool, -x: K.BindLookup, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BindLookup{}, y}: {x == y : K.BindLookup}
    case _: bad_prop(loose)

def same_T_BindingTarget(-ops: Ops, loose: Bool, -x: K.BindingTarget, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BindingTarget{}, y}: {x == y : K.BindingTarget}
    case _: bad_prop(loose)

def same_T_BranchEntryKind(-ops: Ops, loose: Bool, -x: K.BranchEntryKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BranchEntryKind{}, y}: {x == y : K.BranchEntryKind}
    case _: bad_prop(loose)

def same_T_BranchList(-ops: Ops, loose: Bool, -x: K.BranchList, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BranchList{}, y}: {x == y : K.BranchList}
    case _: bad_prop(loose)

def same_T_BridgeState(-ops: Ops, loose: Bool, -x: K.BridgeState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BridgeState{}, y}: {x == y : K.BridgeState}
    case _: bad_prop(loose)

def same_T_BridgeStopDecision(-ops: Ops, loose: Bool, -x: K.BridgeStopDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BridgeStopDecision{}, y}: {x == y : K.BridgeStopDecision}
    case _: bad_prop(loose)

def same_T_CallEvent(-ops: Ops, loose: Bool, -x: K.CallEvent, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallEvent{}, y}: {x == y : K.CallEvent}
    case _: bad_prop(loose)

def same_T_CallState(-ops: Ops, loose: Bool, -x: K.CallState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallState{}, y}: {x == y : K.CallState}
    case _: bad_prop(loose)

def same_T_ClaimDecision(-ops: Ops, loose: Bool, -x: K.ClaimDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClaimDecision{}, y}: {x == y : K.ClaimDecision}
    case _: bad_prop(loose)

def same_T_CleanupDecision(-ops: Ops, loose: Bool, -x: K.CleanupDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CleanupDecision{}, y}: {x == y : K.CleanupDecision}
    case _: bad_prop(loose)

def same_T_ContDecision(-ops: Ops, loose: Bool, -x: K.ContDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ContDecision{}, y}: {x == y : K.ContDecision}
    case _: bad_prop(loose)

def same_T_HostReg(-ops: Ops, loose: Bool, -x: K.HostReg, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HostReg{}, y}: {x == y : K.HostReg}
    case _: bad_prop(loose)

def same_T_OwnerLookup(-ops: Ops, loose: Bool, -x: K.OwnerLookup, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OwnerLookup{}, y}: {x == y : K.OwnerLookup}
    case _: bad_prop(loose)

def same_T_PendingMix(-ops: Ops, loose: Bool, -x: K.PendingMix, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PendingMix{}, y}: {x == y : K.PendingMix}
    case _: bad_prop(loose)

def same_T_SessPhase(-ops: Ops, loose: Bool, -x: K.SessPhase, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SessPhase{}, y}: {x == y : K.SessPhase}
    case _: bad_prop(loose)

def same_T_ShutdownAction(-ops: Ops, loose: Bool, -x: K.ShutdownAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ShutdownAction{}, y}: {x == y : K.ShutdownAction}
    case _: bad_prop(loose)

def same_T_ToolResAction(-ops: Ops, loose: Bool, -x: K.ToolResAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolResAction{}, y}: {x == y : K.ToolResAction}
    case _: bad_prop(loose)

def same_T_TurnTransitionEvent(-ops: Ops, loose: Bool, -x: K.TurnTransitionEvent, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TurnTransitionEvent{}, y}: {x == y : K.TurnTransitionEvent}
    case _: bad_prop(loose)

def same_T_TurnTransitionResult(-ops: Ops, loose: Bool, -x: K.TurnTransitionResult, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TurnTransitionResult{}, y}: {x == y : K.TurnTransitionResult}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_BindLookup{}, x}: same_T_BindLookup(ops, loose, x, v)
    case Val{T_BindingTarget{}, x}: same_T_BindingTarget(ops, loose, x, v)
    case Val{T_BranchEntryKind{}, x}: same_T_BranchEntryKind(ops, loose, x, v)
    case Val{T_BranchList{}, x}: same_T_BranchList(ops, loose, x, v)
    case Val{T_BridgeState{}, x}: same_T_BridgeState(ops, loose, x, v)
    case Val{T_BridgeStopDecision{}, x}: same_T_BridgeStopDecision(ops, loose, x, v)
    case Val{T_CallEvent{}, x}: same_T_CallEvent(ops, loose, x, v)
    case Val{T_CallState{}, x}: same_T_CallState(ops, loose, x, v)
    case Val{T_ClaimDecision{}, x}: same_T_ClaimDecision(ops, loose, x, v)
    case Val{T_CleanupDecision{}, x}: same_T_CleanupDecision(ops, loose, x, v)
    case Val{T_ContDecision{}, x}: same_T_ContDecision(ops, loose, x, v)
    case Val{T_HostReg{}, x}: same_T_HostReg(ops, loose, x, v)
    case Val{T_OwnerLookup{}, x}: same_T_OwnerLookup(ops, loose, x, v)
    case Val{T_PendingMix{}, x}: same_T_PendingMix(ops, loose, x, v)
    case Val{T_SessPhase{}, x}: same_T_SessPhase(ops, loose, x, v)
    case Val{T_ShutdownAction{}, x}: same_T_ShutdownAction(ops, loose, x, v)
    case Val{T_ToolResAction{}, x}: same_T_ToolResAction(ops, loose, x, v)
    case Val{T_TurnTransitionEvent{}, x}: same_T_TurnTransitionEvent(ops, loose, x, v)
    case Val{T_TurnTransitionResult{}, x}: same_T_TurnTransitionResult(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BindLookup(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BindLookup{}, x}: same_T_BindLookup(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BindingTarget(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BindingTarget{}, x}: same_T_BindingTarget(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BranchEntryKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BranchEntryKind{}, x}: same_T_BranchEntryKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BranchList(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BranchList{}, x}: same_T_BranchList(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BridgeState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BridgeState{}, x}: same_T_BridgeState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BridgeStopDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BridgeStopDecision{}, x}: same_T_BridgeStopDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CallEvent(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallEvent{}, x}: same_T_CallEvent(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CallState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallState{}, x}: same_T_CallState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ClaimDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClaimDecision{}, x}: same_T_ClaimDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CleanupDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CleanupDecision{}, x}: same_T_CleanupDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ContDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ContDecision{}, x}: same_T_ContDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_HostReg(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HostReg{}, x}: same_T_HostReg(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_OwnerLookup(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OwnerLookup{}, x}: same_T_OwnerLookup(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_PendingMix(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PendingMix{}, x}: same_T_PendingMix(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_SessPhase(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SessPhase{}, x}: same_T_SessPhase(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ShutdownAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ShutdownAction{}, x}: same_T_ShutdownAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ToolResAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolResAction{}, x}: same_T_ToolResAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_TurnTransitionEvent(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TurnTransitionEvent{}, x}: same_T_TurnTransitionEvent(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_TurnTransitionResult(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TurnTransitionResult{}, x}: same_T_TurnTransitionResult(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_BindLookup{}: same_at_T_BindLookup(ops, loose, u, v)
    case T_BindingTarget{}: same_at_T_BindingTarget(ops, loose, u, v)
    case T_BranchEntryKind{}: same_at_T_BranchEntryKind(ops, loose, u, v)
    case T_BranchList{}: same_at_T_BranchList(ops, loose, u, v)
    case T_BridgeState{}: same_at_T_BridgeState(ops, loose, u, v)
    case T_BridgeStopDecision{}: same_at_T_BridgeStopDecision(ops, loose, u, v)
    case T_CallEvent{}: same_at_T_CallEvent(ops, loose, u, v)
    case T_CallState{}: same_at_T_CallState(ops, loose, u, v)
    case T_ClaimDecision{}: same_at_T_ClaimDecision(ops, loose, u, v)
    case T_CleanupDecision{}: same_at_T_CleanupDecision(ops, loose, u, v)
    case T_ContDecision{}: same_at_T_ContDecision(ops, loose, u, v)
    case T_HostReg{}: same_at_T_HostReg(ops, loose, u, v)
    case T_OwnerLookup{}: same_at_T_OwnerLookup(ops, loose, u, v)
    case T_PendingMix{}: same_at_T_PendingMix(ops, loose, u, v)
    case T_SessPhase{}: same_at_T_SessPhase(ops, loose, u, v)
    case T_ShutdownAction{}: same_at_T_ShutdownAction(ops, loose, u, v)
    case T_ToolResAction{}: same_at_T_ToolResAction(ops, loose, u, v)
    case T_TurnTransitionEvent{}: same_at_T_TurnTransitionEvent(ops, loose, u, v)
    case T_TurnTransitionResult{}: same_at_T_TurnTransitionResult(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_BindLookup(-ops: Ops, loose: Bool, -x: K.BindLookup, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BindLookup{}, y}: {x != y : K.BindLookup}
    case _: bad_prop(loose)

def diff_T_BindingTarget(-ops: Ops, loose: Bool, -x: K.BindingTarget, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BindingTarget{}, y}: {x != y : K.BindingTarget}
    case _: bad_prop(loose)

def diff_T_BranchEntryKind(-ops: Ops, loose: Bool, -x: K.BranchEntryKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BranchEntryKind{}, y}: {x != y : K.BranchEntryKind}
    case _: bad_prop(loose)

def diff_T_BranchList(-ops: Ops, loose: Bool, -x: K.BranchList, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BranchList{}, y}: {x != y : K.BranchList}
    case _: bad_prop(loose)

def diff_T_BridgeState(-ops: Ops, loose: Bool, -x: K.BridgeState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BridgeState{}, y}: {x != y : K.BridgeState}
    case _: bad_prop(loose)

def diff_T_BridgeStopDecision(-ops: Ops, loose: Bool, -x: K.BridgeStopDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BridgeStopDecision{}, y}: {x != y : K.BridgeStopDecision}
    case _: bad_prop(loose)

def diff_T_CallEvent(-ops: Ops, loose: Bool, -x: K.CallEvent, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallEvent{}, y}: {x != y : K.CallEvent}
    case _: bad_prop(loose)

def diff_T_CallState(-ops: Ops, loose: Bool, -x: K.CallState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallState{}, y}: {x != y : K.CallState}
    case _: bad_prop(loose)

def diff_T_ClaimDecision(-ops: Ops, loose: Bool, -x: K.ClaimDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClaimDecision{}, y}: {x != y : K.ClaimDecision}
    case _: bad_prop(loose)

def diff_T_CleanupDecision(-ops: Ops, loose: Bool, -x: K.CleanupDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CleanupDecision{}, y}: {x != y : K.CleanupDecision}
    case _: bad_prop(loose)

def diff_T_ContDecision(-ops: Ops, loose: Bool, -x: K.ContDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ContDecision{}, y}: {x != y : K.ContDecision}
    case _: bad_prop(loose)

def diff_T_HostReg(-ops: Ops, loose: Bool, -x: K.HostReg, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HostReg{}, y}: {x != y : K.HostReg}
    case _: bad_prop(loose)

def diff_T_OwnerLookup(-ops: Ops, loose: Bool, -x: K.OwnerLookup, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OwnerLookup{}, y}: {x != y : K.OwnerLookup}
    case _: bad_prop(loose)

def diff_T_PendingMix(-ops: Ops, loose: Bool, -x: K.PendingMix, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PendingMix{}, y}: {x != y : K.PendingMix}
    case _: bad_prop(loose)

def diff_T_SessPhase(-ops: Ops, loose: Bool, -x: K.SessPhase, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SessPhase{}, y}: {x != y : K.SessPhase}
    case _: bad_prop(loose)

def diff_T_ShutdownAction(-ops: Ops, loose: Bool, -x: K.ShutdownAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ShutdownAction{}, y}: {x != y : K.ShutdownAction}
    case _: bad_prop(loose)

def diff_T_ToolResAction(-ops: Ops, loose: Bool, -x: K.ToolResAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolResAction{}, y}: {x != y : K.ToolResAction}
    case _: bad_prop(loose)

def diff_T_TurnTransitionEvent(-ops: Ops, loose: Bool, -x: K.TurnTransitionEvent, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TurnTransitionEvent{}, y}: {x != y : K.TurnTransitionEvent}
    case _: bad_prop(loose)

def diff_T_TurnTransitionResult(-ops: Ops, loose: Bool, -x: K.TurnTransitionResult, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TurnTransitionResult{}, y}: {x != y : K.TurnTransitionResult}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_BindLookup{}, x}: diff_T_BindLookup(ops, loose, x, v)
    case Val{T_BindingTarget{}, x}: diff_T_BindingTarget(ops, loose, x, v)
    case Val{T_BranchEntryKind{}, x}: diff_T_BranchEntryKind(ops, loose, x, v)
    case Val{T_BranchList{}, x}: diff_T_BranchList(ops, loose, x, v)
    case Val{T_BridgeState{}, x}: diff_T_BridgeState(ops, loose, x, v)
    case Val{T_BridgeStopDecision{}, x}: diff_T_BridgeStopDecision(ops, loose, x, v)
    case Val{T_CallEvent{}, x}: diff_T_CallEvent(ops, loose, x, v)
    case Val{T_CallState{}, x}: diff_T_CallState(ops, loose, x, v)
    case Val{T_ClaimDecision{}, x}: diff_T_ClaimDecision(ops, loose, x, v)
    case Val{T_CleanupDecision{}, x}: diff_T_CleanupDecision(ops, loose, x, v)
    case Val{T_ContDecision{}, x}: diff_T_ContDecision(ops, loose, x, v)
    case Val{T_HostReg{}, x}: diff_T_HostReg(ops, loose, x, v)
    case Val{T_OwnerLookup{}, x}: diff_T_OwnerLookup(ops, loose, x, v)
    case Val{T_PendingMix{}, x}: diff_T_PendingMix(ops, loose, x, v)
    case Val{T_SessPhase{}, x}: diff_T_SessPhase(ops, loose, x, v)
    case Val{T_ShutdownAction{}, x}: diff_T_ShutdownAction(ops, loose, x, v)
    case Val{T_ToolResAction{}, x}: diff_T_ToolResAction(ops, loose, x, v)
    case Val{T_TurnTransitionEvent{}, x}: diff_T_TurnTransitionEvent(ops, loose, x, v)
    case Val{T_TurnTransitionResult{}, x}: diff_T_TurnTransitionResult(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BindLookup(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BindLookup{}, x}: diff_T_BindLookup(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BindingTarget(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BindingTarget{}, x}: diff_T_BindingTarget(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BranchEntryKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BranchEntryKind{}, x}: diff_T_BranchEntryKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BranchList(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BranchList{}, x}: diff_T_BranchList(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BridgeState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BridgeState{}, x}: diff_T_BridgeState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BridgeStopDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BridgeStopDecision{}, x}: diff_T_BridgeStopDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CallEvent(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallEvent{}, x}: diff_T_CallEvent(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CallState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallState{}, x}: diff_T_CallState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ClaimDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClaimDecision{}, x}: diff_T_ClaimDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CleanupDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CleanupDecision{}, x}: diff_T_CleanupDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ContDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ContDecision{}, x}: diff_T_ContDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_HostReg(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HostReg{}, x}: diff_T_HostReg(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_OwnerLookup(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OwnerLookup{}, x}: diff_T_OwnerLookup(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_PendingMix(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PendingMix{}, x}: diff_T_PendingMix(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_SessPhase(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SessPhase{}, x}: diff_T_SessPhase(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ShutdownAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ShutdownAction{}, x}: diff_T_ShutdownAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ToolResAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolResAction{}, x}: diff_T_ToolResAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_TurnTransitionEvent(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TurnTransitionEvent{}, x}: diff_T_TurnTransitionEvent(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_TurnTransitionResult(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TurnTransitionResult{}, x}: diff_T_TurnTransitionResult(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_BindLookup{}: diff_at_T_BindLookup(ops, loose, u, v)
    case T_BindingTarget{}: diff_at_T_BindingTarget(ops, loose, u, v)
    case T_BranchEntryKind{}: diff_at_T_BranchEntryKind(ops, loose, u, v)
    case T_BranchList{}: diff_at_T_BranchList(ops, loose, u, v)
    case T_BridgeState{}: diff_at_T_BridgeState(ops, loose, u, v)
    case T_BridgeStopDecision{}: diff_at_T_BridgeStopDecision(ops, loose, u, v)
    case T_CallEvent{}: diff_at_T_CallEvent(ops, loose, u, v)
    case T_CallState{}: diff_at_T_CallState(ops, loose, u, v)
    case T_ClaimDecision{}: diff_at_T_ClaimDecision(ops, loose, u, v)
    case T_CleanupDecision{}: diff_at_T_CleanupDecision(ops, loose, u, v)
    case T_ContDecision{}: diff_at_T_ContDecision(ops, loose, u, v)
    case T_HostReg{}: diff_at_T_HostReg(ops, loose, u, v)
    case T_OwnerLookup{}: diff_at_T_OwnerLookup(ops, loose, u, v)
    case T_PendingMix{}: diff_at_T_PendingMix(ops, loose, u, v)
    case T_SessPhase{}: diff_at_T_SessPhase(ops, loose, u, v)
    case T_ShutdownAction{}: diff_at_T_ShutdownAction(ops, loose, u, v)
    case T_ToolResAction{}: diff_at_T_ToolResAction(ops, loose, u, v)
    case T_TurnTransitionEvent{}: diff_at_T_TurnTransitionEvent(ops, loose, u, v)
    case T_TurnTransitionResult{}: diff_at_T_TurnTransitionResult(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_BindNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindLookup{}, K.BindNone{}}
    case _: bad(ops)

def c_BindFound(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindLookup{}, K.BindFound{}}
    case _: bad(ops)

def c_BindDrop(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindingTarget{}, K.BindDrop{}}
    case _: bad(ops)

def c_BindToOwner(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_BindingTarget{}, K.BindToOwner{a0}}
    case _: bad(ops)

def c_BrNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrNone{}}
    case _: bad(ops)

def c_BrBindingValid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrBindingValid{}}
    case _: bad(ops)

def c_BrBindingCorrupt(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrBindingCorrupt{}}
    case _: bad(ops)

def c_BrCompaction(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrCompaction{}}
    case _: bad(ops)

def c_BranchNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchList{}, K.BranchNil{}}
    case _: bad(ops)

def c_BranchCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_BranchEntryKind{}, a0}, Con{Val{T_BranchList{}, a1}, Nil{}}}: Val{T_BranchList{}, K.BranchCons{a0, a1}}
    case _: bad(ops)

def c_MkBridgeState(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{T_BridgeState{}, K.MkBridgeState{a0, a1, a2}}
    case _: bad(ops)

def c_KeepBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BridgeStopDecision{}, K.KeepBridge{}}
    case _: bad(ops)

def c_StopBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BridgeStopDecision{}, K.StopBridge{}}
    case _: bad(ops)

def c_EvClaim(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvClaim{}}
    case _: bad(ops)

def c_EvPark(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvPark{}}
    case _: bad(ops)

def c_EvBeginDetach(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvBeginDetach{}}
    case _: bad(ops)

def c_EvAbort(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvAbort{}}
    case _: bad(ops)

def c_EvFinishDetach(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvFinishDetach{}}
    case _: bad(ops)

def c_EvComplete(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvComplete{}}
    case _: bad(ops)

def c_EvReset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvReset{}}
    case _: bad(ops)

def c_CallQueued(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallQueued{}}
    case _: bad(ops)

def c_CallActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallActive{}}
    case _: bad(ops)

def c_CallParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallParked{}}
    case _: bad(ops)

def c_CallDetaching(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Nil{}}: Val{T_CallState{}, K.CallDetaching{a0}}
    case _: bad(ops)

def c_CallDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallDetached{}}
    case _: bad(ops)

def c_CallAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallAborted{}}
    case _: bad(ops)

def c_ClaimAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClaimDecision{}, K.ClaimAllow{}}
    case _: bad(ops)

def c_ClaimDeny(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClaimDecision{}, K.ClaimDeny{}}
    case _: bad(ops)

def c_RemoveNow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.RemoveNow{}}
    case _: bad(ops)

def c_PreserveLiveOwner(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveLiveOwner{}}
    case _: bad(ops)

def c_PreserveGenMismatch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveGenMismatch{}}
    case _: bad(ops)

def c_PreserveInUse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveInUse{}}
    case _: bad(ops)

def c_ContResume(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContResume{}}
    case _: bad(ops)

def c_ContDeltaIdle(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContDeltaIdle{}}
    case _: bad(ops)

def c_ContFreshSpawn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContFreshSpawn{}}
    case _: bad(ops)

def c_ContBusyError(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContBusyError{}}
    case _: bad(ops)

def c_RegNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostReg{}, K.RegNil{}}
    case _: bad(ops)

def c_RegCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{T_HostReg{}, a2}, Nil{}}}}: Val{T_HostReg{}, K.RegCons{a0, a1, a2}}
    case _: bad(ops)

def c_OwnerNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_OwnerLookup{}, K.OwnerNone{}}
    case _: bad(ops)

def c_OwnerSome(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_OwnerLookup{}, K.OwnerSome{a0}}
    case _: bad(ops)

def c_MixNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixNone{}}
    case _: bad(ops)

def c_MixAllParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixAllParked{}}
    case _: bad(ops)

def c_MixAllDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixAllDetached{}}
    case _: bad(ops)

def c_MixPartial(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixPartial{}}
    case _: bad(ops)

def c_PhaseIdle(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseIdle{}}
    case _: bad(ops)

def c_PhaseStarting(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseStarting{}}
    case _: bad(ops)

def c_PhaseActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseActive{}}
    case _: bad(ops)

def c_PhaseParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseParked{}}
    case _: bad(ops)

def c_PhaseDetaching(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseDetaching{}}
    case _: bad(ops)

def c_PhaseDetachedReady(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseDetachedReady{}}
    case _: bad(ops)

def c_PhaseClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseClosed{}}
    case _: bad(ops)

def c_KeepSession(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ShutdownAction{}, K.KeepSession{}}
    case _: bad(ops)

def c_CloseSession(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ShutdownAction{}, K.CloseSession{}}
    case _: bad(ops)

def c_ResNoOp(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResNoOp{}}
    case _: bad(ops)

def c_ResReplyParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResReplyParked{}}
    case _: bad(ops)

def c_ResDetachFirst(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResDetachFirst{}}
    case _: bad(ops)

def c_ResReplyDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResReplyDetached{}}
    case _: bad(ops)

def c_TurnBeginDispatch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnBeginDispatch{}}
    case _: bad(ops)

def c_TurnResumeParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnResumeParked{}}
    case _: bad(ops)

def c_TurnEndOrCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnEndOrCancel{}}
    case _: bad(ops)

def c_MkTurnTransition(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{T_SessPhase{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{T_TurnTransitionResult{}, K.MkTurnTransition{a0, a1, a2}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_BindNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindLookup{}, K.BindNone{}}
    case _: bad(ops)

def bc_K_BindFound(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindLookup{}, K.BindFound{}}
    case _: bad(ops)

def bc_K_BindDrop(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BindingTarget{}, K.BindDrop{}}
    case _: bad(ops)

def bc_K_BindToOwner(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_BindingTarget{}, K.BindToOwner{a0}}
    case _: bad(ops)

def bc_K_BrNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrNone{}}
    case _: bad(ops)

def bc_K_BrBindingValid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrBindingValid{}}
    case _: bad(ops)

def bc_K_BrBindingCorrupt(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrBindingCorrupt{}}
    case _: bad(ops)

def bc_K_BrCompaction(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchEntryKind{}, K.BrCompaction{}}
    case _: bad(ops)

def bc_K_BranchNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BranchList{}, K.BranchNil{}}
    case _: bad(ops)

def bc_K_BranchCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_BranchEntryKind{}, a0}, Con{Val{T_BranchList{}, a1}, Nil{}}}: Val{T_BranchList{}, K.BranchCons{a0, a1}}
    case _: bad(ops)

def bc_K_MkBridgeState(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{T_BridgeState{}, K.MkBridgeState{a0, a1, a2}}
    case _: bad(ops)

def bc_K_KeepBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BridgeStopDecision{}, K.KeepBridge{}}
    case _: bad(ops)

def bc_K_StopBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BridgeStopDecision{}, K.StopBridge{}}
    case _: bad(ops)

def bc_K_EvClaim(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvClaim{}}
    case _: bad(ops)

def bc_K_EvPark(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvPark{}}
    case _: bad(ops)

def bc_K_EvBeginDetach(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvBeginDetach{}}
    case _: bad(ops)

def bc_K_EvAbort(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvAbort{}}
    case _: bad(ops)

def bc_K_EvFinishDetach(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvFinishDetach{}}
    case _: bad(ops)

def bc_K_EvComplete(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvComplete{}}
    case _: bad(ops)

def bc_K_EvReset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallEvent{}, K.EvReset{}}
    case _: bad(ops)

def bc_K_CallQueued(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallQueued{}}
    case _: bad(ops)

def bc_K_CallActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallActive{}}
    case _: bad(ops)

def bc_K_CallParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallParked{}}
    case _: bad(ops)

def bc_K_CallDetaching(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Nil{}}: Val{T_CallState{}, K.CallDetaching{a0}}
    case _: bad(ops)

def bc_K_CallDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallDetached{}}
    case _: bad(ops)

def bc_K_CallAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallState{}, K.CallAborted{}}
    case _: bad(ops)

def bc_K_ClaimAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClaimDecision{}, K.ClaimAllow{}}
    case _: bad(ops)

def bc_K_ClaimDeny(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClaimDecision{}, K.ClaimDeny{}}
    case _: bad(ops)

def bc_K_RemoveNow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.RemoveNow{}}
    case _: bad(ops)

def bc_K_PreserveLiveOwner(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveLiveOwner{}}
    case _: bad(ops)

def bc_K_PreserveGenMismatch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveGenMismatch{}}
    case _: bad(ops)

def bc_K_PreserveInUse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CleanupDecision{}, K.PreserveInUse{}}
    case _: bad(ops)

def bc_K_ContResume(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContResume{}}
    case _: bad(ops)

def bc_K_ContDeltaIdle(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContDeltaIdle{}}
    case _: bad(ops)

def bc_K_ContFreshSpawn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContFreshSpawn{}}
    case _: bad(ops)

def bc_K_ContBusyError(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ContDecision{}, K.ContBusyError{}}
    case _: bad(ops)

def bc_K_RegNil(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostReg{}, K.RegNil{}}
    case _: bad(ops)

def bc_K_RegCons(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{T_HostReg{}, a2}, Nil{}}}}: Val{T_HostReg{}, K.RegCons{a0, a1, a2}}
    case _: bad(ops)

def bc_K_OwnerNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_OwnerLookup{}, K.OwnerNone{}}
    case _: bad(ops)

def bc_K_OwnerSome(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Num{}, a0}, Nil{}}: Val{T_OwnerLookup{}, K.OwnerSome{a0}}
    case _: bad(ops)

def bc_K_MixNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixNone{}}
    case _: bad(ops)

def bc_K_MixAllParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixAllParked{}}
    case _: bad(ops)

def bc_K_MixAllDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixAllDetached{}}
    case _: bad(ops)

def bc_K_MixPartial(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PendingMix{}, K.MixPartial{}}
    case _: bad(ops)

def bc_K_PhaseIdle(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseIdle{}}
    case _: bad(ops)

def bc_K_PhaseStarting(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseStarting{}}
    case _: bad(ops)

def bc_K_PhaseActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseActive{}}
    case _: bad(ops)

def bc_K_PhaseParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseParked{}}
    case _: bad(ops)

def bc_K_PhaseDetaching(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseDetaching{}}
    case _: bad(ops)

def bc_K_PhaseDetachedReady(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseDetachedReady{}}
    case _: bad(ops)

def bc_K_PhaseClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SessPhase{}, K.PhaseClosed{}}
    case _: bad(ops)

def bc_K_KeepSession(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ShutdownAction{}, K.KeepSession{}}
    case _: bad(ops)

def bc_K_CloseSession(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ShutdownAction{}, K.CloseSession{}}
    case _: bad(ops)

def bc_K_ResNoOp(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResNoOp{}}
    case _: bad(ops)

def bc_K_ResReplyParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResReplyParked{}}
    case _: bad(ops)

def bc_K_ResDetachFirst(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResDetachFirst{}}
    case _: bad(ops)

def bc_K_ResReplyDetached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolResAction{}, K.ResReplyDetached{}}
    case _: bad(ops)

def bc_K_TurnBeginDispatch(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnBeginDispatch{}}
    case _: bad(ops)

def bc_K_TurnResumeParked(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnResumeParked{}}
    case _: bad(ops)

def bc_K_TurnEndOrCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TurnTransitionEvent{}, K.TurnEndOrCancel{}}
    case _: bad(ops)

def bc_K_MkTurnTransition(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{T_SessPhase{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{T_TurnTransitionResult{}, K.MkTurnTransition{a0, a1, a2}}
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

def fn_call_is_detached_visible_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{T_CallState{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_call_is_detached_visible(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_call_is_detached_visible_g(ops, gg, xs)

def fn_can_dispatch_prompt_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{T_SessPhase{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_can_dispatch_prompt(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_can_dispatch_prompt_g(ops, gg, xs)

def fn_decide_bridge_stop_if_idle_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{T_BridgeState{}, a0}, Nil{}}: Val{T_BridgeStopDecision{}, fn(a0)}
    case _ _: bad(ops)

def fn_decide_bridge_stop_if_idle(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_decide_bridge_stop_if_idle_g(ops, gg, xs)

def fn_decide_continuity_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{T_SessPhase{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_ContDecision{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_decide_continuity(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_decide_continuity_g(ops, gg, xs)

def fn_decide_host_binding_target_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{T_HostReg{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_BindingTarget{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_decide_host_binding_target(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _, _}: fn_decide_host_binding_target_g(ops, gg, xs)

def fn_decide_tool_resolution_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn, _, _, _, _, _, _, _} Con{Val{T_PendingMix{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_ToolResAction{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_decide_tool_resolution(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_decide_tool_resolution_g(ops, gg, xs)

def fn_decide_workspace_prune_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_CleanupDecision{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_decide_workspace_prune(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_decide_workspace_prune_g(ops, gg, xs)

def fn_decide_workspace_remove_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, fn, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_CleanupDecision{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_decide_workspace_remove(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_decide_workspace_remove_g(ops, gg, xs)

def fn_host_allows_claim_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, fn, _, _, _, _} Con{Val{T_HostReg{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ClaimDecision{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_host_allows_claim(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_host_allows_claim_g(ops, gg, xs)

def fn_host_session_closes_on_shutdown_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, fn, _, _, _} Con{Val{T_HostReg{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_ShutdownAction{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_host_session_closes_on_shutdown(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_host_session_closes_on_shutdown_g(ops, gg, xs)

def fn_is_delta_decision_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, fn, _, _} Con{Val{T_ContDecision{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_is_delta_decision(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_is_delta_decision_g(ops, gg, xs)

def fn_is_evictable_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, _, fn, _} Con{Val{T_SessPhase{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_is_evictable(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_is_evictable_g(ops, gg, xs)

def fn_is_idle_phase_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, _, _, _, _, _, fn} Con{Val{T_SessPhase{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_is_idle_phase(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg, _}: fn_is_idle_phase_g(ops, gg, xs)

def fn_lookup_session_owner_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{fn, _, _, _, _, _} Con{Val{T_HostReg{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{T_OwnerLookup{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_lookup_session_owner(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_lookup_session_owner_g(ops, gg, xs)

def fn_scan_newest_binding_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, fn, _, _, _, _} Con{Val{T_BranchList{}, a0}, Nil{}}: Val{T_BindLookup{}, fn(a0)}
    case _ _: bad(ops)

def fn_scan_newest_binding(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_scan_newest_binding_g(ops, gg, xs)

def fn_step_call_state_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, fn, _, _, _} Con{Val{T_CallState{}, a0}, Con{Val{T_CallEvent{}, a1}, Nil{}}}: Val{T_CallState{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_step_call_state(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_step_call_state_g(ops, gg, xs)

def fn_step_turn_phase_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, _, fn, _, _} Con{Val{T_SessPhase{}, a0}, Con{Val{T_TurnTransitionEvent{}, a1}, Nil{}}}: Val{T_TurnTransitionResult{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_step_turn_phase(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_step_turn_phase_g(ops, gg, xs)

def fn_turn_transition_active_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, _, _, fn, _} Con{Val{T_TurnTransitionResult{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_turn_transition_active(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_turn_transition_active_g(ops, gg, xs)

def fn_turn_transition_allowed_g(-ops: Ops, gg: OpsG3, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG3{_, _, _, _, _, fn} Con{Val{T_TurnTransitionResult{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_turn_transition_allowed(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, _, gg}: fn_turn_transition_allowed_g(ops, gg, xs)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rop"), c_BindDrop(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ound"), c_BindFound(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_BindNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oOwner"), c_BindToOwner(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_8(ops, xs, r), bad(ops))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indingValid"), c_BrBindingValid(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indingCorrupt"), c_BrBindingCorrupt(ops, xs), bad(ops)))

def name_val_t_n_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "nchNil"), c_BranchNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "nchCons"), c_BranchCons(ops, xs), bad(ops)))

def name_val_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), name_val_t_n_12(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ompaction"), c_BrCompaction(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 97), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_BrNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_13(ops, xs, r), bad(ops))))

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_11(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_4(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_10(ops, xs, r), bad(ops)))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ctive"), c_CallActive(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "borted"), c_CallAborted(ops, xs), bad(ops)))

def name_val_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etaching"), c_CallDetaching(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etached"), c_CallDetached(ops, xs), bad(ops)))

def name_val_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_22(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), name_val_t_n_23(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 81), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arked"), c_CallParked(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 81), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ueued"), c_CallQueued(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_21(ops, xs, c, r)

def name_val_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_20(ops, xs, r), bad(ops))

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_19(ops, xs, c, r)

def name_val_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_18(ops, xs, r), bad(ops))

def name_val_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_17(ops, xs, c, r)

def name_val_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "imAllow"), c_ClaimAllow(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "imDeny"), c_ClaimDeny(ops, xs), bad(ops)))

def name_val_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_26(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "seSession"), c_CloseSession(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_25(ops, xs, c, r)

def name_val_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "usyError"), c_ContBusyError(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eltaIdle"), c_ContDeltaIdle(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "reshSpawn"), c_ContFreshSpawn(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esume"), c_ContResume(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_32(ops, xs, c, r)

def name_val_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_31(ops, xs, r), bad(ops))

def name_val_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_30(ops, xs, c, r)

def name_val_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_29(ops, xs, r), bad(ops))

def name_val_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_28(ops, xs, c, r)

def name_val_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_24(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), name_val_t_n_27(ops, xs, r), bad(ops))))

def name_val_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_15(ops, xs, c, r)

def name_val_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "laim"), c_EvClaim(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "omplete"), c_EvComplete(ops, xs), bad(ops)))

def name_val_t_go_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 66), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bort"), c_EvAbort(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eginDetach"), c_EvBeginDetach(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), name_val_t_n_37(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "inishDetach"), c_EvFinishDetach(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ark"), c_EvPark(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eset"), c_EvReset(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_36(ops, xs, c, r)

def name_val_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), name_val_t_n_35(ops, xs, r), bad(ops))

def name_val_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_34(ops, xs, c, r)

def name_val_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eepBridge"), c_KeepBridge(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eepSession"), c_KeepSession(ops, xs), bad(ops)))

def name_val_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llParked"), c_MixAllParked(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llDetached"), c_MixAllDetached(ops, xs), bad(ops)))

def name_val_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_MixNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "artial"), c_MixPartial(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_44(ops, xs, c, r)

def name_val_t_go_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), name_val_t_n_43(ops, xs, r), bad(ops))

def name_val_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_42(ops, xs, c, r)

def name_val_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "BridgeState"), c_MkBridgeState(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "TurnTransition"), c_MkTurnTransition(ops, xs), bad(ops)))

def name_val_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 107), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_41(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), name_val_t_n_46(ops, xs, r), bad(ops)))

def name_val_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_40(ops, xs, c, r)

def name_val_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "wnerNone"), c_OwnerNone(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "wnerSome"), c_OwnerSome(ops, xs), bad(ops)))

def name_val_t_n_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etaching"), c_PhaseDetaching(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etachedReady"), c_PhaseDetachedReady(ops, xs), bad(ops)))

def name_val_t_go_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ctive"), c_PhaseActive(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "losed"), c_PhaseClosed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), name_val_t_n_58(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dle"), c_PhaseIdle(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arked"), c_PhaseParked(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tarting"), c_PhaseStarting(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_57(ops, xs, c, r)

def name_val_t_go_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_56(ops, xs, r), bad(ops))

def name_val_t_n_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_55(ops, xs, c, r)

def name_val_t_go_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_54(ops, xs, r), bad(ops))

def name_val_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_53(ops, xs, c, r)

def name_val_t_go_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_52(ops, xs, r), bad(ops))

def name_val_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_51(ops, xs, c, r)

def name_val_t_go_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "enMismatch"), c_PreserveGenMismatch(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nUse"), c_PreserveInUse(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iveOwner"), c_PreserveLiveOwner(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_72(ops, xs, c, r)

def name_val_t_go_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_71(ops, xs, r), bad(ops))

def name_val_t_n_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_70(ops, xs, c, r)

def name_val_t_go_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), name_val_t_n_69(ops, xs, r), bad(ops))

def name_val_t_n_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_68(ops, xs, c, r)

def name_val_t_go_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_67(ops, xs, r), bad(ops))

def name_val_t_n_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_66(ops, xs, c, r)

def name_val_t_go_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_65(ops, xs, r), bad(ops))

def name_val_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_64(ops, xs, c, r)

def name_val_t_go_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_63(ops, xs, r), bad(ops))

def name_val_t_n_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_62(ops, xs, c, r)

def name_val_t_go_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_61(ops, xs, r), bad(ops))

def name_val_t_n_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_60(ops, xs, c, r)

def name_val_t_go_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), name_val_t_n_50(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_59(ops, xs, r), bad(ops)))

def name_val_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_49(ops, xs, c, r)

def name_val_t_n_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Nil"), c_RegNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Cons"), c_RegCons(ops, xs), bad(ops)))

def name_val_t_n_80(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eplyParked"), c_ResReplyParked(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eplyDetached"), c_ResReplyDetached(ops, xs), bad(ops)))

def name_val_t_go_79(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "etachFirst"), c_ResDetachFirst(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oOp"), c_ResNoOp(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_80(ops, xs, r), bad(ops))))

def name_val_t_n_78(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_79(ops, xs, c, r)

def name_val_t_go_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), name_val_t_n_77(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oveNow"), c_RemoveNow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_78(ops, xs, r), bad(ops))))

def name_val_t_n_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_76(ops, xs, c, r)

def name_val_t_go_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_75(ops, xs, r), bad(ops))

def name_val_t_n_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_74(ops, xs, c, r)

def name_val_t_go_88(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eginDispatch"), c_TurnBeginDispatch(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ndOrCancel"), c_TurnEndOrCancel(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esumeParked"), c_TurnResumeParked(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_87(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_88(ops, xs, c, r)

def name_val_t_go_86(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_87(ops, xs, r), bad(ops))

def name_val_t_n_85(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_86(ops, xs, c, r)

def name_val_t_go_84(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_85(ops, xs, r), bad(ops))

def name_val_t_n_83(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_84(ops, xs, c, r)

def name_val_t_go_82(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_83(ops, xs, r), bad(ops))

def name_val_t_n_81(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_82(ops, xs, c, r)

def name_val_t_n_89(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "all_is_detached_visible"), fn_call_is_detached_visible(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "an_dispatch_prompt"), fn_can_dispatch_prompt(ops, xs), bad(ops)))

def name_val_t_n_104(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "orkspace_prune"), fn_decide_workspace_prune(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "orkspace_remove"), fn_decide_workspace_remove(ops, xs), bad(ops)))

def name_val_t_go_103(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 104), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 98), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridge_stop_if_idle"), fn_decide_bridge_stop_if_idle(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ontinuity"), fn_decide_continuity(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ost_binding_target"), fn_decide_host_binding_target(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 119), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ool_resolution"), fn_decide_tool_resolution(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 119), name_val_t_n_104(ops, xs, r), bad(ops)))))

def name_val_t_n_102(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_103(ops, xs, c, r)

def name_val_t_go_101(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), name_val_t_n_102(ops, xs, r), bad(ops))

def name_val_t_n_100(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_101(ops, xs, c, r)

def name_val_t_go_99(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_100(ops, xs, r), bad(ops))

def name_val_t_n_98(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_99(ops, xs, c, r)

def name_val_t_go_97(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_98(ops, xs, r), bad(ops))

def name_val_t_n_96(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_97(ops, xs, c, r)

def name_val_t_go_95(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_96(ops, xs, r), bad(ops))

def name_val_t_n_94(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_95(ops, xs, c, r)

def name_val_t_go_93(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_94(ops, xs, r), bad(ops))

def name_val_t_n_92(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_93(ops, xs, c, r)

def name_val_t_go_91(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_92(ops, xs, r), bad(ops))

def name_val_t_n_90(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_91(ops, xs, c, r)

def name_val_t_n_105(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ost_allows_claim"), fn_host_allows_claim(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ost_session_closes_on_shutdown"), fn_host_session_closes_on_shutdown(ops, xs), bad(ops)))

def name_val_t_go_111(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "elta_decision"), fn_is_delta_decision(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "victable"), fn_is_evictable(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dle_phase"), fn_is_idle_phase(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_110(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_111(ops, xs, c, r)

def name_val_t_go_109(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), name_val_t_n_110(ops, xs, r), bad(ops))

def name_val_t_n_108(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_109(ops, xs, c, r)

def name_val_t_go_107(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_108(ops, xs, r), bad(ops))

def name_val_t_n_106(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_107(ops, xs, c, r)

def name_val_t_go_113(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b"), p_leb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "okup_session_owner"), fn_lookup_session_owner(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b"), p_ltb(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_112(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_113(ops, xs, c, r)

def name_val_t_n_114(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_n_117(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ep_call_state"), fn_step_call_state(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ep_turn_phase"), fn_step_turn_phase(ops, xs), bad(ops)))

def name_val_t_go_116(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "an_newest_binding"), fn_scan_newest_binding(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_117(ops, xs, r), bad(ops)))

def name_val_t_n_115(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_116(ops, xs, c, r)

def name_val_t_n_120(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rn_transition_active"), fn_turn_transition_active(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rn_transition_allowed"), fn_turn_transition_allowed(ops, xs), bad(ops)))

def name_val_t_go_119(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ue"), c_true(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_120(ops, xs, r), bad(ops)))

def name_val_t_n_118(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_119(ops, xs, c, r)

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), name_val_t_n_14(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), name_val_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), name_val_t_n_38(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_39(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), name_val_t_n_47(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), name_val_t_n_48(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_73(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "topBridge"), c_StopBridge(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), name_val_t_n_81(ops, xs, r), bad(ops)))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 100), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_89(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_90(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 104), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_false(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), name_val_t_n_105(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_106(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_112(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_114(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_115(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_118(ops, xs, r), bad(ops)))))))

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

def bend_ctr_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rop"), bc_K_BindDrop(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ound"), bc_K_BindFound(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_BindNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oOwner"), bc_K_BindToOwner(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_ctr_t_n_12(ops, xs, r), bad(ops))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indingValid"), bc_K_BrBindingValid(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indingCorrupt"), bc_K_BrBindingCorrupt(ops, xs), bad(ops)))

def bend_ctr_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "nchNil"), bc_K_BranchNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "nchCons"), bc_K_BranchCons(ops, xs), bad(ops)))

def bend_ctr_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_ctr_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ompaction"), bc_K_BrCompaction(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 97), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_BrNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_17(ops, xs, r), bad(ops))))

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_15(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_8(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_14(ops, xs, r), bad(ops)))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ctive"), bc_K_CallActive(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "borted"), bc_K_CallAborted(ops, xs), bad(ops)))

def bend_ctr_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etaching"), bc_K_CallDetaching(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etached"), bc_K_CallDetached(ops, xs), bad(ops)))

def bend_ctr_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_26(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), bend_ctr_t_n_27(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 81), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arked"), bc_K_CallParked(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 81), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ueued"), bc_K_CallQueued(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_25(ops, xs, c, r)

def bend_ctr_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_24(ops, xs, r), bad(ops))

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_23(ops, xs, c, r)

def bend_ctr_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_22(ops, xs, r), bad(ops))

def bend_ctr_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_21(ops, xs, c, r)

def bend_ctr_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "imAllow"), bc_K_ClaimAllow(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "imDeny"), bc_K_ClaimDeny(ops, xs), bad(ops)))

def bend_ctr_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_30(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "seSession"), bc_K_CloseSession(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_29(ops, xs, c, r)

def bend_ctr_t_go_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "usyError"), bc_K_ContBusyError(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eltaIdle"), bc_K_ContDeltaIdle(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "reshSpawn"), bc_K_ContFreshSpawn(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esume"), bc_K_ContResume(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_36(ops, xs, c, r)

def bend_ctr_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_35(ops, xs, r), bad(ops))

def bend_ctr_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_34(ops, xs, c, r)

def bend_ctr_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_ctr_t_n_33(ops, xs, r), bad(ops))

def bend_ctr_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_32(ops, xs, c, r)

def bend_ctr_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_20(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_28(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_ctr_t_n_31(ops, xs, r), bad(ops))))

def bend_ctr_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_19(ops, xs, c, r)

def bend_ctr_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "laim"), bc_K_EvClaim(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "omplete"), bc_K_EvComplete(ops, xs), bad(ops)))

def bend_ctr_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 66), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bort"), bc_K_EvAbort(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eginDetach"), bc_K_EvBeginDetach(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), bend_ctr_t_n_41(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "inishDetach"), bc_K_EvFinishDetach(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ark"), bc_K_EvPark(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eset"), bc_K_EvReset(ops, xs), bad(ops)), bad(ops)))))

def bend_ctr_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_40(ops, xs, c, r)

def bend_ctr_t_go_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), bend_ctr_t_n_39(ops, xs, r), bad(ops))

def bend_ctr_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_38(ops, xs, c, r)

def bend_ctr_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eepBridge"), bc_K_KeepBridge(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eepSession"), bc_K_KeepSession(ops, xs), bad(ops)))

def bend_ctr_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llParked"), bc_K_MixAllParked(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llDetached"), bc_K_MixAllDetached(ops, xs), bad(ops)))

def bend_ctr_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_49(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_MixNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "artial"), bc_K_MixPartial(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_48(ops, xs, c, r)

def bend_ctr_t_go_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), bend_ctr_t_n_47(ops, xs, r), bad(ops))

def bend_ctr_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_46(ops, xs, c, r)

def bend_ctr_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "BridgeState"), bc_K_MkBridgeState(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "TurnTransition"), bc_K_MkTurnTransition(ops, xs), bad(ops)))

def bend_ctr_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 107), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), bend_ctr_t_n_50(ops, xs, r), bad(ops)))

def bend_ctr_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_44(ops, xs, c, r)

def bend_ctr_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "wnerNone"), bc_K_OwnerNone(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "wnerSome"), bc_K_OwnerSome(ops, xs), bad(ops)))

def bend_ctr_t_n_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etaching"), bc_K_PhaseDetaching(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "etachedReady"), bc_K_PhaseDetachedReady(ops, xs), bad(ops)))

def bend_ctr_t_go_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ctive"), bc_K_PhaseActive(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "losed"), bc_K_PhaseClosed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), bend_ctr_t_n_62(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dle"), bc_K_PhaseIdle(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arked"), bc_K_PhaseParked(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tarting"), bc_K_PhaseStarting(ops, xs), bad(ops)), bad(ops)))))

def bend_ctr_t_n_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_61(ops, xs, c, r)

def bend_ctr_t_go_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_60(ops, xs, r), bad(ops))

def bend_ctr_t_n_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_59(ops, xs, c, r)

def bend_ctr_t_go_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_58(ops, xs, r), bad(ops))

def bend_ctr_t_n_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_57(ops, xs, c, r)

def bend_ctr_t_go_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_56(ops, xs, r), bad(ops))

def bend_ctr_t_n_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_55(ops, xs, c, r)

def bend_ctr_t_go_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "enMismatch"), bc_K_PreserveGenMismatch(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nUse"), bc_K_PreserveInUse(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "iveOwner"), bc_K_PreserveLiveOwner(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_76(ops, xs, c, r)

def bend_ctr_t_go_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_75(ops, xs, r), bad(ops))

def bend_ctr_t_n_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_74(ops, xs, c, r)

def bend_ctr_t_go_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), bend_ctr_t_n_73(ops, xs, r), bad(ops))

def bend_ctr_t_n_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_72(ops, xs, c, r)

def bend_ctr_t_go_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_71(ops, xs, r), bad(ops))

def bend_ctr_t_n_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_70(ops, xs, c, r)

def bend_ctr_t_go_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_69(ops, xs, r), bad(ops))

def bend_ctr_t_n_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_68(ops, xs, c, r)

def bend_ctr_t_go_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_67(ops, xs, r), bad(ops))

def bend_ctr_t_n_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_66(ops, xs, c, r)

def bend_ctr_t_go_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_65(ops, xs, r), bad(ops))

def bend_ctr_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_64(ops, xs, c, r)

def bend_ctr_t_go_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), bend_ctr_t_n_54(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_63(ops, xs, r), bad(ops)))

def bend_ctr_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_53(ops, xs, c, r)

def bend_ctr_t_n_81(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Nil"), bc_K_RegNil(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Cons"), bc_K_RegCons(ops, xs), bad(ops)))

def bend_ctr_t_n_84(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eplyParked"), bc_K_ResReplyParked(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eplyDetached"), bc_K_ResReplyDetached(ops, xs), bad(ops)))

def bend_ctr_t_go_83(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "etachFirst"), bc_K_ResDetachFirst(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oOp"), bc_K_ResNoOp(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_84(ops, xs, r), bad(ops))))

def bend_ctr_t_n_82(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_83(ops, xs, c, r)

def bend_ctr_t_go_80(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_ctr_t_n_81(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oveNow"), bc_K_RemoveNow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_82(ops, xs, r), bad(ops))))

def bend_ctr_t_n_79(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_80(ops, xs, c, r)

def bend_ctr_t_go_78(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_79(ops, xs, r), bad(ops))

def bend_ctr_t_n_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_78(ops, xs, c, r)

def bend_ctr_t_go_92(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eginDispatch"), bc_K_TurnBeginDispatch(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ndOrCancel"), bc_K_TurnEndOrCancel(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esumeParked"), bc_K_TurnResumeParked(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_91(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_92(ops, xs, c, r)

def bend_ctr_t_go_90(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_ctr_t_n_91(ops, xs, r), bad(ops))

def bend_ctr_t_n_89(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_90(ops, xs, c, r)

def bend_ctr_t_go_88(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_89(ops, xs, r), bad(ops))

def bend_ctr_t_n_87(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_88(ops, xs, c, r)

def bend_ctr_t_go_86(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), bend_ctr_t_n_87(ops, xs, r), bad(ops))

def bend_ctr_t_n_85(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_86(ops, xs, c, r)

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), bend_ctr_t_n_18(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), bend_ctr_t_n_37(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_ctr_t_n_42(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_43(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), bend_ctr_t_n_51(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), bend_ctr_t_n_52(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_77(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "topBridge"), bc_K_StopBridge(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), bend_ctr_t_n_85(ops, xs, r), bad(ops))))))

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
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "all_is_detached_visible"), fn_call_is_detached_visible(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "an_dispatch_prompt"), fn_can_dispatch_prompt(ops, xs), bad(ops)))

def bend_call_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "orkspace_prune"), fn_decide_workspace_prune(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "orkspace_remove"), fn_decide_workspace_remove(ops, xs), bad(ops)))

def bend_call_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 104), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 98), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridge_stop_if_idle"), fn_decide_bridge_stop_if_idle(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ontinuity"), fn_decide_continuity(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ost_binding_target"), fn_decide_host_binding_target(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 119), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ool_resolution"), fn_decide_tool_resolution(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 119), bend_call_t_n_31(ops, xs, r), bad(ops)))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_call_t_n_27(ops, xs, r), bad(ops))

def bend_call_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_26(ops, xs, c, r)

def bend_call_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_call_t_n_25(ops, xs, r), bad(ops))

def bend_call_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_24(ops, xs, c, r)

def bend_call_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_23(ops, xs, r), bad(ops))

def bend_call_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_22(ops, xs, c, r)

def bend_call_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_21(ops, xs, r), bad(ops))

def bend_call_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_20(ops, xs, c, r)

def bend_call_t_go_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_call_t_n_19(ops, xs, r), bad(ops))

def bend_call_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_18(ops, xs, c, r)

def bend_call_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ost_allows_claim"), fn_host_allows_claim(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ost_session_closes_on_shutdown"), fn_host_session_closes_on_shutdown(ops, xs), bad(ops)))

def bend_call_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ep_call_state"), fn_step_call_state(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ep_turn_phase"), fn_step_turn_phase(ops, xs), bad(ops)))

def bend_call_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "an_newest_binding"), fn_scan_newest_binding(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_35(ops, xs, r), bad(ops)))

def bend_call_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_34(ops, xs, c, r)

def bend_call_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "urn_transition_active"), fn_turn_transition_active(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "urn_transition_allowed"), fn_turn_transition_allowed(ops, xs), bad(ops)))

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 100), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 104), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_call_t_n_17(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), bend_call_t_n_32(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "s_evictable"), fn_is_evictable(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ookup_session_owner"), fn_lookup_session_owner(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_36(ops, xs, r), bad(ops)))))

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

def bend_call_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_geb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_gtb(ops, xs), bad(ops)))

def bend_call_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_ltb(ops, xs), bad(ops)))

def bend_call_t_go_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "q"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_call_t_n_51(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_52(ops, xs, r), bad(ops))))

def bend_call_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_50(ops, xs, c, r)

def bend_call_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_49(ops, xs, r), bad(ops))

def bend_call_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_48(ops, xs, c, r)

def bend_call_t_go_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_47(ops, xs, r), bad(ops))

def bend_call_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_46(ops, xs, c, r)

def bend_call_t_go_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "x"), p_max(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n"), p_min(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "l"), opfn_o_mul(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_54(ops, xs, c, r)

def bend_call_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dd"), opfn_o_add(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_45(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_53(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), opfn_o_sub(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_44(ops, xs, c, r)

def bend_call_t_go_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_43(ops, xs, r), bad(ops))

def bend_call_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_42(ops, xs, c, r)

def bend_call_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_41(ops, xs, r), bad(ops))

def bend_call_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_40(ops, xs, c, r)

def bend_call_t_go_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_39(ops, xs, r), bad(ops))

def bend_call_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_38(ops, xs, c, r)

def bend_call_t_n_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "s_delta_decision"), fn_is_delta_decision(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "s_idle_phase"), fn_is_idle_phase(ops, xs), bad(ops)))

def bend_call_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_37(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_55(ops, xs, r), bad(ops))))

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
def fold_T_BindLookup_go(-R: Type, -a_0: ctor_alg(real_ops(), "BindLookup", R, []), -a_1: ctor_alg(real_ops(), "BindLookup", R, []), x: K.BindLookup) -> Boxed<R>:
  match x:
    case K.BindNone{}: Boxed{a_0}
    case K.BindFound{}: Boxed{a_1}

def fold_T_BindLookup(-R: Type, algs: data_algs(real_ops(), "BindLookup", R, [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}]), x: K.BindLookup) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_BindLookup_go(R, a_0, a_1, x)

def in_T_BindLookup() -> data_algs(real_ops(), "BindLookup", K.BindLookup, [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}]):
  AlgCons{K.BindNone{}, AlgCons{K.BindFound{}, AlgNil{}}}

law in_fold_T_BindLookup:
  for x: K.BindLookup
  {fold_T_BindLookup_go(K.BindLookup, (K.BindNone{}), (K.BindFound{}), x) == Boxed{x} : Boxed<K.BindLookup>}
def in_fold_T_BindLookup(x):
  match x:
    case K.BindNone{}: {==}
    case K.BindFound{}: {==}

law iso_T_BindLookup_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BindLookup", R, [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}])
  ctors_step(real_ops(), "BindLookup", T_BindLookup{}, R, fold_T_BindLookup(R, algs), [CtorDecl{"BindNone", [], "BindLookup"}, CtorDecl{"BindFound", [], "BindLookup"}], algs, in_T_BindLookup())
def iso_T_BindLookup_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_BindLookup:
  data_iso(real_ops(), spec_datas(), ty_name(T_BindLookup{}), T_BindLookup{}, fold_T_BindLookup, in_T_BindLookup())
def data_iso_T_BindLookup():
  Tuple{iso_T_BindLookup_step, in_fold_T_BindLookup}

def fold_T_BindingTarget_go(-R: Type, -a_0: ctor_alg(real_ops(), "BindingTarget", R, []), -a_1: ctor_alg(real_ops(), "BindingTarget", R, ["ℕ"]), x: K.BindingTarget) -> Boxed<R>:
  match x:
    case K.BindDrop{}: Boxed{a_0}
    case K.BindToOwner{x0}: Boxed{a_1(x0)}

def fold_T_BindingTarget(-R: Type, algs: data_algs(real_ops(), "BindingTarget", R, [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}]), x: K.BindingTarget) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_BindingTarget_go(R, a_0, a_1, x)

def in_T_BindingTarget() -> data_algs(real_ops(), "BindingTarget", K.BindingTarget, [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}]):
  AlgCons{K.BindDrop{}, AlgCons{x0 => K.BindToOwner{x0}, AlgNil{}}}

law in_fold_T_BindingTarget:
  for x: K.BindingTarget
  {fold_T_BindingTarget_go(K.BindingTarget, (K.BindDrop{}), (x0 => K.BindToOwner{x0}), x) == Boxed{x} : Boxed<K.BindingTarget>}
def in_fold_T_BindingTarget(x):
  match x:
    case K.BindDrop{}: {==}
    case K.BindToOwner{x0}: {==}

law iso_T_BindingTarget_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BindingTarget", R, [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}])
  ctors_step(real_ops(), "BindingTarget", T_BindingTarget{}, R, fold_T_BindingTarget(R, algs), [CtorDecl{"BindDrop", [], "BindingTarget"}, CtorDecl{"BindToOwner", ["ℕ"], "BindingTarget"}], algs, in_T_BindingTarget())
def iso_T_BindingTarget_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => {==}, Unit{}}}

law data_iso_T_BindingTarget:
  data_iso(real_ops(), spec_datas(), ty_name(T_BindingTarget{}), T_BindingTarget{}, fold_T_BindingTarget, in_T_BindingTarget())
def data_iso_T_BindingTarget():
  Tuple{iso_T_BindingTarget_step, in_fold_T_BindingTarget}

def fold_T_BranchEntryKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "BranchEntryKind", R, []), -a_1: ctor_alg(real_ops(), "BranchEntryKind", R, []), -a_2: ctor_alg(real_ops(), "BranchEntryKind", R, []), -a_3: ctor_alg(real_ops(), "BranchEntryKind", R, []), x: K.BranchEntryKind) -> Boxed<R>:
  match x:
    case K.BrNone{}: Boxed{a_0}
    case K.BrBindingValid{}: Boxed{a_1}
    case K.BrBindingCorrupt{}: Boxed{a_2}
    case K.BrCompaction{}: Boxed{a_3}

def fold_T_BranchEntryKind(-R: Type, algs: data_algs(real_ops(), "BranchEntryKind", R, [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}]), x: K.BranchEntryKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_BranchEntryKind_go(R, a_0, a_1, a_2, a_3, x)

def in_T_BranchEntryKind() -> data_algs(real_ops(), "BranchEntryKind", K.BranchEntryKind, [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}]):
  AlgCons{K.BrNone{}, AlgCons{K.BrBindingValid{}, AlgCons{K.BrBindingCorrupt{}, AlgCons{K.BrCompaction{}, AlgNil{}}}}}

law in_fold_T_BranchEntryKind:
  for x: K.BranchEntryKind
  {fold_T_BranchEntryKind_go(K.BranchEntryKind, (K.BrNone{}), (K.BrBindingValid{}), (K.BrBindingCorrupt{}), (K.BrCompaction{}), x) == Boxed{x} : Boxed<K.BranchEntryKind>}
def in_fold_T_BranchEntryKind(x):
  match x:
    case K.BrNone{}: {==}
    case K.BrBindingValid{}: {==}
    case K.BrBindingCorrupt{}: {==}
    case K.BrCompaction{}: {==}

law iso_T_BranchEntryKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BranchEntryKind", R, [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}])
  ctors_step(real_ops(), "BranchEntryKind", T_BranchEntryKind{}, R, fold_T_BranchEntryKind(R, algs), [CtorDecl{"BrNone", [], "BranchEntryKind"}, CtorDecl{"BrBindingValid", [], "BranchEntryKind"}, CtorDecl{"BrBindingCorrupt", [], "BranchEntryKind"}, CtorDecl{"BrCompaction", [], "BranchEntryKind"}], algs, in_T_BranchEntryKind())
def iso_T_BranchEntryKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_BranchEntryKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_BranchEntryKind{}), T_BranchEntryKind{}, fold_T_BranchEntryKind, in_T_BranchEntryKind())
def data_iso_T_BranchEntryKind():
  Tuple{iso_T_BranchEntryKind_step, in_fold_T_BranchEntryKind}

def fold_T_BranchList_go(-R: Type, -a_0: ctor_alg(real_ops(), "BranchList", R, []), -a_1: ctor_alg(real_ops(), "BranchList", R, ["BranchEntryKind", "BranchList"]), x: K.BranchList) -> Boxed<R>:
  match x:
    case K.BranchNil{}: Boxed{a_0}
    case K.BranchCons{x0, x1}: ap_box(R, R, Boxed{r1 => a_1(x0, r1)}, fold_T_BranchList_go(R, a_0, a_1, x1))

def fold_T_BranchList(-R: Type, algs: data_algs(real_ops(), "BranchList", R, [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}]), x: K.BranchList) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_BranchList_go(R, a_0, a_1, x)

def in_T_BranchList() -> data_algs(real_ops(), "BranchList", K.BranchList, [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}]):
  AlgCons{K.BranchNil{}, AlgCons{x0 => x1 => K.BranchCons{x0, x1}, AlgNil{}}}

law in_fold_T_BranchList:
  for x: K.BranchList
  {fold_T_BranchList_go(K.BranchList, (K.BranchNil{}), (x0 => x1 => K.BranchCons{x0, x1}), x) == Boxed{x} : Boxed<K.BranchList>}
def in_fold_T_BranchList(x):
  match x:
    case K.BranchNil{}: {==}
    case K.BranchCons{x0, x1}:
      %Equal.sym(Boxed<K.BranchList>, fold_T_BranchList_go(K.BranchList, (K.BranchNil{}), (x0 => x1 => K.BranchCons{x0, x1}), x1), Boxed{x1}, in_fold_T_BranchList(x1)) : {ap_box(K.BranchList, K.BranchList, Boxed{r1 => K.BranchCons{x0, r1}}, _) == Boxed{K.BranchCons{x0, x1}} : Boxed<K.BranchList>}
      {==}

law iso_T_BranchList_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BranchList", R, [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}])
  ctors_step(real_ops(), "BranchList", T_BranchList{}, R, fold_T_BranchList(R, algs), [CtorDecl{"BranchNil", [], "BranchList"}, CtorDecl{"BranchCons", ["BranchEntryKind", "BranchList"], "BranchList"}], algs, in_T_BranchList())
def iso_T_BranchList_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => x1 => box_case(R, b0 => bind_box(R, b0, r1 => {ap_box(R, R, Boxed{u1 => a_1(x0, u1)}, b0) == Boxed{a_1(x0, r1)} : Boxed<R>}), r1 => {==}, fold_T_BranchList_go(R, a_0, a_1, x1)), Unit{}}}

law data_iso_T_BranchList:
  data_iso(real_ops(), spec_datas(), ty_name(T_BranchList{}), T_BranchList{}, fold_T_BranchList, in_T_BranchList())
def data_iso_T_BranchList():
  Tuple{iso_T_BranchList_step, in_fold_T_BranchList}

def fold_T_BridgeState_go(-R: Type, -a_0: ctor_alg(real_ops(), "BridgeState", R, ["Bool", "ℕ", "Bool"]), x: K.BridgeState) -> Boxed<R>:
  match x:
    case K.MkBridgeState{x0, x1, x2}: Boxed{a_0(x0, x1, x2)}

def fold_T_BridgeState(-R: Type, algs: data_algs(real_ops(), "BridgeState", R, [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}]), x: K.BridgeState) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_BridgeState_go(R, a_0, x)

def in_T_BridgeState() -> data_algs(real_ops(), "BridgeState", K.BridgeState, [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}]):
  AlgCons{x0 => x1 => x2 => K.MkBridgeState{x0, x1, x2}, AlgNil{}}

law in_fold_T_BridgeState:
  for x: K.BridgeState
  {fold_T_BridgeState_go(K.BridgeState, (x0 => x1 => x2 => K.MkBridgeState{x0, x1, x2}), x) == Boxed{x} : Boxed<K.BridgeState>}
def in_fold_T_BridgeState(x):
  match x:
    case K.MkBridgeState{x0, x1, x2}: {==}

law iso_T_BridgeState_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BridgeState", R, [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}])
  ctors_step(real_ops(), "BridgeState", T_BridgeState{}, R, fold_T_BridgeState(R, algs), [CtorDecl{"MkBridgeState", ["Bool", "ℕ", "Bool"], "BridgeState"}], algs, in_T_BridgeState())
def iso_T_BridgeState_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => {==}, Unit{}}

law data_iso_T_BridgeState:
  data_iso(real_ops(), spec_datas(), ty_name(T_BridgeState{}), T_BridgeState{}, fold_T_BridgeState, in_T_BridgeState())
def data_iso_T_BridgeState():
  Tuple{iso_T_BridgeState_step, in_fold_T_BridgeState}

def fold_T_BridgeStopDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "BridgeStopDecision", R, []), -a_1: ctor_alg(real_ops(), "BridgeStopDecision", R, []), x: K.BridgeStopDecision) -> Boxed<R>:
  match x:
    case K.KeepBridge{}: Boxed{a_0}
    case K.StopBridge{}: Boxed{a_1}

def fold_T_BridgeStopDecision(-R: Type, algs: data_algs(real_ops(), "BridgeStopDecision", R, [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}]), x: K.BridgeStopDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_BridgeStopDecision_go(R, a_0, a_1, x)

def in_T_BridgeStopDecision() -> data_algs(real_ops(), "BridgeStopDecision", K.BridgeStopDecision, [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}]):
  AlgCons{K.KeepBridge{}, AlgCons{K.StopBridge{}, AlgNil{}}}

law in_fold_T_BridgeStopDecision:
  for x: K.BridgeStopDecision
  {fold_T_BridgeStopDecision_go(K.BridgeStopDecision, (K.KeepBridge{}), (K.StopBridge{}), x) == Boxed{x} : Boxed<K.BridgeStopDecision>}
def in_fold_T_BridgeStopDecision(x):
  match x:
    case K.KeepBridge{}: {==}
    case K.StopBridge{}: {==}

law iso_T_BridgeStopDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BridgeStopDecision", R, [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}])
  ctors_step(real_ops(), "BridgeStopDecision", T_BridgeStopDecision{}, R, fold_T_BridgeStopDecision(R, algs), [CtorDecl{"KeepBridge", [], "BridgeStopDecision"}, CtorDecl{"StopBridge", [], "BridgeStopDecision"}], algs, in_T_BridgeStopDecision())
def iso_T_BridgeStopDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_BridgeStopDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_BridgeStopDecision{}), T_BridgeStopDecision{}, fold_T_BridgeStopDecision, in_T_BridgeStopDecision())
def data_iso_T_BridgeStopDecision():
  Tuple{iso_T_BridgeStopDecision_step, in_fold_T_BridgeStopDecision}

def fold_T_CallEvent_go(-R: Type, -a_0: ctor_alg(real_ops(), "CallEvent", R, []), -a_1: ctor_alg(real_ops(), "CallEvent", R, []), -a_2: ctor_alg(real_ops(), "CallEvent", R, []), -a_3: ctor_alg(real_ops(), "CallEvent", R, []), -a_4: ctor_alg(real_ops(), "CallEvent", R, []), -a_5: ctor_alg(real_ops(), "CallEvent", R, []), -a_6: ctor_alg(real_ops(), "CallEvent", R, []), x: K.CallEvent) -> Boxed<R>:
  match x:
    case K.EvClaim{}: Boxed{a_0}
    case K.EvPark{}: Boxed{a_1}
    case K.EvBeginDetach{}: Boxed{a_2}
    case K.EvAbort{}: Boxed{a_3}
    case K.EvFinishDetach{}: Boxed{a_4}
    case K.EvComplete{}: Boxed{a_5}
    case K.EvReset{}: Boxed{a_6}

def fold_T_CallEvent(-R: Type, algs: data_algs(real_ops(), "CallEvent", R, [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}]), x: K.CallEvent) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgNil{}}}}}}}}: fold_T_CallEvent_go(R, a_0, a_1, a_2, a_3, a_4, a_5, a_6, x)

def in_T_CallEvent() -> data_algs(real_ops(), "CallEvent", K.CallEvent, [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}]):
  AlgCons{K.EvClaim{}, AlgCons{K.EvPark{}, AlgCons{K.EvBeginDetach{}, AlgCons{K.EvAbort{}, AlgCons{K.EvFinishDetach{}, AlgCons{K.EvComplete{}, AlgCons{K.EvReset{}, AlgNil{}}}}}}}}

law in_fold_T_CallEvent:
  for x: K.CallEvent
  {fold_T_CallEvent_go(K.CallEvent, (K.EvClaim{}), (K.EvPark{}), (K.EvBeginDetach{}), (K.EvAbort{}), (K.EvFinishDetach{}), (K.EvComplete{}), (K.EvReset{}), x) == Boxed{x} : Boxed<K.CallEvent>}
def in_fold_T_CallEvent(x):
  match x:
    case K.EvClaim{}: {==}
    case K.EvPark{}: {==}
    case K.EvBeginDetach{}: {==}
    case K.EvAbort{}: {==}
    case K.EvFinishDetach{}: {==}
    case K.EvComplete{}: {==}
    case K.EvReset{}: {==}

law iso_T_CallEvent_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CallEvent", R, [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}])
  ctors_step(real_ops(), "CallEvent", T_CallEvent{}, R, fold_T_CallEvent(R, algs), [CtorDecl{"EvClaim", [], "CallEvent"}, CtorDecl{"EvPark", [], "CallEvent"}, CtorDecl{"EvBeginDetach", [], "CallEvent"}, CtorDecl{"EvAbort", [], "CallEvent"}, CtorDecl{"EvFinishDetach", [], "CallEvent"}, CtorDecl{"EvComplete", [], "CallEvent"}, CtorDecl{"EvReset", [], "CallEvent"}], algs, in_T_CallEvent())
def iso_T_CallEvent_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgNil{}}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}

law data_iso_T_CallEvent:
  data_iso(real_ops(), spec_datas(), ty_name(T_CallEvent{}), T_CallEvent{}, fold_T_CallEvent, in_T_CallEvent())
def data_iso_T_CallEvent():
  Tuple{iso_T_CallEvent_step, in_fold_T_CallEvent}

def fold_T_CallState_go(-R: Type, -a_0: ctor_alg(real_ops(), "CallState", R, []), -a_1: ctor_alg(real_ops(), "CallState", R, []), -a_2: ctor_alg(real_ops(), "CallState", R, []), -a_3: ctor_alg(real_ops(), "CallState", R, ["Bool"]), -a_4: ctor_alg(real_ops(), "CallState", R, []), -a_5: ctor_alg(real_ops(), "CallState", R, []), x: K.CallState) -> Boxed<R>:
  match x:
    case K.CallQueued{}: Boxed{a_0}
    case K.CallActive{}: Boxed{a_1}
    case K.CallParked{}: Boxed{a_2}
    case K.CallDetaching{x0}: Boxed{a_3(x0)}
    case K.CallDetached{}: Boxed{a_4}
    case K.CallAborted{}: Boxed{a_5}

def fold_T_CallState(-R: Type, algs: data_algs(real_ops(), "CallState", R, [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}]), x: K.CallState) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}: fold_T_CallState_go(R, a_0, a_1, a_2, a_3, a_4, a_5, x)

def in_T_CallState() -> data_algs(real_ops(), "CallState", K.CallState, [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}]):
  AlgCons{K.CallQueued{}, AlgCons{K.CallActive{}, AlgCons{K.CallParked{}, AlgCons{x0 => K.CallDetaching{x0}, AlgCons{K.CallDetached{}, AlgCons{K.CallAborted{}, AlgNil{}}}}}}}

law in_fold_T_CallState:
  for x: K.CallState
  {fold_T_CallState_go(K.CallState, (K.CallQueued{}), (K.CallActive{}), (K.CallParked{}), (x0 => K.CallDetaching{x0}), (K.CallDetached{}), (K.CallAborted{}), x) == Boxed{x} : Boxed<K.CallState>}
def in_fold_T_CallState(x):
  match x:
    case K.CallQueued{}: {==}
    case K.CallActive{}: {==}
    case K.CallParked{}: {==}
    case K.CallDetaching{x0}: {==}
    case K.CallDetached{}: {==}
    case K.CallAborted{}: {==}

law iso_T_CallState_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CallState", R, [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}])
  ctors_step(real_ops(), "CallState", T_CallState{}, R, fold_T_CallState(R, algs), [CtorDecl{"CallQueued", [], "CallState"}, CtorDecl{"CallActive", [], "CallState"}, CtorDecl{"CallParked", [], "CallState"}, CtorDecl{"CallDetaching", ["Bool"], "CallState"}, CtorDecl{"CallDetached", [], "CallState"}, CtorDecl{"CallAborted", [], "CallState"}], algs, in_T_CallState())
def iso_T_CallState_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{x0 => {==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}

law data_iso_T_CallState:
  data_iso(real_ops(), spec_datas(), ty_name(T_CallState{}), T_CallState{}, fold_T_CallState, in_T_CallState())
def data_iso_T_CallState():
  Tuple{iso_T_CallState_step, in_fold_T_CallState}

def fold_T_ClaimDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "ClaimDecision", R, []), -a_1: ctor_alg(real_ops(), "ClaimDecision", R, []), x: K.ClaimDecision) -> Boxed<R>:
  match x:
    case K.ClaimAllow{}: Boxed{a_0}
    case K.ClaimDeny{}: Boxed{a_1}

def fold_T_ClaimDecision(-R: Type, algs: data_algs(real_ops(), "ClaimDecision", R, [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}]), x: K.ClaimDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_ClaimDecision_go(R, a_0, a_1, x)

def in_T_ClaimDecision() -> data_algs(real_ops(), "ClaimDecision", K.ClaimDecision, [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}]):
  AlgCons{K.ClaimAllow{}, AlgCons{K.ClaimDeny{}, AlgNil{}}}

law in_fold_T_ClaimDecision:
  for x: K.ClaimDecision
  {fold_T_ClaimDecision_go(K.ClaimDecision, (K.ClaimAllow{}), (K.ClaimDeny{}), x) == Boxed{x} : Boxed<K.ClaimDecision>}
def in_fold_T_ClaimDecision(x):
  match x:
    case K.ClaimAllow{}: {==}
    case K.ClaimDeny{}: {==}

law iso_T_ClaimDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ClaimDecision", R, [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}])
  ctors_step(real_ops(), "ClaimDecision", T_ClaimDecision{}, R, fold_T_ClaimDecision(R, algs), [CtorDecl{"ClaimAllow", [], "ClaimDecision"}, CtorDecl{"ClaimDeny", [], "ClaimDecision"}], algs, in_T_ClaimDecision())
def iso_T_ClaimDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_ClaimDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_ClaimDecision{}), T_ClaimDecision{}, fold_T_ClaimDecision, in_T_ClaimDecision())
def data_iso_T_ClaimDecision():
  Tuple{iso_T_ClaimDecision_step, in_fold_T_ClaimDecision}

def fold_T_CleanupDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "CleanupDecision", R, []), -a_1: ctor_alg(real_ops(), "CleanupDecision", R, []), -a_2: ctor_alg(real_ops(), "CleanupDecision", R, []), -a_3: ctor_alg(real_ops(), "CleanupDecision", R, []), x: K.CleanupDecision) -> Boxed<R>:
  match x:
    case K.RemoveNow{}: Boxed{a_0}
    case K.PreserveLiveOwner{}: Boxed{a_1}
    case K.PreserveGenMismatch{}: Boxed{a_2}
    case K.PreserveInUse{}: Boxed{a_3}

def fold_T_CleanupDecision(-R: Type, algs: data_algs(real_ops(), "CleanupDecision", R, [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}]), x: K.CleanupDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_CleanupDecision_go(R, a_0, a_1, a_2, a_3, x)

def in_T_CleanupDecision() -> data_algs(real_ops(), "CleanupDecision", K.CleanupDecision, [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}]):
  AlgCons{K.RemoveNow{}, AlgCons{K.PreserveLiveOwner{}, AlgCons{K.PreserveGenMismatch{}, AlgCons{K.PreserveInUse{}, AlgNil{}}}}}

law in_fold_T_CleanupDecision:
  for x: K.CleanupDecision
  {fold_T_CleanupDecision_go(K.CleanupDecision, (K.RemoveNow{}), (K.PreserveLiveOwner{}), (K.PreserveGenMismatch{}), (K.PreserveInUse{}), x) == Boxed{x} : Boxed<K.CleanupDecision>}
def in_fold_T_CleanupDecision(x):
  match x:
    case K.RemoveNow{}: {==}
    case K.PreserveLiveOwner{}: {==}
    case K.PreserveGenMismatch{}: {==}
    case K.PreserveInUse{}: {==}

law iso_T_CleanupDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CleanupDecision", R, [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}])
  ctors_step(real_ops(), "CleanupDecision", T_CleanupDecision{}, R, fold_T_CleanupDecision(R, algs), [CtorDecl{"RemoveNow", [], "CleanupDecision"}, CtorDecl{"PreserveLiveOwner", [], "CleanupDecision"}, CtorDecl{"PreserveGenMismatch", [], "CleanupDecision"}, CtorDecl{"PreserveInUse", [], "CleanupDecision"}], algs, in_T_CleanupDecision())
def iso_T_CleanupDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_CleanupDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_CleanupDecision{}), T_CleanupDecision{}, fold_T_CleanupDecision, in_T_CleanupDecision())
def data_iso_T_CleanupDecision():
  Tuple{iso_T_CleanupDecision_step, in_fold_T_CleanupDecision}

def fold_T_ContDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "ContDecision", R, []), -a_1: ctor_alg(real_ops(), "ContDecision", R, []), -a_2: ctor_alg(real_ops(), "ContDecision", R, []), -a_3: ctor_alg(real_ops(), "ContDecision", R, []), x: K.ContDecision) -> Boxed<R>:
  match x:
    case K.ContResume{}: Boxed{a_0}
    case K.ContDeltaIdle{}: Boxed{a_1}
    case K.ContFreshSpawn{}: Boxed{a_2}
    case K.ContBusyError{}: Boxed{a_3}

def fold_T_ContDecision(-R: Type, algs: data_algs(real_ops(), "ContDecision", R, [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}]), x: K.ContDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ContDecision_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ContDecision() -> data_algs(real_ops(), "ContDecision", K.ContDecision, [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}]):
  AlgCons{K.ContResume{}, AlgCons{K.ContDeltaIdle{}, AlgCons{K.ContFreshSpawn{}, AlgCons{K.ContBusyError{}, AlgNil{}}}}}

law in_fold_T_ContDecision:
  for x: K.ContDecision
  {fold_T_ContDecision_go(K.ContDecision, (K.ContResume{}), (K.ContDeltaIdle{}), (K.ContFreshSpawn{}), (K.ContBusyError{}), x) == Boxed{x} : Boxed<K.ContDecision>}
def in_fold_T_ContDecision(x):
  match x:
    case K.ContResume{}: {==}
    case K.ContDeltaIdle{}: {==}
    case K.ContFreshSpawn{}: {==}
    case K.ContBusyError{}: {==}

law iso_T_ContDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ContDecision", R, [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}])
  ctors_step(real_ops(), "ContDecision", T_ContDecision{}, R, fold_T_ContDecision(R, algs), [CtorDecl{"ContResume", [], "ContDecision"}, CtorDecl{"ContDeltaIdle", [], "ContDecision"}, CtorDecl{"ContFreshSpawn", [], "ContDecision"}, CtorDecl{"ContBusyError", [], "ContDecision"}], algs, in_T_ContDecision())
def iso_T_ContDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_ContDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_ContDecision{}), T_ContDecision{}, fold_T_ContDecision, in_T_ContDecision())
def data_iso_T_ContDecision():
  Tuple{iso_T_ContDecision_step, in_fold_T_ContDecision}

def fold_T_HostReg_go(-R: Type, -a_0: ctor_alg(real_ops(), "HostReg", R, []), -a_1: ctor_alg(real_ops(), "HostReg", R, ["ℕ", "ℕ", "HostReg"]), x: K.HostReg) -> Boxed<R>:
  match x:
    case K.RegNil{}: Boxed{a_0}
    case K.RegCons{x0, x1, x2}: ap_box(R, R, Boxed{r2 => a_1(x0, x1, r2)}, fold_T_HostReg_go(R, a_0, a_1, x2))

def fold_T_HostReg(-R: Type, algs: data_algs(real_ops(), "HostReg", R, [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}]), x: K.HostReg) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_HostReg_go(R, a_0, a_1, x)

def in_T_HostReg() -> data_algs(real_ops(), "HostReg", K.HostReg, [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}]):
  AlgCons{K.RegNil{}, AlgCons{x0 => x1 => x2 => K.RegCons{x0, x1, x2}, AlgNil{}}}

law in_fold_T_HostReg:
  for x: K.HostReg
  {fold_T_HostReg_go(K.HostReg, (K.RegNil{}), (x0 => x1 => x2 => K.RegCons{x0, x1, x2}), x) == Boxed{x} : Boxed<K.HostReg>}
def in_fold_T_HostReg(x):
  match x:
    case K.RegNil{}: {==}
    case K.RegCons{x0, x1, x2}:
      %Equal.sym(Boxed<K.HostReg>, fold_T_HostReg_go(K.HostReg, (K.RegNil{}), (x0 => x1 => x2 => K.RegCons{x0, x1, x2}), x2), Boxed{x2}, in_fold_T_HostReg(x2)) : {ap_box(K.HostReg, K.HostReg, Boxed{r2 => K.RegCons{x0, x1, r2}}, _) == Boxed{K.RegCons{x0, x1, x2}} : Boxed<K.HostReg>}
      {==}

law iso_T_HostReg_step:
  for -R: Type
  for algs: data_algs(real_ops(), "HostReg", R, [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}])
  ctors_step(real_ops(), "HostReg", T_HostReg{}, R, fold_T_HostReg(R, algs), [CtorDecl{"RegNil", [], "HostReg"}, CtorDecl{"RegCons", ["ℕ", "ℕ", "HostReg"], "HostReg"}], algs, in_T_HostReg())
def iso_T_HostReg_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => x1 => x2 => box_case(R, b0 => bind_box(R, b0, r2 => {ap_box(R, R, Boxed{u2 => a_1(x0, x1, u2)}, b0) == Boxed{a_1(x0, x1, r2)} : Boxed<R>}), r2 => {==}, fold_T_HostReg_go(R, a_0, a_1, x2)), Unit{}}}

law data_iso_T_HostReg:
  data_iso(real_ops(), spec_datas(), ty_name(T_HostReg{}), T_HostReg{}, fold_T_HostReg, in_T_HostReg())
def data_iso_T_HostReg():
  Tuple{iso_T_HostReg_step, in_fold_T_HostReg}

def fold_T_OwnerLookup_go(-R: Type, -a_0: ctor_alg(real_ops(), "OwnerLookup", R, []), -a_1: ctor_alg(real_ops(), "OwnerLookup", R, ["ℕ"]), x: K.OwnerLookup) -> Boxed<R>:
  match x:
    case K.OwnerNone{}: Boxed{a_0}
    case K.OwnerSome{x0}: Boxed{a_1(x0)}

def fold_T_OwnerLookup(-R: Type, algs: data_algs(real_ops(), "OwnerLookup", R, [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}]), x: K.OwnerLookup) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_OwnerLookup_go(R, a_0, a_1, x)

def in_T_OwnerLookup() -> data_algs(real_ops(), "OwnerLookup", K.OwnerLookup, [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}]):
  AlgCons{K.OwnerNone{}, AlgCons{x0 => K.OwnerSome{x0}, AlgNil{}}}

law in_fold_T_OwnerLookup:
  for x: K.OwnerLookup
  {fold_T_OwnerLookup_go(K.OwnerLookup, (K.OwnerNone{}), (x0 => K.OwnerSome{x0}), x) == Boxed{x} : Boxed<K.OwnerLookup>}
def in_fold_T_OwnerLookup(x):
  match x:
    case K.OwnerNone{}: {==}
    case K.OwnerSome{x0}: {==}

law iso_T_OwnerLookup_step:
  for -R: Type
  for algs: data_algs(real_ops(), "OwnerLookup", R, [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}])
  ctors_step(real_ops(), "OwnerLookup", T_OwnerLookup{}, R, fold_T_OwnerLookup(R, algs), [CtorDecl{"OwnerNone", [], "OwnerLookup"}, CtorDecl{"OwnerSome", ["ℕ"], "OwnerLookup"}], algs, in_T_OwnerLookup())
def iso_T_OwnerLookup_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{x0 => {==}, Unit{}}}

law data_iso_T_OwnerLookup:
  data_iso(real_ops(), spec_datas(), ty_name(T_OwnerLookup{}), T_OwnerLookup{}, fold_T_OwnerLookup, in_T_OwnerLookup())
def data_iso_T_OwnerLookup():
  Tuple{iso_T_OwnerLookup_step, in_fold_T_OwnerLookup}

def fold_T_PendingMix_go(-R: Type, -a_0: ctor_alg(real_ops(), "PendingMix", R, []), -a_1: ctor_alg(real_ops(), "PendingMix", R, []), -a_2: ctor_alg(real_ops(), "PendingMix", R, []), -a_3: ctor_alg(real_ops(), "PendingMix", R, []), x: K.PendingMix) -> Boxed<R>:
  match x:
    case K.MixNone{}: Boxed{a_0}
    case K.MixAllParked{}: Boxed{a_1}
    case K.MixAllDetached{}: Boxed{a_2}
    case K.MixPartial{}: Boxed{a_3}

def fold_T_PendingMix(-R: Type, algs: data_algs(real_ops(), "PendingMix", R, [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}]), x: K.PendingMix) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_PendingMix_go(R, a_0, a_1, a_2, a_3, x)

def in_T_PendingMix() -> data_algs(real_ops(), "PendingMix", K.PendingMix, [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}]):
  AlgCons{K.MixNone{}, AlgCons{K.MixAllParked{}, AlgCons{K.MixAllDetached{}, AlgCons{K.MixPartial{}, AlgNil{}}}}}

law in_fold_T_PendingMix:
  for x: K.PendingMix
  {fold_T_PendingMix_go(K.PendingMix, (K.MixNone{}), (K.MixAllParked{}), (K.MixAllDetached{}), (K.MixPartial{}), x) == Boxed{x} : Boxed<K.PendingMix>}
def in_fold_T_PendingMix(x):
  match x:
    case K.MixNone{}: {==}
    case K.MixAllParked{}: {==}
    case K.MixAllDetached{}: {==}
    case K.MixPartial{}: {==}

law iso_T_PendingMix_step:
  for -R: Type
  for algs: data_algs(real_ops(), "PendingMix", R, [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}])
  ctors_step(real_ops(), "PendingMix", T_PendingMix{}, R, fold_T_PendingMix(R, algs), [CtorDecl{"MixNone", [], "PendingMix"}, CtorDecl{"MixAllParked", [], "PendingMix"}, CtorDecl{"MixAllDetached", [], "PendingMix"}, CtorDecl{"MixPartial", [], "PendingMix"}], algs, in_T_PendingMix())
def iso_T_PendingMix_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_PendingMix:
  data_iso(real_ops(), spec_datas(), ty_name(T_PendingMix{}), T_PendingMix{}, fold_T_PendingMix, in_T_PendingMix())
def data_iso_T_PendingMix():
  Tuple{iso_T_PendingMix_step, in_fold_T_PendingMix}

def fold_T_SessPhase_go(-R: Type, -a_0: ctor_alg(real_ops(), "SessPhase", R, []), -a_1: ctor_alg(real_ops(), "SessPhase", R, []), -a_2: ctor_alg(real_ops(), "SessPhase", R, []), -a_3: ctor_alg(real_ops(), "SessPhase", R, []), -a_4: ctor_alg(real_ops(), "SessPhase", R, []), -a_5: ctor_alg(real_ops(), "SessPhase", R, []), -a_6: ctor_alg(real_ops(), "SessPhase", R, []), x: K.SessPhase) -> Boxed<R>:
  match x:
    case K.PhaseIdle{}: Boxed{a_0}
    case K.PhaseStarting{}: Boxed{a_1}
    case K.PhaseActive{}: Boxed{a_2}
    case K.PhaseParked{}: Boxed{a_3}
    case K.PhaseDetaching{}: Boxed{a_4}
    case K.PhaseDetachedReady{}: Boxed{a_5}
    case K.PhaseClosed{}: Boxed{a_6}

def fold_T_SessPhase(-R: Type, algs: data_algs(real_ops(), "SessPhase", R, [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}]), x: K.SessPhase) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgNil{}}}}}}}}: fold_T_SessPhase_go(R, a_0, a_1, a_2, a_3, a_4, a_5, a_6, x)

def in_T_SessPhase() -> data_algs(real_ops(), "SessPhase", K.SessPhase, [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}]):
  AlgCons{K.PhaseIdle{}, AlgCons{K.PhaseStarting{}, AlgCons{K.PhaseActive{}, AlgCons{K.PhaseParked{}, AlgCons{K.PhaseDetaching{}, AlgCons{K.PhaseDetachedReady{}, AlgCons{K.PhaseClosed{}, AlgNil{}}}}}}}}

law in_fold_T_SessPhase:
  for x: K.SessPhase
  {fold_T_SessPhase_go(K.SessPhase, (K.PhaseIdle{}), (K.PhaseStarting{}), (K.PhaseActive{}), (K.PhaseParked{}), (K.PhaseDetaching{}), (K.PhaseDetachedReady{}), (K.PhaseClosed{}), x) == Boxed{x} : Boxed<K.SessPhase>}
def in_fold_T_SessPhase(x):
  match x:
    case K.PhaseIdle{}: {==}
    case K.PhaseStarting{}: {==}
    case K.PhaseActive{}: {==}
    case K.PhaseParked{}: {==}
    case K.PhaseDetaching{}: {==}
    case K.PhaseDetachedReady{}: {==}
    case K.PhaseClosed{}: {==}

law iso_T_SessPhase_step:
  for -R: Type
  for algs: data_algs(real_ops(), "SessPhase", R, [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}])
  ctors_step(real_ops(), "SessPhase", T_SessPhase{}, R, fold_T_SessPhase(R, algs), [CtorDecl{"PhaseIdle", [], "SessPhase"}, CtorDecl{"PhaseStarting", [], "SessPhase"}, CtorDecl{"PhaseActive", [], "SessPhase"}, CtorDecl{"PhaseParked", [], "SessPhase"}, CtorDecl{"PhaseDetaching", [], "SessPhase"}, CtorDecl{"PhaseDetachedReady", [], "SessPhase"}, CtorDecl{"PhaseClosed", [], "SessPhase"}], algs, in_T_SessPhase())
def iso_T_SessPhase_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgNil{}}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}

law data_iso_T_SessPhase:
  data_iso(real_ops(), spec_datas(), ty_name(T_SessPhase{}), T_SessPhase{}, fold_T_SessPhase, in_T_SessPhase())
def data_iso_T_SessPhase():
  Tuple{iso_T_SessPhase_step, in_fold_T_SessPhase}

def fold_T_ShutdownAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "ShutdownAction", R, []), -a_1: ctor_alg(real_ops(), "ShutdownAction", R, []), x: K.ShutdownAction) -> Boxed<R>:
  match x:
    case K.KeepSession{}: Boxed{a_0}
    case K.CloseSession{}: Boxed{a_1}

def fold_T_ShutdownAction(-R: Type, algs: data_algs(real_ops(), "ShutdownAction", R, [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}]), x: K.ShutdownAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_ShutdownAction_go(R, a_0, a_1, x)

def in_T_ShutdownAction() -> data_algs(real_ops(), "ShutdownAction", K.ShutdownAction, [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}]):
  AlgCons{K.KeepSession{}, AlgCons{K.CloseSession{}, AlgNil{}}}

law in_fold_T_ShutdownAction:
  for x: K.ShutdownAction
  {fold_T_ShutdownAction_go(K.ShutdownAction, (K.KeepSession{}), (K.CloseSession{}), x) == Boxed{x} : Boxed<K.ShutdownAction>}
def in_fold_T_ShutdownAction(x):
  match x:
    case K.KeepSession{}: {==}
    case K.CloseSession{}: {==}

law iso_T_ShutdownAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ShutdownAction", R, [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}])
  ctors_step(real_ops(), "ShutdownAction", T_ShutdownAction{}, R, fold_T_ShutdownAction(R, algs), [CtorDecl{"KeepSession", [], "ShutdownAction"}, CtorDecl{"CloseSession", [], "ShutdownAction"}], algs, in_T_ShutdownAction())
def iso_T_ShutdownAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_ShutdownAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_ShutdownAction{}), T_ShutdownAction{}, fold_T_ShutdownAction, in_T_ShutdownAction())
def data_iso_T_ShutdownAction():
  Tuple{iso_T_ShutdownAction_step, in_fold_T_ShutdownAction}

def fold_T_ToolResAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "ToolResAction", R, []), -a_1: ctor_alg(real_ops(), "ToolResAction", R, []), -a_2: ctor_alg(real_ops(), "ToolResAction", R, []), -a_3: ctor_alg(real_ops(), "ToolResAction", R, []), x: K.ToolResAction) -> Boxed<R>:
  match x:
    case K.ResNoOp{}: Boxed{a_0}
    case K.ResReplyParked{}: Boxed{a_1}
    case K.ResDetachFirst{}: Boxed{a_2}
    case K.ResReplyDetached{}: Boxed{a_3}

def fold_T_ToolResAction(-R: Type, algs: data_algs(real_ops(), "ToolResAction", R, [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}]), x: K.ToolResAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ToolResAction_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ToolResAction() -> data_algs(real_ops(), "ToolResAction", K.ToolResAction, [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}]):
  AlgCons{K.ResNoOp{}, AlgCons{K.ResReplyParked{}, AlgCons{K.ResDetachFirst{}, AlgCons{K.ResReplyDetached{}, AlgNil{}}}}}

law in_fold_T_ToolResAction:
  for x: K.ToolResAction
  {fold_T_ToolResAction_go(K.ToolResAction, (K.ResNoOp{}), (K.ResReplyParked{}), (K.ResDetachFirst{}), (K.ResReplyDetached{}), x) == Boxed{x} : Boxed<K.ToolResAction>}
def in_fold_T_ToolResAction(x):
  match x:
    case K.ResNoOp{}: {==}
    case K.ResReplyParked{}: {==}
    case K.ResDetachFirst{}: {==}
    case K.ResReplyDetached{}: {==}

law iso_T_ToolResAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ToolResAction", R, [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}])
  ctors_step(real_ops(), "ToolResAction", T_ToolResAction{}, R, fold_T_ToolResAction(R, algs), [CtorDecl{"ResNoOp", [], "ToolResAction"}, CtorDecl{"ResReplyParked", [], "ToolResAction"}, CtorDecl{"ResDetachFirst", [], "ToolResAction"}, CtorDecl{"ResReplyDetached", [], "ToolResAction"}], algs, in_T_ToolResAction())
def iso_T_ToolResAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_ToolResAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_ToolResAction{}), T_ToolResAction{}, fold_T_ToolResAction, in_T_ToolResAction())
def data_iso_T_ToolResAction():
  Tuple{iso_T_ToolResAction_step, in_fold_T_ToolResAction}

def fold_T_TurnTransitionEvent_go(-R: Type, -a_0: ctor_alg(real_ops(), "TurnTransitionEvent", R, []), -a_1: ctor_alg(real_ops(), "TurnTransitionEvent", R, []), -a_2: ctor_alg(real_ops(), "TurnTransitionEvent", R, []), x: K.TurnTransitionEvent) -> Boxed<R>:
  match x:
    case K.TurnBeginDispatch{}: Boxed{a_0}
    case K.TurnResumeParked{}: Boxed{a_1}
    case K.TurnEndOrCancel{}: Boxed{a_2}

def fold_T_TurnTransitionEvent(-R: Type, algs: data_algs(real_ops(), "TurnTransitionEvent", R, [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}]), x: K.TurnTransitionEvent) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_TurnTransitionEvent_go(R, a_0, a_1, a_2, x)

def in_T_TurnTransitionEvent() -> data_algs(real_ops(), "TurnTransitionEvent", K.TurnTransitionEvent, [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}]):
  AlgCons{K.TurnBeginDispatch{}, AlgCons{K.TurnResumeParked{}, AlgCons{K.TurnEndOrCancel{}, AlgNil{}}}}

law in_fold_T_TurnTransitionEvent:
  for x: K.TurnTransitionEvent
  {fold_T_TurnTransitionEvent_go(K.TurnTransitionEvent, (K.TurnBeginDispatch{}), (K.TurnResumeParked{}), (K.TurnEndOrCancel{}), x) == Boxed{x} : Boxed<K.TurnTransitionEvent>}
def in_fold_T_TurnTransitionEvent(x):
  match x:
    case K.TurnBeginDispatch{}: {==}
    case K.TurnResumeParked{}: {==}
    case K.TurnEndOrCancel{}: {==}

law iso_T_TurnTransitionEvent_step:
  for -R: Type
  for algs: data_algs(real_ops(), "TurnTransitionEvent", R, [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}])
  ctors_step(real_ops(), "TurnTransitionEvent", T_TurnTransitionEvent{}, R, fold_T_TurnTransitionEvent(R, algs), [CtorDecl{"TurnBeginDispatch", [], "TurnTransitionEvent"}, CtorDecl{"TurnResumeParked", [], "TurnTransitionEvent"}, CtorDecl{"TurnEndOrCancel", [], "TurnTransitionEvent"}], algs, in_T_TurnTransitionEvent())
def iso_T_TurnTransitionEvent_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_TurnTransitionEvent:
  data_iso(real_ops(), spec_datas(), ty_name(T_TurnTransitionEvent{}), T_TurnTransitionEvent{}, fold_T_TurnTransitionEvent, in_T_TurnTransitionEvent())
def data_iso_T_TurnTransitionEvent():
  Tuple{iso_T_TurnTransitionEvent_step, in_fold_T_TurnTransitionEvent}

def fold_T_TurnTransitionResult_go(-R: Type, -a_0: ctor_alg(real_ops(), "TurnTransitionResult", R, ["Bool", "SessPhase", "Bool"]), x: K.TurnTransitionResult) -> Boxed<R>:
  match x:
    case K.MkTurnTransition{x0, x1, x2}: Boxed{a_0(x0, x1, x2)}

def fold_T_TurnTransitionResult(-R: Type, algs: data_algs(real_ops(), "TurnTransitionResult", R, [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}]), x: K.TurnTransitionResult) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_TurnTransitionResult_go(R, a_0, x)

def in_T_TurnTransitionResult() -> data_algs(real_ops(), "TurnTransitionResult", K.TurnTransitionResult, [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}]):
  AlgCons{x0 => x1 => x2 => K.MkTurnTransition{x0, x1, x2}, AlgNil{}}

law in_fold_T_TurnTransitionResult:
  for x: K.TurnTransitionResult
  {fold_T_TurnTransitionResult_go(K.TurnTransitionResult, (x0 => x1 => x2 => K.MkTurnTransition{x0, x1, x2}), x) == Boxed{x} : Boxed<K.TurnTransitionResult>}
def in_fold_T_TurnTransitionResult(x):
  match x:
    case K.MkTurnTransition{x0, x1, x2}: {==}

law iso_T_TurnTransitionResult_step:
  for -R: Type
  for algs: data_algs(real_ops(), "TurnTransitionResult", R, [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}])
  ctors_step(real_ops(), "TurnTransitionResult", T_TurnTransitionResult{}, R, fold_T_TurnTransitionResult(R, algs), [CtorDecl{"MkTurnTransition", ["Bool", "SessPhase", "Bool"], "TurnTransitionResult"}], algs, in_T_TurnTransitionResult())
def iso_T_TurnTransitionResult_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => {==}, Unit{}}

law data_iso_T_TurnTransitionResult:
  data_iso(real_ops(), spec_datas(), ty_name(T_TurnTransitionResult{}), T_TurnTransitionResult{}, fold_T_TurnTransitionResult, in_T_TurnTransitionResult())
def data_iso_T_TurnTransitionResult():
  Tuple{iso_T_TurnTransitionResult_step, in_fold_T_TurnTransitionResult}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- delta_implies_idle_phase ---
def rt_delta_implies_idle_phase() -> RtLaw:
  RtLaw{"delta_implies_idle_phase", None{}, LFor{["p"], "SessPhase", LFor{["hb", "hm", "nb"], "Bool", LCond{CEq{Ap{Nm{"is_delta_decision"}, Pa{Ap{Ap{Ap{Ap{Nm{"decide_continuity"}, Nm{"p"}}, Nm{"hb"}}, Nm{"hm"}}, Nm{"nb"}}}}, Nm{"true"}}, LClaim{CEq{Ap{Nm{"is_idle_phase"}, Nm{"p"}}, Nm{"true"}}}}}}}

law text_rt_delta_implies_idle_phase:
  {show_rt(rt_delta_implies_idle_phase()) == law_text(laws_in(laws_rt()), "delta_implies_idle_phase") : String}
def text_rt_delta_implies_idle_phase():
  {==}

law reads_rt_delta_implies_idle_phase:
  {is_rt_law(rt_delta_implies_idle_phase()) == True{} : Bool}
def reads_rt_delta_implies_idle_phase():
  {==}

def bend_delta_implies_idle_phase() -> BendLaw:
  BendLaw{"delta_implies_idle_phase", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawForVal{BQ1{}, "hb", "Bool", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "nb", "Bool", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"is_delta_decision", [], BTOne{Em{}, BCall{"K.decide_continuity", [], BTMore{Em{}, BVar{"p"}, BTMore{Sp{1n}, BVar{"hb"}, BTMore{Sp{1n}, BVar{"hm"}, BTOne{Sp{1n}, BVar{"nb"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"is_idle_phase", [], BTOne{Em{}, BVar{"p"}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_delta_implies_idle_phase:
  {show_bend(bend_delta_implies_idle_phase()) == "law delta_implies_idle_phase:\n  for +p: K.SessPhase\n  for hb: Bool\n  for hm: Bool\n  for nb: Bool\n  for h: {is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}\n  {is_idle_phase(p) == True{} : Bool}" : String}
def text_bend_delta_implies_idle_phase():
  {==}

law reads_bend_delta_implies_idle_phase:
  {is_bend_law(bend_delta_implies_idle_phase()) == True{} : Bool}
def reads_bend_delta_implies_idle_phase():
  {==}

law from_rattle_delta_implies_idle_phase:
  for +ops: Ops
  for proved: says_rt(ops, rt_delta_implies_idle_phase(), Nil{}, True{})
  says_bend(ops, bend_delta_implies_idle_phase(), False{})
def from_rattle_delta_implies_idle_phase(ops, proved):
  match ops:
    case Ops{_, g1, g2, _}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_delta_implies_idle_phase:
  for +ops: Ops
  for given: says_bend(ops, bend_delta_implies_idle_phase(), True{})
  says_rt(ops, rt_delta_implies_idle_phase(), Nil{}, False{})
def to_rattle_delta_implies_idle_phase(ops, given):
  match ops:
    case Ops{_, g1, g2, _}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_delta_implies_idle_phase:
  for proved: says_rt(real_ops(), rt_delta_implies_idle_phase(), Nil{}, True{})
  for +p: K.SessPhase
  for hb: Bool
  for hm: Bool
  for nb: Bool
  for h: {L.is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}
  {L.is_idle_phase(p) == True{} : Bool}
def real_from_rattle_delta_implies_idle_phase(proved, p, hb, hm, nb, h):
  from_rattle_delta_implies_idle_phase(real_ops(), proved, p, hb, hm, nb, h)

law real_to_rattle_delta_implies_idle_phase:
  for given: @+p: K.SessPhase -> @hb: Bool -> @hm: Bool -> @nb: Bool -> @h: {L.is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool} -> {L.is_idle_phase(p) == True{} : Bool}
  says_rt(real_ops(), rt_delta_implies_idle_phase(), Nil{}, False{})
def real_to_rattle_delta_implies_idle_phase(given):
  to_rattle_delta_implies_idle_phase(real_ops(), p => hb => hm => nb => h => given(p, hb, hm, nb, h))

# --- delta_implies_dispatchable ---
def rt_delta_implies_dispatchable() -> RtLaw:
  RtLaw{"delta_implies_dispatchable", None{}, LFor{["p"], "SessPhase", LFor{["hb", "hm", "nb"], "Bool", LCond{CEq{Ap{Nm{"is_delta_decision"}, Pa{Ap{Ap{Ap{Ap{Nm{"decide_continuity"}, Nm{"p"}}, Nm{"hb"}}, Nm{"hm"}}, Nm{"nb"}}}}, Nm{"true"}}, LClaim{CEq{Ap{Nm{"can_dispatch_prompt"}, Nm{"p"}}, Nm{"true"}}}}}}}

law text_rt_delta_implies_dispatchable:
  {show_rt(rt_delta_implies_dispatchable()) == law_text(laws_in(laws_rt()), "delta_implies_dispatchable") : String}
def text_rt_delta_implies_dispatchable():
  {==}

law reads_rt_delta_implies_dispatchable:
  {is_rt_law(rt_delta_implies_dispatchable()) == True{} : Bool}
def reads_rt_delta_implies_dispatchable():
  {==}

def bend_delta_implies_dispatchable() -> BendLaw:
  BendLaw{"delta_implies_dispatchable", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawForVal{BQ1{}, "hb", "Bool", BLawForVal{BQ1{}, "hm", "Bool", BLawForVal{BQ1{}, "nb", "Bool", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"is_delta_decision", [], BTOne{Em{}, BCall{"K.decide_continuity", [], BTMore{Em{}, BVar{"p"}, BTMore{Sp{1n}, BVar{"hb"}, BTMore{Sp{1n}, BVar{"hm"}, BTOne{Sp{1n}, BVar{"nb"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BVar{"p"}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_delta_implies_dispatchable:
  {show_bend(bend_delta_implies_dispatchable()) == "law delta_implies_dispatchable:\n  for +p: K.SessPhase\n  for hb: Bool\n  for hm: Bool\n  for nb: Bool\n  for h: {is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}\n  {K.can_dispatch_prompt(p) == True{} : Bool}" : String}
def text_bend_delta_implies_dispatchable():
  {==}

law reads_bend_delta_implies_dispatchable:
  {is_bend_law(bend_delta_implies_dispatchable()) == True{} : Bool}
def reads_bend_delta_implies_dispatchable():
  {==}

law from_rattle_delta_implies_dispatchable:
  for +ops: Ops
  for proved: says_rt(ops, rt_delta_implies_dispatchable(), Nil{}, True{})
  says_bend(ops, bend_delta_implies_dispatchable(), False{})
def from_rattle_delta_implies_dispatchable(ops, proved):
  match ops:
    case Ops{_, g1, g2, _}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_delta_implies_dispatchable:
  for +ops: Ops
  for given: says_bend(ops, bend_delta_implies_dispatchable(), True{})
  says_rt(ops, rt_delta_implies_dispatchable(), Nil{}, False{})
def to_rattle_delta_implies_dispatchable(ops, given):
  match ops:
    case Ops{_, g1, g2, _}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_delta_implies_dispatchable:
  for proved: says_rt(real_ops(), rt_delta_implies_dispatchable(), Nil{}, True{})
  for +p: K.SessPhase
  for hb: Bool
  for hm: Bool
  for nb: Bool
  for h: {L.is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool}
  {K.can_dispatch_prompt(p) == True{} : Bool}
def real_from_rattle_delta_implies_dispatchable(proved, p, hb, hm, nb, h):
  from_rattle_delta_implies_dispatchable(real_ops(), proved, p, hb, hm, nb, h)

law real_to_rattle_delta_implies_dispatchable:
  for given: @+p: K.SessPhase -> @hb: Bool -> @hm: Bool -> @nb: Bool -> @h: {L.is_delta_decision(K.decide_continuity(p, hb, hm, nb)) == True{} : Bool} -> {K.can_dispatch_prompt(p) == True{} : Bool}
  says_rt(real_ops(), rt_delta_implies_dispatchable(), Nil{}, False{})
def real_to_rattle_delta_implies_dispatchable(given):
  to_rattle_delta_implies_dispatchable(real_ops(), p => hb => hm => nb => h => given(p, hb, hm, nb, h))

# --- active_never_dispatches ---
def rt_active_never_dispatches() -> RtLaw:
  RtLaw{"active_never_dispatches", None{}, LClaim{CEq{Ap{Nm{"can_dispatch_prompt"}, Nm{"PhaseActive"}}, Nm{"false"}}}}

law text_rt_active_never_dispatches:
  {show_rt(rt_active_never_dispatches()) == law_text(laws_in(laws_rt()), "active_never_dispatches") : String}
def text_rt_active_never_dispatches():
  {==}

law reads_rt_active_never_dispatches:
  {is_rt_law(rt_active_never_dispatches()) == True{} : Bool}
def reads_rt_active_never_dispatches():
  {==}

def bend_active_never_dispatches() -> BendLaw:
  BendLaw{"active_never_dispatches", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BCon{"K.PhaseActive", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_active_never_dispatches:
  {show_bend(bend_active_never_dispatches()) == "law active_never_dispatches:\n  {K.can_dispatch_prompt(K.PhaseActive{}) == False{} : Bool}" : String}
def text_bend_active_never_dispatches():
  {==}

law reads_bend_active_never_dispatches:
  {is_bend_law(bend_active_never_dispatches()) == True{} : Bool}
def reads_bend_active_never_dispatches():
  {==}

law from_rattle_active_never_dispatches:
  for +ops: Ops
  for proved: says_rt(ops, rt_active_never_dispatches(), Nil{}, True{})
  says_bend(ops, bend_active_never_dispatches(), False{})
def from_rattle_active_never_dispatches(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_active_never_dispatches:
  for +ops: Ops
  for given: says_bend(ops, bend_active_never_dispatches(), True{})
  says_rt(ops, rt_active_never_dispatches(), Nil{}, False{})
def to_rattle_active_never_dispatches(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_active_never_dispatches:
  for proved: says_rt(real_ops(), rt_active_never_dispatches(), Nil{}, True{})
  {K.can_dispatch_prompt(K.PhaseActive{}) == False{} : Bool}
def real_from_rattle_active_never_dispatches(proved):
  from_rattle_active_never_dispatches(real_ops(), proved)

law real_to_rattle_active_never_dispatches:
  for given: {K.can_dispatch_prompt(K.PhaseActive{}) == False{} : Bool}
  says_rt(real_ops(), rt_active_never_dispatches(), Nil{}, False{})
def real_to_rattle_active_never_dispatches(given):
  to_rattle_active_never_dispatches(real_ops(), given)

# --- parked_never_dispatches ---
def rt_parked_never_dispatches() -> RtLaw:
  RtLaw{"parked_never_dispatches", None{}, LClaim{CEq{Ap{Nm{"can_dispatch_prompt"}, Nm{"PhaseParked"}}, Nm{"false"}}}}

law text_rt_parked_never_dispatches:
  {show_rt(rt_parked_never_dispatches()) == law_text(laws_in(laws_rt()), "parked_never_dispatches") : String}
def text_rt_parked_never_dispatches():
  {==}

law reads_rt_parked_never_dispatches:
  {is_rt_law(rt_parked_never_dispatches()) == True{} : Bool}
def reads_rt_parked_never_dispatches():
  {==}

def bend_parked_never_dispatches() -> BendLaw:
  BendLaw{"parked_never_dispatches", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BCon{"K.PhaseParked", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_parked_never_dispatches:
  {show_bend(bend_parked_never_dispatches()) == "law parked_never_dispatches:\n  {K.can_dispatch_prompt(K.PhaseParked{}) == False{} : Bool}" : String}
def text_bend_parked_never_dispatches():
  {==}

law reads_bend_parked_never_dispatches:
  {is_bend_law(bend_parked_never_dispatches()) == True{} : Bool}
def reads_bend_parked_never_dispatches():
  {==}

law from_rattle_parked_never_dispatches:
  for +ops: Ops
  for proved: says_rt(ops, rt_parked_never_dispatches(), Nil{}, True{})
  says_bend(ops, bend_parked_never_dispatches(), False{})
def from_rattle_parked_never_dispatches(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_parked_never_dispatches:
  for +ops: Ops
  for given: says_bend(ops, bend_parked_never_dispatches(), True{})
  says_rt(ops, rt_parked_never_dispatches(), Nil{}, False{})
def to_rattle_parked_never_dispatches(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_parked_never_dispatches:
  for proved: says_rt(real_ops(), rt_parked_never_dispatches(), Nil{}, True{})
  {K.can_dispatch_prompt(K.PhaseParked{}) == False{} : Bool}
def real_from_rattle_parked_never_dispatches(proved):
  from_rattle_parked_never_dispatches(real_ops(), proved)

law real_to_rattle_parked_never_dispatches:
  for given: {K.can_dispatch_prompt(K.PhaseParked{}) == False{} : Bool}
  says_rt(real_ops(), rt_parked_never_dispatches(), Nil{}, False{})
def real_to_rattle_parked_never_dispatches(given):
  to_rattle_parked_never_dispatches(real_ops(), given)

# --- detaching_never_dispatches ---
def rt_detaching_never_dispatches() -> RtLaw:
  RtLaw{"detaching_never_dispatches", None{}, LClaim{CEq{Ap{Nm{"can_dispatch_prompt"}, Nm{"PhaseDetaching"}}, Nm{"false"}}}}

law text_rt_detaching_never_dispatches:
  {show_rt(rt_detaching_never_dispatches()) == law_text(laws_in(laws_rt()), "detaching_never_dispatches") : String}
def text_rt_detaching_never_dispatches():
  {==}

law reads_rt_detaching_never_dispatches:
  {is_rt_law(rt_detaching_never_dispatches()) == True{} : Bool}
def reads_rt_detaching_never_dispatches():
  {==}

def bend_detaching_never_dispatches() -> BendLaw:
  BendLaw{"detaching_never_dispatches", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BCon{"K.PhaseDetaching", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_detaching_never_dispatches:
  {show_bend(bend_detaching_never_dispatches()) == "law detaching_never_dispatches:\n  {K.can_dispatch_prompt(K.PhaseDetaching{}) == False{} : Bool}" : String}
def text_bend_detaching_never_dispatches():
  {==}

law reads_bend_detaching_never_dispatches:
  {is_bend_law(bend_detaching_never_dispatches()) == True{} : Bool}
def reads_bend_detaching_never_dispatches():
  {==}

law from_rattle_detaching_never_dispatches:
  for +ops: Ops
  for proved: says_rt(ops, rt_detaching_never_dispatches(), Nil{}, True{})
  says_bend(ops, bend_detaching_never_dispatches(), False{})
def from_rattle_detaching_never_dispatches(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_detaching_never_dispatches:
  for +ops: Ops
  for given: says_bend(ops, bend_detaching_never_dispatches(), True{})
  says_rt(ops, rt_detaching_never_dispatches(), Nil{}, False{})
def to_rattle_detaching_never_dispatches(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_detaching_never_dispatches:
  for proved: says_rt(real_ops(), rt_detaching_never_dispatches(), Nil{}, True{})
  {K.can_dispatch_prompt(K.PhaseDetaching{}) == False{} : Bool}
def real_from_rattle_detaching_never_dispatches(proved):
  from_rattle_detaching_never_dispatches(real_ops(), proved)

law real_to_rattle_detaching_never_dispatches:
  for given: {K.can_dispatch_prompt(K.PhaseDetaching{}) == False{} : Bool}
  says_rt(real_ops(), rt_detaching_never_dispatches(), Nil{}, False{})
def real_to_rattle_detaching_never_dispatches(given):
  to_rattle_detaching_never_dispatches(real_ops(), given)

# --- dispatch_begin_matches_can_dispatch ---
def rt_dispatch_begin_matches_can_dispatch() -> RtLaw:
  RtLaw{"dispatch_begin_matches_can_dispatch", None{}, LFor{["p"], "SessPhase", LClaim{CEq{Ap{Nm{"turn_transition_allowed"}, Pa{Ap{Ap{Nm{"step_turn_phase"}, Nm{"p"}}, Nm{"TurnBeginDispatch"}}}}, Ap{Nm{"can_dispatch_prompt"}, Nm{"p"}}}}}}

law text_rt_dispatch_begin_matches_can_dispatch:
  {show_rt(rt_dispatch_begin_matches_can_dispatch()) == law_text(laws_in(laws_rt()), "dispatch_begin_matches_can_dispatch") : String}
def text_rt_dispatch_begin_matches_can_dispatch():
  {==}

law reads_rt_dispatch_begin_matches_can_dispatch:
  {is_rt_law(rt_dispatch_begin_matches_can_dispatch()) == True{} : Bool}
def reads_rt_dispatch_begin_matches_can_dispatch():
  {==}

def bend_dispatch_begin_matches_can_dispatch() -> BendLaw:
  BendLaw{"dispatch_begin_matches_can_dispatch", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.turn_transition_allowed", [], BTOne{Em{}, BCall{"K.step_turn_phase", [], BTMore{Em{}, BVar{"p"}, BTOne{Sp{1n}, BCon{"K.TurnBeginDispatch", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BVar{"p"}}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}

law text_bend_dispatch_begin_matches_can_dispatch:
  {show_bend(bend_dispatch_begin_matches_can_dispatch()) == "law dispatch_begin_matches_can_dispatch:\n  for +p: K.SessPhase\n  {K.turn_transition_allowed(K.step_turn_phase(p, K.TurnBeginDispatch{})) == K.can_dispatch_prompt(p) : Bool}" : String}
def text_bend_dispatch_begin_matches_can_dispatch():
  {==}

law reads_bend_dispatch_begin_matches_can_dispatch:
  {is_bend_law(bend_dispatch_begin_matches_can_dispatch()) == True{} : Bool}
def reads_bend_dispatch_begin_matches_can_dispatch():
  {==}

law from_rattle_dispatch_begin_matches_can_dispatch:
  for +ops: Ops
  for proved: says_rt(ops, rt_dispatch_begin_matches_can_dispatch(), Nil{}, True{})
  says_bend(ops, bend_dispatch_begin_matches_can_dispatch(), False{})
def from_rattle_dispatch_begin_matches_can_dispatch(ops, proved):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_dispatch_begin_matches_can_dispatch:
  for +ops: Ops
  for given: says_bend(ops, bend_dispatch_begin_matches_can_dispatch(), True{})
  says_rt(ops, rt_dispatch_begin_matches_can_dispatch(), Nil{}, False{})
def to_rattle_dispatch_begin_matches_can_dispatch(ops, given):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_dispatch_begin_matches_can_dispatch:
  for proved: says_rt(real_ops(), rt_dispatch_begin_matches_can_dispatch(), Nil{}, True{})
  for +p: K.SessPhase
  {K.turn_transition_allowed(K.step_turn_phase(p, K.TurnBeginDispatch{})) == K.can_dispatch_prompt(p) : Bool}
def real_from_rattle_dispatch_begin_matches_can_dispatch(proved, p):
  from_rattle_dispatch_begin_matches_can_dispatch(real_ops(), proved, p)

law real_to_rattle_dispatch_begin_matches_can_dispatch:
  for given: @+p: K.SessPhase -> {K.turn_transition_allowed(K.step_turn_phase(p, K.TurnBeginDispatch{})) == K.can_dispatch_prompt(p) : Bool}
  says_rt(real_ops(), rt_dispatch_begin_matches_can_dispatch(), Nil{}, False{})
def real_to_rattle_dispatch_begin_matches_can_dispatch(given):
  to_rattle_dispatch_begin_matches_can_dispatch(real_ops(), p => given(p))

# --- dispatch_begin_sets_turn_active ---
def rt_dispatch_begin_sets_turn_active() -> RtLaw:
  RtLaw{"dispatch_begin_sets_turn_active", None{}, LFor{["p"], "SessPhase", LCond{CEq{Ap{Nm{"can_dispatch_prompt"}, Nm{"p"}}, Nm{"true"}}, LClaim{CEq{Ap{Nm{"turn_transition_active"}, Pa{Ap{Ap{Nm{"step_turn_phase"}, Nm{"p"}}, Nm{"TurnBeginDispatch"}}}}, Nm{"true"}}}}}}

law text_rt_dispatch_begin_sets_turn_active:
  {show_rt(rt_dispatch_begin_sets_turn_active()) == law_text(laws_in(laws_rt()), "dispatch_begin_sets_turn_active") : String}
def text_rt_dispatch_begin_sets_turn_active():
  {==}

law reads_rt_dispatch_begin_sets_turn_active:
  {is_rt_law(rt_dispatch_begin_sets_turn_active()) == True{} : Bool}
def reads_rt_dispatch_begin_sets_turn_active():
  {==}

def bend_dispatch_begin_sets_turn_active() -> BendLaw:
  BendLaw{"dispatch_begin_sets_turn_active", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"K.can_dispatch_prompt", [], BTOne{Em{}, BVar{"p"}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.turn_transition_active", [], BTOne{Em{}, BCall{"K.step_turn_phase", [], BTMore{Em{}, BVar{"p"}, BTOne{Sp{1n}, BCon{"K.TurnBeginDispatch", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_dispatch_begin_sets_turn_active:
  {show_bend(bend_dispatch_begin_sets_turn_active()) == "law dispatch_begin_sets_turn_active:\n  for +p: K.SessPhase\n  for h: {K.can_dispatch_prompt(p) == True{} : Bool}\n  {K.turn_transition_active(K.step_turn_phase(p, K.TurnBeginDispatch{})) == True{} : Bool}" : String}
def text_bend_dispatch_begin_sets_turn_active():
  {==}

law reads_bend_dispatch_begin_sets_turn_active:
  {is_bend_law(bend_dispatch_begin_sets_turn_active()) == True{} : Bool}
def reads_bend_dispatch_begin_sets_turn_active():
  {==}

law from_rattle_dispatch_begin_sets_turn_active:
  for +ops: Ops
  for proved: says_rt(ops, rt_dispatch_begin_sets_turn_active(), Nil{}, True{})
  says_bend(ops, bend_dispatch_begin_sets_turn_active(), False{})
def from_rattle_dispatch_begin_sets_turn_active(ops, proved):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_dispatch_begin_sets_turn_active:
  for +ops: Ops
  for given: says_bend(ops, bend_dispatch_begin_sets_turn_active(), True{})
  says_rt(ops, rt_dispatch_begin_sets_turn_active(), Nil{}, False{})
def to_rattle_dispatch_begin_sets_turn_active(ops, given):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_dispatch_begin_sets_turn_active:
  for proved: says_rt(real_ops(), rt_dispatch_begin_sets_turn_active(), Nil{}, True{})
  for +p: K.SessPhase
  for h: {K.can_dispatch_prompt(p) == True{} : Bool}
  {K.turn_transition_active(K.step_turn_phase(p, K.TurnBeginDispatch{})) == True{} : Bool}
def real_from_rattle_dispatch_begin_sets_turn_active(proved, p, h):
  from_rattle_dispatch_begin_sets_turn_active(real_ops(), proved, p, h)

law real_to_rattle_dispatch_begin_sets_turn_active:
  for given: @+p: K.SessPhase -> @h: {K.can_dispatch_prompt(p) == True{} : Bool} -> {K.turn_transition_active(K.step_turn_phase(p, K.TurnBeginDispatch{})) == True{} : Bool}
  says_rt(real_ops(), rt_dispatch_begin_sets_turn_active(), Nil{}, False{})
def real_to_rattle_dispatch_begin_sets_turn_active(given):
  to_rattle_dispatch_begin_sets_turn_active(real_ops(), p => h => given(p, h))

# --- dispatch_begin_active_refused ---
def rt_dispatch_begin_active_refused() -> RtLaw:
  RtLaw{"dispatch_begin_active_refused", None{}, LClaim{CEq{Ap{Nm{"turn_transition_allowed"}, Pa{Ap{Ap{Nm{"step_turn_phase"}, Nm{"PhaseActive"}}, Nm{"TurnBeginDispatch"}}}}, Nm{"false"}}}}

law text_rt_dispatch_begin_active_refused:
  {show_rt(rt_dispatch_begin_active_refused()) == law_text(laws_in(laws_rt()), "dispatch_begin_active_refused") : String}
def text_rt_dispatch_begin_active_refused():
  {==}

law reads_rt_dispatch_begin_active_refused:
  {is_rt_law(rt_dispatch_begin_active_refused()) == True{} : Bool}
def reads_rt_dispatch_begin_active_refused():
  {==}

def bend_dispatch_begin_active_refused() -> BendLaw:
  BendLaw{"dispatch_begin_active_refused", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.turn_transition_allowed", [], BTOne{Em{}, BCall{"K.step_turn_phase", [], BTMore{Em{}, BCon{"K.PhaseActive", BTNil{}}, BTOne{Sp{1n}, BCon{"K.TurnBeginDispatch", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_dispatch_begin_active_refused:
  {show_bend(bend_dispatch_begin_active_refused()) == "law dispatch_begin_active_refused:\n  {K.turn_transition_allowed(K.step_turn_phase(K.PhaseActive{}, K.TurnBeginDispatch{})) == False{} : Bool}" : String}
def text_bend_dispatch_begin_active_refused():
  {==}

law reads_bend_dispatch_begin_active_refused:
  {is_bend_law(bend_dispatch_begin_active_refused()) == True{} : Bool}
def reads_bend_dispatch_begin_active_refused():
  {==}

law from_rattle_dispatch_begin_active_refused:
  for +ops: Ops
  for proved: says_rt(ops, rt_dispatch_begin_active_refused(), Nil{}, True{})
  says_bend(ops, bend_dispatch_begin_active_refused(), False{})
def from_rattle_dispatch_begin_active_refused(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          proved

law to_rattle_dispatch_begin_active_refused:
  for +ops: Ops
  for given: says_bend(ops, bend_dispatch_begin_active_refused(), True{})
  says_rt(ops, rt_dispatch_begin_active_refused(), Nil{}, False{})
def to_rattle_dispatch_begin_active_refused(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          given

law real_from_rattle_dispatch_begin_active_refused:
  for proved: says_rt(real_ops(), rt_dispatch_begin_active_refused(), Nil{}, True{})
  {K.turn_transition_allowed(K.step_turn_phase(K.PhaseActive{}, K.TurnBeginDispatch{})) == False{} : Bool}
def real_from_rattle_dispatch_begin_active_refused(proved):
  from_rattle_dispatch_begin_active_refused(real_ops(), proved)

law real_to_rattle_dispatch_begin_active_refused:
  for given: {K.turn_transition_allowed(K.step_turn_phase(K.PhaseActive{}, K.TurnBeginDispatch{})) == False{} : Bool}
  says_rt(real_ops(), rt_dispatch_begin_active_refused(), Nil{}, False{})
def real_to_rattle_dispatch_begin_active_refused(given):
  to_rattle_dispatch_begin_active_refused(real_ops(), given)

# --- cancel_always_clears_turn_active ---
def rt_cancel_always_clears_turn_active() -> RtLaw:
  RtLaw{"cancel_always_clears_turn_active", None{}, LFor{["p"], "SessPhase", LClaim{CEq{Ap{Nm{"turn_transition_active"}, Pa{Ap{Ap{Nm{"step_turn_phase"}, Nm{"p"}}, Nm{"TurnEndOrCancel"}}}}, Nm{"false"}}}}}

law text_rt_cancel_always_clears_turn_active:
  {show_rt(rt_cancel_always_clears_turn_active()) == law_text(laws_in(laws_rt()), "cancel_always_clears_turn_active") : String}
def text_rt_cancel_always_clears_turn_active():
  {==}

law reads_rt_cancel_always_clears_turn_active:
  {is_rt_law(rt_cancel_always_clears_turn_active()) == True{} : Bool}
def reads_rt_cancel_always_clears_turn_active():
  {==}

def bend_cancel_always_clears_turn_active() -> BendLaw:
  BendLaw{"cancel_always_clears_turn_active", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.turn_transition_active", [], BTOne{Em{}, BCall{"K.step_turn_phase", [], BTMore{Em{}, BVar{"p"}, BTOne{Sp{1n}, BCon{"K.TurnEndOrCancel", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}

law text_bend_cancel_always_clears_turn_active:
  {show_bend(bend_cancel_always_clears_turn_active()) == "law cancel_always_clears_turn_active:\n  for +p: K.SessPhase\n  {K.turn_transition_active(K.step_turn_phase(p, K.TurnEndOrCancel{})) == False{} : Bool}" : String}
def text_bend_cancel_always_clears_turn_active():
  {==}

law reads_bend_cancel_always_clears_turn_active:
  {is_bend_law(bend_cancel_always_clears_turn_active()) == True{} : Bool}
def reads_bend_cancel_always_clears_turn_active():
  {==}

law from_rattle_cancel_always_clears_turn_active:
  for +ops: Ops
  for proved: says_rt(ops, rt_cancel_always_clears_turn_active(), Nil{}, True{})
  says_bend(ops, bend_cancel_always_clears_turn_active(), False{})
def from_rattle_cancel_always_clears_turn_active(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_cancel_always_clears_turn_active:
  for +ops: Ops
  for given: says_bend(ops, bend_cancel_always_clears_turn_active(), True{})
  says_rt(ops, rt_cancel_always_clears_turn_active(), Nil{}, False{})
def to_rattle_cancel_always_clears_turn_active(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_cancel_always_clears_turn_active:
  for proved: says_rt(real_ops(), rt_cancel_always_clears_turn_active(), Nil{}, True{})
  for +p: K.SessPhase
  {K.turn_transition_active(K.step_turn_phase(p, K.TurnEndOrCancel{})) == False{} : Bool}
def real_from_rattle_cancel_always_clears_turn_active(proved, p):
  from_rattle_cancel_always_clears_turn_active(real_ops(), proved, p)

law real_to_rattle_cancel_always_clears_turn_active:
  for given: @+p: K.SessPhase -> {K.turn_transition_active(K.step_turn_phase(p, K.TurnEndOrCancel{})) == False{} : Bool}
  says_rt(real_ops(), rt_cancel_always_clears_turn_active(), Nil{}, False{})
def real_to_rattle_cancel_always_clears_turn_active(given):
  to_rattle_cancel_always_clears_turn_active(real_ops(), p => given(p))

# --- mixed_results_always_detach_first ---
def rt_mixed_results_always_detach_first() -> RtLaw:
  RtLaw{"mixed_results_always_detach_first", None{}, LFor{["tc", "cc", "sc"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_tool_resolution"}, Nm{"MixPartial"}}, Nm{"tc"}}, Nm{"cc"}}, Nm{"sc"}}, Nm{"ResDetachFirst"}}}}}

law text_rt_mixed_results_always_detach_first:
  {show_rt(rt_mixed_results_always_detach_first()) == law_text(laws_in(laws_rt()), "mixed_results_always_detach_first") : String}
def text_rt_mixed_results_always_detach_first():
  {==}

law reads_rt_mixed_results_always_detach_first:
  {is_rt_law(rt_mixed_results_always_detach_first()) == True{} : Bool}
def reads_rt_mixed_results_always_detach_first():
  {==}

def bend_mixed_results_always_detach_first() -> BendLaw:
  BendLaw{"mixed_results_always_detach_first", BLawForVal{BQ1{}, "tc", "Bool", BLawForVal{BQ1{}, "cc", "Bool", BLawForVal{BQ1{}, "sc", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_tool_resolution", [], BTMore{Em{}, BCon{"K.MixPartial", BTNil{}}, BTMore{Sp{1n}, BVar{"tc"}, BTMore{Sp{1n}, BVar{"cc"}, BTOne{Sp{1n}, BVar{"sc"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ResDetachFirst", BTNil{}}, Sp{1n}, Sp{1n}, "K.ToolResAction", Em{}}}}}}}

law text_bend_mixed_results_always_detach_first:
  {show_bend(bend_mixed_results_always_detach_first()) == "law mixed_results_always_detach_first:\n  for tc: Bool\n  for cc: Bool\n  for sc: Bool\n  {K.decide_tool_resolution(K.MixPartial{}, tc, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}" : String}
def text_bend_mixed_results_always_detach_first():
  {==}

law reads_bend_mixed_results_always_detach_first:
  {is_bend_law(bend_mixed_results_always_detach_first()) == True{} : Bool}
def reads_bend_mixed_results_always_detach_first():
  {==}

law from_rattle_mixed_results_always_detach_first:
  for +ops: Ops
  for proved: says_rt(ops, rt_mixed_results_always_detach_first(), Nil{}, True{})
  says_bend(ops, bend_mixed_results_always_detach_first(), False{})
def from_rattle_mixed_results_always_detach_first(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_mixed_results_always_detach_first:
  for +ops: Ops
  for given: says_bend(ops, bend_mixed_results_always_detach_first(), True{})
  says_rt(ops, rt_mixed_results_always_detach_first(), Nil{}, False{})
def to_rattle_mixed_results_always_detach_first(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_mixed_results_always_detach_first:
  for proved: says_rt(real_ops(), rt_mixed_results_always_detach_first(), Nil{}, True{})
  for tc: Bool
  for cc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixPartial{}, tc, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}
def real_from_rattle_mixed_results_always_detach_first(proved, tc, cc, sc):
  from_rattle_mixed_results_always_detach_first(real_ops(), proved, tc, cc, sc)

law real_to_rattle_mixed_results_always_detach_first:
  for given: @tc: Bool -> @cc: Bool -> @sc: Bool -> {K.decide_tool_resolution(K.MixPartial{}, tc, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}
  says_rt(real_ops(), rt_mixed_results_always_detach_first(), Nil{}, False{})
def real_to_rattle_mixed_results_always_detach_first(given):
  to_rattle_mixed_results_always_detach_first(real_ops(), tc => cc => sc => given(tc, cc, sc))

# --- tools_change_detaches_parked ---
def rt_tools_change_detaches_parked() -> RtLaw:
  RtLaw{"tools_change_detaches_parked", None{}, LFor{["cc", "sc"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_tool_resolution"}, Nm{"MixAllParked"}}, Nm{"true"}}, Nm{"cc"}}, Nm{"sc"}}, Nm{"ResDetachFirst"}}}}}

law text_rt_tools_change_detaches_parked:
  {show_rt(rt_tools_change_detaches_parked()) == law_text(laws_in(laws_rt()), "tools_change_detaches_parked") : String}
def text_rt_tools_change_detaches_parked():
  {==}

law reads_rt_tools_change_detaches_parked:
  {is_rt_law(rt_tools_change_detaches_parked()) == True{} : Bool}
def reads_rt_tools_change_detaches_parked():
  {==}

def bend_tools_change_detaches_parked() -> BendLaw:
  BendLaw{"tools_change_detaches_parked", BLawForVal{BQ1{}, "cc", "Bool", BLawForVal{BQ1{}, "sc", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_tool_resolution", [], BTMore{Em{}, BCon{"K.MixAllParked", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"cc"}, BTOne{Sp{1n}, BVar{"sc"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ResDetachFirst", BTNil{}}, Sp{1n}, Sp{1n}, "K.ToolResAction", Em{}}}}}}

law text_bend_tools_change_detaches_parked:
  {show_bend(bend_tools_change_detaches_parked()) == "law tools_change_detaches_parked:\n  for cc: Bool\n  for sc: Bool\n  {K.decide_tool_resolution(K.MixAllParked{}, True{}, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}" : String}
def text_bend_tools_change_detaches_parked():
  {==}

law reads_bend_tools_change_detaches_parked:
  {is_bend_law(bend_tools_change_detaches_parked()) == True{} : Bool}
def reads_bend_tools_change_detaches_parked():
  {==}

law from_rattle_tools_change_detaches_parked:
  for +ops: Ops
  for proved: says_rt(ops, rt_tools_change_detaches_parked(), Nil{}, True{})
  says_bend(ops, bend_tools_change_detaches_parked(), False{})
def from_rattle_tools_change_detaches_parked(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_tools_change_detaches_parked:
  for +ops: Ops
  for given: says_bend(ops, bend_tools_change_detaches_parked(), True{})
  says_rt(ops, rt_tools_change_detaches_parked(), Nil{}, False{})
def to_rattle_tools_change_detaches_parked(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_tools_change_detaches_parked:
  for proved: says_rt(real_ops(), rt_tools_change_detaches_parked(), Nil{}, True{})
  for cc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, True{}, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}
def real_from_rattle_tools_change_detaches_parked(proved, cc, sc):
  from_rattle_tools_change_detaches_parked(real_ops(), proved, cc, sc)

law real_to_rattle_tools_change_detaches_parked:
  for given: @cc: Bool -> @sc: Bool -> {K.decide_tool_resolution(K.MixAllParked{}, True{}, cc, sc) == K.ResDetachFirst{} : K.ToolResAction}
  says_rt(real_ops(), rt_tools_change_detaches_parked(), Nil{}, False{})
def real_to_rattle_tools_change_detaches_parked(given):
  to_rattle_tools_change_detaches_parked(real_ops(), cc => sc => given(cc, sc))

# --- controls_change_detaches_parked ---
def rt_controls_change_detaches_parked() -> RtLaw:
  RtLaw{"controls_change_detaches_parked", None{}, LFor{["tc", "sc"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_tool_resolution"}, Nm{"MixAllParked"}}, Nm{"tc"}}, Nm{"true"}}, Nm{"sc"}}, Nm{"ResDetachFirst"}}}}}

law text_rt_controls_change_detaches_parked:
  {show_rt(rt_controls_change_detaches_parked()) == law_text(laws_in(laws_rt()), "controls_change_detaches_parked") : String}
def text_rt_controls_change_detaches_parked():
  {==}

law reads_rt_controls_change_detaches_parked:
  {is_rt_law(rt_controls_change_detaches_parked()) == True{} : Bool}
def reads_rt_controls_change_detaches_parked():
  {==}

def bend_controls_change_detaches_parked() -> BendLaw:
  BendLaw{"controls_change_detaches_parked", BLawForVal{BQ1{}, "tc", "Bool", BLawForVal{BQ1{}, "sc", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_tool_resolution", [], BTMore{Em{}, BCon{"K.MixAllParked", BTNil{}}, BTMore{Sp{1n}, BVar{"tc"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"sc"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ResDetachFirst", BTNil{}}, Sp{1n}, Sp{1n}, "K.ToolResAction", Em{}}}}}}

law text_bend_controls_change_detaches_parked:
  {show_bend(bend_controls_change_detaches_parked()) == "law controls_change_detaches_parked:\n  for tc: Bool\n  for sc: Bool\n  {K.decide_tool_resolution(K.MixAllParked{}, tc, True{}, sc) == K.ResDetachFirst{} : K.ToolResAction}" : String}
def text_bend_controls_change_detaches_parked():
  {==}

law reads_bend_controls_change_detaches_parked:
  {is_bend_law(bend_controls_change_detaches_parked()) == True{} : Bool}
def reads_bend_controls_change_detaches_parked():
  {==}

law from_rattle_controls_change_detaches_parked:
  for +ops: Ops
  for proved: says_rt(ops, rt_controls_change_detaches_parked(), Nil{}, True{})
  says_bend(ops, bend_controls_change_detaches_parked(), False{})
def from_rattle_controls_change_detaches_parked(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_controls_change_detaches_parked:
  for +ops: Ops
  for given: says_bend(ops, bend_controls_change_detaches_parked(), True{})
  says_rt(ops, rt_controls_change_detaches_parked(), Nil{}, False{})
def to_rattle_controls_change_detaches_parked(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_controls_change_detaches_parked:
  for proved: says_rt(real_ops(), rt_controls_change_detaches_parked(), Nil{}, True{})
  for tc: Bool
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, tc, True{}, sc) == K.ResDetachFirst{} : K.ToolResAction}
def real_from_rattle_controls_change_detaches_parked(proved, tc, sc):
  from_rattle_controls_change_detaches_parked(real_ops(), proved, tc, sc)

law real_to_rattle_controls_change_detaches_parked:
  for given: @tc: Bool -> @sc: Bool -> {K.decide_tool_resolution(K.MixAllParked{}, tc, True{}, sc) == K.ResDetachFirst{} : K.ToolResAction}
  says_rt(real_ops(), rt_controls_change_detaches_parked(), Nil{}, False{})
def real_to_rattle_controls_change_detaches_parked(given):
  to_rattle_controls_change_detaches_parked(real_ops(), tc => sc => given(tc, sc))

# --- system_prompt_alone_keeps_parked ---
def rt_system_prompt_alone_keeps_parked() -> RtLaw:
  RtLaw{"system_prompt_alone_keeps_parked", None{}, LFor{["sc"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_tool_resolution"}, Nm{"MixAllParked"}}, Nm{"false"}}, Nm{"false"}}, Nm{"sc"}}, Nm{"ResReplyParked"}}}}}

law text_rt_system_prompt_alone_keeps_parked:
  {show_rt(rt_system_prompt_alone_keeps_parked()) == law_text(laws_in(laws_rt()), "system_prompt_alone_keeps_parked") : String}
def text_rt_system_prompt_alone_keeps_parked():
  {==}

law reads_rt_system_prompt_alone_keeps_parked:
  {is_rt_law(rt_system_prompt_alone_keeps_parked()) == True{} : Bool}
def reads_rt_system_prompt_alone_keeps_parked():
  {==}

def bend_system_prompt_alone_keeps_parked() -> BendLaw:
  BendLaw{"system_prompt_alone_keeps_parked", BLawForVal{BQ1{}, "sc", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_tool_resolution", [], BTMore{Em{}, BCon{"K.MixAllParked", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BVar{"sc"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ResReplyParked", BTNil{}}, Sp{1n}, Sp{1n}, "K.ToolResAction", Em{}}}}}

law text_bend_system_prompt_alone_keeps_parked:
  {show_bend(bend_system_prompt_alone_keeps_parked()) == "law system_prompt_alone_keeps_parked:\n  for sc: Bool\n  {K.decide_tool_resolution(K.MixAllParked{}, False{}, False{}, sc) == K.ResReplyParked{} : K.ToolResAction}" : String}
def text_bend_system_prompt_alone_keeps_parked():
  {==}

law reads_bend_system_prompt_alone_keeps_parked:
  {is_bend_law(bend_system_prompt_alone_keeps_parked()) == True{} : Bool}
def reads_bend_system_prompt_alone_keeps_parked():
  {==}

law from_rattle_system_prompt_alone_keeps_parked:
  for +ops: Ops
  for proved: says_rt(ops, rt_system_prompt_alone_keeps_parked(), Nil{}, True{})
  says_bend(ops, bend_system_prompt_alone_keeps_parked(), False{})
def from_rattle_system_prompt_alone_keeps_parked(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_system_prompt_alone_keeps_parked:
  for +ops: Ops
  for given: says_bend(ops, bend_system_prompt_alone_keeps_parked(), True{})
  says_rt(ops, rt_system_prompt_alone_keeps_parked(), Nil{}, False{})
def to_rattle_system_prompt_alone_keeps_parked(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_system_prompt_alone_keeps_parked:
  for proved: says_rt(real_ops(), rt_system_prompt_alone_keeps_parked(), Nil{}, True{})
  for sc: Bool
  {K.decide_tool_resolution(K.MixAllParked{}, False{}, False{}, sc) == K.ResReplyParked{} : K.ToolResAction}
def real_from_rattle_system_prompt_alone_keeps_parked(proved, sc):
  from_rattle_system_prompt_alone_keeps_parked(real_ops(), proved, sc)

law real_to_rattle_system_prompt_alone_keeps_parked:
  for given: @sc: Bool -> {K.decide_tool_resolution(K.MixAllParked{}, False{}, False{}, sc) == K.ResReplyParked{} : K.ToolResAction}
  says_rt(real_ops(), rt_system_prompt_alone_keeps_parked(), Nil{}, False{})
def real_to_rattle_system_prompt_alone_keeps_parked(given):
  to_rattle_system_prompt_alone_keeps_parked(real_ops(), sc => given(sc))

# --- abort_mid_detach_stays_private ---
def rt_abort_mid_detach_stays_private() -> RtLaw:
  RtLaw{"abort_mid_detach_stays_private", None{}, LFor{["aborted"], "Bool", LClaim{CEq{Ap{Nm{"call_is_detached_visible"}, Pa{Ap{Ap{Nm{"step_call_state"}, Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted"}}}}, Nm{"EvAbort"}}}}, Nm{"false"}}}}}

law text_rt_abort_mid_detach_stays_private:
  {show_rt(rt_abort_mid_detach_stays_private()) == law_text(laws_in(laws_rt()), "abort_mid_detach_stays_private") : String}
def text_rt_abort_mid_detach_stays_private():
  {==}

law reads_rt_abort_mid_detach_stays_private:
  {is_rt_law(rt_abort_mid_detach_stays_private()) == True{} : Bool}
def reads_rt_abort_mid_detach_stays_private():
  {==}

def bend_abort_mid_detach_stays_private() -> BendLaw:
  BendLaw{"abort_mid_detach_stays_private", BLawForVal{BQ1{}, "aborted", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.call_is_detached_visible", [], BTOne{Em{}, BCall{"K.step_call_state", [], BTMore{Em{}, BCon{"K.CallDetaching", BTOne{Em{}, BVar{"aborted"}}}, BTOne{Sp{1n}, BCon{"K.EvAbort", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}

law text_bend_abort_mid_detach_stays_private:
  {show_bend(bend_abort_mid_detach_stays_private()) == "law abort_mid_detach_stays_private:\n  for aborted: Bool\n  {K.call_is_detached_visible(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{})) == False{} : Bool}" : String}
def text_bend_abort_mid_detach_stays_private():
  {==}

law reads_bend_abort_mid_detach_stays_private:
  {is_bend_law(bend_abort_mid_detach_stays_private()) == True{} : Bool}
def reads_bend_abort_mid_detach_stays_private():
  {==}

law from_rattle_abort_mid_detach_stays_private:
  for +ops: Ops
  for proved: says_rt(ops, rt_abort_mid_detach_stays_private(), Nil{}, True{})
  says_bend(ops, bend_abort_mid_detach_stays_private(), False{})
def from_rattle_abort_mid_detach_stays_private(ops, proved):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_abort_mid_detach_stays_private:
  for +ops: Ops
  for given: says_bend(ops, bend_abort_mid_detach_stays_private(), True{})
  says_rt(ops, rt_abort_mid_detach_stays_private(), Nil{}, False{})
def to_rattle_abort_mid_detach_stays_private(ops, given):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_abort_mid_detach_stays_private:
  for proved: says_rt(real_ops(), rt_abort_mid_detach_stays_private(), Nil{}, True{})
  for aborted: Bool
  {K.call_is_detached_visible(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{})) == False{} : Bool}
def real_from_rattle_abort_mid_detach_stays_private(proved, aborted):
  from_rattle_abort_mid_detach_stays_private(real_ops(), proved, aborted)

law real_to_rattle_abort_mid_detach_stays_private:
  for given: @aborted: Bool -> {K.call_is_detached_visible(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{})) == False{} : Bool}
  says_rt(real_ops(), rt_abort_mid_detach_stays_private(), Nil{}, False{})
def real_to_rattle_abort_mid_detach_stays_private(given):
  to_rattle_abort_mid_detach_stays_private(real_ops(), aborted => given(aborted))

# --- finish_detach_publishes_aborted ---
def rt_finish_detach_publishes_aborted() -> RtLaw:
  RtLaw{"finish_detach_publishes_aborted", None{}, LFor{["aborted"], "Bool", LClaim{CEq{Ap{Ap{Nm{"step_call_state"}, Pa{Ap{Ap{Nm{"step_call_state"}, Pa{Ap{Nm{"CallDetaching"}, Nm{"aborted"}}}}, Nm{"EvAbort"}}}}, Nm{"EvFinishDetach"}}, Nm{"CallAborted"}}}}}

law text_rt_finish_detach_publishes_aborted:
  {show_rt(rt_finish_detach_publishes_aborted()) == law_text(laws_in(laws_rt()), "finish_detach_publishes_aborted") : String}
def text_rt_finish_detach_publishes_aborted():
  {==}

law reads_rt_finish_detach_publishes_aborted:
  {is_rt_law(rt_finish_detach_publishes_aborted()) == True{} : Bool}
def reads_rt_finish_detach_publishes_aborted():
  {==}

def bend_finish_detach_publishes_aborted() -> BendLaw:
  BendLaw{"finish_detach_publishes_aborted", BLawForVal{BQ1{}, "aborted", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.step_call_state", [], BTMore{Em{}, BCall{"K.step_call_state", [], BTMore{Em{}, BCon{"K.CallDetaching", BTOne{Em{}, BVar{"aborted"}}}, BTOne{Sp{1n}, BCon{"K.EvAbort", BTNil{}}}}}, BTOne{Sp{1n}, BCon{"K.EvFinishDetach", BTNil{}}}}}, Sp{1n}, Sp{1n}, BCon{"K.CallAborted", BTNil{}}, Sp{1n}, Sp{1n}, "K.CallState", Em{}}}}}

law text_bend_finish_detach_publishes_aborted:
  {show_bend(bend_finish_detach_publishes_aborted()) == "law finish_detach_publishes_aborted:\n  for aborted: Bool\n  {K.step_call_state(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{}), K.EvFinishDetach{}) == K.CallAborted{} : K.CallState}" : String}
def text_bend_finish_detach_publishes_aborted():
  {==}

law reads_bend_finish_detach_publishes_aborted:
  {is_bend_law(bend_finish_detach_publishes_aborted()) == True{} : Bool}
def reads_bend_finish_detach_publishes_aborted():
  {==}

law from_rattle_finish_detach_publishes_aborted:
  for +ops: Ops
  for proved: says_rt(ops, rt_finish_detach_publishes_aborted(), Nil{}, True{})
  says_bend(ops, bend_finish_detach_publishes_aborted(), False{})
def from_rattle_finish_detach_publishes_aborted(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_finish_detach_publishes_aborted:
  for +ops: Ops
  for given: says_bend(ops, bend_finish_detach_publishes_aborted(), True{})
  says_rt(ops, rt_finish_detach_publishes_aborted(), Nil{}, False{})
def to_rattle_finish_detach_publishes_aborted(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_finish_detach_publishes_aborted:
  for proved: says_rt(real_ops(), rt_finish_detach_publishes_aborted(), Nil{}, True{})
  for aborted: Bool
  {K.step_call_state(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{}), K.EvFinishDetach{}) == K.CallAborted{} : K.CallState}
def real_from_rattle_finish_detach_publishes_aborted(proved, aborted):
  from_rattle_finish_detach_publishes_aborted(real_ops(), proved, aborted)

law real_to_rattle_finish_detach_publishes_aborted:
  for given: @aborted: Bool -> {K.step_call_state(K.step_call_state(K.CallDetaching{aborted}, K.EvAbort{}), K.EvFinishDetach{}) == K.CallAborted{} : K.CallState}
  says_rt(real_ops(), rt_finish_detach_publishes_aborted(), Nil{}, False{})
def real_to_rattle_finish_detach_publishes_aborted(given):
  to_rattle_finish_detach_publishes_aborted(real_ops(), aborted => given(aborted))

# --- finish_detach_publishes_detached ---
def rt_finish_detach_publishes_detached() -> RtLaw:
  RtLaw{"finish_detach_publishes_detached", None{}, LClaim{CEq{Ap{Ap{Nm{"step_call_state"}, Pa{Ap{Nm{"CallDetaching"}, Nm{"false"}}}}, Nm{"EvFinishDetach"}}, Nm{"CallDetached"}}}}

law text_rt_finish_detach_publishes_detached:
  {show_rt(rt_finish_detach_publishes_detached()) == law_text(laws_in(laws_rt()), "finish_detach_publishes_detached") : String}
def text_rt_finish_detach_publishes_detached():
  {==}

law reads_rt_finish_detach_publishes_detached:
  {is_rt_law(rt_finish_detach_publishes_detached()) == True{} : Bool}
def reads_rt_finish_detach_publishes_detached():
  {==}

def bend_finish_detach_publishes_detached() -> BendLaw:
  BendLaw{"finish_detach_publishes_detached", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.step_call_state", [], BTMore{Em{}, BCon{"K.CallDetaching", BTOne{Em{}, BCon{"False", BTNil{}}}}, BTOne{Sp{1n}, BCon{"K.EvFinishDetach", BTNil{}}}}}, Sp{1n}, Sp{1n}, BCon{"K.CallDetached", BTNil{}}, Sp{1n}, Sp{1n}, "K.CallState", Em{}}}}

law text_bend_finish_detach_publishes_detached:
  {show_bend(bend_finish_detach_publishes_detached()) == "law finish_detach_publishes_detached:\n  {K.step_call_state(K.CallDetaching{False{}}, K.EvFinishDetach{}) == K.CallDetached{} : K.CallState}" : String}
def text_bend_finish_detach_publishes_detached():
  {==}

law reads_bend_finish_detach_publishes_detached:
  {is_bend_law(bend_finish_detach_publishes_detached()) == True{} : Bool}
def reads_bend_finish_detach_publishes_detached():
  {==}

law from_rattle_finish_detach_publishes_detached:
  for +ops: Ops
  for proved: says_rt(ops, rt_finish_detach_publishes_detached(), Nil{}, True{})
  says_bend(ops, bend_finish_detach_publishes_detached(), False{})
def from_rattle_finish_detach_publishes_detached(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          proved

law to_rattle_finish_detach_publishes_detached:
  for +ops: Ops
  for given: says_bend(ops, bend_finish_detach_publishes_detached(), True{})
  says_rt(ops, rt_finish_detach_publishes_detached(), Nil{}, False{})
def to_rattle_finish_detach_publishes_detached(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          given

law real_from_rattle_finish_detach_publishes_detached:
  for proved: says_rt(real_ops(), rt_finish_detach_publishes_detached(), Nil{}, True{})
  {K.step_call_state(K.CallDetaching{False{}}, K.EvFinishDetach{}) == K.CallDetached{} : K.CallState}
def real_from_rattle_finish_detach_publishes_detached(proved):
  from_rattle_finish_detach_publishes_detached(real_ops(), proved)

law real_to_rattle_finish_detach_publishes_detached:
  for given: {K.step_call_state(K.CallDetaching{False{}}, K.EvFinishDetach{}) == K.CallDetached{} : K.CallState}
  says_rt(real_ops(), rt_finish_detach_publishes_detached(), Nil{}, False{})
def real_to_rattle_finish_detach_publishes_detached(given):
  to_rattle_finish_detach_publishes_detached(real_ops(), given)

# --- compaction_blocks_binding ---
def rt_compaction_blocks_binding() -> RtLaw:
  RtLaw{"compaction_blocks_binding", None{}, LFor{["rest"], "BranchList", LClaim{CEq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrCompaction"}}, Nm{"rest"}}}}, Nm{"BindNone"}}}}}

law text_rt_compaction_blocks_binding:
  {show_rt(rt_compaction_blocks_binding()) == law_text(laws_in(laws_rt()), "compaction_blocks_binding") : String}
def text_rt_compaction_blocks_binding():
  {==}

law reads_rt_compaction_blocks_binding:
  {is_rt_law(rt_compaction_blocks_binding()) == True{} : Bool}
def reads_rt_compaction_blocks_binding():
  {==}

def bend_compaction_blocks_binding() -> BendLaw:
  BendLaw{"compaction_blocks_binding", BLawForVal{BQ1{}, "rest", "K.BranchList", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.scan_newest_binding", [], BTOne{Em{}, BCon{"K.BranchCons", BTMore{Em{}, BCon{"K.BrCompaction", BTNil{}}, BTOne{Sp{1n}, BVar{"rest"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.BindNone", BTNil{}}, Sp{1n}, Sp{1n}, "K.BindLookup", Em{}}}}}

law text_bend_compaction_blocks_binding:
  {show_bend(bend_compaction_blocks_binding()) == "law compaction_blocks_binding:\n  for rest: K.BranchList\n  {K.scan_newest_binding(K.BranchCons{K.BrCompaction{}, rest}) == K.BindNone{} : K.BindLookup}" : String}
def text_bend_compaction_blocks_binding():
  {==}

law reads_bend_compaction_blocks_binding:
  {is_bend_law(bend_compaction_blocks_binding()) == True{} : Bool}
def reads_bend_compaction_blocks_binding():
  {==}

law from_rattle_compaction_blocks_binding:
  for +ops: Ops
  for proved: says_rt(ops, rt_compaction_blocks_binding(), Nil{}, True{})
  says_bend(ops, bend_compaction_blocks_binding(), False{})
def from_rattle_compaction_blocks_binding(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_compaction_blocks_binding:
  for +ops: Ops
  for given: says_bend(ops, bend_compaction_blocks_binding(), True{})
  says_rt(ops, rt_compaction_blocks_binding(), Nil{}, False{})
def to_rattle_compaction_blocks_binding(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_compaction_blocks_binding:
  for proved: says_rt(real_ops(), rt_compaction_blocks_binding(), Nil{}, True{})
  for rest: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrCompaction{}, rest}) == K.BindNone{} : K.BindLookup}
def real_from_rattle_compaction_blocks_binding(proved, rest):
  from_rattle_compaction_blocks_binding(real_ops(), proved, rest)

law real_to_rattle_compaction_blocks_binding:
  for given: @rest: K.BranchList -> {K.scan_newest_binding(K.BranchCons{K.BrCompaction{}, rest}) == K.BindNone{} : K.BindLookup}
  says_rt(real_ops(), rt_compaction_blocks_binding(), Nil{}, False{})
def real_to_rattle_compaction_blocks_binding(given):
  to_rattle_compaction_blocks_binding(real_ops(), rest => given(rest))

# --- corrupt_binding_fails_closed ---
def rt_corrupt_binding_fails_closed() -> RtLaw:
  RtLaw{"corrupt_binding_fails_closed", None{}, LFor{["rest"], "BranchList", LClaim{CEq{Ap{Nm{"scan_newest_binding"}, Pa{Ap{Ap{Nm{"BranchCons"}, Nm{"BrBindingCorrupt"}}, Nm{"rest"}}}}, Nm{"BindNone"}}}}}

law text_rt_corrupt_binding_fails_closed:
  {show_rt(rt_corrupt_binding_fails_closed()) == law_text(laws_in(laws_rt()), "corrupt_binding_fails_closed") : String}
def text_rt_corrupt_binding_fails_closed():
  {==}

law reads_rt_corrupt_binding_fails_closed:
  {is_rt_law(rt_corrupt_binding_fails_closed()) == True{} : Bool}
def reads_rt_corrupt_binding_fails_closed():
  {==}

def bend_corrupt_binding_fails_closed() -> BendLaw:
  BendLaw{"corrupt_binding_fails_closed", BLawForVal{BQ1{}, "rest", "K.BranchList", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.scan_newest_binding", [], BTOne{Em{}, BCon{"K.BranchCons", BTMore{Em{}, BCon{"K.BrBindingCorrupt", BTNil{}}, BTOne{Sp{1n}, BVar{"rest"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.BindNone", BTNil{}}, Sp{1n}, Sp{1n}, "K.BindLookup", Em{}}}}}

law text_bend_corrupt_binding_fails_closed:
  {show_bend(bend_corrupt_binding_fails_closed()) == "law corrupt_binding_fails_closed:\n  for rest: K.BranchList\n  {K.scan_newest_binding(K.BranchCons{K.BrBindingCorrupt{}, rest}) == K.BindNone{} : K.BindLookup}" : String}
def text_bend_corrupt_binding_fails_closed():
  {==}

law reads_bend_corrupt_binding_fails_closed:
  {is_bend_law(bend_corrupt_binding_fails_closed()) == True{} : Bool}
def reads_bend_corrupt_binding_fails_closed():
  {==}

law from_rattle_corrupt_binding_fails_closed:
  for +ops: Ops
  for proved: says_rt(ops, rt_corrupt_binding_fails_closed(), Nil{}, True{})
  says_bend(ops, bend_corrupt_binding_fails_closed(), False{})
def from_rattle_corrupt_binding_fails_closed(ops, proved):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_corrupt_binding_fails_closed:
  for +ops: Ops
  for given: says_bend(ops, bend_corrupt_binding_fails_closed(), True{})
  says_rt(ops, rt_corrupt_binding_fails_closed(), Nil{}, False{})
def to_rattle_corrupt_binding_fails_closed(ops, given):
  match ops:
    case Ops{_, _, _, g3}:
      match g3:
        case OpsG3{_, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_corrupt_binding_fails_closed:
  for proved: says_rt(real_ops(), rt_corrupt_binding_fails_closed(), Nil{}, True{})
  for rest: K.BranchList
  {K.scan_newest_binding(K.BranchCons{K.BrBindingCorrupt{}, rest}) == K.BindNone{} : K.BindLookup}
def real_from_rattle_corrupt_binding_fails_closed(proved, rest):
  from_rattle_corrupt_binding_fails_closed(real_ops(), proved, rest)

law real_to_rattle_corrupt_binding_fails_closed:
  for given: @rest: K.BranchList -> {K.scan_newest_binding(K.BranchCons{K.BrBindingCorrupt{}, rest}) == K.BindNone{} : K.BindLookup}
  says_rt(real_ops(), rt_corrupt_binding_fails_closed(), Nil{}, False{})
def real_to_rattle_corrupt_binding_fails_closed(given):
  to_rattle_corrupt_binding_fails_closed(real_ops(), rest => given(rest))

# --- non_idle_never_evicted ---
def rt_non_idle_never_evicted() -> RtLaw:
  RtLaw{"non_idle_never_evicted", None{}, LFor{["p"], "SessPhase", LFor{["pending"], "Bool", LCond{CEq{Ap{Nm{"is_idle_phase"}, Nm{"p"}}, Nm{"false"}}, LClaim{CEq{Ap{Ap{Nm{"is_evictable"}, Nm{"p"}}, Nm{"pending"}}, Nm{"false"}}}}}}}

law text_rt_non_idle_never_evicted:
  {show_rt(rt_non_idle_never_evicted()) == law_text(laws_in(laws_rt()), "non_idle_never_evicted") : String}
def text_rt_non_idle_never_evicted():
  {==}

law reads_rt_non_idle_never_evicted:
  {is_rt_law(rt_non_idle_never_evicted()) == True{} : Bool}
def reads_rt_non_idle_never_evicted():
  {==}

def bend_non_idle_never_evicted() -> BendLaw:
  BendLaw{"non_idle_never_evicted", BLawForVal{BQ2{}, "p", "K.SessPhase", BLawForVal{BQ1{}, "pending", "Bool", BLawForProp{BQ1{}, "h", BPEq{Em{}, BCall{"is_idle_phase", [], BTOne{Em{}, BVar{"p"}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.is_evictable", [], BTMore{Em{}, BVar{"p"}, BTOne{Sp{1n}, BVar{"pending"}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_non_idle_never_evicted:
  {show_bend(bend_non_idle_never_evicted()) == "law non_idle_never_evicted:\n  for +p: K.SessPhase\n  for pending: Bool\n  for h: {is_idle_phase(p) == False{} : Bool}\n  {K.is_evictable(p, pending) == False{} : Bool}" : String}
def text_bend_non_idle_never_evicted():
  {==}

law reads_bend_non_idle_never_evicted:
  {is_bend_law(bend_non_idle_never_evicted()) == True{} : Bool}
def reads_bend_non_idle_never_evicted():
  {==}

law from_rattle_non_idle_never_evicted:
  for +ops: Ops
  for proved: says_rt(ops, rt_non_idle_never_evicted(), Nil{}, True{})
  says_bend(ops, bend_non_idle_never_evicted(), False{})
def from_rattle_non_idle_never_evicted(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_non_idle_never_evicted:
  for +ops: Ops
  for given: says_bend(ops, bend_non_idle_never_evicted(), True{})
  says_rt(ops, rt_non_idle_never_evicted(), Nil{}, False{})
def to_rattle_non_idle_never_evicted(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_non_idle_never_evicted:
  for proved: says_rt(real_ops(), rt_non_idle_never_evicted(), Nil{}, True{})
  for +p: K.SessPhase
  for pending: Bool
  for h: {L.is_idle_phase(p) == False{} : Bool}
  {K.is_evictable(p, pending) == False{} : Bool}
def real_from_rattle_non_idle_never_evicted(proved, p, pending, h):
  from_rattle_non_idle_never_evicted(real_ops(), proved, p, pending, h)

law real_to_rattle_non_idle_never_evicted:
  for given: @+p: K.SessPhase -> @pending: Bool -> @h: {L.is_idle_phase(p) == False{} : Bool} -> {K.is_evictable(p, pending) == False{} : Bool}
  says_rt(real_ops(), rt_non_idle_never_evicted(), Nil{}, False{})
def real_to_rattle_non_idle_never_evicted(given):
  to_rattle_non_idle_never_evicted(real_ops(), p => pending => h => given(p, pending, h))

# --- remove_gen_mismatch_preserves ---
def rt_remove_gen_mismatch_preserves() -> RtLaw:
  RtLaw{"remove_gen_mismatch_preserves", None{}, LFor{["exp", "gap"], "ℕ", LFor{["live", "in_use"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_remove"}, Nm{"exp"}}, Pa{Op{"+", Nm{"exp"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"live"}}, Nm{"in_use"}}, Nm{"PreserveGenMismatch"}}}}}}

law text_rt_remove_gen_mismatch_preserves:
  {show_rt(rt_remove_gen_mismatch_preserves()) == law_text(laws_in(laws_rt()), "remove_gen_mismatch_preserves") : String}
def text_rt_remove_gen_mismatch_preserves():
  {==}

law reads_rt_remove_gen_mismatch_preserves:
  {is_rt_law(rt_remove_gen_mismatch_preserves()) == True{} : Bool}
def reads_rt_remove_gen_mismatch_preserves():
  {==}

def bend_remove_gen_mismatch_preserves() -> BendLaw:
  BendLaw{"remove_gen_mismatch_preserves", BLawForVal{BQ2{}, "exp", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "live", "Bool", BLawForVal{BQ1{}, "in_use", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_workspace_remove", [], BTMore{Em{}, BVar{"exp"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"exp"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTMore{Sp{1n}, BVar{"live"}, BTOne{Sp{1n}, BVar{"in_use"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PreserveGenMismatch", BTNil{}}, Sp{1n}, Sp{1n}, "K.CleanupDecision", Em{}}}}}}}}

law text_bend_remove_gen_mismatch_preserves:
  {show_bend(bend_remove_gen_mismatch_preserves()) == "law remove_gen_mismatch_preserves:\n  for +exp: Nat\n  for gap: Nat\n  for live: Bool\n  for in_use: Bool\n  {K.decide_workspace_remove(exp, Nat.add(exp, Nat.add(1n, gap)), live, in_use) == K.PreserveGenMismatch{} : K.CleanupDecision}" : String}
def text_bend_remove_gen_mismatch_preserves():
  {==}

law reads_bend_remove_gen_mismatch_preserves:
  {is_bend_law(bend_remove_gen_mismatch_preserves()) == True{} : Bool}
def reads_bend_remove_gen_mismatch_preserves():
  {==}

law from_rattle_remove_gen_mismatch_preserves:
  for +ops: Ops
  for proved: says_rt(ops, rt_remove_gen_mismatch_preserves(), Nil{}, True{})
  says_bend(ops, bend_remove_gen_mismatch_preserves(), False{})
def from_rattle_remove_gen_mismatch_preserves(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_remove_gen_mismatch_preserves:
  for +ops: Ops
  for given: says_bend(ops, bend_remove_gen_mismatch_preserves(), True{})
  says_rt(ops, rt_remove_gen_mismatch_preserves(), Nil{}, False{})
def to_rattle_remove_gen_mismatch_preserves(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_remove_gen_mismatch_preserves:
  for proved: says_rt(real_ops(), rt_remove_gen_mismatch_preserves(), Nil{}, True{})
  for +exp: Nat
  for gap: Nat
  for live: Bool
  for in_use: Bool
  {K.decide_workspace_remove(exp, Nat.add(exp, Nat.add(1n, gap)), live, in_use) == K.PreserveGenMismatch{} : K.CleanupDecision}
def real_from_rattle_remove_gen_mismatch_preserves(proved, exp, gap, live, in_use):
  from_rattle_remove_gen_mismatch_preserves(real_ops(), proved, exp, gap, live, in_use)

law real_to_rattle_remove_gen_mismatch_preserves:
  for given: @+exp: Nat -> @gap: Nat -> @live: Bool -> @in_use: Bool -> {K.decide_workspace_remove(exp, Nat.add(exp, Nat.add(1n, gap)), live, in_use) == K.PreserveGenMismatch{} : K.CleanupDecision}
  says_rt(real_ops(), rt_remove_gen_mismatch_preserves(), Nil{}, False{})
def real_to_rattle_remove_gen_mismatch_preserves(given):
  to_rattle_remove_gen_mismatch_preserves(real_ops(), exp => gap => live => in_use => given(exp, gap, live, in_use))

# --- remove_live_owner_preserves ---
def rt_remove_live_owner_preserves() -> RtLaw:
  RtLaw{"remove_live_owner_preserves", None{}, LFor{["gen"], "ℕ", LFor{["in_use"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_remove"}, Nm{"gen"}}, Nm{"gen"}}, Nm{"true"}}, Nm{"in_use"}}, Nm{"PreserveLiveOwner"}}}}}}

law text_rt_remove_live_owner_preserves:
  {show_rt(rt_remove_live_owner_preserves()) == law_text(laws_in(laws_rt()), "remove_live_owner_preserves") : String}
def text_rt_remove_live_owner_preserves():
  {==}

law reads_rt_remove_live_owner_preserves:
  {is_rt_law(rt_remove_live_owner_preserves()) == True{} : Bool}
def reads_rt_remove_live_owner_preserves():
  {==}

def bend_remove_live_owner_preserves() -> BendLaw:
  BendLaw{"remove_live_owner_preserves", BLawForVal{BQ2{}, "gen", "Nat", BLawForVal{BQ1{}, "in_use", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_workspace_remove", [], BTMore{Em{}, BVar{"gen"}, BTMore{Sp{1n}, BVar{"gen"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"in_use"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PreserveLiveOwner", BTNil{}}, Sp{1n}, Sp{1n}, "K.CleanupDecision", Em{}}}}}}

law text_bend_remove_live_owner_preserves:
  {show_bend(bend_remove_live_owner_preserves()) == "law remove_live_owner_preserves:\n  for +gen: Nat\n  for in_use: Bool\n  {K.decide_workspace_remove(gen, gen, True{}, in_use) == K.PreserveLiveOwner{} : K.CleanupDecision}" : String}
def text_bend_remove_live_owner_preserves():
  {==}

law reads_bend_remove_live_owner_preserves:
  {is_bend_law(bend_remove_live_owner_preserves()) == True{} : Bool}
def reads_bend_remove_live_owner_preserves():
  {==}

law from_rattle_remove_live_owner_preserves:
  for +ops: Ops
  for proved: says_rt(ops, rt_remove_live_owner_preserves(), Nil{}, True{})
  says_bend(ops, bend_remove_live_owner_preserves(), False{})
def from_rattle_remove_live_owner_preserves(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_remove_live_owner_preserves:
  for +ops: Ops
  for given: says_bend(ops, bend_remove_live_owner_preserves(), True{})
  says_rt(ops, rt_remove_live_owner_preserves(), Nil{}, False{})
def to_rattle_remove_live_owner_preserves(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_remove_live_owner_preserves:
  for proved: says_rt(real_ops(), rt_remove_live_owner_preserves(), Nil{}, True{})
  for +gen: Nat
  for in_use: Bool
  {K.decide_workspace_remove(gen, gen, True{}, in_use) == K.PreserveLiveOwner{} : K.CleanupDecision}
def real_from_rattle_remove_live_owner_preserves(proved, gen, in_use):
  from_rattle_remove_live_owner_preserves(real_ops(), proved, gen, in_use)

law real_to_rattle_remove_live_owner_preserves:
  for given: @+gen: Nat -> @in_use: Bool -> {K.decide_workspace_remove(gen, gen, True{}, in_use) == K.PreserveLiveOwner{} : K.CleanupDecision}
  says_rt(real_ops(), rt_remove_live_owner_preserves(), Nil{}, False{})
def real_to_rattle_remove_live_owner_preserves(given):
  to_rattle_remove_live_owner_preserves(real_ops(), gen => in_use => given(gen, in_use))

# --- prune_gen_mismatch_preserves ---
def rt_prune_gen_mismatch_preserves() -> RtLaw:
  RtLaw{"prune_gen_mismatch_preserves", None{}, LFor{["exp", "gap"], "ℕ", LFor{["live", "expired"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_prune"}, Nm{"exp"}}, Pa{Op{"+", Nm{"exp"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"live"}}, Nm{"expired"}}, Nm{"PreserveGenMismatch"}}}}}}

law text_rt_prune_gen_mismatch_preserves:
  {show_rt(rt_prune_gen_mismatch_preserves()) == law_text(laws_in(laws_rt()), "prune_gen_mismatch_preserves") : String}
def text_rt_prune_gen_mismatch_preserves():
  {==}

law reads_rt_prune_gen_mismatch_preserves:
  {is_rt_law(rt_prune_gen_mismatch_preserves()) == True{} : Bool}
def reads_rt_prune_gen_mismatch_preserves():
  {==}

def bend_prune_gen_mismatch_preserves() -> BendLaw:
  BendLaw{"prune_gen_mismatch_preserves", BLawForVal{BQ2{}, "exp", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "live", "Bool", BLawForVal{BQ1{}, "expired", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_workspace_prune", [], BTMore{Em{}, BVar{"exp"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"exp"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTMore{Sp{1n}, BVar{"live"}, BTOne{Sp{1n}, BVar{"expired"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PreserveGenMismatch", BTNil{}}, Sp{1n}, Sp{1n}, "K.CleanupDecision", Em{}}}}}}}}

law text_bend_prune_gen_mismatch_preserves:
  {show_bend(bend_prune_gen_mismatch_preserves()) == "law prune_gen_mismatch_preserves:\n  for +exp: Nat\n  for gap: Nat\n  for live: Bool\n  for expired: Bool\n  {K.decide_workspace_prune(exp, Nat.add(exp, Nat.add(1n, gap)), live, expired) == K.PreserveGenMismatch{} : K.CleanupDecision}" : String}
def text_bend_prune_gen_mismatch_preserves():
  {==}

law reads_bend_prune_gen_mismatch_preserves:
  {is_bend_law(bend_prune_gen_mismatch_preserves()) == True{} : Bool}
def reads_bend_prune_gen_mismatch_preserves():
  {==}

law from_rattle_prune_gen_mismatch_preserves:
  for +ops: Ops
  for proved: says_rt(ops, rt_prune_gen_mismatch_preserves(), Nil{}, True{})
  says_bend(ops, bend_prune_gen_mismatch_preserves(), False{})
def from_rattle_prune_gen_mismatch_preserves(ops, proved):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_prune_gen_mismatch_preserves:
  for +ops: Ops
  for given: says_bend(ops, bend_prune_gen_mismatch_preserves(), True{})
  says_rt(ops, rt_prune_gen_mismatch_preserves(), Nil{}, False{})
def to_rattle_prune_gen_mismatch_preserves(ops, given):
  match ops:
    case Ops{g0, _, g2, _}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_prune_gen_mismatch_preserves:
  for proved: says_rt(real_ops(), rt_prune_gen_mismatch_preserves(), Nil{}, True{})
  for +exp: Nat
  for gap: Nat
  for live: Bool
  for expired: Bool
  {K.decide_workspace_prune(exp, Nat.add(exp, Nat.add(1n, gap)), live, expired) == K.PreserveGenMismatch{} : K.CleanupDecision}
def real_from_rattle_prune_gen_mismatch_preserves(proved, exp, gap, live, expired):
  from_rattle_prune_gen_mismatch_preserves(real_ops(), proved, exp, gap, live, expired)

law real_to_rattle_prune_gen_mismatch_preserves:
  for given: @+exp: Nat -> @gap: Nat -> @live: Bool -> @expired: Bool -> {K.decide_workspace_prune(exp, Nat.add(exp, Nat.add(1n, gap)), live, expired) == K.PreserveGenMismatch{} : K.CleanupDecision}
  says_rt(real_ops(), rt_prune_gen_mismatch_preserves(), Nil{}, False{})
def real_to_rattle_prune_gen_mismatch_preserves(given):
  to_rattle_prune_gen_mismatch_preserves(real_ops(), exp => gap => live => expired => given(exp, gap, live, expired))

# --- prune_live_owner_preserves ---
def rt_prune_live_owner_preserves() -> RtLaw:
  RtLaw{"prune_live_owner_preserves", None{}, LFor{["gen"], "ℕ", LFor{["expired"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"decide_workspace_prune"}, Nm{"gen"}}, Nm{"gen"}}, Nm{"true"}}, Nm{"expired"}}, Nm{"PreserveLiveOwner"}}}}}}

law text_rt_prune_live_owner_preserves:
  {show_rt(rt_prune_live_owner_preserves()) == law_text(laws_in(laws_rt()), "prune_live_owner_preserves") : String}
def text_rt_prune_live_owner_preserves():
  {==}

law reads_rt_prune_live_owner_preserves:
  {is_rt_law(rt_prune_live_owner_preserves()) == True{} : Bool}
def reads_rt_prune_live_owner_preserves():
  {==}

def bend_prune_live_owner_preserves() -> BendLaw:
  BendLaw{"prune_live_owner_preserves", BLawForVal{BQ2{}, "gen", "Nat", BLawForVal{BQ1{}, "expired", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_workspace_prune", [], BTMore{Em{}, BVar{"gen"}, BTMore{Sp{1n}, BVar{"gen"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"expired"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PreserveLiveOwner", BTNil{}}, Sp{1n}, Sp{1n}, "K.CleanupDecision", Em{}}}}}}

law text_bend_prune_live_owner_preserves:
  {show_bend(bend_prune_live_owner_preserves()) == "law prune_live_owner_preserves:\n  for +gen: Nat\n  for expired: Bool\n  {K.decide_workspace_prune(gen, gen, True{}, expired) == K.PreserveLiveOwner{} : K.CleanupDecision}" : String}
def text_bend_prune_live_owner_preserves():
  {==}

law reads_bend_prune_live_owner_preserves:
  {is_bend_law(bend_prune_live_owner_preserves()) == True{} : Bool}
def reads_bend_prune_live_owner_preserves():
  {==}

law from_rattle_prune_live_owner_preserves:
  for +ops: Ops
  for proved: says_rt(ops, rt_prune_live_owner_preserves(), Nil{}, True{})
  says_bend(ops, bend_prune_live_owner_preserves(), False{})
def from_rattle_prune_live_owner_preserves(ops, proved):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_prune_live_owner_preserves:
  for +ops: Ops
  for given: says_bend(ops, bend_prune_live_owner_preserves(), True{})
  says_rt(ops, rt_prune_live_owner_preserves(), Nil{}, False{})
def to_rattle_prune_live_owner_preserves(ops, given):
  match ops:
    case Ops{_, _, g2, _}:
      match g2:
        case OpsG2{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_prune_live_owner_preserves:
  for proved: says_rt(real_ops(), rt_prune_live_owner_preserves(), Nil{}, True{})
  for +gen: Nat
  for expired: Bool
  {K.decide_workspace_prune(gen, gen, True{}, expired) == K.PreserveLiveOwner{} : K.CleanupDecision}
def real_from_rattle_prune_live_owner_preserves(proved, gen, expired):
  from_rattle_prune_live_owner_preserves(real_ops(), proved, gen, expired)

law real_to_rattle_prune_live_owner_preserves:
  for given: @+gen: Nat -> @expired: Bool -> {K.decide_workspace_prune(gen, gen, True{}, expired) == K.PreserveLiveOwner{} : K.CleanupDecision}
  says_rt(real_ops(), rt_prune_live_owner_preserves(), Nil{}, False{})
def real_to_rattle_prune_live_owner_preserves(given):
  to_rattle_prune_live_owner_preserves(real_ops(), gen => expired => given(gen, expired))

# --- active_lease_blocks_bridge_stop ---
def rt_active_lease_blocks_bridge_stop() -> RtLaw:
  RtLaw{"active_lease_blocks_bridge_stop", None{}, LFor{["running"], "Bool", LFor{["rest"], "ℕ", LFor{["io"], "Bool", LClaim{CEq{Ap{Nm{"decide_bridge_stop_if_idle"}, Pa{Ap{Ap{Ap{Nm{"MkBridgeState"}, Nm{"running"}}, Pa{Op{"+", Nu{"1"}, Nm{"rest"}}}}, Nm{"io"}}}}, Nm{"KeepBridge"}}}}}}}

law text_rt_active_lease_blocks_bridge_stop:
  {show_rt(rt_active_lease_blocks_bridge_stop()) == law_text(laws_in(laws_rt()), "active_lease_blocks_bridge_stop") : String}
def text_rt_active_lease_blocks_bridge_stop():
  {==}

law reads_rt_active_lease_blocks_bridge_stop:
  {is_rt_law(rt_active_lease_blocks_bridge_stop()) == True{} : Bool}
def reads_rt_active_lease_blocks_bridge_stop():
  {==}

def bend_active_lease_blocks_bridge_stop() -> BendLaw:
  BendLaw{"active_lease_blocks_bridge_stop", BLawForVal{BQ1{}, "running", "Bool", BLawForVal{BQ1{}, "rest", "Nat", BLawForVal{BQ1{}, "io", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_bridge_stop_if_idle", [], BTOne{Em{}, BCon{"K.MkBridgeState", BTMore{Em{}, BVar{"running"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"rest"}}}}, BTOne{Sp{1n}, BVar{"io"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.KeepBridge", BTNil{}}, Sp{1n}, Sp{1n}, "K.BridgeStopDecision", Em{}}}}}}}

law text_bend_active_lease_blocks_bridge_stop:
  {show_bend(bend_active_lease_blocks_bridge_stop()) == "law active_lease_blocks_bridge_stop:\n  for running: Bool\n  for rest: Nat\n  for io: Bool\n  {K.decide_bridge_stop_if_idle(K.MkBridgeState{running, Nat.add(1n, rest), io}) == K.KeepBridge{} : K.BridgeStopDecision}" : String}
def text_bend_active_lease_blocks_bridge_stop():
  {==}

law reads_bend_active_lease_blocks_bridge_stop:
  {is_bend_law(bend_active_lease_blocks_bridge_stop()) == True{} : Bool}
def reads_bend_active_lease_blocks_bridge_stop():
  {==}

law from_rattle_active_lease_blocks_bridge_stop:
  for +ops: Ops
  for proved: says_rt(ops, rt_active_lease_blocks_bridge_stop(), Nil{}, True{})
  says_bend(ops, bend_active_lease_blocks_bridge_stop(), False{})
def from_rattle_active_lease_blocks_bridge_stop(ops, proved):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_active_lease_blocks_bridge_stop:
  for +ops: Ops
  for given: says_bend(ops, bend_active_lease_blocks_bridge_stop(), True{})
  says_rt(ops, rt_active_lease_blocks_bridge_stop(), Nil{}, False{})
def to_rattle_active_lease_blocks_bridge_stop(ops, given):
  match ops:
    case Ops{g0, g1, _, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_active_lease_blocks_bridge_stop:
  for proved: says_rt(real_ops(), rt_active_lease_blocks_bridge_stop(), Nil{}, True{})
  for running: Bool
  for rest: Nat
  for io: Bool
  {K.decide_bridge_stop_if_idle(K.MkBridgeState{running, Nat.add(1n, rest), io}) == K.KeepBridge{} : K.BridgeStopDecision}
def real_from_rattle_active_lease_blocks_bridge_stop(proved, running, rest, io):
  from_rattle_active_lease_blocks_bridge_stop(real_ops(), proved, running, rest, io)

law real_to_rattle_active_lease_blocks_bridge_stop:
  for given: @running: Bool -> @rest: Nat -> @io: Bool -> {K.decide_bridge_stop_if_idle(K.MkBridgeState{running, Nat.add(1n, rest), io}) == K.KeepBridge{} : K.BridgeStopDecision}
  says_rt(real_ops(), rt_active_lease_blocks_bridge_stop(), Nil{}, False{})
def real_to_rattle_active_lease_blocks_bridge_stop(given):
  to_rattle_active_lease_blocks_bridge_stop(real_ops(), running => rest => io => given(running, rest, io))

# --- idle_bridge_with_zero_leases_stops ---
def rt_idle_bridge_with_zero_leases_stops() -> RtLaw:
  RtLaw{"idle_bridge_with_zero_leases_stops", None{}, LClaim{CEq{Ap{Nm{"decide_bridge_stop_if_idle"}, Pa{Ap{Ap{Ap{Nm{"MkBridgeState"}, Nm{"true"}}, Nu{"0"}}, Nm{"false"}}}}, Nm{"StopBridge"}}}}

law text_rt_idle_bridge_with_zero_leases_stops:
  {show_rt(rt_idle_bridge_with_zero_leases_stops()) == law_text(laws_in(laws_rt()), "idle_bridge_with_zero_leases_stops") : String}
def text_rt_idle_bridge_with_zero_leases_stops():
  {==}

law reads_rt_idle_bridge_with_zero_leases_stops:
  {is_rt_law(rt_idle_bridge_with_zero_leases_stops()) == True{} : Bool}
def reads_rt_idle_bridge_with_zero_leases_stops():
  {==}

def bend_idle_bridge_with_zero_leases_stops() -> BendLaw:
  BendLaw{"idle_bridge_with_zero_leases_stops", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_bridge_stop_if_idle", [], BTOne{Em{}, BCon{"K.MkBridgeState", BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BNat{"0"}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.StopBridge", BTNil{}}, Sp{1n}, Sp{1n}, "K.BridgeStopDecision", Em{}}}}

law text_bend_idle_bridge_with_zero_leases_stops:
  {show_bend(bend_idle_bridge_with_zero_leases_stops()) == "law idle_bridge_with_zero_leases_stops:\n  {K.decide_bridge_stop_if_idle(K.MkBridgeState{True{}, 0n, False{}}) == K.StopBridge{} : K.BridgeStopDecision}" : String}
def text_bend_idle_bridge_with_zero_leases_stops():
  {==}

law reads_bend_idle_bridge_with_zero_leases_stops:
  {is_bend_law(bend_idle_bridge_with_zero_leases_stops()) == True{} : Bool}
def reads_bend_idle_bridge_with_zero_leases_stops():
  {==}

law from_rattle_idle_bridge_with_zero_leases_stops:
  for +ops: Ops
  for proved: says_rt(ops, rt_idle_bridge_with_zero_leases_stops(), Nil{}, True{})
  says_bend(ops, bend_idle_bridge_with_zero_leases_stops(), False{})
def from_rattle_idle_bridge_with_zero_leases_stops(ops, proved):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_idle_bridge_with_zero_leases_stops:
  for +ops: Ops
  for given: says_bend(ops, bend_idle_bridge_with_zero_leases_stops(), True{})
  says_rt(ops, rt_idle_bridge_with_zero_leases_stops(), Nil{}, False{})
def to_rattle_idle_bridge_with_zero_leases_stops(ops, given):
  match ops:
    case Ops{_, g1, _, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_idle_bridge_with_zero_leases_stops:
  for proved: says_rt(real_ops(), rt_idle_bridge_with_zero_leases_stops(), Nil{}, True{})
  {K.decide_bridge_stop_if_idle(K.MkBridgeState{True{}, 0n, False{}}) == K.StopBridge{} : K.BridgeStopDecision}
def real_from_rattle_idle_bridge_with_zero_leases_stops(proved):
  from_rattle_idle_bridge_with_zero_leases_stops(real_ops(), proved)

law real_to_rattle_idle_bridge_with_zero_leases_stops:
  for given: {K.decide_bridge_stop_if_idle(K.MkBridgeState{True{}, 0n, False{}}) == K.StopBridge{} : K.BridgeStopDecision}
  says_rt(real_ops(), rt_idle_bridge_with_zero_leases_stops(), Nil{}, False{})
def real_to_rattle_idle_bridge_with_zero_leases_stops(given):
  to_rattle_idle_bridge_with_zero_leases_stops(real_ops(), given)

# --- host_shutdown_never_closes_other_owner_gt ---
def rt_host_shutdown_never_closes_other_owner_gt() -> RtLaw:
  RtLaw{"host_shutdown_never_closes_other_owner_gt", None{}, LFor{["reg"], "HostReg", LFor{["sid", "owner", "gap"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Nm{"owner"}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_session_closes_on_shutdown"}, Nm{"reg"}}, Pa{Op{"+", Nm{"owner"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"sid"}}, Nm{"KeepSession"}}}}}}}

law text_rt_host_shutdown_never_closes_other_owner_gt:
  {show_rt(rt_host_shutdown_never_closes_other_owner_gt()) == law_text(laws_in(laws_rt()), "host_shutdown_never_closes_other_owner_gt") : String}
def text_rt_host_shutdown_never_closes_other_owner_gt():
  {==}

law reads_rt_host_shutdown_never_closes_other_owner_gt:
  {is_rt_law(rt_host_shutdown_never_closes_other_owner_gt()) == True{} : Bool}
def reads_rt_host_shutdown_never_closes_other_owner_gt():
  {==}

def bend_host_shutdown_never_closes_other_owner_gt() -> BendLaw:
  BendLaw{"host_shutdown_never_closes_other_owner_gt", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "owner", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_session_closes_on_shutdown", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"owner"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTOne{Sp{1n}, BVar{"sid"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.KeepSession", BTNil{}}, Sp{1n}, Sp{1n}, "K.ShutdownAction", Em{}}}}}}}}}

law text_bend_host_shutdown_never_closes_other_owner_gt:
  {show_bend(bend_host_shutdown_never_closes_other_owner_gt()) == "law host_shutdown_never_closes_other_owner_gt:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +owner: Nat\n  for gap: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}\n  {K.host_session_closes_on_shutdown(reg, Nat.add(owner, Nat.add(1n, gap)), sid) == K.KeepSession{} : K.ShutdownAction}" : String}
def text_bend_host_shutdown_never_closes_other_owner_gt():
  {==}

law reads_bend_host_shutdown_never_closes_other_owner_gt:
  {is_bend_law(bend_host_shutdown_never_closes_other_owner_gt()) == True{} : Bool}
def reads_bend_host_shutdown_never_closes_other_owner_gt():
  {==}

law from_rattle_host_shutdown_never_closes_other_owner_gt:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_shutdown_never_closes_other_owner_gt(), Nil{}, True{})
  says_bend(ops, bend_host_shutdown_never_closes_other_owner_gt(), False{})
def from_rattle_host_shutdown_never_closes_other_owner_gt(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_host_shutdown_never_closes_other_owner_gt:
  for +ops: Ops
  for given: says_bend(ops, bend_host_shutdown_never_closes_other_owner_gt(), True{})
  says_rt(ops, rt_host_shutdown_never_closes_other_owner_gt(), Nil{}, False{})
def to_rattle_host_shutdown_never_closes_other_owner_gt(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_host_shutdown_never_closes_other_owner_gt:
  for proved: says_rt(real_ops(), rt_host_shutdown_never_closes_other_owner_gt(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, Nat.add(owner, Nat.add(1n, gap)), sid) == K.KeepSession{} : K.ShutdownAction}
def real_from_rattle_host_shutdown_never_closes_other_owner_gt(proved, reg, sid, owner, gap, h_own):
  from_rattle_host_shutdown_never_closes_other_owner_gt(real_ops(), proved, reg, sid, owner, gap, h_own)

law real_to_rattle_host_shutdown_never_closes_other_owner_gt:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+owner: Nat -> @gap: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.host_session_closes_on_shutdown(reg, Nat.add(owner, Nat.add(1n, gap)), sid) == K.KeepSession{} : K.ShutdownAction}
  says_rt(real_ops(), rt_host_shutdown_never_closes_other_owner_gt(), Nil{}, False{})
def real_to_rattle_host_shutdown_never_closes_other_owner_gt(given):
  to_rattle_host_shutdown_never_closes_other_owner_gt(real_ops(), reg => sid => owner => gap => h_own => given(reg, sid, owner, gap, h_own))

# --- host_shutdown_never_closes_other_owner_lt ---
def rt_host_shutdown_never_closes_other_owner_lt() -> RtLaw:
  RtLaw{"host_shutdown_never_closes_other_owner_lt", None{}, LFor{["reg"], "HostReg", LFor{["sid", "other", "gap"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Pa{Op{"+", Nm{"other"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_session_closes_on_shutdown"}, Nm{"reg"}}, Nm{"other"}}, Nm{"sid"}}, Nm{"KeepSession"}}}}}}}

law text_rt_host_shutdown_never_closes_other_owner_lt:
  {show_rt(rt_host_shutdown_never_closes_other_owner_lt()) == law_text(laws_in(laws_rt()), "host_shutdown_never_closes_other_owner_lt") : String}
def text_rt_host_shutdown_never_closes_other_owner_lt():
  {==}

law reads_rt_host_shutdown_never_closes_other_owner_lt:
  {is_rt_law(rt_host_shutdown_never_closes_other_owner_lt()) == True{} : Bool}
def reads_rt_host_shutdown_never_closes_other_owner_lt():
  {==}

def bend_host_shutdown_never_closes_other_owner_lt() -> BendLaw:
  BendLaw{"host_shutdown_never_closes_other_owner_lt", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "other", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"other"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_session_closes_on_shutdown", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"other"}, BTOne{Sp{1n}, BVar{"sid"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.KeepSession", BTNil{}}, Sp{1n}, Sp{1n}, "K.ShutdownAction", Em{}}}}}}}}}

law text_bend_host_shutdown_never_closes_other_owner_lt:
  {show_bend(bend_host_shutdown_never_closes_other_owner_lt()) == "law host_shutdown_never_closes_other_owner_lt:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +other: Nat\n  for gap: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}\n  {K.host_session_closes_on_shutdown(reg, other, sid) == K.KeepSession{} : K.ShutdownAction}" : String}
def text_bend_host_shutdown_never_closes_other_owner_lt():
  {==}

law reads_bend_host_shutdown_never_closes_other_owner_lt:
  {is_bend_law(bend_host_shutdown_never_closes_other_owner_lt()) == True{} : Bool}
def reads_bend_host_shutdown_never_closes_other_owner_lt():
  {==}

law from_rattle_host_shutdown_never_closes_other_owner_lt:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_shutdown_never_closes_other_owner_lt(), Nil{}, True{})
  says_bend(ops, bend_host_shutdown_never_closes_other_owner_lt(), False{})
def from_rattle_host_shutdown_never_closes_other_owner_lt(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_host_shutdown_never_closes_other_owner_lt:
  for +ops: Ops
  for given: says_bend(ops, bend_host_shutdown_never_closes_other_owner_lt(), True{})
  says_rt(ops, rt_host_shutdown_never_closes_other_owner_lt(), Nil{}, False{})
def to_rattle_host_shutdown_never_closes_other_owner_lt(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_host_shutdown_never_closes_other_owner_lt:
  for proved: says_rt(real_ops(), rt_host_shutdown_never_closes_other_owner_lt(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +other: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, other, sid) == K.KeepSession{} : K.ShutdownAction}
def real_from_rattle_host_shutdown_never_closes_other_owner_lt(proved, reg, sid, other, gap, h_own):
  from_rattle_host_shutdown_never_closes_other_owner_lt(real_ops(), proved, reg, sid, other, gap, h_own)

law real_to_rattle_host_shutdown_never_closes_other_owner_lt:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+other: Nat -> @gap: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup} -> {K.host_session_closes_on_shutdown(reg, other, sid) == K.KeepSession{} : K.ShutdownAction}
  says_rt(real_ops(), rt_host_shutdown_never_closes_other_owner_lt(), Nil{}, False{})
def real_to_rattle_host_shutdown_never_closes_other_owner_lt(given):
  to_rattle_host_shutdown_never_closes_other_owner_lt(real_ops(), reg => sid => other => gap => h_own => given(reg, sid, other, gap, h_own))

# --- host_shutdown_never_closes_unowned ---
def rt_host_shutdown_never_closes_unowned() -> RtLaw:
  RtLaw{"host_shutdown_never_closes_unowned", None{}, LFor{["reg"], "HostReg", LFor{["sid", "closing"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"OwnerNone"}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_session_closes_on_shutdown"}, Nm{"reg"}}, Nm{"closing"}}, Nm{"sid"}}, Nm{"KeepSession"}}}}}}}

law text_rt_host_shutdown_never_closes_unowned:
  {show_rt(rt_host_shutdown_never_closes_unowned()) == law_text(laws_in(laws_rt()), "host_shutdown_never_closes_unowned") : String}
def text_rt_host_shutdown_never_closes_unowned():
  {==}

law reads_rt_host_shutdown_never_closes_unowned:
  {is_rt_law(rt_host_shutdown_never_closes_unowned()) == True{} : Bool}
def reads_rt_host_shutdown_never_closes_unowned():
  {==}

def bend_host_shutdown_never_closes_unowned() -> BendLaw:
  BendLaw{"host_shutdown_never_closes_unowned", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ1{}, "closing", "Nat", BLawForProp{BQ1{}, "h_none", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerNone", BTNil{}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_session_closes_on_shutdown", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"closing"}, BTOne{Sp{1n}, BVar{"sid"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.KeepSession", BTNil{}}, Sp{1n}, Sp{1n}, "K.ShutdownAction", Em{}}}}}}}}

law text_bend_host_shutdown_never_closes_unowned:
  {show_bend(bend_host_shutdown_never_closes_unowned()) == "law host_shutdown_never_closes_unowned:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for closing: Nat\n  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}\n  {K.host_session_closes_on_shutdown(reg, closing, sid) == K.KeepSession{} : K.ShutdownAction}" : String}
def text_bend_host_shutdown_never_closes_unowned():
  {==}

law reads_bend_host_shutdown_never_closes_unowned:
  {is_bend_law(bend_host_shutdown_never_closes_unowned()) == True{} : Bool}
def reads_bend_host_shutdown_never_closes_unowned():
  {==}

law from_rattle_host_shutdown_never_closes_unowned:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_shutdown_never_closes_unowned(), Nil{}, True{})
  says_bend(ops, bend_host_shutdown_never_closes_unowned(), False{})
def from_rattle_host_shutdown_never_closes_unowned(ops, proved):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_host_shutdown_never_closes_unowned:
  for +ops: Ops
  for given: says_bend(ops, bend_host_shutdown_never_closes_unowned(), True{})
  says_rt(ops, rt_host_shutdown_never_closes_unowned(), Nil{}, False{})
def to_rattle_host_shutdown_never_closes_unowned(ops, given):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_host_shutdown_never_closes_unowned:
  for proved: says_rt(real_ops(), rt_host_shutdown_never_closes_unowned(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for closing: Nat
  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, closing, sid) == K.KeepSession{} : K.ShutdownAction}
def real_from_rattle_host_shutdown_never_closes_unowned(proved, reg, sid, closing, h_none):
  from_rattle_host_shutdown_never_closes_unowned(real_ops(), proved, reg, sid, closing, h_none)

law real_to_rattle_host_shutdown_never_closes_unowned:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @closing: Nat -> @h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup} -> {K.host_session_closes_on_shutdown(reg, closing, sid) == K.KeepSession{} : K.ShutdownAction}
  says_rt(real_ops(), rt_host_shutdown_never_closes_unowned(), Nil{}, False{})
def real_to_rattle_host_shutdown_never_closes_unowned(given):
  to_rattle_host_shutdown_never_closes_unowned(real_ops(), reg => sid => closing => h_none => given(reg, sid, closing, h_none))

# --- host_own_shutdown_closes_own_session ---
def rt_host_own_shutdown_closes_own_session() -> RtLaw:
  RtLaw{"host_own_shutdown_closes_own_session", None{}, LFor{["reg"], "HostReg", LFor{["sid", "owner"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Nm{"owner"}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_session_closes_on_shutdown"}, Nm{"reg"}}, Nm{"owner"}}, Nm{"sid"}}, Nm{"CloseSession"}}}}}}}

law text_rt_host_own_shutdown_closes_own_session:
  {show_rt(rt_host_own_shutdown_closes_own_session()) == law_text(laws_in(laws_rt()), "host_own_shutdown_closes_own_session") : String}
def text_rt_host_own_shutdown_closes_own_session():
  {==}

law reads_rt_host_own_shutdown_closes_own_session:
  {is_rt_law(rt_host_own_shutdown_closes_own_session()) == True{} : Bool}
def reads_rt_host_own_shutdown_closes_own_session():
  {==}

def bend_host_own_shutdown_closes_own_session() -> BendLaw:
  BendLaw{"host_own_shutdown_closes_own_session", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "owner", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_session_closes_on_shutdown", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"owner"}, BTOne{Sp{1n}, BVar{"sid"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.CloseSession", BTNil{}}, Sp{1n}, Sp{1n}, "K.ShutdownAction", Em{}}}}}}}}

law text_bend_host_own_shutdown_closes_own_session:
  {show_bend(bend_host_own_shutdown_closes_own_session()) == "law host_own_shutdown_closes_own_session:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +owner: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}\n  {K.host_session_closes_on_shutdown(reg, owner, sid) == K.CloseSession{} : K.ShutdownAction}" : String}
def text_bend_host_own_shutdown_closes_own_session():
  {==}

law reads_bend_host_own_shutdown_closes_own_session:
  {is_bend_law(bend_host_own_shutdown_closes_own_session()) == True{} : Bool}
def reads_bend_host_own_shutdown_closes_own_session():
  {==}

law from_rattle_host_own_shutdown_closes_own_session:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_own_shutdown_closes_own_session(), Nil{}, True{})
  says_bend(ops, bend_host_own_shutdown_closes_own_session(), False{})
def from_rattle_host_own_shutdown_closes_own_session(ops, proved):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_host_own_shutdown_closes_own_session:
  for +ops: Ops
  for given: says_bend(ops, bend_host_own_shutdown_closes_own_session(), True{})
  says_rt(ops, rt_host_own_shutdown_closes_own_session(), Nil{}, False{})
def to_rattle_host_own_shutdown_closes_own_session(ops, given):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_host_own_shutdown_closes_own_session:
  for proved: says_rt(real_ops(), rt_host_own_shutdown_closes_own_session(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_session_closes_on_shutdown(reg, owner, sid) == K.CloseSession{} : K.ShutdownAction}
def real_from_rattle_host_own_shutdown_closes_own_session(proved, reg, sid, owner, h_own):
  from_rattle_host_own_shutdown_closes_own_session(real_ops(), proved, reg, sid, owner, h_own)

law real_to_rattle_host_own_shutdown_closes_own_session:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+owner: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.host_session_closes_on_shutdown(reg, owner, sid) == K.CloseSession{} : K.ShutdownAction}
  says_rt(real_ops(), rt_host_own_shutdown_closes_own_session(), Nil{}, False{})
def real_to_rattle_host_own_shutdown_closes_own_session(given):
  to_rattle_host_own_shutdown_closes_own_session(real_ops(), reg => sid => owner => h_own => given(reg, sid, owner, h_own))

# --- host_binding_never_writes_other_log ---
def rt_host_binding_never_writes_other_log() -> RtLaw:
  RtLaw{"host_binding_never_writes_other_log", None{}, LFor{["reg"], "HostReg", LFor{["sid", "owner", "caller"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Nm{"owner"}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"decide_host_binding_target"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"caller"}}, Ap{Nm{"BindToOwner"}, Nm{"owner"}}}}}}}}

law text_rt_host_binding_never_writes_other_log:
  {show_rt(rt_host_binding_never_writes_other_log()) == law_text(laws_in(laws_rt()), "host_binding_never_writes_other_log") : String}
def text_rt_host_binding_never_writes_other_log():
  {==}

law reads_rt_host_binding_never_writes_other_log:
  {is_rt_law(rt_host_binding_never_writes_other_log()) == True{} : Bool}
def reads_rt_host_binding_never_writes_other_log():
  {==}

def bend_host_binding_never_writes_other_log() -> BendLaw:
  BendLaw{"host_binding_never_writes_other_log", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ1{}, "owner", "Nat", BLawForVal{BQ1{}, "caller", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_host_binding_target", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BVar{"caller"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.BindToOwner", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.BindingTarget", Em{}}}}}}}}}

law text_bend_host_binding_never_writes_other_log:
  {show_bend(bend_host_binding_never_writes_other_log()) == "law host_binding_never_writes_other_log:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for owner: Nat\n  for caller: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}\n  {K.decide_host_binding_target(reg, sid, caller) == K.BindToOwner{owner} : K.BindingTarget}" : String}
def text_bend_host_binding_never_writes_other_log():
  {==}

law reads_bend_host_binding_never_writes_other_log:
  {is_bend_law(bend_host_binding_never_writes_other_log()) == True{} : Bool}
def reads_bend_host_binding_never_writes_other_log():
  {==}

law from_rattle_host_binding_never_writes_other_log:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_binding_never_writes_other_log(), Nil{}, True{})
  says_bend(ops, bend_host_binding_never_writes_other_log(), False{})
def from_rattle_host_binding_never_writes_other_log(ops, proved):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_host_binding_never_writes_other_log:
  for +ops: Ops
  for given: says_bend(ops, bend_host_binding_never_writes_other_log(), True{})
  says_rt(ops, rt_host_binding_never_writes_other_log(), Nil{}, False{})
def to_rattle_host_binding_never_writes_other_log(ops, given):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_host_binding_never_writes_other_log:
  for proved: says_rt(real_ops(), rt_host_binding_never_writes_other_log(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for owner: Nat
  for caller: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.decide_host_binding_target(reg, sid, caller) == K.BindToOwner{owner} : K.BindingTarget}
def real_from_rattle_host_binding_never_writes_other_log(proved, reg, sid, owner, caller, h_own):
  from_rattle_host_binding_never_writes_other_log(real_ops(), proved, reg, sid, owner, caller, h_own)

law real_to_rattle_host_binding_never_writes_other_log:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @owner: Nat -> @caller: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.decide_host_binding_target(reg, sid, caller) == K.BindToOwner{owner} : K.BindingTarget}
  says_rt(real_ops(), rt_host_binding_never_writes_other_log(), Nil{}, False{})
def real_to_rattle_host_binding_never_writes_other_log(given):
  to_rattle_host_binding_never_writes_other_log(real_ops(), reg => sid => owner => caller => h_own => given(reg, sid, owner, caller, h_own))

# --- host_unowned_in_populated_drops_binding ---
def rt_host_unowned_in_populated_drops_binding() -> RtLaw:
  RtLaw{"host_unowned_in_populated_drops_binding", None{}, LFor{["s0", "o0"], "ℕ", LFor{["tail"], "HostReg", LFor{["sid", "caller"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Pa{Ap{Ap{Ap{Nm{"RegCons"}, Nm{"s0"}}, Nm{"o0"}}, Nm{"tail"}}}}, Nm{"sid"}}, Nm{"OwnerNone"}}, LClaim{CEq{Ap{Ap{Ap{Nm{"decide_host_binding_target"}, Pa{Ap{Ap{Ap{Nm{"RegCons"}, Nm{"s0"}}, Nm{"o0"}}, Nm{"tail"}}}}, Nm{"sid"}}, Nm{"caller"}}, Nm{"BindDrop"}}}}}}}}

law text_rt_host_unowned_in_populated_drops_binding:
  {show_rt(rt_host_unowned_in_populated_drops_binding()) == law_text(laws_in(laws_rt()), "host_unowned_in_populated_drops_binding") : String}
def text_rt_host_unowned_in_populated_drops_binding():
  {==}

law reads_rt_host_unowned_in_populated_drops_binding:
  {is_rt_law(rt_host_unowned_in_populated_drops_binding()) == True{} : Bool}
def reads_rt_host_unowned_in_populated_drops_binding():
  {==}

def bend_host_unowned_in_populated_drops_binding() -> BendLaw:
  BendLaw{"host_unowned_in_populated_drops_binding", BLawForVal{BQ1{}, "s0", "Nat", BLawForVal{BQ1{}, "o0", "Nat", BLawForVal{BQ1{}, "tail", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ1{}, "caller", "Nat", BLawForProp{BQ1{}, "h_none", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BCon{"K.RegCons", BTMore{Em{}, BVar{"s0"}, BTMore{Sp{1n}, BVar{"o0"}, BTOne{Sp{1n}, BVar{"tail"}}}}}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerNone", BTNil{}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_host_binding_target", [], BTMore{Em{}, BCon{"K.RegCons", BTMore{Em{}, BVar{"s0"}, BTMore{Sp{1n}, BVar{"o0"}, BTOne{Sp{1n}, BVar{"tail"}}}}}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BVar{"caller"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.BindDrop", BTNil{}}, Sp{1n}, Sp{1n}, "K.BindingTarget", Em{}}}}}}}}}}

law text_bend_host_unowned_in_populated_drops_binding:
  {show_bend(bend_host_unowned_in_populated_drops_binding()) == "law host_unowned_in_populated_drops_binding:\n  for s0: Nat\n  for o0: Nat\n  for tail: K.HostReg\n  for +sid: Nat\n  for caller: Nat\n  for h_none: {K.lookup_session_owner(K.RegCons{s0, o0, tail}, sid) == K.OwnerNone{} : K.OwnerLookup}\n  {K.decide_host_binding_target(K.RegCons{s0, o0, tail}, sid, caller) == K.BindDrop{} : K.BindingTarget}" : String}
def text_bend_host_unowned_in_populated_drops_binding():
  {==}

law reads_bend_host_unowned_in_populated_drops_binding:
  {is_bend_law(bend_host_unowned_in_populated_drops_binding()) == True{} : Bool}
def reads_bend_host_unowned_in_populated_drops_binding():
  {==}

law from_rattle_host_unowned_in_populated_drops_binding:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_unowned_in_populated_drops_binding(), Nil{}, True{})
  says_bend(ops, bend_host_unowned_in_populated_drops_binding(), False{})
def from_rattle_host_unowned_in_populated_drops_binding(ops, proved):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_host_unowned_in_populated_drops_binding:
  for +ops: Ops
  for given: says_bend(ops, bend_host_unowned_in_populated_drops_binding(), True{})
  says_rt(ops, rt_host_unowned_in_populated_drops_binding(), Nil{}, False{})
def to_rattle_host_unowned_in_populated_drops_binding(ops, given):
  match ops:
    case Ops{_, g1, _, g3}:
      match g1 g3:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_host_unowned_in_populated_drops_binding:
  for proved: says_rt(real_ops(), rt_host_unowned_in_populated_drops_binding(), Nil{}, True{})
  for s0: Nat
  for o0: Nat
  for tail: K.HostReg
  for +sid: Nat
  for caller: Nat
  for h_none: {K.lookup_session_owner(K.RegCons{s0, o0, tail}, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.decide_host_binding_target(K.RegCons{s0, o0, tail}, sid, caller) == K.BindDrop{} : K.BindingTarget}
def real_from_rattle_host_unowned_in_populated_drops_binding(proved, s0, o0, tail, sid, caller, h_none):
  from_rattle_host_unowned_in_populated_drops_binding(real_ops(), proved, s0, o0, tail, sid, caller, h_none)

law real_to_rattle_host_unowned_in_populated_drops_binding:
  for given: @s0: Nat -> @o0: Nat -> @tail: K.HostReg -> @+sid: Nat -> @caller: Nat -> @h_none: {K.lookup_session_owner(K.RegCons{s0, o0, tail}, sid) == K.OwnerNone{} : K.OwnerLookup} -> {K.decide_host_binding_target(K.RegCons{s0, o0, tail}, sid, caller) == K.BindDrop{} : K.BindingTarget}
  says_rt(real_ops(), rt_host_unowned_in_populated_drops_binding(), Nil{}, False{})
def real_to_rattle_host_unowned_in_populated_drops_binding(given):
  to_rattle_host_unowned_in_populated_drops_binding(real_ops(), s0 => o0 => tail => sid => caller => h_none => given(s0, o0, tail, sid, caller, h_none))

# --- host_claim_never_hijacks_owner_gt ---
def rt_host_claim_never_hijacks_owner_gt() -> RtLaw:
  RtLaw{"host_claim_never_hijacks_owner_gt", None{}, LFor{["reg"], "HostReg", LFor{["sid", "owner", "gap"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Nm{"owner"}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_allows_claim"}, Nm{"reg"}}, Nm{"sid"}}, Pa{Op{"+", Nm{"owner"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"ClaimDeny"}}}}}}}

law text_rt_host_claim_never_hijacks_owner_gt:
  {show_rt(rt_host_claim_never_hijacks_owner_gt()) == law_text(laws_in(laws_rt()), "host_claim_never_hijacks_owner_gt") : String}
def text_rt_host_claim_never_hijacks_owner_gt():
  {==}

law reads_rt_host_claim_never_hijacks_owner_gt:
  {is_rt_law(rt_host_claim_never_hijacks_owner_gt()) == True{} : Bool}
def reads_rt_host_claim_never_hijacks_owner_gt():
  {==}

def bend_host_claim_never_hijacks_owner_gt() -> BendLaw:
  BendLaw{"host_claim_never_hijacks_owner_gt", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "owner", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_allows_claim", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"owner"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ClaimDeny", BTNil{}}, Sp{1n}, Sp{1n}, "K.ClaimDecision", Em{}}}}}}}}}

law text_bend_host_claim_never_hijacks_owner_gt:
  {show_bend(bend_host_claim_never_hijacks_owner_gt()) == "law host_claim_never_hijacks_owner_gt:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +owner: Nat\n  for gap: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}\n  {K.host_allows_claim(reg, sid, Nat.add(owner, Nat.add(1n, gap))) == K.ClaimDeny{} : K.ClaimDecision}" : String}
def text_bend_host_claim_never_hijacks_owner_gt():
  {==}

law reads_bend_host_claim_never_hijacks_owner_gt:
  {is_bend_law(bend_host_claim_never_hijacks_owner_gt()) == True{} : Bool}
def reads_bend_host_claim_never_hijacks_owner_gt():
  {==}

law from_rattle_host_claim_never_hijacks_owner_gt:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_claim_never_hijacks_owner_gt(), Nil{}, True{})
  says_bend(ops, bend_host_claim_never_hijacks_owner_gt(), False{})
def from_rattle_host_claim_never_hijacks_owner_gt(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_host_claim_never_hijacks_owner_gt:
  for +ops: Ops
  for given: says_bend(ops, bend_host_claim_never_hijacks_owner_gt(), True{})
  says_rt(ops, rt_host_claim_never_hijacks_owner_gt(), Nil{}, False{})
def to_rattle_host_claim_never_hijacks_owner_gt(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_host_claim_never_hijacks_owner_gt:
  for proved: says_rt(real_ops(), rt_host_claim_never_hijacks_owner_gt(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, Nat.add(owner, Nat.add(1n, gap))) == K.ClaimDeny{} : K.ClaimDecision}
def real_from_rattle_host_claim_never_hijacks_owner_gt(proved, reg, sid, owner, gap, h_own):
  from_rattle_host_claim_never_hijacks_owner_gt(real_ops(), proved, reg, sid, owner, gap, h_own)

law real_to_rattle_host_claim_never_hijacks_owner_gt:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+owner: Nat -> @gap: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.host_allows_claim(reg, sid, Nat.add(owner, Nat.add(1n, gap))) == K.ClaimDeny{} : K.ClaimDecision}
  says_rt(real_ops(), rt_host_claim_never_hijacks_owner_gt(), Nil{}, False{})
def real_to_rattle_host_claim_never_hijacks_owner_gt(given):
  to_rattle_host_claim_never_hijacks_owner_gt(real_ops(), reg => sid => owner => gap => h_own => given(reg, sid, owner, gap, h_own))

# --- host_claim_never_hijacks_owner_lt ---
def rt_host_claim_never_hijacks_owner_lt() -> RtLaw:
  RtLaw{"host_claim_never_hijacks_owner_lt", None{}, LFor{["reg"], "HostReg", LFor{["sid", "other", "gap"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Pa{Op{"+", Nm{"other"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_allows_claim"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"other"}}, Nm{"ClaimDeny"}}}}}}}

law text_rt_host_claim_never_hijacks_owner_lt:
  {show_rt(rt_host_claim_never_hijacks_owner_lt()) == law_text(laws_in(laws_rt()), "host_claim_never_hijacks_owner_lt") : String}
def text_rt_host_claim_never_hijacks_owner_lt():
  {==}

law reads_rt_host_claim_never_hijacks_owner_lt:
  {is_rt_law(rt_host_claim_never_hijacks_owner_lt()) == True{} : Bool}
def reads_rt_host_claim_never_hijacks_owner_lt():
  {==}

def bend_host_claim_never_hijacks_owner_lt() -> BendLaw:
  BendLaw{"host_claim_never_hijacks_owner_lt", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "other", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"other"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_allows_claim", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BVar{"other"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ClaimDeny", BTNil{}}, Sp{1n}, Sp{1n}, "K.ClaimDecision", Em{}}}}}}}}}

law text_bend_host_claim_never_hijacks_owner_lt:
  {show_bend(bend_host_claim_never_hijacks_owner_lt()) == "law host_claim_never_hijacks_owner_lt:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +other: Nat\n  for gap: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}\n  {K.host_allows_claim(reg, sid, other) == K.ClaimDeny{} : K.ClaimDecision}" : String}
def text_bend_host_claim_never_hijacks_owner_lt():
  {==}

law reads_bend_host_claim_never_hijacks_owner_lt:
  {is_bend_law(bend_host_claim_never_hijacks_owner_lt()) == True{} : Bool}
def reads_bend_host_claim_never_hijacks_owner_lt():
  {==}

law from_rattle_host_claim_never_hijacks_owner_lt:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_claim_never_hijacks_owner_lt(), Nil{}, True{})
  says_bend(ops, bend_host_claim_never_hijacks_owner_lt(), False{})
def from_rattle_host_claim_never_hijacks_owner_lt(ops, proved):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_host_claim_never_hijacks_owner_lt:
  for +ops: Ops
  for given: says_bend(ops, bend_host_claim_never_hijacks_owner_lt(), True{})
  says_rt(ops, rt_host_claim_never_hijacks_owner_lt(), Nil{}, False{})
def to_rattle_host_claim_never_hijacks_owner_lt(ops, given):
  match ops:
    case Ops{g0, _, g2, g3}:
      match g0 g2 g3:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_host_claim_never_hijacks_owner_lt:
  for proved: says_rt(real_ops(), rt_host_claim_never_hijacks_owner_lt(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +other: Nat
  for gap: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, other) == K.ClaimDeny{} : K.ClaimDecision}
def real_from_rattle_host_claim_never_hijacks_owner_lt(proved, reg, sid, other, gap, h_own):
  from_rattle_host_claim_never_hijacks_owner_lt(real_ops(), proved, reg, sid, other, gap, h_own)

law real_to_rattle_host_claim_never_hijacks_owner_lt:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+other: Nat -> @gap: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{Nat.add(other, Nat.add(1n, gap))} : K.OwnerLookup} -> {K.host_allows_claim(reg, sid, other) == K.ClaimDeny{} : K.ClaimDecision}
  says_rt(real_ops(), rt_host_claim_never_hijacks_owner_lt(), Nil{}, False{})
def real_to_rattle_host_claim_never_hijacks_owner_lt(given):
  to_rattle_host_claim_never_hijacks_owner_lt(real_ops(), reg => sid => other => gap => h_own => given(reg, sid, other, gap, h_own))

# --- host_own_claim_allowed ---
def rt_host_own_claim_allowed() -> RtLaw:
  RtLaw{"host_own_claim_allowed", None{}, LFor{["reg"], "HostReg", LFor{["sid", "owner"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Ap{Nm{"OwnerSome"}, Nm{"owner"}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_allows_claim"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"owner"}}, Nm{"ClaimAllow"}}}}}}}

law text_rt_host_own_claim_allowed:
  {show_rt(rt_host_own_claim_allowed()) == law_text(laws_in(laws_rt()), "host_own_claim_allowed") : String}
def text_rt_host_own_claim_allowed():
  {==}

law reads_rt_host_own_claim_allowed:
  {is_rt_law(rt_host_own_claim_allowed()) == True{} : Bool}
def reads_rt_host_own_claim_allowed():
  {==}

def bend_host_own_claim_allowed() -> BendLaw:
  BendLaw{"host_own_claim_allowed", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ2{}, "owner", "Nat", BLawForProp{BQ1{}, "h_own", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerSome", BTOne{Em{}, BVar{"owner"}}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_allows_claim", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BVar{"owner"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ClaimAllow", BTNil{}}, Sp{1n}, Sp{1n}, "K.ClaimDecision", Em{}}}}}}}}

law text_bend_host_own_claim_allowed:
  {show_bend(bend_host_own_claim_allowed()) == "law host_own_claim_allowed:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for +owner: Nat\n  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}\n  {K.host_allows_claim(reg, sid, owner) == K.ClaimAllow{} : K.ClaimDecision}" : String}
def text_bend_host_own_claim_allowed():
  {==}

law reads_bend_host_own_claim_allowed:
  {is_bend_law(bend_host_own_claim_allowed()) == True{} : Bool}
def reads_bend_host_own_claim_allowed():
  {==}

law from_rattle_host_own_claim_allowed:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_own_claim_allowed(), Nil{}, True{})
  says_bend(ops, bend_host_own_claim_allowed(), False{})
def from_rattle_host_own_claim_allowed(ops, proved):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_host_own_claim_allowed:
  for +ops: Ops
  for given: says_bend(ops, bend_host_own_claim_allowed(), True{})
  says_rt(ops, rt_host_own_claim_allowed(), Nil{}, False{})
def to_rattle_host_own_claim_allowed(ops, given):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_host_own_claim_allowed:
  for proved: says_rt(real_ops(), rt_host_own_claim_allowed(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for +owner: Nat
  for h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, owner) == K.ClaimAllow{} : K.ClaimDecision}
def real_from_rattle_host_own_claim_allowed(proved, reg, sid, owner, h_own):
  from_rattle_host_own_claim_allowed(real_ops(), proved, reg, sid, owner, h_own)

law real_to_rattle_host_own_claim_allowed:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @+owner: Nat -> @h_own: {K.lookup_session_owner(reg, sid) == K.OwnerSome{owner} : K.OwnerLookup} -> {K.host_allows_claim(reg, sid, owner) == K.ClaimAllow{} : K.ClaimDecision}
  says_rt(real_ops(), rt_host_own_claim_allowed(), Nil{}, False{})
def real_to_rattle_host_own_claim_allowed(given):
  to_rattle_host_own_claim_allowed(real_ops(), reg => sid => owner => h_own => given(reg, sid, owner, h_own))

# --- host_unowned_claim_allowed ---
def rt_host_unowned_claim_allowed() -> RtLaw:
  RtLaw{"host_unowned_claim_allowed", None{}, LFor{["reg"], "HostReg", LFor{["sid", "caller"], "ℕ", LCond{CEq{Ap{Ap{Nm{"lookup_session_owner"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"OwnerNone"}}, LClaim{CEq{Ap{Ap{Ap{Nm{"host_allows_claim"}, Nm{"reg"}}, Nm{"sid"}}, Nm{"caller"}}, Nm{"ClaimAllow"}}}}}}}

law text_rt_host_unowned_claim_allowed:
  {show_rt(rt_host_unowned_claim_allowed()) == law_text(laws_in(laws_rt()), "host_unowned_claim_allowed") : String}
def text_rt_host_unowned_claim_allowed():
  {==}

law reads_rt_host_unowned_claim_allowed:
  {is_rt_law(rt_host_unowned_claim_allowed()) == True{} : Bool}
def reads_rt_host_unowned_claim_allowed():
  {==}

def bend_host_unowned_claim_allowed() -> BendLaw:
  BendLaw{"host_unowned_claim_allowed", BLawForVal{BQ2{}, "reg", "K.HostReg", BLawForVal{BQ2{}, "sid", "Nat", BLawForVal{BQ1{}, "caller", "Nat", BLawForProp{BQ1{}, "h_none", BPEq{Em{}, BCall{"K.lookup_session_owner", [], BTMore{Em{}, BVar{"reg"}, BTOne{Sp{1n}, BVar{"sid"}}}}, Sp{1n}, Sp{1n}, BCon{"K.OwnerNone", BTNil{}}, Sp{1n}, Sp{1n}, "K.OwnerLookup", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.host_allows_claim", [], BTMore{Em{}, BVar{"reg"}, BTMore{Sp{1n}, BVar{"sid"}, BTOne{Sp{1n}, BVar{"caller"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ClaimAllow", BTNil{}}, Sp{1n}, Sp{1n}, "K.ClaimDecision", Em{}}}}}}}}

law text_bend_host_unowned_claim_allowed:
  {show_bend(bend_host_unowned_claim_allowed()) == "law host_unowned_claim_allowed:\n  for +reg: K.HostReg\n  for +sid: Nat\n  for caller: Nat\n  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}\n  {K.host_allows_claim(reg, sid, caller) == K.ClaimAllow{} : K.ClaimDecision}" : String}
def text_bend_host_unowned_claim_allowed():
  {==}

law reads_bend_host_unowned_claim_allowed:
  {is_bend_law(bend_host_unowned_claim_allowed()) == True{} : Bool}
def reads_bend_host_unowned_claim_allowed():
  {==}

law from_rattle_host_unowned_claim_allowed:
  for +ops: Ops
  for proved: says_rt(ops, rt_host_unowned_claim_allowed(), Nil{}, True{})
  says_bend(ops, bend_host_unowned_claim_allowed(), False{})
def from_rattle_host_unowned_claim_allowed(ops, proved):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_host_unowned_claim_allowed:
  for +ops: Ops
  for given: says_bend(ops, bend_host_unowned_claim_allowed(), True{})
  says_rt(ops, rt_host_unowned_claim_allowed(), Nil{}, False{})
def to_rattle_host_unowned_claim_allowed(ops, given):
  match ops:
    case Ops{_, _, g2, g3}:
      match g2 g3:
        case OpsG2{_, _, _, _, _, _, _, _} OpsG3{_, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_host_unowned_claim_allowed:
  for proved: says_rt(real_ops(), rt_host_unowned_claim_allowed(), Nil{}, True{})
  for +reg: K.HostReg
  for +sid: Nat
  for caller: Nat
  for h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup}
  {K.host_allows_claim(reg, sid, caller) == K.ClaimAllow{} : K.ClaimDecision}
def real_from_rattle_host_unowned_claim_allowed(proved, reg, sid, caller, h_none):
  from_rattle_host_unowned_claim_allowed(real_ops(), proved, reg, sid, caller, h_none)

law real_to_rattle_host_unowned_claim_allowed:
  for given: @+reg: K.HostReg -> @+sid: Nat -> @caller: Nat -> @h_none: {K.lookup_session_owner(reg, sid) == K.OwnerNone{} : K.OwnerLookup} -> {K.host_allows_claim(reg, sid, caller) == K.ClaimAllow{} : K.ClaimDecision}
  says_rt(real_ops(), rt_host_unowned_claim_allowed(), Nil{}, False{})
def real_to_rattle_host_unowned_claim_allowed(given):
  to_rattle_host_unowned_claim_allowed(real_ops(), reg => sid => caller => h_none => given(reg, sid, caller, h_none))

