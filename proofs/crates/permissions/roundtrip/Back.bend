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
  T_BagValidity{}
  T_TitleKind{}
  T_CallKind{}
  T_ToolNameKind{}
  T_OptionAvail{}
  T_PermOutcome{}
  T_PermDecision{}
  T_PermLane{}
  T_ToolStatus{}
  T_GuardVerdict{}
  T_UpdateKind{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_BagValidity{}: K.BagValidity
    case T_TitleKind{}: K.TitleKind
    case T_CallKind{}: K.CallKind
    case T_ToolNameKind{}: K.ToolNameKind
    case T_OptionAvail{}: K.OptionAvail
    case T_PermOutcome{}: K.PermOutcome
    case T_PermDecision{}: K.PermDecision
    case T_PermLane{}: K.PermLane
    case T_ToolStatus{}: K.ToolStatus
    case T_GuardVerdict{}: K.GuardVerdict
    case T_UpdateKind{}: K.UpdateKind

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_BagValidity{}: K.BagValidity
    case T_TitleKind{}: K.TitleKind
    case T_CallKind{}: K.CallKind
    case T_ToolNameKind{}: K.ToolNameKind
    case T_OptionAvail{}: K.OptionAvail
    case T_PermOutcome{}: K.PermOutcome
    case T_PermDecision{}: K.PermDecision
    case T_PermLane{}: K.PermLane
    case T_ToolStatus{}: K.ToolStatus
    case T_GuardVerdict{}: K.GuardVerdict
    case T_UpdateKind{}: K.UpdateKind

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_BagValidity{}: "BagValidity"
    case T_TitleKind{}: "TitleKind"
    case T_CallKind{}: "CallKind"
    case T_ToolNameKind{}: "ToolNameKind"
    case T_OptionAvail{}: "OptionAvail"
    case T_PermOutcome{}: "PermOutcome"
    case T_PermDecision{}: "PermDecision"
    case T_PermLane{}: "PermLane"
    case T_ToolStatus{}: "ToolStatus"
    case T_GuardVerdict{}: "GuardVerdict"
    case T_UpdateKind{}: "UpdateKind"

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

def c_BagAbsent(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BagValidity{}, K.BagAbsent{}}
    case _: Bad{}

def c_BagValidHost(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BagValidity{}, K.BagValidHost{}}
    case _: Bad{}

def c_BagInvalid(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BagValidity{}, K.BagInvalid{}}
    case _: Bad{}

def c_TitleNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleNone{}}
    case _: Bad{}

def c_TitleBridgeCanonical(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleBridgeCanonical{}}
    case _: Bad{}

def c_TitleCallMcpTool(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleCallMcpTool{}}
    case _: Bad{}

def c_TitleMcpBridge(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleMcpBridge{}}
    case _: Bad{}

def c_TitleMcpOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleMcpOther{}}
    case _: Bad{}

def c_TitleOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TitleKind{}, K.TitleOther{}}
    case _: Bad{}

def c_KindExecute(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallKind{}, K.KindExecute{}}
    case _: Bad{}

def c_KindOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CallKind{}, K.KindOther{}}
    case _: Bad{}

def c_NameNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolNameKind{}, K.NameNone{}}
    case _: Bad{}

def c_NameBridgeCanonical(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolNameKind{}, K.NameBridgeCanonical{}}
    case _: Bad{}

def c_NameCallMcpTool(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolNameKind{}, K.NameCallMcpTool{}}
    case _: Bad{}

def c_NameHarmlessBuiltin(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolNameKind{}, K.NameHarmlessBuiltin{}}
    case _: Bad{}

def c_NameOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolNameKind{}, K.NameOther{}}
    case _: Bad{}

def c_MkOptionAvail(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_OptionAvail{}, K.MkOptionAvail{a0, a1, a2, a3}}
    case _: Bad{}

def c_PickAllowOnce(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermOutcome{}, K.PickAllowOnce{}}
    case _: Bad{}

def c_PickAllowAlways(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermOutcome{}, K.PickAllowAlways{}}
    case _: Bad{}

def c_PickRejectOnce(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermOutcome{}, K.PickRejectOnce{}}
    case _: Bad{}

def c_PickRejectAlways(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermOutcome{}, K.PickRejectAlways{}}
    case _: Bad{}

def c_PickCancel(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermOutcome{}, K.PickCancel{}}
    case _: Bad{}

def c_MkPermDecision(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{T_PermOutcome{}, +a1}, Nil{}}}: Ok{T_PermDecision{}, K.MkPermDecision{a0, a1}}
    case _: Bad{}

def c_PermProvider(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermLane{}, K.PermProvider{}}
    case _: Bad{}

def c_PermSubscription(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_PermLane{}, K.PermSubscription{}}
    case _: Bad{}

def c_StatPending(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolStatus{}, K.StatPending{}}
    case _: Bad{}

def c_StatActive(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolStatus{}, K.StatActive{}}
    case _: Bad{}

def c_StatTerminal(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ToolStatus{}, K.StatTerminal{}}
    case _: Bad{}

def c_GuardAllow(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_GuardVerdict{}, K.GuardAllow{}}
    case _: Bad{}

def c_GuardIgnore(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_GuardVerdict{}, K.GuardIgnore{}}
    case _: Bad{}

def c_GuardRefuseCancel(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_GuardVerdict{}, K.GuardRefuseCancel{}}
    case _: Bad{}

def c_GuardRefuseCancelAndAbort(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_GuardVerdict{}, K.GuardRefuseCancelAndAbort{}}
    case _: Bad{}

def c_UpdToolCall(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_UpdateKind{}, K.UpdToolCall{}}
    case _: Bad{}

def c_UpdToolCallUpdate(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_UpdateKind{}, K.UpdToolCallUpdate{}}
    case _: Bad{}

def f_bags_valid_host(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BagValidity{}, +a0}, Con{Ok{T_BagValidity{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{Boo{}, K.bags_valid_host(a0, a1, a2)}
    case _: Bad{}

def f_both_true(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Nil{}}}: Ok{Boo{}, K.both_true(a0, a1)}
    case _: Bad{}

def f_resolve_bridge_from_title(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TitleKind{}, +a0}, Con{Ok{T_CallKind{}, +a1}, Con{Ok{T_BagValidity{}, +a2}, Con{Ok{T_BagValidity{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Boo{}, +a5}, Nil{}}}}}}}: Ok{Boo{}, K.resolve_bridge_from_title(a0, a1, a2, a3, a4, a5)}
    case _: Bad{}

def f_resolve_bridge_target(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ToolNameKind{}, +a0}, Con{Ok{T_TitleKind{}, +a1}, Con{Ok{T_CallKind{}, +a2}, Con{Ok{T_BagValidity{}, +a3}, Con{Ok{T_BagValidity{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Nil{}}}}}}}}: Ok{Boo{}, K.resolve_bridge_target(a0, a1, a2, a3, a4, a5, a6)}
    case _: Bad{}

def f_pick_allow_outcome(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptionAvail{}, +a0}, Nil{}}: Ok{T_PermOutcome{}, K.pick_allow_outcome(a0)}
    case _: Bad{}

def f_pick_reject_outcome(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_OptionAvail{}, +a0}, Nil{}}: Ok{T_PermOutcome{}, K.pick_reject_outcome(a0)}
    case _: Bad{}

def f_finalize_permission(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{T_OptionAvail{}, +a5}, Nil{}}}}}}}: Ok{T_PermDecision{}, K.finalize_permission(a0, a1, a2, a3, a4, a5)}
    case _: Bad{}

def f_decide_permission(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PermLane{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{T_ToolNameKind{}, +a5}, Con{Ok{T_TitleKind{}, +a6}, Con{Ok{T_CallKind{}, +a7}, Con{Ok{T_BagValidity{}, +a8}, Con{Ok{T_BagValidity{}, +a9}, Con{Ok{Boo{}, +a10}, Con{Ok{Boo{}, +a11}, Con{Ok{T_OptionAvail{}, +a12}, Nil{}}}}}}}}}}}}}}: Ok{T_PermDecision{}, K.decide_permission(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)}
    case _: Bad{}

def f_guard_provider_verdict(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ToolStatus{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{T_GuardVerdict{}, K.guard_provider_verdict(a0, a1, a2)}
    case _: Bad{}

def f_guard_provider_by_name(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ToolStatus{}, +a0}, Con{Ok{T_ToolNameKind{}, +a1}, Con{Ok{T_TitleKind{}, +a2}, Con{Ok{T_CallKind{}, +a3}, Con{Ok{T_BagValidity{}, +a4}, Con{Ok{T_BagValidity{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Con{Ok{Boo{}, +a8}, Nil{}}}}}}}}}}: Ok{T_GuardVerdict{}, K.guard_provider_by_name(a0, a1, a2, a3, a4, a5, a6, a7, a8)}
    case _: Bad{}

def f_guard_pending_mcp_bags(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BagValidity{}, +a0}, Con{Ok{T_BagValidity{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_GuardVerdict{}, K.guard_pending_mcp_bags(a0, a1, a2, a3)}
    case _: Bad{}

def f_guard_provider_pending_call(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ToolNameKind{}, +a0}, Con{Ok{T_TitleKind{}, +a1}, Con{Ok{T_CallKind{}, +a2}, Con{Ok{T_BagValidity{}, +a3}, Con{Ok{T_BagValidity{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Nil{}}}}}}}}}: Ok{T_GuardVerdict{}, K.guard_provider_pending_call(a0, a1, a2, a3, a4, a5, a6, a7)}
    case _: Bad{}

def f_guard_tool_update(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PermLane{}, +a0}, Con{Ok{T_UpdateKind{}, +a1}, Con{Ok{T_ToolStatus{}, +a2}, Con{Ok{T_ToolNameKind{}, +a3}, Con{Ok{T_TitleKind{}, +a4}, Con{Ok{T_CallKind{}, +a5}, Con{Ok{T_BagValidity{}, +a6}, Con{Ok{T_BagValidity{}, +a7}, Con{Ok{Boo{}, +a8}, Con{Ok{Boo{}, +a9}, Con{Ok{Boo{}, +a10}, Nil{}}}}}}}}}}}}: Ok{T_GuardVerdict{}, K.guard_tool_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)}
    case _: Bad{}

def f_decision_allowed(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_PermDecision{}, +a0}, Nil{}}: Ok{Boo{}, L.decision_allowed(a0)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_BagValidity{}, x}, Con{Ok{T_BagValidity{}, y}, Nil{}}}}: Ok{T_BagValidity{}, Bool.pick(K.BagValidity, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_TitleKind{}, x}, Con{Ok{T_TitleKind{}, y}, Nil{}}}}: Ok{T_TitleKind{}, Bool.pick(K.TitleKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CallKind{}, x}, Con{Ok{T_CallKind{}, y}, Nil{}}}}: Ok{T_CallKind{}, Bool.pick(K.CallKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ToolNameKind{}, x}, Con{Ok{T_ToolNameKind{}, y}, Nil{}}}}: Ok{T_ToolNameKind{}, Bool.pick(K.ToolNameKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_OptionAvail{}, x}, Con{Ok{T_OptionAvail{}, y}, Nil{}}}}: Ok{T_OptionAvail{}, Bool.pick(K.OptionAvail, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PermOutcome{}, x}, Con{Ok{T_PermOutcome{}, y}, Nil{}}}}: Ok{T_PermOutcome{}, Bool.pick(K.PermOutcome, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PermDecision{}, x}, Con{Ok{T_PermDecision{}, y}, Nil{}}}}: Ok{T_PermDecision{}, Bool.pick(K.PermDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_PermLane{}, x}, Con{Ok{T_PermLane{}, y}, Nil{}}}}: Ok{T_PermLane{}, Bool.pick(K.PermLane, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ToolStatus{}, x}, Con{Ok{T_ToolStatus{}, y}, Nil{}}}}: Ok{T_ToolStatus{}, Bool.pick(K.ToolStatus, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_GuardVerdict{}, x}, Con{Ok{T_GuardVerdict{}, y}, Nil{}}}}: Ok{T_GuardVerdict{}, Bool.pick(K.GuardVerdict, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_UpdateKind{}, x}, Con{Ok{T_UpdateKind{}, y}, Nil{}}}}: Ok{T_UpdateKind{}, Bool.pick(K.UpdateKind, c, x, y)}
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
  lazy_val(String.eq(s, "agAbsent"), _ => c_BagAbsent(xs), _ => lazy_val(String.eq(s, "agValidHost"), _ => c_BagValidHost(xs), _ => lazy_val(String.eq(s, "agInvalid"), _ => c_BagInvalid(xs), _ => Bad{})))

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "efuseCancel"), _ => c_GuardRefuseCancel(xs), _ => lazy_val(String.eq(s, "efuseCancelAndAbort"), _ => c_GuardRefuseCancelAndAbort(xs), _ => Bad{}))

def name_t_go_12(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 73), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "llow"), _ => c_GuardAllow(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "gnore"), _ => c_GuardIgnore(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_13(xs, r), _ => Bad{})))

def name_t_n_11(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_12(xs, c, r)

def name_t_go_10(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_11(xs, r), _ => Bad{})

def name_t_n_9(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_10(xs, c, r)

def name_t_go_8(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_9(xs, r), _ => Bad{})

def name_t_n_7(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_8(xs, c, r)

def name_t_go_6(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_7(xs, r), _ => Bad{})

def name_t_n_5(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_6(xs, c, r)

def name_t_go_4(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 117), _ => name_t_n_5(xs, r), _ => Bad{})

def name_t_n_3(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_4(xs, c, r)

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "indExecute"), _ => c_KindExecute(xs), _ => lazy_val(String.eq(s, "indOther"), _ => c_KindOther(xs), _ => Bad{}))

def name_t_n_15(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "kOptionAvail"), _ => c_MkOptionAvail(xs), _ => lazy_val(String.eq(s, "kPermDecision"), _ => c_MkPermDecision(xs), _ => Bad{}))

def name_t_go_23(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 72), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => lazy_val(String.eq(r, "ridgeCanonical"), _ => c_NameBridgeCanonical(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "allMcpTool"), _ => c_NameCallMcpTool(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 72), _ => lazy_val(String.eq(r, "armlessBuiltin"), _ => c_NameHarmlessBuiltin(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_NameNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ther"), _ => c_NameOther(xs), _ => Bad{}), _ => Bad{}))))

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
  lazy_val(U32.is_eq(c, 109), _ => name_t_n_20(xs, r), _ => Bad{})

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_go_17(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_18(xs, r), _ => Bad{})

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_17(xs, c, r)

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "rmProvider"), _ => c_PermProvider(xs), _ => lazy_val(String.eq(s, "rmSubscription"), _ => c_PermSubscription(xs), _ => Bad{}))

def name_t_n_33(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "llowOnce"), _ => c_PickAllowOnce(xs), _ => lazy_val(String.eq(s, "llowAlways"), _ => c_PickAllowAlways(xs), _ => Bad{}))

def name_t_n_34(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ejectOnce"), _ => c_PickRejectOnce(xs), _ => lazy_val(String.eq(s, "ejectAlways"), _ => c_PickRejectAlways(xs), _ => Bad{}))

def name_t_go_32(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_33(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "ancel"), _ => c_PickCancel(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_34(xs, r), _ => Bad{})))

def name_t_n_31(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_32(xs, c, r)

def name_t_go_30(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 107), _ => name_t_n_31(xs, r), _ => Bad{})

def name_t_n_29(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_30(xs, c, r)

def name_t_go_28(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_29(xs, r), _ => Bad{})

def name_t_n_27(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_28(xs, c, r)

def name_t_go_25(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_26(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_27(xs, r), _ => Bad{}))

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_25(xs, c, r)

def name_t_n_35(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "tatPending"), _ => c_StatPending(xs), _ => lazy_val(String.eq(s, "tatActive"), _ => c_StatActive(xs), _ => lazy_val(String.eq(s, "tatTerminal"), _ => c_StatTerminal(xs), _ => Bad{})))

def name_t_n_46(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "cpBridge"), _ => c_TitleMcpBridge(xs), _ => lazy_val(String.eq(s, "cpOther"), _ => c_TitleMcpOther(xs), _ => Bad{}))

def name_t_go_45(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => lazy_val(String.eq(r, "ridgeCanonical"), _ => c_TitleBridgeCanonical(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => lazy_val(String.eq(r, "allMcpTool"), _ => c_TitleCallMcpTool(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_46(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "one"), _ => c_TitleNone(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ther"), _ => c_TitleOther(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_44(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_45(xs, c, r)

def name_t_go_43(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_44(xs, r), _ => Bad{})

def name_t_n_42(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_43(xs, c, r)

def name_t_go_41(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 108), _ => name_t_n_42(xs, r), _ => Bad{})

def name_t_n_40(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_41(xs, c, r)

def name_t_go_39(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_40(xs, r), _ => Bad{})

def name_t_n_38(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_39(xs, c, r)

def name_t_go_37(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_38(xs, r), _ => Bad{})

def name_t_n_36(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_37(xs, c, r)

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "pdToolCall"), _ => c_UpdToolCall(xs), _ => lazy_val(String.eq(s, "pdToolCallUpdate"), _ => c_UpdToolCallUpdate(xs), _ => Bad{}))

def name_t_n_50(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "t_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "t_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "t_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_go_49(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 97), _ => lazy_val(String.eq(r, "gs_valid_host"), _ => f_bags_valid_host(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 105), _ => name_t_n_50(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "th_true"), _ => f_both_true(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_48(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_49(xs, c, r)

def name_t_n_51(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ecide_permission"), _ => f_decide_permission(xs), _ => lazy_val(String.eq(s, "ecision_allowed"), _ => f_decision_allowed(xs), _ => Bad{}))

def name_t_n_52(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "alse"), _ => c_false(xs), _ => lazy_val(String.eq(s, "inalize_permission"), _ => f_finalize_permission(xs), _ => Bad{}))

def name_t_n_67(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ovider_verdict"), _ => f_guard_provider_verdict(xs), _ => lazy_val(String.eq(s, "ovider_by_name"), _ => f_guard_provider_by_name(xs), _ => lazy_val(String.eq(s, "ovider_pending_call"), _ => f_guard_provider_pending_call(xs), _ => Bad{})))

def name_t_go_66(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "nding_mcp_bags"), _ => f_guard_pending_mcp_bags(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_67(xs, r), _ => Bad{}))

def name_t_n_65(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_66(xs, c, r)

def name_t_go_64(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_65(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "ool_update"), _ => f_guard_tool_update(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_63(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_64(xs, c, r)

def name_t_go_62(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_63(xs, r), _ => Bad{})

def name_t_n_61(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_62(xs, c, r)

def name_t_go_60(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_61(xs, r), _ => Bad{})

def name_t_n_59(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_60(xs, c, r)

def name_t_go_58(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_59(xs, r), _ => Bad{})

def name_t_n_57(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_58(xs, c, r)

def name_t_go_56(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_57(xs, r), _ => Bad{})

def name_t_n_55(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_56(xs, c, r)

def name_t_go_54(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 117), _ => name_t_n_55(xs, r), _ => Bad{})

def name_t_n_53(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_54(xs, c, r)

def name_t_n_68(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{}))

def name_t_n_69(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{}))

def name_t_n_70(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ick_allow_outcome"), _ => f_pick_allow_outcome(xs), _ => lazy_val(String.eq(s, "ick_reject_outcome"), _ => f_pick_reject_outcome(xs), _ => Bad{}))

def name_t_n_71(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "esolve_bridge_from_title"), _ => f_resolve_bridge_from_title(xs), _ => lazy_val(String.eq(s, "esolve_bridge_target"), _ => f_resolve_bridge_target(xs), _ => Bad{}))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 100), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_lt(c, 75), _ => lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_eq(c, 66), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 71), _ => name_t_n_3(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 75), _ => name_t_n_14(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_15(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 78), _ => name_t_n_16(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 80), _ => name_t_n_24(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 83), _ => name_t_n_35(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => name_t_n_36(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_eq(c, 85), _ => name_t_n_47(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_48(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "ond"), _ => p_cond(xs), _ => Bad{}), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_lt(c, 103), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 100), _ => name_t_n_51(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "qb"), _ => p_eqb(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_52(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 103), _ => name_t_n_53(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_68(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_69(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_eq(c, 110), _ => lazy_val(String.eq(r, "ot"), _ => p_not(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_70(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_71(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "uc"), _ => c_suc(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "rue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_BagValidity{}, K.BagAbsent{}}: Some{Open{"BagAbsent", []}}
    case Ok{T_BagValidity{}, K.BagValidHost{}}: Some{Open{"BagValidHost", []}}
    case Ok{T_BagValidity{}, K.BagInvalid{}}: Some{Open{"BagInvalid", []}}
    case Ok{T_TitleKind{}, K.TitleNone{}}: Some{Open{"TitleNone", []}}
    case Ok{T_TitleKind{}, K.TitleBridgeCanonical{}}: Some{Open{"TitleBridgeCanonical", []}}
    case Ok{T_TitleKind{}, K.TitleCallMcpTool{}}: Some{Open{"TitleCallMcpTool", []}}
    case Ok{T_TitleKind{}, K.TitleMcpBridge{}}: Some{Open{"TitleMcpBridge", []}}
    case Ok{T_TitleKind{}, K.TitleMcpOther{}}: Some{Open{"TitleMcpOther", []}}
    case Ok{T_TitleKind{}, K.TitleOther{}}: Some{Open{"TitleOther", []}}
    case Ok{T_CallKind{}, K.KindExecute{}}: Some{Open{"KindExecute", []}}
    case Ok{T_CallKind{}, K.KindOther{}}: Some{Open{"KindOther", []}}
    case Ok{T_ToolNameKind{}, K.NameNone{}}: Some{Open{"NameNone", []}}
    case Ok{T_ToolNameKind{}, K.NameBridgeCanonical{}}: Some{Open{"NameBridgeCanonical", []}}
    case Ok{T_ToolNameKind{}, K.NameCallMcpTool{}}: Some{Open{"NameCallMcpTool", []}}
    case Ok{T_ToolNameKind{}, K.NameHarmlessBuiltin{}}: Some{Open{"NameHarmlessBuiltin", []}}
    case Ok{T_ToolNameKind{}, K.NameOther{}}: Some{Open{"NameOther", []}}
    case Ok{T_OptionAvail{}, K.MkOptionAvail{a0, a1, a2, a3}}: Some{Open{"MkOptionAvail", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}]}}
    case Ok{T_PermOutcome{}, K.PickAllowOnce{}}: Some{Open{"PickAllowOnce", []}}
    case Ok{T_PermOutcome{}, K.PickAllowAlways{}}: Some{Open{"PickAllowAlways", []}}
    case Ok{T_PermOutcome{}, K.PickRejectOnce{}}: Some{Open{"PickRejectOnce", []}}
    case Ok{T_PermOutcome{}, K.PickRejectAlways{}}: Some{Open{"PickRejectAlways", []}}
    case Ok{T_PermOutcome{}, K.PickCancel{}}: Some{Open{"PickCancel", []}}
    case Ok{T_PermDecision{}, K.MkPermDecision{a0, a1}}: Some{Open{"MkPermDecision", [Ok{Boo{}, a0}, Ok{T_PermOutcome{}, a1}]}}
    case Ok{T_PermLane{}, K.PermProvider{}}: Some{Open{"PermProvider", []}}
    case Ok{T_PermLane{}, K.PermSubscription{}}: Some{Open{"PermSubscription", []}}
    case Ok{T_ToolStatus{}, K.StatPending{}}: Some{Open{"StatPending", []}}
    case Ok{T_ToolStatus{}, K.StatActive{}}: Some{Open{"StatActive", []}}
    case Ok{T_ToolStatus{}, K.StatTerminal{}}: Some{Open{"StatTerminal", []}}
    case Ok{T_GuardVerdict{}, K.GuardAllow{}}: Some{Open{"GuardAllow", []}}
    case Ok{T_GuardVerdict{}, K.GuardIgnore{}}: Some{Open{"GuardIgnore", []}}
    case Ok{T_GuardVerdict{}, K.GuardRefuseCancel{}}: Some{Open{"GuardRefuseCancel", []}}
    case Ok{T_GuardVerdict{}, K.GuardRefuseCancelAndAbort{}}: Some{Open{"GuardRefuseCancelAndAbort", []}}
    case Ok{T_UpdateKind{}, K.UpdToolCall{}}: Some{Open{"UpdToolCall", []}}
    case Ok{T_UpdateKind{}, K.UpdToolCallUpdate{}}: Some{Open{"UpdToolCallUpdate", []}}
    case _: None{}

def is_constructor_n_2(+s: String) -> Bool:
  lazy_bool(String.eq(s, "agAbsent"), _ => True{}, _ => lazy_bool(String.eq(s, "agValidHost"), _ => True{}, _ => lazy_bool(String.eq(s, "agInvalid"), _ => True{}, _ => False{})))

def is_constructor_n_13(+s: String) -> Bool:
  lazy_bool(String.eq(s, "efuseCancel"), _ => True{}, _ => lazy_bool(String.eq(s, "efuseCancelAndAbort"), _ => True{}, _ => False{}))

def is_constructor_go_12(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 73), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "llow"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "gnore"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_13(r), _ => False{})))

def is_constructor_n_11(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_12(c, r)

def is_constructor_go_10(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 100), _ => is_constructor_n_11(r), _ => False{})

def is_constructor_n_9(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_10(c, r)

def is_constructor_go_8(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_9(r), _ => False{})

def is_constructor_n_7(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_8(c, r)

def is_constructor_go_6(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_7(r), _ => False{})

def is_constructor_n_5(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_6(c, r)

def is_constructor_go_4(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 117), _ => is_constructor_n_5(r), _ => False{})

def is_constructor_n_3(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_4(c, r)

def is_constructor_n_14(+s: String) -> Bool:
  lazy_bool(String.eq(s, "indExecute"), _ => True{}, _ => lazy_bool(String.eq(s, "indOther"), _ => True{}, _ => False{}))

def is_constructor_n_15(+s: String) -> Bool:
  lazy_bool(String.eq(s, "kOptionAvail"), _ => True{}, _ => lazy_bool(String.eq(s, "kPermDecision"), _ => True{}, _ => False{}))

def is_constructor_go_23(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 72), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => lazy_bool(String.eq(r, "ridgeCanonical"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "allMcpTool"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 72), _ => lazy_bool(String.eq(r, "armlessBuiltin"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ther"), _ => True{}, _ => False{}), _ => False{}))))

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
  lazy_bool(U32.is_eq(c, 109), _ => is_constructor_n_20(r), _ => False{})

def is_constructor_n_18(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_19(c, r)

def is_constructor_go_17(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_18(r), _ => False{})

def is_constructor_n_16(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_17(c, r)

def is_constructor_n_26(+s: String) -> Bool:
  lazy_bool(String.eq(s, "rmProvider"), _ => True{}, _ => lazy_bool(String.eq(s, "rmSubscription"), _ => True{}, _ => False{}))

def is_constructor_n_33(+s: String) -> Bool:
  lazy_bool(String.eq(s, "llowOnce"), _ => True{}, _ => lazy_bool(String.eq(s, "llowAlways"), _ => True{}, _ => False{}))

def is_constructor_n_34(+s: String) -> Bool:
  lazy_bool(String.eq(s, "ejectOnce"), _ => True{}, _ => lazy_bool(String.eq(s, "ejectAlways"), _ => True{}, _ => False{}))

def is_constructor_go_32(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_33(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "ancel"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_34(r), _ => False{})))

def is_constructor_n_31(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_32(c, r)

def is_constructor_go_30(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 107), _ => is_constructor_n_31(r), _ => False{})

def is_constructor_n_29(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_30(c, r)

def is_constructor_go_28(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 99), _ => is_constructor_n_29(r), _ => False{})

def is_constructor_n_27(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_28(c, r)

def is_constructor_go_25(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 105), _ => lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_26(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_27(r), _ => False{}))

def is_constructor_n_24(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_25(c, r)

def is_constructor_n_35(+s: String) -> Bool:
  lazy_bool(String.eq(s, "tatPending"), _ => True{}, _ => lazy_bool(String.eq(s, "tatActive"), _ => True{}, _ => lazy_bool(String.eq(s, "tatTerminal"), _ => True{}, _ => False{})))

def is_constructor_n_46(+s: String) -> Bool:
  lazy_bool(String.eq(s, "cpBridge"), _ => True{}, _ => lazy_bool(String.eq(s, "cpOther"), _ => True{}, _ => False{}))

def is_constructor_go_45(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => lazy_bool(String.eq(r, "ridgeCanonical"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 67), _ => lazy_bool(String.eq(r, "allMcpTool"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_46(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "one"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ther"), _ => True{}, _ => False{}), _ => False{}))))

def is_constructor_n_44(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_45(c, r)

def is_constructor_go_43(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_44(r), _ => False{})

def is_constructor_n_42(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_43(c, r)

def is_constructor_go_41(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 108), _ => is_constructor_n_42(r), _ => False{})

def is_constructor_n_40(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_41(c, r)

def is_constructor_go_39(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_40(r), _ => False{})

def is_constructor_n_38(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_39(c, r)

def is_constructor_go_37(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_38(r), _ => False{})

def is_constructor_n_36(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_37(c, r)

def is_constructor_n_47(+s: String) -> Bool:
  lazy_bool(String.eq(s, "pdToolCall"), _ => True{}, _ => lazy_bool(String.eq(s, "pdToolCallUpdate"), _ => True{}, _ => False{}))

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_eq(c, 66), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 75), _ => lazy_bool(U32.is_eq(c, 71), _ => is_constructor_n_3(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 75), _ => is_constructor_n_14(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_15(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 78), _ => is_constructor_n_16(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 80), _ => is_constructor_n_24(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 83), _ => is_constructor_n_35(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 84), _ => is_constructor_n_36(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => is_constructor_n_47(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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




law back_bags_valid_host_1:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagValidHost{}, K.BagAbsent{}, bags_agree) == True{} : Bool}
def back_bags_valid_host_1(bags_agree):
  {==}

law back_bags_valid_host_2:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagValidHost{}, K.BagValidHost{}, bags_agree) == bags_agree : Bool}
def back_bags_valid_host_2(bags_agree):
  {==}

law back_bags_valid_host_3:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagValidHost{}, K.BagInvalid{}, bags_agree) == False{} : Bool}
def back_bags_valid_host_3(bags_agree):
  {==}

law back_bags_valid_host_4:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagAbsent{}, K.BagValidHost{}, bags_agree) == True{} : Bool}
def back_bags_valid_host_4(bags_agree):
  {==}

law back_bags_valid_host_5:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagAbsent{}, K.BagAbsent{}, bags_agree) == False{} : Bool}
def back_bags_valid_host_5(bags_agree):
  {==}

law back_bags_valid_host_6:
  for bags_agree: Bool
  {K.bags_valid_host(K.BagAbsent{}, K.BagInvalid{}, bags_agree) == False{} : Bool}
def back_bags_valid_host_6(bags_agree):
  {==}

law back_bags_valid_host_7:
  for args_bag: K.BagValidity
  for bags_agree: Bool
  {K.bags_valid_host(K.BagInvalid{}, args_bag, bags_agree) == False{} : Bool}
def back_bags_valid_host_7(args_bag, bags_agree):
  {==}

law back_both_true_1:
  {K.both_true(True{}, True{}) == True{} : Bool}
def back_both_true_1():
  {==}

law back_both_true_2:
  {K.both_true(True{}, False{}) == False{} : Bool}
def back_both_true_2():
  {==}

law back_both_true_3:
  for b: Bool
  {K.both_true(False{}, b) == False{} : Bool}
def back_both_true_3(b):
  {==}

law back_resolve_bridge_from_title_1:
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleBridgeCanonical{}, K.KindExecute{}, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_from_title_1(raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_2:
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleBridgeCanonical{}, K.KindOther{}, raw_bag, args_bag, bags_agree, title_matches_bag) == True{} : Bool}
def back_resolve_bridge_from_title_2(raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_3:
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleCallMcpTool{}, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == K.bags_valid_host(raw_bag, args_bag, bags_agree) : Bool}
def back_resolve_bridge_from_title_3(call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_4:
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleMcpBridge{}, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == K.both_true(K.bags_valid_host(raw_bag, args_bag, bags_agree), title_matches_bag) : Bool}
def back_resolve_bridge_from_title_4(call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_5:
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleMcpOther{}, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_from_title_5(call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_6:
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleNone{}, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_from_title_6(call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_from_title_7:
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_from_title(K.TitleOther{}, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_from_title_7(call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_target_1:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_target(K.NameBridgeCanonical{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == True{} : Bool}
def back_resolve_bridge_target_1(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_target_2:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_target(K.NameCallMcpTool{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == K.bags_valid_host(raw_bag, args_bag, bags_agree) : Bool}
def back_resolve_bridge_target_2(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_target_3:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_target(K.NameHarmlessBuiltin{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_target_3(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_target_4:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_target(K.NameOther{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == False{} : Bool}
def back_resolve_bridge_target_4(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_resolve_bridge_target_5:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  {K.resolve_bridge_target(K.NameNone{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) == K.resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag) : Bool}
def back_resolve_bridge_target_5(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag):
  {==}

law back_pick_allow_outcome_1:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{True{}, v0, v1, v2}) == K.PickAllowOnce{} : K.PermOutcome}
def back_pick_allow_outcome_1(v0, v1, v2):
  {==}

law back_pick_allow_outcome_2:
  for v0: Bool
  for v1: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{False{}, True{}, v0, v1}) == K.PickAllowAlways{} : K.PermOutcome}
def back_pick_allow_outcome_2(v0, v1):
  {==}

law back_pick_allow_outcome_3:
  for v0: Bool
  for v1: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{False{}, False{}, v0, v1}) == K.PickCancel{} : K.PermOutcome}
def back_pick_allow_outcome_3(v0, v1):
  {==}

law back_pick_reject_outcome_1:
  for v0: Bool
  for v1: Bool
  for v2: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{v0, v1, True{}, v2}) == K.PickRejectOnce{} : K.PermOutcome}
def back_pick_reject_outcome_1(v0, v1, v2):
  {==}

law back_pick_reject_outcome_2:
  for v0: Bool
  for v1: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{v0, v1, False{}, True{}}) == K.PickRejectAlways{} : K.PermOutcome}
def back_pick_reject_outcome_2(v0, v1):
  {==}

law back_pick_reject_outcome_3:
  for v0: Bool
  for v1: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{v0, v1, False{}, False{}}) == K.PickCancel{} : K.PermOutcome}
def back_pick_reject_outcome_3(v0, v1):
  {==}

law back_finalize_permission_1:
  for opts: K.OptionAvail
  {K.finalize_permission(True{}, True{}, True{}, True{}, True{}, opts) == K.MkPermDecision{True{}, K.pick_allow_outcome(opts)} : K.PermDecision}
def back_finalize_permission_1(opts):
  {==}

law back_finalize_permission_2:
  for opts: K.OptionAvail
  {K.finalize_permission(True{}, True{}, True{}, True{}, False{}, opts) == K.MkPermDecision{False{}, K.pick_reject_outcome(opts)} : K.PermDecision}
def back_finalize_permission_2(opts):
  {==}

law back_finalize_permission_3:
  for bridge_ok: Bool
  for opts: K.OptionAvail
  {K.finalize_permission(True{}, True{}, True{}, False{}, bridge_ok, opts) == K.MkPermDecision{False{}, K.pick_reject_outcome(opts)} : K.PermDecision}
def back_finalize_permission_3(bridge_ok, opts):
  {==}

law back_finalize_permission_4:
  for in_allowlist: Bool
  for bridge_ok: Bool
  for opts: K.OptionAvail
  {K.finalize_permission(True{}, True{}, False{}, in_allowlist, bridge_ok, opts) == K.MkPermDecision{False{}, K.pick_reject_outcome(opts)} : K.PermDecision}
def back_finalize_permission_4(in_allowlist, bridge_ok, opts):
  {==}

law back_finalize_permission_5:
  for tool_call_id_ok: Bool
  for in_allowlist: Bool
  for bridge_ok: Bool
  for opts: K.OptionAvail
  {K.finalize_permission(True{}, False{}, tool_call_id_ok, in_allowlist, bridge_ok, opts) == K.MkPermDecision{False{}, K.pick_reject_outcome(opts)} : K.PermDecision}
def back_finalize_permission_5(tool_call_id_ok, in_allowlist, bridge_ok, opts):
  {==}

law back_finalize_permission_6:
  for turn_active: Bool
  for tool_call_id_ok: Bool
  for in_allowlist: Bool
  for bridge_ok: Bool
  for opts: K.OptionAvail
  {K.finalize_permission(False{}, turn_active, tool_call_id_ok, in_allowlist, bridge_ok, opts) == K.MkPermDecision{False{}, K.pick_reject_outcome(opts)} : K.PermDecision}
def back_finalize_permission_6(turn_active, tool_call_id_ok, in_allowlist, bridge_ok, opts):
  {==}

law back_decide_permission_1:
  for session_ok: Bool
  for turn_active: Bool
  for tool_call_id_ok: Bool
  for in_allowlist: Bool
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for opts: K.OptionAvail
  {K.decide_permission(K.PermSubscription{}, session_ok, turn_active, tool_call_id_ok, in_allowlist, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, opts) == K.MkPermDecision{False{}, K.PickCancel{}} : K.PermDecision}
def back_decide_permission_1(session_ok, turn_active, tool_call_id_ok, in_allowlist, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, opts):
  {==}

law back_decide_permission_2:
  for session_ok: Bool
  for turn_active: Bool
  for tool_call_id_ok: Bool
  for in_allowlist: Bool
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for opts: K.OptionAvail
  {K.decide_permission(K.PermProvider{}, session_ok, turn_active, tool_call_id_ok, in_allowlist, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, opts) == K.finalize_permission(session_ok, turn_active, tool_call_id_ok, in_allowlist, K.resolve_bridge_target(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag), opts) : K.PermDecision}
def back_decide_permission_2(session_ok, turn_active, tool_call_id_ok, in_allowlist, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, opts):
  {==}

law back_guard_provider_verdict_1:
  {K.guard_provider_verdict(K.StatTerminal{}, True{}, True{}) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_provider_verdict_1():
  {==}

law back_guard_provider_verdict_2:
  {K.guard_provider_verdict(K.StatTerminal{}, True{}, False{}) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_provider_verdict_2():
  {==}

law back_guard_provider_verdict_3:
  for bridge_ok: Bool
  {K.guard_provider_verdict(K.StatTerminal{}, False{}, bridge_ok) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_provider_verdict_3(bridge_ok):
  {==}

law back_guard_provider_verdict_4:
  {K.guard_provider_verdict(K.StatPending{}, True{}, True{}) == K.GuardAllow{} : K.GuardVerdict}
def back_guard_provider_verdict_4():
  {==}

law back_guard_provider_verdict_5:
  {K.guard_provider_verdict(K.StatPending{}, True{}, False{}) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_provider_verdict_5():
  {==}

law back_guard_provider_verdict_6:
  for bridge_ok: Bool
  {K.guard_provider_verdict(K.StatPending{}, False{}, bridge_ok) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_provider_verdict_6(bridge_ok):
  {==}

law back_guard_provider_verdict_7:
  {K.guard_provider_verdict(K.StatActive{}, True{}, True{}) == K.GuardAllow{} : K.GuardVerdict}
def back_guard_provider_verdict_7():
  {==}

law back_guard_provider_verdict_8:
  {K.guard_provider_verdict(K.StatActive{}, True{}, False{}) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def back_guard_provider_verdict_8():
  {==}

law back_guard_provider_verdict_9:
  for bridge_ok: Bool
  {K.guard_provider_verdict(K.StatActive{}, False{}, bridge_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def back_guard_provider_verdict_9(bridge_ok):
  {==}

law back_guard_provider_by_name_1:
  for status: K.ToolStatus
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_by_name(status, K.NameHarmlessBuiltin{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardAllow{} : K.GuardVerdict}
def back_guard_provider_by_name_1(status, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_by_name_2:
  for status: K.ToolStatus
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_by_name(status, K.NameNone{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(status, in_allowlist, K.resolve_bridge_target(K.NameNone{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)) : K.GuardVerdict}
def back_guard_provider_by_name_2(status, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_by_name_3:
  for status: K.ToolStatus
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_by_name(status, K.NameBridgeCanonical{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(status, in_allowlist, K.resolve_bridge_target(K.NameBridgeCanonical{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)) : K.GuardVerdict}
def back_guard_provider_by_name_3(status, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_by_name_4:
  for status: K.ToolStatus
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_by_name(status, K.NameCallMcpTool{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(status, in_allowlist, K.resolve_bridge_target(K.NameCallMcpTool{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)) : K.GuardVerdict}
def back_guard_provider_by_name_4(status, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_by_name_5:
  for status: K.ToolStatus
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_by_name(status, K.NameOther{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(status, in_allowlist, K.resolve_bridge_target(K.NameOther{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)) : K.GuardVerdict}
def back_guard_provider_by_name_5(status, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_1:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagAbsent{}, K.BagAbsent{}, bags_agree, in_allowlist) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_pending_mcp_bags_1(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_2:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagAbsent{}, K.BagValidHost{}, bags_agree, in_allowlist) == K.guard_provider_verdict(K.StatPending{}, in_allowlist, True{}) : K.GuardVerdict}
def back_guard_pending_mcp_bags_2(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_3:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagAbsent{}, K.BagInvalid{}, bags_agree, in_allowlist) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_pending_mcp_bags_3(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_4:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagValidHost{}, K.BagAbsent{}, bags_agree, in_allowlist) == K.guard_provider_verdict(K.StatPending{}, in_allowlist, True{}) : K.GuardVerdict}
def back_guard_pending_mcp_bags_4(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_5:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagValidHost{}, K.BagValidHost{}, bags_agree, in_allowlist) == K.guard_provider_verdict(K.StatPending{}, in_allowlist, bags_agree) : K.GuardVerdict}
def back_guard_pending_mcp_bags_5(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_6:
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagValidHost{}, K.BagInvalid{}, bags_agree, in_allowlist) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_pending_mcp_bags_6(bags_agree, in_allowlist):
  {==}

law back_guard_pending_mcp_bags_7:
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for in_allowlist: Bool
  {K.guard_pending_mcp_bags(K.BagInvalid{}, args_bag, bags_agree, in_allowlist) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_pending_mcp_bags_7(args_bag, bags_agree, in_allowlist):
  {==}

law back_guard_provider_pending_call_1:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_pending_call(K.NameHarmlessBuiltin{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardAllow{} : K.GuardVerdict}
def back_guard_provider_pending_call_1(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_pending_call_2:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_pending_call(K.NameCallMcpTool{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_pending_mcp_bags(raw_bag, args_bag, bags_agree, in_allowlist) : K.GuardVerdict}
def back_guard_provider_pending_call_2(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_pending_call_3:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_pending_call(K.NameBridgeCanonical{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(K.StatPending{}, in_allowlist, True{}) : K.GuardVerdict}
def back_guard_provider_pending_call_3(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_pending_call_4:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_pending_call(K.NameOther{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardRefuseCancel{} : K.GuardVerdict}
def back_guard_provider_pending_call_4(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_provider_pending_call_5:
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_provider_pending_call(K.NameNone{}, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_verdict(K.StatPending{}, in_allowlist, K.resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)) : K.GuardVerdict}
def back_guard_provider_pending_call_5(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_1:
  for upd_kind: K.UpdateKind
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd_kind, K.StatTerminal{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_tool_update_1(upd_kind, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_2:
  for upd_kind: K.UpdateKind
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd_kind, K.StatPending{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def back_guard_tool_update_2(upd_kind, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_3:
  for upd_kind: K.UpdateKind
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd_kind, K.StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def back_guard_tool_update_3(upd_kind, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_4:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatTerminal{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_tool_update_4(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_5:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatPending{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_pending_call(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) : K.GuardVerdict}
def back_guard_tool_update_5(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_6:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_by_name(K.StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) : K.GuardVerdict}
def back_guard_tool_update_6(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_7:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatTerminal{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.GuardIgnore{} : K.GuardVerdict}
def back_guard_tool_update_7(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_8:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatPending{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_by_name(K.StatPending{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) : K.GuardVerdict}
def back_guard_tool_update_8(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_guard_tool_update_9:
  for name_kind: K.ToolNameKind
  for title_kind: K.TitleKind
  for call_kind: K.CallKind
  for raw_bag: K.BagValidity
  for args_bag: K.BagValidity
  for bags_agree: Bool
  for title_matches_bag: Bool
  for in_allowlist: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) == K.guard_provider_by_name(K.StatActive{}, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist) : K.GuardVerdict}
def back_guard_tool_update_9(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist):
  {==}

law back_decision_allowed_1:
  for v0: Bool
  for v1: K.PermOutcome
  {L.decision_allowed(K.MkPermDecision{v0, v1}) == v0 : Bool}
def back_decision_allowed_1(v0, v1):
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_bags_valid_host() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"bags_valid_host"}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Pa{El{Pa{Nm{"raw_bag"}}, Ar{"BagValidHost", [], Pa{El{Pa{Nm{"args_bag"}}, Ar{"BagAbsent", [], Nm{"true"}, Ar{"BagValidHost", [], Nm{"bags_agree"}, Ar{"BagInvalid", [], Nm{"false"}, No{}}}}}}, Ar{"BagAbsent", [], Pa{El{Pa{Nm{"args_bag"}}, Ar{"BagValidHost", [], Nm{"true"}, Ar{"BagAbsent", [], Nm{"false"}, Ar{"BagInvalid", [], Nm{"false"}, No{}}}}}}, Ar{"BagInvalid", [], Nm{"false"}, No{}}}}}}}]

def d_both_true() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"both_true"}, Nm{"a"}}, Nm{"b"}}, Pa{El{Pa{Nm{"a"}}, Ar{"true", [], Pa{El{Pa{Nm{"b"}}, Ar{"true", [], Nm{"true"}, Ar{"false", [], Nm{"false"}, No{}}}}}, Ar{"false", [], Nm{"false"}, No{}}}}}}]

def d_resolve_bridge_from_title() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_from_title"}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Pa{El{Pa{Nm{"title_kind"}}, Ar{"TitleBridgeCanonical", [], Pa{El{Pa{Nm{"call_kind"}}, Ar{"KindExecute", [], Nm{"false"}, Ar{"KindOther", [], Nm{"true"}, No{}}}}}, Ar{"TitleCallMcpTool", [], Pa{Ap{Ap{Ap{Nm{"bags_valid_host"}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}}, Ar{"TitleMcpBridge", [], Pa{Ap{Ap{Nm{"both_true"}, Pa{Pa{Ap{Ap{Ap{Nm{"bags_valid_host"}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}}}}, Pa{Nm{"title_matches_bag"}}}}, Ar{"TitleMcpOther", [], Nm{"false"}, Ar{"TitleNone", [], Nm{"false"}, Ar{"TitleOther", [], Nm{"false"}, No{}}}}}}}}}}]

def d_resolve_bridge_target() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Nm{"name_kind"}}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Pa{El{Pa{Nm{"name_kind"}}, Ar{"NameBridgeCanonical", [], Nm{"true"}, Ar{"NameCallMcpTool", [], Pa{Ap{Ap{Ap{Nm{"bags_valid_host"}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}}, Ar{"NameHarmlessBuiltin", [], Nm{"false"}, Ar{"NameOther", [], Nm{"false"}, Ar{"NameNone", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_from_title"}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}, No{}}}}}}}}}]

def d_pick_allow_outcome() -> List<&2, Eq>:
  [Eq{Ap{Nm{"pick_allow_outcome"}, Nm{"opts"}}, Pa{El{Pa{Nm{"opts"}}, Ar{"MkOptionAvail", ["b2r_local5", "b2r_local6", "b2r_local7", "b2r_local8"], Pa{El{Pa{Nm{"b2r_local5"}}, Ar{"true", [], Nm{"PickAllowOnce"}, Ar{"false", [], Pa{El{Pa{Nm{"b2r_local6"}}, Ar{"true", [], Nm{"PickAllowAlways"}, Ar{"false", [], Nm{"PickCancel"}, No{}}}}}, No{}}}}}, No{}}}}}]

def d_pick_reject_outcome() -> List<&2, Eq>:
  [Eq{Ap{Nm{"pick_reject_outcome"}, Nm{"opts"}}, Pa{El{Pa{Nm{"opts"}}, Ar{"MkOptionAvail", ["b2r_local9", "b2r_local10", "b2r_local11", "b2r_local12"], Pa{El{Pa{Nm{"b2r_local11"}}, Ar{"true", [], Nm{"PickRejectOnce"}, Ar{"false", [], Pa{El{Pa{Nm{"b2r_local12"}}, Ar{"true", [], Nm{"PickRejectAlways"}, Ar{"false", [], Nm{"PickCancel"}, No{}}}}}, No{}}}}}, No{}}}}}]

def d_finalize_permission() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"finalize_permission"}, Nm{"session_ok"}}, Nm{"turn_active"}}, Nm{"tool_call_id_ok"}}, Nm{"in_allowlist"}}, Nm{"bridge_ok"}}, Nm{"opts"}}, Pa{El{Pa{Nm{"session_ok"}}, Ar{"true", [], Pa{El{Pa{Nm{"turn_active"}}, Ar{"true", [], Pa{El{Pa{Nm{"tool_call_id_ok"}}, Ar{"true", [], Pa{El{Pa{Nm{"in_allowlist"}}, Ar{"true", [], Pa{El{Pa{Nm{"bridge_ok"}}, Ar{"true", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"true"}}}, Pa{Pa{Ap{Nm{"pick_allow_outcome"}, Pa{Nm{"opts"}}}}}}}, Ar{"false", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Pa{Ap{Nm{"pick_reject_outcome"}, Pa{Nm{"opts"}}}}}}}, No{}}}}}, Ar{"false", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Pa{Ap{Nm{"pick_reject_outcome"}, Pa{Nm{"opts"}}}}}}}, No{}}}}}, Ar{"false", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Pa{Ap{Nm{"pick_reject_outcome"}, Pa{Nm{"opts"}}}}}}}, No{}}}}}, Ar{"false", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Pa{Ap{Nm{"pick_reject_outcome"}, Pa{Nm{"opts"}}}}}}}, No{}}}}}, Ar{"false", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Pa{Ap{Nm{"pick_reject_outcome"}, Pa{Nm{"opts"}}}}}}}, No{}}}}}}]

def d_decide_permission() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"lane"}}, Nm{"session_ok"}}, Nm{"turn_active"}}, Nm{"tool_call_id_ok"}}, Nm{"in_allowlist"}}, Nm{"name_kind"}}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Nm{"opts"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"PermSubscription", [], Pa{Ap{Ap{Nm{"MkPermDecision"}, Pa{Nm{"false"}}}, Pa{Nm{"PickCancel"}}}}, Ar{"PermProvider", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"finalize_permission"}, Pa{Nm{"session_ok"}}}, Pa{Nm{"turn_active"}}}, Pa{Nm{"tool_call_id_ok"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Pa{Nm{"name_kind"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}, Pa{Nm{"opts"}}}}, No{}}}}}}]

def d_guard_provider_verdict() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Nm{"status"}}, Nm{"in_allowlist"}}, Nm{"bridge_ok"}}, Pa{El{Pa{Nm{"status"}}, Ar{"StatTerminal", [], Pa{El{Pa{Nm{"in_allowlist"}}, Ar{"true", [], Pa{El{Pa{Nm{"bridge_ok"}}, Ar{"true", [], Nm{"GuardIgnore"}, Ar{"false", [], Nm{"GuardIgnore"}, No{}}}}}, Ar{"false", [], Nm{"GuardIgnore"}, No{}}}}}, Ar{"StatPending", [], Pa{El{Pa{Nm{"in_allowlist"}}, Ar{"true", [], Pa{El{Pa{Nm{"bridge_ok"}}, Ar{"true", [], Nm{"GuardAllow"}, Ar{"false", [], Nm{"GuardRefuseCancel"}, No{}}}}}, Ar{"false", [], Nm{"GuardRefuseCancel"}, No{}}}}}, Ar{"StatActive", [], Pa{El{Pa{Nm{"in_allowlist"}}, Ar{"true", [], Pa{El{Pa{Nm{"bridge_ok"}}, Ar{"true", [], Nm{"GuardAllow"}, Ar{"false", [], Nm{"GuardRefuseCancelAndAbort"}, No{}}}}}, Ar{"false", [], Nm{"GuardRefuseCancelAndAbort"}, No{}}}}}, No{}}}}}}}]

def d_guard_provider_by_name() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_by_name"}, Nm{"status"}}, Nm{"name_kind"}}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Nm{"in_allowlist"}}, Pa{El{Pa{Nm{"name_kind"}}, Ar{"NameHarmlessBuiltin", [], Nm{"GuardAllow"}, Ar{"NameNone", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"status"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Pa{Nm{"NameNone"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}}, Ar{"NameBridgeCanonical", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"status"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Pa{Nm{"NameBridgeCanonical"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}}, Ar{"NameCallMcpTool", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"status"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Pa{Nm{"NameCallMcpTool"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}}, Ar{"NameOther", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"status"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Pa{Nm{"NameOther"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}}, No{}}}}}}}}}]

def d_guard_pending_mcp_bags() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"guard_pending_mcp_bags"}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"in_allowlist"}}, Pa{El{Pa{Nm{"raw_bag"}}, Ar{"BagAbsent", [], Pa{El{Pa{Nm{"args_bag"}}, Ar{"BagAbsent", [], Nm{"GuardIgnore"}, Ar{"BagValidHost", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Nm{"true"}}}}, Ar{"BagInvalid", [], Nm{"GuardRefuseCancel"}, No{}}}}}}, Ar{"BagValidHost", [], Pa{El{Pa{Nm{"args_bag"}}, Ar{"BagAbsent", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Nm{"true"}}}}, Ar{"BagValidHost", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Nm{"bags_agree"}}}}, Ar{"BagInvalid", [], Nm{"GuardRefuseCancel"}, No{}}}}}}, Ar{"BagInvalid", [], Nm{"GuardRefuseCancel"}, No{}}}}}}}]

def d_guard_provider_pending_call() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_pending_call"}, Nm{"name_kind"}}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Nm{"in_allowlist"}}, Pa{El{Pa{Nm{"name_kind"}}, Ar{"NameHarmlessBuiltin", [], Nm{"GuardAllow"}, Ar{"NameCallMcpTool", [], Pa{Ap{Ap{Ap{Ap{Nm{"guard_pending_mcp_bags"}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"in_allowlist"}}}}, Ar{"NameBridgeCanonical", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Nm{"true"}}}}, Ar{"NameOther", [], Nm{"GuardRefuseCancel"}, Ar{"NameNone", [], Pa{Ap{Ap{Ap{Nm{"guard_provider_verdict"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"in_allowlist"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_from_title"}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}}}}}, No{}}}}}}}}}]

def d_guard_tool_update() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"lane"}}, Nm{"upd_kind"}}, Nm{"status"}}, Nm{"name_kind"}}, Nm{"title_kind"}}, Nm{"call_kind"}}, Nm{"raw_bag"}}, Nm{"args_bag"}}, Nm{"bags_agree"}}, Nm{"title_matches_bag"}}, Nm{"in_allowlist"}}, Pa{El{Pa{Nm{"lane"}}, Ar{"PermSubscription", [], Pa{El{Pa{Nm{"status"}}, Ar{"StatTerminal", [], Nm{"GuardIgnore"}, Ar{"StatPending", [], Nm{"GuardRefuseCancelAndAbort"}, Ar{"StatActive", [], Nm{"GuardRefuseCancelAndAbort"}, No{}}}}}}, Ar{"PermProvider", [], Pa{El{Pa{Nm{"upd_kind"}}, Ar{"UpdToolCall", [], Pa{El{Pa{Nm{"status"}}, Ar{"StatTerminal", [], Nm{"GuardIgnore"}, Ar{"StatPending", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_pending_call"}, Pa{Nm{"name_kind"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}, Pa{Nm{"in_allowlist"}}}}, Ar{"StatActive", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_by_name"}, Pa{Nm{"StatActive"}}}, Pa{Nm{"name_kind"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}, Pa{Nm{"in_allowlist"}}}}, No{}}}}}}, Ar{"UpdToolCallUpdate", [], Pa{El{Pa{Nm{"status"}}, Ar{"StatTerminal", [], Nm{"GuardIgnore"}, Ar{"StatPending", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_by_name"}, Pa{Nm{"StatPending"}}}, Pa{Nm{"name_kind"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}, Pa{Nm{"in_allowlist"}}}}, Ar{"StatActive", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_provider_by_name"}, Pa{Nm{"StatActive"}}}, Pa{Nm{"name_kind"}}}, Pa{Nm{"title_kind"}}}, Pa{Nm{"call_kind"}}}, Pa{Nm{"raw_bag"}}}, Pa{Nm{"args_bag"}}}, Pa{Nm{"bags_agree"}}}, Pa{Nm{"title_matches_bag"}}}, Pa{Nm{"in_allowlist"}}}}, No{}}}}}}, No{}}}}}, No{}}}}}}]

def d_decision_allowed() -> List<&2, Eq>:
  [Eq{Ap{Nm{"decision_allowed"}, Nm{"d"}}, Pa{El{Pa{Nm{"d"}}, Ar{"MkPermDecision", ["b2r_local172", "b2r_local173"], Nm{"b2r_local172"}, No{}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"BagValidity", [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}]}},
    IData{DataDecl{"TitleKind", [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}]}},
    IData{DataDecl{"CallKind", [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}]}},
    IData{DataDecl{"ToolNameKind", [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}]}},
    IData{DataDecl{"OptionAvail", [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}]}},
    IData{DataDecl{"PermOutcome", [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}]}},
    IData{DataDecl{"PermDecision", [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}]}},
    IData{DataDecl{"PermLane", [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}]}},
    IData{DataDecl{"ToolStatus", [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}]}},
    IData{DataDecl{"GuardVerdict", [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}]}},
    IData{DataDecl{"UpdateKind", [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}]}},
    IDef{DefDecl{KUnfoldable{}, "bags_valid_host", ["BagValidity", "BagValidity", "Bool", "Bool"], d_bags_valid_host()}},
    IDef{DefDecl{KUnfoldable{}, "both_true", ["Bool", "Bool", "Bool"], d_both_true()}},
    IDef{DefDecl{KUnfoldable{}, "resolve_bridge_from_title", ["TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "Bool"], d_resolve_bridge_from_title()}},
    IDef{DefDecl{KUnfoldable{}, "resolve_bridge_target", ["ToolNameKind", "TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "Bool"], d_resolve_bridge_target()}},
    IDef{DefDecl{KUnfoldable{}, "pick_allow_outcome", ["OptionAvail", "PermOutcome"], d_pick_allow_outcome()}},
    IDef{DefDecl{KUnfoldable{}, "pick_reject_outcome", ["OptionAvail", "PermOutcome"], d_pick_reject_outcome()}},
    IDef{DefDecl{KUnfoldable{}, "finalize_permission", ["Bool", "Bool", "Bool", "Bool", "Bool", "OptionAvail", "PermDecision"], d_finalize_permission()}},
    IDef{DefDecl{KUnfoldable{}, "decide_permission", ["PermLane", "Bool", "Bool", "Bool", "Bool", "ToolNameKind", "TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "OptionAvail", "PermDecision"], d_decide_permission()}},
    IDef{DefDecl{KUnfoldable{}, "guard_provider_verdict", ["ToolStatus", "Bool", "Bool", "GuardVerdict"], d_guard_provider_verdict()}},
    IDef{DefDecl{KUnfoldable{}, "guard_provider_by_name", ["ToolStatus", "ToolNameKind", "TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "Bool", "GuardVerdict"], d_guard_provider_by_name()}},
    IDef{DefDecl{KUnfoldable{}, "guard_pending_mcp_bags", ["BagValidity", "BagValidity", "Bool", "Bool", "GuardVerdict"], d_guard_pending_mcp_bags()}},
    IDef{DefDecl{KUnfoldable{}, "guard_provider_pending_call", ["ToolNameKind", "TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "Bool", "GuardVerdict"], d_guard_provider_pending_call()}},
    IDef{DefDecl{KUnfoldable{}, "guard_tool_update", ["PermLane", "UpdateKind", "ToolStatus", "ToolNameKind", "TitleKind", "CallKind", "BagValidity", "BagValidity", "Bool", "Bool", "Bool", "GuardVerdict"], d_guard_tool_update()}},
    IDef{DefDecl{KUnfoldable{}, "decision_allowed", ["PermDecision", "Bool"], d_decision_allowed()}}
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
    "pub data BagValidity : Type 0 where",
    "  BagAbsent : BagValidity",
    "  BagValidHost : BagValidity",
    "  BagInvalid : BagValidity",
    "",
    "pub data TitleKind : Type 0 where",
    "  TitleNone : TitleKind",
    "  TitleBridgeCanonical : TitleKind",
    "  TitleCallMcpTool : TitleKind",
    "  TitleMcpBridge : TitleKind",
    "  TitleMcpOther : TitleKind",
    "  TitleOther : TitleKind",
    "",
    "pub data CallKind : Type 0 where",
    "  KindExecute : CallKind",
    "  KindOther : CallKind",
    "",
    "pub data ToolNameKind : Type 0 where",
    "  NameNone : ToolNameKind",
    "  NameBridgeCanonical : ToolNameKind",
    "  NameCallMcpTool : ToolNameKind",
    "  NameHarmlessBuiltin : ToolNameKind",
    "  NameOther : ToolNameKind",
    "",
    "pub data OptionAvail : Type 0 where",
    "  MkOptionAvail : Bool → Bool → Bool → Bool → OptionAvail",
    "",
    "pub data PermOutcome : Type 0 where",
    "  PickAllowOnce : PermOutcome",
    "  PickAllowAlways : PermOutcome",
    "  PickRejectOnce : PermOutcome",
    "  PickRejectAlways : PermOutcome",
    "  PickCancel : PermOutcome",
    "",
    "pub data PermDecision : Type 0 where",
    "  MkPermDecision : Bool → PermOutcome → PermDecision",
    "",
    "pub data PermLane : Type 0 where",
    "  PermProvider : PermLane",
    "  PermSubscription : PermLane",
    "",
    "pub data ToolStatus : Type 0 where",
    "  StatPending : ToolStatus",
    "  StatActive : ToolStatus",
    "  StatTerminal : ToolStatus",
    "",
    "pub data GuardVerdict : Type 0 where",
    "  GuardAllow : GuardVerdict",
    "  GuardIgnore : GuardVerdict",
    "  GuardRefuseCancel : GuardVerdict",
    "  GuardRefuseCancelAndAbort : GuardVerdict",
    "",
    "pub data UpdateKind : Type 0 where",
    "  UpdToolCall : UpdateKind",
    "  UpdToolCallUpdate : UpdateKind",
    "",
    "unfoldable pub bags_valid_host : BagValidity → BagValidity → Bool → Bool",
    "bags_valid_host raw_bag args_bag bags_agree = (elim (raw_bag) [ BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ true | BagValidHost ↦ bags_agree | BagInvalid ↦ false ]) | BagAbsent ↦ (elim (args_bag) [ BagValidHost ↦ true | BagAbsent ↦ false | BagInvalid ↦ false ]) | BagInvalid ↦ false ])",
    "",
    "unfoldable pub both_true : Bool → Bool → Bool",
    "both_true a b = (elim (a) [ true ↦ (elim (b) [ true ↦ true | false ↦ false ]) | false ↦ false ])",
    "",
    "unfoldable pub resolve_bridge_from_title : TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool",
    "resolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (title_kind) [ TitleBridgeCanonical ↦ (elim (call_kind) [ KindExecute ↦ false | KindOther ↦ true ]) | TitleCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | TitleMcpBridge ↦ (both_true ((bags_valid_host (raw_bag) (args_bag) (bags_agree))) (title_matches_bag)) | TitleMcpOther ↦ false | TitleNone ↦ false | TitleOther ↦ false ])",
    "",
    "unfoldable pub resolve_bridge_target : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool",
    "resolve_bridge_target name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (name_kind) [ NameBridgeCanonical ↦ true | NameCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | NameHarmlessBuiltin ↦ false | NameOther ↦ false | NameNone ↦ (resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)) ])",
    "",
    "unfoldable pub pick_allow_outcome : OptionAvail → PermOutcome",
    "pick_allow_outcome opts = (elim (opts) [ MkOptionAvail b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (elim (b2r_local5) [ true ↦ PickAllowOnce | false ↦ (elim (b2r_local6) [ true ↦ PickAllowAlways | false ↦ PickCancel ]) ]) ])",
    "",
    "unfoldable pub pick_reject_outcome : OptionAvail → PermOutcome",
    "pick_reject_outcome opts = (elim (opts) [ MkOptionAvail b2r_local9 b2r_local10 b2r_local11 b2r_local12 ↦ (elim (b2r_local11) [ true ↦ PickRejectOnce | false ↦ (elim (b2r_local12) [ true ↦ PickRejectAlways | false ↦ PickCancel ]) ]) ])",
    "",
    "unfoldable pub finalize_permission : Bool → Bool → Bool → Bool → Bool → OptionAvail → PermDecision",
    "finalize_permission session_ok turn_active tool_call_id_ok in_allowlist bridge_ok opts = (elim (session_ok) [ true ↦ (elim (turn_active) [ true ↦ (elim (tool_call_id_ok) [ true ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ (MkPermDecision (true) ((pick_allow_outcome (opts)))) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ])",
    "",
    "unfoldable pub decide_permission : PermLane → Bool → Bool → Bool → Bool → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → OptionAvail → PermDecision",
    "decide_permission lane session_ok turn_active tool_call_id_ok in_allowlist name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag opts = (elim (lane) [ PermSubscription ↦ (MkPermDecision (false) (PickCancel)) | PermProvider ↦ (finalize_permission (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) ((resolve_bridge_target (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag))) (opts)) ])",
    "",
    "unfoldable pub guard_provider_verdict : ToolStatus → Bool → Bool → GuardVerdict",
    "guard_provider_verdict status in_allowlist bridge_ok = (elim (status) [ StatTerminal ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardIgnore | false ↦ GuardIgnore ]) | false ↦ GuardIgnore ]) | StatPending ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancel ]) | false ↦ GuardRefuseCancel ]) | StatActive ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancelAndAbort ]) | false ↦ GuardRefuseCancelAndAbort ]) ])",
    "",
    "unfoldable pub guard_provider_by_name : ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict",
    "guard_provider_by_name status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameNone ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameNone) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameBridgeCanonical ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameBridgeCanonical) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameCallMcpTool ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameCallMcpTool) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameOther ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameOther) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])",
    "",
    "unfoldable pub guard_pending_mcp_bags : BagValidity → BagValidity → Bool → Bool → GuardVerdict",
    "guard_pending_mcp_bags raw_bag args_bag bags_agree in_allowlist = (elim (raw_bag) [ BagAbsent ↦ (elim (args_bag) [ BagAbsent ↦ GuardIgnore | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagInvalid ↦ GuardRefuseCancel ]) | BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (bags_agree)) | BagInvalid ↦ GuardRefuseCancel ]) | BagInvalid ↦ GuardRefuseCancel ])",
    "",
    "unfoldable pub guard_provider_pending_call : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict",
    "guard_provider_pending_call name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameCallMcpTool ↦ (guard_pending_mcp_bags (raw_bag) (args_bag) (bags_agree) (in_allowlist)) | NameBridgeCanonical ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | NameOther ↦ GuardRefuseCancel | NameNone ↦ (guard_provider_verdict (StatPending) (in_allowlist) ((resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])",
    "",
    "unfoldable pub guard_tool_update : PermLane → UpdateKind → ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict",
    "guard_tool_update lane upd_kind status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (lane) [ PermSubscription ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ GuardRefuseCancelAndAbort | StatActive ↦ GuardRefuseCancelAndAbort ]) | PermProvider ↦ (elim (upd_kind) [ UpdToolCall ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_pending_call (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) | UpdToolCallUpdate ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_by_name (StatPending) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) ]) ])",
    "",
    "unfoldable pub decision_allowed : PermDecision → Bool",
    "decision_allowed d = (elim (d) [ MkPermDecision b2r_local172 b2r_local173 ↦ b2r_local172 ])"
  ] : List<&2, String>}:
  {==}

def file_text_exact() -> {unlines(show_file(spec())) == "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data BagValidity : Type 0 where\n  BagAbsent : BagValidity\n  BagValidHost : BagValidity\n  BagInvalid : BagValidity\n\npub data TitleKind : Type 0 where\n  TitleNone : TitleKind\n  TitleBridgeCanonical : TitleKind\n  TitleCallMcpTool : TitleKind\n  TitleMcpBridge : TitleKind\n  TitleMcpOther : TitleKind\n  TitleOther : TitleKind\n\npub data CallKind : Type 0 where\n  KindExecute : CallKind\n  KindOther : CallKind\n\npub data ToolNameKind : Type 0 where\n  NameNone : ToolNameKind\n  NameBridgeCanonical : ToolNameKind\n  NameCallMcpTool : ToolNameKind\n  NameHarmlessBuiltin : ToolNameKind\n  NameOther : ToolNameKind\n\npub data OptionAvail : Type 0 where\n  MkOptionAvail : Bool → Bool → Bool → Bool → OptionAvail\n\npub data PermOutcome : Type 0 where\n  PickAllowOnce : PermOutcome\n  PickAllowAlways : PermOutcome\n  PickRejectOnce : PermOutcome\n  PickRejectAlways : PermOutcome\n  PickCancel : PermOutcome\n\npub data PermDecision : Type 0 where\n  MkPermDecision : Bool → PermOutcome → PermDecision\n\npub data PermLane : Type 0 where\n  PermProvider : PermLane\n  PermSubscription : PermLane\n\npub data ToolStatus : Type 0 where\n  StatPending : ToolStatus\n  StatActive : ToolStatus\n  StatTerminal : ToolStatus\n\npub data GuardVerdict : Type 0 where\n  GuardAllow : GuardVerdict\n  GuardIgnore : GuardVerdict\n  GuardRefuseCancel : GuardVerdict\n  GuardRefuseCancelAndAbort : GuardVerdict\n\npub data UpdateKind : Type 0 where\n  UpdToolCall : UpdateKind\n  UpdToolCallUpdate : UpdateKind\n\nunfoldable pub bags_valid_host : BagValidity → BagValidity → Bool → Bool\nbags_valid_host raw_bag args_bag bags_agree = (elim (raw_bag) [ BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ true | BagValidHost ↦ bags_agree | BagInvalid ↦ false ]) | BagAbsent ↦ (elim (args_bag) [ BagValidHost ↦ true | BagAbsent ↦ false | BagInvalid ↦ false ]) | BagInvalid ↦ false ])\n\nunfoldable pub both_true : Bool → Bool → Bool\nboth_true a b = (elim (a) [ true ↦ (elim (b) [ true ↦ true | false ↦ false ]) | false ↦ false ])\n\nunfoldable pub resolve_bridge_from_title : TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool\nresolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (title_kind) [ TitleBridgeCanonical ↦ (elim (call_kind) [ KindExecute ↦ false | KindOther ↦ true ]) | TitleCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | TitleMcpBridge ↦ (both_true ((bags_valid_host (raw_bag) (args_bag) (bags_agree))) (title_matches_bag)) | TitleMcpOther ↦ false | TitleNone ↦ false | TitleOther ↦ false ])\n\nunfoldable pub resolve_bridge_target : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool\nresolve_bridge_target name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (name_kind) [ NameBridgeCanonical ↦ true | NameCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | NameHarmlessBuiltin ↦ false | NameOther ↦ false | NameNone ↦ (resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)) ])\n\nunfoldable pub pick_allow_outcome : OptionAvail → PermOutcome\npick_allow_outcome opts = (elim (opts) [ MkOptionAvail b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (elim (b2r_local5) [ true ↦ PickAllowOnce | false ↦ (elim (b2r_local6) [ true ↦ PickAllowAlways | false ↦ PickCancel ]) ]) ])\n\nunfoldable pub pick_reject_outcome : OptionAvail → PermOutcome\npick_reject_outcome opts = (elim (opts) [ MkOptionAvail b2r_local9 b2r_local10 b2r_local11 b2r_local12 ↦ (elim (b2r_local11) [ true ↦ PickRejectOnce | false ↦ (elim (b2r_local12) [ true ↦ PickRejectAlways | false ↦ PickCancel ]) ]) ])\n\nunfoldable pub finalize_permission : Bool → Bool → Bool → Bool → Bool → OptionAvail → PermDecision\nfinalize_permission session_ok turn_active tool_call_id_ok in_allowlist bridge_ok opts = (elim (session_ok) [ true ↦ (elim (turn_active) [ true ↦ (elim (tool_call_id_ok) [ true ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ (MkPermDecision (true) ((pick_allow_outcome (opts)))) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ])\n\nunfoldable pub decide_permission : PermLane → Bool → Bool → Bool → Bool → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → OptionAvail → PermDecision\ndecide_permission lane session_ok turn_active tool_call_id_ok in_allowlist name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag opts = (elim (lane) [ PermSubscription ↦ (MkPermDecision (false) (PickCancel)) | PermProvider ↦ (finalize_permission (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) ((resolve_bridge_target (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag))) (opts)) ])\n\nunfoldable pub guard_provider_verdict : ToolStatus → Bool → Bool → GuardVerdict\nguard_provider_verdict status in_allowlist bridge_ok = (elim (status) [ StatTerminal ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardIgnore | false ↦ GuardIgnore ]) | false ↦ GuardIgnore ]) | StatPending ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancel ]) | false ↦ GuardRefuseCancel ]) | StatActive ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancelAndAbort ]) | false ↦ GuardRefuseCancelAndAbort ]) ])\n\nunfoldable pub guard_provider_by_name : ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict\nguard_provider_by_name status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameNone ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameNone) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameBridgeCanonical ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameBridgeCanonical) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameCallMcpTool ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameCallMcpTool) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameOther ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameOther) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])\n\nunfoldable pub guard_pending_mcp_bags : BagValidity → BagValidity → Bool → Bool → GuardVerdict\nguard_pending_mcp_bags raw_bag args_bag bags_agree in_allowlist = (elim (raw_bag) [ BagAbsent ↦ (elim (args_bag) [ BagAbsent ↦ GuardIgnore | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagInvalid ↦ GuardRefuseCancel ]) | BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (bags_agree)) | BagInvalid ↦ GuardRefuseCancel ]) | BagInvalid ↦ GuardRefuseCancel ])\n\nunfoldable pub guard_provider_pending_call : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict\nguard_provider_pending_call name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameCallMcpTool ↦ (guard_pending_mcp_bags (raw_bag) (args_bag) (bags_agree) (in_allowlist)) | NameBridgeCanonical ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | NameOther ↦ GuardRefuseCancel | NameNone ↦ (guard_provider_verdict (StatPending) (in_allowlist) ((resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])\n\nunfoldable pub guard_tool_update : PermLane → UpdateKind → ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict\nguard_tool_update lane upd_kind status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (lane) [ PermSubscription ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ GuardRefuseCancelAndAbort | StatActive ↦ GuardRefuseCancelAndAbort ]) | PermProvider ↦ (elim (upd_kind) [ UpdToolCall ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_pending_call (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) | UpdToolCallUpdate ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_by_name (StatPending) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) ]) ])\n\nunfoldable pub decision_allowed : PermDecision → Bool\ndecision_allowed d = (elim (d) [ MkPermDecision b2r_local172 b2r_local173 ↦ b2r_local172 ])\n" : String}:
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
  lazy_rgs(String.eq(s, "agAbsent"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "agValidHost"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "agInvalid"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "efuseCancel"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "efuseCancelAndAbort"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_12(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 73), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "llow"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "gnore"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_13(r), _ => None{})))

def rg_of_n_11(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_12(c, r)

def rg_of_go_10(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_11(r), _ => None{})

def rg_of_n_9(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_10(c, r)

def rg_of_go_8(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_9(r), _ => None{})

def rg_of_n_7(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_8(c, r)

def rg_of_go_6(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_7(r), _ => None{})

def rg_of_n_5(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_6(c, r)

def rg_of_go_4(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_5(r), _ => None{})

def rg_of_n_3(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_4(c, r)

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "indExecute"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "indOther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_15(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "kOptionAvail"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [Free{}, Free{}, Free{}, Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "kPermDecision"), _ => Some{Rgs{[Free{}, Free{}], [Free{}, Free{}], Free{}}}, _ => None{}))

def rg_of_go_23(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 72), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => lazy_rgs(String.eq(r, "ridgeCanonical"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "allMcpTool"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 72), _ => lazy_rgs(String.eq(r, "armlessBuiltin"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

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
  lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_20(r), _ => None{})

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_go_17(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_18(r), _ => None{})

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_17(c, r)

def rg_of_n_26(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "rmProvider"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "rmSubscription"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_33(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "llowOnce"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "llowAlways"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_34(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ejectOnce"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ejectAlways"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_32(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_33(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "ancel"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_34(r), _ => None{})))

def rg_of_n_31(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_32(c, r)

def rg_of_go_30(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 107), _ => rg_of_n_31(r), _ => None{})

def rg_of_n_29(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_30(c, r)

def rg_of_go_28(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_29(r), _ => None{})

def rg_of_n_27(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_28(c, r)

def rg_of_go_25(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_26(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_27(r), _ => None{}))

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_25(c, r)

def rg_of_n_35(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "tatPending"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "tatActive"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "tatTerminal"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_46(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "cpBridge"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "cpOther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_45(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => lazy_rgs(String.eq(r, "ridgeCanonical"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => lazy_rgs(String.eq(r, "allMcpTool"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_46(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_44(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_45(c, r)

def rg_of_go_43(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_44(r), _ => None{})

def rg_of_n_42(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_43(c, r)

def rg_of_go_41(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_42(r), _ => None{})

def rg_of_n_40(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_41(c, r)

def rg_of_go_39(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_40(r), _ => None{})

def rg_of_n_38(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_39(c, r)

def rg_of_go_37(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_38(r), _ => None{})

def rg_of_n_36(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_37(c, r)

def rg_of_n_47(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "pdToolCall"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "pdToolCallUpdate"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_48(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ags_valid_host"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "oth_true"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_49(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ecide_permission"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ecision_allowed"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_50(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "inalize_permission"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_65(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ovider_verdict"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ovider_by_name"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ovider_pending_call"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{})))

def rg_of_go_64(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "nding_mcp_bags"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_65(r), _ => None{}))

def rg_of_n_63(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_64(c, r)

def rg_of_go_62(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_63(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "ool_update"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_61(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_62(c, r)

def rg_of_go_60(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_61(r), _ => None{})

def rg_of_n_59(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_60(c, r)

def rg_of_go_58(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_59(r), _ => None{})

def rg_of_n_57(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_58(c, r)

def rg_of_go_56(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_57(r), _ => None{})

def rg_of_n_55(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_56(c, r)

def rg_of_go_54(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_55(r), _ => None{})

def rg_of_n_53(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_54(c, r)

def rg_of_go_52(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_53(r), _ => None{})

def rg_of_n_51(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_52(c, r)

def rg_of_n_66(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ick_allow_outcome"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ick_reject_outcome"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}))

def rg_of_n_67(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "esolve_bridge_from_title"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "esolve_bridge_target"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 98), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 75), _ => lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_eq(c, 66), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 71), _ => rg_of_n_3(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 75), _ => rg_of_n_14(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_15(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 78), _ => rg_of_n_16(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => rg_of_n_24(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 83), _ => rg_of_n_35(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 84), _ => rg_of_n_36(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 85), _ => rg_of_n_47(r), _ => None{}))))), _ => lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_lt(c, 100), _ => lazy_rgs(U32.is_eq(c, 98), _ => rg_of_n_48(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_49(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 103), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_50(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_51(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_66(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_67(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "uc"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{}))))))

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
law data_count_BagValidity:
  {data_ctor_count(spec(), "BagValidity") == Some{3n} : Maybe<&2, Nat>}
def data_count_BagValidity():
  {==}

law ctor_sig_BagAbsent:
  {find_ctor(spec(), "BagValidity", "BagAbsent") == Some{CtorDecl{"BagAbsent", map_antt([]), antt_type(T_BagValidity{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BagAbsent():
  {==}

law ctor_open_BagAbsent:
  {open(name("BagAbsent", [])) == Some{Open{"BagAbsent", []}} : Maybe<&2, Open>}
def ctor_open_BagAbsent():
  {==}

law ctor_sig_BagValidHost:
  {find_ctor(spec(), "BagValidity", "BagValidHost") == Some{CtorDecl{"BagValidHost", map_antt([]), antt_type(T_BagValidity{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BagValidHost():
  {==}

law ctor_open_BagValidHost:
  {open(name("BagValidHost", [])) == Some{Open{"BagValidHost", []}} : Maybe<&2, Open>}
def ctor_open_BagValidHost():
  {==}

law ctor_sig_BagInvalid:
  {find_ctor(spec(), "BagValidity", "BagInvalid") == Some{CtorDecl{"BagInvalid", map_antt([]), antt_type(T_BagValidity{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BagInvalid():
  {==}

law ctor_open_BagInvalid:
  {open(name("BagInvalid", [])) == Some{Open{"BagInvalid", []}} : Maybe<&2, Open>}
def ctor_open_BagInvalid():
  {==}

law data_roundtrip_BagValidity:
  for +x: K.BagValidity
  {apply_open(open(Ok{T_BagValidity{}, x})) == Ok{T_BagValidity{}, x} : Val}
def data_roundtrip_BagValidity(x):
  match x:
    case K.BagAbsent{}: {==}
    case K.BagValidHost{}: {==}
    case K.BagInvalid{}: {==}

law data_closed_BagValidity:
  for +x: K.BagValidity
  {ctor_in_data(spec(), "BagValidity", open_name(open(Ok{T_BagValidity{}, x}))) == True{} : Bool}
def data_closed_BagValidity(x):
  match x:
    case K.BagAbsent{}: {==}
    case K.BagValidHost{}: {==}
    case K.BagInvalid{}: {==}

law data_count_TitleKind:
  {data_ctor_count(spec(), "TitleKind") == Some{6n} : Maybe<&2, Nat>}
def data_count_TitleKind():
  {==}

law ctor_sig_TitleNone:
  {find_ctor(spec(), "TitleKind", "TitleNone") == Some{CtorDecl{"TitleNone", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleNone():
  {==}

law ctor_open_TitleNone:
  {open(name("TitleNone", [])) == Some{Open{"TitleNone", []}} : Maybe<&2, Open>}
def ctor_open_TitleNone():
  {==}

law ctor_sig_TitleBridgeCanonical:
  {find_ctor(spec(), "TitleKind", "TitleBridgeCanonical") == Some{CtorDecl{"TitleBridgeCanonical", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleBridgeCanonical():
  {==}

law ctor_open_TitleBridgeCanonical:
  {open(name("TitleBridgeCanonical", [])) == Some{Open{"TitleBridgeCanonical", []}} : Maybe<&2, Open>}
def ctor_open_TitleBridgeCanonical():
  {==}

law ctor_sig_TitleCallMcpTool:
  {find_ctor(spec(), "TitleKind", "TitleCallMcpTool") == Some{CtorDecl{"TitleCallMcpTool", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleCallMcpTool():
  {==}

law ctor_open_TitleCallMcpTool:
  {open(name("TitleCallMcpTool", [])) == Some{Open{"TitleCallMcpTool", []}} : Maybe<&2, Open>}
def ctor_open_TitleCallMcpTool():
  {==}

law ctor_sig_TitleMcpBridge:
  {find_ctor(spec(), "TitleKind", "TitleMcpBridge") == Some{CtorDecl{"TitleMcpBridge", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleMcpBridge():
  {==}

law ctor_open_TitleMcpBridge:
  {open(name("TitleMcpBridge", [])) == Some{Open{"TitleMcpBridge", []}} : Maybe<&2, Open>}
def ctor_open_TitleMcpBridge():
  {==}

law ctor_sig_TitleMcpOther:
  {find_ctor(spec(), "TitleKind", "TitleMcpOther") == Some{CtorDecl{"TitleMcpOther", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleMcpOther():
  {==}

law ctor_open_TitleMcpOther:
  {open(name("TitleMcpOther", [])) == Some{Open{"TitleMcpOther", []}} : Maybe<&2, Open>}
def ctor_open_TitleMcpOther():
  {==}

law ctor_sig_TitleOther:
  {find_ctor(spec(), "TitleKind", "TitleOther") == Some{CtorDecl{"TitleOther", map_antt([]), antt_type(T_TitleKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_TitleOther():
  {==}

law ctor_open_TitleOther:
  {open(name("TitleOther", [])) == Some{Open{"TitleOther", []}} : Maybe<&2, Open>}
def ctor_open_TitleOther():
  {==}

law data_roundtrip_TitleKind:
  for +x: K.TitleKind
  {apply_open(open(Ok{T_TitleKind{}, x})) == Ok{T_TitleKind{}, x} : Val}
def data_roundtrip_TitleKind(x):
  match x:
    case K.TitleNone{}: {==}
    case K.TitleBridgeCanonical{}: {==}
    case K.TitleCallMcpTool{}: {==}
    case K.TitleMcpBridge{}: {==}
    case K.TitleMcpOther{}: {==}
    case K.TitleOther{}: {==}

law data_closed_TitleKind:
  for +x: K.TitleKind
  {ctor_in_data(spec(), "TitleKind", open_name(open(Ok{T_TitleKind{}, x}))) == True{} : Bool}
def data_closed_TitleKind(x):
  match x:
    case K.TitleNone{}: {==}
    case K.TitleBridgeCanonical{}: {==}
    case K.TitleCallMcpTool{}: {==}
    case K.TitleMcpBridge{}: {==}
    case K.TitleMcpOther{}: {==}
    case K.TitleOther{}: {==}

law data_count_CallKind:
  {data_ctor_count(spec(), "CallKind") == Some{2n} : Maybe<&2, Nat>}
def data_count_CallKind():
  {==}

law ctor_sig_KindExecute:
  {find_ctor(spec(), "CallKind", "KindExecute") == Some{CtorDecl{"KindExecute", map_antt([]), antt_type(T_CallKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KindExecute():
  {==}

law ctor_open_KindExecute:
  {open(name("KindExecute", [])) == Some{Open{"KindExecute", []}} : Maybe<&2, Open>}
def ctor_open_KindExecute():
  {==}

law ctor_sig_KindOther:
  {find_ctor(spec(), "CallKind", "KindOther") == Some{CtorDecl{"KindOther", map_antt([]), antt_type(T_CallKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_KindOther():
  {==}

law ctor_open_KindOther:
  {open(name("KindOther", [])) == Some{Open{"KindOther", []}} : Maybe<&2, Open>}
def ctor_open_KindOther():
  {==}

law data_roundtrip_CallKind:
  for +x: K.CallKind
  {apply_open(open(Ok{T_CallKind{}, x})) == Ok{T_CallKind{}, x} : Val}
def data_roundtrip_CallKind(x):
  match x:
    case K.KindExecute{}: {==}
    case K.KindOther{}: {==}

law data_closed_CallKind:
  for +x: K.CallKind
  {ctor_in_data(spec(), "CallKind", open_name(open(Ok{T_CallKind{}, x}))) == True{} : Bool}
def data_closed_CallKind(x):
  match x:
    case K.KindExecute{}: {==}
    case K.KindOther{}: {==}

law data_count_ToolNameKind:
  {data_ctor_count(spec(), "ToolNameKind") == Some{5n} : Maybe<&2, Nat>}
def data_count_ToolNameKind():
  {==}

law ctor_sig_NameNone:
  {find_ctor(spec(), "ToolNameKind", "NameNone") == Some{CtorDecl{"NameNone", map_antt([]), antt_type(T_ToolNameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NameNone():
  {==}

law ctor_open_NameNone:
  {open(name("NameNone", [])) == Some{Open{"NameNone", []}} : Maybe<&2, Open>}
def ctor_open_NameNone():
  {==}

law ctor_sig_NameBridgeCanonical:
  {find_ctor(spec(), "ToolNameKind", "NameBridgeCanonical") == Some{CtorDecl{"NameBridgeCanonical", map_antt([]), antt_type(T_ToolNameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NameBridgeCanonical():
  {==}

law ctor_open_NameBridgeCanonical:
  {open(name("NameBridgeCanonical", [])) == Some{Open{"NameBridgeCanonical", []}} : Maybe<&2, Open>}
def ctor_open_NameBridgeCanonical():
  {==}

law ctor_sig_NameCallMcpTool:
  {find_ctor(spec(), "ToolNameKind", "NameCallMcpTool") == Some{CtorDecl{"NameCallMcpTool", map_antt([]), antt_type(T_ToolNameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NameCallMcpTool():
  {==}

law ctor_open_NameCallMcpTool:
  {open(name("NameCallMcpTool", [])) == Some{Open{"NameCallMcpTool", []}} : Maybe<&2, Open>}
def ctor_open_NameCallMcpTool():
  {==}

law ctor_sig_NameHarmlessBuiltin:
  {find_ctor(spec(), "ToolNameKind", "NameHarmlessBuiltin") == Some{CtorDecl{"NameHarmlessBuiltin", map_antt([]), antt_type(T_ToolNameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NameHarmlessBuiltin():
  {==}

law ctor_open_NameHarmlessBuiltin:
  {open(name("NameHarmlessBuiltin", [])) == Some{Open{"NameHarmlessBuiltin", []}} : Maybe<&2, Open>}
def ctor_open_NameHarmlessBuiltin():
  {==}

law ctor_sig_NameOther:
  {find_ctor(spec(), "ToolNameKind", "NameOther") == Some{CtorDecl{"NameOther", map_antt([]), antt_type(T_ToolNameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NameOther():
  {==}

law ctor_open_NameOther:
  {open(name("NameOther", [])) == Some{Open{"NameOther", []}} : Maybe<&2, Open>}
def ctor_open_NameOther():
  {==}

law data_roundtrip_ToolNameKind:
  for +x: K.ToolNameKind
  {apply_open(open(Ok{T_ToolNameKind{}, x})) == Ok{T_ToolNameKind{}, x} : Val}
def data_roundtrip_ToolNameKind(x):
  match x:
    case K.NameNone{}: {==}
    case K.NameBridgeCanonical{}: {==}
    case K.NameCallMcpTool{}: {==}
    case K.NameHarmlessBuiltin{}: {==}
    case K.NameOther{}: {==}

law data_closed_ToolNameKind:
  for +x: K.ToolNameKind
  {ctor_in_data(spec(), "ToolNameKind", open_name(open(Ok{T_ToolNameKind{}, x}))) == True{} : Bool}
def data_closed_ToolNameKind(x):
  match x:
    case K.NameNone{}: {==}
    case K.NameBridgeCanonical{}: {==}
    case K.NameCallMcpTool{}: {==}
    case K.NameHarmlessBuiltin{}: {==}
    case K.NameOther{}: {==}

law data_count_OptionAvail:
  {data_ctor_count(spec(), "OptionAvail") == Some{1n} : Maybe<&2, Nat>}
def data_count_OptionAvail():
  {==}

law ctor_sig_MkOptionAvail:
  {find_ctor(spec(), "OptionAvail", "MkOptionAvail") == Some{CtorDecl{"MkOptionAvail", map_antt([Boo{}, Boo{}, Boo{}, Boo{}]), antt_type(T_OptionAvail{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkOptionAvail():
  {==}

law ctor_open_MkOptionAvail:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  {open(name("MkOptionAvail", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}])) == Some{Open{"MkOptionAvail", [Ok{Boo{}, a0}, Ok{Boo{}, a1}, Ok{Boo{}, a2}, Ok{Boo{}, a3}]}} : Maybe<&2, Open>}
def ctor_open_MkOptionAvail(a0, a1, a2, a3):
  {==}

law data_roundtrip_OptionAvail:
  for +x: K.OptionAvail
  {apply_open(open(Ok{T_OptionAvail{}, x})) == Ok{T_OptionAvail{}, x} : Val}
def data_roundtrip_OptionAvail(x):
  match x:
    case K.MkOptionAvail{a0, a1, a2, a3}: {==}

law data_closed_OptionAvail:
  for +x: K.OptionAvail
  {ctor_in_data(spec(), "OptionAvail", open_name(open(Ok{T_OptionAvail{}, x}))) == True{} : Bool}
def data_closed_OptionAvail(x):
  match x:
    case K.MkOptionAvail{a0, a1, a2, a3}: {==}

law data_count_PermOutcome:
  {data_ctor_count(spec(), "PermOutcome") == Some{5n} : Maybe<&2, Nat>}
def data_count_PermOutcome():
  {==}

law ctor_sig_PickAllowOnce:
  {find_ctor(spec(), "PermOutcome", "PickAllowOnce") == Some{CtorDecl{"PickAllowOnce", map_antt([]), antt_type(T_PermOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PickAllowOnce():
  {==}

law ctor_open_PickAllowOnce:
  {open(name("PickAllowOnce", [])) == Some{Open{"PickAllowOnce", []}} : Maybe<&2, Open>}
def ctor_open_PickAllowOnce():
  {==}

law ctor_sig_PickAllowAlways:
  {find_ctor(spec(), "PermOutcome", "PickAllowAlways") == Some{CtorDecl{"PickAllowAlways", map_antt([]), antt_type(T_PermOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PickAllowAlways():
  {==}

law ctor_open_PickAllowAlways:
  {open(name("PickAllowAlways", [])) == Some{Open{"PickAllowAlways", []}} : Maybe<&2, Open>}
def ctor_open_PickAllowAlways():
  {==}

law ctor_sig_PickRejectOnce:
  {find_ctor(spec(), "PermOutcome", "PickRejectOnce") == Some{CtorDecl{"PickRejectOnce", map_antt([]), antt_type(T_PermOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PickRejectOnce():
  {==}

law ctor_open_PickRejectOnce:
  {open(name("PickRejectOnce", [])) == Some{Open{"PickRejectOnce", []}} : Maybe<&2, Open>}
def ctor_open_PickRejectOnce():
  {==}

law ctor_sig_PickRejectAlways:
  {find_ctor(spec(), "PermOutcome", "PickRejectAlways") == Some{CtorDecl{"PickRejectAlways", map_antt([]), antt_type(T_PermOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PickRejectAlways():
  {==}

law ctor_open_PickRejectAlways:
  {open(name("PickRejectAlways", [])) == Some{Open{"PickRejectAlways", []}} : Maybe<&2, Open>}
def ctor_open_PickRejectAlways():
  {==}

law ctor_sig_PickCancel:
  {find_ctor(spec(), "PermOutcome", "PickCancel") == Some{CtorDecl{"PickCancel", map_antt([]), antt_type(T_PermOutcome{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PickCancel():
  {==}

law ctor_open_PickCancel:
  {open(name("PickCancel", [])) == Some{Open{"PickCancel", []}} : Maybe<&2, Open>}
def ctor_open_PickCancel():
  {==}

law data_roundtrip_PermOutcome:
  for +x: K.PermOutcome
  {apply_open(open(Ok{T_PermOutcome{}, x})) == Ok{T_PermOutcome{}, x} : Val}
def data_roundtrip_PermOutcome(x):
  match x:
    case K.PickAllowOnce{}: {==}
    case K.PickAllowAlways{}: {==}
    case K.PickRejectOnce{}: {==}
    case K.PickRejectAlways{}: {==}
    case K.PickCancel{}: {==}

law data_closed_PermOutcome:
  for +x: K.PermOutcome
  {ctor_in_data(spec(), "PermOutcome", open_name(open(Ok{T_PermOutcome{}, x}))) == True{} : Bool}
def data_closed_PermOutcome(x):
  match x:
    case K.PickAllowOnce{}: {==}
    case K.PickAllowAlways{}: {==}
    case K.PickRejectOnce{}: {==}
    case K.PickRejectAlways{}: {==}
    case K.PickCancel{}: {==}

law data_count_PermDecision:
  {data_ctor_count(spec(), "PermDecision") == Some{1n} : Maybe<&2, Nat>}
def data_count_PermDecision():
  {==}

law ctor_sig_MkPermDecision:
  {find_ctor(spec(), "PermDecision", "MkPermDecision") == Some{CtorDecl{"MkPermDecision", map_antt([Boo{}, T_PermOutcome{}]), antt_type(T_PermDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_MkPermDecision():
  {==}

law ctor_open_MkPermDecision:
  for +a0: Bool
  for +a1: K.PermOutcome
  {open(name("MkPermDecision", [Ok{Boo{}, a0}, Ok{T_PermOutcome{}, a1}])) == Some{Open{"MkPermDecision", [Ok{Boo{}, a0}, Ok{T_PermOutcome{}, a1}]}} : Maybe<&2, Open>}
def ctor_open_MkPermDecision(a0, a1):
  {==}

law data_roundtrip_PermDecision:
  for +x: K.PermDecision
  {apply_open(open(Ok{T_PermDecision{}, x})) == Ok{T_PermDecision{}, x} : Val}
def data_roundtrip_PermDecision(x):
  match x:
    case K.MkPermDecision{a0, a1}: {==}

law data_closed_PermDecision:
  for +x: K.PermDecision
  {ctor_in_data(spec(), "PermDecision", open_name(open(Ok{T_PermDecision{}, x}))) == True{} : Bool}
def data_closed_PermDecision(x):
  match x:
    case K.MkPermDecision{a0, a1}: {==}

law data_count_PermLane:
  {data_ctor_count(spec(), "PermLane") == Some{2n} : Maybe<&2, Nat>}
def data_count_PermLane():
  {==}

law ctor_sig_PermProvider:
  {find_ctor(spec(), "PermLane", "PermProvider") == Some{CtorDecl{"PermProvider", map_antt([]), antt_type(T_PermLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PermProvider():
  {==}

law ctor_open_PermProvider:
  {open(name("PermProvider", [])) == Some{Open{"PermProvider", []}} : Maybe<&2, Open>}
def ctor_open_PermProvider():
  {==}

law ctor_sig_PermSubscription:
  {find_ctor(spec(), "PermLane", "PermSubscription") == Some{CtorDecl{"PermSubscription", map_antt([]), antt_type(T_PermLane{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_PermSubscription():
  {==}

law ctor_open_PermSubscription:
  {open(name("PermSubscription", [])) == Some{Open{"PermSubscription", []}} : Maybe<&2, Open>}
def ctor_open_PermSubscription():
  {==}

law data_roundtrip_PermLane:
  for +x: K.PermLane
  {apply_open(open(Ok{T_PermLane{}, x})) == Ok{T_PermLane{}, x} : Val}
def data_roundtrip_PermLane(x):
  match x:
    case K.PermProvider{}: {==}
    case K.PermSubscription{}: {==}

law data_closed_PermLane:
  for +x: K.PermLane
  {ctor_in_data(spec(), "PermLane", open_name(open(Ok{T_PermLane{}, x}))) == True{} : Bool}
def data_closed_PermLane(x):
  match x:
    case K.PermProvider{}: {==}
    case K.PermSubscription{}: {==}

law data_count_ToolStatus:
  {data_ctor_count(spec(), "ToolStatus") == Some{3n} : Maybe<&2, Nat>}
def data_count_ToolStatus():
  {==}

law ctor_sig_StatPending:
  {find_ctor(spec(), "ToolStatus", "StatPending") == Some{CtorDecl{"StatPending", map_antt([]), antt_type(T_ToolStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_StatPending():
  {==}

law ctor_open_StatPending:
  {open(name("StatPending", [])) == Some{Open{"StatPending", []}} : Maybe<&2, Open>}
def ctor_open_StatPending():
  {==}

law ctor_sig_StatActive:
  {find_ctor(spec(), "ToolStatus", "StatActive") == Some{CtorDecl{"StatActive", map_antt([]), antt_type(T_ToolStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_StatActive():
  {==}

law ctor_open_StatActive:
  {open(name("StatActive", [])) == Some{Open{"StatActive", []}} : Maybe<&2, Open>}
def ctor_open_StatActive():
  {==}

law ctor_sig_StatTerminal:
  {find_ctor(spec(), "ToolStatus", "StatTerminal") == Some{CtorDecl{"StatTerminal", map_antt([]), antt_type(T_ToolStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_StatTerminal():
  {==}

law ctor_open_StatTerminal:
  {open(name("StatTerminal", [])) == Some{Open{"StatTerminal", []}} : Maybe<&2, Open>}
def ctor_open_StatTerminal():
  {==}

law data_roundtrip_ToolStatus:
  for +x: K.ToolStatus
  {apply_open(open(Ok{T_ToolStatus{}, x})) == Ok{T_ToolStatus{}, x} : Val}
def data_roundtrip_ToolStatus(x):
  match x:
    case K.StatPending{}: {==}
    case K.StatActive{}: {==}
    case K.StatTerminal{}: {==}

law data_closed_ToolStatus:
  for +x: K.ToolStatus
  {ctor_in_data(spec(), "ToolStatus", open_name(open(Ok{T_ToolStatus{}, x}))) == True{} : Bool}
def data_closed_ToolStatus(x):
  match x:
    case K.StatPending{}: {==}
    case K.StatActive{}: {==}
    case K.StatTerminal{}: {==}

law data_count_GuardVerdict:
  {data_ctor_count(spec(), "GuardVerdict") == Some{4n} : Maybe<&2, Nat>}
def data_count_GuardVerdict():
  {==}

law ctor_sig_GuardAllow:
  {find_ctor(spec(), "GuardVerdict", "GuardAllow") == Some{CtorDecl{"GuardAllow", map_antt([]), antt_type(T_GuardVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GuardAllow():
  {==}

law ctor_open_GuardAllow:
  {open(name("GuardAllow", [])) == Some{Open{"GuardAllow", []}} : Maybe<&2, Open>}
def ctor_open_GuardAllow():
  {==}

law ctor_sig_GuardIgnore:
  {find_ctor(spec(), "GuardVerdict", "GuardIgnore") == Some{CtorDecl{"GuardIgnore", map_antt([]), antt_type(T_GuardVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GuardIgnore():
  {==}

law ctor_open_GuardIgnore:
  {open(name("GuardIgnore", [])) == Some{Open{"GuardIgnore", []}} : Maybe<&2, Open>}
def ctor_open_GuardIgnore():
  {==}

law ctor_sig_GuardRefuseCancel:
  {find_ctor(spec(), "GuardVerdict", "GuardRefuseCancel") == Some{CtorDecl{"GuardRefuseCancel", map_antt([]), antt_type(T_GuardVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GuardRefuseCancel():
  {==}

law ctor_open_GuardRefuseCancel:
  {open(name("GuardRefuseCancel", [])) == Some{Open{"GuardRefuseCancel", []}} : Maybe<&2, Open>}
def ctor_open_GuardRefuseCancel():
  {==}

law ctor_sig_GuardRefuseCancelAndAbort:
  {find_ctor(spec(), "GuardVerdict", "GuardRefuseCancelAndAbort") == Some{CtorDecl{"GuardRefuseCancelAndAbort", map_antt([]), antt_type(T_GuardVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GuardRefuseCancelAndAbort():
  {==}

law ctor_open_GuardRefuseCancelAndAbort:
  {open(name("GuardRefuseCancelAndAbort", [])) == Some{Open{"GuardRefuseCancelAndAbort", []}} : Maybe<&2, Open>}
def ctor_open_GuardRefuseCancelAndAbort():
  {==}

law data_roundtrip_GuardVerdict:
  for +x: K.GuardVerdict
  {apply_open(open(Ok{T_GuardVerdict{}, x})) == Ok{T_GuardVerdict{}, x} : Val}
def data_roundtrip_GuardVerdict(x):
  match x:
    case K.GuardAllow{}: {==}
    case K.GuardIgnore{}: {==}
    case K.GuardRefuseCancel{}: {==}
    case K.GuardRefuseCancelAndAbort{}: {==}

law data_closed_GuardVerdict:
  for +x: K.GuardVerdict
  {ctor_in_data(spec(), "GuardVerdict", open_name(open(Ok{T_GuardVerdict{}, x}))) == True{} : Bool}
def data_closed_GuardVerdict(x):
  match x:
    case K.GuardAllow{}: {==}
    case K.GuardIgnore{}: {==}
    case K.GuardRefuseCancel{}: {==}
    case K.GuardRefuseCancelAndAbort{}: {==}

law data_count_UpdateKind:
  {data_ctor_count(spec(), "UpdateKind") == Some{2n} : Maybe<&2, Nat>}
def data_count_UpdateKind():
  {==}

law ctor_sig_UpdToolCall:
  {find_ctor(spec(), "UpdateKind", "UpdToolCall") == Some{CtorDecl{"UpdToolCall", map_antt([]), antt_type(T_UpdateKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_UpdToolCall():
  {==}

law ctor_open_UpdToolCall:
  {open(name("UpdToolCall", [])) == Some{Open{"UpdToolCall", []}} : Maybe<&2, Open>}
def ctor_open_UpdToolCall():
  {==}

law ctor_sig_UpdToolCallUpdate:
  {find_ctor(spec(), "UpdateKind", "UpdToolCallUpdate") == Some{CtorDecl{"UpdToolCallUpdate", map_antt([]), antt_type(T_UpdateKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_UpdToolCallUpdate():
  {==}

law ctor_open_UpdToolCallUpdate:
  {open(name("UpdToolCallUpdate", [])) == Some{Open{"UpdToolCallUpdate", []}} : Maybe<&2, Open>}
def ctor_open_UpdToolCallUpdate():
  {==}

law data_roundtrip_UpdateKind:
  for +x: K.UpdateKind
  {apply_open(open(Ok{T_UpdateKind{}, x})) == Ok{T_UpdateKind{}, x} : Val}
def data_roundtrip_UpdateKind(x):
  match x:
    case K.UpdToolCall{}: {==}
    case K.UpdToolCallUpdate{}: {==}

law data_closed_UpdateKind:
  for +x: K.UpdateKind
  {ctor_in_data(spec(), "UpdateKind", open_name(open(Ok{T_UpdateKind{}, x}))) == True{} : Bool}
def data_closed_UpdateKind(x):
  match x:
    case K.UpdToolCall{}: {==}
    case K.UpdToolCallUpdate{}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_bags_valid_host() -> SigTy:
  SigTy{[T_BagValidity{}, T_BagValidity{}, Boo{}], Boo{}}

law sig_match_bags_valid_host:
  {def_sig(spec(), "bags_valid_host") == Some{antt_sig(sig_bags_valid_host())} : Maybe<&2, List<&2, String>>}
def sig_match_bags_valid_host():
  {==}

law def_eqs_bags_valid_host:
  {def_eqs(spec(), "bags_valid_host") == d_bags_valid_host() : List<&2, Eq>}
def def_eqs_bags_valid_host():
  {==}

def sig_type_bags_valid_host() -> fn_type(sig_bags_valid_host()):
  a0 => a1 => a2 => K.bags_valid_host(a0, a1, a2)

law mean_bags_valid_host:
  for +a0: K.BagValidity
  for +a1: K.BagValidity
  for +a2: Bool
  {run(d_bags_valid_host(), "bags_valid_host", [Ok{Boo{}, a2}, Ok{T_BagValidity{}, a1}, Ok{T_BagValidity{}, a0}]) == Ok{Boo{}, K.bags_valid_host(a0, a1, a2)} : Val}
def mean_bags_valid_host(a0, a1, a2):
  match a0 a1 a2:
    case K.BagValidHost{} K.BagAbsent{} +bags_agree:
      {==}
    case K.BagValidHost{} K.BagValidHost{} +bags_agree:
      {==}
    case K.BagValidHost{} K.BagInvalid{} +bags_agree:
      {==}
    case K.BagAbsent{} K.BagValidHost{} +bags_agree:
      {==}
    case K.BagAbsent{} K.BagAbsent{} +bags_agree:
      {==}
    case K.BagAbsent{} K.BagInvalid{} +bags_agree:
      {==}
    case K.BagInvalid{} +args_bag +bags_agree:
      match args_bag:
        case K.BagAbsent{}:
          {==}
        case K.BagValidHost{}:
          {==}
        case K.BagInvalid{}:
          {==}

def sig_both_true() -> SigTy:
  SigTy{[Boo{}, Boo{}], Boo{}}

law sig_match_both_true:
  {def_sig(spec(), "both_true") == Some{antt_sig(sig_both_true())} : Maybe<&2, List<&2, String>>}
def sig_match_both_true():
  {==}

law def_eqs_both_true:
  {def_eqs(spec(), "both_true") == d_both_true() : List<&2, Eq>}
def def_eqs_both_true():
  {==}

def sig_type_both_true() -> fn_type(sig_both_true()):
  a0 => a1 => K.both_true(a0, a1)

law mean_both_true:
  for +a0: Bool
  for +a1: Bool
  {run(d_both_true(), "both_true", [Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{Boo{}, K.both_true(a0, a1)} : Val}
def mean_both_true(a0, a1):
  match a0 a1:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} +b:
      {==}

def sig_resolve_bridge_from_title() -> SigTy:
  SigTy{[T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}], Boo{}}

law sig_match_resolve_bridge_from_title:
  {def_sig(spec(), "resolve_bridge_from_title") == Some{antt_sig(sig_resolve_bridge_from_title())} : Maybe<&2, List<&2, String>>}
def sig_match_resolve_bridge_from_title():
  {==}

law def_eqs_resolve_bridge_from_title:
  {def_eqs(spec(), "resolve_bridge_from_title") == d_resolve_bridge_from_title() : List<&2, Eq>}
def def_eqs_resolve_bridge_from_title():
  {==}

def sig_type_resolve_bridge_from_title() -> fn_type(sig_resolve_bridge_from_title()):
  a0 => a1 => a2 => a3 => a4 => a5 => K.resolve_bridge_from_title(a0, a1, a2, a3, a4, a5)

law mean_resolve_bridge_from_title:
  for +a0: K.TitleKind
  for +a1: K.CallKind
  for +a2: K.BagValidity
  for +a3: K.BagValidity
  for +a4: Bool
  for +a5: Bool
  {run(d_resolve_bridge_from_title(), "resolve_bridge_from_title", [Ok{Boo{}, a5}, Ok{Boo{}, a4}, Ok{T_BagValidity{}, a3}, Ok{T_BagValidity{}, a2}, Ok{T_CallKind{}, a1}, Ok{T_TitleKind{}, a0}]) == Ok{Boo{}, K.resolve_bridge_from_title(a0, a1, a2, a3, a4, a5)} : Val}
def mean_resolve_bridge_from_title(a0, a1, a2, a3, a4, a5):
  match a0 a1 a2 a3 a4 a5:
    case K.TitleBridgeCanonical{} K.KindExecute{} +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.TitleBridgeCanonical{} K.KindOther{} +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.TitleCallMcpTool{} +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      match call_kind:
        case K.KindExecute{}:
          {==}
        case K.KindOther{}:
          {==}
    case K.TitleMcpBridge{} +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      match call_kind:
        case K.KindExecute{}:
          {==}
        case K.KindOther{}:
          {==}
    case K.TitleMcpOther{} +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      match call_kind:
        case K.KindExecute{}:
          {==}
        case K.KindOther{}:
          {==}
    case K.TitleNone{} +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      match call_kind:
        case K.KindExecute{}:
          {==}
        case K.KindOther{}:
          {==}
    case K.TitleOther{} +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      match call_kind:
        case K.KindExecute{}:
          {==}
        case K.KindOther{}:
          {==}

def sig_resolve_bridge_target() -> SigTy:
  SigTy{[T_ToolNameKind{}, T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}], Boo{}}

law sig_match_resolve_bridge_target:
  {def_sig(spec(), "resolve_bridge_target") == Some{antt_sig(sig_resolve_bridge_target())} : Maybe<&2, List<&2, String>>}
def sig_match_resolve_bridge_target():
  {==}

law def_eqs_resolve_bridge_target:
  {def_eqs(spec(), "resolve_bridge_target") == d_resolve_bridge_target() : List<&2, Eq>}
def def_eqs_resolve_bridge_target():
  {==}

def sig_type_resolve_bridge_target() -> fn_type(sig_resolve_bridge_target()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => K.resolve_bridge_target(a0, a1, a2, a3, a4, a5, a6)

law mean_resolve_bridge_target:
  for +a0: K.ToolNameKind
  for +a1: K.TitleKind
  for +a2: K.CallKind
  for +a3: K.BagValidity
  for +a4: K.BagValidity
  for +a5: Bool
  for +a6: Bool
  {run(d_resolve_bridge_target(), "resolve_bridge_target", [Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{T_BagValidity{}, a4}, Ok{T_BagValidity{}, a3}, Ok{T_CallKind{}, a2}, Ok{T_TitleKind{}, a1}, Ok{T_ToolNameKind{}, a0}]) == Ok{Boo{}, K.resolve_bridge_target(a0, a1, a2, a3, a4, a5, a6)} : Val}
def mean_resolve_bridge_target(a0, a1, a2, a3, a4, a5, a6):
  match a0 a1 a2 a3 a4 a5 a6:
    case K.NameBridgeCanonical{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.NameCallMcpTool{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.NameHarmlessBuiltin{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.NameOther{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}
    case K.NameNone{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag:
      {==}

def sig_pick_allow_outcome() -> SigTy:
  SigTy{[T_OptionAvail{}], T_PermOutcome{}}

law sig_match_pick_allow_outcome:
  {def_sig(spec(), "pick_allow_outcome") == Some{antt_sig(sig_pick_allow_outcome())} : Maybe<&2, List<&2, String>>}
def sig_match_pick_allow_outcome():
  {==}

law def_eqs_pick_allow_outcome:
  {def_eqs(spec(), "pick_allow_outcome") == d_pick_allow_outcome() : List<&2, Eq>}
def def_eqs_pick_allow_outcome():
  {==}

def sig_type_pick_allow_outcome() -> fn_type(sig_pick_allow_outcome()):
  a0 => K.pick_allow_outcome(a0)

law mean_pick_allow_outcome:
  for +a0: K.OptionAvail
  {run(d_pick_allow_outcome(), "pick_allow_outcome", [Ok{T_OptionAvail{}, a0}]) == Ok{T_PermOutcome{}, K.pick_allow_outcome(a0)} : Val}
def mean_pick_allow_outcome(a0):
  match a0:
    case K.MkOptionAvail{True{}, +v0, +v1, +v2}:
      {==}
    case K.MkOptionAvail{False{}, True{}, +v0, +v1}:
      {==}
    case K.MkOptionAvail{False{}, False{}, +v0, +v1}:
      {==}

def sig_pick_reject_outcome() -> SigTy:
  SigTy{[T_OptionAvail{}], T_PermOutcome{}}

law sig_match_pick_reject_outcome:
  {def_sig(spec(), "pick_reject_outcome") == Some{antt_sig(sig_pick_reject_outcome())} : Maybe<&2, List<&2, String>>}
def sig_match_pick_reject_outcome():
  {==}

law def_eqs_pick_reject_outcome:
  {def_eqs(spec(), "pick_reject_outcome") == d_pick_reject_outcome() : List<&2, Eq>}
def def_eqs_pick_reject_outcome():
  {==}

def sig_type_pick_reject_outcome() -> fn_type(sig_pick_reject_outcome()):
  a0 => K.pick_reject_outcome(a0)

law mean_pick_reject_outcome:
  for +a0: K.OptionAvail
  {run(d_pick_reject_outcome(), "pick_reject_outcome", [Ok{T_OptionAvail{}, a0}]) == Ok{T_PermOutcome{}, K.pick_reject_outcome(a0)} : Val}
def mean_pick_reject_outcome(a0):
  match a0:
    case K.MkOptionAvail{+v0, +v1, True{}, +v2}:
      {==}
    case K.MkOptionAvail{+v0, +v1, False{}, True{}}:
      {==}
    case K.MkOptionAvail{+v0, +v1, False{}, False{}}:
      {==}

def sig_finalize_permission() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, T_OptionAvail{}], T_PermDecision{}}

law sig_match_finalize_permission:
  {def_sig(spec(), "finalize_permission") == Some{antt_sig(sig_finalize_permission())} : Maybe<&2, List<&2, String>>}
def sig_match_finalize_permission():
  {==}

law def_eqs_finalize_permission:
  {def_eqs(spec(), "finalize_permission") == d_finalize_permission() : List<&2, Eq>}
def def_eqs_finalize_permission():
  {==}

def sig_type_finalize_permission() -> fn_type(sig_finalize_permission()):
  a0 => a1 => a2 => a3 => a4 => a5 => K.finalize_permission(a0, a1, a2, a3, a4, a5)

law mean_finalize_permission:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  for +a5: K.OptionAvail
  {run(d_finalize_permission(), "finalize_permission", [Ok{T_OptionAvail{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_PermDecision{}, K.finalize_permission(a0, a1, a2, a3, a4, a5)} : Val}
def mean_finalize_permission(a0, a1, a2, a3, a4, a5):
  match a0 a1 a2 a3 a4 a5:
    case True{} True{} True{} True{} True{} +opts:
      {==}
    case True{} True{} True{} True{} False{} +opts:
      {==}
    case True{} True{} True{} False{} +bridge_ok +opts:
      {==}
    case True{} True{} False{} +in_allowlist +bridge_ok +opts:
      {==}
    case True{} False{} +tool_call_id_ok +in_allowlist +bridge_ok +opts:
      {==}
    case False{} +turn_active +tool_call_id_ok +in_allowlist +bridge_ok +opts:
      {==}

def sig_decide_permission() -> SigTy:
  SigTy{[T_PermLane{}, Boo{}, Boo{}, Boo{}, Boo{}, T_ToolNameKind{}, T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}, T_OptionAvail{}], T_PermDecision{}}

law sig_match_decide_permission:
  {def_sig(spec(), "decide_permission") == Some{antt_sig(sig_decide_permission())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_permission():
  {==}

law def_eqs_decide_permission:
  {def_eqs(spec(), "decide_permission") == d_decide_permission() : List<&2, Eq>}
def def_eqs_decide_permission():
  {==}

def sig_type_decide_permission() -> fn_type(sig_decide_permission()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => a10 => a11 => a12 => K.decide_permission(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)

law mean_decide_permission:
  for +a0: K.PermLane
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  for +a5: K.ToolNameKind
  for +a6: K.TitleKind
  for +a7: K.CallKind
  for +a8: K.BagValidity
  for +a9: K.BagValidity
  for +a10: Bool
  for +a11: Bool
  for +a12: K.OptionAvail
  {run(d_decide_permission(), "decide_permission", [Ok{T_OptionAvail{}, a12}, Ok{Boo{}, a11}, Ok{Boo{}, a10}, Ok{T_BagValidity{}, a9}, Ok{T_BagValidity{}, a8}, Ok{T_CallKind{}, a7}, Ok{T_TitleKind{}, a6}, Ok{T_ToolNameKind{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{T_PermLane{}, a0}]) == Ok{T_PermDecision{}, K.decide_permission(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)} : Val}
def mean_decide_permission(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12:
    case K.PermSubscription{} +session_ok +turn_active +tool_call_id_ok +in_allowlist +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +opts:
      {==}
    case K.PermProvider{} +session_ok +turn_active +tool_call_id_ok +in_allowlist +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +opts:
      {==}

def sig_guard_provider_verdict() -> SigTy:
  SigTy{[T_ToolStatus{}, Boo{}, Boo{}], T_GuardVerdict{}}

law sig_match_guard_provider_verdict:
  {def_sig(spec(), "guard_provider_verdict") == Some{antt_sig(sig_guard_provider_verdict())} : Maybe<&2, List<&2, String>>}
def sig_match_guard_provider_verdict():
  {==}

law def_eqs_guard_provider_verdict:
  {def_eqs(spec(), "guard_provider_verdict") == d_guard_provider_verdict() : List<&2, Eq>}
def def_eqs_guard_provider_verdict():
  {==}

def sig_type_guard_provider_verdict() -> fn_type(sig_guard_provider_verdict()):
  a0 => a1 => a2 => K.guard_provider_verdict(a0, a1, a2)

law mean_guard_provider_verdict:
  for +a0: K.ToolStatus
  for +a1: Bool
  for +a2: Bool
  {run(d_guard_provider_verdict(), "guard_provider_verdict", [Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{T_ToolStatus{}, a0}]) == Ok{T_GuardVerdict{}, K.guard_provider_verdict(a0, a1, a2)} : Val}
def mean_guard_provider_verdict(a0, a1, a2):
  match a0 a1 a2:
    case K.StatTerminal{} True{} True{}:
      {==}
    case K.StatTerminal{} True{} False{}:
      {==}
    case K.StatTerminal{} False{} +bridge_ok:
      {==}
    case K.StatPending{} True{} True{}:
      {==}
    case K.StatPending{} True{} False{}:
      {==}
    case K.StatPending{} False{} +bridge_ok:
      {==}
    case K.StatActive{} True{} True{}:
      {==}
    case K.StatActive{} True{} False{}:
      {==}
    case K.StatActive{} False{} +bridge_ok:
      {==}

def sig_guard_provider_by_name() -> SigTy:
  SigTy{[T_ToolStatus{}, T_ToolNameKind{}, T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}, Boo{}], T_GuardVerdict{}}

law sig_match_guard_provider_by_name:
  {def_sig(spec(), "guard_provider_by_name") == Some{antt_sig(sig_guard_provider_by_name())} : Maybe<&2, List<&2, String>>}
def sig_match_guard_provider_by_name():
  {==}

law def_eqs_guard_provider_by_name:
  {def_eqs(spec(), "guard_provider_by_name") == d_guard_provider_by_name() : List<&2, Eq>}
def def_eqs_guard_provider_by_name():
  {==}

def sig_type_guard_provider_by_name() -> fn_type(sig_guard_provider_by_name()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => K.guard_provider_by_name(a0, a1, a2, a3, a4, a5, a6, a7, a8)

law mean_guard_provider_by_name:
  for +a0: K.ToolStatus
  for +a1: K.ToolNameKind
  for +a2: K.TitleKind
  for +a3: K.CallKind
  for +a4: K.BagValidity
  for +a5: K.BagValidity
  for +a6: Bool
  for +a7: Bool
  for +a8: Bool
  {run(d_guard_provider_by_name(), "guard_provider_by_name", [Ok{Boo{}, a8}, Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{T_BagValidity{}, a5}, Ok{T_BagValidity{}, a4}, Ok{T_CallKind{}, a3}, Ok{T_TitleKind{}, a2}, Ok{T_ToolNameKind{}, a1}, Ok{T_ToolStatus{}, a0}]) == Ok{T_GuardVerdict{}, K.guard_provider_by_name(a0, a1, a2, a3, a4, a5, a6, a7, a8)} : Val}
def mean_guard_provider_by_name(a0, a1, a2, a3, a4, a5, a6, a7, a8):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8:
    case +status K.NameHarmlessBuiltin{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case +status K.NameNone{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case +status K.NameBridgeCanonical{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case +status K.NameCallMcpTool{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case +status K.NameOther{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}

def sig_guard_pending_mcp_bags() -> SigTy:
  SigTy{[T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}], T_GuardVerdict{}}

law sig_match_guard_pending_mcp_bags:
  {def_sig(spec(), "guard_pending_mcp_bags") == Some{antt_sig(sig_guard_pending_mcp_bags())} : Maybe<&2, List<&2, String>>}
def sig_match_guard_pending_mcp_bags():
  {==}

law def_eqs_guard_pending_mcp_bags:
  {def_eqs(spec(), "guard_pending_mcp_bags") == d_guard_pending_mcp_bags() : List<&2, Eq>}
def def_eqs_guard_pending_mcp_bags():
  {==}

def sig_type_guard_pending_mcp_bags() -> fn_type(sig_guard_pending_mcp_bags()):
  a0 => a1 => a2 => a3 => K.guard_pending_mcp_bags(a0, a1, a2, a3)

law mean_guard_pending_mcp_bags:
  for +a0: K.BagValidity
  for +a1: K.BagValidity
  for +a2: Bool
  for +a3: Bool
  {run(d_guard_pending_mcp_bags(), "guard_pending_mcp_bags", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{T_BagValidity{}, a1}, Ok{T_BagValidity{}, a0}]) == Ok{T_GuardVerdict{}, K.guard_pending_mcp_bags(a0, a1, a2, a3)} : Val}
def mean_guard_pending_mcp_bags(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case K.BagAbsent{} K.BagAbsent{} +bags_agree +in_allowlist:
      {==}
    case K.BagAbsent{} K.BagValidHost{} +bags_agree +in_allowlist:
      {==}
    case K.BagAbsent{} K.BagInvalid{} +bags_agree +in_allowlist:
      {==}
    case K.BagValidHost{} K.BagAbsent{} +bags_agree +in_allowlist:
      {==}
    case K.BagValidHost{} K.BagValidHost{} +bags_agree +in_allowlist:
      {==}
    case K.BagValidHost{} K.BagInvalid{} +bags_agree +in_allowlist:
      {==}
    case K.BagInvalid{} +args_bag +bags_agree +in_allowlist:
      match args_bag:
        case K.BagAbsent{}:
          {==}
        case K.BagValidHost{}:
          {==}
        case K.BagInvalid{}:
          {==}

def sig_guard_provider_pending_call() -> SigTy:
  SigTy{[T_ToolNameKind{}, T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}, Boo{}], T_GuardVerdict{}}

law sig_match_guard_provider_pending_call:
  {def_sig(spec(), "guard_provider_pending_call") == Some{antt_sig(sig_guard_provider_pending_call())} : Maybe<&2, List<&2, String>>}
def sig_match_guard_provider_pending_call():
  {==}

law def_eqs_guard_provider_pending_call:
  {def_eqs(spec(), "guard_provider_pending_call") == d_guard_provider_pending_call() : List<&2, Eq>}
def def_eqs_guard_provider_pending_call():
  {==}

def sig_type_guard_provider_pending_call() -> fn_type(sig_guard_provider_pending_call()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => K.guard_provider_pending_call(a0, a1, a2, a3, a4, a5, a6, a7)

law mean_guard_provider_pending_call:
  for +a0: K.ToolNameKind
  for +a1: K.TitleKind
  for +a2: K.CallKind
  for +a3: K.BagValidity
  for +a4: K.BagValidity
  for +a5: Bool
  for +a6: Bool
  for +a7: Bool
  {run(d_guard_provider_pending_call(), "guard_provider_pending_call", [Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{T_BagValidity{}, a4}, Ok{T_BagValidity{}, a3}, Ok{T_CallKind{}, a2}, Ok{T_TitleKind{}, a1}, Ok{T_ToolNameKind{}, a0}]) == Ok{T_GuardVerdict{}, K.guard_provider_pending_call(a0, a1, a2, a3, a4, a5, a6, a7)} : Val}
def mean_guard_provider_pending_call(a0, a1, a2, a3, a4, a5, a6, a7):
  match a0 a1 a2 a3 a4 a5 a6 a7:
    case K.NameHarmlessBuiltin{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.NameCallMcpTool{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.NameBridgeCanonical{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.NameOther{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.NameNone{} +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}

def sig_guard_tool_update() -> SigTy:
  SigTy{[T_PermLane{}, T_UpdateKind{}, T_ToolStatus{}, T_ToolNameKind{}, T_TitleKind{}, T_CallKind{}, T_BagValidity{}, T_BagValidity{}, Boo{}, Boo{}, Boo{}], T_GuardVerdict{}}

law sig_match_guard_tool_update:
  {def_sig(spec(), "guard_tool_update") == Some{antt_sig(sig_guard_tool_update())} : Maybe<&2, List<&2, String>>}
def sig_match_guard_tool_update():
  {==}

law def_eqs_guard_tool_update:
  {def_eqs(spec(), "guard_tool_update") == d_guard_tool_update() : List<&2, Eq>}
def def_eqs_guard_tool_update():
  {==}

def sig_type_guard_tool_update() -> fn_type(sig_guard_tool_update()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => a10 => K.guard_tool_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)

law mean_guard_tool_update:
  for +a0: K.PermLane
  for +a1: K.UpdateKind
  for +a2: K.ToolStatus
  for +a3: K.ToolNameKind
  for +a4: K.TitleKind
  for +a5: K.CallKind
  for +a6: K.BagValidity
  for +a7: K.BagValidity
  for +a8: Bool
  for +a9: Bool
  for +a10: Bool
  {run(d_guard_tool_update(), "guard_tool_update", [Ok{Boo{}, a10}, Ok{Boo{}, a9}, Ok{Boo{}, a8}, Ok{T_BagValidity{}, a7}, Ok{T_BagValidity{}, a6}, Ok{T_CallKind{}, a5}, Ok{T_TitleKind{}, a4}, Ok{T_ToolNameKind{}, a3}, Ok{T_ToolStatus{}, a2}, Ok{T_UpdateKind{}, a1}, Ok{T_PermLane{}, a0}]) == Ok{T_GuardVerdict{}, K.guard_tool_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)} : Val}
def mean_guard_tool_update(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10:
    case K.PermSubscription{} K.UpdToolCall{} K.StatTerminal{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermSubscription{} K.UpdToolCallUpdate{} K.StatTerminal{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermSubscription{} K.UpdToolCall{} K.StatPending{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermSubscription{} K.UpdToolCallUpdate{} K.StatPending{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermSubscription{} K.UpdToolCall{} K.StatActive{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermSubscription{} K.UpdToolCallUpdate{} K.StatActive{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCall{} K.StatTerminal{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCall{} K.StatPending{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCall{} K.StatActive{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCallUpdate{} K.StatTerminal{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCallUpdate{} K.StatPending{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}
    case K.PermProvider{} K.UpdToolCallUpdate{} K.StatActive{} +name_kind +title_kind +call_kind +raw_bag +args_bag +bags_agree +title_matches_bag +in_allowlist:
      {==}

def sig_decision_allowed() -> SigTy:
  SigTy{[T_PermDecision{}], Boo{}}

law sig_match_decision_allowed:
  {def_sig(spec(), "decision_allowed") == Some{antt_sig(sig_decision_allowed())} : Maybe<&2, List<&2, String>>}
def sig_match_decision_allowed():
  {==}

law def_eqs_decision_allowed:
  {def_eqs(spec(), "decision_allowed") == d_decision_allowed() : List<&2, Eq>}
def def_eqs_decision_allowed():
  {==}

def sig_type_decision_allowed() -> fn_type(sig_decision_allowed()):
  a0 => L.decision_allowed(a0)

law mean_decision_allowed:
  for +a0: K.PermDecision
  {run(d_decision_allowed(), "decision_allowed", [Ok{T_PermDecision{}, a0}]) == Ok{Boo{}, L.decision_allowed(a0)} : Val}
def mean_decision_allowed(a0):
  match a0:
    case K.MkPermDecision{+v0, +v1}:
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
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BagValidity", [Member{"BagAbsent", [], [], "BagAbsent"}, Member{"BagValidHost", [], [], "BagValidHost"}, Member{"BagInvalid", [], [], "BagInvalid"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "TitleKind", [Member{"TitleNone", [], [], "TitleNone"}, Member{"TitleBridgeCanonical", [], [], "TitleBridgeCanonical"}, Member{"TitleCallMcpTool", [], [], "TitleCallMcpTool"}, Member{"TitleMcpBridge", [], [], "TitleMcpBridge"}, Member{"TitleMcpOther", [], [], "TitleMcpOther"}, Member{"TitleOther", [], [], "TitleOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "CallKind", [Member{"KindExecute", [], [], "KindExecute"}, Member{"KindOther", [], [], "KindOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ToolNameKind", [Member{"NameNone", [], [], "NameNone"}, Member{"NameBridgeCanonical", [], [], "NameBridgeCanonical"}, Member{"NameCallMcpTool", [], [], "NameCallMcpTool"}, Member{"NameHarmlessBuiltin", [], [], "NameHarmlessBuiltin"}, Member{"NameOther", [], [], "NameOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "OptionAvail", [Member{"OptionAvail", ["has_allow_once", "has_allow_always", "has_reject_once", "has_reject_always"], ["bool", "bool", "bool", "bool"], "MkOptionAvail"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "PermOutcome", [Member{"PickAllowOnce", [], [], "PickAllowOnce"}, Member{"PickAllowAlways", [], [], "PickAllowAlways"}, Member{"PickRejectOnce", [], [], "PickRejectOnce"}, Member{"PickRejectAlways", [], [], "PickRejectAlways"}, Member{"PickCancel", [], [], "PickCancel"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Struct{}, "PermDecision", [Member{"PermDecision", ["allowed", "outcome"], ["bool", "PermOutcome"], "MkPermDecision"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "PermLane", [Member{"PermProvider", [], [], "PermProvider"}, Member{"PermSubscription", [], [], "PermSubscription"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ToolStatus", [Member{"StatPending", [], [], "StatPending"}, Member{"StatActive", [], [], "StatActive"}, Member{"StatTerminal", [], [], "StatTerminal"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "GuardVerdict", [Member{"GuardAllow", [], [], "GuardAllow"}, Member{"GuardIgnore", [], [], "GuardIgnore"}, Member{"GuardRefuseCancel", [], [], "GuardRefuseCancel"}, Member{"GuardRefuseCancelAndAbort", [], [], "GuardRefuseCancelAndAbort"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "UpdateKind", [Member{"UpdToolCall", [], [], "UpdToolCall"}, Member{"UpdToolCallUpdate", [], [], "UpdToolCallUpdate"}], False{}},
    KFn{True{}, [], "bags_valid_host", [Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}], "bool", None{}, "bags_valid_host", ["    match raw_bag {", "        BagValidity::BagValidHost => match args_bag {", "                BagValidity::BagAbsent => true,", "                BagValidity::BagValidHost => bags_agree,", "                b2r_local0 => false,", "            },", "        BagValidity::BagAbsent => match args_bag {", "                BagValidity::BagValidHost => true,", "                b2r_local1 => false,", "            },", "        b2r_local2 => false,", "    }"]},
    KFn{True{}, [], "both_true", [Member{"a", [], ["bool"], ""}, Member{"b", [], ["bool"], ""}], "bool", None{}, "both_true", ["    match a {", "        true => match b {", "                true => true,", "                b2r_local3 => false,", "            },", "        b2r_local4 => false,", "    }"]},
    KFn{True{}, [], "resolve_bridge_from_title", [Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}], "bool", None{}, "resolve_bridge_from_title", ["    match title_kind {", "        TitleKind::TitleBridgeCanonical => match call_kind {", "                CallKind::KindExecute => false,", "                CallKind::KindOther => true,", "            },", "        TitleKind::TitleCallMcpTool => bags_valid_host(raw_bag, args_bag, bags_agree),", "        TitleKind::TitleMcpBridge => both_true(bags_valid_host(raw_bag, args_bag, bags_agree), title_matches_bag),", "        TitleKind::TitleMcpOther => false,", "        TitleKind::TitleNone => false,", "        TitleKind::TitleOther => false,", "    }"]},
    KFn{True{}, [], "resolve_bridge_target", [Member{"name_kind", [], ["ToolNameKind"], ""}, Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}], "bool", None{}, "resolve_bridge_target", ["    match name_kind {", "        ToolNameKind::NameBridgeCanonical => true,", "        ToolNameKind::NameCallMcpTool => bags_valid_host(raw_bag, args_bag, bags_agree),", "        ToolNameKind::NameHarmlessBuiltin => false,", "        ToolNameKind::NameOther => false,", "        ToolNameKind::NameNone => resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag),", "    }"]},
    KFn{True{}, [], "pick_allow_outcome", [Member{"opts", [], ["OptionAvail"], ""}], "PermOutcome", None{}, "pick_allow_outcome", ["    match opts {", "        OptionAvail { has_allow_once: b2r_local5, has_allow_always: b2r_local6, has_reject_once: b2r_local7, has_reject_always: b2r_local8 } => match b2r_local5 {", "                true => PermOutcome::PickAllowOnce,", "                false => match b2r_local6 {", "                        true => PermOutcome::PickAllowAlways,", "                        false => PermOutcome::PickCancel,", "                    },", "            },", "    }"]},
    KFn{True{}, [], "pick_reject_outcome", [Member{"opts", [], ["OptionAvail"], ""}], "PermOutcome", None{}, "pick_reject_outcome", ["    match opts {", "        OptionAvail { has_allow_once: b2r_local9, has_allow_always: b2r_local10, has_reject_once: b2r_local11, has_reject_always: b2r_local12 } => match b2r_local11 {", "                true => PermOutcome::PickRejectOnce,", "                false => match b2r_local12 {", "                        true => PermOutcome::PickRejectAlways,", "                        false => PermOutcome::PickCancel,", "                    },", "            },", "    }"]},
    KFn{True{}, [], "finalize_permission", [Member{"session_ok", [], ["bool"], ""}, Member{"turn_active", [], ["bool"], ""}, Member{"tool_call_id_ok", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}, Member{"bridge_ok", [], ["bool"], ""}, Member{"opts", [], ["OptionAvail"], ""}], "PermDecision", None{}, "finalize_permission", ["    match session_ok {", "        true => match turn_active {", "                true => match tool_call_id_ok {", "                        true => match in_allowlist {", "                                true => match bridge_ok {", "                                        true => PermDecision { allowed: true, outcome: pick_allow_outcome(opts) },", "                                        b2r_local13 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                                    },", "                                b2r_local14 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                            },", "                        b2r_local15 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                    },", "                b2r_local16 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "            },", "        b2r_local17 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "    }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum BagValidity {", "    BagAbsent,", "    BagValidHost,", "    BagInvalid,", "}", "", "impl Model for BagValidity {", "    ghost Value = { specs.BagValidity };", "    ghost BagAbsent = { specs.BagAbsent };", "    ghost BagValidHost = { specs.BagValidHost };", "    ghost BagInvalid = { specs.BagInvalid };", "}", "", "#[derive(Clone, Copy)]", "pub enum TitleKind {", "    TitleNone,", "    TitleBridgeCanonical,", "    TitleCallMcpTool,", "    TitleMcpBridge,", "    TitleMcpOther,", "    TitleOther,", "}", "", "impl Model for TitleKind {", "    ghost Value = { specs.TitleKind };", "    ghost TitleNone = { specs.TitleNone };", "    ghost TitleBridgeCanonical = { specs.TitleBridgeCanonical };", "    ghost TitleCallMcpTool = { specs.TitleCallMcpTool };", "    ghost TitleMcpBridge = { specs.TitleMcpBridge };", "    ghost TitleMcpOther = { specs.TitleMcpOther };", "    ghost TitleOther = { specs.TitleOther };", "}", "", "#[derive(Clone, Copy)]", "pub enum CallKind {", "    KindExecute,", "    KindOther,", "}", "", "impl Model for CallKind {", "    ghost Value = { specs.CallKind };", "    ghost KindExecute = { specs.KindExecute };", "    ghost KindOther = { specs.KindOther };", "}", "", "#[derive(Clone, Copy)]", "pub enum ToolNameKind {", "    NameNone,", "    NameBridgeCanonical,", "    NameCallMcpTool,", "    NameHarmlessBuiltin,", "    NameOther,", "}", "", "impl Model for ToolNameKind {", "    ghost Value = { specs.ToolNameKind };", "    ghost NameNone = { specs.NameNone };", "    ghost NameBridgeCanonical = { specs.NameBridgeCanonical };", "    ghost NameCallMcpTool = { specs.NameCallMcpTool };", "    ghost NameHarmlessBuiltin = { specs.NameHarmlessBuiltin };", "    ghost NameOther = { specs.NameOther };", "}", "", "#[derive(Clone, Copy)]", "pub struct OptionAvail {", "    pub has_allow_once: bool,", "    pub has_allow_always: bool,", "    pub has_reject_once: bool,", "    pub has_reject_always: bool,", "}", "", "impl Model for OptionAvail {", "    ghost Value = { specs.OptionAvail };", "    ghost OptionAvail = { λ has_allow_once has_allow_always has_reject_once has_reject_always. specs.MkOptionAvail has_allow_once has_allow_always has_reject_once has_reject_always };", "}", "", "#[derive(Clone, Copy)]", "pub enum PermOutcome {", "    PickAllowOnce,", "    PickAllowAlways,", "    PickRejectOnce,", "    PickRejectAlways,", "    PickCancel,", "}", "", "impl Model for PermOutcome {", "    ghost Value = { specs.PermOutcome };", "    ghost PickAllowOnce = { specs.PickAllowOnce };", "    ghost PickAllowAlways = { specs.PickAllowAlways };", "    ghost PickRejectOnce = { specs.PickRejectOnce };", "    ghost PickRejectAlways = { specs.PickRejectAlways };", "    ghost PickCancel = { specs.PickCancel };", "}", "", "#[derive(Clone, Copy)]", "pub struct PermDecision {", "    pub allowed: bool,", "    pub outcome: PermOutcome,", "}", "", "impl Model for PermDecision {", "    ghost Value = { specs.PermDecision };", "    ghost PermDecision = { λ allowed outcome. specs.MkPermDecision allowed outcome };", "}", "", "#[derive(Clone, Copy)]", "pub enum PermLane {", "    PermProvider,", "    PermSubscription,", "}", "", "impl Model for PermLane {", "    ghost Value = { specs.PermLane };", "    ghost PermProvider = { specs.PermProvider };", "    ghost PermSubscription = { specs.PermSubscription };", "}", "", "#[derive(Clone, Copy)]", "pub enum ToolStatus {", "    StatPending,", "    StatActive,", "    StatTerminal,", "}", "", "impl Model for ToolStatus {", "    ghost Value = { specs.ToolStatus };", "    ghost StatPending = { specs.StatPending };", "    ghost StatActive = { specs.StatActive };", "    ghost StatTerminal = { specs.StatTerminal };", "}", "", "#[derive(Clone, Copy)]", "pub enum GuardVerdict {", "    GuardAllow,", "    GuardIgnore,", "    GuardRefuseCancel,", "    GuardRefuseCancelAndAbort,", "}", "", "impl Model for GuardVerdict {", "    ghost Value = { specs.GuardVerdict };", "    ghost GuardAllow = { specs.GuardAllow };", "    ghost GuardIgnore = { specs.GuardIgnore };", "    ghost GuardRefuseCancel = { specs.GuardRefuseCancel };", "    ghost GuardRefuseCancelAndAbort = { specs.GuardRefuseCancelAndAbort };", "}", "", "#[derive(Clone, Copy)]", "pub enum UpdateKind {", "    UpdToolCall,", "    UpdToolCallUpdate,", "}", "", "impl Model for UpdateKind {", "    ghost Value = { specs.UpdateKind };", "    ghost UpdToolCall = { specs.UpdToolCall };", "    ghost UpdToolCallUpdate = { specs.UpdToolCallUpdate };", "}", "", "#[total]", "pub fn bags_valid_host(raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool) -> bool", "    ensures def_eq { result ≡ specs.bags_valid_host (raw_bag) (args_bag) (bags_agree) }", "{", "    match raw_bag {", "        BagValidity::BagValidHost => match args_bag {", "                BagValidity::BagAbsent => true,", "                BagValidity::BagValidHost => bags_agree,", "                b2r_local0 => false,", "            },", "        BagValidity::BagAbsent => match args_bag {", "                BagValidity::BagValidHost => true,", "                b2r_local1 => false,", "            },", "        b2r_local2 => false,", "    }", "}", "", "#[total]", "pub fn both_true(a: bool, b: bool) -> bool", "    ensures def_eq { result ≡ specs.both_true (a) (b) }", "{", "    match a {", "        true => match b {", "                true => true,", "                b2r_local3 => false,", "            },", "        b2r_local4 => false,", "    }", "}", "", "#[total]", "pub fn resolve_bridge_from_title(title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool) -> bool", "    ensures def_eq { result ≡ specs.resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) }", "{", "    match title_kind {", "        TitleKind::TitleBridgeCanonical => match call_kind {", "                CallKind::KindExecute => false,", "                CallKind::KindOther => true,", "            },", "        TitleKind::TitleCallMcpTool => bags_valid_host(raw_bag, args_bag, bags_agree),", "        TitleKind::TitleMcpBridge => both_true(bags_valid_host(raw_bag, args_bag, bags_agree), title_matches_bag),", "        TitleKind::TitleMcpOther => false,", "        TitleKind::TitleNone => false,", "        TitleKind::TitleOther => false,", "    }", "}", "", "#[total]", "pub fn resolve_bridge_target(name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool) -> bool", "    ensures def_eq { result ≡ specs.resolve_bridge_target (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) }", "{", "    match name_kind {", "        ToolNameKind::NameBridgeCanonical => true,", "        ToolNameKind::NameCallMcpTool => bags_valid_host(raw_bag, args_bag, bags_agree),", "        ToolNameKind::NameHarmlessBuiltin => false,", "        ToolNameKind::NameOther => false,", "        ToolNameKind::NameNone => resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag),", "    }", "}", "", "#[total]", "pub fn pick_allow_outcome(opts: OptionAvail) -> PermOutcome", "    ensures def_eq { result ≡ specs.pick_allow_outcome (opts) }", "{", "    match opts {", "        OptionAvail { has_allow_once: b2r_local5, has_allow_always: b2r_local6, has_reject_once: b2r_local7, has_reject_always: b2r_local8 } => match b2r_local5 {", "                true => PermOutcome::PickAllowOnce,", "                false => match b2r_local6 {", "                        true => PermOutcome::PickAllowAlways,", "                        false => PermOutcome::PickCancel,", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn pick_reject_outcome(opts: OptionAvail) -> PermOutcome", "    ensures def_eq { result ≡ specs.pick_reject_outcome (opts) }", "{", "    match opts {", "        OptionAvail { has_allow_once: b2r_local9, has_allow_always: b2r_local10, has_reject_once: b2r_local11, has_reject_always: b2r_local12 } => match b2r_local11 {", "                true => PermOutcome::PickRejectOnce,", "                false => match b2r_local12 {", "                        true => PermOutcome::PickRejectAlways,", "                        false => PermOutcome::PickCancel,", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn finalize_permission(session_ok: bool, turn_active: bool, tool_call_id_ok: bool, in_allowlist: bool, bridge_ok: bool, opts: OptionAvail) -> PermDecision", "    ensures def_eq { result ≡ specs.finalize_permission (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) (bridge_ok) (opts) }", "{", "    match session_ok {", "        true => match turn_active {", "                true => match tool_call_id_ok {", "                        true => match in_allowlist {", "                                true => match bridge_ok {", "                                        true => PermDecision { allowed: true, outcome: pick_allow_outcome(opts) },", "                                        b2r_local13 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                                    },", "                                b2r_local14 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                            },", "                        b2r_local15 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "                    },", "                b2r_local16 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "            },", "        b2r_local17 => PermDecision { allowed: false, outcome: pick_reject_outcome(opts) },", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "decide_permission", [Member{"lane", [], ["PermLane"], ""}, Member{"session_ok", [], ["bool"], ""}, Member{"turn_active", [], ["bool"], ""}, Member{"tool_call_id_ok", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}, Member{"name_kind", [], ["ToolNameKind"], ""}, Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}, Member{"opts", [], ["OptionAvail"], ""}], "PermDecision", None{}, "decide_permission", ["    match lane {", "        PermLane::PermSubscription => PermDecision { allowed: false, outcome: PermOutcome::PickCancel },", "        PermLane::PermProvider => finalize_permission(session_ok, turn_active, tool_call_id_ok, in_allowlist, resolve_bridge_target(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag), opts),", "    }"]},
    KFn{True{}, [], "guard_provider_verdict", [Member{"status", [], ["ToolStatus"], ""}, Member{"in_allowlist", [], ["bool"], ""}, Member{"bridge_ok", [], ["bool"], ""}], "GuardVerdict", None{}, "guard_provider_verdict", ["    match status {", "        ToolStatus::StatTerminal => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardIgnore,", "                        b2r_local18 => GuardVerdict::GuardIgnore,", "                    },", "                b2r_local19 => GuardVerdict::GuardIgnore,", "            },", "        ToolStatus::StatPending => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardAllow,", "                        b2r_local20 => GuardVerdict::GuardRefuseCancel,", "                    },", "                b2r_local21 => GuardVerdict::GuardRefuseCancel,", "            },", "        ToolStatus::StatActive => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardAllow,", "                        b2r_local22 => GuardVerdict::GuardRefuseCancelAndAbort,", "                    },", "                b2r_local23 => GuardVerdict::GuardRefuseCancelAndAbort,", "            },", "    }"]},
    KFn{True{}, [], "guard_provider_by_name", [Member{"status", [], ["ToolStatus"], ""}, Member{"name_kind", [], ["ToolNameKind"], ""}, Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}], "GuardVerdict", None{}, "guard_provider_by_name", ["    match name_kind {", "        ToolNameKind::NameHarmlessBuiltin => GuardVerdict::GuardAllow,", "        b2r_local24 => guard_provider_verdict(status, in_allowlist, resolve_bridge_target(b2r_local24, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)),", "    }"]},
    KFn{True{}, [], "guard_pending_mcp_bags", [Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}], "GuardVerdict", None{}, "guard_pending_mcp_bags", ["    match raw_bag {", "        BagValidity::BagAbsent => match args_bag {", "                BagValidity::BagAbsent => GuardVerdict::GuardIgnore,", "                BagValidity::BagValidHost => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "                BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "            },", "        BagValidity::BagValidHost => match args_bag {", "                BagValidity::BagAbsent => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "                BagValidity::BagValidHost => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, bags_agree),", "                BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "            },", "        BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "    }"]},
    KFn{True{}, [], "guard_provider_pending_call", [Member{"name_kind", [], ["ToolNameKind"], ""}, Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}], "GuardVerdict", None{}, "guard_provider_pending_call", ["    match name_kind {", "        ToolNameKind::NameHarmlessBuiltin => GuardVerdict::GuardAllow,", "        ToolNameKind::NameCallMcpTool => guard_pending_mcp_bags(raw_bag, args_bag, bags_agree, in_allowlist),", "        ToolNameKind::NameBridgeCanonical => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "        ToolNameKind::NameOther => GuardVerdict::GuardRefuseCancel,", "        ToolNameKind::NameNone => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)),", "    }"]},
    KFn{True{}, [], "guard_tool_update", [Member{"lane", [], ["PermLane"], ""}, Member{"upd_kind", [], ["UpdateKind"], ""}, Member{"status", [], ["ToolStatus"], ""}, Member{"name_kind", [], ["ToolNameKind"], ""}, Member{"title_kind", [], ["TitleKind"], ""}, Member{"call_kind", [], ["CallKind"], ""}, Member{"raw_bag", [], ["BagValidity"], ""}, Member{"args_bag", [], ["BagValidity"], ""}, Member{"bags_agree", [], ["bool"], ""}, Member{"title_matches_bag", [], ["bool"], ""}, Member{"in_allowlist", [], ["bool"], ""}], "GuardVerdict", None{}, "guard_tool_update", ["    match lane {", "        PermLane::PermSubscription => match status {", "                ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                ToolStatus::StatPending => GuardVerdict::GuardRefuseCancelAndAbort,", "                ToolStatus::StatActive => GuardVerdict::GuardRefuseCancelAndAbort,", "            },", "        PermLane::PermProvider => match upd_kind {", "                UpdateKind::UpdToolCall => match status {", "                        ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                        ToolStatus::StatPending => guard_provider_pending_call(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                        ToolStatus::StatActive => guard_provider_by_name(ToolStatus::StatActive, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                    },", "                UpdateKind::UpdToolCallUpdate => match status {", "                        ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                        ToolStatus::StatPending => guard_provider_by_name(ToolStatus::StatPending, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                        ToolStatus::StatActive => guard_provider_by_name(ToolStatus::StatActive, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                    },", "            },", "    }"]},
    KFn{True{}, [], "decision_allowed", [Member{"d", [], ["PermDecision"], ""}], "bool", None{}, "decision_allowed", ["    match d {", "        PermDecision { allowed: b2r_local172, outcome: b2r_local173 } => b2r_local172,", "    }"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn decide_permission(lane: PermLane, session_ok: bool, turn_active: bool, tool_call_id_ok: bool, in_allowlist: bool, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool, opts: OptionAvail) -> PermDecision", "    ensures def_eq { result ≡ specs.decide_permission (lane) (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (opts) }", "{", "    match lane {", "        PermLane::PermSubscription => PermDecision { allowed: false, outcome: PermOutcome::PickCancel },", "        PermLane::PermProvider => finalize_permission(session_ok, turn_active, tool_call_id_ok, in_allowlist, resolve_bridge_target(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag), opts),", "    }", "}", "", "#[total]", "pub fn guard_provider_verdict(status: ToolStatus, in_allowlist: bool, bridge_ok: bool) -> GuardVerdict", "    ensures def_eq { result ≡ specs.guard_provider_verdict (status) (in_allowlist) (bridge_ok) }", "{", "    match status {", "        ToolStatus::StatTerminal => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardIgnore,", "                        b2r_local18 => GuardVerdict::GuardIgnore,", "                    },", "                b2r_local19 => GuardVerdict::GuardIgnore,", "            },", "        ToolStatus::StatPending => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardAllow,", "                        b2r_local20 => GuardVerdict::GuardRefuseCancel,", "                    },", "                b2r_local21 => GuardVerdict::GuardRefuseCancel,", "            },", "        ToolStatus::StatActive => match in_allowlist {", "                true => match bridge_ok {", "                        true => GuardVerdict::GuardAllow,", "                        b2r_local22 => GuardVerdict::GuardRefuseCancelAndAbort,", "                    },", "                b2r_local23 => GuardVerdict::GuardRefuseCancelAndAbort,", "            },", "    }", "}", "", "#[total]", "pub fn guard_provider_by_name(status: ToolStatus, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool, in_allowlist: bool) -> GuardVerdict", "    ensures def_eq { result ≡ specs.guard_provider_by_name (status) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist) }", "{", "    match name_kind {", "        ToolNameKind::NameHarmlessBuiltin => GuardVerdict::GuardAllow,", "        b2r_local24 => guard_provider_verdict(status, in_allowlist, resolve_bridge_target(b2r_local24, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)),", "    }", "}", "", "#[total]", "pub fn guard_pending_mcp_bags(raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, in_allowlist: bool) -> GuardVerdict", "    ensures def_eq { result ≡ specs.guard_pending_mcp_bags (raw_bag) (args_bag) (bags_agree) (in_allowlist) }", "{", "    match raw_bag {", "        BagValidity::BagAbsent => match args_bag {", "                BagValidity::BagAbsent => GuardVerdict::GuardIgnore,", "                BagValidity::BagValidHost => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "                BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "            },", "        BagValidity::BagValidHost => match args_bag {", "                BagValidity::BagAbsent => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "                BagValidity::BagValidHost => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, bags_agree),", "                BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "            },", "        BagValidity::BagInvalid => GuardVerdict::GuardRefuseCancel,", "    }", "}", "", "#[total]", "pub fn guard_provider_pending_call(name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool, in_allowlist: bool) -> GuardVerdict", "    ensures def_eq { result ≡ specs.guard_provider_pending_call (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist) }", "{", "    match name_kind {", "        ToolNameKind::NameHarmlessBuiltin => GuardVerdict::GuardAllow,", "        ToolNameKind::NameCallMcpTool => guard_pending_mcp_bags(raw_bag, args_bag, bags_agree, in_allowlist),", "        ToolNameKind::NameBridgeCanonical => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, true),", "        ToolNameKind::NameOther => GuardVerdict::GuardRefuseCancel,", "        ToolNameKind::NameNone => guard_provider_verdict(ToolStatus::StatPending, in_allowlist, resolve_bridge_from_title(title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag)),", "    }", "}", "", "#[total]", "pub fn guard_tool_update(lane: PermLane, upd_kind: UpdateKind, status: ToolStatus, name_kind: ToolNameKind, title_kind: TitleKind, call_kind: CallKind, raw_bag: BagValidity, args_bag: BagValidity, bags_agree: bool, title_matches_bag: bool, in_allowlist: bool) -> GuardVerdict", "    ensures def_eq { result ≡ specs.guard_tool_update (lane) (upd_kind) (status) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist) }", "{", "    match lane {", "        PermLane::PermSubscription => match status {", "                ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                ToolStatus::StatPending => GuardVerdict::GuardRefuseCancelAndAbort,", "                ToolStatus::StatActive => GuardVerdict::GuardRefuseCancelAndAbort,", "            },", "        PermLane::PermProvider => match upd_kind {", "                UpdateKind::UpdToolCall => match status {", "                        ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                        ToolStatus::StatPending => guard_provider_pending_call(name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                        ToolStatus::StatActive => guard_provider_by_name(ToolStatus::StatActive, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                    },", "                UpdateKind::UpdToolCallUpdate => match status {", "                        ToolStatus::StatTerminal => GuardVerdict::GuardIgnore,", "                        ToolStatus::StatPending => guard_provider_by_name(ToolStatus::StatPending, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                        ToolStatus::StatActive => guard_provider_by_name(ToolStatus::StatActive, name_kind, title_kind, call_kind, raw_bag, args_bag, bags_agree, title_matches_bag, in_allowlist),", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn decision_allowed(d: PermDecision) -> bool", "    ensures def_eq { result ≡ specs.decision_allowed (d) }", "{", "    match d {", "        PermDecision { allowed: b2r_local172, outcome: b2r_local173 } => b2r_local172,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), kernel_1())

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["bags_valid_host", "both_true", "resolve_bridge_from_title", "resolve_bridge_target", "pick_allow_outcome", "pick_reject_outcome", "finalize_permission", "decide_permission", "guard_provider_verdict", "guard_provider_by_name", "guard_pending_mcp_bags", "guard_provider_pending_call", "guard_tool_update", "decision_allowed"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
