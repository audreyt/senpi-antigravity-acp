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
    SOther{""},
    SOther{"abbrev pub str_eq : List ℕ → List ℕ → Bool"},
    SOther{"str_eq a b = text_eq a b"},
    SOther{""},
    SOther{"abbrev pub str_is_empty : List ℕ → Bool"},
    SOther{"str_is_empty [] = true"},
    SOther{"str_is_empty (_ ∷ _) = false"},
    SOther{""},
    SData{DataDecl{"BagValidity", [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}]}},
    SOther{""},
    SData{DataDecl{"TitleKind", [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}]}},
    SOther{""},
    SData{DataDecl{"CallKind", [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}]}},
    SOther{""},
    SData{DataDecl{"ToolNameKind", [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}]}},
    SOther{""},
    SData{DataDecl{"OptionAvail", [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}]}},
    SOther{""},
    SData{DataDecl{"PermOutcome", [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}]}},
    SOther{""},
    SData{DataDecl{"PermDecision", [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}]}},
    SOther{""},
    SData{DataDecl{"PermLane", [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}]}},
    SOther{""},
    SData{DataDecl{"ToolStatus", [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}]}},
    SOther{""},
    SData{DataDecl{"GuardVerdict", [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}]}},
    SOther{""},
    SData{DataDecl{"UpdateKind", [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}]}},
    SOther{""},
    SOther{"unfoldable pub bags_valid_host : BagValidity → BagValidity → Bool → Bool"},
    SOther{"bags_valid_host raw_bag args_bag bags_agree = (elim (raw_bag) [ BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ true | BagValidHost ↦ bags_agree | BagInvalid ↦ false ]) | BagAbsent ↦ (elim (args_bag) [ BagValidHost ↦ true | BagAbsent ↦ false | BagInvalid ↦ false ]) | BagInvalid ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub both_true : Bool → Bool → Bool"},
    SOther{"both_true a b = (elim (a) [ true ↦ (elim (b) [ true ↦ true | false ↦ false ]) | false ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub resolve_bridge_from_title : TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool"},
    SOther{"resolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (title_kind) [ TitleBridgeCanonical ↦ (elim (call_kind) [ KindExecute ↦ false | KindOther ↦ true ]) | TitleCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | TitleMcpBridge ↦ (both_true ((bags_valid_host (raw_bag) (args_bag) (bags_agree))) (title_matches_bag)) | TitleMcpOther ↦ false | TitleNone ↦ false | TitleOther ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub resolve_bridge_target : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool"},
    SOther{"resolve_bridge_target name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (name_kind) [ NameBridgeCanonical ↦ true | NameCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | NameHarmlessBuiltin ↦ false | NameOther ↦ false | NameNone ↦ (resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)) ])"},
    SOther{""},
    SOther{"unfoldable pub pick_allow_outcome : OptionAvail → PermOutcome"},
    SOther{"pick_allow_outcome opts = (elim (opts) [ MkOptionAvail b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (elim (b2r_local5) [ true ↦ PickAllowOnce | false ↦ (elim (b2r_local6) [ true ↦ PickAllowAlways | false ↦ PickCancel ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub pick_reject_outcome : OptionAvail → PermOutcome"},
    SOther{"pick_reject_outcome opts = (elim (opts) [ MkOptionAvail b2r_local9 b2r_local10 b2r_local11 b2r_local12 ↦ (elim (b2r_local11) [ true ↦ PickRejectOnce | false ↦ (elim (b2r_local12) [ true ↦ PickRejectAlways | false ↦ PickCancel ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub finalize_permission : Bool → Bool → Bool → Bool → Bool → OptionAvail → PermDecision"},
    SOther{"finalize_permission session_ok turn_active tool_call_id_ok in_allowlist bridge_ok opts = (elim (session_ok) [ true ↦ (elim (turn_active) [ true ↦ (elim (tool_call_id_ok) [ true ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ (MkPermDecision (true) ((pick_allow_outcome (opts)))) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_permission : PermLane → Bool → Bool → Bool → Bool → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → OptionAvail → PermDecision"},
    SOther{"decide_permission lane session_ok turn_active tool_call_id_ok in_allowlist name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag opts = (elim (lane) [ PermSubscription ↦ (MkPermDecision (false) (PickCancel)) | PermProvider ↦ (finalize_permission (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) ((resolve_bridge_target (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag))) (opts)) ])"},
    SOther{""},
    SOther{"unfoldable pub guard_provider_verdict : ToolStatus → Bool → Bool → GuardVerdict"},
    SOther{"guard_provider_verdict status in_allowlist bridge_ok = (elim (status) [ StatTerminal ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardIgnore | false ↦ GuardIgnore ]) | false ↦ GuardIgnore ]) | StatPending ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancel ]) | false ↦ GuardRefuseCancel ]) | StatActive ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancelAndAbort ]) | false ↦ GuardRefuseCancelAndAbort ]) ])"},
    SOther{""},
    SOther{"unfoldable pub guard_provider_by_name : ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict"},
    SOther{"guard_provider_by_name status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameNone ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameNone) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameBridgeCanonical ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameBridgeCanonical) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameCallMcpTool ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameCallMcpTool) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameOther ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameOther) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])"},
    SOther{""},
    SOther{"unfoldable pub guard_pending_mcp_bags : BagValidity → BagValidity → Bool → Bool → GuardVerdict"},
    SOther{"guard_pending_mcp_bags raw_bag args_bag bags_agree in_allowlist = (elim (raw_bag) [ BagAbsent ↦ (elim (args_bag) [ BagAbsent ↦ GuardIgnore | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagInvalid ↦ GuardRefuseCancel ]) | BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (bags_agree)) | BagInvalid ↦ GuardRefuseCancel ]) | BagInvalid ↦ GuardRefuseCancel ])"},
    SOther{""},
    SOther{"unfoldable pub guard_provider_pending_call : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict"},
    SOther{"guard_provider_pending_call name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameCallMcpTool ↦ (guard_pending_mcp_bags (raw_bag) (args_bag) (bags_agree) (in_allowlist)) | NameBridgeCanonical ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | NameOther ↦ GuardRefuseCancel | NameNone ↦ (guard_provider_verdict (StatPending) (in_allowlist) ((resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data BagValidity : Type 0 where", "  BagAbsent : BagValidity", "  BagValidHost : BagValidity", "  BagInvalid : BagValidity", "", "pub data TitleKind : Type 0 where", "  TitleNone : TitleKind", "  TitleBridgeCanonical : TitleKind", "  TitleCallMcpTool : TitleKind", "  TitleMcpBridge : TitleKind", "  TitleMcpOther : TitleKind", "  TitleOther : TitleKind", "", "pub data CallKind : Type 0 where", "  KindExecute : CallKind", "  KindOther : CallKind", "", "pub data ToolNameKind : Type 0 where", "  NameNone : ToolNameKind", "  NameBridgeCanonical : ToolNameKind", "  NameCallMcpTool : ToolNameKind", "  NameHarmlessBuiltin : ToolNameKind", "  NameOther : ToolNameKind", "", "pub data OptionAvail : Type 0 where", "  MkOptionAvail : Bool → Bool → Bool → Bool → OptionAvail", "", "pub data PermOutcome : Type 0 where", "  PickAllowOnce : PermOutcome", "  PickAllowAlways : PermOutcome", "  PickRejectOnce : PermOutcome", "  PickRejectAlways : PermOutcome", "  PickCancel : PermOutcome", "", "pub data PermDecision : Type 0 where", "  MkPermDecision : Bool → PermOutcome → PermDecision", "", "pub data PermLane : Type 0 where", "  PermProvider : PermLane", "  PermSubscription : PermLane", "", "pub data ToolStatus : Type 0 where", "  StatPending : ToolStatus", "  StatActive : ToolStatus", "  StatTerminal : ToolStatus", "", "pub data GuardVerdict : Type 0 where", "  GuardAllow : GuardVerdict", "  GuardIgnore : GuardVerdict", "  GuardRefuseCancel : GuardVerdict", "  GuardRefuseCancelAndAbort : GuardVerdict", "", "pub data UpdateKind : Type 0 where", "  UpdToolCall : UpdateKind", "  UpdToolCallUpdate : UpdateKind", "", "unfoldable pub bags_valid_host : BagValidity → BagValidity → Bool → Bool", "bags_valid_host raw_bag args_bag bags_agree = (elim (raw_bag) [ BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ true | BagValidHost ↦ bags_agree | BagInvalid ↦ false ]) | BagAbsent ↦ (elim (args_bag) [ BagValidHost ↦ true | BagAbsent ↦ false | BagInvalid ↦ false ]) | BagInvalid ↦ false ])", "", "unfoldable pub both_true : Bool → Bool → Bool", "both_true a b = (elim (a) [ true ↦ (elim (b) [ true ↦ true | false ↦ false ]) | false ↦ false ])", "", "unfoldable pub resolve_bridge_from_title : TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool", "resolve_bridge_from_title title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (title_kind) [ TitleBridgeCanonical ↦ (elim (call_kind) [ KindExecute ↦ false | KindOther ↦ true ]) | TitleCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | TitleMcpBridge ↦ (both_true ((bags_valid_host (raw_bag) (args_bag) (bags_agree))) (title_matches_bag)) | TitleMcpOther ↦ false | TitleNone ↦ false | TitleOther ↦ false ])", "", "unfoldable pub resolve_bridge_target : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool", "resolve_bridge_target name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag = (elim (name_kind) [ NameBridgeCanonical ↦ true | NameCallMcpTool ↦ (bags_valid_host (raw_bag) (args_bag) (bags_agree)) | NameHarmlessBuiltin ↦ false | NameOther ↦ false | NameNone ↦ (resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)) ])", "", "unfoldable pub pick_allow_outcome : OptionAvail → PermOutcome", "pick_allow_outcome opts = (elim (opts) [ MkOptionAvail b2r_local5 b2r_local6 b2r_local7 b2r_local8 ↦ (elim (b2r_local5) [ true ↦ PickAllowOnce | false ↦ (elim (b2r_local6) [ true ↦ PickAllowAlways | false ↦ PickCancel ]) ]) ])", "", "unfoldable pub pick_reject_outcome : OptionAvail → PermOutcome", "pick_reject_outcome opts = (elim (opts) [ MkOptionAvail b2r_local9 b2r_local10 b2r_local11 b2r_local12 ↦ (elim (b2r_local11) [ true ↦ PickRejectOnce | false ↦ (elim (b2r_local12) [ true ↦ PickRejectAlways | false ↦ PickCancel ]) ]) ])", "", "unfoldable pub finalize_permission : Bool → Bool → Bool → Bool → Bool → OptionAvail → PermDecision", "finalize_permission session_ok turn_active tool_call_id_ok in_allowlist bridge_ok opts = (elim (session_ok) [ true ↦ (elim (turn_active) [ true ↦ (elim (tool_call_id_ok) [ true ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ (MkPermDecision (true) ((pick_allow_outcome (opts)))) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ]) | false ↦ (MkPermDecision (false) ((pick_reject_outcome (opts)))) ])", "", "unfoldable pub decide_permission : PermLane → Bool → Bool → Bool → Bool → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → OptionAvail → PermDecision", "decide_permission lane session_ok turn_active tool_call_id_ok in_allowlist name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag opts = (elim (lane) [ PermSubscription ↦ (MkPermDecision (false) (PickCancel)) | PermProvider ↦ (finalize_permission (session_ok) (turn_active) (tool_call_id_ok) (in_allowlist) ((resolve_bridge_target (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag))) (opts)) ])", "", "unfoldable pub guard_provider_verdict : ToolStatus → Bool → Bool → GuardVerdict", "guard_provider_verdict status in_allowlist bridge_ok = (elim (status) [ StatTerminal ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardIgnore | false ↦ GuardIgnore ]) | false ↦ GuardIgnore ]) | StatPending ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancel ]) | false ↦ GuardRefuseCancel ]) | StatActive ↦ (elim (in_allowlist) [ true ↦ (elim (bridge_ok) [ true ↦ GuardAllow | false ↦ GuardRefuseCancelAndAbort ]) | false ↦ GuardRefuseCancelAndAbort ]) ])", "", "unfoldable pub guard_provider_by_name : ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict", "guard_provider_by_name status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameNone ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameNone) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameBridgeCanonical ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameBridgeCanonical) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameCallMcpTool ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameCallMcpTool) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) | NameOther ↦ (guard_provider_verdict (status) (in_allowlist) ((resolve_bridge_target (NameOther) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])", "", "unfoldable pub guard_pending_mcp_bags : BagValidity → BagValidity → Bool → Bool → GuardVerdict", "guard_pending_mcp_bags raw_bag args_bag bags_agree in_allowlist = (elim (raw_bag) [ BagAbsent ↦ (elim (args_bag) [ BagAbsent ↦ GuardIgnore | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagInvalid ↦ GuardRefuseCancel ]) | BagValidHost ↦ (elim (args_bag) [ BagAbsent ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | BagValidHost ↦ (guard_provider_verdict (StatPending) (in_allowlist) (bags_agree)) | BagInvalid ↦ GuardRefuseCancel ]) | BagInvalid ↦ GuardRefuseCancel ])", "", "unfoldable pub guard_provider_pending_call : ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict", "guard_provider_pending_call name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (name_kind) [ NameHarmlessBuiltin ↦ GuardAllow | NameCallMcpTool ↦ (guard_pending_mcp_bags (raw_bag) (args_bag) (bags_agree) (in_allowlist)) | NameBridgeCanonical ↦ (guard_provider_verdict (StatPending) (in_allowlist) (true)) | NameOther ↦ GuardRefuseCancel | NameNone ↦ (guard_provider_verdict (StatPending) (in_allowlist) ((resolve_bridge_from_title (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag)))) ])"] : List<&2, String>}:
  {==}

def spec_parts_1() -> List<&2, SpecPart>:
  [
    SOther{""},
    SOther{"unfoldable pub guard_tool_update : PermLane → UpdateKind → ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict"},
    SOther{"guard_tool_update lane upd_kind status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (lane) [ PermSubscription ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ GuardRefuseCancelAndAbort | StatActive ↦ GuardRefuseCancelAndAbort ]) | PermProvider ↦ (elim (upd_kind) [ UpdToolCall ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_pending_call (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) | UpdToolCallUpdate ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_by_name (StatPending) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub decision_allowed : PermDecision → Bool"},
    SOther{"decision_allowed d = (elim (d) [ MkPermDecision b2r_local172 b2r_local173 ↦ b2r_local172 ])"}
  ]

def spec_parts_text_1() -> {show_spec_parts(spec_parts_1()) == ["", "unfoldable pub guard_tool_update : PermLane → UpdateKind → ToolStatus → ToolNameKind → TitleKind → CallKind → BagValidity → BagValidity → Bool → Bool → Bool → GuardVerdict", "guard_tool_update lane upd_kind status name_kind title_kind call_kind raw_bag args_bag bags_agree title_matches_bag in_allowlist = (elim (lane) [ PermSubscription ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ GuardRefuseCancelAndAbort | StatActive ↦ GuardRefuseCancelAndAbort ]) | PermProvider ↦ (elim (upd_kind) [ UpdToolCall ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_pending_call (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) | UpdToolCallUpdate ↦ (elim (status) [ StatTerminal ↦ GuardIgnore | StatPending ↦ (guard_provider_by_name (StatPending) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) | StatActive ↦ (guard_provider_by_name (StatActive) (name_kind) (title_kind) (call_kind) (raw_bag) (args_bag) (bags_agree) (title_matches_bag) (in_allowlist)) ]) ]) ])", "", "unfoldable pub decision_allowed : PermDecision → Bool", "decision_allowed d = (elim (d) [ MkPermDecision b2r_local172 b2r_local173 ↦ b2r_local172 ])"] : List<&2, String>}:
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
    Note{"// `a ≢ b` means a and b differ."},
    Note{""},
    Specs{"senpi_permissions", [["BagAbsent", "BagInvalid", "BagValidHost", "BagValidity", "CallKind", "GuardAllow"], ["GuardIgnore", "GuardRefuseCancel", "GuardRefuseCancelAndAbort", "KindExecute"], ["MkOptionAvail", "MkPermDecision", "NameCallMcpTool", "NameHarmlessBuiltin"], ["NameNone", "NameOther", "OptionAvail", "PermLane", "PermProvider", "PermSubscription"], ["PickAllowAlways", "PickAllowOnce", "PickCancel", "PickRejectAlways", "PickRejectOnce"], ["StatActive", "StatPending", "StatTerminal", "TitleBridgeCanonical", "TitleKind"], ["ToolNameKind", "UpdToolCall", "UpdToolCallUpdate", "UpdateKind", "decide_permission"], ["decision_allowed", "guard_tool_update", "pick_allow_outcome", "pick_reject_outcome"], ["resolve_bridge_target"]]},
    Has{KLaw{[], "sub_always_cancels_permission", None{}, ["", "        (s_ok turn_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) →", "        (tk : TitleKind) → (ck : CallKind) → (rb ab : BagValidity) →", "        (agree tmatch : Bool) → (opts : OptionAvail) →", "        decide_permission", "            PermSubscription", "            s_ok", "            turn_ok", "            id_ok", "            allow_ok", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            opts", "        ≡ MkPermDecision false PickCancel", "    "]}},
    Has{KLaw{[], "sub_refuses_all_active_tools", None{}, ["", "        (upd : UpdateKind) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermSubscription", "            upd", "            StatActive", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    "]}},
    Has{KLaw{[], "sub_refuses_all_pending_tools", None{}, ["", "        (upd : UpdateKind) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermSubscription", "            upd", "            StatPending", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    "]}},
    Has{KLaw{[], "terminal_status_always_ignored", None{}, ["", "        (lane : PermLane) → (upd : UpdateKind) → (nk : ToolNameKind) →", "        (tk : TitleKind) → (ck : CallKind) → (rb ab : BagValidity) →", "        (agree tmatch allow_ok : Bool) →", "        guard_tool_update lane upd StatTerminal nk tk ck rb ab agree tmatch allow_ok", "        ≡ GuardIgnore", "    "]}},
    Has{KLaw{[], "allow_never_picks_reject", None{}, ["", "        (a1 a2 r1 r2 : Bool) →", "        pick_allow_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickRejectOnce", "    "]}},
    Has{KLaw{[], "allow_never_picks_reject_always", None{}, ["", "        (a1 a2 r1 r2 : Bool) →", "        pick_allow_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickRejectAlways", "    "]}},
    Has{KLaw{[], "deny_never_picks_allow", None{}, ["", "        (a1 a2 r1 r2 : Bool) →", "        pick_reject_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickAllowOnce", "    "]}},
    Has{KLaw{[], "deny_never_picks_allow_always", None{}, ["", "        (a1 a2 r1 r2 : Bool) →", "        pick_reject_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickAllowAlways", "    "]}},
    Has{KLaw{[], "missing_session_denies", None{}, ["", "        (turn_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 false", "                 turn_ok", "                 id_ok", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    "]}},
    Has{KLaw{[], "inactive_turn_denies", None{}, ["", "        (s_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 false", "                 id_ok", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    "]}},
    Has{KLaw{[], "missing_tool_call_id_denies", None{}, ["", "        (s_ok turn_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 turn_ok", "                 false", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    "]}},
    Has{KLaw{[], "unlisted_bridge_tool_denies", None{}, ["", "        (s_ok turn_ok id_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 turn_ok", "                 id_ok", "                 false", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    "]}},
    Has{KLaw{[], "nameless_execute_rejected", None{}, ["", "        (rb ab : BagValidity) → (agree tmatch : Bool) →", "        resolve_bridge_target", "            NameNone", "            TitleBridgeCanonical", "            KindExecute", "            rb", "            ab", "            agree", "            tmatch", "        ≡ false", "    "]}},
    Has{KLaw{[], "invalid_raw_bag_rejected", None{}, ["", "        (tk : TitleKind) → (ck : CallKind) → (ab : BagValidity) →", "        (agree tmatch : Bool) →", "        resolve_bridge_target NameCallMcpTool tk ck BagInvalid ab agree tmatch", "        ≡ false", "    "]}},
    Has{KLaw{[], "disagreeing_bags_rejected", None{}, ["", "        (tk : TitleKind) → (ck : CallKind) → (tmatch : Bool) →", "        resolve_bridge_target", "            NameCallMcpTool", "            tk", "            ck", "            BagValidHost", "            BagValidHost", "            false", "            tmatch", "        ≡ false", "    "]}},
    Has{KLaw{[], "tool_call_update_missing_bags_refused", None{}, ["", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCallUpdate", "            StatActive", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    "]}},
    Has{KLaw{[], "provider_pending_call_mcp_tool_pre_bag_ignored", None{}, ["", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCall", "            StatPending", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardIgnore", "    "]}},
    Has{KLaw{[], "provider_pending_update_call_mcp_tool_missing_bags_refused", None{}, ["", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCallUpdate", "            StatPending", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancel", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "// `a ≢ b` means a and b differ.", "", "ghost {", "    from Rattle.senpi_permissions.specs use", "        BagAbsent, BagInvalid, BagValidHost, BagValidity, CallKind, GuardAllow,", "        GuardIgnore, GuardRefuseCancel, GuardRefuseCancelAndAbort, KindExecute,", "        MkOptionAvail, MkPermDecision, NameCallMcpTool, NameHarmlessBuiltin,", "        NameNone, NameOther, OptionAvail, PermLane, PermProvider, PermSubscription,", "        PickAllowAlways, PickAllowOnce, PickCancel, PickRejectAlways, PickRejectOnce,", "        StatActive, StatPending, StatTerminal, TitleBridgeCanonical, TitleKind,", "        ToolNameKind, UpdToolCall, UpdToolCallUpdate, UpdateKind, decide_permission,", "        decision_allowed, guard_tool_update, pick_allow_outcome, pick_reject_outcome,", "        resolve_bridge_target", "};", "", "#[total]", "pub fn sub_always_cancels_permission()", "    ensures {", "        (s_ok turn_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) →", "        (tk : TitleKind) → (ck : CallKind) → (rb ab : BagValidity) →", "        (agree tmatch : Bool) → (opts : OptionAvail) →", "        decide_permission", "            PermSubscription", "            s_ok", "            turn_ok", "            id_ok", "            allow_ok", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            opts", "        ≡ MkPermDecision false PickCancel", "    }", "{}", "", "#[total]", "pub fn sub_refuses_all_active_tools()", "    ensures {", "        (upd : UpdateKind) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermSubscription", "            upd", "            StatActive", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    }", "{}", "", "#[total]", "pub fn sub_refuses_all_pending_tools()", "    ensures {", "        (upd : UpdateKind) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermSubscription", "            upd", "            StatPending", "            nk", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    }", "{}", "", "#[total]", "pub fn terminal_status_always_ignored()", "    ensures {", "        (lane : PermLane) → (upd : UpdateKind) → (nk : ToolNameKind) →", "        (tk : TitleKind) → (ck : CallKind) → (rb ab : BagValidity) →", "        (agree tmatch allow_ok : Bool) →", "        guard_tool_update lane upd StatTerminal nk tk ck rb ab agree tmatch allow_ok", "        ≡ GuardIgnore", "    }", "{}", "", "#[total]", "pub fn allow_never_picks_reject()", "    ensures {", "        (a1 a2 r1 r2 : Bool) →", "        pick_allow_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickRejectOnce", "    }", "{}", "", "#[total]", "pub fn allow_never_picks_reject_always()", "    ensures {", "        (a1 a2 r1 r2 : Bool) →", "        pick_allow_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickRejectAlways", "    }", "{}", "", "#[total]", "pub fn deny_never_picks_allow()", "    ensures {", "        (a1 a2 r1 r2 : Bool) →", "        pick_reject_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickAllowOnce", "    }", "{}", "", "#[total]", "pub fn deny_never_picks_allow_always()", "    ensures {", "        (a1 a2 r1 r2 : Bool) →", "        pick_reject_outcome (MkOptionAvail a1 a2 r1 r2) ≢ PickAllowAlways", "    }", "{}", "", "#[total]", "pub fn missing_session_denies()", "    ensures {", "        (turn_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 false", "                 turn_ok", "                 id_ok", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn inactive_turn_denies()", "    ensures {", "        (s_ok id_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 false", "                 id_ok", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn missing_tool_call_id_denies()", "    ensures {", "        (s_ok turn_ok allow_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 turn_ok", "                 false", "                 allow_ok", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn unlisted_bridge_tool_denies()", "    ensures {", "        (s_ok turn_ok id_ok : Bool) → (nk : ToolNameKind) → (tk : TitleKind) →", "        (ck : CallKind) → (rb ab : BagValidity) → (agree tmatch : Bool) →", "        (opts : OptionAvail) →", "        decision_allowed", "            (decide_permission", "                 PermProvider", "                 s_ok", "                 turn_ok", "                 id_ok", "                 false", "                 nk", "                 tk", "                 ck", "                 rb", "                 ab", "                 agree", "                 tmatch", "                 opts)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn nameless_execute_rejected()", "    ensures {", "        (rb ab : BagValidity) → (agree tmatch : Bool) →", "        resolve_bridge_target", "            NameNone", "            TitleBridgeCanonical", "            KindExecute", "            rb", "            ab", "            agree", "            tmatch", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn invalid_raw_bag_rejected()", "    ensures {", "        (tk : TitleKind) → (ck : CallKind) → (ab : BagValidity) →", "        (agree tmatch : Bool) →", "        resolve_bridge_target NameCallMcpTool tk ck BagInvalid ab agree tmatch", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn disagreeing_bags_rejected()", "    ensures {", "        (tk : TitleKind) → (ck : CallKind) → (tmatch : Bool) →", "        resolve_bridge_target", "            NameCallMcpTool", "            tk", "            ck", "            BagValidHost", "            BagValidHost", "            false", "            tmatch", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn tool_call_update_missing_bags_refused()", "    ensures {", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCallUpdate", "            StatActive", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    }", "{}", "", "#[total]", "pub fn provider_pending_call_mcp_tool_pre_bag_ignored()", "    ensures {", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCall", "            StatPending", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardIgnore", "    }", "{}", "", "#[total]", "pub fn provider_pending_update_call_mcp_tool_missing_bags_refused()", "    ensures {", "        (tk : TitleKind) → (ck : CallKind) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            UpdToolCallUpdate", "            StatPending", "            NameCallMcpTool", "            tk", "            ck", "            BagAbsent", "            BagAbsent", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancel", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt_1() -> List<&2, Part>:
  [
    Has{KLaw{[], "non_bridge_other_builtin_refused", None{}, ["", "        (upd : UpdateKind) → (tk : TitleKind) → (ck : CallKind) →", "        (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            upd", "            StatActive", "            NameOther", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    "]}},
    Has{KLaw{[], "harmless_builtin_allowed_in_provider", None{}, ["", "        (upd : UpdateKind) → (tk : TitleKind) → (ck : CallKind) →", "        (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            upd", "            StatActive", "            NameHarmlessBuiltin", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardAllow", "    "]}}
  ]

def laws_rt_text_1() -> {show_parts(laws_rt_1()) == ["#[total]", "pub fn non_bridge_other_builtin_refused()", "    ensures {", "        (upd : UpdateKind) → (tk : TitleKind) → (ck : CallKind) →", "        (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            upd", "            StatActive", "            NameOther", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardRefuseCancelAndAbort", "    }", "{}", "", "#[total]", "pub fn harmless_builtin_allowed_in_provider()", "    ensures {", "        (upd : UpdateKind) → (tk : TitleKind) → (ck : CallKind) →", "        (rb ab : BagValidity) → (agree tmatch allow_ok : Bool) →", "        guard_tool_update", "            PermProvider", "            upd", "            StatActive", "            NameHarmlessBuiltin", "            tk", "            ck", "            rb", "            ab", "            agree", "            tmatch", "            allow_ok", "        ≡ GuardAllow", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  List.append(&2, Part, laws_rt_0(), laws_rt_1())

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_permissions") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["sub_always_cancels_permission", "sub_refuses_all_active_tools", "sub_refuses_all_pending_tools", "terminal_status_always_ignored", "allow_never_picks_reject", "allow_never_picks_reject_always", "deny_never_picks_allow", "deny_never_picks_allow_always", "missing_session_denies", "inactive_turn_denies", "missing_tool_call_id_denies", "unlisted_bridge_tool_denies", "nameless_execute_rejected", "invalid_raw_bag_rejected", "disagreeing_bags_rejected", "tool_call_update_missing_bags_refused", "provider_pending_call_mcp_tool_pre_bag_ignored", "provider_pending_update_call_mcp_tool_missing_bags_refused", "non_bridge_other_builtin_refused", "harmless_builtin_allowed_in_provider"] : List<&2, String>}:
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
    -f_decide_permission: K.PermLane -> Bool -> Bool -> Bool -> Bool -> K.ToolNameKind -> K.TitleKind -> K.CallKind -> K.BagValidity -> K.BagValidity -> Bool -> Bool -> K.OptionAvail -> K.PermDecision,
    -f_decision_allowed: K.PermDecision -> Bool,
    -f_guard_tool_update: K.PermLane -> K.UpdateKind -> K.ToolStatus -> K.ToolNameKind -> K.TitleKind -> K.CallKind -> K.BagValidity -> K.BagValidity -> Bool -> Bool -> Bool -> K.GuardVerdict,
    -f_pick_allow_outcome: K.OptionAvail -> K.PermOutcome,
    -f_pick_reject_outcome: K.OptionAvail -> K.PermOutcome
  }

type OpsG2 is Data:
  OpsG2{
    -f_resolve_bridge_target: K.ToolNameKind -> K.TitleKind -> K.CallKind -> K.BagValidity -> K.BagValidity -> Bool -> Bool -> Bool
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => v12 => K.decide_permission(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12), v0 => L.decision_allowed(v0), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => K.guard_tool_update(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10), v0 => K.pick_allow_outcome(v0), v0 => K.pick_reject_outcome(v0)},
    OpsG2{v0 => v1 => v2 => v3 => v4 => v5 => v6 => K.resolve_bridge_target(v0, v1, v2, v3, v4, v5, v6)}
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
  T_BagValidity{}
  T_CallKind{}
  T_GuardVerdict{}
  T_OptionAvail{}
  T_PermDecision{}
  T_PermLane{}
  T_PermOutcome{}
  T_TitleKind{}
  T_ToolNameKind{}
  T_ToolStatus{}
  T_UpdateKind{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_BagValidity{}: K.BagValidity
    case T_CallKind{}: K.CallKind
    case T_GuardVerdict{}: K.GuardVerdict
    case T_OptionAvail{}: K.OptionAvail
    case T_PermDecision{}: K.PermDecision
    case T_PermLane{}: K.PermLane
    case T_PermOutcome{}: K.PermOutcome
    case T_TitleKind{}: K.TitleKind
    case T_ToolNameKind{}: K.ToolNameKind
    case T_ToolStatus{}: K.ToolStatus
    case T_UpdateKind{}: K.UpdateKind

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_BagValidity{}: "BagValidity"
    case T_CallKind{}: "CallKind"
    case T_GuardVerdict{}: "GuardVerdict"
    case T_OptionAvail{}: "OptionAvail"
    case T_PermDecision{}: "PermDecision"
    case T_PermLane{}: "PermLane"
    case T_PermOutcome{}: "PermOutcome"
    case T_TitleKind{}: "TitleKind"
    case T_ToolNameKind{}: "ToolNameKind"
    case T_ToolStatus{}: "ToolStatus"
    case T_UpdateKind{}: "UpdateKind"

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
  Bool.pick(Ty, String.eq(s, "ool"), Boo{}, Bool.pick(Ty, String.eq(s, "agValidity"), T_BagValidity{}, Bad{}))

def rt_type_of_go_10(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 76), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "ecision"), T_PermDecision{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 76), Bool.pick(Ty, String.eq(r, "ane"), T_PermLane{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "utcome"), T_PermOutcome{}, Bad{}), Bad{})))

def rt_type_of_n_9(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_10(c, r)

def rt_type_of_go_8(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 109), rt_type_of_n_9(r), Bad{})

def rt_type_of_n_7(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_8(c, r)

def rt_type_of_go_6(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 114), rt_type_of_n_7(r), Bad{})

def rt_type_of_n_5(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_6(c, r)

def rt_type_of_go_4(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 101), rt_type_of_n_5(r), Bad{})

def rt_type_of_n_3(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_4(c, r)

def rt_type_of_n_13(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "olNameKind"), T_ToolNameKind{}, Bool.pick(Ty, String.eq(s, "olStatus"), T_ToolStatus{}, Bad{}))

def rt_type_of_go_12(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 111), Bool.pick(Ty, U32.is_eq(c, 105), Bool.pick(Ty, String.eq(r, "tleKind"), T_TitleKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 111), rt_type_of_n_13(r), Bad{}))

def rt_type_of_n_11(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_12(c, r)

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 71), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), rt_type_of_n_2(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "allKind"), T_CallKind{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 71), Bool.pick(Ty, String.eq(r, "uardVerdict"), T_GuardVerdict{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "ptionAvail"), T_OptionAvail{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 85), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 80), rt_type_of_n_3(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 84), rt_type_of_n_11(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 85), Bool.pick(Ty, String.eq(r, "pdateKind"), T_UpdateKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{}))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_go_13(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 76), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "ecision"), T_PermDecision{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_eq(c, 76), Bool.pick(Ty, String.eq(r, "ane"), T_PermLane{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "utcome"), T_PermOutcome{}, Bad{}), Bad{})))

def bend_type_of_n_12(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_13(c, r)

def bend_type_of_go_11(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 109), bend_type_of_n_12(r), Bad{})

def bend_type_of_n_10(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_11(c, r)

def bend_type_of_go_9(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 114), bend_type_of_n_10(r), Bad{})

def bend_type_of_n_8(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_9(c, r)

def bend_type_of_go_7(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 101), bend_type_of_n_8(r), Bad{})

def bend_type_of_n_6(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_7(c, r)

def bend_type_of_n_16(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "olNameKind"), T_ToolNameKind{}, Bool.pick(Ty, String.eq(s, "olStatus"), T_ToolStatus{}, Bad{}))

def bend_type_of_go_15(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 111), Bool.pick(Ty, U32.is_eq(c, 105), Bool.pick(Ty, String.eq(r, "tleKind"), T_TitleKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 111), bend_type_of_n_16(r), Bad{}))

def bend_type_of_n_14(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_15(c, r)

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 79), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "agValidity"), T_BagValidity{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 71), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "allKind"), T_CallKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 71), Bool.pick(Ty, String.eq(r, "uardVerdict"), T_GuardVerdict{}, Bad{}), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_eq(c, 79), Bool.pick(Ty, String.eq(r, "ptionAvail"), T_OptionAvail{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 80), bend_type_of_n_6(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 85), Bool.pick(Ty, U32.is_eq(c, 84), bend_type_of_n_14(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 85), Bool.pick(Ty, String.eq(r, "pdateKind"), T_UpdateKind{}, Bad{}), Bad{}))))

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

def same_T_BagValidity(-ops: Ops, loose: Bool, -x: K.BagValidity, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BagValidity{}, y}: {x == y : K.BagValidity}
    case _: bad_prop(loose)

def same_T_CallKind(-ops: Ops, loose: Bool, -x: K.CallKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallKind{}, y}: {x == y : K.CallKind}
    case _: bad_prop(loose)

def same_T_GuardVerdict(-ops: Ops, loose: Bool, -x: K.GuardVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_GuardVerdict{}, y}: {x == y : K.GuardVerdict}
    case _: bad_prop(loose)

def same_T_OptionAvail(-ops: Ops, loose: Bool, -x: K.OptionAvail, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OptionAvail{}, y}: {x == y : K.OptionAvail}
    case _: bad_prop(loose)

def same_T_PermDecision(-ops: Ops, loose: Bool, -x: K.PermDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermDecision{}, y}: {x == y : K.PermDecision}
    case _: bad_prop(loose)

def same_T_PermLane(-ops: Ops, loose: Bool, -x: K.PermLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermLane{}, y}: {x == y : K.PermLane}
    case _: bad_prop(loose)

def same_T_PermOutcome(-ops: Ops, loose: Bool, -x: K.PermOutcome, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermOutcome{}, y}: {x == y : K.PermOutcome}
    case _: bad_prop(loose)

def same_T_TitleKind(-ops: Ops, loose: Bool, -x: K.TitleKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TitleKind{}, y}: {x == y : K.TitleKind}
    case _: bad_prop(loose)

def same_T_ToolNameKind(-ops: Ops, loose: Bool, -x: K.ToolNameKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolNameKind{}, y}: {x == y : K.ToolNameKind}
    case _: bad_prop(loose)

def same_T_ToolStatus(-ops: Ops, loose: Bool, -x: K.ToolStatus, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolStatus{}, y}: {x == y : K.ToolStatus}
    case _: bad_prop(loose)

def same_T_UpdateKind(-ops: Ops, loose: Bool, -x: K.UpdateKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_UpdateKind{}, y}: {x == y : K.UpdateKind}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_BagValidity{}, x}: same_T_BagValidity(ops, loose, x, v)
    case Val{T_CallKind{}, x}: same_T_CallKind(ops, loose, x, v)
    case Val{T_GuardVerdict{}, x}: same_T_GuardVerdict(ops, loose, x, v)
    case Val{T_OptionAvail{}, x}: same_T_OptionAvail(ops, loose, x, v)
    case Val{T_PermDecision{}, x}: same_T_PermDecision(ops, loose, x, v)
    case Val{T_PermLane{}, x}: same_T_PermLane(ops, loose, x, v)
    case Val{T_PermOutcome{}, x}: same_T_PermOutcome(ops, loose, x, v)
    case Val{T_TitleKind{}, x}: same_T_TitleKind(ops, loose, x, v)
    case Val{T_ToolNameKind{}, x}: same_T_ToolNameKind(ops, loose, x, v)
    case Val{T_ToolStatus{}, x}: same_T_ToolStatus(ops, loose, x, v)
    case Val{T_UpdateKind{}, x}: same_T_UpdateKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BagValidity(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BagValidity{}, x}: same_T_BagValidity(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CallKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallKind{}, x}: same_T_CallKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_GuardVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_GuardVerdict{}, x}: same_T_GuardVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_OptionAvail(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OptionAvail{}, x}: same_T_OptionAvail(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_PermDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermDecision{}, x}: same_T_PermDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_PermLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermLane{}, x}: same_T_PermLane(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_PermOutcome(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermOutcome{}, x}: same_T_PermOutcome(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_TitleKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TitleKind{}, x}: same_T_TitleKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ToolNameKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolNameKind{}, x}: same_T_ToolNameKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ToolStatus(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolStatus{}, x}: same_T_ToolStatus(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_UpdateKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_UpdateKind{}, x}: same_T_UpdateKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_BagValidity{}: same_at_T_BagValidity(ops, loose, u, v)
    case T_CallKind{}: same_at_T_CallKind(ops, loose, u, v)
    case T_GuardVerdict{}: same_at_T_GuardVerdict(ops, loose, u, v)
    case T_OptionAvail{}: same_at_T_OptionAvail(ops, loose, u, v)
    case T_PermDecision{}: same_at_T_PermDecision(ops, loose, u, v)
    case T_PermLane{}: same_at_T_PermLane(ops, loose, u, v)
    case T_PermOutcome{}: same_at_T_PermOutcome(ops, loose, u, v)
    case T_TitleKind{}: same_at_T_TitleKind(ops, loose, u, v)
    case T_ToolNameKind{}: same_at_T_ToolNameKind(ops, loose, u, v)
    case T_ToolStatus{}: same_at_T_ToolStatus(ops, loose, u, v)
    case T_UpdateKind{}: same_at_T_UpdateKind(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_BagValidity(-ops: Ops, loose: Bool, -x: K.BagValidity, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BagValidity{}, y}: {x != y : K.BagValidity}
    case _: bad_prop(loose)

def diff_T_CallKind(-ops: Ops, loose: Bool, -x: K.CallKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CallKind{}, y}: {x != y : K.CallKind}
    case _: bad_prop(loose)

def diff_T_GuardVerdict(-ops: Ops, loose: Bool, -x: K.GuardVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_GuardVerdict{}, y}: {x != y : K.GuardVerdict}
    case _: bad_prop(loose)

def diff_T_OptionAvail(-ops: Ops, loose: Bool, -x: K.OptionAvail, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_OptionAvail{}, y}: {x != y : K.OptionAvail}
    case _: bad_prop(loose)

def diff_T_PermDecision(-ops: Ops, loose: Bool, -x: K.PermDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermDecision{}, y}: {x != y : K.PermDecision}
    case _: bad_prop(loose)

def diff_T_PermLane(-ops: Ops, loose: Bool, -x: K.PermLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermLane{}, y}: {x != y : K.PermLane}
    case _: bad_prop(loose)

def diff_T_PermOutcome(-ops: Ops, loose: Bool, -x: K.PermOutcome, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_PermOutcome{}, y}: {x != y : K.PermOutcome}
    case _: bad_prop(loose)

def diff_T_TitleKind(-ops: Ops, loose: Bool, -x: K.TitleKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TitleKind{}, y}: {x != y : K.TitleKind}
    case _: bad_prop(loose)

def diff_T_ToolNameKind(-ops: Ops, loose: Bool, -x: K.ToolNameKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolNameKind{}, y}: {x != y : K.ToolNameKind}
    case _: bad_prop(loose)

def diff_T_ToolStatus(-ops: Ops, loose: Bool, -x: K.ToolStatus, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ToolStatus{}, y}: {x != y : K.ToolStatus}
    case _: bad_prop(loose)

def diff_T_UpdateKind(-ops: Ops, loose: Bool, -x: K.UpdateKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_UpdateKind{}, y}: {x != y : K.UpdateKind}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_BagValidity{}, x}: diff_T_BagValidity(ops, loose, x, v)
    case Val{T_CallKind{}, x}: diff_T_CallKind(ops, loose, x, v)
    case Val{T_GuardVerdict{}, x}: diff_T_GuardVerdict(ops, loose, x, v)
    case Val{T_OptionAvail{}, x}: diff_T_OptionAvail(ops, loose, x, v)
    case Val{T_PermDecision{}, x}: diff_T_PermDecision(ops, loose, x, v)
    case Val{T_PermLane{}, x}: diff_T_PermLane(ops, loose, x, v)
    case Val{T_PermOutcome{}, x}: diff_T_PermOutcome(ops, loose, x, v)
    case Val{T_TitleKind{}, x}: diff_T_TitleKind(ops, loose, x, v)
    case Val{T_ToolNameKind{}, x}: diff_T_ToolNameKind(ops, loose, x, v)
    case Val{T_ToolStatus{}, x}: diff_T_ToolStatus(ops, loose, x, v)
    case Val{T_UpdateKind{}, x}: diff_T_UpdateKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BagValidity(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BagValidity{}, x}: diff_T_BagValidity(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CallKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CallKind{}, x}: diff_T_CallKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_GuardVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_GuardVerdict{}, x}: diff_T_GuardVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_OptionAvail(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_OptionAvail{}, x}: diff_T_OptionAvail(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_PermDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermDecision{}, x}: diff_T_PermDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_PermLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermLane{}, x}: diff_T_PermLane(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_PermOutcome(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_PermOutcome{}, x}: diff_T_PermOutcome(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_TitleKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TitleKind{}, x}: diff_T_TitleKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ToolNameKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolNameKind{}, x}: diff_T_ToolNameKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ToolStatus(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ToolStatus{}, x}: diff_T_ToolStatus(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_UpdateKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_UpdateKind{}, x}: diff_T_UpdateKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_BagValidity{}: diff_at_T_BagValidity(ops, loose, u, v)
    case T_CallKind{}: diff_at_T_CallKind(ops, loose, u, v)
    case T_GuardVerdict{}: diff_at_T_GuardVerdict(ops, loose, u, v)
    case T_OptionAvail{}: diff_at_T_OptionAvail(ops, loose, u, v)
    case T_PermDecision{}: diff_at_T_PermDecision(ops, loose, u, v)
    case T_PermLane{}: diff_at_T_PermLane(ops, loose, u, v)
    case T_PermOutcome{}: diff_at_T_PermOutcome(ops, loose, u, v)
    case T_TitleKind{}: diff_at_T_TitleKind(ops, loose, u, v)
    case T_ToolNameKind{}: diff_at_T_ToolNameKind(ops, loose, u, v)
    case T_ToolStatus{}: diff_at_T_ToolStatus(ops, loose, u, v)
    case T_UpdateKind{}: diff_at_T_UpdateKind(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_BagAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagAbsent{}}
    case _: bad(ops)

def c_BagValidHost(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagValidHost{}}
    case _: bad(ops)

def c_BagInvalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagInvalid{}}
    case _: bad(ops)

def c_KindExecute(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallKind{}, K.KindExecute{}}
    case _: bad(ops)

def c_KindOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallKind{}, K.KindOther{}}
    case _: bad(ops)

def c_GuardAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardAllow{}}
    case _: bad(ops)

def c_GuardIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardIgnore{}}
    case _: bad(ops)

def c_GuardRefuseCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardRefuseCancel{}}
    case _: bad(ops)

def c_GuardRefuseCancelAndAbort(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardRefuseCancelAndAbort{}}
    case _: bad(ops)

def c_MkOptionAvail(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_OptionAvail{}, K.MkOptionAvail{a0, a1, a2, a3}}
    case _: bad(ops)

def c_MkPermDecision(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{T_PermOutcome{}, a1}, Nil{}}}: Val{T_PermDecision{}, K.MkPermDecision{a0, a1}}
    case _: bad(ops)

def c_PermProvider(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermLane{}, K.PermProvider{}}
    case _: bad(ops)

def c_PermSubscription(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermLane{}, K.PermSubscription{}}
    case _: bad(ops)

def c_PickAllowOnce(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickAllowOnce{}}
    case _: bad(ops)

def c_PickAllowAlways(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickAllowAlways{}}
    case _: bad(ops)

def c_PickRejectOnce(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickRejectOnce{}}
    case _: bad(ops)

def c_PickRejectAlways(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickRejectAlways{}}
    case _: bad(ops)

def c_PickCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickCancel{}}
    case _: bad(ops)

def c_TitleNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleNone{}}
    case _: bad(ops)

def c_TitleBridgeCanonical(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleBridgeCanonical{}}
    case _: bad(ops)

def c_TitleCallMcpTool(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleCallMcpTool{}}
    case _: bad(ops)

def c_TitleMcpBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleMcpBridge{}}
    case _: bad(ops)

def c_TitleMcpOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleMcpOther{}}
    case _: bad(ops)

def c_TitleOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleOther{}}
    case _: bad(ops)

def c_NameNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameNone{}}
    case _: bad(ops)

def c_NameBridgeCanonical(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameBridgeCanonical{}}
    case _: bad(ops)

def c_NameCallMcpTool(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameCallMcpTool{}}
    case _: bad(ops)

def c_NameHarmlessBuiltin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameHarmlessBuiltin{}}
    case _: bad(ops)

def c_NameOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameOther{}}
    case _: bad(ops)

def c_StatPending(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatPending{}}
    case _: bad(ops)

def c_StatActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatActive{}}
    case _: bad(ops)

def c_StatTerminal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatTerminal{}}
    case _: bad(ops)

def c_UpdToolCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_UpdateKind{}, K.UpdToolCall{}}
    case _: bad(ops)

def c_UpdToolCallUpdate(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_UpdateKind{}, K.UpdToolCallUpdate{}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_BagAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagAbsent{}}
    case _: bad(ops)

def bc_K_BagValidHost(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagValidHost{}}
    case _: bad(ops)

def bc_K_BagInvalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BagValidity{}, K.BagInvalid{}}
    case _: bad(ops)

def bc_K_KindExecute(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallKind{}, K.KindExecute{}}
    case _: bad(ops)

def bc_K_KindOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CallKind{}, K.KindOther{}}
    case _: bad(ops)

def bc_K_GuardAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardAllow{}}
    case _: bad(ops)

def bc_K_GuardIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardIgnore{}}
    case _: bad(ops)

def bc_K_GuardRefuseCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardRefuseCancel{}}
    case _: bad(ops)

def bc_K_GuardRefuseCancelAndAbort(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_GuardVerdict{}, K.GuardRefuseCancelAndAbort{}}
    case _: bad(ops)

def bc_K_MkOptionAvail(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_OptionAvail{}, K.MkOptionAvail{a0, a1, a2, a3}}
    case _: bad(ops)

def bc_K_MkPermDecision(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{Boo{}, a0}, Con{Val{T_PermOutcome{}, a1}, Nil{}}}: Val{T_PermDecision{}, K.MkPermDecision{a0, a1}}
    case _: bad(ops)

def bc_K_PermProvider(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermLane{}, K.PermProvider{}}
    case _: bad(ops)

def bc_K_PermSubscription(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermLane{}, K.PermSubscription{}}
    case _: bad(ops)

def bc_K_PickAllowOnce(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickAllowOnce{}}
    case _: bad(ops)

def bc_K_PickAllowAlways(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickAllowAlways{}}
    case _: bad(ops)

def bc_K_PickRejectOnce(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickRejectOnce{}}
    case _: bad(ops)

def bc_K_PickRejectAlways(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickRejectAlways{}}
    case _: bad(ops)

def bc_K_PickCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_PermOutcome{}, K.PickCancel{}}
    case _: bad(ops)

def bc_K_TitleNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleNone{}}
    case _: bad(ops)

def bc_K_TitleBridgeCanonical(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleBridgeCanonical{}}
    case _: bad(ops)

def bc_K_TitleCallMcpTool(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleCallMcpTool{}}
    case _: bad(ops)

def bc_K_TitleMcpBridge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleMcpBridge{}}
    case _: bad(ops)

def bc_K_TitleMcpOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleMcpOther{}}
    case _: bad(ops)

def bc_K_TitleOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TitleKind{}, K.TitleOther{}}
    case _: bad(ops)

def bc_K_NameNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameNone{}}
    case _: bad(ops)

def bc_K_NameBridgeCanonical(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameBridgeCanonical{}}
    case _: bad(ops)

def bc_K_NameCallMcpTool(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameCallMcpTool{}}
    case _: bad(ops)

def bc_K_NameHarmlessBuiltin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameHarmlessBuiltin{}}
    case _: bad(ops)

def bc_K_NameOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolNameKind{}, K.NameOther{}}
    case _: bad(ops)

def bc_K_StatPending(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatPending{}}
    case _: bad(ops)

def bc_K_StatActive(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatActive{}}
    case _: bad(ops)

def bc_K_StatTerminal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ToolStatus{}, K.StatTerminal{}}
    case _: bad(ops)

def bc_K_UpdToolCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_UpdateKind{}, K.UpdToolCall{}}
    case _: bad(ops)

def bc_K_UpdToolCallUpdate(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_UpdateKind{}, K.UpdToolCallUpdate{}}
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

def fn_decide_permission_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{T_PermLane{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Boo{}, a4}, Con{Val{T_ToolNameKind{}, a5}, Con{Val{T_TitleKind{}, a6}, Con{Val{T_CallKind{}, a7}, Con{Val{T_BagValidity{}, a8}, Con{Val{T_BagValidity{}, a9}, Con{Val{Boo{}, a10}, Con{Val{Boo{}, a11}, Con{Val{T_OptionAvail{}, a12}, Nil{}}}}}}}}}}}}}}: Val{T_PermDecision{}, fn(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)}
    case _ _: bad(ops)

def fn_decide_permission(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_permission_g(ops, gg, xs)

def fn_decision_allowed_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{T_PermDecision{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_decision_allowed(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decision_allowed_g(ops, gg, xs)

def fn_guard_tool_update_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{T_PermLane{}, a0}, Con{Val{T_UpdateKind{}, a1}, Con{Val{T_ToolStatus{}, a2}, Con{Val{T_ToolNameKind{}, a3}, Con{Val{T_TitleKind{}, a4}, Con{Val{T_CallKind{}, a5}, Con{Val{T_BagValidity{}, a6}, Con{Val{T_BagValidity{}, a7}, Con{Val{Boo{}, a8}, Con{Val{Boo{}, a9}, Con{Val{Boo{}, a10}, Nil{}}}}}}}}}}}}: Val{T_GuardVerdict{}, fn(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)}
    case _ _: bad(ops)

def fn_guard_tool_update(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_guard_tool_update_g(ops, gg, xs)

def fn_pick_allow_outcome_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{T_OptionAvail{}, a0}, Nil{}}: Val{T_PermOutcome{}, fn(a0)}
    case _ _: bad(ops)

def fn_pick_allow_outcome(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_pick_allow_outcome_g(ops, gg, xs)

def fn_pick_reject_outcome_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{T_OptionAvail{}, a0}, Nil{}}: Val{T_PermOutcome{}, fn(a0)}
    case _ _: bad(ops)

def fn_pick_reject_outcome(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_pick_reject_outcome_g(ops, gg, xs)

def fn_resolve_bridge_target_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn} Con{Val{T_ToolNameKind{}, a0}, Con{Val{T_TitleKind{}, a1}, Con{Val{T_CallKind{}, a2}, Con{Val{T_BagValidity{}, a3}, Con{Val{T_BagValidity{}, a4}, Con{Val{Boo{}, a5}, Con{Val{Boo{}, a6}, Nil{}}}}}}}}: Val{Boo{}, fn(a0, a1, a2, a3, a4, a5, a6)}
    case _ _: bad(ops)

def fn_resolve_bridge_target(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_resolve_bridge_target_g(ops, gg, xs)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), c_BagAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalid"), c_BagInvalid(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alidHost"), c_BagValidHost(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_4(ops, xs, r), bad(ops))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "efuseCancel"), c_GuardRefuseCancel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "efuseCancelAndAbort"), c_GuardRefuseCancelAndAbort(ops, xs), bad(ops)))

def name_val_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "llow"), c_GuardAllow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), c_GuardIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_18(ops, xs, r), bad(ops))))

def name_val_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_17(ops, xs, c, r)

def name_val_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_16(ops, xs, r), bad(ops))

def name_val_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_15(ops, xs, c, r)

def name_val_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_14(ops, xs, r), bad(ops))

def name_val_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_13(ops, xs, c, r)

def name_val_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_12(ops, xs, r), bad(ops))

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_11(ops, xs, c, r)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_10(ops, xs, r), bad(ops))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indExecute"), c_KindExecute(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indOther"), c_KindOther(ops, xs), bad(ops)))

def name_val_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kOptionAvail"), c_MkOptionAvail(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kPermDecision"), c_MkPermDecision(ops, xs), bad(ops)))

def name_val_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridgeCanonical"), c_NameBridgeCanonical(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allMcpTool"), c_NameCallMcpTool(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "armlessBuiltin"), c_NameHarmlessBuiltin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_NameNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), c_NameOther(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_28(ops, xs, c, r)

def name_val_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_27(ops, xs, r), bad(ops))

def name_val_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_26(ops, xs, c, r)

def name_val_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_25(ops, xs, r), bad(ops))

def name_val_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_24(ops, xs, c, r)

def name_val_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_23(ops, xs, r), bad(ops))

def name_val_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_22(ops, xs, c, r)

def name_val_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rmProvider"), c_PermProvider(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rmSubscription"), c_PermSubscription(ops, xs), bad(ops)))

def name_val_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llowOnce"), c_PickAllowOnce(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llowAlways"), c_PickAllowAlways(ops, xs), bad(ops)))

def name_val_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectOnce"), c_PickRejectOnce(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectAlways"), c_PickRejectAlways(ops, xs), bad(ops)))

def name_val_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_38(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ancel"), c_PickCancel(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_39(ops, xs, r), bad(ops))))

def name_val_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_37(ops, xs, c, r)

def name_val_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), name_val_t_n_36(ops, xs, r), bad(ops))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_35(ops, xs, c, r)

def name_val_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_34(ops, xs, r), bad(ops))

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_33(ops, xs, c, r)

def name_val_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_31(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_32(ops, xs, r), bad(ops)))

def name_val_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_30(ops, xs, c, r)

def name_val_t_go_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ctive"), c_StatActive(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ending"), c_StatPending(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "erminal"), c_StatTerminal(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_47(ops, xs, c, r)

def name_val_t_go_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_46(ops, xs, r), bad(ops))

def name_val_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_45(ops, xs, c, r)

def name_val_t_go_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_44(ops, xs, r), bad(ops))

def name_val_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_43(ops, xs, c, r)

def name_val_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_42(ops, xs, r), bad(ops))

def name_val_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_41(ops, xs, c, r)

def name_val_t_n_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpBridge"), c_TitleMcpBridge(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpOther"), c_TitleMcpOther(ops, xs), bad(ops)))

def name_val_t_go_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridgeCanonical"), c_TitleBridgeCanonical(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allMcpTool"), c_TitleCallMcpTool(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_58(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), c_TitleNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), c_TitleOther(ops, xs), bad(ops)), bad(ops)))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_54(ops, xs, r), bad(ops))

def name_val_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_53(ops, xs, c, r)

def name_val_t_go_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_52(ops, xs, r), bad(ops))

def name_val_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_51(ops, xs, c, r)

def name_val_t_go_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_50(ops, xs, r), bad(ops))

def name_val_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_49(ops, xs, c, r)

def name_val_t_n_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "pdToolCall"), c_UpdToolCall(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "pdToolCallUpdate"), c_UpdToolCallUpdate(ops, xs), bad(ops)))

def name_val_t_n_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ecide_permission"), fn_decide_permission(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ecision_allowed"), fn_decision_allowed(ops, xs), bad(ops)))

def name_val_t_n_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eb"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tb"), p_ltb(ops, xs), bad(ops)))

def name_val_t_n_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ick_allow_outcome"), fn_pick_allow_outcome(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ick_reject_outcome"), fn_pick_reject_outcome(ops, xs), bad(ops)))

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 100), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), name_val_t_n_8(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), name_val_t_n_19(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_20(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), name_val_t_n_21(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), name_val_t_n_29(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), name_val_t_n_40(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), name_val_t_n_48(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), name_val_t_n_59(ops, xs, r), bad(ops)))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_60(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_false(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "uard_tool_update"), fn_guard_tool_update(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_61(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_62(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_63(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esolve_bridge_target"), fn_resolve_bridge_target(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_true(ops, xs), bad(ops)), bad(ops)))))))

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

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), bc_K_BagAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalid"), bc_K_BagInvalid(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alidHost"), bc_K_BagValidHost(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_8(ops, xs, r), bad(ops))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "efuseCancel"), bc_K_GuardRefuseCancel(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "efuseCancelAndAbort"), bc_K_GuardRefuseCancelAndAbort(ops, xs), bad(ops)))

def bend_ctr_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "llow"), bc_K_GuardAllow(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), bc_K_GuardIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_22(ops, xs, r), bad(ops))))

def bend_ctr_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_21(ops, xs, c, r)

def bend_ctr_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_ctr_t_n_20(ops, xs, r), bad(ops))

def bend_ctr_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_19(ops, xs, c, r)

def bend_ctr_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_18(ops, xs, r), bad(ops))

def bend_ctr_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_17(ops, xs, c, r)

def bend_ctr_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_16(ops, xs, r), bad(ops))

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_15(ops, xs, c, r)

def bend_ctr_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), bend_ctr_t_n_14(ops, xs, r), bad(ops))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indExecute"), bc_K_KindExecute(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "indOther"), bc_K_KindOther(ops, xs), bad(ops)))

def bend_ctr_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kOptionAvail"), bc_K_MkOptionAvail(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "kPermDecision"), bc_K_MkPermDecision(ops, xs), bad(ops)))

def bend_ctr_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridgeCanonical"), bc_K_NameBridgeCanonical(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allMcpTool"), bc_K_NameCallMcpTool(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "armlessBuiltin"), bc_K_NameHarmlessBuiltin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_NameNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), bc_K_NameOther(ops, xs), bad(ops)), bad(ops)))))

def bend_ctr_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_32(ops, xs, c, r)

def bend_ctr_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_31(ops, xs, r), bad(ops))

def bend_ctr_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_30(ops, xs, c, r)

def bend_ctr_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_ctr_t_n_29(ops, xs, r), bad(ops))

def bend_ctr_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_28(ops, xs, c, r)

def bend_ctr_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_27(ops, xs, r), bad(ops))

def bend_ctr_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_26(ops, xs, c, r)

def bend_ctr_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rmProvider"), bc_K_PermProvider(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "rmSubscription"), bc_K_PermSubscription(ops, xs), bad(ops)))

def bend_ctr_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llowOnce"), bc_K_PickAllowOnce(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "llowAlways"), bc_K_PickAllowAlways(ops, xs), bad(ops)))

def bend_ctr_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectOnce"), bc_K_PickRejectOnce(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ejectAlways"), bc_K_PickRejectAlways(ops, xs), bad(ops)))

def bend_ctr_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_42(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ancel"), bc_K_PickCancel(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_43(ops, xs, r), bad(ops))))

def bend_ctr_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_41(ops, xs, c, r)

def bend_ctr_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), bend_ctr_t_n_40(ops, xs, r), bad(ops))

def bend_ctr_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_39(ops, xs, c, r)

def bend_ctr_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_ctr_t_n_38(ops, xs, r), bad(ops))

def bend_ctr_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_37(ops, xs, c, r)

def bend_ctr_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_35(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_36(ops, xs, r), bad(ops)))

def bend_ctr_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_34(ops, xs, c, r)

def bend_ctr_t_go_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ctive"), bc_K_StatActive(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ending"), bc_K_StatPending(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "erminal"), bc_K_StatTerminal(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_51(ops, xs, c, r)

def bend_ctr_t_go_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_50(ops, xs, r), bad(ops))

def bend_ctr_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_49(ops, xs, c, r)

def bend_ctr_t_go_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_48(ops, xs, r), bad(ops))

def bend_ctr_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_47(ops, xs, c, r)

def bend_ctr_t_go_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_46(ops, xs, r), bad(ops))

def bend_ctr_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_45(ops, xs, c, r)

def bend_ctr_t_n_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpBridge"), bc_K_TitleMcpBridge(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpOther"), bc_K_TitleMcpOther(ops, xs), bad(ops)))

def bend_ctr_t_go_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ridgeCanonical"), bc_K_TitleBridgeCanonical(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allMcpTool"), bc_K_TitleCallMcpTool(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_62(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "one"), bc_K_TitleNone(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), bc_K_TitleOther(ops, xs), bad(ops)), bad(ops)))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_58(ops, xs, r), bad(ops))

def bend_ctr_t_n_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_57(ops, xs, c, r)

def bend_ctr_t_go_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_56(ops, xs, r), bad(ops))

def bend_ctr_t_n_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_55(ops, xs, c, r)

def bend_ctr_t_go_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_54(ops, xs, r), bad(ops))

def bend_ctr_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_53(ops, xs, c, r)

def bend_ctr_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "pdToolCall"), bc_K_UpdToolCall(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "pdToolCallUpdate"), bc_K_UpdToolCallUpdate(ops, xs), bad(ops)))

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), bend_ctr_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_ctr_t_n_23(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_24(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_ctr_t_n_25(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), bend_ctr_t_n_33(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), bend_ctr_t_n_44(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), bend_ctr_t_n_52(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), bend_ctr_t_n_63(ops, xs, r), bad(ops))))))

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
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ick_allow_outcome"), fn_pick_allow_outcome(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ick_reject_outcome"), fn_pick_reject_outcome(ops, xs), bad(ops)))

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ecide_permission"), fn_decide_permission(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "uard_tool_update"), fn_guard_tool_update(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esolve_bridge_target"), fn_resolve_bridge_target(ops, xs), bad(ops)), bad(ops))))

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

def bend_call_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_geb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_gtb(ops, xs), bad(ops)))

def bend_call_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_ltb(ops, xs), bad(ops)))

def bend_call_t_go_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "q"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_call_t_n_31(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_32(ops, xs, r), bad(ops))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_27(ops, xs, r), bad(ops))

def bend_call_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_26(ops, xs, c, r)

def bend_call_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "x"), p_max(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n"), p_min(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "l"), opfn_o_mul(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_34(ops, xs, c, r)

def bend_call_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dd"), opfn_o_add(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_25(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), opfn_o_sub(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_24(ops, xs, c, r)

def bend_call_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_23(ops, xs, r), bad(ops))

def bend_call_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_22(ops, xs, c, r)

def bend_call_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_21(ops, xs, r), bad(ops))

def bend_call_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_20(ops, xs, c, r)

def bend_call_t_go_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_19(ops, xs, r), bad(ops))

def bend_call_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_18(ops, xs, c, r)

def bend_call_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 100), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_17(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ecision_allowed"), fn_decision_allowed(ops, xs), bad(ops)), bad(ops))))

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
def fold_T_BagValidity_go(-R: Type, -a_0: ctor_alg(real_ops(), "BagValidity", R, []), -a_1: ctor_alg(real_ops(), "BagValidity", R, []), -a_2: ctor_alg(real_ops(), "BagValidity", R, []), x: K.BagValidity) -> Boxed<R>:
  match x:
    case K.BagAbsent{}: Boxed{a_0}
    case K.BagValidHost{}: Boxed{a_1}
    case K.BagInvalid{}: Boxed{a_2}

def fold_T_BagValidity(-R: Type, algs: data_algs(real_ops(), "BagValidity", R, [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}]), x: K.BagValidity) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_BagValidity_go(R, a_0, a_1, a_2, x)

def in_T_BagValidity() -> data_algs(real_ops(), "BagValidity", K.BagValidity, [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}]):
  AlgCons{K.BagAbsent{}, AlgCons{K.BagValidHost{}, AlgCons{K.BagInvalid{}, AlgNil{}}}}

law in_fold_T_BagValidity:
  for x: K.BagValidity
  {fold_T_BagValidity_go(K.BagValidity, (K.BagAbsent{}), (K.BagValidHost{}), (K.BagInvalid{}), x) == Boxed{x} : Boxed<K.BagValidity>}
def in_fold_T_BagValidity(x):
  match x:
    case K.BagAbsent{}: {==}
    case K.BagValidHost{}: {==}
    case K.BagInvalid{}: {==}

law iso_T_BagValidity_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BagValidity", R, [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}])
  ctors_step(real_ops(), "BagValidity", T_BagValidity{}, R, fold_T_BagValidity(R, algs), [CtorDecl{"BagAbsent", [], "BagValidity"}, CtorDecl{"BagValidHost", [], "BagValidity"}, CtorDecl{"BagInvalid", [], "BagValidity"}], algs, in_T_BagValidity())
def iso_T_BagValidity_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_BagValidity:
  data_iso(real_ops(), spec_datas(), ty_name(T_BagValidity{}), T_BagValidity{}, fold_T_BagValidity, in_T_BagValidity())
def data_iso_T_BagValidity():
  Tuple{iso_T_BagValidity_step, in_fold_T_BagValidity}

def fold_T_CallKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "CallKind", R, []), -a_1: ctor_alg(real_ops(), "CallKind", R, []), x: K.CallKind) -> Boxed<R>:
  match x:
    case K.KindExecute{}: Boxed{a_0}
    case K.KindOther{}: Boxed{a_1}

def fold_T_CallKind(-R: Type, algs: data_algs(real_ops(), "CallKind", R, [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}]), x: K.CallKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_CallKind_go(R, a_0, a_1, x)

def in_T_CallKind() -> data_algs(real_ops(), "CallKind", K.CallKind, [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}]):
  AlgCons{K.KindExecute{}, AlgCons{K.KindOther{}, AlgNil{}}}

law in_fold_T_CallKind:
  for x: K.CallKind
  {fold_T_CallKind_go(K.CallKind, (K.KindExecute{}), (K.KindOther{}), x) == Boxed{x} : Boxed<K.CallKind>}
def in_fold_T_CallKind(x):
  match x:
    case K.KindExecute{}: {==}
    case K.KindOther{}: {==}

law iso_T_CallKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CallKind", R, [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}])
  ctors_step(real_ops(), "CallKind", T_CallKind{}, R, fold_T_CallKind(R, algs), [CtorDecl{"KindExecute", [], "CallKind"}, CtorDecl{"KindOther", [], "CallKind"}], algs, in_T_CallKind())
def iso_T_CallKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_CallKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_CallKind{}), T_CallKind{}, fold_T_CallKind, in_T_CallKind())
def data_iso_T_CallKind():
  Tuple{iso_T_CallKind_step, in_fold_T_CallKind}

def fold_T_GuardVerdict_go(-R: Type, -a_0: ctor_alg(real_ops(), "GuardVerdict", R, []), -a_1: ctor_alg(real_ops(), "GuardVerdict", R, []), -a_2: ctor_alg(real_ops(), "GuardVerdict", R, []), -a_3: ctor_alg(real_ops(), "GuardVerdict", R, []), x: K.GuardVerdict) -> Boxed<R>:
  match x:
    case K.GuardAllow{}: Boxed{a_0}
    case K.GuardIgnore{}: Boxed{a_1}
    case K.GuardRefuseCancel{}: Boxed{a_2}
    case K.GuardRefuseCancelAndAbort{}: Boxed{a_3}

def fold_T_GuardVerdict(-R: Type, algs: data_algs(real_ops(), "GuardVerdict", R, [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}]), x: K.GuardVerdict) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_GuardVerdict_go(R, a_0, a_1, a_2, a_3, x)

def in_T_GuardVerdict() -> data_algs(real_ops(), "GuardVerdict", K.GuardVerdict, [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}]):
  AlgCons{K.GuardAllow{}, AlgCons{K.GuardIgnore{}, AlgCons{K.GuardRefuseCancel{}, AlgCons{K.GuardRefuseCancelAndAbort{}, AlgNil{}}}}}

law in_fold_T_GuardVerdict:
  for x: K.GuardVerdict
  {fold_T_GuardVerdict_go(K.GuardVerdict, (K.GuardAllow{}), (K.GuardIgnore{}), (K.GuardRefuseCancel{}), (K.GuardRefuseCancelAndAbort{}), x) == Boxed{x} : Boxed<K.GuardVerdict>}
def in_fold_T_GuardVerdict(x):
  match x:
    case K.GuardAllow{}: {==}
    case K.GuardIgnore{}: {==}
    case K.GuardRefuseCancel{}: {==}
    case K.GuardRefuseCancelAndAbort{}: {==}

law iso_T_GuardVerdict_step:
  for -R: Type
  for algs: data_algs(real_ops(), "GuardVerdict", R, [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}])
  ctors_step(real_ops(), "GuardVerdict", T_GuardVerdict{}, R, fold_T_GuardVerdict(R, algs), [CtorDecl{"GuardAllow", [], "GuardVerdict"}, CtorDecl{"GuardIgnore", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancel", [], "GuardVerdict"}, CtorDecl{"GuardRefuseCancelAndAbort", [], "GuardVerdict"}], algs, in_T_GuardVerdict())
def iso_T_GuardVerdict_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_GuardVerdict:
  data_iso(real_ops(), spec_datas(), ty_name(T_GuardVerdict{}), T_GuardVerdict{}, fold_T_GuardVerdict, in_T_GuardVerdict())
def data_iso_T_GuardVerdict():
  Tuple{iso_T_GuardVerdict_step, in_fold_T_GuardVerdict}

def fold_T_OptionAvail_go(-R: Type, -a_0: ctor_alg(real_ops(), "OptionAvail", R, ["Bool", "Bool", "Bool", "Bool"]), x: K.OptionAvail) -> Boxed<R>:
  match x:
    case K.MkOptionAvail{x0, x1, x2, x3}: Boxed{a_0(x0, x1, x2, x3)}

def fold_T_OptionAvail(-R: Type, algs: data_algs(real_ops(), "OptionAvail", R, [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}]), x: K.OptionAvail) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_OptionAvail_go(R, a_0, x)

def in_T_OptionAvail() -> data_algs(real_ops(), "OptionAvail", K.OptionAvail, [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}]):
  AlgCons{x0 => x1 => x2 => x3 => K.MkOptionAvail{x0, x1, x2, x3}, AlgNil{}}

law in_fold_T_OptionAvail:
  for x: K.OptionAvail
  {fold_T_OptionAvail_go(K.OptionAvail, (x0 => x1 => x2 => x3 => K.MkOptionAvail{x0, x1, x2, x3}), x) == Boxed{x} : Boxed<K.OptionAvail>}
def in_fold_T_OptionAvail(x):
  match x:
    case K.MkOptionAvail{x0, x1, x2, x3}: {==}

law iso_T_OptionAvail_step:
  for -R: Type
  for algs: data_algs(real_ops(), "OptionAvail", R, [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}])
  ctors_step(real_ops(), "OptionAvail", T_OptionAvail{}, R, fold_T_OptionAvail(R, algs), [CtorDecl{"MkOptionAvail", ["Bool", "Bool", "Bool", "Bool"], "OptionAvail"}], algs, in_T_OptionAvail())
def iso_T_OptionAvail_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => x2 => x3 => {==}, Unit{}}

law data_iso_T_OptionAvail:
  data_iso(real_ops(), spec_datas(), ty_name(T_OptionAvail{}), T_OptionAvail{}, fold_T_OptionAvail, in_T_OptionAvail())
def data_iso_T_OptionAvail():
  Tuple{iso_T_OptionAvail_step, in_fold_T_OptionAvail}

def fold_T_PermDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "PermDecision", R, ["Bool", "PermOutcome"]), x: K.PermDecision) -> Boxed<R>:
  match x:
    case K.MkPermDecision{x0, x1}: Boxed{a_0(x0, x1)}

def fold_T_PermDecision(-R: Type, algs: data_algs(real_ops(), "PermDecision", R, [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}]), x: K.PermDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgNil{}}: fold_T_PermDecision_go(R, a_0, x)

def in_T_PermDecision() -> data_algs(real_ops(), "PermDecision", K.PermDecision, [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}]):
  AlgCons{x0 => x1 => K.MkPermDecision{x0, x1}, AlgNil{}}

law in_fold_T_PermDecision:
  for x: K.PermDecision
  {fold_T_PermDecision_go(K.PermDecision, (x0 => x1 => K.MkPermDecision{x0, x1}), x) == Boxed{x} : Boxed<K.PermDecision>}
def in_fold_T_PermDecision(x):
  match x:
    case K.MkPermDecision{x0, x1}: {==}

law iso_T_PermDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "PermDecision", R, [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}])
  ctors_step(real_ops(), "PermDecision", T_PermDecision{}, R, fold_T_PermDecision(R, algs), [CtorDecl{"MkPermDecision", ["Bool", "PermOutcome"], "PermDecision"}], algs, in_T_PermDecision())
def iso_T_PermDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgNil{}}:
      Tuple{x0 => x1 => {==}, Unit{}}

law data_iso_T_PermDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_PermDecision{}), T_PermDecision{}, fold_T_PermDecision, in_T_PermDecision())
def data_iso_T_PermDecision():
  Tuple{iso_T_PermDecision_step, in_fold_T_PermDecision}

def fold_T_PermLane_go(-R: Type, -a_0: ctor_alg(real_ops(), "PermLane", R, []), -a_1: ctor_alg(real_ops(), "PermLane", R, []), x: K.PermLane) -> Boxed<R>:
  match x:
    case K.PermProvider{}: Boxed{a_0}
    case K.PermSubscription{}: Boxed{a_1}

def fold_T_PermLane(-R: Type, algs: data_algs(real_ops(), "PermLane", R, [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}]), x: K.PermLane) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_PermLane_go(R, a_0, a_1, x)

def in_T_PermLane() -> data_algs(real_ops(), "PermLane", K.PermLane, [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}]):
  AlgCons{K.PermProvider{}, AlgCons{K.PermSubscription{}, AlgNil{}}}

law in_fold_T_PermLane:
  for x: K.PermLane
  {fold_T_PermLane_go(K.PermLane, (K.PermProvider{}), (K.PermSubscription{}), x) == Boxed{x} : Boxed<K.PermLane>}
def in_fold_T_PermLane(x):
  match x:
    case K.PermProvider{}: {==}
    case K.PermSubscription{}: {==}

law iso_T_PermLane_step:
  for -R: Type
  for algs: data_algs(real_ops(), "PermLane", R, [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}])
  ctors_step(real_ops(), "PermLane", T_PermLane{}, R, fold_T_PermLane(R, algs), [CtorDecl{"PermProvider", [], "PermLane"}, CtorDecl{"PermSubscription", [], "PermLane"}], algs, in_T_PermLane())
def iso_T_PermLane_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_PermLane:
  data_iso(real_ops(), spec_datas(), ty_name(T_PermLane{}), T_PermLane{}, fold_T_PermLane, in_T_PermLane())
def data_iso_T_PermLane():
  Tuple{iso_T_PermLane_step, in_fold_T_PermLane}

def fold_T_PermOutcome_go(-R: Type, -a_0: ctor_alg(real_ops(), "PermOutcome", R, []), -a_1: ctor_alg(real_ops(), "PermOutcome", R, []), -a_2: ctor_alg(real_ops(), "PermOutcome", R, []), -a_3: ctor_alg(real_ops(), "PermOutcome", R, []), -a_4: ctor_alg(real_ops(), "PermOutcome", R, []), x: K.PermOutcome) -> Boxed<R>:
  match x:
    case K.PickAllowOnce{}: Boxed{a_0}
    case K.PickAllowAlways{}: Boxed{a_1}
    case K.PickRejectOnce{}: Boxed{a_2}
    case K.PickRejectAlways{}: Boxed{a_3}
    case K.PickCancel{}: Boxed{a_4}

def fold_T_PermOutcome(-R: Type, algs: data_algs(real_ops(), "PermOutcome", R, [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}]), x: K.PermOutcome) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}: fold_T_PermOutcome_go(R, a_0, a_1, a_2, a_3, a_4, x)

def in_T_PermOutcome() -> data_algs(real_ops(), "PermOutcome", K.PermOutcome, [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}]):
  AlgCons{K.PickAllowOnce{}, AlgCons{K.PickAllowAlways{}, AlgCons{K.PickRejectOnce{}, AlgCons{K.PickRejectAlways{}, AlgCons{K.PickCancel{}, AlgNil{}}}}}}

law in_fold_T_PermOutcome:
  for x: K.PermOutcome
  {fold_T_PermOutcome_go(K.PermOutcome, (K.PickAllowOnce{}), (K.PickAllowAlways{}), (K.PickRejectOnce{}), (K.PickRejectAlways{}), (K.PickCancel{}), x) == Boxed{x} : Boxed<K.PermOutcome>}
def in_fold_T_PermOutcome(x):
  match x:
    case K.PickAllowOnce{}: {==}
    case K.PickAllowAlways{}: {==}
    case K.PickRejectOnce{}: {==}
    case K.PickRejectAlways{}: {==}
    case K.PickCancel{}: {==}

law iso_T_PermOutcome_step:
  for -R: Type
  for algs: data_algs(real_ops(), "PermOutcome", R, [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}])
  ctors_step(real_ops(), "PermOutcome", T_PermOutcome{}, R, fold_T_PermOutcome(R, algs), [CtorDecl{"PickAllowOnce", [], "PermOutcome"}, CtorDecl{"PickAllowAlways", [], "PermOutcome"}, CtorDecl{"PickRejectOnce", [], "PermOutcome"}, CtorDecl{"PickRejectAlways", [], "PermOutcome"}, CtorDecl{"PickCancel", [], "PermOutcome"}], algs, in_T_PermOutcome())
def iso_T_PermOutcome_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}

law data_iso_T_PermOutcome:
  data_iso(real_ops(), spec_datas(), ty_name(T_PermOutcome{}), T_PermOutcome{}, fold_T_PermOutcome, in_T_PermOutcome())
def data_iso_T_PermOutcome():
  Tuple{iso_T_PermOutcome_step, in_fold_T_PermOutcome}

def fold_T_TitleKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "TitleKind", R, []), -a_1: ctor_alg(real_ops(), "TitleKind", R, []), -a_2: ctor_alg(real_ops(), "TitleKind", R, []), -a_3: ctor_alg(real_ops(), "TitleKind", R, []), -a_4: ctor_alg(real_ops(), "TitleKind", R, []), -a_5: ctor_alg(real_ops(), "TitleKind", R, []), x: K.TitleKind) -> Boxed<R>:
  match x:
    case K.TitleNone{}: Boxed{a_0}
    case K.TitleBridgeCanonical{}: Boxed{a_1}
    case K.TitleCallMcpTool{}: Boxed{a_2}
    case K.TitleMcpBridge{}: Boxed{a_3}
    case K.TitleMcpOther{}: Boxed{a_4}
    case K.TitleOther{}: Boxed{a_5}

def fold_T_TitleKind(-R: Type, algs: data_algs(real_ops(), "TitleKind", R, [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}]), x: K.TitleKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}: fold_T_TitleKind_go(R, a_0, a_1, a_2, a_3, a_4, a_5, x)

def in_T_TitleKind() -> data_algs(real_ops(), "TitleKind", K.TitleKind, [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}]):
  AlgCons{K.TitleNone{}, AlgCons{K.TitleBridgeCanonical{}, AlgCons{K.TitleCallMcpTool{}, AlgCons{K.TitleMcpBridge{}, AlgCons{K.TitleMcpOther{}, AlgCons{K.TitleOther{}, AlgNil{}}}}}}}

law in_fold_T_TitleKind:
  for x: K.TitleKind
  {fold_T_TitleKind_go(K.TitleKind, (K.TitleNone{}), (K.TitleBridgeCanonical{}), (K.TitleCallMcpTool{}), (K.TitleMcpBridge{}), (K.TitleMcpOther{}), (K.TitleOther{}), x) == Boxed{x} : Boxed<K.TitleKind>}
def in_fold_T_TitleKind(x):
  match x:
    case K.TitleNone{}: {==}
    case K.TitleBridgeCanonical{}: {==}
    case K.TitleCallMcpTool{}: {==}
    case K.TitleMcpBridge{}: {==}
    case K.TitleMcpOther{}: {==}
    case K.TitleOther{}: {==}

law iso_T_TitleKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "TitleKind", R, [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}])
  ctors_step(real_ops(), "TitleKind", T_TitleKind{}, R, fold_T_TitleKind(R, algs), [CtorDecl{"TitleNone", [], "TitleKind"}, CtorDecl{"TitleBridgeCanonical", [], "TitleKind"}, CtorDecl{"TitleCallMcpTool", [], "TitleKind"}, CtorDecl{"TitleMcpBridge", [], "TitleKind"}, CtorDecl{"TitleMcpOther", [], "TitleKind"}, CtorDecl{"TitleOther", [], "TitleKind"}], algs, in_T_TitleKind())
def iso_T_TitleKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgNil{}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}

law data_iso_T_TitleKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_TitleKind{}), T_TitleKind{}, fold_T_TitleKind, in_T_TitleKind())
def data_iso_T_TitleKind():
  Tuple{iso_T_TitleKind_step, in_fold_T_TitleKind}

def fold_T_ToolNameKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "ToolNameKind", R, []), -a_1: ctor_alg(real_ops(), "ToolNameKind", R, []), -a_2: ctor_alg(real_ops(), "ToolNameKind", R, []), -a_3: ctor_alg(real_ops(), "ToolNameKind", R, []), -a_4: ctor_alg(real_ops(), "ToolNameKind", R, []), x: K.ToolNameKind) -> Boxed<R>:
  match x:
    case K.NameNone{}: Boxed{a_0}
    case K.NameBridgeCanonical{}: Boxed{a_1}
    case K.NameCallMcpTool{}: Boxed{a_2}
    case K.NameHarmlessBuiltin{}: Boxed{a_3}
    case K.NameOther{}: Boxed{a_4}

def fold_T_ToolNameKind(-R: Type, algs: data_algs(real_ops(), "ToolNameKind", R, [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}]), x: K.ToolNameKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}: fold_T_ToolNameKind_go(R, a_0, a_1, a_2, a_3, a_4, x)

def in_T_ToolNameKind() -> data_algs(real_ops(), "ToolNameKind", K.ToolNameKind, [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}]):
  AlgCons{K.NameNone{}, AlgCons{K.NameBridgeCanonical{}, AlgCons{K.NameCallMcpTool{}, AlgCons{K.NameHarmlessBuiltin{}, AlgCons{K.NameOther{}, AlgNil{}}}}}}

law in_fold_T_ToolNameKind:
  for x: K.ToolNameKind
  {fold_T_ToolNameKind_go(K.ToolNameKind, (K.NameNone{}), (K.NameBridgeCanonical{}), (K.NameCallMcpTool{}), (K.NameHarmlessBuiltin{}), (K.NameOther{}), x) == Boxed{x} : Boxed<K.ToolNameKind>}
def in_fold_T_ToolNameKind(x):
  match x:
    case K.NameNone{}: {==}
    case K.NameBridgeCanonical{}: {==}
    case K.NameCallMcpTool{}: {==}
    case K.NameHarmlessBuiltin{}: {==}
    case K.NameOther{}: {==}

law iso_T_ToolNameKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ToolNameKind", R, [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}])
  ctors_step(real_ops(), "ToolNameKind", T_ToolNameKind{}, R, fold_T_ToolNameKind(R, algs), [CtorDecl{"NameNone", [], "ToolNameKind"}, CtorDecl{"NameBridgeCanonical", [], "ToolNameKind"}, CtorDecl{"NameCallMcpTool", [], "ToolNameKind"}, CtorDecl{"NameHarmlessBuiltin", [], "ToolNameKind"}, CtorDecl{"NameOther", [], "ToolNameKind"}], algs, in_T_ToolNameKind())
def iso_T_ToolNameKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}

law data_iso_T_ToolNameKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_ToolNameKind{}), T_ToolNameKind{}, fold_T_ToolNameKind, in_T_ToolNameKind())
def data_iso_T_ToolNameKind():
  Tuple{iso_T_ToolNameKind_step, in_fold_T_ToolNameKind}

def fold_T_ToolStatus_go(-R: Type, -a_0: ctor_alg(real_ops(), "ToolStatus", R, []), -a_1: ctor_alg(real_ops(), "ToolStatus", R, []), -a_2: ctor_alg(real_ops(), "ToolStatus", R, []), x: K.ToolStatus) -> Boxed<R>:
  match x:
    case K.StatPending{}: Boxed{a_0}
    case K.StatActive{}: Boxed{a_1}
    case K.StatTerminal{}: Boxed{a_2}

def fold_T_ToolStatus(-R: Type, algs: data_algs(real_ops(), "ToolStatus", R, [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}]), x: K.ToolStatus) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ToolStatus_go(R, a_0, a_1, a_2, x)

def in_T_ToolStatus() -> data_algs(real_ops(), "ToolStatus", K.ToolStatus, [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}]):
  AlgCons{K.StatPending{}, AlgCons{K.StatActive{}, AlgCons{K.StatTerminal{}, AlgNil{}}}}

law in_fold_T_ToolStatus:
  for x: K.ToolStatus
  {fold_T_ToolStatus_go(K.ToolStatus, (K.StatPending{}), (K.StatActive{}), (K.StatTerminal{}), x) == Boxed{x} : Boxed<K.ToolStatus>}
def in_fold_T_ToolStatus(x):
  match x:
    case K.StatPending{}: {==}
    case K.StatActive{}: {==}
    case K.StatTerminal{}: {==}

law iso_T_ToolStatus_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ToolStatus", R, [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}])
  ctors_step(real_ops(), "ToolStatus", T_ToolStatus{}, R, fold_T_ToolStatus(R, algs), [CtorDecl{"StatPending", [], "ToolStatus"}, CtorDecl{"StatActive", [], "ToolStatus"}, CtorDecl{"StatTerminal", [], "ToolStatus"}], algs, in_T_ToolStatus())
def iso_T_ToolStatus_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ToolStatus:
  data_iso(real_ops(), spec_datas(), ty_name(T_ToolStatus{}), T_ToolStatus{}, fold_T_ToolStatus, in_T_ToolStatus())
def data_iso_T_ToolStatus():
  Tuple{iso_T_ToolStatus_step, in_fold_T_ToolStatus}

def fold_T_UpdateKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "UpdateKind", R, []), -a_1: ctor_alg(real_ops(), "UpdateKind", R, []), x: K.UpdateKind) -> Boxed<R>:
  match x:
    case K.UpdToolCall{}: Boxed{a_0}
    case K.UpdToolCallUpdate{}: Boxed{a_1}

def fold_T_UpdateKind(-R: Type, algs: data_algs(real_ops(), "UpdateKind", R, [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}]), x: K.UpdateKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_UpdateKind_go(R, a_0, a_1, x)

def in_T_UpdateKind() -> data_algs(real_ops(), "UpdateKind", K.UpdateKind, [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}]):
  AlgCons{K.UpdToolCall{}, AlgCons{K.UpdToolCallUpdate{}, AlgNil{}}}

law in_fold_T_UpdateKind:
  for x: K.UpdateKind
  {fold_T_UpdateKind_go(K.UpdateKind, (K.UpdToolCall{}), (K.UpdToolCallUpdate{}), x) == Boxed{x} : Boxed<K.UpdateKind>}
def in_fold_T_UpdateKind(x):
  match x:
    case K.UpdToolCall{}: {==}
    case K.UpdToolCallUpdate{}: {==}

law iso_T_UpdateKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "UpdateKind", R, [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}])
  ctors_step(real_ops(), "UpdateKind", T_UpdateKind{}, R, fold_T_UpdateKind(R, algs), [CtorDecl{"UpdToolCall", [], "UpdateKind"}, CtorDecl{"UpdToolCallUpdate", [], "UpdateKind"}], algs, in_T_UpdateKind())
def iso_T_UpdateKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_UpdateKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_UpdateKind{}), T_UpdateKind{}, fold_T_UpdateKind, in_T_UpdateKind())
def data_iso_T_UpdateKind():
  Tuple{iso_T_UpdateKind_step, in_fold_T_UpdateKind}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- sub_always_cancels_permission ---
def rt_sub_always_cancels_permission() -> RtLaw:
  RtLaw{"sub_always_cancels_permission", None{}, LFor{["s_ok", "turn_ok", "id_ok", "allow_ok"], "Bool", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LFor{["opts"], "OptionAvail", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"PermSubscription"}}, Nm{"s_ok"}}, Nm{"turn_ok"}}, Nm{"id_ok"}}, Nm{"allow_ok"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"opts"}}, Ap{Ap{Nm{"MkPermDecision"}, Nm{"false"}}, Nm{"PickCancel"}}}}}}}}}}}}

law text_rt_sub_always_cancels_permission:
  {show_rt(rt_sub_always_cancels_permission()) == law_text(laws_in(laws_rt()), "sub_always_cancels_permission") : String}
def text_rt_sub_always_cancels_permission():
  {==}

law reads_rt_sub_always_cancels_permission:
  {is_rt_law(rt_sub_always_cancels_permission()) == True{} : Bool}
def reads_rt_sub_always_cancels_permission():
  {==}

def bend_sub_always_cancels_permission() -> BendLaw:
  BendLaw{"sub_always_cancels_permission", BLawForVal{BQ1{}, "s_ok", "Bool", BLawForVal{BQ1{}, "turn_ok", "Bool", BLawForVal{BQ1{}, "id_ok", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "opts", "K.OptionAvail", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_permission", [], BTMore{Em{}, BCon{"K.PermSubscription", BTNil{}}, BTMore{Sp{1n}, BVar{"s_ok"}, BTMore{Sp{1n}, BVar{"turn_ok"}, BTMore{Sp{1n}, BVar{"id_ok"}, BTMore{Sp{1n}, BVar{"allow_ok"}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"opts"}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.MkPermDecision", BTMore{Em{}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BCon{"K.PickCancel", BTNil{}}}}}, Sp{1n}, Sp{1n}, "K.PermDecision", Em{}}}}}}}}}}}}}}}}

law text_bend_sub_always_cancels_permission:
  {show_bend(bend_sub_always_cancels_permission()) == "law sub_always_cancels_permission:\n  for s_ok: Bool\n  for turn_ok: Bool\n  for id_ok: Bool\n  for allow_ok: Bool\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for opts: K.OptionAvail\n  {K.decide_permission(K.PermSubscription{}, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts) == K.MkPermDecision{False{}, K.PickCancel{}} : K.PermDecision}" : String}
def text_bend_sub_always_cancels_permission():
  {==}

law reads_bend_sub_always_cancels_permission:
  {is_bend_law(bend_sub_always_cancels_permission()) == True{} : Bool}
def reads_bend_sub_always_cancels_permission():
  {==}

law from_rattle_sub_always_cancels_permission:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_always_cancels_permission(), Nil{}, True{})
  says_bend(ops, bend_sub_always_cancels_permission(), False{})
def from_rattle_sub_always_cancels_permission(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11)

law to_rattle_sub_always_cancels_permission:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_always_cancels_permission(), True{})
  says_rt(ops, rt_sub_always_cancels_permission(), Nil{}, False{})
def to_rattle_sub_always_cancels_permission(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11)

law real_from_rattle_sub_always_cancels_permission:
  for proved: says_rt(real_ops(), rt_sub_always_cancels_permission(), Nil{}, True{})
  for s_ok: Bool
  for turn_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {K.decide_permission(K.PermSubscription{}, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts) == K.MkPermDecision{False{}, K.PickCancel{}} : K.PermDecision}
def real_from_rattle_sub_always_cancels_permission(proved, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  from_rattle_sub_always_cancels_permission(real_ops(), proved, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)

law real_to_rattle_sub_always_cancels_permission:
  for given: @s_ok: Bool -> @turn_ok: Bool -> @id_ok: Bool -> @allow_ok: Bool -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @opts: K.OptionAvail -> {K.decide_permission(K.PermSubscription{}, s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts) == K.MkPermDecision{False{}, K.PickCancel{}} : K.PermDecision}
  says_rt(real_ops(), rt_sub_always_cancels_permission(), Nil{}, False{})
def real_to_rattle_sub_always_cancels_permission(given):
  to_rattle_sub_always_cancels_permission(real_ops(), s_ok => turn_ok => id_ok => allow_ok => nk => tk => ck => rb => ab => agree => tmatch => opts => given(s_ok, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts))

# --- sub_refuses_all_active_tools ---
def rt_sub_refuses_all_active_tools() -> RtLaw:
  RtLaw{"sub_refuses_all_active_tools", None{}, LFor{["upd"], "UpdateKind", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermSubscription"}}, Nm{"upd"}}, Nm{"StatActive"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardRefuseCancelAndAbort"}}}}}}}}}}

law text_rt_sub_refuses_all_active_tools:
  {show_rt(rt_sub_refuses_all_active_tools()) == law_text(laws_in(laws_rt()), "sub_refuses_all_active_tools") : String}
def text_rt_sub_refuses_all_active_tools():
  {==}

law reads_rt_sub_refuses_all_active_tools:
  {is_rt_law(rt_sub_refuses_all_active_tools()) == True{} : Bool}
def reads_rt_sub_refuses_all_active_tools():
  {==}

def bend_sub_refuses_all_active_tools() -> BendLaw:
  BendLaw{"sub_refuses_all_active_tools", BLawForVal{BQ1{}, "upd", "K.UpdateKind", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermSubscription", BTNil{}}, BTMore{Sp{1n}, BVar{"upd"}, BTMore{Sp{1n}, BCon{"K.StatActive", BTNil{}}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardRefuseCancelAndAbort", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}}}}}

law text_bend_sub_refuses_all_active_tools:
  {show_bend(bend_sub_refuses_all_active_tools()) == "law sub_refuses_all_active_tools:\n  for upd: K.UpdateKind\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatActive{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}" : String}
def text_bend_sub_refuses_all_active_tools():
  {==}

law reads_bend_sub_refuses_all_active_tools:
  {is_bend_law(bend_sub_refuses_all_active_tools()) == True{} : Bool}
def reads_bend_sub_refuses_all_active_tools():
  {==}

law from_rattle_sub_refuses_all_active_tools:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_refuses_all_active_tools(), Nil{}, True{})
  says_bend(ops, bend_sub_refuses_all_active_tools(), False{})
def from_rattle_sub_refuses_all_active_tools(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law to_rattle_sub_refuses_all_active_tools:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_refuses_all_active_tools(), True{})
  says_rt(ops, rt_sub_refuses_all_active_tools(), Nil{}, False{})
def to_rattle_sub_refuses_all_active_tools(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law real_from_rattle_sub_refuses_all_active_tools:
  for proved: says_rt(real_ops(), rt_sub_refuses_all_active_tools(), Nil{}, True{})
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatActive{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def real_from_rattle_sub_refuses_all_active_tools(proved, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  from_rattle_sub_refuses_all_active_tools(real_ops(), proved, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok)

law real_to_rattle_sub_refuses_all_active_tools:
  for given: @upd: K.UpdateKind -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermSubscription{}, upd, K.StatActive{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
  says_rt(real_ops(), rt_sub_refuses_all_active_tools(), Nil{}, False{})
def real_to_rattle_sub_refuses_all_active_tools(given):
  to_rattle_sub_refuses_all_active_tools(real_ops(), upd => nk => tk => ck => rb => ab => agree => tmatch => allow_ok => given(upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok))

# --- sub_refuses_all_pending_tools ---
def rt_sub_refuses_all_pending_tools() -> RtLaw:
  RtLaw{"sub_refuses_all_pending_tools", None{}, LFor{["upd"], "UpdateKind", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermSubscription"}}, Nm{"upd"}}, Nm{"StatPending"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardRefuseCancelAndAbort"}}}}}}}}}}

law text_rt_sub_refuses_all_pending_tools:
  {show_rt(rt_sub_refuses_all_pending_tools()) == law_text(laws_in(laws_rt()), "sub_refuses_all_pending_tools") : String}
def text_rt_sub_refuses_all_pending_tools():
  {==}

law reads_rt_sub_refuses_all_pending_tools:
  {is_rt_law(rt_sub_refuses_all_pending_tools()) == True{} : Bool}
def reads_rt_sub_refuses_all_pending_tools():
  {==}

def bend_sub_refuses_all_pending_tools() -> BendLaw:
  BendLaw{"sub_refuses_all_pending_tools", BLawForVal{BQ1{}, "upd", "K.UpdateKind", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermSubscription", BTNil{}}, BTMore{Sp{1n}, BVar{"upd"}, BTMore{Sp{1n}, BCon{"K.StatPending", BTNil{}}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardRefuseCancelAndAbort", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}}}}}

law text_bend_sub_refuses_all_pending_tools:
  {show_bend(bend_sub_refuses_all_pending_tools()) == "law sub_refuses_all_pending_tools:\n  for upd: K.UpdateKind\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatPending{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}" : String}
def text_bend_sub_refuses_all_pending_tools():
  {==}

law reads_bend_sub_refuses_all_pending_tools:
  {is_bend_law(bend_sub_refuses_all_pending_tools()) == True{} : Bool}
def reads_bend_sub_refuses_all_pending_tools():
  {==}

law from_rattle_sub_refuses_all_pending_tools:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_refuses_all_pending_tools(), Nil{}, True{})
  says_bend(ops, bend_sub_refuses_all_pending_tools(), False{})
def from_rattle_sub_refuses_all_pending_tools(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law to_rattle_sub_refuses_all_pending_tools:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_refuses_all_pending_tools(), True{})
  says_rt(ops, rt_sub_refuses_all_pending_tools(), Nil{}, False{})
def to_rattle_sub_refuses_all_pending_tools(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law real_from_rattle_sub_refuses_all_pending_tools:
  for proved: says_rt(real_ops(), rt_sub_refuses_all_pending_tools(), Nil{}, True{})
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermSubscription{}, upd, K.StatPending{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def real_from_rattle_sub_refuses_all_pending_tools(proved, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  from_rattle_sub_refuses_all_pending_tools(real_ops(), proved, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok)

law real_to_rattle_sub_refuses_all_pending_tools:
  for given: @upd: K.UpdateKind -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermSubscription{}, upd, K.StatPending{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
  says_rt(real_ops(), rt_sub_refuses_all_pending_tools(), Nil{}, False{})
def real_to_rattle_sub_refuses_all_pending_tools(given):
  to_rattle_sub_refuses_all_pending_tools(real_ops(), upd => nk => tk => ck => rb => ab => agree => tmatch => allow_ok => given(upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok))

# --- terminal_status_always_ignored ---
def rt_terminal_status_always_ignored() -> RtLaw:
  RtLaw{"terminal_status_always_ignored", None{}, LFor{["lane"], "PermLane", LFor{["upd"], "UpdateKind", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"lane"}}, Nm{"upd"}}, Nm{"StatTerminal"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardIgnore"}}}}}}}}}}}

law text_rt_terminal_status_always_ignored:
  {show_rt(rt_terminal_status_always_ignored()) == law_text(laws_in(laws_rt()), "terminal_status_always_ignored") : String}
def text_rt_terminal_status_always_ignored():
  {==}

law reads_rt_terminal_status_always_ignored:
  {is_rt_law(rt_terminal_status_always_ignored()) == True{} : Bool}
def reads_rt_terminal_status_always_ignored():
  {==}

def bend_terminal_status_always_ignored() -> BendLaw:
  BendLaw{"terminal_status_always_ignored", BLawForVal{BQ1{}, "lane", "K.PermLane", BLawForVal{BQ1{}, "upd", "K.UpdateKind", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BVar{"upd"}, BTMore{Sp{1n}, BCon{"K.StatTerminal", BTNil{}}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardIgnore", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}}}}}}

law text_bend_terminal_status_always_ignored:
  {show_bend(bend_terminal_status_always_ignored()) == "law terminal_status_always_ignored:\n  for lane: K.PermLane\n  for upd: K.UpdateKind\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(lane, upd, K.StatTerminal{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}" : String}
def text_bend_terminal_status_always_ignored():
  {==}

law reads_bend_terminal_status_always_ignored:
  {is_bend_law(bend_terminal_status_always_ignored()) == True{} : Bool}
def reads_bend_terminal_status_always_ignored():
  {==}

law from_rattle_terminal_status_always_ignored:
  for +ops: Ops
  for proved: says_rt(ops, rt_terminal_status_always_ignored(), Nil{}, True{})
  says_bend(ops, bend_terminal_status_always_ignored(), False{})
def from_rattle_terminal_status_always_ignored(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law to_rattle_terminal_status_always_ignored:
  for +ops: Ops
  for given: says_bend(ops, bend_terminal_status_always_ignored(), True{})
  says_rt(ops, rt_terminal_status_always_ignored(), Nil{}, False{})
def to_rattle_terminal_status_always_ignored(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law real_from_rattle_terminal_status_always_ignored:
  for proved: says_rt(real_ops(), rt_terminal_status_always_ignored(), Nil{}, True{})
  for lane: K.PermLane
  for upd: K.UpdateKind
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(lane, upd, K.StatTerminal{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}
def real_from_rattle_terminal_status_always_ignored(proved, lane, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok):
  from_rattle_terminal_status_always_ignored(real_ops(), proved, lane, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok)

law real_to_rattle_terminal_status_always_ignored:
  for given: @lane: K.PermLane -> @upd: K.UpdateKind -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(lane, upd, K.StatTerminal{}, nk, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}
  says_rt(real_ops(), rt_terminal_status_always_ignored(), Nil{}, False{})
def real_to_rattle_terminal_status_always_ignored(given):
  to_rattle_terminal_status_always_ignored(real_ops(), lane => upd => nk => tk => ck => rb => ab => agree => tmatch => allow_ok => given(lane, upd, nk, tk, ck, rb, ab, agree, tmatch, allow_ok))

# --- allow_never_picks_reject ---
def rt_allow_never_picks_reject() -> RtLaw:
  RtLaw{"allow_never_picks_reject", None{}, LFor{["a1", "a2", "r1", "r2"], "Bool", LClaim{CNe{Ap{Nm{"pick_allow_outcome"}, Pa{Ap{Ap{Ap{Ap{Nm{"MkOptionAvail"}, Nm{"a1"}}, Nm{"a2"}}, Nm{"r1"}}, Nm{"r2"}}}}, Nm{"PickRejectOnce"}}}}}

law text_rt_allow_never_picks_reject:
  {show_rt(rt_allow_never_picks_reject()) == law_text(laws_in(laws_rt()), "allow_never_picks_reject") : String}
def text_rt_allow_never_picks_reject():
  {==}

law reads_rt_allow_never_picks_reject:
  {is_rt_law(rt_allow_never_picks_reject()) == True{} : Bool}
def reads_rt_allow_never_picks_reject():
  {==}

def bend_allow_never_picks_reject() -> BendLaw:
  BendLaw{"allow_never_picks_reject", BLawForVal{BQ1{}, "a1", "Bool", BLawForVal{BQ1{}, "a2", "Bool", BLawForVal{BQ1{}, "r1", "Bool", BLawForVal{BQ1{}, "r2", "Bool", BLawEnd{Sp{2n}, BPNe{Em{}, BCall{"K.pick_allow_outcome", [], BTOne{Em{}, BCon{"K.MkOptionAvail", BTMore{Em{}, BVar{"a1"}, BTMore{Sp{1n}, BVar{"a2"}, BTMore{Sp{1n}, BVar{"r1"}, BTOne{Sp{1n}, BVar{"r2"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PickRejectOnce", BTNil{}}, Sp{1n}, Sp{1n}, "K.PermOutcome", Em{}}}}}}}}

law text_bend_allow_never_picks_reject:
  {show_bend(bend_allow_never_picks_reject()) == "law allow_never_picks_reject:\n  for a1: Bool\n  for a2: Bool\n  for r1: Bool\n  for r2: Bool\n  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectOnce{} : K.PermOutcome}" : String}
def text_bend_allow_never_picks_reject():
  {==}

law reads_bend_allow_never_picks_reject:
  {is_bend_law(bend_allow_never_picks_reject()) == True{} : Bool}
def reads_bend_allow_never_picks_reject():
  {==}

law from_rattle_allow_never_picks_reject:
  for +ops: Ops
  for proved: says_rt(ops, rt_allow_never_picks_reject(), Nil{}, True{})
  says_bend(ops, bend_allow_never_picks_reject(), False{})
def from_rattle_allow_never_picks_reject(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_allow_never_picks_reject:
  for +ops: Ops
  for given: says_bend(ops, bend_allow_never_picks_reject(), True{})
  says_rt(ops, rt_allow_never_picks_reject(), Nil{}, False{})
def to_rattle_allow_never_picks_reject(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_allow_never_picks_reject:
  for proved: says_rt(real_ops(), rt_allow_never_picks_reject(), Nil{}, True{})
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectOnce{} : K.PermOutcome}
def real_from_rattle_allow_never_picks_reject(proved, a1, a2, r1, r2):
  from_rattle_allow_never_picks_reject(real_ops(), proved, a1, a2, r1, r2)

law real_to_rattle_allow_never_picks_reject:
  for given: @a1: Bool -> @a2: Bool -> @r1: Bool -> @r2: Bool -> {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectOnce{} : K.PermOutcome}
  says_rt(real_ops(), rt_allow_never_picks_reject(), Nil{}, False{})
def real_to_rattle_allow_never_picks_reject(given):
  to_rattle_allow_never_picks_reject(real_ops(), a1 => a2 => r1 => r2 => given(a1, a2, r1, r2))

# --- allow_never_picks_reject_always ---
def rt_allow_never_picks_reject_always() -> RtLaw:
  RtLaw{"allow_never_picks_reject_always", None{}, LFor{["a1", "a2", "r1", "r2"], "Bool", LClaim{CNe{Ap{Nm{"pick_allow_outcome"}, Pa{Ap{Ap{Ap{Ap{Nm{"MkOptionAvail"}, Nm{"a1"}}, Nm{"a2"}}, Nm{"r1"}}, Nm{"r2"}}}}, Nm{"PickRejectAlways"}}}}}

law text_rt_allow_never_picks_reject_always:
  {show_rt(rt_allow_never_picks_reject_always()) == law_text(laws_in(laws_rt()), "allow_never_picks_reject_always") : String}
def text_rt_allow_never_picks_reject_always():
  {==}

law reads_rt_allow_never_picks_reject_always:
  {is_rt_law(rt_allow_never_picks_reject_always()) == True{} : Bool}
def reads_rt_allow_never_picks_reject_always():
  {==}

def bend_allow_never_picks_reject_always() -> BendLaw:
  BendLaw{"allow_never_picks_reject_always", BLawForVal{BQ1{}, "a1", "Bool", BLawForVal{BQ1{}, "a2", "Bool", BLawForVal{BQ1{}, "r1", "Bool", BLawForVal{BQ1{}, "r2", "Bool", BLawEnd{Sp{2n}, BPNe{Em{}, BCall{"K.pick_allow_outcome", [], BTOne{Em{}, BCon{"K.MkOptionAvail", BTMore{Em{}, BVar{"a1"}, BTMore{Sp{1n}, BVar{"a2"}, BTMore{Sp{1n}, BVar{"r1"}, BTOne{Sp{1n}, BVar{"r2"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PickRejectAlways", BTNil{}}, Sp{1n}, Sp{1n}, "K.PermOutcome", Em{}}}}}}}}

law text_bend_allow_never_picks_reject_always:
  {show_bend(bend_allow_never_picks_reject_always()) == "law allow_never_picks_reject_always:\n  for a1: Bool\n  for a2: Bool\n  for r1: Bool\n  for r2: Bool\n  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectAlways{} : K.PermOutcome}" : String}
def text_bend_allow_never_picks_reject_always():
  {==}

law reads_bend_allow_never_picks_reject_always:
  {is_bend_law(bend_allow_never_picks_reject_always()) == True{} : Bool}
def reads_bend_allow_never_picks_reject_always():
  {==}

law from_rattle_allow_never_picks_reject_always:
  for +ops: Ops
  for proved: says_rt(ops, rt_allow_never_picks_reject_always(), Nil{}, True{})
  says_bend(ops, bend_allow_never_picks_reject_always(), False{})
def from_rattle_allow_never_picks_reject_always(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_allow_never_picks_reject_always:
  for +ops: Ops
  for given: says_bend(ops, bend_allow_never_picks_reject_always(), True{})
  says_rt(ops, rt_allow_never_picks_reject_always(), Nil{}, False{})
def to_rattle_allow_never_picks_reject_always(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_allow_never_picks_reject_always:
  for proved: says_rt(real_ops(), rt_allow_never_picks_reject_always(), Nil{}, True{})
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectAlways{} : K.PermOutcome}
def real_from_rattle_allow_never_picks_reject_always(proved, a1, a2, r1, r2):
  from_rattle_allow_never_picks_reject_always(real_ops(), proved, a1, a2, r1, r2)

law real_to_rattle_allow_never_picks_reject_always:
  for given: @a1: Bool -> @a2: Bool -> @r1: Bool -> @r2: Bool -> {K.pick_allow_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickRejectAlways{} : K.PermOutcome}
  says_rt(real_ops(), rt_allow_never_picks_reject_always(), Nil{}, False{})
def real_to_rattle_allow_never_picks_reject_always(given):
  to_rattle_allow_never_picks_reject_always(real_ops(), a1 => a2 => r1 => r2 => given(a1, a2, r1, r2))

# --- deny_never_picks_allow ---
def rt_deny_never_picks_allow() -> RtLaw:
  RtLaw{"deny_never_picks_allow", None{}, LFor{["a1", "a2", "r1", "r2"], "Bool", LClaim{CNe{Ap{Nm{"pick_reject_outcome"}, Pa{Ap{Ap{Ap{Ap{Nm{"MkOptionAvail"}, Nm{"a1"}}, Nm{"a2"}}, Nm{"r1"}}, Nm{"r2"}}}}, Nm{"PickAllowOnce"}}}}}

law text_rt_deny_never_picks_allow:
  {show_rt(rt_deny_never_picks_allow()) == law_text(laws_in(laws_rt()), "deny_never_picks_allow") : String}
def text_rt_deny_never_picks_allow():
  {==}

law reads_rt_deny_never_picks_allow:
  {is_rt_law(rt_deny_never_picks_allow()) == True{} : Bool}
def reads_rt_deny_never_picks_allow():
  {==}

def bend_deny_never_picks_allow() -> BendLaw:
  BendLaw{"deny_never_picks_allow", BLawForVal{BQ1{}, "a1", "Bool", BLawForVal{BQ1{}, "a2", "Bool", BLawForVal{BQ1{}, "r1", "Bool", BLawForVal{BQ1{}, "r2", "Bool", BLawEnd{Sp{2n}, BPNe{Em{}, BCall{"K.pick_reject_outcome", [], BTOne{Em{}, BCon{"K.MkOptionAvail", BTMore{Em{}, BVar{"a1"}, BTMore{Sp{1n}, BVar{"a2"}, BTMore{Sp{1n}, BVar{"r1"}, BTOne{Sp{1n}, BVar{"r2"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PickAllowOnce", BTNil{}}, Sp{1n}, Sp{1n}, "K.PermOutcome", Em{}}}}}}}}

law text_bend_deny_never_picks_allow:
  {show_bend(bend_deny_never_picks_allow()) == "law deny_never_picks_allow:\n  for a1: Bool\n  for a2: Bool\n  for r1: Bool\n  for r2: Bool\n  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowOnce{} : K.PermOutcome}" : String}
def text_bend_deny_never_picks_allow():
  {==}

law reads_bend_deny_never_picks_allow:
  {is_bend_law(bend_deny_never_picks_allow()) == True{} : Bool}
def reads_bend_deny_never_picks_allow():
  {==}

law from_rattle_deny_never_picks_allow:
  for +ops: Ops
  for proved: says_rt(ops, rt_deny_never_picks_allow(), Nil{}, True{})
  says_bend(ops, bend_deny_never_picks_allow(), False{})
def from_rattle_deny_never_picks_allow(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_deny_never_picks_allow:
  for +ops: Ops
  for given: says_bend(ops, bend_deny_never_picks_allow(), True{})
  says_rt(ops, rt_deny_never_picks_allow(), Nil{}, False{})
def to_rattle_deny_never_picks_allow(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_deny_never_picks_allow:
  for proved: says_rt(real_ops(), rt_deny_never_picks_allow(), Nil{}, True{})
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowOnce{} : K.PermOutcome}
def real_from_rattle_deny_never_picks_allow(proved, a1, a2, r1, r2):
  from_rattle_deny_never_picks_allow(real_ops(), proved, a1, a2, r1, r2)

law real_to_rattle_deny_never_picks_allow:
  for given: @a1: Bool -> @a2: Bool -> @r1: Bool -> @r2: Bool -> {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowOnce{} : K.PermOutcome}
  says_rt(real_ops(), rt_deny_never_picks_allow(), Nil{}, False{})
def real_to_rattle_deny_never_picks_allow(given):
  to_rattle_deny_never_picks_allow(real_ops(), a1 => a2 => r1 => r2 => given(a1, a2, r1, r2))

# --- deny_never_picks_allow_always ---
def rt_deny_never_picks_allow_always() -> RtLaw:
  RtLaw{"deny_never_picks_allow_always", None{}, LFor{["a1", "a2", "r1", "r2"], "Bool", LClaim{CNe{Ap{Nm{"pick_reject_outcome"}, Pa{Ap{Ap{Ap{Ap{Nm{"MkOptionAvail"}, Nm{"a1"}}, Nm{"a2"}}, Nm{"r1"}}, Nm{"r2"}}}}, Nm{"PickAllowAlways"}}}}}

law text_rt_deny_never_picks_allow_always:
  {show_rt(rt_deny_never_picks_allow_always()) == law_text(laws_in(laws_rt()), "deny_never_picks_allow_always") : String}
def text_rt_deny_never_picks_allow_always():
  {==}

law reads_rt_deny_never_picks_allow_always:
  {is_rt_law(rt_deny_never_picks_allow_always()) == True{} : Bool}
def reads_rt_deny_never_picks_allow_always():
  {==}

def bend_deny_never_picks_allow_always() -> BendLaw:
  BendLaw{"deny_never_picks_allow_always", BLawForVal{BQ1{}, "a1", "Bool", BLawForVal{BQ1{}, "a2", "Bool", BLawForVal{BQ1{}, "r1", "Bool", BLawForVal{BQ1{}, "r2", "Bool", BLawEnd{Sp{2n}, BPNe{Em{}, BCall{"K.pick_reject_outcome", [], BTOne{Em{}, BCon{"K.MkOptionAvail", BTMore{Em{}, BVar{"a1"}, BTMore{Sp{1n}, BVar{"a2"}, BTMore{Sp{1n}, BVar{"r1"}, BTOne{Sp{1n}, BVar{"r2"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.PickAllowAlways", BTNil{}}, Sp{1n}, Sp{1n}, "K.PermOutcome", Em{}}}}}}}}

law text_bend_deny_never_picks_allow_always:
  {show_bend(bend_deny_never_picks_allow_always()) == "law deny_never_picks_allow_always:\n  for a1: Bool\n  for a2: Bool\n  for r1: Bool\n  for r2: Bool\n  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowAlways{} : K.PermOutcome}" : String}
def text_bend_deny_never_picks_allow_always():
  {==}

law reads_bend_deny_never_picks_allow_always:
  {is_bend_law(bend_deny_never_picks_allow_always()) == True{} : Bool}
def reads_bend_deny_never_picks_allow_always():
  {==}

law from_rattle_deny_never_picks_allow_always:
  for +ops: Ops
  for proved: says_rt(ops, rt_deny_never_picks_allow_always(), Nil{}, True{})
  says_bend(ops, bend_deny_never_picks_allow_always(), False{})
def from_rattle_deny_never_picks_allow_always(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_deny_never_picks_allow_always:
  for +ops: Ops
  for given: says_bend(ops, bend_deny_never_picks_allow_always(), True{})
  says_rt(ops, rt_deny_never_picks_allow_always(), Nil{}, False{})
def to_rattle_deny_never_picks_allow_always(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_deny_never_picks_allow_always:
  for proved: says_rt(real_ops(), rt_deny_never_picks_allow_always(), Nil{}, True{})
  for a1: Bool
  for a2: Bool
  for r1: Bool
  for r2: Bool
  {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowAlways{} : K.PermOutcome}
def real_from_rattle_deny_never_picks_allow_always(proved, a1, a2, r1, r2):
  from_rattle_deny_never_picks_allow_always(real_ops(), proved, a1, a2, r1, r2)

law real_to_rattle_deny_never_picks_allow_always:
  for given: @a1: Bool -> @a2: Bool -> @r1: Bool -> @r2: Bool -> {K.pick_reject_outcome(K.MkOptionAvail{a1, a2, r1, r2}) != K.PickAllowAlways{} : K.PermOutcome}
  says_rt(real_ops(), rt_deny_never_picks_allow_always(), Nil{}, False{})
def real_to_rattle_deny_never_picks_allow_always(given):
  to_rattle_deny_never_picks_allow_always(real_ops(), a1 => a2 => r1 => r2 => given(a1, a2, r1, r2))

# --- missing_session_denies ---
def rt_missing_session_denies() -> RtLaw:
  RtLaw{"missing_session_denies", None{}, LFor{["turn_ok", "id_ok", "allow_ok"], "Bool", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LFor{["opts"], "OptionAvail", LClaim{CEq{Ap{Nm{"decision_allowed"}, Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"PermProvider"}}, Nm{"false"}}, Nm{"turn_ok"}}, Nm{"id_ok"}}, Nm{"allow_ok"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"opts"}}}}, Nm{"false"}}}}}}}}}}}

law text_rt_missing_session_denies:
  {show_rt(rt_missing_session_denies()) == law_text(laws_in(laws_rt()), "missing_session_denies") : String}
def text_rt_missing_session_denies():
  {==}

law reads_rt_missing_session_denies:
  {is_rt_law(rt_missing_session_denies()) == True{} : Bool}
def reads_rt_missing_session_denies():
  {==}

def bend_missing_session_denies() -> BendLaw:
  BendLaw{"missing_session_denies", BLawForVal{BQ1{}, "turn_ok", "Bool", BLawForVal{BQ1{}, "id_ok", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "opts", "K.OptionAvail", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"decision_allowed", [], BTOne{Em{}, BCall{"K.decide_permission", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"turn_ok"}, BTMore{Sp{1n}, BVar{"id_ok"}, BTMore{Sp{1n}, BVar{"allow_ok"}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"opts"}}}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}}}}}}

law text_bend_missing_session_denies:
  {show_bend(bend_missing_session_denies()) == "law missing_session_denies:\n  for turn_ok: Bool\n  for id_ok: Bool\n  for allow_ok: Bool\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for opts: K.OptionAvail\n  {decision_allowed(K.decide_permission(K.PermProvider{}, False{}, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}" : String}
def text_bend_missing_session_denies():
  {==}

law reads_bend_missing_session_denies:
  {is_bend_law(bend_missing_session_denies()) == True{} : Bool}
def reads_bend_missing_session_denies():
  {==}

law from_rattle_missing_session_denies:
  for +ops: Ops
  for proved: says_rt(ops, rt_missing_session_denies(), Nil{}, True{})
  says_bend(ops, bend_missing_session_denies(), False{})
def from_rattle_missing_session_denies(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_missing_session_denies:
  for +ops: Ops
  for given: says_bend(ops, bend_missing_session_denies(), True{})
  says_rt(ops, rt_missing_session_denies(), Nil{}, False{})
def to_rattle_missing_session_denies(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_missing_session_denies:
  for proved: says_rt(real_ops(), rt_missing_session_denies(), Nil{}, True{})
  for turn_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {L.decision_allowed(K.decide_permission(K.PermProvider{}, False{}, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
def real_from_rattle_missing_session_denies(proved, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  from_rattle_missing_session_denies(real_ops(), proved, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)

law real_to_rattle_missing_session_denies:
  for given: @turn_ok: Bool -> @id_ok: Bool -> @allow_ok: Bool -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @opts: K.OptionAvail -> {L.decision_allowed(K.decide_permission(K.PermProvider{}, False{}, turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
  says_rt(real_ops(), rt_missing_session_denies(), Nil{}, False{})
def real_to_rattle_missing_session_denies(given):
  to_rattle_missing_session_denies(real_ops(), turn_ok => id_ok => allow_ok => nk => tk => ck => rb => ab => agree => tmatch => opts => given(turn_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts))

# --- inactive_turn_denies ---
def rt_inactive_turn_denies() -> RtLaw:
  RtLaw{"inactive_turn_denies", None{}, LFor{["s_ok", "id_ok", "allow_ok"], "Bool", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LFor{["opts"], "OptionAvail", LClaim{CEq{Ap{Nm{"decision_allowed"}, Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"PermProvider"}}, Nm{"s_ok"}}, Nm{"false"}}, Nm{"id_ok"}}, Nm{"allow_ok"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"opts"}}}}, Nm{"false"}}}}}}}}}}}

law text_rt_inactive_turn_denies:
  {show_rt(rt_inactive_turn_denies()) == law_text(laws_in(laws_rt()), "inactive_turn_denies") : String}
def text_rt_inactive_turn_denies():
  {==}

law reads_rt_inactive_turn_denies:
  {is_rt_law(rt_inactive_turn_denies()) == True{} : Bool}
def reads_rt_inactive_turn_denies():
  {==}

def bend_inactive_turn_denies() -> BendLaw:
  BendLaw{"inactive_turn_denies", BLawForVal{BQ1{}, "s_ok", "Bool", BLawForVal{BQ1{}, "id_ok", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "opts", "K.OptionAvail", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"decision_allowed", [], BTOne{Em{}, BCall{"K.decide_permission", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BVar{"s_ok"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"id_ok"}, BTMore{Sp{1n}, BVar{"allow_ok"}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"opts"}}}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}}}}}}

law text_bend_inactive_turn_denies:
  {show_bend(bend_inactive_turn_denies()) == "law inactive_turn_denies:\n  for s_ok: Bool\n  for id_ok: Bool\n  for allow_ok: Bool\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for opts: K.OptionAvail\n  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, False{}, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}" : String}
def text_bend_inactive_turn_denies():
  {==}

law reads_bend_inactive_turn_denies:
  {is_bend_law(bend_inactive_turn_denies()) == True{} : Bool}
def reads_bend_inactive_turn_denies():
  {==}

law from_rattle_inactive_turn_denies:
  for +ops: Ops
  for proved: says_rt(ops, rt_inactive_turn_denies(), Nil{}, True{})
  says_bend(ops, bend_inactive_turn_denies(), False{})
def from_rattle_inactive_turn_denies(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_inactive_turn_denies:
  for +ops: Ops
  for given: says_bend(ops, bend_inactive_turn_denies(), True{})
  says_rt(ops, rt_inactive_turn_denies(), Nil{}, False{})
def to_rattle_inactive_turn_denies(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_inactive_turn_denies:
  for proved: says_rt(real_ops(), rt_inactive_turn_denies(), Nil{}, True{})
  for s_ok: Bool
  for id_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, False{}, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
def real_from_rattle_inactive_turn_denies(proved, s_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  from_rattle_inactive_turn_denies(real_ops(), proved, s_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)

law real_to_rattle_inactive_turn_denies:
  for given: @s_ok: Bool -> @id_ok: Bool -> @allow_ok: Bool -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @opts: K.OptionAvail -> {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, False{}, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
  says_rt(real_ops(), rt_inactive_turn_denies(), Nil{}, False{})
def real_to_rattle_inactive_turn_denies(given):
  to_rattle_inactive_turn_denies(real_ops(), s_ok => id_ok => allow_ok => nk => tk => ck => rb => ab => agree => tmatch => opts => given(s_ok, id_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts))

# --- missing_tool_call_id_denies ---
def rt_missing_tool_call_id_denies() -> RtLaw:
  RtLaw{"missing_tool_call_id_denies", None{}, LFor{["s_ok", "turn_ok", "allow_ok"], "Bool", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LFor{["opts"], "OptionAvail", LClaim{CEq{Ap{Nm{"decision_allowed"}, Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"PermProvider"}}, Nm{"s_ok"}}, Nm{"turn_ok"}}, Nm{"false"}}, Nm{"allow_ok"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"opts"}}}}, Nm{"false"}}}}}}}}}}}

law text_rt_missing_tool_call_id_denies:
  {show_rt(rt_missing_tool_call_id_denies()) == law_text(laws_in(laws_rt()), "missing_tool_call_id_denies") : String}
def text_rt_missing_tool_call_id_denies():
  {==}

law reads_rt_missing_tool_call_id_denies:
  {is_rt_law(rt_missing_tool_call_id_denies()) == True{} : Bool}
def reads_rt_missing_tool_call_id_denies():
  {==}

def bend_missing_tool_call_id_denies() -> BendLaw:
  BendLaw{"missing_tool_call_id_denies", BLawForVal{BQ1{}, "s_ok", "Bool", BLawForVal{BQ1{}, "turn_ok", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "opts", "K.OptionAvail", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"decision_allowed", [], BTOne{Em{}, BCall{"K.decide_permission", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BVar{"s_ok"}, BTMore{Sp{1n}, BVar{"turn_ok"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"allow_ok"}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"opts"}}}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}}}}}}

law text_bend_missing_tool_call_id_denies:
  {show_bend(bend_missing_tool_call_id_denies()) == "law missing_tool_call_id_denies:\n  for s_ok: Bool\n  for turn_ok: Bool\n  for allow_ok: Bool\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for opts: K.OptionAvail\n  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, False{}, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}" : String}
def text_bend_missing_tool_call_id_denies():
  {==}

law reads_bend_missing_tool_call_id_denies:
  {is_bend_law(bend_missing_tool_call_id_denies()) == True{} : Bool}
def reads_bend_missing_tool_call_id_denies():
  {==}

law from_rattle_missing_tool_call_id_denies:
  for +ops: Ops
  for proved: says_rt(ops, rt_missing_tool_call_id_denies(), Nil{}, True{})
  says_bend(ops, bend_missing_tool_call_id_denies(), False{})
def from_rattle_missing_tool_call_id_denies(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_missing_tool_call_id_denies:
  for +ops: Ops
  for given: says_bend(ops, bend_missing_tool_call_id_denies(), True{})
  says_rt(ops, rt_missing_tool_call_id_denies(), Nil{}, False{})
def to_rattle_missing_tool_call_id_denies(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_missing_tool_call_id_denies:
  for proved: says_rt(real_ops(), rt_missing_tool_call_id_denies(), Nil{}, True{})
  for s_ok: Bool
  for turn_ok: Bool
  for allow_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, False{}, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
def real_from_rattle_missing_tool_call_id_denies(proved, s_ok, turn_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  from_rattle_missing_tool_call_id_denies(real_ops(), proved, s_ok, turn_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)

law real_to_rattle_missing_tool_call_id_denies:
  for given: @s_ok: Bool -> @turn_ok: Bool -> @allow_ok: Bool -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @opts: K.OptionAvail -> {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, False{}, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
  says_rt(real_ops(), rt_missing_tool_call_id_denies(), Nil{}, False{})
def real_to_rattle_missing_tool_call_id_denies(given):
  to_rattle_missing_tool_call_id_denies(real_ops(), s_ok => turn_ok => allow_ok => nk => tk => ck => rb => ab => agree => tmatch => opts => given(s_ok, turn_ok, allow_ok, nk, tk, ck, rb, ab, agree, tmatch, opts))

# --- unlisted_bridge_tool_denies ---
def rt_unlisted_bridge_tool_denies() -> RtLaw:
  RtLaw{"unlisted_bridge_tool_denies", None{}, LFor{["s_ok", "turn_ok", "id_ok"], "Bool", LFor{["nk"], "ToolNameKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LFor{["opts"], "OptionAvail", LClaim{CEq{Ap{Nm{"decision_allowed"}, Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_permission"}, Nm{"PermProvider"}}, Nm{"s_ok"}}, Nm{"turn_ok"}}, Nm{"id_ok"}}, Nm{"false"}}, Nm{"nk"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"opts"}}}}, Nm{"false"}}}}}}}}}}}

law text_rt_unlisted_bridge_tool_denies:
  {show_rt(rt_unlisted_bridge_tool_denies()) == law_text(laws_in(laws_rt()), "unlisted_bridge_tool_denies") : String}
def text_rt_unlisted_bridge_tool_denies():
  {==}

law reads_rt_unlisted_bridge_tool_denies:
  {is_rt_law(rt_unlisted_bridge_tool_denies()) == True{} : Bool}
def reads_rt_unlisted_bridge_tool_denies():
  {==}

def bend_unlisted_bridge_tool_denies() -> BendLaw:
  BendLaw{"unlisted_bridge_tool_denies", BLawForVal{BQ1{}, "s_ok", "Bool", BLawForVal{BQ1{}, "turn_ok", "Bool", BLawForVal{BQ1{}, "id_ok", "Bool", BLawForVal{BQ1{}, "nk", "K.ToolNameKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "opts", "K.OptionAvail", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"decision_allowed", [], BTOne{Em{}, BCall{"K.decide_permission", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BVar{"s_ok"}, BTMore{Sp{1n}, BVar{"turn_ok"}, BTMore{Sp{1n}, BVar{"id_ok"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"nk"}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"opts"}}}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}}}}}}

law text_bend_unlisted_bridge_tool_denies:
  {show_bend(bend_unlisted_bridge_tool_denies()) == "law unlisted_bridge_tool_denies:\n  for s_ok: Bool\n  for turn_ok: Bool\n  for id_ok: Bool\n  for nk: K.ToolNameKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for opts: K.OptionAvail\n  {decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, id_ok, False{}, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}" : String}
def text_bend_unlisted_bridge_tool_denies():
  {==}

law reads_bend_unlisted_bridge_tool_denies:
  {is_bend_law(bend_unlisted_bridge_tool_denies()) == True{} : Bool}
def reads_bend_unlisted_bridge_tool_denies():
  {==}

law from_rattle_unlisted_bridge_tool_denies:
  for +ops: Ops
  for proved: says_rt(ops, rt_unlisted_bridge_tool_denies(), Nil{}, True{})
  says_bend(ops, bend_unlisted_bridge_tool_denies(), False{})
def from_rattle_unlisted_bridge_tool_denies(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_unlisted_bridge_tool_denies:
  for +ops: Ops
  for given: says_bend(ops, bend_unlisted_bridge_tool_denies(), True{})
  says_rt(ops, rt_unlisted_bridge_tool_denies(), Nil{}, False{})
def to_rattle_unlisted_bridge_tool_denies(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_unlisted_bridge_tool_denies:
  for proved: says_rt(real_ops(), rt_unlisted_bridge_tool_denies(), Nil{}, True{})
  for s_ok: Bool
  for turn_ok: Bool
  for id_ok: Bool
  for nk: K.ToolNameKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for opts: K.OptionAvail
  {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, id_ok, False{}, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
def real_from_rattle_unlisted_bridge_tool_denies(proved, s_ok, turn_ok, id_ok, nk, tk, ck, rb, ab, agree, tmatch, opts):
  from_rattle_unlisted_bridge_tool_denies(real_ops(), proved, s_ok, turn_ok, id_ok, nk, tk, ck, rb, ab, agree, tmatch, opts)

law real_to_rattle_unlisted_bridge_tool_denies:
  for given: @s_ok: Bool -> @turn_ok: Bool -> @id_ok: Bool -> @nk: K.ToolNameKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @opts: K.OptionAvail -> {L.decision_allowed(K.decide_permission(K.PermProvider{}, s_ok, turn_ok, id_ok, False{}, nk, tk, ck, rb, ab, agree, tmatch, opts)) == False{} : Bool}
  says_rt(real_ops(), rt_unlisted_bridge_tool_denies(), Nil{}, False{})
def real_to_rattle_unlisted_bridge_tool_denies(given):
  to_rattle_unlisted_bridge_tool_denies(real_ops(), s_ok => turn_ok => id_ok => nk => tk => ck => rb => ab => agree => tmatch => opts => given(s_ok, turn_ok, id_ok, nk, tk, ck, rb, ab, agree, tmatch, opts))

# --- nameless_execute_rejected ---
def rt_nameless_execute_rejected() -> RtLaw:
  RtLaw{"nameless_execute_rejected", None{}, LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Nm{"NameNone"}}, Nm{"TitleBridgeCanonical"}}, Nm{"KindExecute"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"false"}}}}}}

law text_rt_nameless_execute_rejected:
  {show_rt(rt_nameless_execute_rejected()) == law_text(laws_in(laws_rt()), "nameless_execute_rejected") : String}
def text_rt_nameless_execute_rejected():
  {==}

law reads_rt_nameless_execute_rejected:
  {is_rt_law(rt_nameless_execute_rejected()) == True{} : Bool}
def reads_rt_nameless_execute_rejected():
  {==}

def bend_nameless_execute_rejected() -> BendLaw:
  BendLaw{"nameless_execute_rejected", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_bridge_target", [], BTMore{Em{}, BCon{"K.NameNone", BTNil{}}, BTMore{Sp{1n}, BCon{"K.TitleBridgeCanonical", BTNil{}}, BTMore{Sp{1n}, BCon{"K.KindExecute", BTNil{}}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTOne{Sp{1n}, BVar{"tmatch"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_nameless_execute_rejected:
  {show_bend(bend_nameless_execute_rejected()) == "law nameless_execute_rejected:\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  {K.resolve_bridge_target(K.NameNone{}, K.TitleBridgeCanonical{}, K.KindExecute{}, rb, ab, agree, tmatch) == False{} : Bool}" : String}
def text_bend_nameless_execute_rejected():
  {==}

law reads_bend_nameless_execute_rejected:
  {is_bend_law(bend_nameless_execute_rejected()) == True{} : Bool}
def reads_bend_nameless_execute_rejected():
  {==}

law from_rattle_nameless_execute_rejected:
  for +ops: Ops
  for proved: says_rt(ops, rt_nameless_execute_rejected(), Nil{}, True{})
  says_bend(ops, bend_nameless_execute_rejected(), False{})
def from_rattle_nameless_execute_rejected(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_nameless_execute_rejected:
  for +ops: Ops
  for given: says_bend(ops, bend_nameless_execute_rejected(), True{})
  says_rt(ops, rt_nameless_execute_rejected(), Nil{}, False{})
def to_rattle_nameless_execute_rejected(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_nameless_execute_rejected:
  for proved: says_rt(real_ops(), rt_nameless_execute_rejected(), Nil{}, True{})
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameNone{}, K.TitleBridgeCanonical{}, K.KindExecute{}, rb, ab, agree, tmatch) == False{} : Bool}
def real_from_rattle_nameless_execute_rejected(proved, rb, ab, agree, tmatch):
  from_rattle_nameless_execute_rejected(real_ops(), proved, rb, ab, agree, tmatch)

law real_to_rattle_nameless_execute_rejected:
  for given: @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> {K.resolve_bridge_target(K.NameNone{}, K.TitleBridgeCanonical{}, K.KindExecute{}, rb, ab, agree, tmatch) == False{} : Bool}
  says_rt(real_ops(), rt_nameless_execute_rejected(), Nil{}, False{})
def real_to_rattle_nameless_execute_rejected(given):
  to_rattle_nameless_execute_rejected(real_ops(), rb => ab => agree => tmatch => given(rb, ab, agree, tmatch))

# --- invalid_raw_bag_rejected ---
def rt_invalid_raw_bag_rejected() -> RtLaw:
  RtLaw{"invalid_raw_bag_rejected", None{}, LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["ab"], "BagValidity", LFor{["agree", "tmatch"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Nm{"NameCallMcpTool"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"BagInvalid"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"false"}}}}}}}}

law text_rt_invalid_raw_bag_rejected:
  {show_rt(rt_invalid_raw_bag_rejected()) == law_text(laws_in(laws_rt()), "invalid_raw_bag_rejected") : String}
def text_rt_invalid_raw_bag_rejected():
  {==}

law reads_rt_invalid_raw_bag_rejected:
  {is_rt_law(rt_invalid_raw_bag_rejected()) == True{} : Bool}
def reads_rt_invalid_raw_bag_rejected():
  {==}

def bend_invalid_raw_bag_rejected() -> BendLaw:
  BendLaw{"invalid_raw_bag_rejected", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_bridge_target", [], BTMore{Em{}, BCon{"K.NameCallMcpTool", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BCon{"K.BagInvalid", BTNil{}}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTOne{Sp{1n}, BVar{"tmatch"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_invalid_raw_bag_rejected:
  {show_bend(bend_invalid_raw_bag_rejected()) == "law invalid_raw_bag_rejected:\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagInvalid{}, ab, agree, tmatch) == False{} : Bool}" : String}
def text_bend_invalid_raw_bag_rejected():
  {==}

law reads_bend_invalid_raw_bag_rejected:
  {is_bend_law(bend_invalid_raw_bag_rejected()) == True{} : Bool}
def reads_bend_invalid_raw_bag_rejected():
  {==}

law from_rattle_invalid_raw_bag_rejected:
  for +ops: Ops
  for proved: says_rt(ops, rt_invalid_raw_bag_rejected(), Nil{}, True{})
  says_bend(ops, bend_invalid_raw_bag_rejected(), False{})
def from_rattle_invalid_raw_bag_rejected(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_invalid_raw_bag_rejected:
  for +ops: Ops
  for given: says_bend(ops, bend_invalid_raw_bag_rejected(), True{})
  says_rt(ops, rt_invalid_raw_bag_rejected(), Nil{}, False{})
def to_rattle_invalid_raw_bag_rejected(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_invalid_raw_bag_rejected:
  for proved: says_rt(real_ops(), rt_invalid_raw_bag_rejected(), Nil{}, True{})
  for tk: K.TitleKind
  for ck: K.CallKind
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagInvalid{}, ab, agree, tmatch) == False{} : Bool}
def real_from_rattle_invalid_raw_bag_rejected(proved, tk, ck, ab, agree, tmatch):
  from_rattle_invalid_raw_bag_rejected(real_ops(), proved, tk, ck, ab, agree, tmatch)

law real_to_rattle_invalid_raw_bag_rejected:
  for given: @tk: K.TitleKind -> @ck: K.CallKind -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagInvalid{}, ab, agree, tmatch) == False{} : Bool}
  says_rt(real_ops(), rt_invalid_raw_bag_rejected(), Nil{}, False{})
def real_to_rattle_invalid_raw_bag_rejected(given):
  to_rattle_invalid_raw_bag_rejected(real_ops(), tk => ck => ab => agree => tmatch => given(tk, ck, ab, agree, tmatch))

# --- disagreeing_bags_rejected ---
def rt_disagreeing_bags_rejected() -> RtLaw:
  RtLaw{"disagreeing_bags_rejected", None{}, LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["tmatch"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"resolve_bridge_target"}, Nm{"NameCallMcpTool"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"BagValidHost"}}, Nm{"BagValidHost"}}, Nm{"false"}}, Nm{"tmatch"}}, Nm{"false"}}}}}}}

law text_rt_disagreeing_bags_rejected:
  {show_rt(rt_disagreeing_bags_rejected()) == law_text(laws_in(laws_rt()), "disagreeing_bags_rejected") : String}
def text_rt_disagreeing_bags_rejected():
  {==}

law reads_rt_disagreeing_bags_rejected:
  {is_rt_law(rt_disagreeing_bags_rejected()) == True{} : Bool}
def reads_rt_disagreeing_bags_rejected():
  {==}

def bend_disagreeing_bags_rejected() -> BendLaw:
  BendLaw{"disagreeing_bags_rejected", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "tmatch", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_bridge_target", [], BTMore{Em{}, BCon{"K.NameCallMcpTool", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BCon{"K.BagValidHost", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BagValidHost", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BVar{"tmatch"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_disagreeing_bags_rejected:
  {show_bend(bend_disagreeing_bags_rejected()) == "law disagreeing_bags_rejected:\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for tmatch: Bool\n  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagValidHost{}, K.BagValidHost{}, False{}, tmatch) == False{} : Bool}" : String}
def text_bend_disagreeing_bags_rejected():
  {==}

law reads_bend_disagreeing_bags_rejected:
  {is_bend_law(bend_disagreeing_bags_rejected()) == True{} : Bool}
def reads_bend_disagreeing_bags_rejected():
  {==}

law from_rattle_disagreeing_bags_rejected:
  for +ops: Ops
  for proved: says_rt(ops, rt_disagreeing_bags_rejected(), Nil{}, True{})
  says_bend(ops, bend_disagreeing_bags_rejected(), False{})
def from_rattle_disagreeing_bags_rejected(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_disagreeing_bags_rejected:
  for +ops: Ops
  for given: says_bend(ops, bend_disagreeing_bags_rejected(), True{})
  says_rt(ops, rt_disagreeing_bags_rejected(), Nil{}, False{})
def to_rattle_disagreeing_bags_rejected(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_disagreeing_bags_rejected:
  for proved: says_rt(real_ops(), rt_disagreeing_bags_rejected(), Nil{}, True{})
  for tk: K.TitleKind
  for ck: K.CallKind
  for tmatch: Bool
  {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagValidHost{}, K.BagValidHost{}, False{}, tmatch) == False{} : Bool}
def real_from_rattle_disagreeing_bags_rejected(proved, tk, ck, tmatch):
  from_rattle_disagreeing_bags_rejected(real_ops(), proved, tk, ck, tmatch)

law real_to_rattle_disagreeing_bags_rejected:
  for given: @tk: K.TitleKind -> @ck: K.CallKind -> @tmatch: Bool -> {K.resolve_bridge_target(K.NameCallMcpTool{}, tk, ck, K.BagValidHost{}, K.BagValidHost{}, False{}, tmatch) == False{} : Bool}
  says_rt(real_ops(), rt_disagreeing_bags_rejected(), Nil{}, False{})
def real_to_rattle_disagreeing_bags_rejected(given):
  to_rattle_disagreeing_bags_rejected(real_ops(), tk => ck => tmatch => given(tk, ck, tmatch))

# --- tool_call_update_missing_bags_refused ---
def rt_tool_call_update_missing_bags_refused() -> RtLaw:
  RtLaw{"tool_call_update_missing_bags_refused", None{}, LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermProvider"}}, Nm{"UpdToolCallUpdate"}}, Nm{"StatActive"}}, Nm{"NameCallMcpTool"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"BagAbsent"}}, Nm{"BagAbsent"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardRefuseCancelAndAbort"}}}}}}}

law text_rt_tool_call_update_missing_bags_refused:
  {show_rt(rt_tool_call_update_missing_bags_refused()) == law_text(laws_in(laws_rt()), "tool_call_update_missing_bags_refused") : String}
def text_rt_tool_call_update_missing_bags_refused():
  {==}

law reads_rt_tool_call_update_missing_bags_refused:
  {is_rt_law(rt_tool_call_update_missing_bags_refused()) == True{} : Bool}
def reads_rt_tool_call_update_missing_bags_refused():
  {==}

def bend_tool_call_update_missing_bags_refused() -> BendLaw:
  BendLaw{"tool_call_update_missing_bags_refused", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BCon{"K.UpdToolCallUpdate", BTNil{}}, BTMore{Sp{1n}, BCon{"K.StatActive", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NameCallMcpTool", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardRefuseCancelAndAbort", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}

law text_bend_tool_call_update_missing_bags_refused:
  {show_bend(bend_tool_call_update_missing_bags_refused()) == "law tool_call_update_missing_bags_refused:\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatActive{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}" : String}
def text_bend_tool_call_update_missing_bags_refused():
  {==}

law reads_bend_tool_call_update_missing_bags_refused:
  {is_bend_law(bend_tool_call_update_missing_bags_refused()) == True{} : Bool}
def reads_bend_tool_call_update_missing_bags_refused():
  {==}

law from_rattle_tool_call_update_missing_bags_refused:
  for +ops: Ops
  for proved: says_rt(ops, rt_tool_call_update_missing_bags_refused(), Nil{}, True{})
  says_bend(ops, bend_tool_call_update_missing_bags_refused(), False{})
def from_rattle_tool_call_update_missing_bags_refused(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_tool_call_update_missing_bags_refused:
  for +ops: Ops
  for given: says_bend(ops, bend_tool_call_update_missing_bags_refused(), True{})
  says_rt(ops, rt_tool_call_update_missing_bags_refused(), Nil{}, False{})
def to_rattle_tool_call_update_missing_bags_refused(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_tool_call_update_missing_bags_refused:
  for proved: says_rt(real_ops(), rt_tool_call_update_missing_bags_refused(), Nil{}, True{})
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatActive{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def real_from_rattle_tool_call_update_missing_bags_refused(proved, tk, ck, agree, tmatch, allow_ok):
  from_rattle_tool_call_update_missing_bags_refused(real_ops(), proved, tk, ck, agree, tmatch, allow_ok)

law real_to_rattle_tool_call_update_missing_bags_refused:
  for given: @tk: K.TitleKind -> @ck: K.CallKind -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatActive{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
  says_rt(real_ops(), rt_tool_call_update_missing_bags_refused(), Nil{}, False{})
def real_to_rattle_tool_call_update_missing_bags_refused(given):
  to_rattle_tool_call_update_missing_bags_refused(real_ops(), tk => ck => agree => tmatch => allow_ok => given(tk, ck, agree, tmatch, allow_ok))

# --- provider_pending_call_mcp_tool_pre_bag_ignored ---
def rt_provider_pending_call_mcp_tool_pre_bag_ignored() -> RtLaw:
  RtLaw{"provider_pending_call_mcp_tool_pre_bag_ignored", None{}, LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermProvider"}}, Nm{"UpdToolCall"}}, Nm{"StatPending"}}, Nm{"NameCallMcpTool"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"BagAbsent"}}, Nm{"BagAbsent"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardIgnore"}}}}}}}

law text_rt_provider_pending_call_mcp_tool_pre_bag_ignored:
  {show_rt(rt_provider_pending_call_mcp_tool_pre_bag_ignored()) == law_text(laws_in(laws_rt()), "provider_pending_call_mcp_tool_pre_bag_ignored") : String}
def text_rt_provider_pending_call_mcp_tool_pre_bag_ignored():
  {==}

law reads_rt_provider_pending_call_mcp_tool_pre_bag_ignored:
  {is_rt_law(rt_provider_pending_call_mcp_tool_pre_bag_ignored()) == True{} : Bool}
def reads_rt_provider_pending_call_mcp_tool_pre_bag_ignored():
  {==}

def bend_provider_pending_call_mcp_tool_pre_bag_ignored() -> BendLaw:
  BendLaw{"provider_pending_call_mcp_tool_pre_bag_ignored", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BCon{"K.UpdToolCall", BTNil{}}, BTMore{Sp{1n}, BCon{"K.StatPending", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NameCallMcpTool", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardIgnore", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}

law text_bend_provider_pending_call_mcp_tool_pre_bag_ignored:
  {show_bend(bend_provider_pending_call_mcp_tool_pre_bag_ignored()) == "law provider_pending_call_mcp_tool_pre_bag_ignored:\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}" : String}
def text_bend_provider_pending_call_mcp_tool_pre_bag_ignored():
  {==}

law reads_bend_provider_pending_call_mcp_tool_pre_bag_ignored:
  {is_bend_law(bend_provider_pending_call_mcp_tool_pre_bag_ignored()) == True{} : Bool}
def reads_bend_provider_pending_call_mcp_tool_pre_bag_ignored():
  {==}

law from_rattle_provider_pending_call_mcp_tool_pre_bag_ignored:
  for +ops: Ops
  for proved: says_rt(ops, rt_provider_pending_call_mcp_tool_pre_bag_ignored(), Nil{}, True{})
  says_bend(ops, bend_provider_pending_call_mcp_tool_pre_bag_ignored(), False{})
def from_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_provider_pending_call_mcp_tool_pre_bag_ignored:
  for +ops: Ops
  for given: says_bend(ops, bend_provider_pending_call_mcp_tool_pre_bag_ignored(), True{})
  says_rt(ops, rt_provider_pending_call_mcp_tool_pre_bag_ignored(), Nil{}, False{})
def to_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_provider_pending_call_mcp_tool_pre_bag_ignored:
  for proved: says_rt(real_ops(), rt_provider_pending_call_mcp_tool_pre_bag_ignored(), Nil{}, True{})
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}
def real_from_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(proved, tk, ck, agree, tmatch, allow_ok):
  from_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(real_ops(), proved, tk, ck, agree, tmatch, allow_ok)

law real_to_rattle_provider_pending_call_mcp_tool_pre_bag_ignored:
  for given: @tk: K.TitleKind -> @ck: K.CallKind -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermProvider{}, K.UpdToolCall{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardIgnore{} : K.GuardVerdict}
  says_rt(real_ops(), rt_provider_pending_call_mcp_tool_pre_bag_ignored(), Nil{}, False{})
def real_to_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(given):
  to_rattle_provider_pending_call_mcp_tool_pre_bag_ignored(real_ops(), tk => ck => agree => tmatch => allow_ok => given(tk, ck, agree, tmatch, allow_ok))

# --- provider_pending_update_call_mcp_tool_missing_bags_refused ---
def rt_provider_pending_update_call_mcp_tool_missing_bags_refused() -> RtLaw:
  RtLaw{"provider_pending_update_call_mcp_tool_missing_bags_refused", None{}, LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermProvider"}}, Nm{"UpdToolCallUpdate"}}, Nm{"StatPending"}}, Nm{"NameCallMcpTool"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"BagAbsent"}}, Nm{"BagAbsent"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardRefuseCancel"}}}}}}}

law text_rt_provider_pending_update_call_mcp_tool_missing_bags_refused:
  {show_rt(rt_provider_pending_update_call_mcp_tool_missing_bags_refused()) == law_text(laws_in(laws_rt()), "provider_pending_update_call_mcp_tool_missing_bags_refused") : String}
def text_rt_provider_pending_update_call_mcp_tool_missing_bags_refused():
  {==}

law reads_rt_provider_pending_update_call_mcp_tool_missing_bags_refused:
  {is_rt_law(rt_provider_pending_update_call_mcp_tool_missing_bags_refused()) == True{} : Bool}
def reads_rt_provider_pending_update_call_mcp_tool_missing_bags_refused():
  {==}

def bend_provider_pending_update_call_mcp_tool_missing_bags_refused() -> BendLaw:
  BendLaw{"provider_pending_update_call_mcp_tool_missing_bags_refused", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BCon{"K.UpdToolCallUpdate", BTNil{}}, BTMore{Sp{1n}, BCon{"K.StatPending", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NameCallMcpTool", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BagAbsent", BTNil{}}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardRefuseCancel", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}

law text_bend_provider_pending_update_call_mcp_tool_missing_bags_refused:
  {show_bend(bend_provider_pending_update_call_mcp_tool_missing_bags_refused()) == "law provider_pending_update_call_mcp_tool_missing_bags_refused:\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancel{} : K.GuardVerdict}" : String}
def text_bend_provider_pending_update_call_mcp_tool_missing_bags_refused():
  {==}

law reads_bend_provider_pending_update_call_mcp_tool_missing_bags_refused:
  {is_bend_law(bend_provider_pending_update_call_mcp_tool_missing_bags_refused()) == True{} : Bool}
def reads_bend_provider_pending_update_call_mcp_tool_missing_bags_refused():
  {==}

law from_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused:
  for +ops: Ops
  for proved: says_rt(ops, rt_provider_pending_update_call_mcp_tool_missing_bags_refused(), Nil{}, True{})
  says_bend(ops, bend_provider_pending_update_call_mcp_tool_missing_bags_refused(), False{})
def from_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused:
  for +ops: Ops
  for given: says_bend(ops, bend_provider_pending_update_call_mcp_tool_missing_bags_refused(), True{})
  says_rt(ops, rt_provider_pending_update_call_mcp_tool_missing_bags_refused(), Nil{}, False{})
def to_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused:
  for proved: says_rt(real_ops(), rt_provider_pending_update_call_mcp_tool_missing_bags_refused(), Nil{}, True{})
  for tk: K.TitleKind
  for ck: K.CallKind
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancel{} : K.GuardVerdict}
def real_from_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(proved, tk, ck, agree, tmatch, allow_ok):
  from_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(real_ops(), proved, tk, ck, agree, tmatch, allow_ok)

law real_to_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused:
  for given: @tk: K.TitleKind -> @ck: K.CallKind -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermProvider{}, K.UpdToolCallUpdate{}, K.StatPending{}, K.NameCallMcpTool{}, tk, ck, K.BagAbsent{}, K.BagAbsent{}, agree, tmatch, allow_ok) == K.GuardRefuseCancel{} : K.GuardVerdict}
  says_rt(real_ops(), rt_provider_pending_update_call_mcp_tool_missing_bags_refused(), Nil{}, False{})
def real_to_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(given):
  to_rattle_provider_pending_update_call_mcp_tool_missing_bags_refused(real_ops(), tk => ck => agree => tmatch => allow_ok => given(tk, ck, agree, tmatch, allow_ok))

# --- non_bridge_other_builtin_refused ---
def rt_non_bridge_other_builtin_refused() -> RtLaw:
  RtLaw{"non_bridge_other_builtin_refused", None{}, LFor{["upd"], "UpdateKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermProvider"}}, Nm{"upd"}}, Nm{"StatActive"}}, Nm{"NameOther"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardRefuseCancelAndAbort"}}}}}}}}}

law text_rt_non_bridge_other_builtin_refused:
  {show_rt(rt_non_bridge_other_builtin_refused()) == law_text(laws_in(laws_rt()), "non_bridge_other_builtin_refused") : String}
def text_rt_non_bridge_other_builtin_refused():
  {==}

law reads_rt_non_bridge_other_builtin_refused:
  {is_rt_law(rt_non_bridge_other_builtin_refused()) == True{} : Bool}
def reads_rt_non_bridge_other_builtin_refused():
  {==}

def bend_non_bridge_other_builtin_refused() -> BendLaw:
  BendLaw{"non_bridge_other_builtin_refused", BLawForVal{BQ1{}, "upd", "K.UpdateKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BVar{"upd"}, BTMore{Sp{1n}, BCon{"K.StatActive", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NameOther", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardRefuseCancelAndAbort", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}}}}

law text_bend_non_bridge_other_builtin_refused:
  {show_bend(bend_non_bridge_other_builtin_refused()) == "law non_bridge_other_builtin_refused:\n  for upd: K.UpdateKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameOther{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}" : String}
def text_bend_non_bridge_other_builtin_refused():
  {==}

law reads_bend_non_bridge_other_builtin_refused:
  {is_bend_law(bend_non_bridge_other_builtin_refused()) == True{} : Bool}
def reads_bend_non_bridge_other_builtin_refused():
  {==}

law from_rattle_non_bridge_other_builtin_refused:
  for +ops: Ops
  for proved: says_rt(ops, rt_non_bridge_other_builtin_refused(), Nil{}, True{})
  says_bend(ops, bend_non_bridge_other_builtin_refused(), False{})
def from_rattle_non_bridge_other_builtin_refused(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => proved(v0, v1, v2, v3, v4, v5, v6, v7)

law to_rattle_non_bridge_other_builtin_refused:
  for +ops: Ops
  for given: says_bend(ops, bend_non_bridge_other_builtin_refused(), True{})
  says_rt(ops, rt_non_bridge_other_builtin_refused(), Nil{}, False{})
def to_rattle_non_bridge_other_builtin_refused(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => given(v0, v1, v2, v3, v4, v5, v6, v7)

law real_from_rattle_non_bridge_other_builtin_refused:
  for proved: says_rt(real_ops(), rt_non_bridge_other_builtin_refused(), Nil{}, True{})
  for upd: K.UpdateKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameOther{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
def real_from_rattle_non_bridge_other_builtin_refused(proved, upd, tk, ck, rb, ab, agree, tmatch, allow_ok):
  from_rattle_non_bridge_other_builtin_refused(real_ops(), proved, upd, tk, ck, rb, ab, agree, tmatch, allow_ok)

law real_to_rattle_non_bridge_other_builtin_refused:
  for given: @upd: K.UpdateKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameOther{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardRefuseCancelAndAbort{} : K.GuardVerdict}
  says_rt(real_ops(), rt_non_bridge_other_builtin_refused(), Nil{}, False{})
def real_to_rattle_non_bridge_other_builtin_refused(given):
  to_rattle_non_bridge_other_builtin_refused(real_ops(), upd => tk => ck => rb => ab => agree => tmatch => allow_ok => given(upd, tk, ck, rb, ab, agree, tmatch, allow_ok))

# --- harmless_builtin_allowed_in_provider ---
def rt_harmless_builtin_allowed_in_provider() -> RtLaw:
  RtLaw{"harmless_builtin_allowed_in_provider", None{}, LFor{["upd"], "UpdateKind", LFor{["tk"], "TitleKind", LFor{["ck"], "CallKind", LFor{["rb", "ab"], "BagValidity", LFor{["agree", "tmatch", "allow_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"guard_tool_update"}, Nm{"PermProvider"}}, Nm{"upd"}}, Nm{"StatActive"}}, Nm{"NameHarmlessBuiltin"}}, Nm{"tk"}}, Nm{"ck"}}, Nm{"rb"}}, Nm{"ab"}}, Nm{"agree"}}, Nm{"tmatch"}}, Nm{"allow_ok"}}, Nm{"GuardAllow"}}}}}}}}}

law text_rt_harmless_builtin_allowed_in_provider:
  {show_rt(rt_harmless_builtin_allowed_in_provider()) == law_text(laws_in(laws_rt()), "harmless_builtin_allowed_in_provider") : String}
def text_rt_harmless_builtin_allowed_in_provider():
  {==}

law reads_rt_harmless_builtin_allowed_in_provider:
  {is_rt_law(rt_harmless_builtin_allowed_in_provider()) == True{} : Bool}
def reads_rt_harmless_builtin_allowed_in_provider():
  {==}

def bend_harmless_builtin_allowed_in_provider() -> BendLaw:
  BendLaw{"harmless_builtin_allowed_in_provider", BLawForVal{BQ1{}, "upd", "K.UpdateKind", BLawForVal{BQ1{}, "tk", "K.TitleKind", BLawForVal{BQ1{}, "ck", "K.CallKind", BLawForVal{BQ1{}, "rb", "K.BagValidity", BLawForVal{BQ1{}, "ab", "K.BagValidity", BLawForVal{BQ1{}, "agree", "Bool", BLawForVal{BQ1{}, "tmatch", "Bool", BLawForVal{BQ1{}, "allow_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.guard_tool_update", [], BTMore{Em{}, BCon{"K.PermProvider", BTNil{}}, BTMore{Sp{1n}, BVar{"upd"}, BTMore{Sp{1n}, BCon{"K.StatActive", BTNil{}}, BTMore{Sp{1n}, BCon{"K.NameHarmlessBuiltin", BTNil{}}, BTMore{Sp{1n}, BVar{"tk"}, BTMore{Sp{1n}, BVar{"ck"}, BTMore{Sp{1n}, BVar{"rb"}, BTMore{Sp{1n}, BVar{"ab"}, BTMore{Sp{1n}, BVar{"agree"}, BTMore{Sp{1n}, BVar{"tmatch"}, BTOne{Sp{1n}, BVar{"allow_ok"}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GuardAllow", BTNil{}}, Sp{1n}, Sp{1n}, "K.GuardVerdict", Em{}}}}}}}}}}}}

law text_bend_harmless_builtin_allowed_in_provider:
  {show_bend(bend_harmless_builtin_allowed_in_provider()) == "law harmless_builtin_allowed_in_provider:\n  for upd: K.UpdateKind\n  for tk: K.TitleKind\n  for ck: K.CallKind\n  for rb: K.BagValidity\n  for ab: K.BagValidity\n  for agree: Bool\n  for tmatch: Bool\n  for allow_ok: Bool\n  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameHarmlessBuiltin{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardAllow{} : K.GuardVerdict}" : String}
def text_bend_harmless_builtin_allowed_in_provider():
  {==}

law reads_bend_harmless_builtin_allowed_in_provider:
  {is_bend_law(bend_harmless_builtin_allowed_in_provider()) == True{} : Bool}
def reads_bend_harmless_builtin_allowed_in_provider():
  {==}

law from_rattle_harmless_builtin_allowed_in_provider:
  for +ops: Ops
  for proved: says_rt(ops, rt_harmless_builtin_allowed_in_provider(), Nil{}, True{})
  says_bend(ops, bend_harmless_builtin_allowed_in_provider(), False{})
def from_rattle_harmless_builtin_allowed_in_provider(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => proved(v0, v1, v2, v3, v4, v5, v6, v7)

law to_rattle_harmless_builtin_allowed_in_provider:
  for +ops: Ops
  for given: says_bend(ops, bend_harmless_builtin_allowed_in_provider(), True{})
  says_rt(ops, rt_harmless_builtin_allowed_in_provider(), Nil{}, False{})
def to_rattle_harmless_builtin_allowed_in_provider(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => given(v0, v1, v2, v3, v4, v5, v6, v7)

law real_from_rattle_harmless_builtin_allowed_in_provider:
  for proved: says_rt(real_ops(), rt_harmless_builtin_allowed_in_provider(), Nil{}, True{})
  for upd: K.UpdateKind
  for tk: K.TitleKind
  for ck: K.CallKind
  for rb: K.BagValidity
  for ab: K.BagValidity
  for agree: Bool
  for tmatch: Bool
  for allow_ok: Bool
  {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameHarmlessBuiltin{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardAllow{} : K.GuardVerdict}
def real_from_rattle_harmless_builtin_allowed_in_provider(proved, upd, tk, ck, rb, ab, agree, tmatch, allow_ok):
  from_rattle_harmless_builtin_allowed_in_provider(real_ops(), proved, upd, tk, ck, rb, ab, agree, tmatch, allow_ok)

law real_to_rattle_harmless_builtin_allowed_in_provider:
  for given: @upd: K.UpdateKind -> @tk: K.TitleKind -> @ck: K.CallKind -> @rb: K.BagValidity -> @ab: K.BagValidity -> @agree: Bool -> @tmatch: Bool -> @allow_ok: Bool -> {K.guard_tool_update(K.PermProvider{}, upd, K.StatActive{}, K.NameHarmlessBuiltin{}, tk, ck, rb, ab, agree, tmatch, allow_ok) == K.GuardAllow{} : K.GuardVerdict}
  says_rt(real_ops(), rt_harmless_builtin_allowed_in_provider(), Nil{}, False{})
def real_to_rattle_harmless_builtin_allowed_in_provider(given):
  to_rattle_harmless_builtin_allowed_in_provider(real_ops(), upd => tk => ck => rb => ab => agree => tmatch => allow_ok => given(upd, tk, ck, rb, ab, agree, tmatch, allow_ok))

