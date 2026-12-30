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
  T_ConfigSource{}
  T_TriFlag{}
  T_EnvBoolParse{}
  T_AuthKind{}
  T_AuthSetting{}
  T_DenyCode{}
  T_GateVerdict{}
  T_ProviderOp{}
  T_CacheAction{}
  T_ModelRefreshSource{}
  T_ExeSlot{}
  T_ExeDecision{}
  T_ResumeSetting{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_ConfigSource{}: K.ConfigSource
    case T_TriFlag{}: K.TriFlag
    case T_EnvBoolParse{}: K.EnvBoolParse
    case T_AuthKind{}: K.AuthKind
    case T_AuthSetting{}: K.AuthSetting
    case T_DenyCode{}: K.DenyCode
    case T_GateVerdict{}: K.GateVerdict
    case T_ProviderOp{}: K.ProviderOp
    case T_CacheAction{}: K.CacheAction
    case T_ModelRefreshSource{}: K.ModelRefreshSource
    case T_ExeSlot{}: K.ExeSlot
    case T_ExeDecision{}: K.ExeDecision
    case T_ResumeSetting{}: K.ResumeSetting

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_ConfigSource{}: K.ConfigSource
    case T_TriFlag{}: K.TriFlag
    case T_EnvBoolParse{}: K.EnvBoolParse
    case T_AuthKind{}: K.AuthKind
    case T_AuthSetting{}: K.AuthSetting
    case T_DenyCode{}: K.DenyCode
    case T_GateVerdict{}: K.GateVerdict
    case T_ProviderOp{}: K.ProviderOp
    case T_CacheAction{}: K.CacheAction
    case T_ModelRefreshSource{}: K.ModelRefreshSource
    case T_ExeSlot{}: K.ExeSlot
    case T_ExeDecision{}: K.ExeDecision
    case T_ResumeSetting{}: K.ResumeSetting

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_ConfigSource{}: "ConfigSource"
    case T_TriFlag{}: "TriFlag"
    case T_EnvBoolParse{}: "EnvBoolParse"
    case T_AuthKind{}: "AuthKind"
    case T_AuthSetting{}: "AuthSetting"
    case T_DenyCode{}: "DenyCode"
    case T_GateVerdict{}: "GateVerdict"
    case T_ProviderOp{}: "ProviderOp"
    case T_CacheAction{}: "CacheAction"
    case T_ModelRefreshSource{}: "ModelRefreshSource"
    case T_ExeSlot{}: "ExeSlot"
    case T_ExeDecision{}: "ExeDecision"
    case T_ResumeSetting{}: "ResumeSetting"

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

def c_NoConfig(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ConfigSource{}, K.NoConfig{}}
    case _: Bad{}

def c_JsoncConfig(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ConfigSource{}, K.JsoncConfig{}}
    case _: Bad{}

def c_JsonConfig(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ConfigSource{}, K.JsonConfig{}}
    case _: Bad{}

def c_FlagUnset(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TriFlag{}, K.FlagUnset{}}
    case _: Bad{}

def c_FlagOn(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TriFlag{}, K.FlagOn{}}
    case _: Bad{}

def c_FlagOff(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_TriFlag{}, K.FlagOff{}}
    case _: Bad{}

def c_EnvAbsent(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvBoolParse{}, K.EnvAbsent{}}
    case _: Bad{}

def c_EnvTrue(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvBoolParse{}, K.EnvTrue{}}
    case _: Bad{}

def c_EnvFalse(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvBoolParse{}, K.EnvFalse{}}
    case _: Bad{}

def c_EnvGarbage(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_EnvBoolParse{}, K.EnvGarbage{}}
    case _: Bad{}

def c_GeminiKey(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthKind{}, K.GeminiKey{}}
    case _: Bad{}

def c_AgentPlatform(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthKind{}, K.AgentPlatform{}}
    case _: Bad{}

def c_OauthPersonal(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthKind{}, K.OauthPersonal{}}
    case _: Bad{}

def c_OauthBusiness(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthKind{}, K.OauthBusiness{}}
    case _: Bad{}

def c_AuthUnset(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthSetting{}, K.AuthUnset{}}
    case _: Bad{}

def c_AuthValid(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_AuthKind{}, +a0}, Nil{}}: Ok{T_AuthSetting{}, K.AuthValid{a0}}
    case _: Bad{}

def c_AuthInvalid(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_AuthSetting{}, K.AuthInvalid{}}
    case _: Bad{}

def c_DenyNone(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DenyCode{}, K.DenyNone{}}
    case _: Bad{}

def c_DenyInvalidAuth(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DenyCode{}, K.DenyInvalidAuth{}}
    case _: Bad{}

def c_DenyDisabled(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DenyCode{}, K.DenyDisabled{}}
    case _: Bad{}

def c_DenyNotOptedIn(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DenyCode{}, K.DenyNotOptedIn{}}
    case _: Bad{}

def c_DenyEnvGarbage(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_DenyCode{}, K.DenyEnvGarbage{}}
    case _: Bad{}

def c_GateAllow(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_AuthKind{}, +a0}, Nil{}}: Ok{T_GateVerdict{}, K.GateAllow{a0}}
    case _: Bad{}

def c_GateDeny(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_DenyCode{}, +a0}, Nil{}}: Ok{T_GateVerdict{}, K.GateDeny{a0}}
    case _: Bad{}

def c_OpAvailability(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpAvailability{}}
    case _: Bad{}

def c_OpAuthCheck(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpAuthCheck{}}
    case _: Bad{}

def c_OpResolveAmbient(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpResolveAmbient{}}
    case _: Bad{}

def c_OpLogin(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpLogin{}}
    case _: Bad{}

def c_OpRefreshToken(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpRefreshToken{}}
    case _: Bad{}

def c_OpRefreshModels(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpRefreshModels{}}
    case _: Bad{}

def c_OpFallback(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpFallback{}}
    case _: Bad{}

def c_OpStream(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ProviderOp{}, K.OpStream{}}
    case _: Bad{}

def c_UseCached(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CacheAction{}, K.UseCached{}}
    case _: Bad{}

def c_RunProbe(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_CacheAction{}, K.RunProbe{}}
    case _: Bad{}

def c_RefreshUseProbed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ModelRefreshSource{}, K.RefreshUseProbed{}}
    case _: Bad{}

def c_RefreshUseDisk(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ModelRefreshSource{}, K.RefreshUseDisk{}}
    case _: Bad{}

def c_RefreshRunProbe(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ModelRefreshSource{}, K.RefreshRunProbe{}}
    case _: Bad{}

def c_RefreshUseStatic(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ModelRefreshSource{}, K.RefreshUseStatic{}}
    case _: Bad{}

def c_ExeMissing(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeSlot{}, K.ExeMissing{}}
    case _: Bad{}

def c_ExePresent(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeSlot{}, K.ExePresent{}}
    case _: Bad{}

def c_ExeNotExecutable(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeSlot{}, K.ExeNotExecutable{}}
    case _: Bad{}

def c_ExeUseEnv(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeDecision{}, K.ExeUseEnv{}}
    case _: Bad{}

def c_ExeUseSetting(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeDecision{}, K.ExeUseSetting{}}
    case _: Bad{}

def c_ExeSearchPath(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeDecision{}, K.ExeSearchPath{}}
    case _: Bad{}

def c_ExeFailClosed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ExeDecision{}, K.ExeFailClosed{}}
    case _: Bad{}

def c_ResumeAuto(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ResumeSetting{}, K.ResumeAuto{}}
    case _: Bad{}

def c_ResumeOff(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ResumeSetting{}, K.ResumeOff{}}
    case _: Bad{}

def f_resolve_global_source(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Nil{}}}: Ok{T_ConfigSource{}, K.resolve_global_source(a0, a1)}
    case _: Bad{}

def f_merge_env_enabled(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TriFlag{}, +a0}, Con{Ok{T_EnvBoolParse{}, +a1}, Nil{}}}: Ok{T_TriFlag{}, K.merge_env_enabled(a0, a1)}
    case _: Bad{}

def f_merge_auth_setting(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_AuthSetting{}, +a0}, Con{Ok{T_AuthSetting{}, +a1}, Nil{}}}: Ok{T_AuthSetting{}, K.merge_auth_setting(a0, a1)}
    case _: Bad{}

def f_effective_auth_kind(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_AuthSetting{}, +a0}, Nil{}}: Ok{T_AuthKind{}, K.effective_auth_kind(a0)}
    case _: Bad{}

def f_gate_with_kind(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_AuthKind{}, +a0}, Con{Ok{T_EnvBoolParse{}, +a1}, Con{Ok{T_TriFlag{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_GateVerdict{}, K.gate_with_kind(a0, a1, a2, a3)}
    case _: Bad{}

def f_decide_provider_gate(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ProviderOp{}, +a0}, Con{Ok{T_AuthSetting{}, +a1}, Con{Ok{T_TriFlag{}, +a2}, Con{Ok{T_EnvBoolParse{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{T_GateVerdict{}, K.decide_provider_gate(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_decide_subscription_enabled(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_TriFlag{}, +a0}, Con{Ok{T_EnvBoolParse{}, +a1}, Con{Ok{T_AuthSetting{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_TriFlag{}, +a4}, Con{Ok{T_EnvBoolParse{}, +a5}, Nil{}}}}}}}: Ok{Boo{}, K.decide_subscription_enabled(a0, a1, a2, a3, a4, a5)}
    case _: Bad{}

def f_decide_cache_action(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Num{}, +a3}, Con{Ok{Num{}, +a4}, Con{Ok{Num{}, +a5}, Nil{}}}}}}}: Ok{T_CacheAction{}, K.decide_cache_action(a0, a1, a2, a3, a4, a5)}
    case _: Bad{}

def f_model_cache_meta_matches(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Nil{}}}}}}}}: Ok{Boo{}, K.model_cache_meta_matches(a0, a1, a2, a3, a4, a5, a6)}
    case _: Bad{}

def f_decide_model_cache_action(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Con{Ok{Boo{}, +a8}, Con{Ok{Num{}, +a9}, Con{Ok{Num{}, +a10}, Con{Ok{Num{}, +a11}, Nil{}}}}}}}}}}}}}: Ok{T_CacheAction{}, K.decide_model_cache_action(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)}
    case _: Bad{}

def f_decide_model_refresh_source(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_CacheAction{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Num{}, +a7}, Con{Ok{Num{}, +a8}, Nil{}}}}}}}}}}: Ok{T_ModelRefreshSource{}, K.decide_model_refresh_source(a0, a1, a2, a3, a4, a5, a6, a7, a8)}
    case _: Bad{}

def f_decide_executable(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ExeSlot{}, +a0}, Con{Ok{T_ExeSlot{}, +a1}, Nil{}}}: Ok{T_ExeDecision{}, K.decide_executable(a0, a1)}
    case _: Bad{}

def f_should_resume_conversation(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ResumeSetting{}, +a0}, Con{Ok{Boo{}, +a1}, Nil{}}}: Ok{Boo{}, K.should_resume_conversation(a0, a1)}
    case _: Bad{}

def f_is_gate_allow(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_GateVerdict{}, +a0}, Nil{}}: Ok{Boo{}, L.is_gate_allow(a0)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_ConfigSource{}, x}, Con{Ok{T_ConfigSource{}, y}, Nil{}}}}: Ok{T_ConfigSource{}, Bool.pick(K.ConfigSource, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_TriFlag{}, x}, Con{Ok{T_TriFlag{}, y}, Nil{}}}}: Ok{T_TriFlag{}, Bool.pick(K.TriFlag, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_EnvBoolParse{}, x}, Con{Ok{T_EnvBoolParse{}, y}, Nil{}}}}: Ok{T_EnvBoolParse{}, Bool.pick(K.EnvBoolParse, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_AuthKind{}, x}, Con{Ok{T_AuthKind{}, y}, Nil{}}}}: Ok{T_AuthKind{}, Bool.pick(K.AuthKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_AuthSetting{}, x}, Con{Ok{T_AuthSetting{}, y}, Nil{}}}}: Ok{T_AuthSetting{}, Bool.pick(K.AuthSetting, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_DenyCode{}, x}, Con{Ok{T_DenyCode{}, y}, Nil{}}}}: Ok{T_DenyCode{}, Bool.pick(K.DenyCode, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_GateVerdict{}, x}, Con{Ok{T_GateVerdict{}, y}, Nil{}}}}: Ok{T_GateVerdict{}, Bool.pick(K.GateVerdict, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ProviderOp{}, x}, Con{Ok{T_ProviderOp{}, y}, Nil{}}}}: Ok{T_ProviderOp{}, Bool.pick(K.ProviderOp, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_CacheAction{}, x}, Con{Ok{T_CacheAction{}, y}, Nil{}}}}: Ok{T_CacheAction{}, Bool.pick(K.CacheAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ModelRefreshSource{}, x}, Con{Ok{T_ModelRefreshSource{}, y}, Nil{}}}}: Ok{T_ModelRefreshSource{}, Bool.pick(K.ModelRefreshSource, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ExeSlot{}, x}, Con{Ok{T_ExeSlot{}, y}, Nil{}}}}: Ok{T_ExeSlot{}, Bool.pick(K.ExeSlot, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ExeDecision{}, x}, Con{Ok{T_ExeDecision{}, y}, Nil{}}}}: Ok{T_ExeDecision{}, Bool.pick(K.ExeDecision, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ResumeSetting{}, x}, Con{Ok{T_ResumeSetting{}, y}, Nil{}}}}: Ok{T_ResumeSetting{}, Bool.pick(K.ResumeSetting, c, x, y)}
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

def name_t_n_4(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "thUnset"), _ => c_AuthUnset(xs), _ => lazy_val(String.eq(s, "thValid"), _ => c_AuthValid(xs), _ => lazy_val(String.eq(s, "thInvalid"), _ => c_AuthInvalid(xs), _ => Bad{})))

def name_t_go_3(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 117), _ => lazy_val(U32.is_eq(c, 103), _ => lazy_val(String.eq(r, "entPlatform"), _ => c_AgentPlatform(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 117), _ => name_t_n_4(xs, r), _ => Bad{}))

def name_t_n_2(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_3(xs, c, r)

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "one"), _ => c_DenyNone(xs), _ => lazy_val(String.eq(s, "otOptedIn"), _ => c_DenyNotOptedIn(xs), _ => Bad{}))

def name_t_go_12(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 73), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "isabled"), _ => c_DenyDisabled(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 69), _ => lazy_val(String.eq(r, "nvGarbage"), _ => c_DenyEnvGarbage(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "nvalidAuth"), _ => c_DenyInvalidAuth(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 78), _ => name_t_n_13(xs, r), _ => Bad{})))

def name_t_n_11(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_12(xs, c, r)

def name_t_go_10(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 121), _ => name_t_n_11(xs, r), _ => Bad{})

def name_t_n_9(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_10(xs, c, r)

def name_t_go_8(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 110), _ => name_t_n_9(xs, r), _ => Bad{})

def name_t_n_7(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_8(xs, c, r)

def name_t_go_6(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_7(xs, r), _ => Bad{})

def name_t_n_5(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_6(xs, c, r)

def name_t_go_19(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "bsent"), _ => c_EnvAbsent(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "alse"), _ => c_EnvFalse(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 71), _ => lazy_val(String.eq(r, "arbage"), _ => c_EnvGarbage(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => lazy_val(String.eq(r, "rue"), _ => c_EnvTrue(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_go_17(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 118), _ => name_t_n_18(xs, r), _ => Bad{})

def name_t_n_16(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_17(xs, c, r)

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "seEnv"), _ => c_ExeUseEnv(xs), _ => lazy_val(String.eq(s, "seSetting"), _ => c_ExeUseSetting(xs), _ => Bad{}))

def name_t_go_23(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "ailClosed"), _ => c_ExeFailClosed(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 77), _ => lazy_val(String.eq(r, "issing"), _ => c_ExeMissing(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "otExecutable"), _ => c_ExeNotExecutable(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "resent"), _ => c_ExePresent(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "earchPath"), _ => c_ExeSearchPath(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 85), _ => name_t_n_24(xs, r), _ => Bad{}))))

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

def name_t_go_15(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 120), _ => lazy_val(U32.is_eq(c, 110), _ => name_t_n_16(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 120), _ => name_t_n_20(xs, r), _ => Bad{}))

def name_t_n_14(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_15(xs, c, r)

def name_t_n_25(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "lagUnset"), _ => c_FlagUnset(xs), _ => lazy_val(String.eq(s, "lagOn"), _ => c_FlagOn(xs), _ => lazy_val(String.eq(s, "lagOff"), _ => c_FlagOff(xs), _ => Bad{})))

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eminiKey"), _ => c_GeminiKey(xs), _ => lazy_val(String.eq(s, "ateAllow"), _ => c_GateAllow(xs), _ => lazy_val(String.eq(s, "ateDeny"), _ => c_GateDeny(xs), _ => Bad{})))

def name_t_n_27(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "soncConfig"), _ => c_JsoncConfig(xs), _ => lazy_val(String.eq(s, "sonConfig"), _ => c_JsonConfig(xs), _ => Bad{}))

def name_t_n_30(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "uthPersonal"), _ => c_OauthPersonal(xs), _ => lazy_val(String.eq(s, "uthBusiness"), _ => c_OauthBusiness(xs), _ => Bad{}))

def name_t_n_33(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "vailability"), _ => c_OpAvailability(xs), _ => lazy_val(String.eq(s, "uthCheck"), _ => c_OpAuthCheck(xs), _ => Bad{}))

def name_t_n_34(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "esolveAmbient"), _ => c_OpResolveAmbient(xs), _ => lazy_val(String.eq(s, "efreshToken"), _ => c_OpRefreshToken(xs), _ => lazy_val(String.eq(s, "efreshModels"), _ => c_OpRefreshModels(xs), _ => Bad{})))

def name_t_go_32(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 76), _ => lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_33(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "allback"), _ => c_OpFallback(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 76), _ => lazy_val(String.eq(r, "ogin"), _ => c_OpLogin(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_34(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "tream"), _ => c_OpStream(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_31(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_32(xs, c, r)

def name_t_go_29(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_eq(c, 97), _ => name_t_n_30(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 112), _ => name_t_n_31(xs, r), _ => Bad{}))

def name_t_n_28(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_29(xs, c, r)

def name_t_n_49(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "seProbed"), _ => c_RefreshUseProbed(xs), _ => lazy_val(String.eq(s, "seDisk"), _ => c_RefreshUseDisk(xs), _ => lazy_val(String.eq(s, "seStatic"), _ => c_RefreshUseStatic(xs), _ => Bad{})))

def name_t_go_48(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_eq(c, 82), _ => lazy_val(String.eq(r, "unProbe"), _ => c_RefreshRunProbe(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 85), _ => name_t_n_49(xs, r), _ => Bad{}))

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_48(xs, c, r)

def name_t_go_46(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 104), _ => name_t_n_47(xs, r), _ => Bad{})

def name_t_n_45(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_46(xs, c, r)

def name_t_go_44(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 115), _ => name_t_n_45(xs, r), _ => Bad{})

def name_t_n_43(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_44(xs, c, r)

def name_t_go_42(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_43(xs, r), _ => Bad{})

def name_t_n_41(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_42(xs, c, r)

def name_t_go_40(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_41(xs, r), _ => Bad{})

def name_t_n_39(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_40(xs, c, r)

def name_t_n_50(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "umeAuto"), _ => c_ResumeAuto(xs), _ => lazy_val(String.eq(s, "umeOff"), _ => c_ResumeOff(xs), _ => Bad{}))

def name_t_go_38(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 102), _ => name_t_n_39(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_50(xs, r), _ => Bad{}))

def name_t_n_37(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_38(xs, c, r)

def name_t_go_36(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 117), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_37(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 117), _ => lazy_val(String.eq(r, "nProbe"), _ => c_RunProbe(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_35(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_36(xs, c, r)

def name_t_n_51(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "it_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "it_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "it_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_n_66(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "odel_cache_action"), _ => f_decide_model_cache_action(xs), _ => lazy_val(String.eq(s, "odel_refresh_source"), _ => f_decide_model_refresh_source(xs), _ => Bad{}))

def name_t_go_65(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "ache_action"), _ => f_decide_cache_action(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "xecutable"), _ => f_decide_executable(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_66(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_eq(c, 112), _ => lazy_val(String.eq(r, "rovider_gate"), _ => f_decide_provider_gate(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 115), _ => lazy_val(String.eq(r, "ubscription_enabled"), _ => f_decide_subscription_enabled(xs), _ => Bad{}), _ => Bad{}))))

def name_t_n_64(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_65(xs, c, r)

def name_t_go_63(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_64(xs, r), _ => Bad{})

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
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_60(xs, r), _ => Bad{})

def name_t_n_58(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_59(xs, c, r)

def name_t_go_57(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_58(xs, r), _ => Bad{})

def name_t_n_56(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_57(xs, c, r)

def name_t_go_55(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_56(xs, r), _ => Bad{})

def name_t_n_54(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_55(xs, c, r)

def name_t_go_53(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_54(xs, r), _ => Bad{})

def name_t_n_52(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_53(xs, c, r)

def name_t_n_67(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ffective_auth_kind"), _ => f_effective_auth_kind(xs), _ => lazy_val(String.eq(s, "qb"), _ => p_eqb(xs), _ => Bad{}))

def name_t_n_68(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{}))

def name_t_n_71(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "rge_env_enabled"), _ => f_merge_env_enabled(xs), _ => lazy_val(String.eq(s, "rge_auth_setting"), _ => f_merge_auth_setting(xs), _ => Bad{}))

def name_t_go_70(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 97), _ => lazy_val(String.eq(r, "x"), _ => p_max(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_71(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 105), _ => lazy_val(String.eq(r, "n"), _ => p_min(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "del_cache_meta_matches"), _ => f_model_cache_meta_matches(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_69(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_70(xs, c, r)

def name_t_n_72(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "uc"), _ => c_suc(xs), _ => lazy_val(String.eq(s, "hould_resume_conversation"), _ => f_should_resume_conversation(xs), _ => Bad{}))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 100), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_lt(c, 68), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_eq(c, 68), _ => name_t_n_5(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 69), _ => name_t_n_14(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_eq(c, 70), _ => name_t_n_25(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 74), _ => lazy_val(U32.is_eq(c, 71), _ => name_t_n_26(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 74), _ => name_t_n_27(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "oConfig"), _ => c_NoConfig(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 79), _ => name_t_n_28(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_35(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_eq(c, 85), _ => lazy_val(String.eq(r, "seCached"), _ => c_UseCached(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_51(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => lazy_val(String.eq(r, "ond"), _ => p_cond(xs), _ => Bad{}), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_lt(c, 103), _ => lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_eq(c, 100), _ => name_t_n_52(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 101), _ => name_t_n_67(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => lazy_val(String.eq(r, "alse"), _ => c_false(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 105), _ => lazy_val(U32.is_eq(c, 103), _ => lazy_val(String.eq(r, "ate_with_kind"), _ => f_gate_with_kind(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 105), _ => lazy_val(String.eq(r, "s_gate_allow"), _ => f_is_gate_allow(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_68(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_69(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 110), _ => lazy_val(String.eq(r, "ot"), _ => p_not(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => lazy_val(String.eq(r, "esolve_global_source"), _ => f_resolve_global_source(xs), _ => Bad{}), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_72(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "rue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_ConfigSource{}, K.NoConfig{}}: Some{Open{"NoConfig", []}}
    case Ok{T_ConfigSource{}, K.JsoncConfig{}}: Some{Open{"JsoncConfig", []}}
    case Ok{T_ConfigSource{}, K.JsonConfig{}}: Some{Open{"JsonConfig", []}}
    case Ok{T_TriFlag{}, K.FlagUnset{}}: Some{Open{"FlagUnset", []}}
    case Ok{T_TriFlag{}, K.FlagOn{}}: Some{Open{"FlagOn", []}}
    case Ok{T_TriFlag{}, K.FlagOff{}}: Some{Open{"FlagOff", []}}
    case Ok{T_EnvBoolParse{}, K.EnvAbsent{}}: Some{Open{"EnvAbsent", []}}
    case Ok{T_EnvBoolParse{}, K.EnvTrue{}}: Some{Open{"EnvTrue", []}}
    case Ok{T_EnvBoolParse{}, K.EnvFalse{}}: Some{Open{"EnvFalse", []}}
    case Ok{T_EnvBoolParse{}, K.EnvGarbage{}}: Some{Open{"EnvGarbage", []}}
    case Ok{T_AuthKind{}, K.GeminiKey{}}: Some{Open{"GeminiKey", []}}
    case Ok{T_AuthKind{}, K.AgentPlatform{}}: Some{Open{"AgentPlatform", []}}
    case Ok{T_AuthKind{}, K.OauthPersonal{}}: Some{Open{"OauthPersonal", []}}
    case Ok{T_AuthKind{}, K.OauthBusiness{}}: Some{Open{"OauthBusiness", []}}
    case Ok{T_AuthSetting{}, K.AuthUnset{}}: Some{Open{"AuthUnset", []}}
    case Ok{T_AuthSetting{}, K.AuthValid{a0}}: Some{Open{"AuthValid", [Ok{T_AuthKind{}, a0}]}}
    case Ok{T_AuthSetting{}, K.AuthInvalid{}}: Some{Open{"AuthInvalid", []}}
    case Ok{T_DenyCode{}, K.DenyNone{}}: Some{Open{"DenyNone", []}}
    case Ok{T_DenyCode{}, K.DenyInvalidAuth{}}: Some{Open{"DenyInvalidAuth", []}}
    case Ok{T_DenyCode{}, K.DenyDisabled{}}: Some{Open{"DenyDisabled", []}}
    case Ok{T_DenyCode{}, K.DenyNotOptedIn{}}: Some{Open{"DenyNotOptedIn", []}}
    case Ok{T_DenyCode{}, K.DenyEnvGarbage{}}: Some{Open{"DenyEnvGarbage", []}}
    case Ok{T_GateVerdict{}, K.GateAllow{a0}}: Some{Open{"GateAllow", [Ok{T_AuthKind{}, a0}]}}
    case Ok{T_GateVerdict{}, K.GateDeny{a0}}: Some{Open{"GateDeny", [Ok{T_DenyCode{}, a0}]}}
    case Ok{T_ProviderOp{}, K.OpAvailability{}}: Some{Open{"OpAvailability", []}}
    case Ok{T_ProviderOp{}, K.OpAuthCheck{}}: Some{Open{"OpAuthCheck", []}}
    case Ok{T_ProviderOp{}, K.OpResolveAmbient{}}: Some{Open{"OpResolveAmbient", []}}
    case Ok{T_ProviderOp{}, K.OpLogin{}}: Some{Open{"OpLogin", []}}
    case Ok{T_ProviderOp{}, K.OpRefreshToken{}}: Some{Open{"OpRefreshToken", []}}
    case Ok{T_ProviderOp{}, K.OpRefreshModels{}}: Some{Open{"OpRefreshModels", []}}
    case Ok{T_ProviderOp{}, K.OpFallback{}}: Some{Open{"OpFallback", []}}
    case Ok{T_ProviderOp{}, K.OpStream{}}: Some{Open{"OpStream", []}}
    case Ok{T_CacheAction{}, K.UseCached{}}: Some{Open{"UseCached", []}}
    case Ok{T_CacheAction{}, K.RunProbe{}}: Some{Open{"RunProbe", []}}
    case Ok{T_ModelRefreshSource{}, K.RefreshUseProbed{}}: Some{Open{"RefreshUseProbed", []}}
    case Ok{T_ModelRefreshSource{}, K.RefreshUseDisk{}}: Some{Open{"RefreshUseDisk", []}}
    case Ok{T_ModelRefreshSource{}, K.RefreshRunProbe{}}: Some{Open{"RefreshRunProbe", []}}
    case Ok{T_ModelRefreshSource{}, K.RefreshUseStatic{}}: Some{Open{"RefreshUseStatic", []}}
    case Ok{T_ExeSlot{}, K.ExeMissing{}}: Some{Open{"ExeMissing", []}}
    case Ok{T_ExeSlot{}, K.ExePresent{}}: Some{Open{"ExePresent", []}}
    case Ok{T_ExeSlot{}, K.ExeNotExecutable{}}: Some{Open{"ExeNotExecutable", []}}
    case Ok{T_ExeDecision{}, K.ExeUseEnv{}}: Some{Open{"ExeUseEnv", []}}
    case Ok{T_ExeDecision{}, K.ExeUseSetting{}}: Some{Open{"ExeUseSetting", []}}
    case Ok{T_ExeDecision{}, K.ExeSearchPath{}}: Some{Open{"ExeSearchPath", []}}
    case Ok{T_ExeDecision{}, K.ExeFailClosed{}}: Some{Open{"ExeFailClosed", []}}
    case Ok{T_ResumeSetting{}, K.ResumeAuto{}}: Some{Open{"ResumeAuto", []}}
    case Ok{T_ResumeSetting{}, K.ResumeOff{}}: Some{Open{"ResumeOff", []}}
    case _: None{}

def is_constructor_n_4(+s: String) -> Bool:
  lazy_bool(String.eq(s, "thUnset"), _ => True{}, _ => lazy_bool(String.eq(s, "thValid"), _ => True{}, _ => lazy_bool(String.eq(s, "thInvalid"), _ => True{}, _ => False{})))

def is_constructor_go_3(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 117), _ => lazy_bool(U32.is_eq(c, 103), _ => lazy_bool(String.eq(r, "entPlatform"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 117), _ => is_constructor_n_4(r), _ => False{}))

def is_constructor_n_2(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_3(c, r)

def is_constructor_n_13(+s: String) -> Bool:
  lazy_bool(String.eq(s, "one"), _ => True{}, _ => lazy_bool(String.eq(s, "otOptedIn"), _ => True{}, _ => False{}))

def is_constructor_go_12(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 73), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "isabled"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => lazy_bool(String.eq(r, "nvGarbage"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "nvalidAuth"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 78), _ => is_constructor_n_13(r), _ => False{})))

def is_constructor_n_11(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_12(c, r)

def is_constructor_go_10(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 121), _ => is_constructor_n_11(r), _ => False{})

def is_constructor_n_9(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_10(c, r)

def is_constructor_go_8(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 110), _ => is_constructor_n_9(r), _ => False{})

def is_constructor_n_7(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_8(c, r)

def is_constructor_go_6(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_7(r), _ => False{})

def is_constructor_n_5(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_6(c, r)

def is_constructor_go_19(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "bsent"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 71), _ => lazy_bool(String.eq(r, "arbage"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 84), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_18(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_19(c, r)

def is_constructor_go_17(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 118), _ => is_constructor_n_18(r), _ => False{})

def is_constructor_n_16(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_17(c, r)

def is_constructor_n_24(+s: String) -> Bool:
  lazy_bool(String.eq(s, "seEnv"), _ => True{}, _ => lazy_bool(String.eq(s, "seSetting"), _ => True{}, _ => False{}))

def is_constructor_go_23(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "ailClosed"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 77), _ => lazy_bool(String.eq(r, "issing"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "otExecutable"), _ => True{}, _ => False{}), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "resent"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "earchPath"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => is_constructor_n_24(r), _ => False{}))))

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

def is_constructor_go_15(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 120), _ => lazy_bool(U32.is_eq(c, 110), _ => is_constructor_n_16(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 120), _ => is_constructor_n_20(r), _ => False{}))

def is_constructor_n_14(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_15(c, r)

def is_constructor_n_25(+s: String) -> Bool:
  lazy_bool(String.eq(s, "lagUnset"), _ => True{}, _ => lazy_bool(String.eq(s, "lagOn"), _ => True{}, _ => lazy_bool(String.eq(s, "lagOff"), _ => True{}, _ => False{})))

def is_constructor_n_26(+s: String) -> Bool:
  lazy_bool(String.eq(s, "eminiKey"), _ => True{}, _ => lazy_bool(String.eq(s, "ateAllow"), _ => True{}, _ => lazy_bool(String.eq(s, "ateDeny"), _ => True{}, _ => False{})))

def is_constructor_n_27(+s: String) -> Bool:
  lazy_bool(String.eq(s, "soncConfig"), _ => True{}, _ => lazy_bool(String.eq(s, "sonConfig"), _ => True{}, _ => False{}))

def is_constructor_n_30(+s: String) -> Bool:
  lazy_bool(String.eq(s, "uthPersonal"), _ => True{}, _ => lazy_bool(String.eq(s, "uthBusiness"), _ => True{}, _ => False{}))

def is_constructor_n_33(+s: String) -> Bool:
  lazy_bool(String.eq(s, "vailability"), _ => True{}, _ => lazy_bool(String.eq(s, "uthCheck"), _ => True{}, _ => False{}))

def is_constructor_n_34(+s: String) -> Bool:
  lazy_bool(String.eq(s, "esolveAmbient"), _ => True{}, _ => lazy_bool(String.eq(s, "efreshToken"), _ => True{}, _ => lazy_bool(String.eq(s, "efreshModels"), _ => True{}, _ => False{})))

def is_constructor_go_32(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 76), _ => lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_33(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "allback"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 76), _ => lazy_bool(String.eq(r, "ogin"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_34(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "tream"), _ => True{}, _ => False{}), _ => False{}))))

def is_constructor_n_31(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_32(c, r)

def is_constructor_go_29(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 112), _ => lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_30(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 112), _ => is_constructor_n_31(r), _ => False{}))

def is_constructor_n_28(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_29(c, r)

def is_constructor_n_49(+s: String) -> Bool:
  lazy_bool(String.eq(s, "seProbed"), _ => True{}, _ => lazy_bool(String.eq(s, "seDisk"), _ => True{}, _ => lazy_bool(String.eq(s, "seStatic"), _ => True{}, _ => False{})))

def is_constructor_go_48(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 82), _ => lazy_bool(String.eq(r, "unProbe"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => is_constructor_n_49(r), _ => False{}))

def is_constructor_n_47(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_48(c, r)

def is_constructor_go_46(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 104), _ => is_constructor_n_47(r), _ => False{})

def is_constructor_n_45(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_46(c, r)

def is_constructor_go_44(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 115), _ => is_constructor_n_45(r), _ => False{})

def is_constructor_n_43(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_44(c, r)

def is_constructor_go_42(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_43(r), _ => False{})

def is_constructor_n_41(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_42(c, r)

def is_constructor_go_40(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_41(r), _ => False{})

def is_constructor_n_39(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_40(c, r)

def is_constructor_n_50(+s: String) -> Bool:
  lazy_bool(String.eq(s, "umeAuto"), _ => True{}, _ => lazy_bool(String.eq(s, "umeOff"), _ => True{}, _ => False{}))

def is_constructor_go_38(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 102), _ => is_constructor_n_39(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => is_constructor_n_50(r), _ => False{}))

def is_constructor_n_37(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_38(c, r)

def is_constructor_go_36(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 117), _ => lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_37(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 117), _ => lazy_bool(String.eq(r, "nProbe"), _ => True{}, _ => False{}), _ => False{}))

def is_constructor_n_35(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_36(c, r)

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_lt(c, 68), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 68), _ => is_constructor_n_5(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => is_constructor_n_14(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 74), _ => lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_eq(c, 70), _ => is_constructor_n_25(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 71), _ => is_constructor_n_26(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 74), _ => is_constructor_n_27(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "oConfig"), _ => True{}, _ => False{}), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 79), _ => is_constructor_n_28(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_35(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => lazy_bool(String.eq(r, "seCached"), _ => True{}, _ => False{}), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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




law back_resolve_global_source_1:
  for has_json: Bool
  {K.resolve_global_source(True{}, has_json) == K.JsoncConfig{} : K.ConfigSource}
def back_resolve_global_source_1(has_json):
  {==}

law back_resolve_global_source_2:
  {K.resolve_global_source(False{}, True{}) == K.JsonConfig{} : K.ConfigSource}
def back_resolve_global_source_2():
  {==}

law back_resolve_global_source_3:
  {K.resolve_global_source(False{}, False{}) == K.NoConfig{} : K.ConfigSource}
def back_resolve_global_source_3():
  {==}

law back_merge_env_enabled_1:
  for global_flag: K.TriFlag
  {K.merge_env_enabled(global_flag, K.EnvTrue{}) == K.FlagOn{} : K.TriFlag}
def back_merge_env_enabled_1(global_flag):
  {==}

law back_merge_env_enabled_2:
  for global_flag: K.TriFlag
  {K.merge_env_enabled(global_flag, K.EnvFalse{}) == K.FlagOff{} : K.TriFlag}
def back_merge_env_enabled_2(global_flag):
  {==}

law back_merge_env_enabled_3:
  for global_flag: K.TriFlag
  {K.merge_env_enabled(global_flag, K.EnvGarbage{}) == K.FlagOff{} : K.TriFlag}
def back_merge_env_enabled_3(global_flag):
  {==}

law back_merge_env_enabled_4:
  for global_flag: K.TriFlag
  {K.merge_env_enabled(global_flag, K.EnvAbsent{}) == global_flag : K.TriFlag}
def back_merge_env_enabled_4(global_flag):
  {==}

law back_merge_auth_setting_1:
  for global_auth: K.AuthSetting
  {K.merge_auth_setting(global_auth, K.AuthUnset{}) == global_auth : K.AuthSetting}
def back_merge_auth_setting_1(global_auth):
  {==}

law back_merge_auth_setting_2:
  for global_auth: K.AuthSetting
  for v1: K.AuthKind
  {K.merge_auth_setting(global_auth, K.AuthValid{v1}) == K.AuthValid{v1} : K.AuthSetting}
def back_merge_auth_setting_2(global_auth, v1):
  {==}

law back_merge_auth_setting_3:
  for global_auth: K.AuthSetting
  {K.merge_auth_setting(global_auth, K.AuthInvalid{}) == K.AuthInvalid{} : K.AuthSetting}
def back_merge_auth_setting_3(global_auth):
  {==}

law back_effective_auth_kind_1:
  for v0: K.AuthKind
  {K.effective_auth_kind(K.AuthValid{v0}) == v0 : K.AuthKind}
def back_effective_auth_kind_1(v0):
  {==}

law back_effective_auth_kind_2:
  {K.effective_auth_kind(K.AuthUnset{}) == K.GeminiKey{} : K.AuthKind}
def back_effective_auth_kind_2():
  {==}

law back_effective_auth_kind_3:
  {K.effective_auth_kind(K.AuthInvalid{}) == K.GeminiKey{} : K.AuthKind}
def back_effective_auth_kind_3():
  {==}

law back_gate_with_kind_1:
  for kind: K.AuthKind
  for global_flag: K.TriFlag
  for has_sentinel: Bool
  {K.gate_with_kind(kind, K.EnvGarbage{}, global_flag, has_sentinel) == K.GateDeny{K.DenyEnvGarbage{}} : K.GateVerdict}
def back_gate_with_kind_1(kind, global_flag, has_sentinel):
  {==}

law back_gate_with_kind_2:
  for kind: K.AuthKind
  for global_flag: K.TriFlag
  for has_sentinel: Bool
  {K.gate_with_kind(kind, K.EnvFalse{}, global_flag, has_sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
def back_gate_with_kind_2(kind, global_flag, has_sentinel):
  {==}

law back_gate_with_kind_3:
  for kind: K.AuthKind
  for global_flag: K.TriFlag
  for has_sentinel: Bool
  {K.gate_with_kind(kind, K.EnvTrue{}, global_flag, has_sentinel) == K.GateAllow{kind} : K.GateVerdict}
def back_gate_with_kind_3(kind, global_flag, has_sentinel):
  {==}

law back_gate_with_kind_4:
  for kind: K.AuthKind
  for has_sentinel: Bool
  {K.gate_with_kind(kind, K.EnvAbsent{}, K.FlagOff{}, has_sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
def back_gate_with_kind_4(kind, has_sentinel):
  {==}

law back_gate_with_kind_5:
  for kind: K.AuthKind
  for has_sentinel: Bool
  {K.gate_with_kind(kind, K.EnvAbsent{}, K.FlagOn{}, has_sentinel) == K.GateAllow{kind} : K.GateVerdict}
def back_gate_with_kind_5(kind, has_sentinel):
  {==}

law back_gate_with_kind_6:
  for kind: K.AuthKind
  {K.gate_with_kind(kind, K.EnvAbsent{}, K.FlagUnset{}, True{}) == K.GateAllow{kind} : K.GateVerdict}
def back_gate_with_kind_6(kind):
  {==}

law back_gate_with_kind_7:
  for kind: K.AuthKind
  {K.gate_with_kind(kind, K.EnvAbsent{}, K.FlagUnset{}, False{}) == K.GateDeny{K.DenyNotOptedIn{}} : K.GateVerdict}
def back_gate_with_kind_7(kind):
  {==}

law back_decide_provider_gate_1:
  for op: K.ProviderOp
  for global_flag: K.TriFlag
  for env_flag: K.EnvBoolParse
  for has_sentinel: Bool
  {K.decide_provider_gate(op, K.AuthInvalid{}, global_flag, env_flag, has_sentinel) == K.GateDeny{K.DenyInvalidAuth{}} : K.GateVerdict}
def back_decide_provider_gate_1(op, global_flag, env_flag, has_sentinel):
  {==}

law back_decide_provider_gate_2:
  for op: K.ProviderOp
  for global_flag: K.TriFlag
  for env_flag: K.EnvBoolParse
  for has_sentinel: Bool
  {K.decide_provider_gate(op, K.AuthUnset{}, global_flag, env_flag, has_sentinel) == K.gate_with_kind(K.GeminiKey{}, env_flag, global_flag, has_sentinel) : K.GateVerdict}
def back_decide_provider_gate_2(op, global_flag, env_flag, has_sentinel):
  {==}

law back_decide_provider_gate_3:
  for op: K.ProviderOp
  for v1: K.AuthKind
  for global_flag: K.TriFlag
  for env_flag: K.EnvBoolParse
  for has_sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{v1}, global_flag, env_flag, has_sentinel) == K.gate_with_kind(v1, env_flag, global_flag, has_sentinel) : K.GateVerdict}
def back_decide_provider_gate_3(op, v1, global_flag, env_flag, has_sentinel):
  {==}

law back_decide_subscription_enabled_1:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOn{}, K.EnvTrue{}) == True{} : Bool}
def back_decide_subscription_enabled_1(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_2:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOn{}, K.EnvFalse{}) == False{} : Bool}
def back_decide_subscription_enabled_2(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_3:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOn{}, K.EnvGarbage{}) == False{} : Bool}
def back_decide_subscription_enabled_3(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_4:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOn{}, K.EnvAbsent{}) == True{} : Bool}
def back_decide_subscription_enabled_4(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_5:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOff{}, K.EnvTrue{}) == True{} : Bool}
def back_decide_subscription_enabled_5(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_6:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOff{}, K.EnvFalse{}) == False{} : Bool}
def back_decide_subscription_enabled_6(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_7:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOff{}, K.EnvGarbage{}) == False{} : Bool}
def back_decide_subscription_enabled_7(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_8:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagOff{}, K.EnvAbsent{}) == False{} : Bool}
def back_decide_subscription_enabled_8(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_9:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagUnset{}, K.EnvTrue{}) == True{} : Bool}
def back_decide_subscription_enabled_9(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_10:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagUnset{}, K.EnvFalse{}) == False{} : Bool}
def back_decide_subscription_enabled_10(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_11:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagUnset{}, K.EnvGarbage{}) == False{} : Bool}
def back_decide_subscription_enabled_11(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_subscription_enabled_12:
  for provider_flag: K.TriFlag
  for provider_env: K.EnvBoolParse
  for provider_auth: K.AuthSetting
  for has_sentinel: Bool
  {K.decide_subscription_enabled(provider_flag, provider_env, provider_auth, has_sentinel, K.FlagUnset{}, K.EnvAbsent{}) == False{} : Bool}
def back_decide_subscription_enabled_12(provider_flag, provider_env, provider_auth, has_sentinel):
  {==}

law back_decide_cache_action_1:
  for now: Nat
  for checked_at: Nat
  for ttl: Nat
  {K.decide_cache_action(False{}, True{}, True{}, now, checked_at, ttl) == Bool.pick(K.CacheAction, Nat.is_lt(now, checked_at), K.RunProbe{}, Bool.pick(K.CacheAction, Nat.is_lt(Nat.sub(now, checked_at), ttl), K.UseCached{}, K.RunProbe{})) : K.CacheAction}
def back_decide_cache_action_1(now, checked_at, ttl):
  {==}

law back_decide_cache_action_2:
  for now: Nat
  for checked_at: Nat
  for ttl: Nat
  {K.decide_cache_action(False{}, True{}, False{}, now, checked_at, ttl) == K.RunProbe{} : K.CacheAction}
def back_decide_cache_action_2(now, checked_at, ttl):
  {==}

law back_decide_cache_action_3:
  for meta_matches: Bool
  for now: Nat
  for checked_at: Nat
  for ttl: Nat
  {K.decide_cache_action(False{}, False{}, meta_matches, now, checked_at, ttl) == K.RunProbe{} : K.CacheAction}
def back_decide_cache_action_3(meta_matches, now, checked_at, ttl):
  {==}

law back_decide_cache_action_4:
  for cached_ok: Bool
  for meta_matches: Bool
  for now: Nat
  for checked_at: Nat
  for ttl: Nat
  {K.decide_cache_action(True{}, cached_ok, meta_matches, now, checked_at, ttl) == K.RunProbe{} : K.CacheAction}
def back_decide_cache_action_4(cached_ok, meta_matches, now, checked_at, ttl):
  {==}

law back_model_cache_meta_matches_1:
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  {K.model_cache_meta_matches(schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches) == Bool.and(schema_ok, Bool.and(exe_known, Bool.and(exe_matches, Bool.and(mtime_known, Bool.and(mtime_matches, Bool.and(auth_known, auth_matches)))))) : Bool}
def back_model_cache_meta_matches_1(schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches):
  {==}

law back_decide_model_cache_action_1:
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.decide_cache_action(forced, has_entries, K.model_cache_meta_matches(schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches), now, fetched_at, ttl) : K.CacheAction}
def back_decide_model_cache_action_1(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  {==}

law back_decide_model_refresh_source_1:
  for forced: Bool
  for allow_network: Bool
  for aborted: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta_matches: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(False{}, forced, allow_network, aborted, disk_action, probed_ok, probed_meta_matches, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}
def back_decide_model_refresh_source_1(forced, allow_network, aborted, disk_action, probed_ok, probed_meta_matches, probed_at, disk_at):
  {==}

law back_decide_model_refresh_source_2:
  for allow_network: Bool
  for aborted: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta_matches: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, True{}, allow_network, aborted, disk_action, probed_ok, probed_meta_matches, probed_at, disk_at) == Bool.pick(K.ModelRefreshSource, Bool.and(allow_network, Bool.not(aborted)), K.RefreshRunProbe{}, K.RefreshUseStatic{}) : K.ModelRefreshSource}
def back_decide_model_refresh_source_2(allow_network, aborted, disk_action, probed_ok, probed_meta_matches, probed_at, disk_at):
  {==}

law back_decide_model_refresh_source_3:
  for allow_network: Bool
  for aborted: Bool
  for probed_ok: Bool
  for probed_meta_matches: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, probed_ok, probed_meta_matches, probed_at, disk_at) == Bool.pick(K.ModelRefreshSource, Bool.and(Bool.and(probed_ok, probed_meta_matches), Nat.is_lt(disk_at, probed_at)), K.RefreshUseProbed{}, K.RefreshUseDisk{}) : K.ModelRefreshSource}
def back_decide_model_refresh_source_3(allow_network, aborted, probed_ok, probed_meta_matches, probed_at, disk_at):
  {==}

law back_decide_model_refresh_source_4:
  for allow_network: Bool
  for aborted: Bool
  for probed_ok: Bool
  for probed_meta_matches: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.RunProbe{}, probed_ok, probed_meta_matches, probed_at, disk_at) == Bool.pick(K.ModelRefreshSource, Bool.and(probed_ok, probed_meta_matches), K.RefreshUseProbed{}, Bool.pick(K.ModelRefreshSource, Bool.and(allow_network, Bool.not(aborted)), K.RefreshRunProbe{}, K.RefreshUseStatic{})) : K.ModelRefreshSource}
def back_decide_model_refresh_source_4(allow_network, aborted, probed_ok, probed_meta_matches, probed_at, disk_at):
  {==}

law back_decide_executable_1:
  for setting_slot: K.ExeSlot
  {K.decide_executable(K.ExePresent{}, setting_slot) == K.ExeUseEnv{} : K.ExeDecision}
def back_decide_executable_1(setting_slot):
  {==}

law back_decide_executable_2:
  for setting_slot: K.ExeSlot
  {K.decide_executable(K.ExeNotExecutable{}, setting_slot) == K.ExeFailClosed{} : K.ExeDecision}
def back_decide_executable_2(setting_slot):
  {==}

law back_decide_executable_3:
  {K.decide_executable(K.ExeMissing{}, K.ExePresent{}) == K.ExeUseSetting{} : K.ExeDecision}
def back_decide_executable_3():
  {==}

law back_decide_executable_4:
  {K.decide_executable(K.ExeMissing{}, K.ExeNotExecutable{}) == K.ExeFailClosed{} : K.ExeDecision}
def back_decide_executable_4():
  {==}

law back_decide_executable_5:
  {K.decide_executable(K.ExeMissing{}, K.ExeMissing{}) == K.ExeSearchPath{} : K.ExeDecision}
def back_decide_executable_5():
  {==}

law back_should_resume_conversation_1:
  {K.should_resume_conversation(K.ResumeAuto{}, True{}) == True{} : Bool}
def back_should_resume_conversation_1():
  {==}

law back_should_resume_conversation_2:
  {K.should_resume_conversation(K.ResumeAuto{}, False{}) == False{} : Bool}
def back_should_resume_conversation_2():
  {==}

law back_should_resume_conversation_3:
  for has_conversation: Bool
  {K.should_resume_conversation(K.ResumeOff{}, has_conversation) == False{} : Bool}
def back_should_resume_conversation_3(has_conversation):
  {==}

law back_is_gate_allow_1:
  for v0: K.AuthKind
  {L.is_gate_allow(K.GateAllow{v0}) == True{} : Bool}
def back_is_gate_allow_1(v0):
  {==}

law back_is_gate_allow_2:
  for v0: K.DenyCode
  {L.is_gate_allow(K.GateDeny{v0}) == False{} : Bool}
def back_is_gate_allow_2(v0):
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_resolve_global_source() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"resolve_global_source"}, Nm{"has_jsonc"}}, Nm{"has_json"}}, Pa{El{Pa{Nm{"has_jsonc"}}, Ar{"true", [], Nm{"JsoncConfig"}, Ar{"false", [], Pa{El{Pa{Nm{"has_json"}}, Ar{"true", [], Nm{"JsonConfig"}, Ar{"false", [], Nm{"NoConfig"}, No{}}}}}, No{}}}}}}]

def d_merge_env_enabled() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"merge_env_enabled"}, Nm{"global_flag"}}, Nm{"env_flag"}}, Pa{El{Pa{Nm{"env_flag"}}, Ar{"EnvTrue", [], Nm{"FlagOn"}, Ar{"EnvFalse", [], Nm{"FlagOff"}, Ar{"EnvGarbage", [], Nm{"FlagOff"}, Ar{"EnvAbsent", [], Nm{"global_flag"}, No{}}}}}}}}]

def d_merge_auth_setting() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"merge_auth_setting"}, Nm{"global_auth"}}, Nm{"env_auth"}}, Pa{El{Pa{Nm{"env_auth"}}, Ar{"AuthUnset", [], Nm{"global_auth"}, Ar{"AuthValid", ["b2r_local0"], Pa{Ap{Nm{"AuthValid"}, Pa{Nm{"b2r_local0"}}}}, Ar{"AuthInvalid", [], Nm{"AuthInvalid"}, No{}}}}}}}]

def d_effective_auth_kind() -> List<&2, Eq>:
  [Eq{Ap{Nm{"effective_auth_kind"}, Nm{"setting"}}, Pa{El{Pa{Nm{"setting"}}, Ar{"AuthValid", ["b2r_local1"], Nm{"b2r_local1"}, Ar{"AuthUnset", [], Nm{"GeminiKey"}, Ar{"AuthInvalid", [], Nm{"GeminiKey"}, No{}}}}}}}]

def d_gate_with_kind() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"gate_with_kind"}, Nm{"kind"}}, Nm{"env_flag"}}, Nm{"global_flag"}}, Nm{"has_sentinel"}}, Pa{El{Pa{Nm{"env_flag"}}, Ar{"EnvGarbage", [], Pa{Ap{Nm{"GateDeny"}, Pa{Nm{"DenyEnvGarbage"}}}}, Ar{"EnvFalse", [], Pa{Ap{Nm{"GateDeny"}, Pa{Nm{"DenyDisabled"}}}}, Ar{"EnvTrue", [], Pa{Ap{Nm{"GateAllow"}, Pa{Nm{"kind"}}}}, Ar{"EnvAbsent", [], Pa{El{Pa{Nm{"global_flag"}}, Ar{"FlagOff", [], Pa{Ap{Nm{"GateDeny"}, Pa{Nm{"DenyDisabled"}}}}, Ar{"FlagOn", [], Pa{Ap{Nm{"GateAllow"}, Pa{Nm{"kind"}}}}, Ar{"FlagUnset", [], Pa{El{Pa{Nm{"has_sentinel"}}, Ar{"true", [], Pa{Ap{Nm{"GateAllow"}, Pa{Nm{"kind"}}}}, Ar{"false", [], Pa{Ap{Nm{"GateDeny"}, Pa{Nm{"DenyNotOptedIn"}}}}, No{}}}}}, No{}}}}}}, No{}}}}}}}}]

def d_decide_provider_gate() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"auth"}}, Nm{"global_flag"}}, Nm{"env_flag"}}, Nm{"has_sentinel"}}, Pa{El{Pa{Nm{"auth"}}, Ar{"AuthInvalid", [], Pa{Ap{Nm{"GateDeny"}, Pa{Nm{"DenyInvalidAuth"}}}}, Ar{"AuthUnset", [], Pa{Ap{Ap{Ap{Ap{Nm{"gate_with_kind"}, Pa{Nm{"GeminiKey"}}}, Pa{Nm{"env_flag"}}}, Pa{Nm{"global_flag"}}}, Pa{Nm{"has_sentinel"}}}}, Ar{"AuthValid", ["b2r_local2"], Pa{Ap{Ap{Ap{Ap{Nm{"gate_with_kind"}, Pa{Nm{"b2r_local2"}}}, Pa{Nm{"env_flag"}}}, Pa{Nm{"global_flag"}}}, Pa{Nm{"has_sentinel"}}}}, No{}}}}}}}]

def d_decide_subscription_enabled() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_subscription_enabled"}, Nm{"provider_flag"}}, Nm{"provider_env"}}, Nm{"provider_auth"}}, Nm{"has_sentinel"}}, Nm{"sub_flag"}}, Nm{"sub_env"}}, Pa{El{Pa{Nm{"sub_flag"}}, Ar{"FlagOn", [], Pa{El{Pa{Nm{"sub_env"}}, Ar{"EnvTrue", [], Nm{"true"}, Ar{"EnvFalse", [], Nm{"false"}, Ar{"EnvGarbage", [], Nm{"false"}, Ar{"EnvAbsent", [], Nm{"true"}, No{}}}}}}}, Ar{"FlagOff", [], Pa{El{Pa{Nm{"sub_env"}}, Ar{"EnvTrue", [], Nm{"true"}, Ar{"EnvFalse", [], Nm{"false"}, Ar{"EnvGarbage", [], Nm{"false"}, Ar{"EnvAbsent", [], Nm{"false"}, No{}}}}}}}, Ar{"FlagUnset", [], Pa{El{Pa{Nm{"sub_env"}}, Ar{"EnvTrue", [], Nm{"true"}, Ar{"EnvFalse", [], Nm{"false"}, Ar{"EnvGarbage", [], Nm{"false"}, Ar{"EnvAbsent", [], Nm{"false"}, No{}}}}}}}, No{}}}}}}}]

def d_decide_cache_action() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Nm{"forced"}}, Nm{"cached_ok"}}, Nm{"meta_matches"}}, Nm{"now"}}, Nm{"checked_at"}}, Nm{"ttl"}}, Pa{El{Pa{Nm{"forced"}}, Ar{"false", [], Pa{El{Pa{Nm{"cached_ok"}}, Ar{"true", [], Pa{El{Pa{Nm{"meta_matches"}}, Ar{"true", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Nm{"now"}}}, Pa{Nm{"checked_at"}}}}}}, Pa{Nm{"RunProbe"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"-", Pa{Nm{"now"}}, Pa{Nm{"checked_at"}}}}}}, Pa{Nm{"ttl"}}}}}}, Pa{Nm{"UseCached"}}}, Pa{Nm{"RunProbe"}}}}}}}, Ar{"false", [], Nm{"RunProbe"}, No{}}}}}, Ar{"false", [], Nm{"RunProbe"}, No{}}}}}, Ar{"true", [], Nm{"RunProbe"}, No{}}}}}}]

def d_model_cache_meta_matches() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"model_cache_meta_matches"}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"mtime_known"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Pa{Op{"&&", Pa{Nm{"schema_ok"}}, Pa{Pa{Op{"&&", Pa{Nm{"exe_known"}}, Pa{Pa{Op{"&&", Pa{Nm{"exe_matches"}}, Pa{Pa{Op{"&&", Pa{Nm{"mtime_known"}}, Pa{Pa{Op{"&&", Pa{Nm{"mtime_matches"}}, Pa{Pa{Op{"&&", Pa{Nm{"auth_known"}}, Pa{Nm{"auth_matches"}}}}}}}}}}}}}}}}}}}}]

def d_decide_model_cache_action() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"mtime_known"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Pa{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Pa{Nm{"forced"}}}, Pa{Nm{"has_entries"}}}, Pa{Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"model_cache_meta_matches"}, Pa{Nm{"schema_ok"}}}, Pa{Nm{"exe_known"}}}, Pa{Nm{"exe_matches"}}}, Pa{Nm{"mtime_known"}}}, Pa{Nm{"mtime_matches"}}}, Pa{Nm{"auth_known"}}}, Pa{Nm{"auth_matches"}}}}}}, Pa{Nm{"now"}}}, Pa{Nm{"fetched_at"}}}, Pa{Nm{"ttl"}}}}}]

def d_decide_model_refresh_source() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"gate_allowed"}}, Nm{"forced"}}, Nm{"allow_network"}}, Nm{"aborted"}}, Nm{"disk_action"}}, Nm{"probed_ok"}}, Nm{"probed_meta_matches"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Pa{El{Pa{Nm{"gate_allowed"}}, Ar{"false", [], Nm{"RefreshUseStatic"}, Ar{"true", [], Pa{El{Pa{Nm{"forced"}}, Ar{"true", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"&&", Pa{Nm{"allow_network"}}, Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"aborted"}}}}}}}}}, Pa{Nm{"RefreshRunProbe"}}}, Pa{Nm{"RefreshUseStatic"}}}}, Ar{"false", [], Pa{El{Pa{Nm{"disk_action"}}, Ar{"UseCached", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"&&", Pa{Pa{Op{"&&", Pa{Nm{"probed_ok"}}, Pa{Nm{"probed_meta_matches"}}}}}, Pa{Pa{Ap{Ap{Nm{"ltb"}, Pa{Nm{"disk_at"}}}, Pa{Nm{"probed_at"}}}}}}}}}, Pa{Nm{"RefreshUseProbed"}}}, Pa{Nm{"RefreshUseDisk"}}}}, Ar{"RunProbe", [], Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"&&", Pa{Nm{"probed_ok"}}, Pa{Nm{"probed_meta_matches"}}}}}}, Pa{Nm{"RefreshUseProbed"}}}, Pa{Pa{Ap{Ap{Ap{Nm{"cond"}, Pa{Pa{Op{"&&", Pa{Nm{"allow_network"}}, Pa{Pa{Ap{Nm{"not"}, Pa{Nm{"aborted"}}}}}}}}}, Pa{Nm{"RefreshRunProbe"}}}, Pa{Nm{"RefreshUseStatic"}}}}}}}, No{}}}}}, No{}}}}}, No{}}}}}}]

def d_decide_executable() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"decide_executable"}, Nm{"env_slot"}}, Nm{"setting_slot"}}, Pa{El{Pa{Nm{"env_slot"}}, Ar{"ExePresent", [], Nm{"ExeUseEnv"}, Ar{"ExeNotExecutable", [], Nm{"ExeFailClosed"}, Ar{"ExeMissing", [], Pa{El{Pa{Nm{"setting_slot"}}, Ar{"ExePresent", [], Nm{"ExeUseSetting"}, Ar{"ExeNotExecutable", [], Nm{"ExeFailClosed"}, Ar{"ExeMissing", [], Nm{"ExeSearchPath"}, No{}}}}}}, No{}}}}}}}]

def d_should_resume_conversation() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"should_resume_conversation"}, Nm{"mode"}}, Nm{"has_conversation"}}, Pa{El{Pa{Nm{"mode"}}, Ar{"ResumeAuto", [], Pa{El{Pa{Nm{"has_conversation"}}, Ar{"true", [], Nm{"true"}, Ar{"false", [], Nm{"false"}, No{}}}}}, Ar{"ResumeOff", [], Nm{"false"}, No{}}}}}}]

def d_is_gate_allow() -> List<&2, Eq>:
  [Eq{Ap{Nm{"is_gate_allow"}, Nm{"v"}}, Pa{El{Pa{Nm{"v"}}, Ar{"GateAllow", ["b2r_local168"], Nm{"true"}, Ar{"GateDeny", ["b2r_local169"], Nm{"false"}, No{}}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}, ImpFrom{"Prim.Native.Nat", ["◌-◌"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"ConfigSource", [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}]}},
    IData{DataDecl{"TriFlag", [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}]}},
    IData{DataDecl{"EnvBoolParse", [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}]}},
    IData{DataDecl{"AuthKind", [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}]}},
    IData{DataDecl{"AuthSetting", [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}]}},
    IData{DataDecl{"DenyCode", [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}]}},
    IData{DataDecl{"GateVerdict", [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}]}},
    IData{DataDecl{"ProviderOp", [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}]}},
    IData{DataDecl{"CacheAction", [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}]}},
    IData{DataDecl{"ModelRefreshSource", [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}]}},
    IData{DataDecl{"ExeSlot", [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}]}},
    IData{DataDecl{"ExeDecision", [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}]}},
    IData{DataDecl{"ResumeSetting", [CtorDecl{"ResumeAuto", [], "ResumeSetting"}, CtorDecl{"ResumeOff", [], "ResumeSetting"}]}},
    IDef{DefDecl{KUnfoldable{}, "resolve_global_source", ["Bool", "Bool", "ConfigSource"], d_resolve_global_source()}},
    IDef{DefDecl{KUnfoldable{}, "merge_env_enabled", ["TriFlag", "EnvBoolParse", "TriFlag"], d_merge_env_enabled()}},
    IDef{DefDecl{KUnfoldable{}, "merge_auth_setting", ["AuthSetting", "AuthSetting", "AuthSetting"], d_merge_auth_setting()}},
    IDef{DefDecl{KUnfoldable{}, "effective_auth_kind", ["AuthSetting", "AuthKind"], d_effective_auth_kind()}},
    IDef{DefDecl{KUnfoldable{}, "gate_with_kind", ["AuthKind", "EnvBoolParse", "TriFlag", "Bool", "GateVerdict"], d_gate_with_kind()}},
    IDef{DefDecl{KUnfoldable{}, "decide_provider_gate", ["ProviderOp", "AuthSetting", "TriFlag", "EnvBoolParse", "Bool", "GateVerdict"], d_decide_provider_gate()}},
    IDef{DefDecl{KUnfoldable{}, "decide_subscription_enabled", ["TriFlag", "EnvBoolParse", "AuthSetting", "Bool", "TriFlag", "EnvBoolParse", "Bool"], d_decide_subscription_enabled()}},
    IDef{DefDecl{KUnfoldable{}, "decide_cache_action", ["Bool", "Bool", "Bool", "ℕ", "ℕ", "ℕ", "CacheAction"], d_decide_cache_action()}},
    IDef{DefDecl{KUnfoldable{}, "model_cache_meta_matches", ["Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "Bool"], d_model_cache_meta_matches()}},
    IDef{DefDecl{KUnfoldable{}, "decide_model_cache_action", ["Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "Bool", "ℕ", "ℕ", "ℕ", "CacheAction"], d_decide_model_cache_action()}},
    IDef{DefDecl{KUnfoldable{}, "decide_model_refresh_source", ["Bool", "Bool", "Bool", "Bool", "CacheAction", "Bool", "Bool", "ℕ", "ℕ", "ModelRefreshSource"], d_decide_model_refresh_source()}},
    IDef{DefDecl{KUnfoldable{}, "decide_executable", ["ExeSlot", "ExeSlot", "ExeDecision"], d_decide_executable()}},
    IDef{DefDecl{KUnfoldable{}, "should_resume_conversation", ["ResumeSetting", "Bool", "Bool"], d_should_resume_conversation()}},
    IDef{DefDecl{KUnfoldable{}, "is_gate_allow", ["GateVerdict", "Bool"], d_is_gate_allow()}}
  ]
}

def file_text() -> {show_file(spec()) == [
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌",
    "from Rattle.core.specs.Traits.Cmp use text_eq",
    "from Prim.Native.Nat use ◌-◌",
    "",
    "abbrev pub str_eq : List ℕ → List ℕ → Bool",
    "str_eq a b = text_eq a b",
    "",
    "abbrev pub str_is_empty : List ℕ → Bool",
    "str_is_empty [] = true",
    "str_is_empty (_ ∷ _) = false",
    "",
    "pub data ConfigSource : Type 0 where",
    "  NoConfig : ConfigSource",
    "  JsoncConfig : ConfigSource",
    "  JsonConfig : ConfigSource",
    "",
    "pub data TriFlag : Type 0 where",
    "  FlagUnset : TriFlag",
    "  FlagOn : TriFlag",
    "  FlagOff : TriFlag",
    "",
    "pub data EnvBoolParse : Type 0 where",
    "  EnvAbsent : EnvBoolParse",
    "  EnvTrue : EnvBoolParse",
    "  EnvFalse : EnvBoolParse",
    "  EnvGarbage : EnvBoolParse",
    "",
    "pub data AuthKind : Type 0 where",
    "  GeminiKey : AuthKind",
    "  AgentPlatform : AuthKind",
    "  OauthPersonal : AuthKind",
    "  OauthBusiness : AuthKind",
    "",
    "pub data AuthSetting : Type 0 where",
    "  AuthUnset : AuthSetting",
    "  AuthValid : AuthKind → AuthSetting",
    "  AuthInvalid : AuthSetting",
    "",
    "pub data DenyCode : Type 0 where",
    "  DenyNone : DenyCode",
    "  DenyInvalidAuth : DenyCode",
    "  DenyDisabled : DenyCode",
    "  DenyNotOptedIn : DenyCode",
    "  DenyEnvGarbage : DenyCode",
    "",
    "pub data GateVerdict : Type 0 where",
    "  GateAllow : AuthKind → GateVerdict",
    "  GateDeny : DenyCode → GateVerdict",
    "",
    "pub data ProviderOp : Type 0 where",
    "  OpAvailability : ProviderOp",
    "  OpAuthCheck : ProviderOp",
    "  OpResolveAmbient : ProviderOp",
    "  OpLogin : ProviderOp",
    "  OpRefreshToken : ProviderOp",
    "  OpRefreshModels : ProviderOp",
    "  OpFallback : ProviderOp",
    "  OpStream : ProviderOp",
    "",
    "pub data CacheAction : Type 0 where",
    "  UseCached : CacheAction",
    "  RunProbe : CacheAction",
    "",
    "pub data ModelRefreshSource : Type 0 where",
    "  RefreshUseProbed : ModelRefreshSource",
    "  RefreshUseDisk : ModelRefreshSource",
    "  RefreshRunProbe : ModelRefreshSource",
    "  RefreshUseStatic : ModelRefreshSource",
    "",
    "pub data ExeSlot : Type 0 where",
    "  ExeMissing : ExeSlot",
    "  ExePresent : ExeSlot",
    "  ExeNotExecutable : ExeSlot",
    "",
    "pub data ExeDecision : Type 0 where",
    "  ExeUseEnv : ExeDecision",
    "  ExeUseSetting : ExeDecision",
    "  ExeSearchPath : ExeDecision",
    "  ExeFailClosed : ExeDecision",
    "",
    "pub data ResumeSetting : Type 0 where",
    "  ResumeAuto : ResumeSetting",
    "  ResumeOff : ResumeSetting",
    "",
    "unfoldable pub resolve_global_source : Bool → Bool → ConfigSource",
    "resolve_global_source has_jsonc has_json = (elim (has_jsonc) [ true ↦ JsoncConfig | false ↦ (elim (has_json) [ true ↦ JsonConfig | false ↦ NoConfig ]) ])",
    "",
    "unfoldable pub merge_env_enabled : TriFlag → EnvBoolParse → TriFlag",
    "merge_env_enabled global_flag env_flag = (elim (env_flag) [ EnvTrue ↦ FlagOn | EnvFalse ↦ FlagOff | EnvGarbage ↦ FlagOff | EnvAbsent ↦ global_flag ])",
    "",
    "unfoldable pub merge_auth_setting : AuthSetting → AuthSetting → AuthSetting",
    "merge_auth_setting global_auth env_auth = (elim (env_auth) [ AuthUnset ↦ global_auth | AuthValid b2r_local0 ↦ (AuthValid (b2r_local0)) | AuthInvalid ↦ AuthInvalid ])",
    "",
    "unfoldable pub effective_auth_kind : AuthSetting → AuthKind",
    "effective_auth_kind setting = (elim (setting) [ AuthValid b2r_local1 ↦ b2r_local1 | AuthUnset ↦ GeminiKey | AuthInvalid ↦ GeminiKey ])",
    "",
    "unfoldable pub gate_with_kind : AuthKind → EnvBoolParse → TriFlag → Bool → GateVerdict",
    "gate_with_kind kind env_flag global_flag has_sentinel = (elim (env_flag) [ EnvGarbage ↦ (GateDeny (DenyEnvGarbage)) | EnvFalse ↦ (GateDeny (DenyDisabled)) | EnvTrue ↦ (GateAllow (kind)) | EnvAbsent ↦ (elim (global_flag) [ FlagOff ↦ (GateDeny (DenyDisabled)) | FlagOn ↦ (GateAllow (kind)) | FlagUnset ↦ (elim (has_sentinel) [ true ↦ (GateAllow (kind)) | false ↦ (GateDeny (DenyNotOptedIn)) ]) ]) ])",
    "",
    "unfoldable pub decide_provider_gate : ProviderOp → AuthSetting → TriFlag → EnvBoolParse → Bool → GateVerdict",
    "decide_provider_gate op auth global_flag env_flag has_sentinel = (elim (auth) [ AuthInvalid ↦ (GateDeny (DenyInvalidAuth)) | AuthUnset ↦ (gate_with_kind (GeminiKey) (env_flag) (global_flag) (has_sentinel)) | AuthValid b2r_local2 ↦ (gate_with_kind (b2r_local2) (env_flag) (global_flag) (has_sentinel)) ])",
    "",
    "unfoldable pub decide_subscription_enabled : TriFlag → EnvBoolParse → AuthSetting → Bool → TriFlag → EnvBoolParse → Bool",
    "decide_subscription_enabled provider_flag provider_env provider_auth has_sentinel sub_flag sub_env = (elim (sub_flag) [ FlagOn ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ true ]) | FlagOff ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) | FlagUnset ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) ])",
    "",
    "unfoldable pub decide_cache_action : Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction",
    "decide_cache_action forced cached_ok meta_matches now checked_at ttl = (elim (forced) [ false ↦ (elim (cached_ok) [ true ↦ (elim (meta_matches) [ true ↦ (cond ((ltb (now) (checked_at))) (RunProbe) ((cond ((ltb (((now) - (checked_at))) (ttl))) (UseCached) (RunProbe)))) | false ↦ RunProbe ]) | false ↦ RunProbe ]) | true ↦ RunProbe ])",
    "",
    "unfoldable pub model_cache_meta_matches : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool",
    "model_cache_meta_matches schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches = ((schema_ok) && (((exe_known) && (((exe_matches) && (((mtime_known) && (((mtime_matches) && (((auth_known) && (auth_matches))))))))))))",
    "",
    "unfoldable pub decide_model_cache_action : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction",
    "decide_model_cache_action forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches now fetched_at ttl = (decide_cache_action (forced) (has_entries) ((model_cache_meta_matches (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches))) (now) (fetched_at) (ttl))",
    "",
    "unfoldable pub decide_model_refresh_source : Bool → Bool → Bool → Bool → CacheAction → Bool → Bool → ℕ → ℕ → ModelRefreshSource",
    "decide_model_refresh_source gate_allowed forced allow_network aborted disk_action probed_ok probed_meta_matches probed_at disk_at = (elim (gate_allowed) [ false ↦ RefreshUseStatic | true ↦ (elim (forced) [ true ↦ (cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)) | false ↦ (elim (disk_action) [ UseCached ↦ (cond (((((probed_ok) && (probed_meta_matches))) && ((ltb (disk_at) (probed_at))))) (RefreshUseProbed) (RefreshUseDisk)) | RunProbe ↦ (cond (((probed_ok) && (probed_meta_matches))) (RefreshUseProbed) ((cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)))) ]) ]) ])",
    "",
    "unfoldable pub decide_executable : ExeSlot → ExeSlot → ExeDecision",
    "decide_executable env_slot setting_slot = (elim (env_slot) [ ExePresent ↦ ExeUseEnv | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ (elim (setting_slot) [ ExePresent ↦ ExeUseSetting | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ ExeSearchPath ]) ])",
    "",
    "unfoldable pub should_resume_conversation : ResumeSetting → Bool → Bool",
    "should_resume_conversation mode has_conversation = (elim (mode) [ ResumeAuto ↦ (elim (has_conversation) [ true ↦ true | false ↦ false ]) | ResumeOff ↦ false ])",
    "",
    "unfoldable pub is_gate_allow : GateVerdict → Bool",
    "is_gate_allow v = (elim (v) [ GateAllow b2r_local168 ↦ true | GateDeny b2r_local169 ↦ false ])"
  ] : List<&2, String>}:
  {==}

def file_text_exact() -> {unlines(show_file(spec())) == "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\nfrom Prim.Native.Nat use ◌-◌\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data ConfigSource : Type 0 where\n  NoConfig : ConfigSource\n  JsoncConfig : ConfigSource\n  JsonConfig : ConfigSource\n\npub data TriFlag : Type 0 where\n  FlagUnset : TriFlag\n  FlagOn : TriFlag\n  FlagOff : TriFlag\n\npub data EnvBoolParse : Type 0 where\n  EnvAbsent : EnvBoolParse\n  EnvTrue : EnvBoolParse\n  EnvFalse : EnvBoolParse\n  EnvGarbage : EnvBoolParse\n\npub data AuthKind : Type 0 where\n  GeminiKey : AuthKind\n  AgentPlatform : AuthKind\n  OauthPersonal : AuthKind\n  OauthBusiness : AuthKind\n\npub data AuthSetting : Type 0 where\n  AuthUnset : AuthSetting\n  AuthValid : AuthKind → AuthSetting\n  AuthInvalid : AuthSetting\n\npub data DenyCode : Type 0 where\n  DenyNone : DenyCode\n  DenyInvalidAuth : DenyCode\n  DenyDisabled : DenyCode\n  DenyNotOptedIn : DenyCode\n  DenyEnvGarbage : DenyCode\n\npub data GateVerdict : Type 0 where\n  GateAllow : AuthKind → GateVerdict\n  GateDeny : DenyCode → GateVerdict\n\npub data ProviderOp : Type 0 where\n  OpAvailability : ProviderOp\n  OpAuthCheck : ProviderOp\n  OpResolveAmbient : ProviderOp\n  OpLogin : ProviderOp\n  OpRefreshToken : ProviderOp\n  OpRefreshModels : ProviderOp\n  OpFallback : ProviderOp\n  OpStream : ProviderOp\n\npub data CacheAction : Type 0 where\n  UseCached : CacheAction\n  RunProbe : CacheAction\n\npub data ModelRefreshSource : Type 0 where\n  RefreshUseProbed : ModelRefreshSource\n  RefreshUseDisk : ModelRefreshSource\n  RefreshRunProbe : ModelRefreshSource\n  RefreshUseStatic : ModelRefreshSource\n\npub data ExeSlot : Type 0 where\n  ExeMissing : ExeSlot\n  ExePresent : ExeSlot\n  ExeNotExecutable : ExeSlot\n\npub data ExeDecision : Type 0 where\n  ExeUseEnv : ExeDecision\n  ExeUseSetting : ExeDecision\n  ExeSearchPath : ExeDecision\n  ExeFailClosed : ExeDecision\n\npub data ResumeSetting : Type 0 where\n  ResumeAuto : ResumeSetting\n  ResumeOff : ResumeSetting\n\nunfoldable pub resolve_global_source : Bool → Bool → ConfigSource\nresolve_global_source has_jsonc has_json = (elim (has_jsonc) [ true ↦ JsoncConfig | false ↦ (elim (has_json) [ true ↦ JsonConfig | false ↦ NoConfig ]) ])\n\nunfoldable pub merge_env_enabled : TriFlag → EnvBoolParse → TriFlag\nmerge_env_enabled global_flag env_flag = (elim (env_flag) [ EnvTrue ↦ FlagOn | EnvFalse ↦ FlagOff | EnvGarbage ↦ FlagOff | EnvAbsent ↦ global_flag ])\n\nunfoldable pub merge_auth_setting : AuthSetting → AuthSetting → AuthSetting\nmerge_auth_setting global_auth env_auth = (elim (env_auth) [ AuthUnset ↦ global_auth | AuthValid b2r_local0 ↦ (AuthValid (b2r_local0)) | AuthInvalid ↦ AuthInvalid ])\n\nunfoldable pub effective_auth_kind : AuthSetting → AuthKind\neffective_auth_kind setting = (elim (setting) [ AuthValid b2r_local1 ↦ b2r_local1 | AuthUnset ↦ GeminiKey | AuthInvalid ↦ GeminiKey ])\n\nunfoldable pub gate_with_kind : AuthKind → EnvBoolParse → TriFlag → Bool → GateVerdict\ngate_with_kind kind env_flag global_flag has_sentinel = (elim (env_flag) [ EnvGarbage ↦ (GateDeny (DenyEnvGarbage)) | EnvFalse ↦ (GateDeny (DenyDisabled)) | EnvTrue ↦ (GateAllow (kind)) | EnvAbsent ↦ (elim (global_flag) [ FlagOff ↦ (GateDeny (DenyDisabled)) | FlagOn ↦ (GateAllow (kind)) | FlagUnset ↦ (elim (has_sentinel) [ true ↦ (GateAllow (kind)) | false ↦ (GateDeny (DenyNotOptedIn)) ]) ]) ])\n\nunfoldable pub decide_provider_gate : ProviderOp → AuthSetting → TriFlag → EnvBoolParse → Bool → GateVerdict\ndecide_provider_gate op auth global_flag env_flag has_sentinel = (elim (auth) [ AuthInvalid ↦ (GateDeny (DenyInvalidAuth)) | AuthUnset ↦ (gate_with_kind (GeminiKey) (env_flag) (global_flag) (has_sentinel)) | AuthValid b2r_local2 ↦ (gate_with_kind (b2r_local2) (env_flag) (global_flag) (has_sentinel)) ])\n\nunfoldable pub decide_subscription_enabled : TriFlag → EnvBoolParse → AuthSetting → Bool → TriFlag → EnvBoolParse → Bool\ndecide_subscription_enabled provider_flag provider_env provider_auth has_sentinel sub_flag sub_env = (elim (sub_flag) [ FlagOn ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ true ]) | FlagOff ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) | FlagUnset ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) ])\n\nunfoldable pub decide_cache_action : Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction\ndecide_cache_action forced cached_ok meta_matches now checked_at ttl = (elim (forced) [ false ↦ (elim (cached_ok) [ true ↦ (elim (meta_matches) [ true ↦ (cond ((ltb (now) (checked_at))) (RunProbe) ((cond ((ltb (((now) - (checked_at))) (ttl))) (UseCached) (RunProbe)))) | false ↦ RunProbe ]) | false ↦ RunProbe ]) | true ↦ RunProbe ])\n\nunfoldable pub model_cache_meta_matches : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool\nmodel_cache_meta_matches schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches = ((schema_ok) && (((exe_known) && (((exe_matches) && (((mtime_known) && (((mtime_matches) && (((auth_known) && (auth_matches))))))))))))\n\nunfoldable pub decide_model_cache_action : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction\ndecide_model_cache_action forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches now fetched_at ttl = (decide_cache_action (forced) (has_entries) ((model_cache_meta_matches (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches))) (now) (fetched_at) (ttl))\n\nunfoldable pub decide_model_refresh_source : Bool → Bool → Bool → Bool → CacheAction → Bool → Bool → ℕ → ℕ → ModelRefreshSource\ndecide_model_refresh_source gate_allowed forced allow_network aborted disk_action probed_ok probed_meta_matches probed_at disk_at = (elim (gate_allowed) [ false ↦ RefreshUseStatic | true ↦ (elim (forced) [ true ↦ (cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)) | false ↦ (elim (disk_action) [ UseCached ↦ (cond (((((probed_ok) && (probed_meta_matches))) && ((ltb (disk_at) (probed_at))))) (RefreshUseProbed) (RefreshUseDisk)) | RunProbe ↦ (cond (((probed_ok) && (probed_meta_matches))) (RefreshUseProbed) ((cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)))) ]) ]) ])\n\nunfoldable pub decide_executable : ExeSlot → ExeSlot → ExeDecision\ndecide_executable env_slot setting_slot = (elim (env_slot) [ ExePresent ↦ ExeUseEnv | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ (elim (setting_slot) [ ExePresent ↦ ExeUseSetting | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ ExeSearchPath ]) ])\n\nunfoldable pub should_resume_conversation : ResumeSetting → Bool → Bool\nshould_resume_conversation mode has_conversation = (elim (mode) [ ResumeAuto ↦ (elim (has_conversation) [ true ↦ true | false ↦ false ]) | ResumeOff ↦ false ])\n\nunfoldable pub is_gate_allow : GateVerdict → Bool\nis_gate_allow v = (elim (v) [ GateAllow b2r_local168 ↦ true | GateDeny b2r_local169 ↦ false ])\n" : String}:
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

def rg_of_n_4(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "thUnset"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "thValid"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "thInvalid"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_3(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 117), _ => lazy_rgs(U32.is_eq(c, 103), _ => lazy_rgs(String.eq(r, "entPlatform"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_4(r), _ => None{}))

def rg_of_n_2(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_3(c, r)

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "one"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "otOptedIn"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_12(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 73), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "isabled"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 69), _ => lazy_rgs(String.eq(r, "nvGarbage"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "nvalidAuth"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 78), _ => rg_of_n_13(r), _ => None{})))

def rg_of_n_11(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_12(c, r)

def rg_of_go_10(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 121), _ => rg_of_n_11(r), _ => None{})

def rg_of_n_9(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_10(c, r)

def rg_of_go_8(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_9(r), _ => None{})

def rg_of_n_7(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_8(c, r)

def rg_of_go_6(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_7(r), _ => None{})

def rg_of_n_5(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_6(c, r)

def rg_of_go_19(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "bsent"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 71), _ => lazy_rgs(String.eq(r, "arbage"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 84), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_go_17(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 118), _ => rg_of_n_18(r), _ => None{})

def rg_of_n_16(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_17(c, r)

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "seEnv"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "seSetting"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_23(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "ailClosed"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 77), _ => lazy_rgs(String.eq(r, "issing"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "otExecutable"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "resent"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "earchPath"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 85), _ => rg_of_n_24(r), _ => None{}))))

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

def rg_of_go_15(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 120), _ => lazy_rgs(U32.is_eq(c, 110), _ => rg_of_n_16(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 120), _ => rg_of_n_20(r), _ => None{}))

def rg_of_n_14(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_15(c, r)

def rg_of_n_25(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "lagUnset"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "lagOn"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "lagOff"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_n_26(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eminiKey"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ateAllow"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => lazy_rgs(String.eq(s, "ateDeny"), _ => Some{Rgs{[Free{}], [Free{}], Free{}}}, _ => None{})))

def rg_of_n_27(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "soncConfig"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "sonConfig"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_30(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "uthPersonal"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "uthBusiness"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_33(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "vailability"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "uthCheck"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_34(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "esolveAmbient"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "efreshToken"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "efreshModels"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_32(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 76), _ => lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_33(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "allback"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 76), _ => lazy_rgs(String.eq(r, "ogin"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_34(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "tream"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_31(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_32(c, r)

def rg_of_go_29(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_30(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_31(r), _ => None{}))

def rg_of_n_28(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_29(c, r)

def rg_of_n_49(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "seProbed"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "seDisk"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "seStatic"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_48(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 82), _ => lazy_rgs(String.eq(r, "unProbe"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 85), _ => rg_of_n_49(r), _ => None{}))

def rg_of_n_47(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_48(c, r)

def rg_of_go_46(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 104), _ => rg_of_n_47(r), _ => None{})

def rg_of_n_45(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_46(c, r)

def rg_of_go_44(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_45(r), _ => None{})

def rg_of_n_43(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_44(c, r)

def rg_of_go_42(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_43(r), _ => None{})

def rg_of_n_41(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_42(c, r)

def rg_of_go_40(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_41(r), _ => None{})

def rg_of_n_39(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_40(c, r)

def rg_of_n_50(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "umeAuto"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "umeOff"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_38(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 102), _ => rg_of_n_39(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_50(r), _ => None{}))

def rg_of_n_37(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_38(c, r)

def rg_of_go_36(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 117), _ => lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_37(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 117), _ => lazy_rgs(String.eq(r, "nProbe"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_35(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_36(c, r)

def rg_of_n_65(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "odel_cache_action"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "odel_refresh_source"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_go_64(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_eq(c, 99), _ => lazy_rgs(String.eq(r, "ache_action"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "xecutable"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_65(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_eq(c, 112), _ => lazy_rgs(String.eq(r, "rovider_gate"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 115), _ => lazy_rgs(String.eq(r, "ubscription_enabled"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}))))

def rg_of_n_63(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_64(c, r)

def rg_of_go_62(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_63(r), _ => None{})

def rg_of_n_61(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_62(c, r)

def rg_of_go_60(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_61(r), _ => None{})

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
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_57(r), _ => None{})

def rg_of_n_55(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_56(c, r)

def rg_of_go_54(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_55(r), _ => None{})

def rg_of_n_53(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_54(c, r)

def rg_of_go_52(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_53(r), _ => None{})

def rg_of_n_51(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_52(c, r)

def rg_of_n_66(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "erge_env_enabled"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "erge_auth_setting"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "odel_cache_meta_matches"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{})))

def rg_of_n_67(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "uc"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => lazy_rgs(String.eq(s, "hould_resume_conversation"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 100), _ => lazy_rgs(U32.is_lt(c, 74), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_lt(c, 68), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 68), _ => rg_of_n_5(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_eq(c, 69), _ => rg_of_n_14(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_eq(c, 70), _ => rg_of_n_25(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 71), _ => rg_of_n_26(r), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 74), _ => rg_of_n_27(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "oConfig"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 79), _ => rg_of_n_28(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_35(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 85), _ => lazy_rgs(String.eq(r, "seCached"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))))), _ => lazy_rgs(U32.is_lt(c, 109), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_lt(c, 101), _ => lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_51(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 101), _ => lazy_rgs(String.eq(r, "ffective_auth_kind"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 103), _ => lazy_rgs(U32.is_eq(c, 102), _ => lazy_rgs(String.eq(r, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 105), _ => lazy_rgs(U32.is_eq(c, 103), _ => lazy_rgs(String.eq(r, "ate_with_kind"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 105), _ => lazy_rgs(String.eq(r, "s_gate_allow"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{})))), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_66(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => lazy_rgs(String.eq(r, "esolve_global_source"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_67(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{}))))))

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
law data_count_ConfigSource:
  {data_ctor_count(spec(), "ConfigSource") == Some{3n} : Maybe<&2, Nat>}
def data_count_ConfigSource():
  {==}

law ctor_sig_NoConfig:
  {find_ctor(spec(), "ConfigSource", "NoConfig") == Some{CtorDecl{"NoConfig", map_antt([]), antt_type(T_ConfigSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoConfig():
  {==}

law ctor_open_NoConfig:
  {open(name("NoConfig", [])) == Some{Open{"NoConfig", []}} : Maybe<&2, Open>}
def ctor_open_NoConfig():
  {==}

law ctor_sig_JsoncConfig:
  {find_ctor(spec(), "ConfigSource", "JsoncConfig") == Some{CtorDecl{"JsoncConfig", map_antt([]), antt_type(T_ConfigSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_JsoncConfig():
  {==}

law ctor_open_JsoncConfig:
  {open(name("JsoncConfig", [])) == Some{Open{"JsoncConfig", []}} : Maybe<&2, Open>}
def ctor_open_JsoncConfig():
  {==}

law ctor_sig_JsonConfig:
  {find_ctor(spec(), "ConfigSource", "JsonConfig") == Some{CtorDecl{"JsonConfig", map_antt([]), antt_type(T_ConfigSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_JsonConfig():
  {==}

law ctor_open_JsonConfig:
  {open(name("JsonConfig", [])) == Some{Open{"JsonConfig", []}} : Maybe<&2, Open>}
def ctor_open_JsonConfig():
  {==}

law data_roundtrip_ConfigSource:
  for +x: K.ConfigSource
  {apply_open(open(Ok{T_ConfigSource{}, x})) == Ok{T_ConfigSource{}, x} : Val}
def data_roundtrip_ConfigSource(x):
  match x:
    case K.NoConfig{}: {==}
    case K.JsoncConfig{}: {==}
    case K.JsonConfig{}: {==}

law data_closed_ConfigSource:
  for +x: K.ConfigSource
  {ctor_in_data(spec(), "ConfigSource", open_name(open(Ok{T_ConfigSource{}, x}))) == True{} : Bool}
def data_closed_ConfigSource(x):
  match x:
    case K.NoConfig{}: {==}
    case K.JsoncConfig{}: {==}
    case K.JsonConfig{}: {==}

law data_count_TriFlag:
  {data_ctor_count(spec(), "TriFlag") == Some{3n} : Maybe<&2, Nat>}
def data_count_TriFlag():
  {==}

law ctor_sig_FlagUnset:
  {find_ctor(spec(), "TriFlag", "FlagUnset") == Some{CtorDecl{"FlagUnset", map_antt([]), antt_type(T_TriFlag{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FlagUnset():
  {==}

law ctor_open_FlagUnset:
  {open(name("FlagUnset", [])) == Some{Open{"FlagUnset", []}} : Maybe<&2, Open>}
def ctor_open_FlagUnset():
  {==}

law ctor_sig_FlagOn:
  {find_ctor(spec(), "TriFlag", "FlagOn") == Some{CtorDecl{"FlagOn", map_antt([]), antt_type(T_TriFlag{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FlagOn():
  {==}

law ctor_open_FlagOn:
  {open(name("FlagOn", [])) == Some{Open{"FlagOn", []}} : Maybe<&2, Open>}
def ctor_open_FlagOn():
  {==}

law ctor_sig_FlagOff:
  {find_ctor(spec(), "TriFlag", "FlagOff") == Some{CtorDecl{"FlagOff", map_antt([]), antt_type(T_TriFlag{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FlagOff():
  {==}

law ctor_open_FlagOff:
  {open(name("FlagOff", [])) == Some{Open{"FlagOff", []}} : Maybe<&2, Open>}
def ctor_open_FlagOff():
  {==}

law data_roundtrip_TriFlag:
  for +x: K.TriFlag
  {apply_open(open(Ok{T_TriFlag{}, x})) == Ok{T_TriFlag{}, x} : Val}
def data_roundtrip_TriFlag(x):
  match x:
    case K.FlagUnset{}: {==}
    case K.FlagOn{}: {==}
    case K.FlagOff{}: {==}

law data_closed_TriFlag:
  for +x: K.TriFlag
  {ctor_in_data(spec(), "TriFlag", open_name(open(Ok{T_TriFlag{}, x}))) == True{} : Bool}
def data_closed_TriFlag(x):
  match x:
    case K.FlagUnset{}: {==}
    case K.FlagOn{}: {==}
    case K.FlagOff{}: {==}

law data_count_EnvBoolParse:
  {data_ctor_count(spec(), "EnvBoolParse") == Some{4n} : Maybe<&2, Nat>}
def data_count_EnvBoolParse():
  {==}

law ctor_sig_EnvAbsent:
  {find_ctor(spec(), "EnvBoolParse", "EnvAbsent") == Some{CtorDecl{"EnvAbsent", map_antt([]), antt_type(T_EnvBoolParse{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EnvAbsent():
  {==}

law ctor_open_EnvAbsent:
  {open(name("EnvAbsent", [])) == Some{Open{"EnvAbsent", []}} : Maybe<&2, Open>}
def ctor_open_EnvAbsent():
  {==}

law ctor_sig_EnvTrue:
  {find_ctor(spec(), "EnvBoolParse", "EnvTrue") == Some{CtorDecl{"EnvTrue", map_antt([]), antt_type(T_EnvBoolParse{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EnvTrue():
  {==}

law ctor_open_EnvTrue:
  {open(name("EnvTrue", [])) == Some{Open{"EnvTrue", []}} : Maybe<&2, Open>}
def ctor_open_EnvTrue():
  {==}

law ctor_sig_EnvFalse:
  {find_ctor(spec(), "EnvBoolParse", "EnvFalse") == Some{CtorDecl{"EnvFalse", map_antt([]), antt_type(T_EnvBoolParse{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EnvFalse():
  {==}

law ctor_open_EnvFalse:
  {open(name("EnvFalse", [])) == Some{Open{"EnvFalse", []}} : Maybe<&2, Open>}
def ctor_open_EnvFalse():
  {==}

law ctor_sig_EnvGarbage:
  {find_ctor(spec(), "EnvBoolParse", "EnvGarbage") == Some{CtorDecl{"EnvGarbage", map_antt([]), antt_type(T_EnvBoolParse{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_EnvGarbage():
  {==}

law ctor_open_EnvGarbage:
  {open(name("EnvGarbage", [])) == Some{Open{"EnvGarbage", []}} : Maybe<&2, Open>}
def ctor_open_EnvGarbage():
  {==}

law data_roundtrip_EnvBoolParse:
  for +x: K.EnvBoolParse
  {apply_open(open(Ok{T_EnvBoolParse{}, x})) == Ok{T_EnvBoolParse{}, x} : Val}
def data_roundtrip_EnvBoolParse(x):
  match x:
    case K.EnvAbsent{}: {==}
    case K.EnvTrue{}: {==}
    case K.EnvFalse{}: {==}
    case K.EnvGarbage{}: {==}

law data_closed_EnvBoolParse:
  for +x: K.EnvBoolParse
  {ctor_in_data(spec(), "EnvBoolParse", open_name(open(Ok{T_EnvBoolParse{}, x}))) == True{} : Bool}
def data_closed_EnvBoolParse(x):
  match x:
    case K.EnvAbsent{}: {==}
    case K.EnvTrue{}: {==}
    case K.EnvFalse{}: {==}
    case K.EnvGarbage{}: {==}

law data_count_AuthKind:
  {data_ctor_count(spec(), "AuthKind") == Some{4n} : Maybe<&2, Nat>}
def data_count_AuthKind():
  {==}

law ctor_sig_GeminiKey:
  {find_ctor(spec(), "AuthKind", "GeminiKey") == Some{CtorDecl{"GeminiKey", map_antt([]), antt_type(T_AuthKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GeminiKey():
  {==}

law ctor_open_GeminiKey:
  {open(name("GeminiKey", [])) == Some{Open{"GeminiKey", []}} : Maybe<&2, Open>}
def ctor_open_GeminiKey():
  {==}

law ctor_sig_AgentPlatform:
  {find_ctor(spec(), "AuthKind", "AgentPlatform") == Some{CtorDecl{"AgentPlatform", map_antt([]), antt_type(T_AuthKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_AgentPlatform():
  {==}

law ctor_open_AgentPlatform:
  {open(name("AgentPlatform", [])) == Some{Open{"AgentPlatform", []}} : Maybe<&2, Open>}
def ctor_open_AgentPlatform():
  {==}

law ctor_sig_OauthPersonal:
  {find_ctor(spec(), "AuthKind", "OauthPersonal") == Some{CtorDecl{"OauthPersonal", map_antt([]), antt_type(T_AuthKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OauthPersonal():
  {==}

law ctor_open_OauthPersonal:
  {open(name("OauthPersonal", [])) == Some{Open{"OauthPersonal", []}} : Maybe<&2, Open>}
def ctor_open_OauthPersonal():
  {==}

law ctor_sig_OauthBusiness:
  {find_ctor(spec(), "AuthKind", "OauthBusiness") == Some{CtorDecl{"OauthBusiness", map_antt([]), antt_type(T_AuthKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OauthBusiness():
  {==}

law ctor_open_OauthBusiness:
  {open(name("OauthBusiness", [])) == Some{Open{"OauthBusiness", []}} : Maybe<&2, Open>}
def ctor_open_OauthBusiness():
  {==}

law data_roundtrip_AuthKind:
  for +x: K.AuthKind
  {apply_open(open(Ok{T_AuthKind{}, x})) == Ok{T_AuthKind{}, x} : Val}
def data_roundtrip_AuthKind(x):
  match x:
    case K.GeminiKey{}: {==}
    case K.AgentPlatform{}: {==}
    case K.OauthPersonal{}: {==}
    case K.OauthBusiness{}: {==}

law data_closed_AuthKind:
  for +x: K.AuthKind
  {ctor_in_data(spec(), "AuthKind", open_name(open(Ok{T_AuthKind{}, x}))) == True{} : Bool}
def data_closed_AuthKind(x):
  match x:
    case K.GeminiKey{}: {==}
    case K.AgentPlatform{}: {==}
    case K.OauthPersonal{}: {==}
    case K.OauthBusiness{}: {==}

law data_count_AuthSetting:
  {data_ctor_count(spec(), "AuthSetting") == Some{3n} : Maybe<&2, Nat>}
def data_count_AuthSetting():
  {==}

law ctor_sig_AuthUnset:
  {find_ctor(spec(), "AuthSetting", "AuthUnset") == Some{CtorDecl{"AuthUnset", map_antt([]), antt_type(T_AuthSetting{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_AuthUnset():
  {==}

law ctor_open_AuthUnset:
  {open(name("AuthUnset", [])) == Some{Open{"AuthUnset", []}} : Maybe<&2, Open>}
def ctor_open_AuthUnset():
  {==}

law ctor_sig_AuthValid:
  {find_ctor(spec(), "AuthSetting", "AuthValid") == Some{CtorDecl{"AuthValid", map_antt([T_AuthKind{}]), antt_type(T_AuthSetting{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_AuthValid():
  {==}

law ctor_open_AuthValid:
  for +a0: K.AuthKind
  {open(name("AuthValid", [Ok{T_AuthKind{}, a0}])) == Some{Open{"AuthValid", [Ok{T_AuthKind{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_AuthValid(a0):
  {==}

law ctor_sig_AuthInvalid:
  {find_ctor(spec(), "AuthSetting", "AuthInvalid") == Some{CtorDecl{"AuthInvalid", map_antt([]), antt_type(T_AuthSetting{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_AuthInvalid():
  {==}

law ctor_open_AuthInvalid:
  {open(name("AuthInvalid", [])) == Some{Open{"AuthInvalid", []}} : Maybe<&2, Open>}
def ctor_open_AuthInvalid():
  {==}

law data_roundtrip_AuthSetting:
  for +x: K.AuthSetting
  {apply_open(open(Ok{T_AuthSetting{}, x})) == Ok{T_AuthSetting{}, x} : Val}
def data_roundtrip_AuthSetting(x):
  match x:
    case K.AuthUnset{}: {==}
    case K.AuthValid{a0}: {==}
    case K.AuthInvalid{}: {==}

law data_closed_AuthSetting:
  for +x: K.AuthSetting
  {ctor_in_data(spec(), "AuthSetting", open_name(open(Ok{T_AuthSetting{}, x}))) == True{} : Bool}
def data_closed_AuthSetting(x):
  match x:
    case K.AuthUnset{}: {==}
    case K.AuthValid{a0}: {==}
    case K.AuthInvalid{}: {==}

law data_count_DenyCode:
  {data_ctor_count(spec(), "DenyCode") == Some{5n} : Maybe<&2, Nat>}
def data_count_DenyCode():
  {==}

law ctor_sig_DenyNone:
  {find_ctor(spec(), "DenyCode", "DenyNone") == Some{CtorDecl{"DenyNone", map_antt([]), antt_type(T_DenyCode{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DenyNone():
  {==}

law ctor_open_DenyNone:
  {open(name("DenyNone", [])) == Some{Open{"DenyNone", []}} : Maybe<&2, Open>}
def ctor_open_DenyNone():
  {==}

law ctor_sig_DenyInvalidAuth:
  {find_ctor(spec(), "DenyCode", "DenyInvalidAuth") == Some{CtorDecl{"DenyInvalidAuth", map_antt([]), antt_type(T_DenyCode{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DenyInvalidAuth():
  {==}

law ctor_open_DenyInvalidAuth:
  {open(name("DenyInvalidAuth", [])) == Some{Open{"DenyInvalidAuth", []}} : Maybe<&2, Open>}
def ctor_open_DenyInvalidAuth():
  {==}

law ctor_sig_DenyDisabled:
  {find_ctor(spec(), "DenyCode", "DenyDisabled") == Some{CtorDecl{"DenyDisabled", map_antt([]), antt_type(T_DenyCode{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DenyDisabled():
  {==}

law ctor_open_DenyDisabled:
  {open(name("DenyDisabled", [])) == Some{Open{"DenyDisabled", []}} : Maybe<&2, Open>}
def ctor_open_DenyDisabled():
  {==}

law ctor_sig_DenyNotOptedIn:
  {find_ctor(spec(), "DenyCode", "DenyNotOptedIn") == Some{CtorDecl{"DenyNotOptedIn", map_antt([]), antt_type(T_DenyCode{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DenyNotOptedIn():
  {==}

law ctor_open_DenyNotOptedIn:
  {open(name("DenyNotOptedIn", [])) == Some{Open{"DenyNotOptedIn", []}} : Maybe<&2, Open>}
def ctor_open_DenyNotOptedIn():
  {==}

law ctor_sig_DenyEnvGarbage:
  {find_ctor(spec(), "DenyCode", "DenyEnvGarbage") == Some{CtorDecl{"DenyEnvGarbage", map_antt([]), antt_type(T_DenyCode{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_DenyEnvGarbage():
  {==}

law ctor_open_DenyEnvGarbage:
  {open(name("DenyEnvGarbage", [])) == Some{Open{"DenyEnvGarbage", []}} : Maybe<&2, Open>}
def ctor_open_DenyEnvGarbage():
  {==}

law data_roundtrip_DenyCode:
  for +x: K.DenyCode
  {apply_open(open(Ok{T_DenyCode{}, x})) == Ok{T_DenyCode{}, x} : Val}
def data_roundtrip_DenyCode(x):
  match x:
    case K.DenyNone{}: {==}
    case K.DenyInvalidAuth{}: {==}
    case K.DenyDisabled{}: {==}
    case K.DenyNotOptedIn{}: {==}
    case K.DenyEnvGarbage{}: {==}

law data_closed_DenyCode:
  for +x: K.DenyCode
  {ctor_in_data(spec(), "DenyCode", open_name(open(Ok{T_DenyCode{}, x}))) == True{} : Bool}
def data_closed_DenyCode(x):
  match x:
    case K.DenyNone{}: {==}
    case K.DenyInvalidAuth{}: {==}
    case K.DenyDisabled{}: {==}
    case K.DenyNotOptedIn{}: {==}
    case K.DenyEnvGarbage{}: {==}

law data_count_GateVerdict:
  {data_ctor_count(spec(), "GateVerdict") == Some{2n} : Maybe<&2, Nat>}
def data_count_GateVerdict():
  {==}

law ctor_sig_GateAllow:
  {find_ctor(spec(), "GateVerdict", "GateAllow") == Some{CtorDecl{"GateAllow", map_antt([T_AuthKind{}]), antt_type(T_GateVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GateAllow():
  {==}

law ctor_open_GateAllow:
  for +a0: K.AuthKind
  {open(name("GateAllow", [Ok{T_AuthKind{}, a0}])) == Some{Open{"GateAllow", [Ok{T_AuthKind{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_GateAllow(a0):
  {==}

law ctor_sig_GateDeny:
  {find_ctor(spec(), "GateVerdict", "GateDeny") == Some{CtorDecl{"GateDeny", map_antt([T_DenyCode{}]), antt_type(T_GateVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_GateDeny():
  {==}

law ctor_open_GateDeny:
  for +a0: K.DenyCode
  {open(name("GateDeny", [Ok{T_DenyCode{}, a0}])) == Some{Open{"GateDeny", [Ok{T_DenyCode{}, a0}]}} : Maybe<&2, Open>}
def ctor_open_GateDeny(a0):
  {==}

law data_roundtrip_GateVerdict:
  for +x: K.GateVerdict
  {apply_open(open(Ok{T_GateVerdict{}, x})) == Ok{T_GateVerdict{}, x} : Val}
def data_roundtrip_GateVerdict(x):
  match x:
    case K.GateAllow{a0}: {==}
    case K.GateDeny{a0}: {==}

law data_closed_GateVerdict:
  for +x: K.GateVerdict
  {ctor_in_data(spec(), "GateVerdict", open_name(open(Ok{T_GateVerdict{}, x}))) == True{} : Bool}
def data_closed_GateVerdict(x):
  match x:
    case K.GateAllow{a0}: {==}
    case K.GateDeny{a0}: {==}

law data_count_ProviderOp:
  {data_ctor_count(spec(), "ProviderOp") == Some{8n} : Maybe<&2, Nat>}
def data_count_ProviderOp():
  {==}

law ctor_sig_OpAvailability:
  {find_ctor(spec(), "ProviderOp", "OpAvailability") == Some{CtorDecl{"OpAvailability", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpAvailability():
  {==}

law ctor_open_OpAvailability:
  {open(name("OpAvailability", [])) == Some{Open{"OpAvailability", []}} : Maybe<&2, Open>}
def ctor_open_OpAvailability():
  {==}

law ctor_sig_OpAuthCheck:
  {find_ctor(spec(), "ProviderOp", "OpAuthCheck") == Some{CtorDecl{"OpAuthCheck", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpAuthCheck():
  {==}

law ctor_open_OpAuthCheck:
  {open(name("OpAuthCheck", [])) == Some{Open{"OpAuthCheck", []}} : Maybe<&2, Open>}
def ctor_open_OpAuthCheck():
  {==}

law ctor_sig_OpResolveAmbient:
  {find_ctor(spec(), "ProviderOp", "OpResolveAmbient") == Some{CtorDecl{"OpResolveAmbient", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpResolveAmbient():
  {==}

law ctor_open_OpResolveAmbient:
  {open(name("OpResolveAmbient", [])) == Some{Open{"OpResolveAmbient", []}} : Maybe<&2, Open>}
def ctor_open_OpResolveAmbient():
  {==}

law ctor_sig_OpLogin:
  {find_ctor(spec(), "ProviderOp", "OpLogin") == Some{CtorDecl{"OpLogin", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpLogin():
  {==}

law ctor_open_OpLogin:
  {open(name("OpLogin", [])) == Some{Open{"OpLogin", []}} : Maybe<&2, Open>}
def ctor_open_OpLogin():
  {==}

law ctor_sig_OpRefreshToken:
  {find_ctor(spec(), "ProviderOp", "OpRefreshToken") == Some{CtorDecl{"OpRefreshToken", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpRefreshToken():
  {==}

law ctor_open_OpRefreshToken:
  {open(name("OpRefreshToken", [])) == Some{Open{"OpRefreshToken", []}} : Maybe<&2, Open>}
def ctor_open_OpRefreshToken():
  {==}

law ctor_sig_OpRefreshModels:
  {find_ctor(spec(), "ProviderOp", "OpRefreshModels") == Some{CtorDecl{"OpRefreshModels", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpRefreshModels():
  {==}

law ctor_open_OpRefreshModels:
  {open(name("OpRefreshModels", [])) == Some{Open{"OpRefreshModels", []}} : Maybe<&2, Open>}
def ctor_open_OpRefreshModels():
  {==}

law ctor_sig_OpFallback:
  {find_ctor(spec(), "ProviderOp", "OpFallback") == Some{CtorDecl{"OpFallback", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpFallback():
  {==}

law ctor_open_OpFallback:
  {open(name("OpFallback", [])) == Some{Open{"OpFallback", []}} : Maybe<&2, Open>}
def ctor_open_OpFallback():
  {==}

law ctor_sig_OpStream:
  {find_ctor(spec(), "ProviderOp", "OpStream") == Some{CtorDecl{"OpStream", map_antt([]), antt_type(T_ProviderOp{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_OpStream():
  {==}

law ctor_open_OpStream:
  {open(name("OpStream", [])) == Some{Open{"OpStream", []}} : Maybe<&2, Open>}
def ctor_open_OpStream():
  {==}

law data_roundtrip_ProviderOp:
  for +x: K.ProviderOp
  {apply_open(open(Ok{T_ProviderOp{}, x})) == Ok{T_ProviderOp{}, x} : Val}
def data_roundtrip_ProviderOp(x):
  match x:
    case K.OpAvailability{}: {==}
    case K.OpAuthCheck{}: {==}
    case K.OpResolveAmbient{}: {==}
    case K.OpLogin{}: {==}
    case K.OpRefreshToken{}: {==}
    case K.OpRefreshModels{}: {==}
    case K.OpFallback{}: {==}
    case K.OpStream{}: {==}

law data_closed_ProviderOp:
  for +x: K.ProviderOp
  {ctor_in_data(spec(), "ProviderOp", open_name(open(Ok{T_ProviderOp{}, x}))) == True{} : Bool}
def data_closed_ProviderOp(x):
  match x:
    case K.OpAvailability{}: {==}
    case K.OpAuthCheck{}: {==}
    case K.OpResolveAmbient{}: {==}
    case K.OpLogin{}: {==}
    case K.OpRefreshToken{}: {==}
    case K.OpRefreshModels{}: {==}
    case K.OpFallback{}: {==}
    case K.OpStream{}: {==}

law data_count_CacheAction:
  {data_ctor_count(spec(), "CacheAction") == Some{2n} : Maybe<&2, Nat>}
def data_count_CacheAction():
  {==}

law ctor_sig_UseCached:
  {find_ctor(spec(), "CacheAction", "UseCached") == Some{CtorDecl{"UseCached", map_antt([]), antt_type(T_CacheAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_UseCached():
  {==}

law ctor_open_UseCached:
  {open(name("UseCached", [])) == Some{Open{"UseCached", []}} : Maybe<&2, Open>}
def ctor_open_UseCached():
  {==}

law ctor_sig_RunProbe:
  {find_ctor(spec(), "CacheAction", "RunProbe") == Some{CtorDecl{"RunProbe", map_antt([]), antt_type(T_CacheAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RunProbe():
  {==}

law ctor_open_RunProbe:
  {open(name("RunProbe", [])) == Some{Open{"RunProbe", []}} : Maybe<&2, Open>}
def ctor_open_RunProbe():
  {==}

law data_roundtrip_CacheAction:
  for +x: K.CacheAction
  {apply_open(open(Ok{T_CacheAction{}, x})) == Ok{T_CacheAction{}, x} : Val}
def data_roundtrip_CacheAction(x):
  match x:
    case K.UseCached{}: {==}
    case K.RunProbe{}: {==}

law data_closed_CacheAction:
  for +x: K.CacheAction
  {ctor_in_data(spec(), "CacheAction", open_name(open(Ok{T_CacheAction{}, x}))) == True{} : Bool}
def data_closed_CacheAction(x):
  match x:
    case K.UseCached{}: {==}
    case K.RunProbe{}: {==}

law data_count_ModelRefreshSource:
  {data_ctor_count(spec(), "ModelRefreshSource") == Some{4n} : Maybe<&2, Nat>}
def data_count_ModelRefreshSource():
  {==}

law ctor_sig_RefreshUseProbed:
  {find_ctor(spec(), "ModelRefreshSource", "RefreshUseProbed") == Some{CtorDecl{"RefreshUseProbed", map_antt([]), antt_type(T_ModelRefreshSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RefreshUseProbed():
  {==}

law ctor_open_RefreshUseProbed:
  {open(name("RefreshUseProbed", [])) == Some{Open{"RefreshUseProbed", []}} : Maybe<&2, Open>}
def ctor_open_RefreshUseProbed():
  {==}

law ctor_sig_RefreshUseDisk:
  {find_ctor(spec(), "ModelRefreshSource", "RefreshUseDisk") == Some{CtorDecl{"RefreshUseDisk", map_antt([]), antt_type(T_ModelRefreshSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RefreshUseDisk():
  {==}

law ctor_open_RefreshUseDisk:
  {open(name("RefreshUseDisk", [])) == Some{Open{"RefreshUseDisk", []}} : Maybe<&2, Open>}
def ctor_open_RefreshUseDisk():
  {==}

law ctor_sig_RefreshRunProbe:
  {find_ctor(spec(), "ModelRefreshSource", "RefreshRunProbe") == Some{CtorDecl{"RefreshRunProbe", map_antt([]), antt_type(T_ModelRefreshSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RefreshRunProbe():
  {==}

law ctor_open_RefreshRunProbe:
  {open(name("RefreshRunProbe", [])) == Some{Open{"RefreshRunProbe", []}} : Maybe<&2, Open>}
def ctor_open_RefreshRunProbe():
  {==}

law ctor_sig_RefreshUseStatic:
  {find_ctor(spec(), "ModelRefreshSource", "RefreshUseStatic") == Some{CtorDecl{"RefreshUseStatic", map_antt([]), antt_type(T_ModelRefreshSource{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RefreshUseStatic():
  {==}

law ctor_open_RefreshUseStatic:
  {open(name("RefreshUseStatic", [])) == Some{Open{"RefreshUseStatic", []}} : Maybe<&2, Open>}
def ctor_open_RefreshUseStatic():
  {==}

law data_roundtrip_ModelRefreshSource:
  for +x: K.ModelRefreshSource
  {apply_open(open(Ok{T_ModelRefreshSource{}, x})) == Ok{T_ModelRefreshSource{}, x} : Val}
def data_roundtrip_ModelRefreshSource(x):
  match x:
    case K.RefreshUseProbed{}: {==}
    case K.RefreshUseDisk{}: {==}
    case K.RefreshRunProbe{}: {==}
    case K.RefreshUseStatic{}: {==}

law data_closed_ModelRefreshSource:
  for +x: K.ModelRefreshSource
  {ctor_in_data(spec(), "ModelRefreshSource", open_name(open(Ok{T_ModelRefreshSource{}, x}))) == True{} : Bool}
def data_closed_ModelRefreshSource(x):
  match x:
    case K.RefreshUseProbed{}: {==}
    case K.RefreshUseDisk{}: {==}
    case K.RefreshRunProbe{}: {==}
    case K.RefreshUseStatic{}: {==}

law data_count_ExeSlot:
  {data_ctor_count(spec(), "ExeSlot") == Some{3n} : Maybe<&2, Nat>}
def data_count_ExeSlot():
  {==}

law ctor_sig_ExeMissing:
  {find_ctor(spec(), "ExeSlot", "ExeMissing") == Some{CtorDecl{"ExeMissing", map_antt([]), antt_type(T_ExeSlot{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeMissing():
  {==}

law ctor_open_ExeMissing:
  {open(name("ExeMissing", [])) == Some{Open{"ExeMissing", []}} : Maybe<&2, Open>}
def ctor_open_ExeMissing():
  {==}

law ctor_sig_ExePresent:
  {find_ctor(spec(), "ExeSlot", "ExePresent") == Some{CtorDecl{"ExePresent", map_antt([]), antt_type(T_ExeSlot{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExePresent():
  {==}

law ctor_open_ExePresent:
  {open(name("ExePresent", [])) == Some{Open{"ExePresent", []}} : Maybe<&2, Open>}
def ctor_open_ExePresent():
  {==}

law ctor_sig_ExeNotExecutable:
  {find_ctor(spec(), "ExeSlot", "ExeNotExecutable") == Some{CtorDecl{"ExeNotExecutable", map_antt([]), antt_type(T_ExeSlot{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeNotExecutable():
  {==}

law ctor_open_ExeNotExecutable:
  {open(name("ExeNotExecutable", [])) == Some{Open{"ExeNotExecutable", []}} : Maybe<&2, Open>}
def ctor_open_ExeNotExecutable():
  {==}

law data_roundtrip_ExeSlot:
  for +x: K.ExeSlot
  {apply_open(open(Ok{T_ExeSlot{}, x})) == Ok{T_ExeSlot{}, x} : Val}
def data_roundtrip_ExeSlot(x):
  match x:
    case K.ExeMissing{}: {==}
    case K.ExePresent{}: {==}
    case K.ExeNotExecutable{}: {==}

law data_closed_ExeSlot:
  for +x: K.ExeSlot
  {ctor_in_data(spec(), "ExeSlot", open_name(open(Ok{T_ExeSlot{}, x}))) == True{} : Bool}
def data_closed_ExeSlot(x):
  match x:
    case K.ExeMissing{}: {==}
    case K.ExePresent{}: {==}
    case K.ExeNotExecutable{}: {==}

law data_count_ExeDecision:
  {data_ctor_count(spec(), "ExeDecision") == Some{4n} : Maybe<&2, Nat>}
def data_count_ExeDecision():
  {==}

law ctor_sig_ExeUseEnv:
  {find_ctor(spec(), "ExeDecision", "ExeUseEnv") == Some{CtorDecl{"ExeUseEnv", map_antt([]), antt_type(T_ExeDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeUseEnv():
  {==}

law ctor_open_ExeUseEnv:
  {open(name("ExeUseEnv", [])) == Some{Open{"ExeUseEnv", []}} : Maybe<&2, Open>}
def ctor_open_ExeUseEnv():
  {==}

law ctor_sig_ExeUseSetting:
  {find_ctor(spec(), "ExeDecision", "ExeUseSetting") == Some{CtorDecl{"ExeUseSetting", map_antt([]), antt_type(T_ExeDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeUseSetting():
  {==}

law ctor_open_ExeUseSetting:
  {open(name("ExeUseSetting", [])) == Some{Open{"ExeUseSetting", []}} : Maybe<&2, Open>}
def ctor_open_ExeUseSetting():
  {==}

law ctor_sig_ExeSearchPath:
  {find_ctor(spec(), "ExeDecision", "ExeSearchPath") == Some{CtorDecl{"ExeSearchPath", map_antt([]), antt_type(T_ExeDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeSearchPath():
  {==}

law ctor_open_ExeSearchPath:
  {open(name("ExeSearchPath", [])) == Some{Open{"ExeSearchPath", []}} : Maybe<&2, Open>}
def ctor_open_ExeSearchPath():
  {==}

law ctor_sig_ExeFailClosed:
  {find_ctor(spec(), "ExeDecision", "ExeFailClosed") == Some{CtorDecl{"ExeFailClosed", map_antt([]), antt_type(T_ExeDecision{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ExeFailClosed():
  {==}

law ctor_open_ExeFailClosed:
  {open(name("ExeFailClosed", [])) == Some{Open{"ExeFailClosed", []}} : Maybe<&2, Open>}
def ctor_open_ExeFailClosed():
  {==}

law data_roundtrip_ExeDecision:
  for +x: K.ExeDecision
  {apply_open(open(Ok{T_ExeDecision{}, x})) == Ok{T_ExeDecision{}, x} : Val}
def data_roundtrip_ExeDecision(x):
  match x:
    case K.ExeUseEnv{}: {==}
    case K.ExeUseSetting{}: {==}
    case K.ExeSearchPath{}: {==}
    case K.ExeFailClosed{}: {==}

law data_closed_ExeDecision:
  for +x: K.ExeDecision
  {ctor_in_data(spec(), "ExeDecision", open_name(open(Ok{T_ExeDecision{}, x}))) == True{} : Bool}
def data_closed_ExeDecision(x):
  match x:
    case K.ExeUseEnv{}: {==}
    case K.ExeUseSetting{}: {==}
    case K.ExeSearchPath{}: {==}
    case K.ExeFailClosed{}: {==}

law data_count_ResumeSetting:
  {data_ctor_count(spec(), "ResumeSetting") == Some{2n} : Maybe<&2, Nat>}
def data_count_ResumeSetting():
  {==}

law ctor_sig_ResumeAuto:
  {find_ctor(spec(), "ResumeSetting", "ResumeAuto") == Some{CtorDecl{"ResumeAuto", map_antt([]), antt_type(T_ResumeSetting{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResumeAuto():
  {==}

law ctor_open_ResumeAuto:
  {open(name("ResumeAuto", [])) == Some{Open{"ResumeAuto", []}} : Maybe<&2, Open>}
def ctor_open_ResumeAuto():
  {==}

law ctor_sig_ResumeOff:
  {find_ctor(spec(), "ResumeSetting", "ResumeOff") == Some{CtorDecl{"ResumeOff", map_antt([]), antt_type(T_ResumeSetting{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ResumeOff():
  {==}

law ctor_open_ResumeOff:
  {open(name("ResumeOff", [])) == Some{Open{"ResumeOff", []}} : Maybe<&2, Open>}
def ctor_open_ResumeOff():
  {==}

law data_roundtrip_ResumeSetting:
  for +x: K.ResumeSetting
  {apply_open(open(Ok{T_ResumeSetting{}, x})) == Ok{T_ResumeSetting{}, x} : Val}
def data_roundtrip_ResumeSetting(x):
  match x:
    case K.ResumeAuto{}: {==}
    case K.ResumeOff{}: {==}

law data_closed_ResumeSetting:
  for +x: K.ResumeSetting
  {ctor_in_data(spec(), "ResumeSetting", open_name(open(Ok{T_ResumeSetting{}, x}))) == True{} : Bool}
def data_closed_ResumeSetting(x):
  match x:
    case K.ResumeAuto{}: {==}
    case K.ResumeOff{}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_resolve_global_source() -> SigTy:
  SigTy{[Boo{}, Boo{}], T_ConfigSource{}}

law sig_match_resolve_global_source:
  {def_sig(spec(), "resolve_global_source") == Some{antt_sig(sig_resolve_global_source())} : Maybe<&2, List<&2, String>>}
def sig_match_resolve_global_source():
  {==}

law def_eqs_resolve_global_source:
  {def_eqs(spec(), "resolve_global_source") == d_resolve_global_source() : List<&2, Eq>}
def def_eqs_resolve_global_source():
  {==}

def sig_type_resolve_global_source() -> fn_type(sig_resolve_global_source()):
  a0 => a1 => K.resolve_global_source(a0, a1)

law mean_resolve_global_source:
  for +a0: Bool
  for +a1: Bool
  {run(d_resolve_global_source(), "resolve_global_source", [Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_ConfigSource{}, K.resolve_global_source(a0, a1)} : Val}
def mean_resolve_global_source(a0, a1):
  match a0 a1:
    case True{} +has_json:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def sig_merge_env_enabled() -> SigTy:
  SigTy{[T_TriFlag{}, T_EnvBoolParse{}], T_TriFlag{}}

law sig_match_merge_env_enabled:
  {def_sig(spec(), "merge_env_enabled") == Some{antt_sig(sig_merge_env_enabled())} : Maybe<&2, List<&2, String>>}
def sig_match_merge_env_enabled():
  {==}

law def_eqs_merge_env_enabled:
  {def_eqs(spec(), "merge_env_enabled") == d_merge_env_enabled() : List<&2, Eq>}
def def_eqs_merge_env_enabled():
  {==}

def sig_type_merge_env_enabled() -> fn_type(sig_merge_env_enabled()):
  a0 => a1 => K.merge_env_enabled(a0, a1)

law mean_merge_env_enabled:
  for +a0: K.TriFlag
  for +a1: K.EnvBoolParse
  {run(d_merge_env_enabled(), "merge_env_enabled", [Ok{T_EnvBoolParse{}, a1}, Ok{T_TriFlag{}, a0}]) == Ok{T_TriFlag{}, K.merge_env_enabled(a0, a1)} : Val}
def mean_merge_env_enabled(a0, a1):
  match a0 a1:
    case +global_flag K.EnvTrue{}:
      {==}
    case +global_flag K.EnvFalse{}:
      {==}
    case +global_flag K.EnvGarbage{}:
      {==}
    case +global_flag K.EnvAbsent{}:
      {==}

def sig_merge_auth_setting() -> SigTy:
  SigTy{[T_AuthSetting{}, T_AuthSetting{}], T_AuthSetting{}}

law sig_match_merge_auth_setting:
  {def_sig(spec(), "merge_auth_setting") == Some{antt_sig(sig_merge_auth_setting())} : Maybe<&2, List<&2, String>>}
def sig_match_merge_auth_setting():
  {==}

law def_eqs_merge_auth_setting:
  {def_eqs(spec(), "merge_auth_setting") == d_merge_auth_setting() : List<&2, Eq>}
def def_eqs_merge_auth_setting():
  {==}

def sig_type_merge_auth_setting() -> fn_type(sig_merge_auth_setting()):
  a0 => a1 => K.merge_auth_setting(a0, a1)

law mean_merge_auth_setting:
  for +a0: K.AuthSetting
  for +a1: K.AuthSetting
  {run(d_merge_auth_setting(), "merge_auth_setting", [Ok{T_AuthSetting{}, a1}, Ok{T_AuthSetting{}, a0}]) == Ok{T_AuthSetting{}, K.merge_auth_setting(a0, a1)} : Val}
def mean_merge_auth_setting(a0, a1):
  match a0 a1:
    case +global_auth K.AuthUnset{}:
      {==}
    case +global_auth K.AuthValid{+v1}:
      {==}
    case +global_auth K.AuthInvalid{}:
      {==}

def sig_effective_auth_kind() -> SigTy:
  SigTy{[T_AuthSetting{}], T_AuthKind{}}

law sig_match_effective_auth_kind:
  {def_sig(spec(), "effective_auth_kind") == Some{antt_sig(sig_effective_auth_kind())} : Maybe<&2, List<&2, String>>}
def sig_match_effective_auth_kind():
  {==}

law def_eqs_effective_auth_kind:
  {def_eqs(spec(), "effective_auth_kind") == d_effective_auth_kind() : List<&2, Eq>}
def def_eqs_effective_auth_kind():
  {==}

def sig_type_effective_auth_kind() -> fn_type(sig_effective_auth_kind()):
  a0 => K.effective_auth_kind(a0)

law mean_effective_auth_kind:
  for +a0: K.AuthSetting
  {run(d_effective_auth_kind(), "effective_auth_kind", [Ok{T_AuthSetting{}, a0}]) == Ok{T_AuthKind{}, K.effective_auth_kind(a0)} : Val}
def mean_effective_auth_kind(a0):
  match a0:
    case K.AuthValid{+v0}:
      {==}
    case K.AuthUnset{}:
      {==}
    case K.AuthInvalid{}:
      {==}

def sig_gate_with_kind() -> SigTy:
  SigTy{[T_AuthKind{}, T_EnvBoolParse{}, T_TriFlag{}, Boo{}], T_GateVerdict{}}

law sig_match_gate_with_kind:
  {def_sig(spec(), "gate_with_kind") == Some{antt_sig(sig_gate_with_kind())} : Maybe<&2, List<&2, String>>}
def sig_match_gate_with_kind():
  {==}

law def_eqs_gate_with_kind:
  {def_eqs(spec(), "gate_with_kind") == d_gate_with_kind() : List<&2, Eq>}
def def_eqs_gate_with_kind():
  {==}

def sig_type_gate_with_kind() -> fn_type(sig_gate_with_kind()):
  a0 => a1 => a2 => a3 => K.gate_with_kind(a0, a1, a2, a3)

law mean_gate_with_kind:
  for +a0: K.AuthKind
  for +a1: K.EnvBoolParse
  for +a2: K.TriFlag
  for +a3: Bool
  {run(d_gate_with_kind(), "gate_with_kind", [Ok{Boo{}, a3}, Ok{T_TriFlag{}, a2}, Ok{T_EnvBoolParse{}, a1}, Ok{T_AuthKind{}, a0}]) == Ok{T_GateVerdict{}, K.gate_with_kind(a0, a1, a2, a3)} : Val}
def mean_gate_with_kind(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case +kind K.EnvGarbage{} +global_flag +has_sentinel:
      match global_flag:
        case K.FlagUnset{}:
          {==}
        case K.FlagOn{}:
          {==}
        case K.FlagOff{}:
          {==}
    case +kind K.EnvFalse{} +global_flag +has_sentinel:
      match global_flag:
        case K.FlagUnset{}:
          {==}
        case K.FlagOn{}:
          {==}
        case K.FlagOff{}:
          {==}
    case +kind K.EnvTrue{} +global_flag +has_sentinel:
      match global_flag:
        case K.FlagUnset{}:
          {==}
        case K.FlagOn{}:
          {==}
        case K.FlagOff{}:
          {==}
    case +kind K.EnvAbsent{} K.FlagOff{} +has_sentinel:
      {==}
    case +kind K.EnvAbsent{} K.FlagOn{} +has_sentinel:
      {==}
    case +kind K.EnvAbsent{} K.FlagUnset{} True{}:
      {==}
    case +kind K.EnvAbsent{} K.FlagUnset{} False{}:
      {==}

def sig_decide_provider_gate() -> SigTy:
  SigTy{[T_ProviderOp{}, T_AuthSetting{}, T_TriFlag{}, T_EnvBoolParse{}, Boo{}], T_GateVerdict{}}

law sig_match_decide_provider_gate:
  {def_sig(spec(), "decide_provider_gate") == Some{antt_sig(sig_decide_provider_gate())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_provider_gate():
  {==}

law def_eqs_decide_provider_gate:
  {def_eqs(spec(), "decide_provider_gate") == d_decide_provider_gate() : List<&2, Eq>}
def def_eqs_decide_provider_gate():
  {==}

def sig_type_decide_provider_gate() -> fn_type(sig_decide_provider_gate()):
  a0 => a1 => a2 => a3 => a4 => K.decide_provider_gate(a0, a1, a2, a3, a4)

law mean_decide_provider_gate:
  for +a0: K.ProviderOp
  for +a1: K.AuthSetting
  for +a2: K.TriFlag
  for +a3: K.EnvBoolParse
  for +a4: Bool
  {run(d_decide_provider_gate(), "decide_provider_gate", [Ok{Boo{}, a4}, Ok{T_EnvBoolParse{}, a3}, Ok{T_TriFlag{}, a2}, Ok{T_AuthSetting{}, a1}, Ok{T_ProviderOp{}, a0}]) == Ok{T_GateVerdict{}, K.decide_provider_gate(a0, a1, a2, a3, a4)} : Val}
def mean_decide_provider_gate(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +op K.AuthInvalid{} +global_flag +env_flag +has_sentinel:
      {==}
    case +op K.AuthUnset{} +global_flag +env_flag +has_sentinel:
      {==}
    case +op K.AuthValid{+v1} +global_flag +env_flag +has_sentinel:
      {==}

def sig_decide_subscription_enabled() -> SigTy:
  SigTy{[T_TriFlag{}, T_EnvBoolParse{}, T_AuthSetting{}, Boo{}, T_TriFlag{}, T_EnvBoolParse{}], Boo{}}

law sig_match_decide_subscription_enabled:
  {def_sig(spec(), "decide_subscription_enabled") == Some{antt_sig(sig_decide_subscription_enabled())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_subscription_enabled():
  {==}

law def_eqs_decide_subscription_enabled:
  {def_eqs(spec(), "decide_subscription_enabled") == d_decide_subscription_enabled() : List<&2, Eq>}
def def_eqs_decide_subscription_enabled():
  {==}

def sig_type_decide_subscription_enabled() -> fn_type(sig_decide_subscription_enabled()):
  a0 => a1 => a2 => a3 => a4 => a5 => K.decide_subscription_enabled(a0, a1, a2, a3, a4, a5)

law mean_decide_subscription_enabled:
  for +a0: K.TriFlag
  for +a1: K.EnvBoolParse
  for +a2: K.AuthSetting
  for +a3: Bool
  for +a4: K.TriFlag
  for +a5: K.EnvBoolParse
  {run(d_decide_subscription_enabled(), "decide_subscription_enabled", [Ok{T_EnvBoolParse{}, a5}, Ok{T_TriFlag{}, a4}, Ok{Boo{}, a3}, Ok{T_AuthSetting{}, a2}, Ok{T_EnvBoolParse{}, a1}, Ok{T_TriFlag{}, a0}]) == Ok{Boo{}, K.decide_subscription_enabled(a0, a1, a2, a3, a4, a5)} : Val}
def mean_decide_subscription_enabled(a0, a1, a2, a3, a4, a5):
  match a0 a1 a2 a3 a4 a5:
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOn{} K.EnvTrue{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOn{} K.EnvFalse{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOn{} K.EnvGarbage{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOn{} K.EnvAbsent{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOff{} K.EnvTrue{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOff{} K.EnvFalse{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOff{} K.EnvGarbage{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagOff{} K.EnvAbsent{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagUnset{} K.EnvTrue{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagUnset{} K.EnvFalse{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagUnset{} K.EnvGarbage{}:
      {==}
    case +provider_flag +provider_env +provider_auth +has_sentinel K.FlagUnset{} K.EnvAbsent{}:
      {==}

def sig_decide_cache_action() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Num{}, Num{}, Num{}], T_CacheAction{}}

law sig_match_decide_cache_action:
  {def_sig(spec(), "decide_cache_action") == Some{antt_sig(sig_decide_cache_action())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_cache_action():
  {==}

law def_eqs_decide_cache_action:
  {def_eqs(spec(), "decide_cache_action") == d_decide_cache_action() : List<&2, Eq>}
def def_eqs_decide_cache_action():
  {==}

def sig_type_decide_cache_action() -> fn_type(sig_decide_cache_action()):
  a0 => a1 => a2 => a3 => a4 => a5 => K.decide_cache_action(a0, a1, a2, a3, a4, a5)

def typed_decide_cache_action(a0: rg_type(rg_at(rg_needs("decide_cache_action"), 0n), Bool), a1: rg_type(rg_at(rg_needs("decide_cache_action"), 1n), Bool), a2: rg_type(rg_at(rg_needs("decide_cache_action"), 2n), Bool), a3: rg_type(rg_at(rg_needs("decide_cache_action"), 3n), Nat), a4: rg_type(rg_at(rg_needs("decide_cache_action"), 4n), Nat), a5: rg_type(rg_at(rg_needs("decide_cache_action"), 5n), Nat)) -> rg_type(rg_gives("decide_cache_action"), K.CacheAction):
  K.decide_cache_action(a0, a1, a2, a3, a4, a5)

law mean_decide_cache_action:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Nat
  for +a4: Nat
  for +a5: Nat
  {run(d_decide_cache_action(), "decide_cache_action", [Ok{Num{}, a5}, Ok{Num{}, a4}, Ok{Num{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_CacheAction{}, K.decide_cache_action(a0, a1, a2, a3, a4, a5)} : Val}
def mean_decide_cache_action(a0, a1, a2, a3, a4, a5):
  match a0 a1 a2 a3 a4 a5:
    case False{} True{} True{} +now +checked_at +ttl:
      {==}
    case False{} True{} False{} +now +checked_at +ttl:
      {==}
    case False{} False{} +meta_matches +now +checked_at +ttl:
      {==}
    case True{} +cached_ok +meta_matches +now +checked_at +ttl:
      {==}

def sig_model_cache_meta_matches() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}], Boo{}}

law sig_match_model_cache_meta_matches:
  {def_sig(spec(), "model_cache_meta_matches") == Some{antt_sig(sig_model_cache_meta_matches())} : Maybe<&2, List<&2, String>>}
def sig_match_model_cache_meta_matches():
  {==}

law def_eqs_model_cache_meta_matches:
  {def_eqs(spec(), "model_cache_meta_matches") == d_model_cache_meta_matches() : List<&2, Eq>}
def def_eqs_model_cache_meta_matches():
  {==}

def sig_type_model_cache_meta_matches() -> fn_type(sig_model_cache_meta_matches()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => K.model_cache_meta_matches(a0, a1, a2, a3, a4, a5, a6)

law mean_model_cache_meta_matches:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  for +a5: Bool
  for +a6: Bool
  {run(d_model_cache_meta_matches(), "model_cache_meta_matches", [Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{Boo{}, K.model_cache_meta_matches(a0, a1, a2, a3, a4, a5, a6)} : Val}
def mean_model_cache_meta_matches(a0, a1, a2, a3, a4, a5, a6):
  match a0 a1 a2 a3 a4 a5 a6:
    case +schema_ok +exe_known +exe_matches +mtime_known +mtime_matches +auth_known +auth_matches:
      {==}

def sig_decide_model_cache_action() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Boo{}, Num{}, Num{}, Num{}], T_CacheAction{}}

law sig_match_decide_model_cache_action:
  {def_sig(spec(), "decide_model_cache_action") == Some{antt_sig(sig_decide_model_cache_action())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_model_cache_action():
  {==}

law def_eqs_decide_model_cache_action:
  {def_eqs(spec(), "decide_model_cache_action") == d_decide_model_cache_action() : List<&2, Eq>}
def def_eqs_decide_model_cache_action():
  {==}

def sig_type_decide_model_cache_action() -> fn_type(sig_decide_model_cache_action()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => a10 => a11 => K.decide_model_cache_action(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)

def typed_decide_model_cache_action(a0: rg_type(rg_at(rg_needs("decide_model_cache_action"), 0n), Bool), a1: rg_type(rg_at(rg_needs("decide_model_cache_action"), 1n), Bool), a2: rg_type(rg_at(rg_needs("decide_model_cache_action"), 2n), Bool), a3: rg_type(rg_at(rg_needs("decide_model_cache_action"), 3n), Bool), a4: rg_type(rg_at(rg_needs("decide_model_cache_action"), 4n), Bool), a5: rg_type(rg_at(rg_needs("decide_model_cache_action"), 5n), Bool), a6: rg_type(rg_at(rg_needs("decide_model_cache_action"), 6n), Bool), a7: rg_type(rg_at(rg_needs("decide_model_cache_action"), 7n), Bool), a8: rg_type(rg_at(rg_needs("decide_model_cache_action"), 8n), Bool), a9: rg_type(rg_at(rg_needs("decide_model_cache_action"), 9n), Nat), a10: rg_type(rg_at(rg_needs("decide_model_cache_action"), 10n), Nat), a11: rg_type(rg_at(rg_needs("decide_model_cache_action"), 11n), Nat)) -> rg_type(rg_gives("decide_model_cache_action"), K.CacheAction):
  K.decide_model_cache_action(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)

law mean_decide_model_cache_action:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  for +a5: Bool
  for +a6: Bool
  for +a7: Bool
  for +a8: Bool
  for +a9: Nat
  for +a10: Nat
  for +a11: Nat
  {run(d_decide_model_cache_action(), "decide_model_cache_action", [Ok{Num{}, a11}, Ok{Num{}, a10}, Ok{Num{}, a9}, Ok{Boo{}, a8}, Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_CacheAction{}, K.decide_model_cache_action(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)} : Val}
def mean_decide_model_cache_action(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11:
    case +forced +has_entries +schema_ok +exe_known +exe_matches +mtime_known +mtime_matches +auth_known +auth_matches +now +fetched_at +ttl:
      {==}

def sig_decide_model_refresh_source() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, T_CacheAction{}, Boo{}, Boo{}, Num{}, Num{}], T_ModelRefreshSource{}}

law sig_match_decide_model_refresh_source:
  {def_sig(spec(), "decide_model_refresh_source") == Some{antt_sig(sig_decide_model_refresh_source())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_model_refresh_source():
  {==}

law def_eqs_decide_model_refresh_source:
  {def_eqs(spec(), "decide_model_refresh_source") == d_decide_model_refresh_source() : List<&2, Eq>}
def def_eqs_decide_model_refresh_source():
  {==}

def sig_type_decide_model_refresh_source() -> fn_type(sig_decide_model_refresh_source()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => K.decide_model_refresh_source(a0, a1, a2, a3, a4, a5, a6, a7, a8)

def typed_decide_model_refresh_source(a0: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 0n), Bool), a1: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 1n), Bool), a2: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 2n), Bool), a3: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 3n), Bool), a4: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 4n), K.CacheAction), a5: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 5n), Bool), a6: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 6n), Bool), a7: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 7n), Nat), a8: rg_type(rg_at(rg_needs("decide_model_refresh_source"), 8n), Nat)) -> rg_type(rg_gives("decide_model_refresh_source"), K.ModelRefreshSource):
  K.decide_model_refresh_source(a0, a1, a2, a3, a4, a5, a6, a7, a8)

law mean_decide_model_refresh_source:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: K.CacheAction
  for +a5: Bool
  for +a6: Bool
  for +a7: Nat
  for +a8: Nat
  {run(d_decide_model_refresh_source(), "decide_model_refresh_source", [Ok{Num{}, a8}, Ok{Num{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{T_CacheAction{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_ModelRefreshSource{}, K.decide_model_refresh_source(a0, a1, a2, a3, a4, a5, a6, a7, a8)} : Val}
def mean_decide_model_refresh_source(a0, a1, a2, a3, a4, a5, a6, a7, a8):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8:
    case False{} +forced +allow_network +aborted +disk_action +probed_ok +probed_meta_matches +probed_at +disk_at:
      match disk_action:
        case K.UseCached{}:
          {==}
        case K.RunProbe{}:
          {==}
    case True{} True{} +allow_network +aborted +disk_action +probed_ok +probed_meta_matches +probed_at +disk_at:
      match disk_action:
        case K.UseCached{}:
          {==}
        case K.RunProbe{}:
          {==}
    case True{} False{} +allow_network +aborted K.UseCached{} +probed_ok +probed_meta_matches +probed_at +disk_at:
      {==}
    case True{} False{} +allow_network +aborted K.RunProbe{} +probed_ok +probed_meta_matches +probed_at +disk_at:
      {==}

def sig_decide_executable() -> SigTy:
  SigTy{[T_ExeSlot{}, T_ExeSlot{}], T_ExeDecision{}}

law sig_match_decide_executable:
  {def_sig(spec(), "decide_executable") == Some{antt_sig(sig_decide_executable())} : Maybe<&2, List<&2, String>>}
def sig_match_decide_executable():
  {==}

law def_eqs_decide_executable:
  {def_eqs(spec(), "decide_executable") == d_decide_executable() : List<&2, Eq>}
def def_eqs_decide_executable():
  {==}

def sig_type_decide_executable() -> fn_type(sig_decide_executable()):
  a0 => a1 => K.decide_executable(a0, a1)

law mean_decide_executable:
  for +a0: K.ExeSlot
  for +a1: K.ExeSlot
  {run(d_decide_executable(), "decide_executable", [Ok{T_ExeSlot{}, a1}, Ok{T_ExeSlot{}, a0}]) == Ok{T_ExeDecision{}, K.decide_executable(a0, a1)} : Val}
def mean_decide_executable(a0, a1):
  match a0 a1:
    case K.ExePresent{} +setting_slot:
      match setting_slot:
        case K.ExeMissing{}:
          {==}
        case K.ExePresent{}:
          {==}
        case K.ExeNotExecutable{}:
          {==}
    case K.ExeNotExecutable{} +setting_slot:
      match setting_slot:
        case K.ExeMissing{}:
          {==}
        case K.ExePresent{}:
          {==}
        case K.ExeNotExecutable{}:
          {==}
    case K.ExeMissing{} K.ExePresent{}:
      {==}
    case K.ExeMissing{} K.ExeNotExecutable{}:
      {==}
    case K.ExeMissing{} K.ExeMissing{}:
      {==}

def sig_should_resume_conversation() -> SigTy:
  SigTy{[T_ResumeSetting{}, Boo{}], Boo{}}

law sig_match_should_resume_conversation:
  {def_sig(spec(), "should_resume_conversation") == Some{antt_sig(sig_should_resume_conversation())} : Maybe<&2, List<&2, String>>}
def sig_match_should_resume_conversation():
  {==}

law def_eqs_should_resume_conversation:
  {def_eqs(spec(), "should_resume_conversation") == d_should_resume_conversation() : List<&2, Eq>}
def def_eqs_should_resume_conversation():
  {==}

def sig_type_should_resume_conversation() -> fn_type(sig_should_resume_conversation()):
  a0 => a1 => K.should_resume_conversation(a0, a1)

law mean_should_resume_conversation:
  for +a0: K.ResumeSetting
  for +a1: Bool
  {run(d_should_resume_conversation(), "should_resume_conversation", [Ok{Boo{}, a1}, Ok{T_ResumeSetting{}, a0}]) == Ok{Boo{}, K.should_resume_conversation(a0, a1)} : Val}
def mean_should_resume_conversation(a0, a1):
  match a0 a1:
    case K.ResumeAuto{} True{}:
      {==}
    case K.ResumeAuto{} False{}:
      {==}
    case K.ResumeOff{} +has_conversation:
      {==}

def sig_is_gate_allow() -> SigTy:
  SigTy{[T_GateVerdict{}], Boo{}}

law sig_match_is_gate_allow:
  {def_sig(spec(), "is_gate_allow") == Some{antt_sig(sig_is_gate_allow())} : Maybe<&2, List<&2, String>>}
def sig_match_is_gate_allow():
  {==}

law def_eqs_is_gate_allow:
  {def_eqs(spec(), "is_gate_allow") == d_is_gate_allow() : List<&2, Eq>}
def def_eqs_is_gate_allow():
  {==}

def sig_type_is_gate_allow() -> fn_type(sig_is_gate_allow()):
  a0 => L.is_gate_allow(a0)

law mean_is_gate_allow:
  for +a0: K.GateVerdict
  {run(d_is_gate_allow(), "is_gate_allow", [Ok{T_GateVerdict{}, a0}]) == Ok{Boo{}, L.is_gate_allow(a0)} : Val}
def mean_is_gate_allow(a0):
  match a0:
    case K.GateAllow{+v0}:
      {==}
    case K.GateDeny{+v0}:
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
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ConfigSource", [Member{"NoConfig", [], [], "NoConfig"}, Member{"JsoncConfig", [], [], "JsoncConfig"}, Member{"JsonConfig", [], [], "JsonConfig"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "TriFlag", [Member{"FlagUnset", [], [], "FlagUnset"}, Member{"FlagOn", [], [], "FlagOn"}, Member{"FlagOff", [], [], "FlagOff"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "EnvBoolParse", [Member{"EnvAbsent", [], [], "EnvAbsent"}, Member{"EnvTrue", [], [], "EnvTrue"}, Member{"EnvFalse", [], [], "EnvFalse"}, Member{"EnvGarbage", [], [], "EnvGarbage"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "AuthKind", [Member{"GeminiKey", [], [], "GeminiKey"}, Member{"AgentPlatform", [], [], "AgentPlatform"}, Member{"OauthPersonal", [], [], "OauthPersonal"}, Member{"OauthBusiness", [], [], "OauthBusiness"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "AuthSetting", [Member{"AuthUnset", [], [], "AuthUnset"}, Member{"AuthValid", ["kind"], ["AuthKind"], "AuthValid"}, Member{"AuthInvalid", [], [], "AuthInvalid"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "DenyCode", [Member{"DenyNone", [], [], "DenyNone"}, Member{"DenyInvalidAuth", [], [], "DenyInvalidAuth"}, Member{"DenyDisabled", [], [], "DenyDisabled"}, Member{"DenyNotOptedIn", [], [], "DenyNotOptedIn"}, Member{"DenyEnvGarbage", [], [], "DenyEnvGarbage"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "GateVerdict", [Member{"GateAllow", ["auth"], ["AuthKind"], "GateAllow"}, Member{"GateDeny", ["code"], ["DenyCode"], "GateDeny"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ProviderOp", [Member{"OpAvailability", [], [], "OpAvailability"}, Member{"OpAuthCheck", [], [], "OpAuthCheck"}, Member{"OpResolveAmbient", [], [], "OpResolveAmbient"}, Member{"OpLogin", [], [], "OpLogin"}, Member{"OpRefreshToken", [], [], "OpRefreshToken"}, Member{"OpRefreshModels", [], [], "OpRefreshModels"}, Member{"OpFallback", [], [], "OpFallback"}, Member{"OpStream", [], [], "OpStream"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "CacheAction", [Member{"UseCached", [], [], "UseCached"}, Member{"RunProbe", [], [], "RunProbe"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ModelRefreshSource", [Member{"RefreshUseProbed", [], [], "RefreshUseProbed"}, Member{"RefreshUseDisk", [], [], "RefreshUseDisk"}, Member{"RefreshRunProbe", [], [], "RefreshRunProbe"}, Member{"RefreshUseStatic", [], [], "RefreshUseStatic"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ExeSlot", [Member{"ExeMissing", [], [], "ExeMissing"}, Member{"ExePresent", [], [], "ExePresent"}, Member{"ExeNotExecutable", [], [], "ExeNotExecutable"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ExeDecision", [Member{"ExeUseEnv", [], [], "ExeUseEnv"}, Member{"ExeUseSetting", [], [], "ExeUseSetting"}, Member{"ExeSearchPath", [], [], "ExeSearchPath"}, Member{"ExeFailClosed", [], [], "ExeFailClosed"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ResumeSetting", [Member{"ResumeAuto", [], [], "ResumeAuto"}, Member{"ResumeOff", [], [], "ResumeOff"}], False{}},
    KFn{True{}, [], "resolve_global_source", [Member{"has_jsonc", [], ["bool"], ""}, Member{"has_json", [], ["bool"], ""}], "ConfigSource", None{}, "resolve_global_source", ["    match has_jsonc {", "        true => ConfigSource::JsoncConfig,", "        false => match has_json {", "                true => ConfigSource::JsonConfig,", "                false => ConfigSource::NoConfig,", "            },", "    }"]},
    KFn{True{}, [], "merge_env_enabled", [Member{"global_flag", [], ["TriFlag"], ""}, Member{"env_flag", [], ["EnvBoolParse"], ""}], "TriFlag", None{}, "merge_env_enabled", ["    match env_flag {", "        EnvBoolParse::EnvTrue => TriFlag::FlagOn,", "        EnvBoolParse::EnvFalse => TriFlag::FlagOff,", "        EnvBoolParse::EnvGarbage => TriFlag::FlagOff,", "        EnvBoolParse::EnvAbsent => global_flag,", "    }"]},
    KFn{True{}, [], "merge_auth_setting", [Member{"global_auth", [], ["AuthSetting"], ""}, Member{"env_auth", [], ["AuthSetting"], ""}], "AuthSetting", None{}, "merge_auth_setting", ["    match env_auth {", "        AuthSetting::AuthUnset => global_auth,", "        AuthSetting::AuthValid(b2r_local0) => AuthSetting::AuthValid(b2r_local0),", "        AuthSetting::AuthInvalid => AuthSetting::AuthInvalid,", "    }"]},
    KFn{True{}, [], "effective_auth_kind", [Member{"setting", [], ["AuthSetting"], ""}], "AuthKind", None{}, "effective_auth_kind", ["    match setting {", "        AuthSetting::AuthValid(b2r_local1) => b2r_local1,", "        AuthSetting::AuthUnset => AuthKind::GeminiKey,", "        AuthSetting::AuthInvalid => AuthKind::GeminiKey,", "    }"]},
    KFn{True{}, [], "gate_with_kind", [Member{"kind", [], ["AuthKind"], ""}, Member{"env_flag", [], ["EnvBoolParse"], ""}, Member{"global_flag", [], ["TriFlag"], ""}, Member{"has_sentinel", [], ["bool"], ""}], "GateVerdict", None{}, "gate_with_kind", ["    match env_flag {", "        EnvBoolParse::EnvGarbage => GateVerdict::GateDeny(DenyCode::DenyEnvGarbage),", "        EnvBoolParse::EnvFalse => GateVerdict::GateDeny(DenyCode::DenyDisabled),", "        EnvBoolParse::EnvTrue => GateVerdict::GateAllow(kind),", "        EnvBoolParse::EnvAbsent => match global_flag {", "                TriFlag::FlagOff => GateVerdict::GateDeny(DenyCode::DenyDisabled),", "                TriFlag::FlagOn => GateVerdict::GateAllow(kind),", "                TriFlag::FlagUnset => match has_sentinel {", "                        true => GateVerdict::GateAllow(kind),", "                        false => GateVerdict::GateDeny(DenyCode::DenyNotOptedIn),", "                    },", "            },", "    }"]},
    KFn{True{}, [], "decide_provider_gate", [Member{"op", [], ["ProviderOp"], ""}, Member{"auth", [], ["AuthSetting"], ""}, Member{"global_flag", [], ["TriFlag"], ""}, Member{"env_flag", [], ["EnvBoolParse"], ""}, Member{"has_sentinel", [], ["bool"], ""}], "GateVerdict", None{}, "decide_provider_gate", ["    match auth {", "        AuthSetting::AuthInvalid => GateVerdict::GateDeny(DenyCode::DenyInvalidAuth),", "        AuthSetting::AuthUnset => gate_with_kind(AuthKind::GeminiKey, env_flag, global_flag, has_sentinel),", "        AuthSetting::AuthValid(b2r_local2) => gate_with_kind(b2r_local2, env_flag, global_flag, has_sentinel),", "    }"]},
    KFn{True{}, [], "decide_subscription_enabled", [Member{"provider_flag", [], ["TriFlag"], ""}, Member{"provider_env", [], ["EnvBoolParse"], ""}, Member{"provider_auth", [], ["AuthSetting"], ""}, Member{"has_sentinel", [], ["bool"], ""}, Member{"sub_flag", [], ["TriFlag"], ""}, Member{"sub_env", [], ["EnvBoolParse"], ""}], "bool", None{}, "decide_subscription_enabled", ["    match sub_flag {", "        TriFlag::FlagOn => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => true,", "            },", "        TriFlag::FlagOff => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => false,", "            },", "        TriFlag::FlagUnset => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => false,", "            },", "    }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum ConfigSource {", "    NoConfig,", "    JsoncConfig,", "    JsonConfig,", "}", "", "impl Model for ConfigSource {", "    ghost Value = { specs.ConfigSource };", "    ghost NoConfig = { specs.NoConfig };", "    ghost JsoncConfig = { specs.JsoncConfig };", "    ghost JsonConfig = { specs.JsonConfig };", "}", "", "#[derive(Clone, Copy)]", "pub enum TriFlag {", "    FlagUnset,", "    FlagOn,", "    FlagOff,", "}", "", "impl Model for TriFlag {", "    ghost Value = { specs.TriFlag };", "    ghost FlagUnset = { specs.FlagUnset };", "    ghost FlagOn = { specs.FlagOn };", "    ghost FlagOff = { specs.FlagOff };", "}", "", "#[derive(Clone, Copy)]", "pub enum EnvBoolParse {", "    EnvAbsent,", "    EnvTrue,", "    EnvFalse,", "    EnvGarbage,", "}", "", "impl Model for EnvBoolParse {", "    ghost Value = { specs.EnvBoolParse };", "    ghost EnvAbsent = { specs.EnvAbsent };", "    ghost EnvTrue = { specs.EnvTrue };", "    ghost EnvFalse = { specs.EnvFalse };", "    ghost EnvGarbage = { specs.EnvGarbage };", "}", "", "#[derive(Clone, Copy)]", "pub enum AuthKind {", "    GeminiKey,", "    AgentPlatform,", "    OauthPersonal,", "    OauthBusiness,", "}", "", "impl Model for AuthKind {", "    ghost Value = { specs.AuthKind };", "    ghost GeminiKey = { specs.GeminiKey };", "    ghost AgentPlatform = { specs.AgentPlatform };", "    ghost OauthPersonal = { specs.OauthPersonal };", "    ghost OauthBusiness = { specs.OauthBusiness };", "}", "", "#[derive(Clone, Copy)]", "pub enum AuthSetting {", "    AuthUnset,", "    AuthValid(AuthKind),", "    AuthInvalid,", "}", "", "impl Model for AuthSetting {", "    ghost Value = { specs.AuthSetting };", "    ghost AuthUnset = { specs.AuthUnset };", "    ghost AuthValid = { λ kind. specs.AuthValid kind };", "    ghost AuthInvalid = { specs.AuthInvalid };", "}", "", "#[derive(Clone, Copy)]", "pub enum DenyCode {", "    DenyNone,", "    DenyInvalidAuth,", "    DenyDisabled,", "    DenyNotOptedIn,", "    DenyEnvGarbage,", "}", "", "impl Model for DenyCode {", "    ghost Value = { specs.DenyCode };", "    ghost DenyNone = { specs.DenyNone };", "    ghost DenyInvalidAuth = { specs.DenyInvalidAuth };", "    ghost DenyDisabled = { specs.DenyDisabled };", "    ghost DenyNotOptedIn = { specs.DenyNotOptedIn };", "    ghost DenyEnvGarbage = { specs.DenyEnvGarbage };", "}", "", "#[derive(Clone, Copy)]", "pub enum GateVerdict {", "    GateAllow(AuthKind),", "    GateDeny(DenyCode),", "}", "", "impl Model for GateVerdict {", "    ghost Value = { specs.GateVerdict };", "    ghost GateAllow = { λ auth. specs.GateAllow auth };", "    ghost GateDeny = { λ code. specs.GateDeny code };", "}", "", "#[derive(Clone, Copy)]", "pub enum ProviderOp {", "    OpAvailability,", "    OpAuthCheck,", "    OpResolveAmbient,", "    OpLogin,", "    OpRefreshToken,", "    OpRefreshModels,", "    OpFallback,", "    OpStream,", "}", "", "impl Model for ProviderOp {", "    ghost Value = { specs.ProviderOp };", "    ghost OpAvailability = { specs.OpAvailability };", "    ghost OpAuthCheck = { specs.OpAuthCheck };", "    ghost OpResolveAmbient = { specs.OpResolveAmbient };", "    ghost OpLogin = { specs.OpLogin };", "    ghost OpRefreshToken = { specs.OpRefreshToken };", "    ghost OpRefreshModels = { specs.OpRefreshModels };", "    ghost OpFallback = { specs.OpFallback };", "    ghost OpStream = { specs.OpStream };", "}", "", "#[derive(Clone, Copy)]", "pub enum CacheAction {", "    UseCached,", "    RunProbe,", "}", "", "impl Model for CacheAction {", "    ghost Value = { specs.CacheAction };", "    ghost UseCached = { specs.UseCached };", "    ghost RunProbe = { specs.RunProbe };", "}", "", "#[derive(Clone, Copy)]", "pub enum ModelRefreshSource {", "    RefreshUseProbed,", "    RefreshUseDisk,", "    RefreshRunProbe,", "    RefreshUseStatic,", "}", "", "impl Model for ModelRefreshSource {", "    ghost Value = { specs.ModelRefreshSource };", "    ghost RefreshUseProbed = { specs.RefreshUseProbed };", "    ghost RefreshUseDisk = { specs.RefreshUseDisk };", "    ghost RefreshRunProbe = { specs.RefreshRunProbe };", "    ghost RefreshUseStatic = { specs.RefreshUseStatic };", "}", "", "#[derive(Clone, Copy)]", "pub enum ExeSlot {", "    ExeMissing,", "    ExePresent,", "    ExeNotExecutable,", "}", "", "impl Model for ExeSlot {", "    ghost Value = { specs.ExeSlot };", "    ghost ExeMissing = { specs.ExeMissing };", "    ghost ExePresent = { specs.ExePresent };", "    ghost ExeNotExecutable = { specs.ExeNotExecutable };", "}", "", "#[derive(Clone, Copy)]", "pub enum ExeDecision {", "    ExeUseEnv,", "    ExeUseSetting,", "    ExeSearchPath,", "    ExeFailClosed,", "}", "", "impl Model for ExeDecision {", "    ghost Value = { specs.ExeDecision };", "    ghost ExeUseEnv = { specs.ExeUseEnv };", "    ghost ExeUseSetting = { specs.ExeUseSetting };", "    ghost ExeSearchPath = { specs.ExeSearchPath };", "    ghost ExeFailClosed = { specs.ExeFailClosed };", "}", "", "#[derive(Clone, Copy)]", "pub enum ResumeSetting {", "    ResumeAuto,", "    ResumeOff,", "}", "", "impl Model for ResumeSetting {", "    ghost Value = { specs.ResumeSetting };", "    ghost ResumeAuto = { specs.ResumeAuto };", "    ghost ResumeOff = { specs.ResumeOff };", "}", "", "#[total]", "pub fn resolve_global_source(has_jsonc: bool, has_json: bool) -> ConfigSource", "    ensures def_eq { result ≡ specs.resolve_global_source (has_jsonc) (has_json) }", "{", "    match has_jsonc {", "        true => ConfigSource::JsoncConfig,", "        false => match has_json {", "                true => ConfigSource::JsonConfig,", "                false => ConfigSource::NoConfig,", "            },", "    }", "}", "", "#[total]", "pub fn merge_env_enabled(global_flag: TriFlag, env_flag: EnvBoolParse) -> TriFlag", "    ensures def_eq { result ≡ specs.merge_env_enabled (global_flag) (env_flag) }", "{", "    match env_flag {", "        EnvBoolParse::EnvTrue => TriFlag::FlagOn,", "        EnvBoolParse::EnvFalse => TriFlag::FlagOff,", "        EnvBoolParse::EnvGarbage => TriFlag::FlagOff,", "        EnvBoolParse::EnvAbsent => global_flag,", "    }", "}", "", "#[total]", "pub fn merge_auth_setting(global_auth: AuthSetting, env_auth: AuthSetting) -> AuthSetting", "    ensures def_eq { result ≡ specs.merge_auth_setting (global_auth) (env_auth) }", "{", "    match env_auth {", "        AuthSetting::AuthUnset => global_auth,", "        AuthSetting::AuthValid(b2r_local0) => AuthSetting::AuthValid(b2r_local0),", "        AuthSetting::AuthInvalid => AuthSetting::AuthInvalid,", "    }", "}", "", "#[total]", "pub fn effective_auth_kind(setting: AuthSetting) -> AuthKind", "    ensures def_eq { result ≡ specs.effective_auth_kind (setting) }", "{", "    match setting {", "        AuthSetting::AuthValid(b2r_local1) => b2r_local1,", "        AuthSetting::AuthUnset => AuthKind::GeminiKey,", "        AuthSetting::AuthInvalid => AuthKind::GeminiKey,", "    }", "}", "", "#[total]", "pub fn gate_with_kind(kind: AuthKind, env_flag: EnvBoolParse, global_flag: TriFlag, has_sentinel: bool) -> GateVerdict", "    ensures def_eq { result ≡ specs.gate_with_kind (kind) (env_flag) (global_flag) (has_sentinel) }", "{", "    match env_flag {", "        EnvBoolParse::EnvGarbage => GateVerdict::GateDeny(DenyCode::DenyEnvGarbage),", "        EnvBoolParse::EnvFalse => GateVerdict::GateDeny(DenyCode::DenyDisabled),", "        EnvBoolParse::EnvTrue => GateVerdict::GateAllow(kind),", "        EnvBoolParse::EnvAbsent => match global_flag {", "                TriFlag::FlagOff => GateVerdict::GateDeny(DenyCode::DenyDisabled),", "                TriFlag::FlagOn => GateVerdict::GateAllow(kind),", "                TriFlag::FlagUnset => match has_sentinel {", "                        true => GateVerdict::GateAllow(kind),", "                        false => GateVerdict::GateDeny(DenyCode::DenyNotOptedIn),", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn decide_provider_gate(op: ProviderOp, auth: AuthSetting, global_flag: TriFlag, env_flag: EnvBoolParse, has_sentinel: bool) -> GateVerdict", "    ensures def_eq { result ≡ specs.decide_provider_gate (op) (auth) (global_flag) (env_flag) (has_sentinel) }", "{", "    match auth {", "        AuthSetting::AuthInvalid => GateVerdict::GateDeny(DenyCode::DenyInvalidAuth),", "        AuthSetting::AuthUnset => gate_with_kind(AuthKind::GeminiKey, env_flag, global_flag, has_sentinel),", "        AuthSetting::AuthValid(b2r_local2) => gate_with_kind(b2r_local2, env_flag, global_flag, has_sentinel),", "    }", "}", "", "#[total]", "pub fn decide_subscription_enabled(provider_flag: TriFlag, provider_env: EnvBoolParse, provider_auth: AuthSetting, has_sentinel: bool, sub_flag: TriFlag, sub_env: EnvBoolParse) -> bool", "    ensures def_eq { result ≡ specs.decide_subscription_enabled (provider_flag) (provider_env) (provider_auth) (has_sentinel) (sub_flag) (sub_env) }", "{", "    match sub_flag {", "        TriFlag::FlagOn => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => true,", "            },", "        TriFlag::FlagOff => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => false,", "            },", "        TriFlag::FlagUnset => match sub_env {", "                EnvBoolParse::EnvTrue => true,", "                EnvBoolParse::EnvFalse => false,", "                EnvBoolParse::EnvGarbage => false,", "                EnvBoolParse::EnvAbsent => false,", "            },", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "decide_cache_action", [Member{"forced", [], ["bool"], ""}, Member{"cached_ok", [], ["bool"], ""}, Member{"meta_matches", [], ["bool"], ""}, Member{"now", [], ["u64"], ""}, Member{"checked_at", [], ["u64"], ""}, Member{"ttl", [], ["u64"], ""}], "CacheAction", None{}, "decide_cache_action", ["    match forced {", "        false => match cached_ok {", "                true => match meta_matches {", "                        true => if now < checked_at {", "                                CacheAction::RunProbe", "                            } else {", "                                if now.saturating_sub(checked_at) < ttl {", "                                    CacheAction::UseCached", "                                } else {", "                                    CacheAction::RunProbe", "                                }", "                            },", "                        b2r_local3 => CacheAction::RunProbe,", "                    },", "                b2r_local4 => CacheAction::RunProbe,", "            },", "        b2r_local5 => CacheAction::RunProbe,", "    }"]},
    KFn{True{}, [], "model_cache_meta_matches", [Member{"schema_ok", [], ["bool"], ""}, Member{"exe_known", [], ["bool"], ""}, Member{"exe_matches", [], ["bool"], ""}, Member{"mtime_known", [], ["bool"], ""}, Member{"mtime_matches", [], ["bool"], ""}, Member{"auth_known", [], ["bool"], ""}, Member{"auth_matches", [], ["bool"], ""}], "bool", None{}, "model_cache_meta_matches", ["    schema_ok && (exe_known && (exe_matches && (mtime_known && (mtime_matches && (auth_known && auth_matches)))))"]},
    KFn{True{}, [], "decide_model_cache_action", [Member{"forced", [], ["bool"], ""}, Member{"has_entries", [], ["bool"], ""}, Member{"schema_ok", [], ["bool"], ""}, Member{"exe_known", [], ["bool"], ""}, Member{"exe_matches", [], ["bool"], ""}, Member{"mtime_known", [], ["bool"], ""}, Member{"mtime_matches", [], ["bool"], ""}, Member{"auth_known", [], ["bool"], ""}, Member{"auth_matches", [], ["bool"], ""}, Member{"now", [], ["u64"], ""}, Member{"fetched_at", [], ["u64"], ""}, Member{"ttl", [], ["u64"], ""}], "CacheAction", None{}, "decide_model_cache_action", ["    decide_cache_action(forced, has_entries, model_cache_meta_matches(schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches), now, fetched_at, ttl)"]},
    KFn{True{}, [], "decide_model_refresh_source", [Member{"gate_allowed", [], ["bool"], ""}, Member{"forced", [], ["bool"], ""}, Member{"allow_network", [], ["bool"], ""}, Member{"aborted", [], ["bool"], ""}, Member{"disk_action", [], ["CacheAction"], ""}, Member{"probed_ok", [], ["bool"], ""}, Member{"probed_meta_matches", [], ["bool"], ""}, Member{"probed_at", [], ["u64"], ""}, Member{"disk_at", [], ["u64"], ""}], "ModelRefreshSource", None{}, "decide_model_refresh_source", ["    match gate_allowed {", "        false => ModelRefreshSource::RefreshUseStatic,", "        true => match forced {", "                true => if allow_network && (!aborted) {", "                        ModelRefreshSource::RefreshRunProbe", "                    } else {", "                        ModelRefreshSource::RefreshUseStatic", "                    },", "                false => match disk_action {", "                        CacheAction::UseCached => if (probed_ok && probed_meta_matches) && (disk_at < probed_at) {", "                                ModelRefreshSource::RefreshUseProbed", "                            } else {", "                                ModelRefreshSource::RefreshUseDisk", "                            },", "                        CacheAction::RunProbe => if probed_ok && probed_meta_matches {", "                                ModelRefreshSource::RefreshUseProbed", "                            } else {", "                                if allow_network && (!aborted) {", "                                    ModelRefreshSource::RefreshRunProbe", "                                } else {", "                                    ModelRefreshSource::RefreshUseStatic", "                                }", "                            },", "                    },", "            },", "    }"]},
    KFn{True{}, [], "decide_executable", [Member{"env_slot", [], ["ExeSlot"], ""}, Member{"setting_slot", [], ["ExeSlot"], ""}], "ExeDecision", None{}, "decide_executable", ["    match env_slot {", "        ExeSlot::ExePresent => ExeDecision::ExeUseEnv,", "        ExeSlot::ExeNotExecutable => ExeDecision::ExeFailClosed,", "        ExeSlot::ExeMissing => match setting_slot {", "                ExeSlot::ExePresent => ExeDecision::ExeUseSetting,", "                ExeSlot::ExeNotExecutable => ExeDecision::ExeFailClosed,", "                ExeSlot::ExeMissing => ExeDecision::ExeSearchPath,", "            },", "    }"]},
    KFn{True{}, [], "should_resume_conversation", [Member{"mode", [], ["ResumeSetting"], ""}, Member{"has_conversation", [], ["bool"], ""}], "bool", None{}, "should_resume_conversation", ["    match mode {", "        ResumeSetting::ResumeAuto => match has_conversation {", "                true => true,", "                b2r_local6 => false,", "            },", "        b2r_local7 => false,", "    }"]},
    KFn{True{}, [], "is_gate_allow", [Member{"v", [], ["GateVerdict"], ""}], "bool", None{}, "is_gate_allow", ["    match v {", "        GateVerdict::GateAllow(b2r_local168) => true,", "        GateVerdict::GateDeny(b2r_local169) => false,", "    }"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn decide_cache_action(forced: bool, cached_ok: bool, meta_matches: bool, now: u64, checked_at: u64, ttl: u64) -> CacheAction", "    ensures def_eq { result ≡ specs.decide_cache_action (forced) (cached_ok) (meta_matches) (now) (checked_at) (ttl) }", "{", "    match forced {", "        false => match cached_ok {", "                true => match meta_matches {", "                        true => if now < checked_at {", "                                CacheAction::RunProbe", "                            } else {", "                                if now.saturating_sub(checked_at) < ttl {", "                                    CacheAction::UseCached", "                                } else {", "                                    CacheAction::RunProbe", "                                }", "                            },", "                        b2r_local3 => CacheAction::RunProbe,", "                    },", "                b2r_local4 => CacheAction::RunProbe,", "            },", "        b2r_local5 => CacheAction::RunProbe,", "    }", "}", "", "#[total]", "pub fn model_cache_meta_matches(schema_ok: bool, exe_known: bool, exe_matches: bool, mtime_known: bool, mtime_matches: bool, auth_known: bool, auth_matches: bool) -> bool", "    ensures def_eq { result ≡ specs.model_cache_meta_matches (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches) }", "{", "    schema_ok && (exe_known && (exe_matches && (mtime_known && (mtime_matches && (auth_known && auth_matches)))))", "}", "", "#[total]", "pub fn decide_model_cache_action(forced: bool, has_entries: bool, schema_ok: bool, exe_known: bool, exe_matches: bool, mtime_known: bool, mtime_matches: bool, auth_known: bool, auth_matches: bool, now: u64, fetched_at: u64, ttl: u64) -> CacheAction", "    ensures def_eq { result ≡ specs.decide_model_cache_action (forced) (has_entries) (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches) (now) (fetched_at) (ttl) }", "{", "    decide_cache_action(forced, has_entries, model_cache_meta_matches(schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches), now, fetched_at, ttl)", "}", "", "#[total]", "pub fn decide_model_refresh_source(gate_allowed: bool, forced: bool, allow_network: bool, aborted: bool, disk_action: CacheAction, probed_ok: bool, probed_meta_matches: bool, probed_at: u64, disk_at: u64) -> ModelRefreshSource", "    ensures def_eq { result ≡ specs.decide_model_refresh_source (gate_allowed) (forced) (allow_network) (aborted) (disk_action) (probed_ok) (probed_meta_matches) (probed_at) (disk_at) }", "{", "    match gate_allowed {", "        false => ModelRefreshSource::RefreshUseStatic,", "        true => match forced {", "                true => if allow_network && (!aborted) {", "                        ModelRefreshSource::RefreshRunProbe", "                    } else {", "                        ModelRefreshSource::RefreshUseStatic", "                    },", "                false => match disk_action {", "                        CacheAction::UseCached => if (probed_ok && probed_meta_matches) && (disk_at < probed_at) {", "                                ModelRefreshSource::RefreshUseProbed", "                            } else {", "                                ModelRefreshSource::RefreshUseDisk", "                            },", "                        CacheAction::RunProbe => if probed_ok && probed_meta_matches {", "                                ModelRefreshSource::RefreshUseProbed", "                            } else {", "                                if allow_network && (!aborted) {", "                                    ModelRefreshSource::RefreshRunProbe", "                                } else {", "                                    ModelRefreshSource::RefreshUseStatic", "                                }", "                            },", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn decide_executable(env_slot: ExeSlot, setting_slot: ExeSlot) -> ExeDecision", "    ensures def_eq { result ≡ specs.decide_executable (env_slot) (setting_slot) }", "{", "    match env_slot {", "        ExeSlot::ExePresent => ExeDecision::ExeUseEnv,", "        ExeSlot::ExeNotExecutable => ExeDecision::ExeFailClosed,", "        ExeSlot::ExeMissing => match setting_slot {", "                ExeSlot::ExePresent => ExeDecision::ExeUseSetting,", "                ExeSlot::ExeNotExecutable => ExeDecision::ExeFailClosed,", "                ExeSlot::ExeMissing => ExeDecision::ExeSearchPath,", "            },", "    }", "}", "", "#[total]", "pub fn should_resume_conversation(mode: ResumeSetting, has_conversation: bool) -> bool", "    ensures def_eq { result ≡ specs.should_resume_conversation (mode) (has_conversation) }", "{", "    match mode {", "        ResumeSetting::ResumeAuto => match has_conversation {", "                true => true,", "                b2r_local6 => false,", "            },", "        b2r_local7 => false,", "    }", "}", "", "#[total]", "pub fn is_gate_allow(v: GateVerdict) -> bool", "    ensures def_eq { result ≡ specs.is_gate_allow (v) }", "{", "    match v {", "        GateVerdict::GateAllow(b2r_local168) => true,", "        GateVerdict::GateDeny(b2r_local169) => false,", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), kernel_1())

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["resolve_global_source", "merge_env_enabled", "merge_auth_setting", "effective_auth_kind", "gate_with_kind", "decide_provider_gate", "decide_subscription_enabled", "decide_cache_action", "model_cache_meta_matches", "decide_model_cache_action", "decide_model_refresh_source", "decide_executable", "should_resume_conversation", "is_gate_allow"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
