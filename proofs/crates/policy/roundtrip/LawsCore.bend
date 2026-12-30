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
    SOther{""},
    SOther{"abbrev pub str_eq : List ℕ → List ℕ → Bool"},
    SOther{"str_eq a b = text_eq a b"},
    SOther{""},
    SOther{"abbrev pub str_is_empty : List ℕ → Bool"},
    SOther{"str_is_empty [] = true"},
    SOther{"str_is_empty (_ ∷ _) = false"},
    SOther{""},
    SData{DataDecl{"ConfigSource", [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}]}},
    SOther{""},
    SData{DataDecl{"TriFlag", [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}]}},
    SOther{""},
    SData{DataDecl{"EnvBoolParse", [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}]}},
    SOther{""},
    SData{DataDecl{"AuthKind", [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}]}},
    SOther{""},
    SData{DataDecl{"AuthSetting", [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}]}},
    SOther{""},
    SData{DataDecl{"DenyCode", [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}]}},
    SOther{""},
    SData{DataDecl{"GateVerdict", [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}]}},
    SOther{""},
    SData{DataDecl{"ProviderOp", [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}]}},
    SOther{""},
    SData{DataDecl{"CacheAction", [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}]}},
    SOther{""},
    SData{DataDecl{"ModelRefreshSource", [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}]}},
    SOther{""},
    SData{DataDecl{"ExeSlot", [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}]}},
    SOther{""},
    SData{DataDecl{"ExeDecision", [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}]}},
    SOther{""},
    SData{DataDecl{"ResumeSetting", [CtorDecl{"ResumeAuto", [], "ResumeSetting"}, CtorDecl{"ResumeOff", [], "ResumeSetting"}]}},
    SOther{""},
    SOther{"unfoldable pub resolve_global_source : Bool → Bool → ConfigSource"},
    SOther{"resolve_global_source has_jsonc has_json = (elim (has_jsonc) [ true ↦ JsoncConfig | false ↦ (elim (has_json) [ true ↦ JsonConfig | false ↦ NoConfig ]) ])"},
    SOther{""},
    SOther{"unfoldable pub merge_env_enabled : TriFlag → EnvBoolParse → TriFlag"},
    SOther{"merge_env_enabled global_flag env_flag = (elim (env_flag) [ EnvTrue ↦ FlagOn | EnvFalse ↦ FlagOff | EnvGarbage ↦ FlagOff | EnvAbsent ↦ global_flag ])"},
    SOther{""},
    SOther{"unfoldable pub merge_auth_setting : AuthSetting → AuthSetting → AuthSetting"},
    SOther{"merge_auth_setting global_auth env_auth = (elim (env_auth) [ AuthUnset ↦ global_auth | AuthValid b2r_local0 ↦ (AuthValid (b2r_local0)) | AuthInvalid ↦ AuthInvalid ])"},
    SOther{""},
    SOther{"unfoldable pub effective_auth_kind : AuthSetting → AuthKind"},
    SOther{"effective_auth_kind setting = (elim (setting) [ AuthValid b2r_local1 ↦ b2r_local1 | AuthUnset ↦ GeminiKey | AuthInvalid ↦ GeminiKey ])"},
    SOther{""},
    SOther{"unfoldable pub gate_with_kind : AuthKind → EnvBoolParse → TriFlag → Bool → GateVerdict"},
    SOther{"gate_with_kind kind env_flag global_flag has_sentinel = (elim (env_flag) [ EnvGarbage ↦ (GateDeny (DenyEnvGarbage)) | EnvFalse ↦ (GateDeny (DenyDisabled)) | EnvTrue ↦ (GateAllow (kind)) | EnvAbsent ↦ (elim (global_flag) [ FlagOff ↦ (GateDeny (DenyDisabled)) | FlagOn ↦ (GateAllow (kind)) | FlagUnset ↦ (elim (has_sentinel) [ true ↦ (GateAllow (kind)) | false ↦ (GateDeny (DenyNotOptedIn)) ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_provider_gate : ProviderOp → AuthSetting → TriFlag → EnvBoolParse → Bool → GateVerdict"},
    SOther{"decide_provider_gate op auth global_flag env_flag has_sentinel = (elim (auth) [ AuthInvalid ↦ (GateDeny (DenyInvalidAuth)) | AuthUnset ↦ (gate_with_kind (GeminiKey) (env_flag) (global_flag) (has_sentinel)) | AuthValid b2r_local2 ↦ (gate_with_kind (b2r_local2) (env_flag) (global_flag) (has_sentinel)) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_subscription_enabled : TriFlag → EnvBoolParse → AuthSetting → Bool → TriFlag → EnvBoolParse → Bool"},
    SOther{"decide_subscription_enabled provider_flag provider_env provider_auth has_sentinel sub_flag sub_env = (elim (sub_flag) [ FlagOn ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ true ]) | FlagOff ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) | FlagUnset ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_cache_action : Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction"},
    SOther{"decide_cache_action forced cached_ok meta_matches now checked_at ttl = (elim (forced) [ false ↦ (elim (cached_ok) [ true ↦ (elim (meta_matches) [ true ↦ (cond ((ltb (now) (checked_at))) (RunProbe) ((cond ((ltb (((now) - (checked_at))) (ttl))) (UseCached) (RunProbe)))) | false ↦ RunProbe ]) | false ↦ RunProbe ]) | true ↦ RunProbe ])"},
    SOther{""},
    SOther{"unfoldable pub model_cache_meta_matches : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool"},
    SOther{"model_cache_meta_matches schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches = ((schema_ok) && (((exe_known) && (((exe_matches) && (((mtime_known) && (((mtime_matches) && (((auth_known) && (auth_matches))))))))))))"},
    SOther{""},
    SOther{"unfoldable pub decide_model_cache_action : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction"},
    SOther{"decide_model_cache_action forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches now fetched_at ttl = (decide_cache_action (forced) (has_entries) ((model_cache_meta_matches (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches))) (now) (fetched_at) (ttl))"},
    SOther{""},
    SOther{"unfoldable pub decide_model_refresh_source : Bool → Bool → Bool → Bool → CacheAction → Bool → Bool → ℕ → ℕ → ModelRefreshSource"},
    SOther{"decide_model_refresh_source gate_allowed forced allow_network aborted disk_action probed_ok probed_meta_matches probed_at disk_at = (elim (gate_allowed) [ false ↦ RefreshUseStatic | true ↦ (elim (forced) [ true ↦ (cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)) | false ↦ (elim (disk_action) [ UseCached ↦ (cond (((((probed_ok) && (probed_meta_matches))) && ((ltb (disk_at) (probed_at))))) (RefreshUseProbed) (RefreshUseDisk)) | RunProbe ↦ (cond (((probed_ok) && (probed_meta_matches))) (RefreshUseProbed) ((cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)))) ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub decide_executable : ExeSlot → ExeSlot → ExeDecision"},
    SOther{"decide_executable env_slot setting_slot = (elim (env_slot) [ ExePresent ↦ ExeUseEnv | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ (elim (setting_slot) [ ExePresent ↦ ExeUseSetting | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ ExeSearchPath ]) ])"},
    SOther{""},
    SOther{"unfoldable pub should_resume_conversation : ResumeSetting → Bool → Bool"},
    SOther{"should_resume_conversation mode has_conversation = (elim (mode) [ ResumeAuto ↦ (elim (has_conversation) [ true ↦ true | false ↦ false ]) | ResumeOff ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub is_gate_allow : GateVerdict → Bool"},
    SOther{"is_gate_allow v = (elim (v) [ GateAllow b2r_local168 ↦ true | GateDeny b2r_local169 ↦ false ])"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "from Prim.Native.Nat use ◌-◌", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data ConfigSource : Type 0 where", "  NoConfig : ConfigSource", "  JsoncConfig : ConfigSource", "  JsonConfig : ConfigSource", "", "pub data TriFlag : Type 0 where", "  FlagUnset : TriFlag", "  FlagOn : TriFlag", "  FlagOff : TriFlag", "", "pub data EnvBoolParse : Type 0 where", "  EnvAbsent : EnvBoolParse", "  EnvTrue : EnvBoolParse", "  EnvFalse : EnvBoolParse", "  EnvGarbage : EnvBoolParse", "", "pub data AuthKind : Type 0 where", "  GeminiKey : AuthKind", "  AgentPlatform : AuthKind", "  OauthPersonal : AuthKind", "  OauthBusiness : AuthKind", "", "pub data AuthSetting : Type 0 where", "  AuthUnset : AuthSetting", "  AuthValid : AuthKind → AuthSetting", "  AuthInvalid : AuthSetting", "", "pub data DenyCode : Type 0 where", "  DenyNone : DenyCode", "  DenyInvalidAuth : DenyCode", "  DenyDisabled : DenyCode", "  DenyNotOptedIn : DenyCode", "  DenyEnvGarbage : DenyCode", "", "pub data GateVerdict : Type 0 where", "  GateAllow : AuthKind → GateVerdict", "  GateDeny : DenyCode → GateVerdict", "", "pub data ProviderOp : Type 0 where", "  OpAvailability : ProviderOp", "  OpAuthCheck : ProviderOp", "  OpResolveAmbient : ProviderOp", "  OpLogin : ProviderOp", "  OpRefreshToken : ProviderOp", "  OpRefreshModels : ProviderOp", "  OpFallback : ProviderOp", "  OpStream : ProviderOp", "", "pub data CacheAction : Type 0 where", "  UseCached : CacheAction", "  RunProbe : CacheAction", "", "pub data ModelRefreshSource : Type 0 where", "  RefreshUseProbed : ModelRefreshSource", "  RefreshUseDisk : ModelRefreshSource", "  RefreshRunProbe : ModelRefreshSource", "  RefreshUseStatic : ModelRefreshSource", "", "pub data ExeSlot : Type 0 where", "  ExeMissing : ExeSlot", "  ExePresent : ExeSlot", "  ExeNotExecutable : ExeSlot", "", "pub data ExeDecision : Type 0 where", "  ExeUseEnv : ExeDecision", "  ExeUseSetting : ExeDecision", "  ExeSearchPath : ExeDecision", "  ExeFailClosed : ExeDecision", "", "pub data ResumeSetting : Type 0 where", "  ResumeAuto : ResumeSetting", "  ResumeOff : ResumeSetting", "", "unfoldable pub resolve_global_source : Bool → Bool → ConfigSource", "resolve_global_source has_jsonc has_json = (elim (has_jsonc) [ true ↦ JsoncConfig | false ↦ (elim (has_json) [ true ↦ JsonConfig | false ↦ NoConfig ]) ])", "", "unfoldable pub merge_env_enabled : TriFlag → EnvBoolParse → TriFlag", "merge_env_enabled global_flag env_flag = (elim (env_flag) [ EnvTrue ↦ FlagOn | EnvFalse ↦ FlagOff | EnvGarbage ↦ FlagOff | EnvAbsent ↦ global_flag ])", "", "unfoldable pub merge_auth_setting : AuthSetting → AuthSetting → AuthSetting", "merge_auth_setting global_auth env_auth = (elim (env_auth) [ AuthUnset ↦ global_auth | AuthValid b2r_local0 ↦ (AuthValid (b2r_local0)) | AuthInvalid ↦ AuthInvalid ])", "", "unfoldable pub effective_auth_kind : AuthSetting → AuthKind", "effective_auth_kind setting = (elim (setting) [ AuthValid b2r_local1 ↦ b2r_local1 | AuthUnset ↦ GeminiKey | AuthInvalid ↦ GeminiKey ])", "", "unfoldable pub gate_with_kind : AuthKind → EnvBoolParse → TriFlag → Bool → GateVerdict", "gate_with_kind kind env_flag global_flag has_sentinel = (elim (env_flag) [ EnvGarbage ↦ (GateDeny (DenyEnvGarbage)) | EnvFalse ↦ (GateDeny (DenyDisabled)) | EnvTrue ↦ (GateAllow (kind)) | EnvAbsent ↦ (elim (global_flag) [ FlagOff ↦ (GateDeny (DenyDisabled)) | FlagOn ↦ (GateAllow (kind)) | FlagUnset ↦ (elim (has_sentinel) [ true ↦ (GateAllow (kind)) | false ↦ (GateDeny (DenyNotOptedIn)) ]) ]) ])", "", "unfoldable pub decide_provider_gate : ProviderOp → AuthSetting → TriFlag → EnvBoolParse → Bool → GateVerdict", "decide_provider_gate op auth global_flag env_flag has_sentinel = (elim (auth) [ AuthInvalid ↦ (GateDeny (DenyInvalidAuth)) | AuthUnset ↦ (gate_with_kind (GeminiKey) (env_flag) (global_flag) (has_sentinel)) | AuthValid b2r_local2 ↦ (gate_with_kind (b2r_local2) (env_flag) (global_flag) (has_sentinel)) ])", "", "unfoldable pub decide_subscription_enabled : TriFlag → EnvBoolParse → AuthSetting → Bool → TriFlag → EnvBoolParse → Bool", "decide_subscription_enabled provider_flag provider_env provider_auth has_sentinel sub_flag sub_env = (elim (sub_flag) [ FlagOn ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ true ]) | FlagOff ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) | FlagUnset ↦ (elim (sub_env) [ EnvTrue ↦ true | EnvFalse ↦ false | EnvGarbage ↦ false | EnvAbsent ↦ false ]) ])", "", "unfoldable pub decide_cache_action : Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction", "decide_cache_action forced cached_ok meta_matches now checked_at ttl = (elim (forced) [ false ↦ (elim (cached_ok) [ true ↦ (elim (meta_matches) [ true ↦ (cond ((ltb (now) (checked_at))) (RunProbe) ((cond ((ltb (((now) - (checked_at))) (ttl))) (UseCached) (RunProbe)))) | false ↦ RunProbe ]) | false ↦ RunProbe ]) | true ↦ RunProbe ])", "", "unfoldable pub model_cache_meta_matches : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool", "model_cache_meta_matches schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches = ((schema_ok) && (((exe_known) && (((exe_matches) && (((mtime_known) && (((mtime_matches) && (((auth_known) && (auth_matches))))))))))))", "", "unfoldable pub decide_model_cache_action : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → CacheAction", "decide_model_cache_action forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known auth_matches now fetched_at ttl = (decide_cache_action (forced) (has_entries) ((model_cache_meta_matches (schema_ok) (exe_known) (exe_matches) (mtime_known) (mtime_matches) (auth_known) (auth_matches))) (now) (fetched_at) (ttl))", "", "unfoldable pub decide_model_refresh_source : Bool → Bool → Bool → Bool → CacheAction → Bool → Bool → ℕ → ℕ → ModelRefreshSource", "decide_model_refresh_source gate_allowed forced allow_network aborted disk_action probed_ok probed_meta_matches probed_at disk_at = (elim (gate_allowed) [ false ↦ RefreshUseStatic | true ↦ (elim (forced) [ true ↦ (cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)) | false ↦ (elim (disk_action) [ UseCached ↦ (cond (((((probed_ok) && (probed_meta_matches))) && ((ltb (disk_at) (probed_at))))) (RefreshUseProbed) (RefreshUseDisk)) | RunProbe ↦ (cond (((probed_ok) && (probed_meta_matches))) (RefreshUseProbed) ((cond (((allow_network) && ((not (aborted))))) (RefreshRunProbe) (RefreshUseStatic)))) ]) ]) ])", "", "unfoldable pub decide_executable : ExeSlot → ExeSlot → ExeDecision", "decide_executable env_slot setting_slot = (elim (env_slot) [ ExePresent ↦ ExeUseEnv | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ (elim (setting_slot) [ ExePresent ↦ ExeUseSetting | ExeNotExecutable ↦ ExeFailClosed | ExeMissing ↦ ExeSearchPath ]) ])", "", "unfoldable pub should_resume_conversation : ResumeSetting → Bool → Bool", "should_resume_conversation mode has_conversation = (elim (mode) [ ResumeAuto ↦ (elim (has_conversation) [ true ↦ true | false ↦ false ]) | ResumeOff ↦ false ])", "", "unfoldable pub is_gate_allow : GateVerdict → Bool", "is_gate_allow v = (elim (v) [ GateAllow b2r_local168 ↦ true | GateDeny b2r_local169 ↦ false ])"] : List<&2, String>}:
  {==}

def spec_parts() -> List<&2, SpecPart>:
  spec_parts_0()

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
    Specs{"senpi_policy", [["AuthInvalid", "AuthSetting", "AuthValid", "CacheAction", "DenyDisabled"], ["DenyInvalidAuth", "EnvAbsent", "EnvBoolParse", "EnvFalse", "EnvGarbage"], ["ExeFailClosed", "ExeMissing", "ExeNotExecutable", "ExeSlot", "FlagOff", "FlagOn"], ["FlagUnset", "GateAllow", "GateDeny", "JsonConfig", "JsoncConfig", "NoConfig"], ["OauthBusiness", "OauthPersonal", "ProviderOp", "RefreshRunProbe", "RefreshUseDisk"], ["RefreshUseProbed", "RefreshUseStatic", "RunProbe", "TriFlag", "UseCached"], ["decide_cache_action", "decide_executable", "decide_model_cache_action"], ["decide_model_refresh_source", "decide_provider_gate"], ["decide_subscription_enabled", "is_gate_allow", "resolve_global_source"]]},
    Has{KLaw{[], "jsonc_dominates_json", None{}, ["", "        (has_json : Bool) →", "        resolve_global_source true has_json ≡ JsoncConfig", "    "]}},
    Has{KLaw{[], "json_when_no_jsonc", None{}, ["", "        resolve_global_source false true ≡ JsonConfig", "    "]}},
    Has{KLaw{[], "no_config_when_neither", None{}, ["", "        resolve_global_source false false ≡ NoConfig", "    "]}},
    Has{KLaw{[], "invalid_auth_always_denies", None{}, ["", "        (op : ProviderOp) → (gflag : TriFlag) → (eflag : EnvBoolParse) →", "        (sentinel : Bool) →", "        decide_provider_gate op AuthInvalid gflag eflag sentinel", "        ≡ GateDeny DenyInvalidAuth", "    "]}},
    Has{KLaw{[], "env_garbage_fails_closed_provider", None{}, ["", "        (op : ProviderOp) → (auth : AuthSetting) → (gflag : TriFlag) →", "        (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth gflag EnvGarbage sentinel)", "        ≡ false", "    "]}},
    Has{KLaw{[], "env_garbage_fails_closed_sub", None{}, ["", "        (pflag : TriFlag) → (penv : EnvBoolParse) → (pauth : AuthSetting) →", "        (sentinel : Bool) → (sflag : TriFlag) →", "        decide_subscription_enabled pflag penv pauth sentinel sflag EnvGarbage", "        ≡ false", "    "]}},
    Has{KLaw{[], "explicit_disable_dominates_sentinel", None{}, ["", "        (op : ProviderOp) → (auth : AuthSetting) → (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth FlagOff EnvAbsent sentinel)", "        ≡ false", "    "]}},
    Has{KLaw{[], "env_false_dominates_global_on", None{}, ["", "        (op : ProviderOp) → (auth : AuthSetting) → (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth FlagOn EnvFalse sentinel)", "        ≡ false", "    "]}},
    Has{KLaw{[], "default_off_without_sentinel", None{}, ["", "        (op : ProviderOp) → (auth : AuthSetting) →", "        is_gate_allow (decide_provider_gate op auth FlagUnset EnvAbsent false)", "        ≡ false", "    "]}},
    Has{KLaw{[], "subscription_non_interference", None{}, ["", "        (pflag1 pflag2 : TriFlag) → (penv1 penv2 : EnvBoolParse) →", "        (pauth1 pauth2 : AuthSetting) → (s1 s2 : Bool) → (sflag : TriFlag) →", "        (senv : EnvBoolParse) →", "        decide_subscription_enabled pflag1 penv1 pauth1 s1 sflag senv", "        ≡ decide_subscription_enabled pflag2 penv2 pauth2 s2 sflag senv", "    "]}},
    Has{KLaw{[], "sub_default_off", None{}, ["", "        (pflag : TriFlag) → (penv : EnvBoolParse) → (pauth : AuthSetting) →", "        (sentinel : Bool) →", "        decide_subscription_enabled pflag penv pauth sentinel FlagUnset EnvAbsent", "        ≡ false", "    "]}},
    Has{KLaw{[], "cache_forced_runs_probe", None{}, ["", "        (ok meta : Bool) → (now checked ttl : ℕ) →", "        decide_cache_action true ok meta now checked ttl ≡ RunProbe", "    "]}},
    Has{KLaw{[], "cache_meta_mismatch_runs_probe", None{}, ["", "        (forced ok : Bool) → (now checked ttl : ℕ) →", "        decide_cache_action forced ok false now checked ttl ≡ RunProbe", "    "]}},
    Has{KLaw{[], "cache_clock_skew_runs_probe", None{}, ["", "        (forced ok meta : Bool) → (now gap ttl : ℕ) →", "        decide_cache_action forced ok meta now (now + (1 + gap)) ttl ≡ RunProbe", "    "]}},
    Has{KLaw{[], "cache_expired_runs_probe", None{}, ["", "        (forced ok meta : Bool) → (checked ttl extra : ℕ) →", "        decide_cache_action forced ok meta (checked + (ttl + extra)) checked ttl", "        ≡ RunProbe", "    "]}},
    Has{KLaw{[], "explicit_exe_env_fails_closed", None{}, ["", "        (s : ExeSlot) →", "        decide_executable ExeNotExecutable s ≡ ExeFailClosed", "    "]}},
    Has{KLaw{[], "explicit_exe_setting_fails_closed", None{}, ["", "        decide_executable ExeMissing ExeNotExecutable ≡ ExeFailClosed", "    "]}},
    Has{KLaw{[], "oauth_personal_allowed_when_enabled", None{}, ["", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthPersonal) FlagOn EnvAbsent sentinel", "        ≡ GateAllow OauthPersonal", "    "]}},
    Has{KLaw{[], "oauth_business_allowed_when_enabled", None{}, ["", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthBusiness) FlagOn EnvAbsent sentinel", "        ≡ GateAllow OauthBusiness", "    "]}},
    Has{KLaw{[], "oauth_personal_denied_when_disabled", None{}, ["", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthPersonal) FlagOff EnvAbsent sentinel", "        ≡ GateDeny DenyDisabled", "    "]}},
    Has{KLaw{[], "oauth_business_denied_when_disabled", None{}, ["", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthBusiness) FlagOff EnvAbsent sentinel", "        ≡ GateDeny DenyDisabled", "    "]}},
    Has{KLaw{[], "model_cache_mtime_mismatch_runs_probe", None{}, ["", "        (forced has_entries schema_ok exe_known exe_matches mtime_known auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            mtime_known", "            false", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    "]}},
    Has{KLaw{[], "model_cache_exe_mismatch_runs_probe", None{}, ["", "        (forced has_entries schema_ok exe_known mtime_known mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            false", "            mtime_known", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    "]}},
    Has{KLaw{[], "model_cache_auth_mismatch_runs_probe", None{}, ["", "        (forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            mtime_known", "            mtime_matches", "            auth_known", "            false", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    "]}},
    Has{KLaw{[], "model_cache_legacy_schema_runs_probe", None{}, ["", "        (forced has_entries exe_known exe_matches mtime_known mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            false", "            exe_known", "            exe_matches", "            mtime_known", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    "]}},
    Has{KLaw{[], "model_cache_unknown_mtime_runs_probe", None{}, ["", "        (forced has_entries schema_ok exe_known exe_matches mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            false", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "", "ghost {", "    from Rattle.senpi_policy.specs use", "        AuthInvalid, AuthSetting, AuthValid, CacheAction, DenyDisabled,", "        DenyInvalidAuth, EnvAbsent, EnvBoolParse, EnvFalse, EnvGarbage,", "        ExeFailClosed, ExeMissing, ExeNotExecutable, ExeSlot, FlagOff, FlagOn,", "        FlagUnset, GateAllow, GateDeny, JsonConfig, JsoncConfig, NoConfig,", "        OauthBusiness, OauthPersonal, ProviderOp, RefreshRunProbe, RefreshUseDisk,", "        RefreshUseProbed, RefreshUseStatic, RunProbe, TriFlag, UseCached,", "        decide_cache_action, decide_executable, decide_model_cache_action,", "        decide_model_refresh_source, decide_provider_gate,", "        decide_subscription_enabled, is_gate_allow, resolve_global_source", "};", "", "#[total]", "pub fn jsonc_dominates_json()", "    ensures {", "        (has_json : Bool) →", "        resolve_global_source true has_json ≡ JsoncConfig", "    }", "{}", "", "#[total]", "pub fn json_when_no_jsonc()", "    ensures {", "        resolve_global_source false true ≡ JsonConfig", "    }", "{}", "", "#[total]", "pub fn no_config_when_neither()", "    ensures {", "        resolve_global_source false false ≡ NoConfig", "    }", "{}", "", "#[total]", "pub fn invalid_auth_always_denies()", "    ensures {", "        (op : ProviderOp) → (gflag : TriFlag) → (eflag : EnvBoolParse) →", "        (sentinel : Bool) →", "        decide_provider_gate op AuthInvalid gflag eflag sentinel", "        ≡ GateDeny DenyInvalidAuth", "    }", "{}", "", "#[total]", "pub fn env_garbage_fails_closed_provider()", "    ensures {", "        (op : ProviderOp) → (auth : AuthSetting) → (gflag : TriFlag) →", "        (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth gflag EnvGarbage sentinel)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn env_garbage_fails_closed_sub()", "    ensures {", "        (pflag : TriFlag) → (penv : EnvBoolParse) → (pauth : AuthSetting) →", "        (sentinel : Bool) → (sflag : TriFlag) →", "        decide_subscription_enabled pflag penv pauth sentinel sflag EnvGarbage", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn explicit_disable_dominates_sentinel()", "    ensures {", "        (op : ProviderOp) → (auth : AuthSetting) → (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth FlagOff EnvAbsent sentinel)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn env_false_dominates_global_on()", "    ensures {", "        (op : ProviderOp) → (auth : AuthSetting) → (sentinel : Bool) →", "        is_gate_allow (decide_provider_gate op auth FlagOn EnvFalse sentinel)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn default_off_without_sentinel()", "    ensures {", "        (op : ProviderOp) → (auth : AuthSetting) →", "        is_gate_allow (decide_provider_gate op auth FlagUnset EnvAbsent false)", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn subscription_non_interference()", "    ensures {", "        (pflag1 pflag2 : TriFlag) → (penv1 penv2 : EnvBoolParse) →", "        (pauth1 pauth2 : AuthSetting) → (s1 s2 : Bool) → (sflag : TriFlag) →", "        (senv : EnvBoolParse) →", "        decide_subscription_enabled pflag1 penv1 pauth1 s1 sflag senv", "        ≡ decide_subscription_enabled pflag2 penv2 pauth2 s2 sflag senv", "    }", "{}", "", "#[total]", "pub fn sub_default_off()", "    ensures {", "        (pflag : TriFlag) → (penv : EnvBoolParse) → (pauth : AuthSetting) →", "        (sentinel : Bool) →", "        decide_subscription_enabled pflag penv pauth sentinel FlagUnset EnvAbsent", "        ≡ false", "    }", "{}", "", "#[total]", "pub fn cache_forced_runs_probe()", "    ensures {", "        (ok meta : Bool) → (now checked ttl : ℕ) →", "        decide_cache_action true ok meta now checked ttl ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn cache_meta_mismatch_runs_probe()", "    ensures {", "        (forced ok : Bool) → (now checked ttl : ℕ) →", "        decide_cache_action forced ok false now checked ttl ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn cache_clock_skew_runs_probe()", "    ensures {", "        (forced ok meta : Bool) → (now gap ttl : ℕ) →", "        decide_cache_action forced ok meta now (now + (1 + gap)) ttl ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn cache_expired_runs_probe()", "    ensures {", "        (forced ok meta : Bool) → (checked ttl extra : ℕ) →", "        decide_cache_action forced ok meta (checked + (ttl + extra)) checked ttl", "        ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn explicit_exe_env_fails_closed()", "    ensures {", "        (s : ExeSlot) →", "        decide_executable ExeNotExecutable s ≡ ExeFailClosed", "    }", "{}", "", "#[total]", "pub fn explicit_exe_setting_fails_closed()", "    ensures {", "        decide_executable ExeMissing ExeNotExecutable ≡ ExeFailClosed", "    }", "{}", "", "#[total]", "pub fn oauth_personal_allowed_when_enabled()", "    ensures {", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthPersonal) FlagOn EnvAbsent sentinel", "        ≡ GateAllow OauthPersonal", "    }", "{}", "", "#[total]", "pub fn oauth_business_allowed_when_enabled()", "    ensures {", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthBusiness) FlagOn EnvAbsent sentinel", "        ≡ GateAllow OauthBusiness", "    }", "{}", "", "#[total]", "pub fn oauth_personal_denied_when_disabled()", "    ensures {", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthPersonal) FlagOff EnvAbsent sentinel", "        ≡ GateDeny DenyDisabled", "    }", "{}", "", "#[total]", "pub fn oauth_business_denied_when_disabled()", "    ensures {", "        (op : ProviderOp) → (sentinel : Bool) →", "        decide_provider_gate op (AuthValid OauthBusiness) FlagOff EnvAbsent sentinel", "        ≡ GateDeny DenyDisabled", "    }", "{}", "", "#[total]", "pub fn model_cache_mtime_mismatch_runs_probe()", "    ensures {", "        (forced has_entries schema_ok exe_known exe_matches mtime_known auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            mtime_known", "            false", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn model_cache_exe_mismatch_runs_probe()", "    ensures {", "        (forced has_entries schema_ok exe_known mtime_known mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            false", "            mtime_known", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn model_cache_auth_mismatch_runs_probe()", "    ensures {", "        (forced has_entries schema_ok exe_known exe_matches mtime_known mtime_matches auth_known : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            mtime_known", "            mtime_matches", "            auth_known", "            false", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn model_cache_legacy_schema_runs_probe()", "    ensures {", "        (forced has_entries exe_known exe_matches mtime_known mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            false", "            exe_known", "            exe_matches", "            mtime_known", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    }", "{}", "", "#[total]", "pub fn model_cache_unknown_mtime_runs_probe()", "    ensures {", "        (forced has_entries schema_ok exe_known exe_matches mtime_matches auth_known auth_matches : Bool) →", "        (now fetched_at ttl : ℕ) →", "        decide_model_cache_action", "            forced", "            has_entries", "            schema_ok", "            exe_known", "            exe_matches", "            false", "            mtime_matches", "            auth_known", "            auth_matches", "            now", "            fetched_at", "            ttl", "        ≡ RunProbe", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt_1() -> List<&2, Part>:
  [
    Has{KLaw{[], "model_cache_valid_within_ttl_uses_cached", None{}, ["", "        (fetched_at elapsed rem : ℕ) →", "        decide_model_cache_action", "            false", "            true", "            true", "            true", "            true", "            true", "            true", "            true", "            true", "            (fetched_at + elapsed)", "            fetched_at", "            (elapsed + (1 + rem))", "        ≡ UseCached", "    "]}},
    Has{KLaw{[], "refresh_denied_gate_uses_static", None{}, ["", "        (forced allow_network aborted : Bool) → (disk_action : CacheAction) →", "        (probed_ok probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            false", "            forced", "            allow_network", "            aborted", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseStatic", "    "]}},
    Has{KLaw{[], "refresh_forced_with_network_runs_probe", None{}, ["", "        (disk_action : CacheAction) → (probed_ok probed_meta : Bool) →", "        (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            true", "            true", "            false", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshRunProbe", "    "]}},
    Has{KLaw{[], "refresh_forced_aborted_never_probes", None{}, ["", "        (allow_network : Bool) → (disk_action : CacheAction) →", "        (probed_ok probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            true", "            allow_network", "            true", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseStatic", "    "]}},
    Has{KLaw{[], "refresh_probed_newer_beats_disk", None{}, ["", "        (allow_network aborted : Bool) → (disk_at gap : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            UseCached", "            true", "            true", "            (disk_at + (1 + gap))", "            disk_at", "        ≡ RefreshUseProbed", "    "]}},
    Has{KLaw{[], "refresh_stale_disk_uses_matching_probed", None{}, ["", "        (allow_network aborted : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            RunProbe", "            true", "            true", "            probed_at", "            disk_at", "        ≡ RefreshUseProbed", "    "]}},
    Has{KLaw{[], "refresh_valid_disk_without_probed_uses_disk", None{}, ["", "        (allow_network aborted probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            UseCached", "            false", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseDisk", "    "]}},
    Has{KLaw{[], "refresh_stale_disk_mismatched_probe_runs_probe", None{}, ["", "        (probed_ok : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            true", "            false", "            RunProbe", "            probed_ok", "            false", "            probed_at", "            disk_at", "        ≡ RefreshRunProbe", "    "]}}
  ]

def laws_rt_text_1() -> {show_parts(laws_rt_1()) == ["#[total]", "pub fn model_cache_valid_within_ttl_uses_cached()", "    ensures {", "        (fetched_at elapsed rem : ℕ) →", "        decide_model_cache_action", "            false", "            true", "            true", "            true", "            true", "            true", "            true", "            true", "            true", "            (fetched_at + elapsed)", "            fetched_at", "            (elapsed + (1 + rem))", "        ≡ UseCached", "    }", "{}", "", "#[total]", "pub fn refresh_denied_gate_uses_static()", "    ensures {", "        (forced allow_network aborted : Bool) → (disk_action : CacheAction) →", "        (probed_ok probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            false", "            forced", "            allow_network", "            aborted", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseStatic", "    }", "{}", "", "#[total]", "pub fn refresh_forced_with_network_runs_probe()", "    ensures {", "        (disk_action : CacheAction) → (probed_ok probed_meta : Bool) →", "        (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            true", "            true", "            false", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshRunProbe", "    }", "{}", "", "#[total]", "pub fn refresh_forced_aborted_never_probes()", "    ensures {", "        (allow_network : Bool) → (disk_action : CacheAction) →", "        (probed_ok probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            true", "            allow_network", "            true", "            disk_action", "            probed_ok", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseStatic", "    }", "{}", "", "#[total]", "pub fn refresh_probed_newer_beats_disk()", "    ensures {", "        (allow_network aborted : Bool) → (disk_at gap : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            UseCached", "            true", "            true", "            (disk_at + (1 + gap))", "            disk_at", "        ≡ RefreshUseProbed", "    }", "{}", "", "#[total]", "pub fn refresh_stale_disk_uses_matching_probed()", "    ensures {", "        (allow_network aborted : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            RunProbe", "            true", "            true", "            probed_at", "            disk_at", "        ≡ RefreshUseProbed", "    }", "{}", "", "#[total]", "pub fn refresh_valid_disk_without_probed_uses_disk()", "    ensures {", "        (allow_network aborted probed_meta : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            allow_network", "            aborted", "            UseCached", "            false", "            probed_meta", "            probed_at", "            disk_at", "        ≡ RefreshUseDisk", "    }", "{}", "", "#[total]", "pub fn refresh_stale_disk_mismatched_probe_runs_probe()", "    ensures {", "        (probed_ok : Bool) → (probed_at disk_at : ℕ) →", "        decide_model_refresh_source", "            true", "            false", "            true", "            false", "            RunProbe", "            probed_ok", "            false", "            probed_at", "            disk_at", "        ≡ RefreshRunProbe", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  List.append(&2, Part, laws_rt_0(), laws_rt_1())

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_policy") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["jsonc_dominates_json", "json_when_no_jsonc", "no_config_when_neither", "invalid_auth_always_denies", "env_garbage_fails_closed_provider", "env_garbage_fails_closed_sub", "explicit_disable_dominates_sentinel", "env_false_dominates_global_on", "default_off_without_sentinel", "subscription_non_interference", "sub_default_off", "cache_forced_runs_probe", "cache_meta_mismatch_runs_probe", "cache_clock_skew_runs_probe", "cache_expired_runs_probe", "explicit_exe_env_fails_closed", "explicit_exe_setting_fails_closed", "oauth_personal_allowed_when_enabled", "oauth_business_allowed_when_enabled", "oauth_personal_denied_when_disabled", "oauth_business_denied_when_disabled", "model_cache_mtime_mismatch_runs_probe", "model_cache_exe_mismatch_runs_probe", "model_cache_auth_mismatch_runs_probe", "model_cache_legacy_schema_runs_probe", "model_cache_unknown_mtime_runs_probe", "model_cache_valid_within_ttl_uses_cached", "refresh_denied_gate_uses_static", "refresh_forced_with_network_runs_probe", "refresh_forced_aborted_never_probes", "refresh_probed_newer_beats_disk", "refresh_stale_disk_uses_matching_probed", "refresh_valid_disk_without_probed_uses_disk", "refresh_stale_disk_mismatched_probe_runs_probe"] : List<&2, String>}:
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
    -f_decide_cache_action: Bool -> Bool -> Bool -> Nat -> Nat -> Nat -> K.CacheAction,
    -f_decide_executable: K.ExeSlot -> K.ExeSlot -> K.ExeDecision,
    -f_decide_model_cache_action: Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Nat -> Nat -> Nat -> K.CacheAction,
    -f_decide_model_refresh_source: Bool -> Bool -> Bool -> Bool -> K.CacheAction -> Bool -> Bool -> Nat -> Nat -> K.ModelRefreshSource,
    -f_decide_provider_gate: K.ProviderOp -> K.AuthSetting -> K.TriFlag -> K.EnvBoolParse -> Bool -> K.GateVerdict
  }

type OpsG2 is Data:
  OpsG2{
    -f_decide_subscription_enabled: K.TriFlag -> K.EnvBoolParse -> K.AuthSetting -> Bool -> K.TriFlag -> K.EnvBoolParse -> Bool,
    -f_is_gate_allow: K.GateVerdict -> Bool,
    -f_resolve_global_source: Bool -> Bool -> K.ConfigSource
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => v3 => v4 => v5 => K.decide_cache_action(v0, v1, v2, v3, v4, v5), v0 => v1 => K.decide_executable(v0, v1), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => v11 => K.decide_model_cache_action(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11), v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => K.decide_model_refresh_source(v0, v1, v2, v3, v4, v5, v6, v7, v8), v0 => v1 => v2 => v3 => v4 => K.decide_provider_gate(v0, v1, v2, v3, v4)},
    OpsG2{v0 => v1 => v2 => v3 => v4 => v5 => K.decide_subscription_enabled(v0, v1, v2, v3, v4, v5), v0 => L.is_gate_allow(v0), v0 => v1 => K.resolve_global_source(v0, v1)}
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
  T_AuthKind{}
  T_AuthSetting{}
  T_CacheAction{}
  T_ConfigSource{}
  T_DenyCode{}
  T_EnvBoolParse{}
  T_ExeDecision{}
  T_ExeSlot{}
  T_GateVerdict{}
  T_ModelRefreshSource{}
  T_ProviderOp{}
  T_TriFlag{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_AuthKind{}: K.AuthKind
    case T_AuthSetting{}: K.AuthSetting
    case T_CacheAction{}: K.CacheAction
    case T_ConfigSource{}: K.ConfigSource
    case T_DenyCode{}: K.DenyCode
    case T_EnvBoolParse{}: K.EnvBoolParse
    case T_ExeDecision{}: K.ExeDecision
    case T_ExeSlot{}: K.ExeSlot
    case T_GateVerdict{}: K.GateVerdict
    case T_ModelRefreshSource{}: K.ModelRefreshSource
    case T_ProviderOp{}: K.ProviderOp
    case T_TriFlag{}: K.TriFlag

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_AuthKind{}: "AuthKind"
    case T_AuthSetting{}: "AuthSetting"
    case T_CacheAction{}: "CacheAction"
    case T_ConfigSource{}: "ConfigSource"
    case T_DenyCode{}: "DenyCode"
    case T_EnvBoolParse{}: "EnvBoolParse"
    case T_ExeDecision{}: "ExeDecision"
    case T_ExeSlot{}: "ExeSlot"
    case T_GateVerdict{}: "GateVerdict"
    case T_ModelRefreshSource{}: "ModelRefreshSource"
    case T_ProviderOp{}: "ProviderOp"
    case T_TriFlag{}: "TriFlag"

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
  Bool.pick(Ty, String.eq(s, "uthKind"), T_AuthKind{}, Bool.pick(Ty, String.eq(s, "uthSetting"), T_AuthSetting{}, Bad{}))

def rt_type_of_n_3(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "acheAction"), T_CacheAction{}, Bool.pick(Ty, String.eq(s, "onfigSource"), T_ConfigSource{}, Bad{}))

def rt_type_of_n_6(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "eDecision"), T_ExeDecision{}, Bool.pick(Ty, String.eq(s, "eSlot"), T_ExeSlot{}, Bad{}))

def rt_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 120), Bool.pick(Ty, U32.is_eq(c, 110), Bool.pick(Ty, String.eq(r, "vBoolParse"), T_EnvBoolParse{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 120), rt_type_of_n_6(r), Bad{}))

def rt_type_of_n_4(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_5(c, r)

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 71), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_lt(c, 66), Bool.pick(Ty, U32.is_eq(c, 65), rt_type_of_n_2(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "ool"), Boo{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 68), Bool.pick(Ty, U32.is_eq(c, 67), rt_type_of_n_3(r), Bad{}), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "enyCode"), T_DenyCode{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), rt_type_of_n_4(r), Bad{})))), Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 77), Bool.pick(Ty, U32.is_eq(c, 71), Bool.pick(Ty, String.eq(r, "ateVerdict"), T_GateVerdict{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 77), Bool.pick(Ty, String.eq(r, "odelRefreshSource"), T_ModelRefreshSource{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "roviderOp"), T_ProviderOp{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 84), Bool.pick(Ty, String.eq(r, "riFlag"), T_TriFlag{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{})))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_n_6(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "uthKind"), T_AuthKind{}, Bool.pick(Ty, String.eq(s, "uthSetting"), T_AuthSetting{}, Bad{}))

def bend_type_of_n_7(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "acheAction"), T_CacheAction{}, Bool.pick(Ty, String.eq(s, "onfigSource"), T_ConfigSource{}, Bad{}))

def bend_type_of_n_10(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "eDecision"), T_ExeDecision{}, Bool.pick(Ty, String.eq(s, "eSlot"), T_ExeSlot{}, Bad{}))

def bend_type_of_go_9(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 120), Bool.pick(Ty, U32.is_eq(c, 110), Bool.pick(Ty, String.eq(r, "vBoolParse"), T_EnvBoolParse{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 120), bend_type_of_n_10(r), Bad{}))

def bend_type_of_n_8(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_9(c, r)

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 71), Bool.pick(Ty, U32.is_lt(c, 68), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 65), bend_type_of_n_6(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), bend_type_of_n_7(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "enyCode"), T_DenyCode{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), bend_type_of_n_8(r), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 80), Bool.pick(Ty, U32.is_lt(c, 77), Bool.pick(Ty, U32.is_eq(c, 71), Bool.pick(Ty, String.eq(r, "ateVerdict"), T_GateVerdict{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 77), Bool.pick(Ty, String.eq(r, "odelRefreshSource"), T_ModelRefreshSource{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 84), Bool.pick(Ty, U32.is_eq(c, 80), Bool.pick(Ty, String.eq(r, "roviderOp"), T_ProviderOp{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 84), Bool.pick(Ty, String.eq(r, "riFlag"), T_TriFlag{}, Bad{}), Bad{}))))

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

def same_T_AuthKind(-ops: Ops, loose: Bool, -x: K.AuthKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_AuthKind{}, y}: {x == y : K.AuthKind}
    case _: bad_prop(loose)

def same_T_AuthSetting(-ops: Ops, loose: Bool, -x: K.AuthSetting, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_AuthSetting{}, y}: {x == y : K.AuthSetting}
    case _: bad_prop(loose)

def same_T_CacheAction(-ops: Ops, loose: Bool, -x: K.CacheAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CacheAction{}, y}: {x == y : K.CacheAction}
    case _: bad_prop(loose)

def same_T_ConfigSource(-ops: Ops, loose: Bool, -x: K.ConfigSource, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ConfigSource{}, y}: {x == y : K.ConfigSource}
    case _: bad_prop(loose)

def same_T_DenyCode(-ops: Ops, loose: Bool, -x: K.DenyCode, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DenyCode{}, y}: {x == y : K.DenyCode}
    case _: bad_prop(loose)

def same_T_EnvBoolParse(-ops: Ops, loose: Bool, -x: K.EnvBoolParse, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvBoolParse{}, y}: {x == y : K.EnvBoolParse}
    case _: bad_prop(loose)

def same_T_ExeDecision(-ops: Ops, loose: Bool, -x: K.ExeDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ExeDecision{}, y}: {x == y : K.ExeDecision}
    case _: bad_prop(loose)

def same_T_ExeSlot(-ops: Ops, loose: Bool, -x: K.ExeSlot, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ExeSlot{}, y}: {x == y : K.ExeSlot}
    case _: bad_prop(loose)

def same_T_GateVerdict(-ops: Ops, loose: Bool, -x: K.GateVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_GateVerdict{}, y}: {x == y : K.GateVerdict}
    case _: bad_prop(loose)

def same_T_ModelRefreshSource(-ops: Ops, loose: Bool, -x: K.ModelRefreshSource, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ModelRefreshSource{}, y}: {x == y : K.ModelRefreshSource}
    case _: bad_prop(loose)

def same_T_ProviderOp(-ops: Ops, loose: Bool, -x: K.ProviderOp, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ProviderOp{}, y}: {x == y : K.ProviderOp}
    case _: bad_prop(loose)

def same_T_TriFlag(-ops: Ops, loose: Bool, -x: K.TriFlag, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TriFlag{}, y}: {x == y : K.TriFlag}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_AuthKind{}, x}: same_T_AuthKind(ops, loose, x, v)
    case Val{T_AuthSetting{}, x}: same_T_AuthSetting(ops, loose, x, v)
    case Val{T_CacheAction{}, x}: same_T_CacheAction(ops, loose, x, v)
    case Val{T_ConfigSource{}, x}: same_T_ConfigSource(ops, loose, x, v)
    case Val{T_DenyCode{}, x}: same_T_DenyCode(ops, loose, x, v)
    case Val{T_EnvBoolParse{}, x}: same_T_EnvBoolParse(ops, loose, x, v)
    case Val{T_ExeDecision{}, x}: same_T_ExeDecision(ops, loose, x, v)
    case Val{T_ExeSlot{}, x}: same_T_ExeSlot(ops, loose, x, v)
    case Val{T_GateVerdict{}, x}: same_T_GateVerdict(ops, loose, x, v)
    case Val{T_ModelRefreshSource{}, x}: same_T_ModelRefreshSource(ops, loose, x, v)
    case Val{T_ProviderOp{}, x}: same_T_ProviderOp(ops, loose, x, v)
    case Val{T_TriFlag{}, x}: same_T_TriFlag(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_AuthKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_AuthKind{}, x}: same_T_AuthKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_AuthSetting(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_AuthSetting{}, x}: same_T_AuthSetting(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_CacheAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CacheAction{}, x}: same_T_CacheAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ConfigSource(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ConfigSource{}, x}: same_T_ConfigSource(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_DenyCode(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DenyCode{}, x}: same_T_DenyCode(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_EnvBoolParse(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvBoolParse{}, x}: same_T_EnvBoolParse(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ExeDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ExeDecision{}, x}: same_T_ExeDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ExeSlot(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ExeSlot{}, x}: same_T_ExeSlot(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_GateVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_GateVerdict{}, x}: same_T_GateVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ModelRefreshSource(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ModelRefreshSource{}, x}: same_T_ModelRefreshSource(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ProviderOp(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ProviderOp{}, x}: same_T_ProviderOp(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_TriFlag(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TriFlag{}, x}: same_T_TriFlag(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_AuthKind{}: same_at_T_AuthKind(ops, loose, u, v)
    case T_AuthSetting{}: same_at_T_AuthSetting(ops, loose, u, v)
    case T_CacheAction{}: same_at_T_CacheAction(ops, loose, u, v)
    case T_ConfigSource{}: same_at_T_ConfigSource(ops, loose, u, v)
    case T_DenyCode{}: same_at_T_DenyCode(ops, loose, u, v)
    case T_EnvBoolParse{}: same_at_T_EnvBoolParse(ops, loose, u, v)
    case T_ExeDecision{}: same_at_T_ExeDecision(ops, loose, u, v)
    case T_ExeSlot{}: same_at_T_ExeSlot(ops, loose, u, v)
    case T_GateVerdict{}: same_at_T_GateVerdict(ops, loose, u, v)
    case T_ModelRefreshSource{}: same_at_T_ModelRefreshSource(ops, loose, u, v)
    case T_ProviderOp{}: same_at_T_ProviderOp(ops, loose, u, v)
    case T_TriFlag{}: same_at_T_TriFlag(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_AuthKind(-ops: Ops, loose: Bool, -x: K.AuthKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_AuthKind{}, y}: {x != y : K.AuthKind}
    case _: bad_prop(loose)

def diff_T_AuthSetting(-ops: Ops, loose: Bool, -x: K.AuthSetting, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_AuthSetting{}, y}: {x != y : K.AuthSetting}
    case _: bad_prop(loose)

def diff_T_CacheAction(-ops: Ops, loose: Bool, -x: K.CacheAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_CacheAction{}, y}: {x != y : K.CacheAction}
    case _: bad_prop(loose)

def diff_T_ConfigSource(-ops: Ops, loose: Bool, -x: K.ConfigSource, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ConfigSource{}, y}: {x != y : K.ConfigSource}
    case _: bad_prop(loose)

def diff_T_DenyCode(-ops: Ops, loose: Bool, -x: K.DenyCode, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DenyCode{}, y}: {x != y : K.DenyCode}
    case _: bad_prop(loose)

def diff_T_EnvBoolParse(-ops: Ops, loose: Bool, -x: K.EnvBoolParse, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvBoolParse{}, y}: {x != y : K.EnvBoolParse}
    case _: bad_prop(loose)

def diff_T_ExeDecision(-ops: Ops, loose: Bool, -x: K.ExeDecision, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ExeDecision{}, y}: {x != y : K.ExeDecision}
    case _: bad_prop(loose)

def diff_T_ExeSlot(-ops: Ops, loose: Bool, -x: K.ExeSlot, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ExeSlot{}, y}: {x != y : K.ExeSlot}
    case _: bad_prop(loose)

def diff_T_GateVerdict(-ops: Ops, loose: Bool, -x: K.GateVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_GateVerdict{}, y}: {x != y : K.GateVerdict}
    case _: bad_prop(loose)

def diff_T_ModelRefreshSource(-ops: Ops, loose: Bool, -x: K.ModelRefreshSource, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ModelRefreshSource{}, y}: {x != y : K.ModelRefreshSource}
    case _: bad_prop(loose)

def diff_T_ProviderOp(-ops: Ops, loose: Bool, -x: K.ProviderOp, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ProviderOp{}, y}: {x != y : K.ProviderOp}
    case _: bad_prop(loose)

def diff_T_TriFlag(-ops: Ops, loose: Bool, -x: K.TriFlag, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_TriFlag{}, y}: {x != y : K.TriFlag}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_AuthKind{}, x}: diff_T_AuthKind(ops, loose, x, v)
    case Val{T_AuthSetting{}, x}: diff_T_AuthSetting(ops, loose, x, v)
    case Val{T_CacheAction{}, x}: diff_T_CacheAction(ops, loose, x, v)
    case Val{T_ConfigSource{}, x}: diff_T_ConfigSource(ops, loose, x, v)
    case Val{T_DenyCode{}, x}: diff_T_DenyCode(ops, loose, x, v)
    case Val{T_EnvBoolParse{}, x}: diff_T_EnvBoolParse(ops, loose, x, v)
    case Val{T_ExeDecision{}, x}: diff_T_ExeDecision(ops, loose, x, v)
    case Val{T_ExeSlot{}, x}: diff_T_ExeSlot(ops, loose, x, v)
    case Val{T_GateVerdict{}, x}: diff_T_GateVerdict(ops, loose, x, v)
    case Val{T_ModelRefreshSource{}, x}: diff_T_ModelRefreshSource(ops, loose, x, v)
    case Val{T_ProviderOp{}, x}: diff_T_ProviderOp(ops, loose, x, v)
    case Val{T_TriFlag{}, x}: diff_T_TriFlag(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_AuthKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_AuthKind{}, x}: diff_T_AuthKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_AuthSetting(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_AuthSetting{}, x}: diff_T_AuthSetting(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_CacheAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_CacheAction{}, x}: diff_T_CacheAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ConfigSource(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ConfigSource{}, x}: diff_T_ConfigSource(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_DenyCode(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DenyCode{}, x}: diff_T_DenyCode(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_EnvBoolParse(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvBoolParse{}, x}: diff_T_EnvBoolParse(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ExeDecision(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ExeDecision{}, x}: diff_T_ExeDecision(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ExeSlot(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ExeSlot{}, x}: diff_T_ExeSlot(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_GateVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_GateVerdict{}, x}: diff_T_GateVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ModelRefreshSource(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ModelRefreshSource{}, x}: diff_T_ModelRefreshSource(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ProviderOp(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ProviderOp{}, x}: diff_T_ProviderOp(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_TriFlag(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_TriFlag{}, x}: diff_T_TriFlag(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_AuthKind{}: diff_at_T_AuthKind(ops, loose, u, v)
    case T_AuthSetting{}: diff_at_T_AuthSetting(ops, loose, u, v)
    case T_CacheAction{}: diff_at_T_CacheAction(ops, loose, u, v)
    case T_ConfigSource{}: diff_at_T_ConfigSource(ops, loose, u, v)
    case T_DenyCode{}: diff_at_T_DenyCode(ops, loose, u, v)
    case T_EnvBoolParse{}: diff_at_T_EnvBoolParse(ops, loose, u, v)
    case T_ExeDecision{}: diff_at_T_ExeDecision(ops, loose, u, v)
    case T_ExeSlot{}: diff_at_T_ExeSlot(ops, loose, u, v)
    case T_GateVerdict{}: diff_at_T_GateVerdict(ops, loose, u, v)
    case T_ModelRefreshSource{}: diff_at_T_ModelRefreshSource(ops, loose, u, v)
    case T_ProviderOp{}: diff_at_T_ProviderOp(ops, loose, u, v)
    case T_TriFlag{}: diff_at_T_TriFlag(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_GeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.GeminiKey{}}
    case _: bad(ops)

def c_AgentPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.AgentPlatform{}}
    case _: bad(ops)

def c_OauthPersonal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.OauthPersonal{}}
    case _: bad(ops)

def c_OauthBusiness(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.OauthBusiness{}}
    case _: bad(ops)

def c_AuthUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthSetting{}, K.AuthUnset{}}
    case _: bad(ops)

def c_AuthValid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_AuthKind{}, a0}, Nil{}}: Val{T_AuthSetting{}, K.AuthValid{a0}}
    case _: bad(ops)

def c_AuthInvalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthSetting{}, K.AuthInvalid{}}
    case _: bad(ops)

def c_UseCached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CacheAction{}, K.UseCached{}}
    case _: bad(ops)

def c_RunProbe(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CacheAction{}, K.RunProbe{}}
    case _: bad(ops)

def c_NoConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.NoConfig{}}
    case _: bad(ops)

def c_JsoncConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.JsoncConfig{}}
    case _: bad(ops)

def c_JsonConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.JsonConfig{}}
    case _: bad(ops)

def c_DenyNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyNone{}}
    case _: bad(ops)

def c_DenyInvalidAuth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyInvalidAuth{}}
    case _: bad(ops)

def c_DenyDisabled(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyDisabled{}}
    case _: bad(ops)

def c_DenyNotOptedIn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyNotOptedIn{}}
    case _: bad(ops)

def c_DenyEnvGarbage(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyEnvGarbage{}}
    case _: bad(ops)

def c_EnvAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvAbsent{}}
    case _: bad(ops)

def c_EnvTrue(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvTrue{}}
    case _: bad(ops)

def c_EnvFalse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvFalse{}}
    case _: bad(ops)

def c_EnvGarbage(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvGarbage{}}
    case _: bad(ops)

def c_ExeUseEnv(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeUseEnv{}}
    case _: bad(ops)

def c_ExeUseSetting(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeUseSetting{}}
    case _: bad(ops)

def c_ExeSearchPath(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeSearchPath{}}
    case _: bad(ops)

def c_ExeFailClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeFailClosed{}}
    case _: bad(ops)

def c_ExeMissing(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExeMissing{}}
    case _: bad(ops)

def c_ExePresent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExePresent{}}
    case _: bad(ops)

def c_ExeNotExecutable(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExeNotExecutable{}}
    case _: bad(ops)

def c_GateAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_AuthKind{}, a0}, Nil{}}: Val{T_GateVerdict{}, K.GateAllow{a0}}
    case _: bad(ops)

def c_GateDeny(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_DenyCode{}, a0}, Nil{}}: Val{T_GateVerdict{}, K.GateDeny{a0}}
    case _: bad(ops)

def c_RefreshUseProbed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseProbed{}}
    case _: bad(ops)

def c_RefreshUseDisk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseDisk{}}
    case _: bad(ops)

def c_RefreshRunProbe(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshRunProbe{}}
    case _: bad(ops)

def c_RefreshUseStatic(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseStatic{}}
    case _: bad(ops)

def c_OpAvailability(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpAvailability{}}
    case _: bad(ops)

def c_OpAuthCheck(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpAuthCheck{}}
    case _: bad(ops)

def c_OpResolveAmbient(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpResolveAmbient{}}
    case _: bad(ops)

def c_OpLogin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpLogin{}}
    case _: bad(ops)

def c_OpRefreshToken(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpRefreshToken{}}
    case _: bad(ops)

def c_OpRefreshModels(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpRefreshModels{}}
    case _: bad(ops)

def c_OpFallback(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpFallback{}}
    case _: bad(ops)

def c_OpStream(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpStream{}}
    case _: bad(ops)

def c_FlagUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagUnset{}}
    case _: bad(ops)

def c_FlagOn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagOn{}}
    case _: bad(ops)

def c_FlagOff(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagOff{}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_GeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.GeminiKey{}}
    case _: bad(ops)

def bc_K_AgentPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.AgentPlatform{}}
    case _: bad(ops)

def bc_K_OauthPersonal(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.OauthPersonal{}}
    case _: bad(ops)

def bc_K_OauthBusiness(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthKind{}, K.OauthBusiness{}}
    case _: bad(ops)

def bc_K_AuthUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthSetting{}, K.AuthUnset{}}
    case _: bad(ops)

def bc_K_AuthValid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_AuthKind{}, a0}, Nil{}}: Val{T_AuthSetting{}, K.AuthValid{a0}}
    case _: bad(ops)

def bc_K_AuthInvalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_AuthSetting{}, K.AuthInvalid{}}
    case _: bad(ops)

def bc_K_UseCached(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CacheAction{}, K.UseCached{}}
    case _: bad(ops)

def bc_K_RunProbe(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_CacheAction{}, K.RunProbe{}}
    case _: bad(ops)

def bc_K_NoConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.NoConfig{}}
    case _: bad(ops)

def bc_K_JsoncConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.JsoncConfig{}}
    case _: bad(ops)

def bc_K_JsonConfig(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ConfigSource{}, K.JsonConfig{}}
    case _: bad(ops)

def bc_K_DenyNone(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyNone{}}
    case _: bad(ops)

def bc_K_DenyInvalidAuth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyInvalidAuth{}}
    case _: bad(ops)

def bc_K_DenyDisabled(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyDisabled{}}
    case _: bad(ops)

def bc_K_DenyNotOptedIn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyNotOptedIn{}}
    case _: bad(ops)

def bc_K_DenyEnvGarbage(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DenyCode{}, K.DenyEnvGarbage{}}
    case _: bad(ops)

def bc_K_EnvAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvAbsent{}}
    case _: bad(ops)

def bc_K_EnvTrue(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvTrue{}}
    case _: bad(ops)

def bc_K_EnvFalse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvFalse{}}
    case _: bad(ops)

def bc_K_EnvGarbage(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvBoolParse{}, K.EnvGarbage{}}
    case _: bad(ops)

def bc_K_ExeUseEnv(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeUseEnv{}}
    case _: bad(ops)

def bc_K_ExeUseSetting(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeUseSetting{}}
    case _: bad(ops)

def bc_K_ExeSearchPath(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeSearchPath{}}
    case _: bad(ops)

def bc_K_ExeFailClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeDecision{}, K.ExeFailClosed{}}
    case _: bad(ops)

def bc_K_ExeMissing(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExeMissing{}}
    case _: bad(ops)

def bc_K_ExePresent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExePresent{}}
    case _: bad(ops)

def bc_K_ExeNotExecutable(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ExeSlot{}, K.ExeNotExecutable{}}
    case _: bad(ops)

def bc_K_GateAllow(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_AuthKind{}, a0}, Nil{}}: Val{T_GateVerdict{}, K.GateAllow{a0}}
    case _: bad(ops)

def bc_K_GateDeny(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Con{Val{T_DenyCode{}, a0}, Nil{}}: Val{T_GateVerdict{}, K.GateDeny{a0}}
    case _: bad(ops)

def bc_K_RefreshUseProbed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseProbed{}}
    case _: bad(ops)

def bc_K_RefreshUseDisk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseDisk{}}
    case _: bad(ops)

def bc_K_RefreshRunProbe(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshRunProbe{}}
    case _: bad(ops)

def bc_K_RefreshUseStatic(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ModelRefreshSource{}, K.RefreshUseStatic{}}
    case _: bad(ops)

def bc_K_OpAvailability(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpAvailability{}}
    case _: bad(ops)

def bc_K_OpAuthCheck(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpAuthCheck{}}
    case _: bad(ops)

def bc_K_OpResolveAmbient(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpResolveAmbient{}}
    case _: bad(ops)

def bc_K_OpLogin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpLogin{}}
    case _: bad(ops)

def bc_K_OpRefreshToken(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpRefreshToken{}}
    case _: bad(ops)

def bc_K_OpRefreshModels(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpRefreshModels{}}
    case _: bad(ops)

def bc_K_OpFallback(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpFallback{}}
    case _: bad(ops)

def bc_K_OpStream(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ProviderOp{}, K.OpStream{}}
    case _: bad(ops)

def bc_K_FlagUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagUnset{}}
    case _: bad(ops)

def bc_K_FlagOn(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagOn{}}
    case _: bad(ops)

def bc_K_FlagOff(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_TriFlag{}, K.FlagOff{}}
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

def fn_decide_cache_action_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Num{}, a3}, Con{Val{Num{}, a4}, Con{Val{Num{}, a5}, Nil{}}}}}}}: Val{T_CacheAction{}, fn(a0, a1, a2, a3, a4, a5)}
    case _ _: bad(ops)

def fn_decide_cache_action(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_cache_action_g(ops, gg, xs)

def fn_decide_executable_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{T_ExeSlot{}, a0}, Con{Val{T_ExeSlot{}, a1}, Nil{}}}: Val{T_ExeDecision{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_decide_executable(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_executable_g(ops, gg, xs)

def fn_decide_model_cache_action_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Boo{}, a4}, Con{Val{Boo{}, a5}, Con{Val{Boo{}, a6}, Con{Val{Boo{}, a7}, Con{Val{Boo{}, a8}, Con{Val{Num{}, a9}, Con{Val{Num{}, a10}, Con{Val{Num{}, a11}, Nil{}}}}}}}}}}}}}: Val{T_CacheAction{}, fn(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)}
    case _ _: bad(ops)

def fn_decide_model_cache_action(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_model_cache_action_g(ops, gg, xs)

def fn_decide_model_refresh_source_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Con{Val{T_CacheAction{}, a4}, Con{Val{Boo{}, a5}, Con{Val{Boo{}, a6}, Con{Val{Num{}, a7}, Con{Val{Num{}, a8}, Nil{}}}}}}}}}}: Val{T_ModelRefreshSource{}, fn(a0, a1, a2, a3, a4, a5, a6, a7, a8)}
    case _ _: bad(ops)

def fn_decide_model_refresh_source(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_model_refresh_source_g(ops, gg, xs)

def fn_decide_provider_gate_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{T_ProviderOp{}, a0}, Con{Val{T_AuthSetting{}, a1}, Con{Val{T_TriFlag{}, a2}, Con{Val{T_EnvBoolParse{}, a3}, Con{Val{Boo{}, a4}, Nil{}}}}}}: Val{T_GateVerdict{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_decide_provider_gate(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_decide_provider_gate_g(ops, gg, xs)

def fn_decide_subscription_enabled_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn, _, _} Con{Val{T_TriFlag{}, a0}, Con{Val{T_EnvBoolParse{}, a1}, Con{Val{T_AuthSetting{}, a2}, Con{Val{Boo{}, a3}, Con{Val{T_TriFlag{}, a4}, Con{Val{T_EnvBoolParse{}, a5}, Nil{}}}}}}}: Val{Boo{}, fn(a0, a1, a2, a3, a4, a5)}
    case _ _: bad(ops)

def fn_decide_subscription_enabled(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_decide_subscription_enabled_g(ops, gg, xs)

def fn_is_gate_allow_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, fn, _} Con{Val{T_GateVerdict{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_is_gate_allow(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_is_gate_allow_g(ops, gg, xs)

def fn_resolve_global_source_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, _, fn} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{T_ConfigSource{}, fn(a0, a1)}
    case _ _: bad(ops)

def fn_resolve_global_source(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_resolve_global_source_g(ops, gg, xs)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalid"), c_AuthInvalid(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nset"), c_AuthUnset(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alid"), c_AuthValid(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), name_val_t_n_8(ops, xs, r), bad(ops))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "entPlatform"), c_AgentPlatform(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_4(ops, xs, r), bad(ops)))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "one"), c_DenyNone(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "otOptedIn"), c_DenyNotOptedIn(ops, xs), bad(ops)))

def name_val_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "isabled"), c_DenyDisabled(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvGarbage"), c_DenyEnvGarbage(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalidAuth"), c_DenyInvalidAuth(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), name_val_t_n_18(ops, xs, r), bad(ops))))

def name_val_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_17(ops, xs, c, r)

def name_val_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 121), name_val_t_n_16(ops, xs, r), bad(ops))

def name_val_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_15(ops, xs, c, r)

def name_val_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_14(ops, xs, r), bad(ops))

def name_val_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_13(ops, xs, c, r)

def name_val_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_12(ops, xs, r), bad(ops))

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_11(ops, xs, c, r)

def name_val_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), c_EnvAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_EnvFalse(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arbage"), c_EnvGarbage(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_EnvTrue(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_24(ops, xs, c, r)

def name_val_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), name_val_t_n_23(ops, xs, r), bad(ops))

def name_val_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_22(ops, xs, c, r)

def name_val_t_n_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seEnv"), c_ExeUseEnv(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seSetting"), c_ExeUseSetting(ops, xs), bad(ops)))

def name_val_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ailClosed"), c_ExeFailClosed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "issing"), c_ExeMissing(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otExecutable"), c_ExeNotExecutable(ops, xs), bad(ops)), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "resent"), c_ExePresent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "earchPath"), c_ExeSearchPath(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), name_val_t_n_29(ops, xs, r), bad(ops)))))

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

def name_val_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 120), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), name_val_t_n_21(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), name_val_t_n_25(ops, xs, r), bad(ops)))

def name_val_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_20(ops, xs, c, r)

def name_val_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "n"), c_FlagOn(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ff"), c_FlagOff(ops, xs), bad(ops)))

def name_val_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), name_val_t_n_38(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nset"), c_FlagUnset(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_37(ops, xs, c, r)

def name_val_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), name_val_t_n_36(ops, xs, r), bad(ops))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_35(ops, xs, c, r)

def name_val_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_34(ops, xs, r), bad(ops))

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_33(ops, xs, c, r)

def name_val_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_32(ops, xs, r), bad(ops))

def name_val_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_31(ops, xs, c, r)

def name_val_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "teAllow"), c_GateAllow(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "teDeny"), c_GateDeny(ops, xs), bad(ops)))

def name_val_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_41(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "miniKey"), c_GeminiKey(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_40(ops, xs, c, r)

def name_val_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "soncConfig"), c_JsoncConfig(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "sonConfig"), c_JsonConfig(ops, xs), bad(ops)))

def name_val_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthPersonal"), c_OauthPersonal(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthBusiness"), c_OauthBusiness(ops, xs), bad(ops)))

def name_val_t_n_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "vailability"), c_OpAvailability(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthCheck"), c_OpAuthCheck(ops, xs), bad(ops)))

def name_val_t_n_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "reshToken"), c_OpRefreshToken(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "reshModels"), c_OpRefreshModels(ops, xs), bad(ops)))

def name_val_t_go_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_53(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "olveAmbient"), c_OpResolveAmbient(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_52(ops, xs, c, r)

def name_val_t_go_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_51(ops, xs, r), bad(ops))

def name_val_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_50(ops, xs, c, r)

def name_val_t_go_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_48(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allback"), c_OpFallback(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ogin"), c_OpLogin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_49(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tream"), c_OpStream(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_47(ops, xs, c, r)

def name_val_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_46(ops, xs, r), bad(ops)))

def name_val_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_44(ops, xs, c, r)

def name_val_t_go_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "isk"), c_RefreshUseDisk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "robed"), c_RefreshUseProbed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tatic"), c_RefreshUseStatic(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_73(ops, xs, c, r)

def name_val_t_go_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_72(ops, xs, r), bad(ops))

def name_val_t_n_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_71(ops, xs, c, r)

def name_val_t_go_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_70(ops, xs, r), bad(ops))

def name_val_t_n_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_69(ops, xs, c, r)

def name_val_t_go_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "unProbe"), c_RefreshRunProbe(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), name_val_t_n_68(ops, xs, r), bad(ops)))

def name_val_t_n_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_67(ops, xs, c, r)

def name_val_t_go_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), name_val_t_n_66(ops, xs, r), bad(ops))

def name_val_t_n_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_65(ops, xs, c, r)

def name_val_t_go_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_64(ops, xs, r), bad(ops))

def name_val_t_n_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_63(ops, xs, c, r)

def name_val_t_go_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_62(ops, xs, r), bad(ops))

def name_val_t_n_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_61(ops, xs, c, r)

def name_val_t_go_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_60(ops, xs, r), bad(ops))

def name_val_t_n_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_59(ops, xs, c, r)

def name_val_t_go_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_58(ops, xs, r), bad(ops))

def name_val_t_n_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_57(ops, xs, c, r)

def name_val_t_go_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_56(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nProbe"), c_RunProbe(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_55(ops, xs, c, r)

def name_val_t_n_88(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "odel_cache_action"), fn_decide_model_cache_action(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "odel_refresh_source"), fn_decide_model_refresh_source(ops, xs), bad(ops)))

def name_val_t_go_87(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ache_action"), fn_decide_cache_action(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "xecutable"), fn_decide_executable(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_88(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rovider_gate"), fn_decide_provider_gate(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ubscription_enabled"), fn_decide_subscription_enabled(ops, xs), bad(ops)), bad(ops)))))

def name_val_t_n_86(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_87(ops, xs, c, r)

def name_val_t_go_85(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), name_val_t_n_86(ops, xs, r), bad(ops))

def name_val_t_n_84(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_85(ops, xs, c, r)

def name_val_t_go_83(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_84(ops, xs, r), bad(ops))

def name_val_t_n_82(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_83(ops, xs, c, r)

def name_val_t_go_81(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_82(ops, xs, r), bad(ops))

def name_val_t_n_80(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_81(ops, xs, c, r)

def name_val_t_go_79(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_80(ops, xs, r), bad(ops))

def name_val_t_n_78(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_79(ops, xs, c, r)

def name_val_t_go_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_78(ops, xs, r), bad(ops))

def name_val_t_n_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_77(ops, xs, c, r)

def name_val_t_go_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_76(ops, xs, r), bad(ops))

def name_val_t_n_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_75(ops, xs, c, r)

def name_val_t_n_89(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eb"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tb"), p_ltb(ops, xs), bad(ops)))

def name_val_t_n_90(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), name_val_t_n_10(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), name_val_t_n_19(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), name_val_t_n_30(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 74), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), name_val_t_n_39(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 74), name_val_t_n_42(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oConfig"), c_NoConfig(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), name_val_t_n_43(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_54(ops, xs, r), bad(ops)))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 100), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "seCached"), c_UseCached(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_74(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_false(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "s_gate_allow"), fn_is_gate_allow(ops, xs), bad(ops)), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_89(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_90(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esolve_global_source"), fn_resolve_global_source(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_true(ops, xs), bad(ops)), bad(ops)))))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalid"), bc_K_AuthInvalid(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nset"), bc_K_AuthUnset(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alid"), bc_K_AuthValid(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), bend_ctr_t_n_12(ops, xs, r), bad(ops))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "entPlatform"), bc_K_AgentPlatform(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), bend_ctr_t_n_8(ops, xs, r), bad(ops)))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "one"), bc_K_DenyNone(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "otOptedIn"), bc_K_DenyNotOptedIn(ops, xs), bad(ops)))

def bend_ctr_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "isabled"), bc_K_DenyDisabled(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvGarbage"), bc_K_DenyEnvGarbage(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nvalidAuth"), bc_K_DenyInvalidAuth(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_ctr_t_n_22(ops, xs, r), bad(ops))))

def bend_ctr_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_21(ops, xs, c, r)

def bend_ctr_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 121), bend_ctr_t_n_20(ops, xs, r), bad(ops))

def bend_ctr_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_19(ops, xs, c, r)

def bend_ctr_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_ctr_t_n_18(ops, xs, r), bad(ops))

def bend_ctr_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_17(ops, xs, c, r)

def bend_ctr_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_16(ops, xs, r), bad(ops))

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_15(ops, xs, c, r)

def bend_ctr_t_go_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), bc_K_EnvAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), bc_K_EnvFalse(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arbage"), bc_K_EnvGarbage(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), bc_K_EnvTrue(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_28(ops, xs, c, r)

def bend_ctr_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 118), bend_ctr_t_n_27(ops, xs, r), bad(ops))

def bend_ctr_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_26(ops, xs, c, r)

def bend_ctr_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seEnv"), bc_K_ExeUseEnv(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seSetting"), bc_K_ExeUseSetting(ops, xs), bad(ops)))

def bend_ctr_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ailClosed"), bc_K_ExeFailClosed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "issing"), bc_K_ExeMissing(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otExecutable"), bc_K_ExeNotExecutable(ops, xs), bad(ops)), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "resent"), bc_K_ExePresent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "earchPath"), bc_K_ExeSearchPath(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), bend_ctr_t_n_33(ops, xs, r), bad(ops)))))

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

def bend_ctr_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 120), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), bend_ctr_t_n_25(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 120), bend_ctr_t_n_29(ops, xs, r), bad(ops)))

def bend_ctr_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_24(ops, xs, c, r)

def bend_ctr_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "n"), bc_K_FlagOn(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ff"), bc_K_FlagOff(ops, xs), bad(ops)))

def bend_ctr_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), bend_ctr_t_n_42(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nset"), bc_K_FlagUnset(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_41(ops, xs, c, r)

def bend_ctr_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_ctr_t_n_40(ops, xs, r), bad(ops))

def bend_ctr_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_39(ops, xs, c, r)

def bend_ctr_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_38(ops, xs, r), bad(ops))

def bend_ctr_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_37(ops, xs, c, r)

def bend_ctr_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_36(ops, xs, r), bad(ops))

def bend_ctr_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_35(ops, xs, c, r)

def bend_ctr_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "teAllow"), bc_K_GateAllow(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "teDeny"), bc_K_GateDeny(ops, xs), bad(ops)))

def bend_ctr_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "miniKey"), bc_K_GeminiKey(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_44(ops, xs, c, r)

def bend_ctr_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "soncConfig"), bc_K_JsoncConfig(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "sonConfig"), bc_K_JsonConfig(ops, xs), bad(ops)))

def bend_ctr_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthPersonal"), bc_K_OauthPersonal(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthBusiness"), bc_K_OauthBusiness(ops, xs), bad(ops)))

def bend_ctr_t_n_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "vailability"), bc_K_OpAvailability(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uthCheck"), bc_K_OpAuthCheck(ops, xs), bad(ops)))

def bend_ctr_t_n_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "reshToken"), bc_K_OpRefreshToken(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "reshModels"), bc_K_OpRefreshModels(ops, xs), bad(ops)))

def bend_ctr_t_go_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), bend_ctr_t_n_57(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "olveAmbient"), bc_K_OpResolveAmbient(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_56(ops, xs, c, r)

def bend_ctr_t_go_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_55(ops, xs, r), bad(ops))

def bend_ctr_t_n_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_54(ops, xs, c, r)

def bend_ctr_t_go_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_52(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "allback"), bc_K_OpFallback(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ogin"), bc_K_OpLogin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_53(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tream"), bc_K_OpStream(ops, xs), bad(ops)), bad(ops)))))

def bend_ctr_t_n_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_51(ops, xs, c, r)

def bend_ctr_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_49(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_50(ops, xs, r), bad(ops)))

def bend_ctr_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_48(ops, xs, c, r)

def bend_ctr_t_go_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "isk"), bc_K_RefreshUseDisk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "robed"), bc_K_RefreshUseProbed(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tatic"), bc_K_RefreshUseStatic(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_77(ops, xs, c, r)

def bend_ctr_t_go_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_76(ops, xs, r), bad(ops))

def bend_ctr_t_n_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_75(ops, xs, c, r)

def bend_ctr_t_go_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_74(ops, xs, r), bad(ops))

def bend_ctr_t_n_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_73(ops, xs, c, r)

def bend_ctr_t_go_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "unProbe"), bc_K_RefreshRunProbe(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), bend_ctr_t_n_72(ops, xs, r), bad(ops)))

def bend_ctr_t_n_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_71(ops, xs, c, r)

def bend_ctr_t_go_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), bend_ctr_t_n_70(ops, xs, r), bad(ops))

def bend_ctr_t_n_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_69(ops, xs, c, r)

def bend_ctr_t_go_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_68(ops, xs, r), bad(ops))

def bend_ctr_t_n_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_67(ops, xs, c, r)

def bend_ctr_t_go_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_66(ops, xs, r), bad(ops))

def bend_ctr_t_n_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_65(ops, xs, c, r)

def bend_ctr_t_go_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_64(ops, xs, r), bad(ops))

def bend_ctr_t_n_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_63(ops, xs, c, r)

def bend_ctr_t_go_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), bend_ctr_t_n_62(ops, xs, r), bad(ops))

def bend_ctr_t_n_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_61(ops, xs, c, r)

def bend_ctr_t_go_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_60(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nProbe"), bc_K_RunProbe(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_59(ops, xs, c, r)

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 74), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 68), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), bend_ctr_t_n_14(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), bend_ctr_t_n_23(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), bend_ctr_t_n_34(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), bend_ctr_t_n_43(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 74), bend_ctr_t_n_46(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oConfig"), bc_K_NoConfig(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), bend_ctr_t_n_47(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_58(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "seCached"), bc_K_UseCached(ops, xs), bad(ops)), bad(ops))))))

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

def bend_call_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "odel_cache_action"), fn_decide_model_cache_action(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "odel_refresh_source"), fn_decide_model_refresh_source(ops, xs), bad(ops)))

def bend_call_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ache_action"), fn_decide_cache_action(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "xecutable"), fn_decide_executable(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 112), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_30(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rovider_gate"), fn_decide_provider_gate(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ubscription_enabled"), fn_decide_subscription_enabled(ops, xs), bad(ops)), bad(ops)))))

def bend_call_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_29(ops, xs, c, r)

def bend_call_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_28(ops, xs, r), bad(ops))

def bend_call_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_27(ops, xs, c, r)

def bend_call_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_call_t_n_26(ops, xs, r), bad(ops))

def bend_call_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_25(ops, xs, c, r)

def bend_call_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_call_t_n_24(ops, xs, r), bad(ops))

def bend_call_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_23(ops, xs, c, r)

def bend_call_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_22(ops, xs, r), bad(ops))

def bend_call_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_21(ops, xs, c, r)

def bend_call_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_20(ops, xs, r), bad(ops))

def bend_call_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_19(ops, xs, c, r)

def bend_call_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_call_t_n_18(ops, xs, r), bad(ops))

def bend_call_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_17(ops, xs, c, r)

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esolve_global_source"), fn_resolve_global_source(ops, xs), bad(ops)), bad(ops)))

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

def bend_call_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_geb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_gtb(ops, xs), bad(ops)))

def bend_call_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "e"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "t"), p_ltb(ops, xs), bad(ops)))

def bend_call_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 103), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "q"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 103), bend_call_t_n_45(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_46(ops, xs, r), bad(ops))))

def bend_call_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_44(ops, xs, c, r)

def bend_call_t_go_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 95), bend_call_t_n_43(ops, xs, r), bad(ops))

def bend_call_t_n_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_42(ops, xs, c, r)

def bend_call_t_go_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_call_t_n_41(ops, xs, r), bad(ops))

def bend_call_t_n_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_40(ops, xs, c, r)

def bend_call_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "x"), p_max(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 117), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n"), p_min(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "l"), opfn_o_mul(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_48(ops, xs, c, r)

def bend_call_t_go_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "dd"), opfn_o_add(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_call_t_n_39(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_call_t_n_47(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), opfn_o_sub(ops, xs), bad(ops)), bad(ops))))

def bend_call_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_38(ops, xs, c, r)

def bend_call_t_go_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 46), bend_call_t_n_37(ops, xs, r), bad(ops))

def bend_call_t_n_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_36(ops, xs, c, r)

def bend_call_t_go_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_call_t_n_35(ops, xs, r), bad(ops))

def bend_call_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_34(ops, xs, c, r)

def bend_call_t_go_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_call_t_n_33(ops, xs, r), bad(ops))

def bend_call_t_n_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_32(ops, xs, c, r)

def bend_call_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 105), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_31(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "s_gate_allow"), fn_is_gate_allow(ops, xs), bad(ops)), bad(ops))))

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
def fold_T_AuthKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "AuthKind", R, []), -a_1: ctor_alg(real_ops(), "AuthKind", R, []), -a_2: ctor_alg(real_ops(), "AuthKind", R, []), -a_3: ctor_alg(real_ops(), "AuthKind", R, []), x: K.AuthKind) -> Boxed<R>:
  match x:
    case K.GeminiKey{}: Boxed{a_0}
    case K.AgentPlatform{}: Boxed{a_1}
    case K.OauthPersonal{}: Boxed{a_2}
    case K.OauthBusiness{}: Boxed{a_3}

def fold_T_AuthKind(-R: Type, algs: data_algs(real_ops(), "AuthKind", R, [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}]), x: K.AuthKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_AuthKind_go(R, a_0, a_1, a_2, a_3, x)

def in_T_AuthKind() -> data_algs(real_ops(), "AuthKind", K.AuthKind, [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}]):
  AlgCons{K.GeminiKey{}, AlgCons{K.AgentPlatform{}, AlgCons{K.OauthPersonal{}, AlgCons{K.OauthBusiness{}, AlgNil{}}}}}

law in_fold_T_AuthKind:
  for x: K.AuthKind
  {fold_T_AuthKind_go(K.AuthKind, (K.GeminiKey{}), (K.AgentPlatform{}), (K.OauthPersonal{}), (K.OauthBusiness{}), x) == Boxed{x} : Boxed<K.AuthKind>}
def in_fold_T_AuthKind(x):
  match x:
    case K.GeminiKey{}: {==}
    case K.AgentPlatform{}: {==}
    case K.OauthPersonal{}: {==}
    case K.OauthBusiness{}: {==}

law iso_T_AuthKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "AuthKind", R, [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}])
  ctors_step(real_ops(), "AuthKind", T_AuthKind{}, R, fold_T_AuthKind(R, algs), [CtorDecl{"GeminiKey", [], "AuthKind"}, CtorDecl{"AgentPlatform", [], "AuthKind"}, CtorDecl{"OauthPersonal", [], "AuthKind"}, CtorDecl{"OauthBusiness", [], "AuthKind"}], algs, in_T_AuthKind())
def iso_T_AuthKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_AuthKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_AuthKind{}), T_AuthKind{}, fold_T_AuthKind, in_T_AuthKind())
def data_iso_T_AuthKind():
  Tuple{iso_T_AuthKind_step, in_fold_T_AuthKind}

def fold_T_AuthSetting_go(-R: Type, -a_0: ctor_alg(real_ops(), "AuthSetting", R, []), -a_1: ctor_alg(real_ops(), "AuthSetting", R, ["AuthKind"]), -a_2: ctor_alg(real_ops(), "AuthSetting", R, []), x: K.AuthSetting) -> Boxed<R>:
  match x:
    case K.AuthUnset{}: Boxed{a_0}
    case K.AuthValid{x0}: Boxed{a_1(x0)}
    case K.AuthInvalid{}: Boxed{a_2}

def fold_T_AuthSetting(-R: Type, algs: data_algs(real_ops(), "AuthSetting", R, [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}]), x: K.AuthSetting) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_AuthSetting_go(R, a_0, a_1, a_2, x)

def in_T_AuthSetting() -> data_algs(real_ops(), "AuthSetting", K.AuthSetting, [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}]):
  AlgCons{K.AuthUnset{}, AlgCons{x0 => K.AuthValid{x0}, AlgCons{K.AuthInvalid{}, AlgNil{}}}}

law in_fold_T_AuthSetting:
  for x: K.AuthSetting
  {fold_T_AuthSetting_go(K.AuthSetting, (K.AuthUnset{}), (x0 => K.AuthValid{x0}), (K.AuthInvalid{}), x) == Boxed{x} : Boxed<K.AuthSetting>}
def in_fold_T_AuthSetting(x):
  match x:
    case K.AuthUnset{}: {==}
    case K.AuthValid{x0}: {==}
    case K.AuthInvalid{}: {==}

law iso_T_AuthSetting_step:
  for -R: Type
  for algs: data_algs(real_ops(), "AuthSetting", R, [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}])
  ctors_step(real_ops(), "AuthSetting", T_AuthSetting{}, R, fold_T_AuthSetting(R, algs), [CtorDecl{"AuthUnset", [], "AuthSetting"}, CtorDecl{"AuthValid", ["AuthKind"], "AuthSetting"}, CtorDecl{"AuthInvalid", [], "AuthSetting"}], algs, in_T_AuthSetting())
def iso_T_AuthSetting_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{x0 => {==}, Tuple{{==}, Unit{}}}}

law data_iso_T_AuthSetting:
  data_iso(real_ops(), spec_datas(), ty_name(T_AuthSetting{}), T_AuthSetting{}, fold_T_AuthSetting, in_T_AuthSetting())
def data_iso_T_AuthSetting():
  Tuple{iso_T_AuthSetting_step, in_fold_T_AuthSetting}

def fold_T_CacheAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "CacheAction", R, []), -a_1: ctor_alg(real_ops(), "CacheAction", R, []), x: K.CacheAction) -> Boxed<R>:
  match x:
    case K.UseCached{}: Boxed{a_0}
    case K.RunProbe{}: Boxed{a_1}

def fold_T_CacheAction(-R: Type, algs: data_algs(real_ops(), "CacheAction", R, [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}]), x: K.CacheAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_CacheAction_go(R, a_0, a_1, x)

def in_T_CacheAction() -> data_algs(real_ops(), "CacheAction", K.CacheAction, [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}]):
  AlgCons{K.UseCached{}, AlgCons{K.RunProbe{}, AlgNil{}}}

law in_fold_T_CacheAction:
  for x: K.CacheAction
  {fold_T_CacheAction_go(K.CacheAction, (K.UseCached{}), (K.RunProbe{}), x) == Boxed{x} : Boxed<K.CacheAction>}
def in_fold_T_CacheAction(x):
  match x:
    case K.UseCached{}: {==}
    case K.RunProbe{}: {==}

law iso_T_CacheAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "CacheAction", R, [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}])
  ctors_step(real_ops(), "CacheAction", T_CacheAction{}, R, fold_T_CacheAction(R, algs), [CtorDecl{"UseCached", [], "CacheAction"}, CtorDecl{"RunProbe", [], "CacheAction"}], algs, in_T_CacheAction())
def iso_T_CacheAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_CacheAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_CacheAction{}), T_CacheAction{}, fold_T_CacheAction, in_T_CacheAction())
def data_iso_T_CacheAction():
  Tuple{iso_T_CacheAction_step, in_fold_T_CacheAction}

def fold_T_ConfigSource_go(-R: Type, -a_0: ctor_alg(real_ops(), "ConfigSource", R, []), -a_1: ctor_alg(real_ops(), "ConfigSource", R, []), -a_2: ctor_alg(real_ops(), "ConfigSource", R, []), x: K.ConfigSource) -> Boxed<R>:
  match x:
    case K.NoConfig{}: Boxed{a_0}
    case K.JsoncConfig{}: Boxed{a_1}
    case K.JsonConfig{}: Boxed{a_2}

def fold_T_ConfigSource(-R: Type, algs: data_algs(real_ops(), "ConfigSource", R, [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}]), x: K.ConfigSource) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ConfigSource_go(R, a_0, a_1, a_2, x)

def in_T_ConfigSource() -> data_algs(real_ops(), "ConfigSource", K.ConfigSource, [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}]):
  AlgCons{K.NoConfig{}, AlgCons{K.JsoncConfig{}, AlgCons{K.JsonConfig{}, AlgNil{}}}}

law in_fold_T_ConfigSource:
  for x: K.ConfigSource
  {fold_T_ConfigSource_go(K.ConfigSource, (K.NoConfig{}), (K.JsoncConfig{}), (K.JsonConfig{}), x) == Boxed{x} : Boxed<K.ConfigSource>}
def in_fold_T_ConfigSource(x):
  match x:
    case K.NoConfig{}: {==}
    case K.JsoncConfig{}: {==}
    case K.JsonConfig{}: {==}

law iso_T_ConfigSource_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ConfigSource", R, [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}])
  ctors_step(real_ops(), "ConfigSource", T_ConfigSource{}, R, fold_T_ConfigSource(R, algs), [CtorDecl{"NoConfig", [], "ConfigSource"}, CtorDecl{"JsoncConfig", [], "ConfigSource"}, CtorDecl{"JsonConfig", [], "ConfigSource"}], algs, in_T_ConfigSource())
def iso_T_ConfigSource_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ConfigSource:
  data_iso(real_ops(), spec_datas(), ty_name(T_ConfigSource{}), T_ConfigSource{}, fold_T_ConfigSource, in_T_ConfigSource())
def data_iso_T_ConfigSource():
  Tuple{iso_T_ConfigSource_step, in_fold_T_ConfigSource}

def fold_T_DenyCode_go(-R: Type, -a_0: ctor_alg(real_ops(), "DenyCode", R, []), -a_1: ctor_alg(real_ops(), "DenyCode", R, []), -a_2: ctor_alg(real_ops(), "DenyCode", R, []), -a_3: ctor_alg(real_ops(), "DenyCode", R, []), -a_4: ctor_alg(real_ops(), "DenyCode", R, []), x: K.DenyCode) -> Boxed<R>:
  match x:
    case K.DenyNone{}: Boxed{a_0}
    case K.DenyInvalidAuth{}: Boxed{a_1}
    case K.DenyDisabled{}: Boxed{a_2}
    case K.DenyNotOptedIn{}: Boxed{a_3}
    case K.DenyEnvGarbage{}: Boxed{a_4}

def fold_T_DenyCode(-R: Type, algs: data_algs(real_ops(), "DenyCode", R, [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}]), x: K.DenyCode) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}: fold_T_DenyCode_go(R, a_0, a_1, a_2, a_3, a_4, x)

def in_T_DenyCode() -> data_algs(real_ops(), "DenyCode", K.DenyCode, [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}]):
  AlgCons{K.DenyNone{}, AlgCons{K.DenyInvalidAuth{}, AlgCons{K.DenyDisabled{}, AlgCons{K.DenyNotOptedIn{}, AlgCons{K.DenyEnvGarbage{}, AlgNil{}}}}}}

law in_fold_T_DenyCode:
  for x: K.DenyCode
  {fold_T_DenyCode_go(K.DenyCode, (K.DenyNone{}), (K.DenyInvalidAuth{}), (K.DenyDisabled{}), (K.DenyNotOptedIn{}), (K.DenyEnvGarbage{}), x) == Boxed{x} : Boxed<K.DenyCode>}
def in_fold_T_DenyCode(x):
  match x:
    case K.DenyNone{}: {==}
    case K.DenyInvalidAuth{}: {==}
    case K.DenyDisabled{}: {==}
    case K.DenyNotOptedIn{}: {==}
    case K.DenyEnvGarbage{}: {==}

law iso_T_DenyCode_step:
  for -R: Type
  for algs: data_algs(real_ops(), "DenyCode", R, [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}])
  ctors_step(real_ops(), "DenyCode", T_DenyCode{}, R, fold_T_DenyCode(R, algs), [CtorDecl{"DenyNone", [], "DenyCode"}, CtorDecl{"DenyInvalidAuth", [], "DenyCode"}, CtorDecl{"DenyDisabled", [], "DenyCode"}, CtorDecl{"DenyNotOptedIn", [], "DenyCode"}, CtorDecl{"DenyEnvGarbage", [], "DenyCode"}], algs, in_T_DenyCode())
def iso_T_DenyCode_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}

law data_iso_T_DenyCode:
  data_iso(real_ops(), spec_datas(), ty_name(T_DenyCode{}), T_DenyCode{}, fold_T_DenyCode, in_T_DenyCode())
def data_iso_T_DenyCode():
  Tuple{iso_T_DenyCode_step, in_fold_T_DenyCode}

def fold_T_EnvBoolParse_go(-R: Type, -a_0: ctor_alg(real_ops(), "EnvBoolParse", R, []), -a_1: ctor_alg(real_ops(), "EnvBoolParse", R, []), -a_2: ctor_alg(real_ops(), "EnvBoolParse", R, []), -a_3: ctor_alg(real_ops(), "EnvBoolParse", R, []), x: K.EnvBoolParse) -> Boxed<R>:
  match x:
    case K.EnvAbsent{}: Boxed{a_0}
    case K.EnvTrue{}: Boxed{a_1}
    case K.EnvFalse{}: Boxed{a_2}
    case K.EnvGarbage{}: Boxed{a_3}

def fold_T_EnvBoolParse(-R: Type, algs: data_algs(real_ops(), "EnvBoolParse", R, [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}]), x: K.EnvBoolParse) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_EnvBoolParse_go(R, a_0, a_1, a_2, a_3, x)

def in_T_EnvBoolParse() -> data_algs(real_ops(), "EnvBoolParse", K.EnvBoolParse, [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}]):
  AlgCons{K.EnvAbsent{}, AlgCons{K.EnvTrue{}, AlgCons{K.EnvFalse{}, AlgCons{K.EnvGarbage{}, AlgNil{}}}}}

law in_fold_T_EnvBoolParse:
  for x: K.EnvBoolParse
  {fold_T_EnvBoolParse_go(K.EnvBoolParse, (K.EnvAbsent{}), (K.EnvTrue{}), (K.EnvFalse{}), (K.EnvGarbage{}), x) == Boxed{x} : Boxed<K.EnvBoolParse>}
def in_fold_T_EnvBoolParse(x):
  match x:
    case K.EnvAbsent{}: {==}
    case K.EnvTrue{}: {==}
    case K.EnvFalse{}: {==}
    case K.EnvGarbage{}: {==}

law iso_T_EnvBoolParse_step:
  for -R: Type
  for algs: data_algs(real_ops(), "EnvBoolParse", R, [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}])
  ctors_step(real_ops(), "EnvBoolParse", T_EnvBoolParse{}, R, fold_T_EnvBoolParse(R, algs), [CtorDecl{"EnvAbsent", [], "EnvBoolParse"}, CtorDecl{"EnvTrue", [], "EnvBoolParse"}, CtorDecl{"EnvFalse", [], "EnvBoolParse"}, CtorDecl{"EnvGarbage", [], "EnvBoolParse"}], algs, in_T_EnvBoolParse())
def iso_T_EnvBoolParse_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_EnvBoolParse:
  data_iso(real_ops(), spec_datas(), ty_name(T_EnvBoolParse{}), T_EnvBoolParse{}, fold_T_EnvBoolParse, in_T_EnvBoolParse())
def data_iso_T_EnvBoolParse():
  Tuple{iso_T_EnvBoolParse_step, in_fold_T_EnvBoolParse}

def fold_T_ExeDecision_go(-R: Type, -a_0: ctor_alg(real_ops(), "ExeDecision", R, []), -a_1: ctor_alg(real_ops(), "ExeDecision", R, []), -a_2: ctor_alg(real_ops(), "ExeDecision", R, []), -a_3: ctor_alg(real_ops(), "ExeDecision", R, []), x: K.ExeDecision) -> Boxed<R>:
  match x:
    case K.ExeUseEnv{}: Boxed{a_0}
    case K.ExeUseSetting{}: Boxed{a_1}
    case K.ExeSearchPath{}: Boxed{a_2}
    case K.ExeFailClosed{}: Boxed{a_3}

def fold_T_ExeDecision(-R: Type, algs: data_algs(real_ops(), "ExeDecision", R, [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}]), x: K.ExeDecision) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ExeDecision_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ExeDecision() -> data_algs(real_ops(), "ExeDecision", K.ExeDecision, [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}]):
  AlgCons{K.ExeUseEnv{}, AlgCons{K.ExeUseSetting{}, AlgCons{K.ExeSearchPath{}, AlgCons{K.ExeFailClosed{}, AlgNil{}}}}}

law in_fold_T_ExeDecision:
  for x: K.ExeDecision
  {fold_T_ExeDecision_go(K.ExeDecision, (K.ExeUseEnv{}), (K.ExeUseSetting{}), (K.ExeSearchPath{}), (K.ExeFailClosed{}), x) == Boxed{x} : Boxed<K.ExeDecision>}
def in_fold_T_ExeDecision(x):
  match x:
    case K.ExeUseEnv{}: {==}
    case K.ExeUseSetting{}: {==}
    case K.ExeSearchPath{}: {==}
    case K.ExeFailClosed{}: {==}

law iso_T_ExeDecision_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ExeDecision", R, [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}])
  ctors_step(real_ops(), "ExeDecision", T_ExeDecision{}, R, fold_T_ExeDecision(R, algs), [CtorDecl{"ExeUseEnv", [], "ExeDecision"}, CtorDecl{"ExeUseSetting", [], "ExeDecision"}, CtorDecl{"ExeSearchPath", [], "ExeDecision"}, CtorDecl{"ExeFailClosed", [], "ExeDecision"}], algs, in_T_ExeDecision())
def iso_T_ExeDecision_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_ExeDecision:
  data_iso(real_ops(), spec_datas(), ty_name(T_ExeDecision{}), T_ExeDecision{}, fold_T_ExeDecision, in_T_ExeDecision())
def data_iso_T_ExeDecision():
  Tuple{iso_T_ExeDecision_step, in_fold_T_ExeDecision}

def fold_T_ExeSlot_go(-R: Type, -a_0: ctor_alg(real_ops(), "ExeSlot", R, []), -a_1: ctor_alg(real_ops(), "ExeSlot", R, []), -a_2: ctor_alg(real_ops(), "ExeSlot", R, []), x: K.ExeSlot) -> Boxed<R>:
  match x:
    case K.ExeMissing{}: Boxed{a_0}
    case K.ExePresent{}: Boxed{a_1}
    case K.ExeNotExecutable{}: Boxed{a_2}

def fold_T_ExeSlot(-R: Type, algs: data_algs(real_ops(), "ExeSlot", R, [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}]), x: K.ExeSlot) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ExeSlot_go(R, a_0, a_1, a_2, x)

def in_T_ExeSlot() -> data_algs(real_ops(), "ExeSlot", K.ExeSlot, [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}]):
  AlgCons{K.ExeMissing{}, AlgCons{K.ExePresent{}, AlgCons{K.ExeNotExecutable{}, AlgNil{}}}}

law in_fold_T_ExeSlot:
  for x: K.ExeSlot
  {fold_T_ExeSlot_go(K.ExeSlot, (K.ExeMissing{}), (K.ExePresent{}), (K.ExeNotExecutable{}), x) == Boxed{x} : Boxed<K.ExeSlot>}
def in_fold_T_ExeSlot(x):
  match x:
    case K.ExeMissing{}: {==}
    case K.ExePresent{}: {==}
    case K.ExeNotExecutable{}: {==}

law iso_T_ExeSlot_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ExeSlot", R, [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}])
  ctors_step(real_ops(), "ExeSlot", T_ExeSlot{}, R, fold_T_ExeSlot(R, algs), [CtorDecl{"ExeMissing", [], "ExeSlot"}, CtorDecl{"ExePresent", [], "ExeSlot"}, CtorDecl{"ExeNotExecutable", [], "ExeSlot"}], algs, in_T_ExeSlot())
def iso_T_ExeSlot_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ExeSlot:
  data_iso(real_ops(), spec_datas(), ty_name(T_ExeSlot{}), T_ExeSlot{}, fold_T_ExeSlot, in_T_ExeSlot())
def data_iso_T_ExeSlot():
  Tuple{iso_T_ExeSlot_step, in_fold_T_ExeSlot}

def fold_T_GateVerdict_go(-R: Type, -a_0: ctor_alg(real_ops(), "GateVerdict", R, ["AuthKind"]), -a_1: ctor_alg(real_ops(), "GateVerdict", R, ["DenyCode"]), x: K.GateVerdict) -> Boxed<R>:
  match x:
    case K.GateAllow{x0}: Boxed{a_0(x0)}
    case K.GateDeny{x0}: Boxed{a_1(x0)}

def fold_T_GateVerdict(-R: Type, algs: data_algs(real_ops(), "GateVerdict", R, [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}]), x: K.GateVerdict) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_GateVerdict_go(R, a_0, a_1, x)

def in_T_GateVerdict() -> data_algs(real_ops(), "GateVerdict", K.GateVerdict, [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}]):
  AlgCons{x0 => K.GateAllow{x0}, AlgCons{x0 => K.GateDeny{x0}, AlgNil{}}}

law in_fold_T_GateVerdict:
  for x: K.GateVerdict
  {fold_T_GateVerdict_go(K.GateVerdict, (x0 => K.GateAllow{x0}), (x0 => K.GateDeny{x0}), x) == Boxed{x} : Boxed<K.GateVerdict>}
def in_fold_T_GateVerdict(x):
  match x:
    case K.GateAllow{x0}: {==}
    case K.GateDeny{x0}: {==}

law iso_T_GateVerdict_step:
  for -R: Type
  for algs: data_algs(real_ops(), "GateVerdict", R, [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}])
  ctors_step(real_ops(), "GateVerdict", T_GateVerdict{}, R, fold_T_GateVerdict(R, algs), [CtorDecl{"GateAllow", ["AuthKind"], "GateVerdict"}, CtorDecl{"GateDeny", ["DenyCode"], "GateVerdict"}], algs, in_T_GateVerdict())
def iso_T_GateVerdict_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{x0 => {==}, Tuple{x0 => {==}, Unit{}}}

law data_iso_T_GateVerdict:
  data_iso(real_ops(), spec_datas(), ty_name(T_GateVerdict{}), T_GateVerdict{}, fold_T_GateVerdict, in_T_GateVerdict())
def data_iso_T_GateVerdict():
  Tuple{iso_T_GateVerdict_step, in_fold_T_GateVerdict}

def fold_T_ModelRefreshSource_go(-R: Type, -a_0: ctor_alg(real_ops(), "ModelRefreshSource", R, []), -a_1: ctor_alg(real_ops(), "ModelRefreshSource", R, []), -a_2: ctor_alg(real_ops(), "ModelRefreshSource", R, []), -a_3: ctor_alg(real_ops(), "ModelRefreshSource", R, []), x: K.ModelRefreshSource) -> Boxed<R>:
  match x:
    case K.RefreshUseProbed{}: Boxed{a_0}
    case K.RefreshUseDisk{}: Boxed{a_1}
    case K.RefreshRunProbe{}: Boxed{a_2}
    case K.RefreshUseStatic{}: Boxed{a_3}

def fold_T_ModelRefreshSource(-R: Type, algs: data_algs(real_ops(), "ModelRefreshSource", R, [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}]), x: K.ModelRefreshSource) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ModelRefreshSource_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ModelRefreshSource() -> data_algs(real_ops(), "ModelRefreshSource", K.ModelRefreshSource, [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}]):
  AlgCons{K.RefreshUseProbed{}, AlgCons{K.RefreshUseDisk{}, AlgCons{K.RefreshRunProbe{}, AlgCons{K.RefreshUseStatic{}, AlgNil{}}}}}

law in_fold_T_ModelRefreshSource:
  for x: K.ModelRefreshSource
  {fold_T_ModelRefreshSource_go(K.ModelRefreshSource, (K.RefreshUseProbed{}), (K.RefreshUseDisk{}), (K.RefreshRunProbe{}), (K.RefreshUseStatic{}), x) == Boxed{x} : Boxed<K.ModelRefreshSource>}
def in_fold_T_ModelRefreshSource(x):
  match x:
    case K.RefreshUseProbed{}: {==}
    case K.RefreshUseDisk{}: {==}
    case K.RefreshRunProbe{}: {==}
    case K.RefreshUseStatic{}: {==}

law iso_T_ModelRefreshSource_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ModelRefreshSource", R, [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}])
  ctors_step(real_ops(), "ModelRefreshSource", T_ModelRefreshSource{}, R, fold_T_ModelRefreshSource(R, algs), [CtorDecl{"RefreshUseProbed", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseDisk", [], "ModelRefreshSource"}, CtorDecl{"RefreshRunProbe", [], "ModelRefreshSource"}, CtorDecl{"RefreshUseStatic", [], "ModelRefreshSource"}], algs, in_T_ModelRefreshSource())
def iso_T_ModelRefreshSource_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_ModelRefreshSource:
  data_iso(real_ops(), spec_datas(), ty_name(T_ModelRefreshSource{}), T_ModelRefreshSource{}, fold_T_ModelRefreshSource, in_T_ModelRefreshSource())
def data_iso_T_ModelRefreshSource():
  Tuple{iso_T_ModelRefreshSource_step, in_fold_T_ModelRefreshSource}

def fold_T_ProviderOp_go(-R: Type, -a_0: ctor_alg(real_ops(), "ProviderOp", R, []), -a_1: ctor_alg(real_ops(), "ProviderOp", R, []), -a_2: ctor_alg(real_ops(), "ProviderOp", R, []), -a_3: ctor_alg(real_ops(), "ProviderOp", R, []), -a_4: ctor_alg(real_ops(), "ProviderOp", R, []), -a_5: ctor_alg(real_ops(), "ProviderOp", R, []), -a_6: ctor_alg(real_ops(), "ProviderOp", R, []), -a_7: ctor_alg(real_ops(), "ProviderOp", R, []), x: K.ProviderOp) -> Boxed<R>:
  match x:
    case K.OpAvailability{}: Boxed{a_0}
    case K.OpAuthCheck{}: Boxed{a_1}
    case K.OpResolveAmbient{}: Boxed{a_2}
    case K.OpLogin{}: Boxed{a_3}
    case K.OpRefreshToken{}: Boxed{a_4}
    case K.OpRefreshModels{}: Boxed{a_5}
    case K.OpFallback{}: Boxed{a_6}
    case K.OpStream{}: Boxed{a_7}

def fold_T_ProviderOp(-R: Type, algs: data_algs(real_ops(), "ProviderOp", R, [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}]), x: K.ProviderOp) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgNil{}}}}}}}}}: fold_T_ProviderOp_go(R, a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, x)

def in_T_ProviderOp() -> data_algs(real_ops(), "ProviderOp", K.ProviderOp, [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}]):
  AlgCons{K.OpAvailability{}, AlgCons{K.OpAuthCheck{}, AlgCons{K.OpResolveAmbient{}, AlgCons{K.OpLogin{}, AlgCons{K.OpRefreshToken{}, AlgCons{K.OpRefreshModels{}, AlgCons{K.OpFallback{}, AlgCons{K.OpStream{}, AlgNil{}}}}}}}}}

law in_fold_T_ProviderOp:
  for x: K.ProviderOp
  {fold_T_ProviderOp_go(K.ProviderOp, (K.OpAvailability{}), (K.OpAuthCheck{}), (K.OpResolveAmbient{}), (K.OpLogin{}), (K.OpRefreshToken{}), (K.OpRefreshModels{}), (K.OpFallback{}), (K.OpStream{}), x) == Boxed{x} : Boxed<K.ProviderOp>}
def in_fold_T_ProviderOp(x):
  match x:
    case K.OpAvailability{}: {==}
    case K.OpAuthCheck{}: {==}
    case K.OpResolveAmbient{}: {==}
    case K.OpLogin{}: {==}
    case K.OpRefreshToken{}: {==}
    case K.OpRefreshModels{}: {==}
    case K.OpFallback{}: {==}
    case K.OpStream{}: {==}

law iso_T_ProviderOp_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ProviderOp", R, [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}])
  ctors_step(real_ops(), "ProviderOp", T_ProviderOp{}, R, fold_T_ProviderOp(R, algs), [CtorDecl{"OpAvailability", [], "ProviderOp"}, CtorDecl{"OpAuthCheck", [], "ProviderOp"}, CtorDecl{"OpResolveAmbient", [], "ProviderOp"}, CtorDecl{"OpLogin", [], "ProviderOp"}, CtorDecl{"OpRefreshToken", [], "ProviderOp"}, CtorDecl{"OpRefreshModels", [], "ProviderOp"}, CtorDecl{"OpFallback", [], "ProviderOp"}, CtorDecl{"OpStream", [], "ProviderOp"}], algs, in_T_ProviderOp())
def iso_T_ProviderOp_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgNil{}}}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}

law data_iso_T_ProviderOp:
  data_iso(real_ops(), spec_datas(), ty_name(T_ProviderOp{}), T_ProviderOp{}, fold_T_ProviderOp, in_T_ProviderOp())
def data_iso_T_ProviderOp():
  Tuple{iso_T_ProviderOp_step, in_fold_T_ProviderOp}

def fold_T_TriFlag_go(-R: Type, -a_0: ctor_alg(real_ops(), "TriFlag", R, []), -a_1: ctor_alg(real_ops(), "TriFlag", R, []), -a_2: ctor_alg(real_ops(), "TriFlag", R, []), x: K.TriFlag) -> Boxed<R>:
  match x:
    case K.FlagUnset{}: Boxed{a_0}
    case K.FlagOn{}: Boxed{a_1}
    case K.FlagOff{}: Boxed{a_2}

def fold_T_TriFlag(-R: Type, algs: data_algs(real_ops(), "TriFlag", R, [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}]), x: K.TriFlag) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_TriFlag_go(R, a_0, a_1, a_2, x)

def in_T_TriFlag() -> data_algs(real_ops(), "TriFlag", K.TriFlag, [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}]):
  AlgCons{K.FlagUnset{}, AlgCons{K.FlagOn{}, AlgCons{K.FlagOff{}, AlgNil{}}}}

law in_fold_T_TriFlag:
  for x: K.TriFlag
  {fold_T_TriFlag_go(K.TriFlag, (K.FlagUnset{}), (K.FlagOn{}), (K.FlagOff{}), x) == Boxed{x} : Boxed<K.TriFlag>}
def in_fold_T_TriFlag(x):
  match x:
    case K.FlagUnset{}: {==}
    case K.FlagOn{}: {==}
    case K.FlagOff{}: {==}

law iso_T_TriFlag_step:
  for -R: Type
  for algs: data_algs(real_ops(), "TriFlag", R, [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}])
  ctors_step(real_ops(), "TriFlag", T_TriFlag{}, R, fold_T_TriFlag(R, algs), [CtorDecl{"FlagUnset", [], "TriFlag"}, CtorDecl{"FlagOn", [], "TriFlag"}, CtorDecl{"FlagOff", [], "TriFlag"}], algs, in_T_TriFlag())
def iso_T_TriFlag_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_TriFlag:
  data_iso(real_ops(), spec_datas(), ty_name(T_TriFlag{}), T_TriFlag{}, fold_T_TriFlag, in_T_TriFlag())
def data_iso_T_TriFlag():
  Tuple{iso_T_TriFlag_step, in_fold_T_TriFlag}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- jsonc_dominates_json ---
def rt_jsonc_dominates_json() -> RtLaw:
  RtLaw{"jsonc_dominates_json", None{}, LFor{["has_json"], "Bool", LClaim{CEq{Ap{Ap{Nm{"resolve_global_source"}, Nm{"true"}}, Nm{"has_json"}}, Nm{"JsoncConfig"}}}}}

law text_rt_jsonc_dominates_json:
  {show_rt(rt_jsonc_dominates_json()) == law_text(laws_in(laws_rt()), "jsonc_dominates_json") : String}
def text_rt_jsonc_dominates_json():
  {==}

law reads_rt_jsonc_dominates_json:
  {is_rt_law(rt_jsonc_dominates_json()) == True{} : Bool}
def reads_rt_jsonc_dominates_json():
  {==}

def bend_jsonc_dominates_json() -> BendLaw:
  BendLaw{"jsonc_dominates_json", BLawForVal{BQ1{}, "has_json", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_global_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"has_json"}}}}, Sp{1n}, Sp{1n}, BCon{"K.JsoncConfig", BTNil{}}, Sp{1n}, Sp{1n}, "K.ConfigSource", Em{}}}}}

law text_bend_jsonc_dominates_json:
  {show_bend(bend_jsonc_dominates_json()) == "law jsonc_dominates_json:\n  for has_json: Bool\n  {K.resolve_global_source(True{}, has_json) == K.JsoncConfig{} : K.ConfigSource}" : String}
def text_bend_jsonc_dominates_json():
  {==}

law reads_bend_jsonc_dominates_json:
  {is_bend_law(bend_jsonc_dominates_json()) == True{} : Bool}
def reads_bend_jsonc_dominates_json():
  {==}

law from_rattle_jsonc_dominates_json:
  for +ops: Ops
  for proved: says_rt(ops, rt_jsonc_dominates_json(), Nil{}, True{})
  says_bend(ops, bend_jsonc_dominates_json(), False{})
def from_rattle_jsonc_dominates_json(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => proved(v0)

law to_rattle_jsonc_dominates_json:
  for +ops: Ops
  for given: says_bend(ops, bend_jsonc_dominates_json(), True{})
  says_rt(ops, rt_jsonc_dominates_json(), Nil{}, False{})
def to_rattle_jsonc_dominates_json(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => given(v0)

law real_from_rattle_jsonc_dominates_json:
  for proved: says_rt(real_ops(), rt_jsonc_dominates_json(), Nil{}, True{})
  for has_json: Bool
  {K.resolve_global_source(True{}, has_json) == K.JsoncConfig{} : K.ConfigSource}
def real_from_rattle_jsonc_dominates_json(proved, has_json):
  from_rattle_jsonc_dominates_json(real_ops(), proved, has_json)

law real_to_rattle_jsonc_dominates_json:
  for given: @has_json: Bool -> {K.resolve_global_source(True{}, has_json) == K.JsoncConfig{} : K.ConfigSource}
  says_rt(real_ops(), rt_jsonc_dominates_json(), Nil{}, False{})
def real_to_rattle_jsonc_dominates_json(given):
  to_rattle_jsonc_dominates_json(real_ops(), has_json => given(has_json))

# --- json_when_no_jsonc ---
def rt_json_when_no_jsonc() -> RtLaw:
  RtLaw{"json_when_no_jsonc", None{}, LClaim{CEq{Ap{Ap{Nm{"resolve_global_source"}, Nm{"false"}}, Nm{"true"}}, Nm{"JsonConfig"}}}}

law text_rt_json_when_no_jsonc:
  {show_rt(rt_json_when_no_jsonc()) == law_text(laws_in(laws_rt()), "json_when_no_jsonc") : String}
def text_rt_json_when_no_jsonc():
  {==}

law reads_rt_json_when_no_jsonc:
  {is_rt_law(rt_json_when_no_jsonc()) == True{} : Bool}
def reads_rt_json_when_no_jsonc():
  {==}

def bend_json_when_no_jsonc() -> BendLaw:
  BendLaw{"json_when_no_jsonc", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_global_source", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BCon{"True", BTNil{}}}}}, Sp{1n}, Sp{1n}, BCon{"K.JsonConfig", BTNil{}}, Sp{1n}, Sp{1n}, "K.ConfigSource", Em{}}}}

law text_bend_json_when_no_jsonc:
  {show_bend(bend_json_when_no_jsonc()) == "law json_when_no_jsonc:\n  {K.resolve_global_source(False{}, True{}) == K.JsonConfig{} : K.ConfigSource}" : String}
def text_bend_json_when_no_jsonc():
  {==}

law reads_bend_json_when_no_jsonc:
  {is_bend_law(bend_json_when_no_jsonc()) == True{} : Bool}
def reads_bend_json_when_no_jsonc():
  {==}

law from_rattle_json_when_no_jsonc:
  for +ops: Ops
  for proved: says_rt(ops, rt_json_when_no_jsonc(), Nil{}, True{})
  says_bend(ops, bend_json_when_no_jsonc(), False{})
def from_rattle_json_when_no_jsonc(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          proved

law to_rattle_json_when_no_jsonc:
  for +ops: Ops
  for given: says_bend(ops, bend_json_when_no_jsonc(), True{})
  says_rt(ops, rt_json_when_no_jsonc(), Nil{}, False{})
def to_rattle_json_when_no_jsonc(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          given

law real_from_rattle_json_when_no_jsonc:
  for proved: says_rt(real_ops(), rt_json_when_no_jsonc(), Nil{}, True{})
  {K.resolve_global_source(False{}, True{}) == K.JsonConfig{} : K.ConfigSource}
def real_from_rattle_json_when_no_jsonc(proved):
  from_rattle_json_when_no_jsonc(real_ops(), proved)

law real_to_rattle_json_when_no_jsonc:
  for given: {K.resolve_global_source(False{}, True{}) == K.JsonConfig{} : K.ConfigSource}
  says_rt(real_ops(), rt_json_when_no_jsonc(), Nil{}, False{})
def real_to_rattle_json_when_no_jsonc(given):
  to_rattle_json_when_no_jsonc(real_ops(), given)

# --- no_config_when_neither ---
def rt_no_config_when_neither() -> RtLaw:
  RtLaw{"no_config_when_neither", None{}, LClaim{CEq{Ap{Ap{Nm{"resolve_global_source"}, Nm{"false"}}, Nm{"false"}}, Nm{"NoConfig"}}}}

law text_rt_no_config_when_neither:
  {show_rt(rt_no_config_when_neither()) == law_text(laws_in(laws_rt()), "no_config_when_neither") : String}
def text_rt_no_config_when_neither():
  {==}

law reads_rt_no_config_when_neither:
  {is_rt_law(rt_no_config_when_neither()) == True{} : Bool}
def reads_rt_no_config_when_neither():
  {==}

def bend_no_config_when_neither() -> BendLaw:
  BendLaw{"no_config_when_neither", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_global_source", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}, Sp{1n}, Sp{1n}, BCon{"K.NoConfig", BTNil{}}, Sp{1n}, Sp{1n}, "K.ConfigSource", Em{}}}}

law text_bend_no_config_when_neither:
  {show_bend(bend_no_config_when_neither()) == "law no_config_when_neither:\n  {K.resolve_global_source(False{}, False{}) == K.NoConfig{} : K.ConfigSource}" : String}
def text_bend_no_config_when_neither():
  {==}

law reads_bend_no_config_when_neither:
  {is_bend_law(bend_no_config_when_neither()) == True{} : Bool}
def reads_bend_no_config_when_neither():
  {==}

law from_rattle_no_config_when_neither:
  for +ops: Ops
  for proved: says_rt(ops, rt_no_config_when_neither(), Nil{}, True{})
  says_bend(ops, bend_no_config_when_neither(), False{})
def from_rattle_no_config_when_neither(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          proved

law to_rattle_no_config_when_neither:
  for +ops: Ops
  for given: says_bend(ops, bend_no_config_when_neither(), True{})
  says_rt(ops, rt_no_config_when_neither(), Nil{}, False{})
def to_rattle_no_config_when_neither(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          given

law real_from_rattle_no_config_when_neither:
  for proved: says_rt(real_ops(), rt_no_config_when_neither(), Nil{}, True{})
  {K.resolve_global_source(False{}, False{}) == K.NoConfig{} : K.ConfigSource}
def real_from_rattle_no_config_when_neither(proved):
  from_rattle_no_config_when_neither(real_ops(), proved)

law real_to_rattle_no_config_when_neither:
  for given: {K.resolve_global_source(False{}, False{}) == K.NoConfig{} : K.ConfigSource}
  says_rt(real_ops(), rt_no_config_when_neither(), Nil{}, False{})
def real_to_rattle_no_config_when_neither(given):
  to_rattle_no_config_when_neither(real_ops(), given)

# --- invalid_auth_always_denies ---
def rt_invalid_auth_always_denies() -> RtLaw:
  RtLaw{"invalid_auth_always_denies", None{}, LFor{["op"], "ProviderOp", LFor{["gflag"], "TriFlag", LFor{["eflag"], "EnvBoolParse", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"AuthInvalid"}}, Nm{"gflag"}}, Nm{"eflag"}}, Nm{"sentinel"}}, Ap{Nm{"GateDeny"}, Nm{"DenyInvalidAuth"}}}}}}}}}

law text_rt_invalid_auth_always_denies:
  {show_rt(rt_invalid_auth_always_denies()) == law_text(laws_in(laws_rt()), "invalid_auth_always_denies") : String}
def text_rt_invalid_auth_always_denies():
  {==}

law reads_rt_invalid_auth_always_denies:
  {is_rt_law(rt_invalid_auth_always_denies()) == True{} : Bool}
def reads_rt_invalid_auth_always_denies():
  {==}

def bend_invalid_auth_always_denies() -> BendLaw:
  BendLaw{"invalid_auth_always_denies", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "gflag", "K.TriFlag", BLawForVal{BQ1{}, "eflag", "K.EnvBoolParse", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BCon{"K.AuthInvalid", BTNil{}}, BTMore{Sp{1n}, BVar{"gflag"}, BTMore{Sp{1n}, BVar{"eflag"}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GateDeny", BTOne{Em{}, BCon{"K.DenyInvalidAuth", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.GateVerdict", Em{}}}}}}}}

law text_bend_invalid_auth_always_denies:
  {show_bend(bend_invalid_auth_always_denies()) == "law invalid_auth_always_denies:\n  for op: K.ProviderOp\n  for gflag: K.TriFlag\n  for eflag: K.EnvBoolParse\n  for sentinel: Bool\n  {K.decide_provider_gate(op, K.AuthInvalid{}, gflag, eflag, sentinel) == K.GateDeny{K.DenyInvalidAuth{}} : K.GateVerdict}" : String}
def text_bend_invalid_auth_always_denies():
  {==}

law reads_bend_invalid_auth_always_denies:
  {is_bend_law(bend_invalid_auth_always_denies()) == True{} : Bool}
def reads_bend_invalid_auth_always_denies():
  {==}

law from_rattle_invalid_auth_always_denies:
  for +ops: Ops
  for proved: says_rt(ops, rt_invalid_auth_always_denies(), Nil{}, True{})
  says_bend(ops, bend_invalid_auth_always_denies(), False{})
def from_rattle_invalid_auth_always_denies(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_invalid_auth_always_denies:
  for +ops: Ops
  for given: says_bend(ops, bend_invalid_auth_always_denies(), True{})
  says_rt(ops, rt_invalid_auth_always_denies(), Nil{}, False{})
def to_rattle_invalid_auth_always_denies(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_invalid_auth_always_denies:
  for proved: says_rt(real_ops(), rt_invalid_auth_always_denies(), Nil{}, True{})
  for op: K.ProviderOp
  for gflag: K.TriFlag
  for eflag: K.EnvBoolParse
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthInvalid{}, gflag, eflag, sentinel) == K.GateDeny{K.DenyInvalidAuth{}} : K.GateVerdict}
def real_from_rattle_invalid_auth_always_denies(proved, op, gflag, eflag, sentinel):
  from_rattle_invalid_auth_always_denies(real_ops(), proved, op, gflag, eflag, sentinel)

law real_to_rattle_invalid_auth_always_denies:
  for given: @op: K.ProviderOp -> @gflag: K.TriFlag -> @eflag: K.EnvBoolParse -> @sentinel: Bool -> {K.decide_provider_gate(op, K.AuthInvalid{}, gflag, eflag, sentinel) == K.GateDeny{K.DenyInvalidAuth{}} : K.GateVerdict}
  says_rt(real_ops(), rt_invalid_auth_always_denies(), Nil{}, False{})
def real_to_rattle_invalid_auth_always_denies(given):
  to_rattle_invalid_auth_always_denies(real_ops(), op => gflag => eflag => sentinel => given(op, gflag, eflag, sentinel))

# --- env_garbage_fails_closed_provider ---
def rt_env_garbage_fails_closed_provider() -> RtLaw:
  RtLaw{"env_garbage_fails_closed_provider", None{}, LFor{["op"], "ProviderOp", LFor{["auth"], "AuthSetting", LFor{["gflag"], "TriFlag", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Nm{"is_gate_allow"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"auth"}}, Nm{"gflag"}}, Nm{"EnvGarbage"}}, Nm{"sentinel"}}}}, Nm{"false"}}}}}}}}

law text_rt_env_garbage_fails_closed_provider:
  {show_rt(rt_env_garbage_fails_closed_provider()) == law_text(laws_in(laws_rt()), "env_garbage_fails_closed_provider") : String}
def text_rt_env_garbage_fails_closed_provider():
  {==}

law reads_rt_env_garbage_fails_closed_provider:
  {is_rt_law(rt_env_garbage_fails_closed_provider()) == True{} : Bool}
def reads_rt_env_garbage_fails_closed_provider():
  {==}

def bend_env_garbage_fails_closed_provider() -> BendLaw:
  BendLaw{"env_garbage_fails_closed_provider", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "auth", "K.AuthSetting", BLawForVal{BQ1{}, "gflag", "K.TriFlag", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"is_gate_allow", [], BTOne{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BVar{"auth"}, BTMore{Sp{1n}, BVar{"gflag"}, BTMore{Sp{1n}, BCon{"K.EnvGarbage", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_env_garbage_fails_closed_provider:
  {show_bend(bend_env_garbage_fails_closed_provider()) == "law env_garbage_fails_closed_provider:\n  for op: K.ProviderOp\n  for auth: K.AuthSetting\n  for gflag: K.TriFlag\n  for sentinel: Bool\n  {is_gate_allow(K.decide_provider_gate(op, auth, gflag, K.EnvGarbage{}, sentinel)) == False{} : Bool}" : String}
def text_bend_env_garbage_fails_closed_provider():
  {==}

law reads_bend_env_garbage_fails_closed_provider:
  {is_bend_law(bend_env_garbage_fails_closed_provider()) == True{} : Bool}
def reads_bend_env_garbage_fails_closed_provider():
  {==}

law from_rattle_env_garbage_fails_closed_provider:
  for +ops: Ops
  for proved: says_rt(ops, rt_env_garbage_fails_closed_provider(), Nil{}, True{})
  says_bend(ops, bend_env_garbage_fails_closed_provider(), False{})
def from_rattle_env_garbage_fails_closed_provider(ops, proved):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_env_garbage_fails_closed_provider:
  for +ops: Ops
  for given: says_bend(ops, bend_env_garbage_fails_closed_provider(), True{})
  says_rt(ops, rt_env_garbage_fails_closed_provider(), Nil{}, False{})
def to_rattle_env_garbage_fails_closed_provider(ops, given):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_env_garbage_fails_closed_provider:
  for proved: says_rt(real_ops(), rt_env_garbage_fails_closed_provider(), Nil{}, True{})
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for gflag: K.TriFlag
  for sentinel: Bool
  {L.is_gate_allow(K.decide_provider_gate(op, auth, gflag, K.EnvGarbage{}, sentinel)) == False{} : Bool}
def real_from_rattle_env_garbage_fails_closed_provider(proved, op, auth, gflag, sentinel):
  from_rattle_env_garbage_fails_closed_provider(real_ops(), proved, op, auth, gflag, sentinel)

law real_to_rattle_env_garbage_fails_closed_provider:
  for given: @op: K.ProviderOp -> @auth: K.AuthSetting -> @gflag: K.TriFlag -> @sentinel: Bool -> {L.is_gate_allow(K.decide_provider_gate(op, auth, gflag, K.EnvGarbage{}, sentinel)) == False{} : Bool}
  says_rt(real_ops(), rt_env_garbage_fails_closed_provider(), Nil{}, False{})
def real_to_rattle_env_garbage_fails_closed_provider(given):
  to_rattle_env_garbage_fails_closed_provider(real_ops(), op => auth => gflag => sentinel => given(op, auth, gflag, sentinel))

# --- env_garbage_fails_closed_sub ---
def rt_env_garbage_fails_closed_sub() -> RtLaw:
  RtLaw{"env_garbage_fails_closed_sub", None{}, LFor{["pflag"], "TriFlag", LFor{["penv"], "EnvBoolParse", LFor{["pauth"], "AuthSetting", LFor{["sentinel"], "Bool", LFor{["sflag"], "TriFlag", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_subscription_enabled"}, Nm{"pflag"}}, Nm{"penv"}}, Nm{"pauth"}}, Nm{"sentinel"}}, Nm{"sflag"}}, Nm{"EnvGarbage"}}, Nm{"false"}}}}}}}}}

law text_rt_env_garbage_fails_closed_sub:
  {show_rt(rt_env_garbage_fails_closed_sub()) == law_text(laws_in(laws_rt()), "env_garbage_fails_closed_sub") : String}
def text_rt_env_garbage_fails_closed_sub():
  {==}

law reads_rt_env_garbage_fails_closed_sub:
  {is_rt_law(rt_env_garbage_fails_closed_sub()) == True{} : Bool}
def reads_rt_env_garbage_fails_closed_sub():
  {==}

def bend_env_garbage_fails_closed_sub() -> BendLaw:
  BendLaw{"env_garbage_fails_closed_sub", BLawForVal{BQ1{}, "pflag", "K.TriFlag", BLawForVal{BQ1{}, "penv", "K.EnvBoolParse", BLawForVal{BQ1{}, "pauth", "K.AuthSetting", BLawForVal{BQ1{}, "sentinel", "Bool", BLawForVal{BQ1{}, "sflag", "K.TriFlag", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_subscription_enabled", [], BTMore{Em{}, BVar{"pflag"}, BTMore{Sp{1n}, BVar{"penv"}, BTMore{Sp{1n}, BVar{"pauth"}, BTMore{Sp{1n}, BVar{"sentinel"}, BTMore{Sp{1n}, BVar{"sflag"}, BTOne{Sp{1n}, BCon{"K.EnvGarbage", BTNil{}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}

law text_bend_env_garbage_fails_closed_sub:
  {show_bend(bend_env_garbage_fails_closed_sub()) == "law env_garbage_fails_closed_sub:\n  for pflag: K.TriFlag\n  for penv: K.EnvBoolParse\n  for pauth: K.AuthSetting\n  for sentinel: Bool\n  for sflag: K.TriFlag\n  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, sflag, K.EnvGarbage{}) == False{} : Bool}" : String}
def text_bend_env_garbage_fails_closed_sub():
  {==}

law reads_bend_env_garbage_fails_closed_sub:
  {is_bend_law(bend_env_garbage_fails_closed_sub()) == True{} : Bool}
def reads_bend_env_garbage_fails_closed_sub():
  {==}

law from_rattle_env_garbage_fails_closed_sub:
  for +ops: Ops
  for proved: says_rt(ops, rt_env_garbage_fails_closed_sub(), Nil{}, True{})
  says_bend(ops, bend_env_garbage_fails_closed_sub(), False{})
def from_rattle_env_garbage_fails_closed_sub(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_env_garbage_fails_closed_sub:
  for +ops: Ops
  for given: says_bend(ops, bend_env_garbage_fails_closed_sub(), True{})
  says_rt(ops, rt_env_garbage_fails_closed_sub(), Nil{}, False{})
def to_rattle_env_garbage_fails_closed_sub(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_env_garbage_fails_closed_sub:
  for proved: says_rt(real_ops(), rt_env_garbage_fails_closed_sub(), Nil{}, True{})
  for pflag: K.TriFlag
  for penv: K.EnvBoolParse
  for pauth: K.AuthSetting
  for sentinel: Bool
  for sflag: K.TriFlag
  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, sflag, K.EnvGarbage{}) == False{} : Bool}
def real_from_rattle_env_garbage_fails_closed_sub(proved, pflag, penv, pauth, sentinel, sflag):
  from_rattle_env_garbage_fails_closed_sub(real_ops(), proved, pflag, penv, pauth, sentinel, sflag)

law real_to_rattle_env_garbage_fails_closed_sub:
  for given: @pflag: K.TriFlag -> @penv: K.EnvBoolParse -> @pauth: K.AuthSetting -> @sentinel: Bool -> @sflag: K.TriFlag -> {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, sflag, K.EnvGarbage{}) == False{} : Bool}
  says_rt(real_ops(), rt_env_garbage_fails_closed_sub(), Nil{}, False{})
def real_to_rattle_env_garbage_fails_closed_sub(given):
  to_rattle_env_garbage_fails_closed_sub(real_ops(), pflag => penv => pauth => sentinel => sflag => given(pflag, penv, pauth, sentinel, sflag))

# --- explicit_disable_dominates_sentinel ---
def rt_explicit_disable_dominates_sentinel() -> RtLaw:
  RtLaw{"explicit_disable_dominates_sentinel", None{}, LFor{["op"], "ProviderOp", LFor{["auth"], "AuthSetting", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Nm{"is_gate_allow"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"auth"}}, Nm{"FlagOff"}}, Nm{"EnvAbsent"}}, Nm{"sentinel"}}}}, Nm{"false"}}}}}}}

law text_rt_explicit_disable_dominates_sentinel:
  {show_rt(rt_explicit_disable_dominates_sentinel()) == law_text(laws_in(laws_rt()), "explicit_disable_dominates_sentinel") : String}
def text_rt_explicit_disable_dominates_sentinel():
  {==}

law reads_rt_explicit_disable_dominates_sentinel:
  {is_rt_law(rt_explicit_disable_dominates_sentinel()) == True{} : Bool}
def reads_rt_explicit_disable_dominates_sentinel():
  {==}

def bend_explicit_disable_dominates_sentinel() -> BendLaw:
  BendLaw{"explicit_disable_dominates_sentinel", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "auth", "K.AuthSetting", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"is_gate_allow", [], BTOne{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BVar{"auth"}, BTMore{Sp{1n}, BCon{"K.FlagOff", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_explicit_disable_dominates_sentinel:
  {show_bend(bend_explicit_disable_dominates_sentinel()) == "law explicit_disable_dominates_sentinel:\n  for op: K.ProviderOp\n  for auth: K.AuthSetting\n  for sentinel: Bool\n  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOff{}, K.EnvAbsent{}, sentinel)) == False{} : Bool}" : String}
def text_bend_explicit_disable_dominates_sentinel():
  {==}

law reads_bend_explicit_disable_dominates_sentinel:
  {is_bend_law(bend_explicit_disable_dominates_sentinel()) == True{} : Bool}
def reads_bend_explicit_disable_dominates_sentinel():
  {==}

law from_rattle_explicit_disable_dominates_sentinel:
  for +ops: Ops
  for proved: says_rt(ops, rt_explicit_disable_dominates_sentinel(), Nil{}, True{})
  says_bend(ops, bend_explicit_disable_dominates_sentinel(), False{})
def from_rattle_explicit_disable_dominates_sentinel(ops, proved):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_explicit_disable_dominates_sentinel:
  for +ops: Ops
  for given: says_bend(ops, bend_explicit_disable_dominates_sentinel(), True{})
  says_rt(ops, rt_explicit_disable_dominates_sentinel(), Nil{}, False{})
def to_rattle_explicit_disable_dominates_sentinel(ops, given):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_explicit_disable_dominates_sentinel:
  for proved: says_rt(real_ops(), rt_explicit_disable_dominates_sentinel(), Nil{}, True{})
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for sentinel: Bool
  {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOff{}, K.EnvAbsent{}, sentinel)) == False{} : Bool}
def real_from_rattle_explicit_disable_dominates_sentinel(proved, op, auth, sentinel):
  from_rattle_explicit_disable_dominates_sentinel(real_ops(), proved, op, auth, sentinel)

law real_to_rattle_explicit_disable_dominates_sentinel:
  for given: @op: K.ProviderOp -> @auth: K.AuthSetting -> @sentinel: Bool -> {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOff{}, K.EnvAbsent{}, sentinel)) == False{} : Bool}
  says_rt(real_ops(), rt_explicit_disable_dominates_sentinel(), Nil{}, False{})
def real_to_rattle_explicit_disable_dominates_sentinel(given):
  to_rattle_explicit_disable_dominates_sentinel(real_ops(), op => auth => sentinel => given(op, auth, sentinel))

# --- env_false_dominates_global_on ---
def rt_env_false_dominates_global_on() -> RtLaw:
  RtLaw{"env_false_dominates_global_on", None{}, LFor{["op"], "ProviderOp", LFor{["auth"], "AuthSetting", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Nm{"is_gate_allow"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"auth"}}, Nm{"FlagOn"}}, Nm{"EnvFalse"}}, Nm{"sentinel"}}}}, Nm{"false"}}}}}}}

law text_rt_env_false_dominates_global_on:
  {show_rt(rt_env_false_dominates_global_on()) == law_text(laws_in(laws_rt()), "env_false_dominates_global_on") : String}
def text_rt_env_false_dominates_global_on():
  {==}

law reads_rt_env_false_dominates_global_on:
  {is_rt_law(rt_env_false_dominates_global_on()) == True{} : Bool}
def reads_rt_env_false_dominates_global_on():
  {==}

def bend_env_false_dominates_global_on() -> BendLaw:
  BendLaw{"env_false_dominates_global_on", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "auth", "K.AuthSetting", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"is_gate_allow", [], BTOne{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BVar{"auth"}, BTMore{Sp{1n}, BCon{"K.FlagOn", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvFalse", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_env_false_dominates_global_on:
  {show_bend(bend_env_false_dominates_global_on()) == "law env_false_dominates_global_on:\n  for op: K.ProviderOp\n  for auth: K.AuthSetting\n  for sentinel: Bool\n  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOn{}, K.EnvFalse{}, sentinel)) == False{} : Bool}" : String}
def text_bend_env_false_dominates_global_on():
  {==}

law reads_bend_env_false_dominates_global_on:
  {is_bend_law(bend_env_false_dominates_global_on()) == True{} : Bool}
def reads_bend_env_false_dominates_global_on():
  {==}

law from_rattle_env_false_dominates_global_on:
  for +ops: Ops
  for proved: says_rt(ops, rt_env_false_dominates_global_on(), Nil{}, True{})
  says_bend(ops, bend_env_false_dominates_global_on(), False{})
def from_rattle_env_false_dominates_global_on(ops, proved):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_env_false_dominates_global_on:
  for +ops: Ops
  for given: says_bend(ops, bend_env_false_dominates_global_on(), True{})
  says_rt(ops, rt_env_false_dominates_global_on(), Nil{}, False{})
def to_rattle_env_false_dominates_global_on(ops, given):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_env_false_dominates_global_on:
  for proved: says_rt(real_ops(), rt_env_false_dominates_global_on(), Nil{}, True{})
  for op: K.ProviderOp
  for auth: K.AuthSetting
  for sentinel: Bool
  {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOn{}, K.EnvFalse{}, sentinel)) == False{} : Bool}
def real_from_rattle_env_false_dominates_global_on(proved, op, auth, sentinel):
  from_rattle_env_false_dominates_global_on(real_ops(), proved, op, auth, sentinel)

law real_to_rattle_env_false_dominates_global_on:
  for given: @op: K.ProviderOp -> @auth: K.AuthSetting -> @sentinel: Bool -> {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagOn{}, K.EnvFalse{}, sentinel)) == False{} : Bool}
  says_rt(real_ops(), rt_env_false_dominates_global_on(), Nil{}, False{})
def real_to_rattle_env_false_dominates_global_on(given):
  to_rattle_env_false_dominates_global_on(real_ops(), op => auth => sentinel => given(op, auth, sentinel))

# --- default_off_without_sentinel ---
def rt_default_off_without_sentinel() -> RtLaw:
  RtLaw{"default_off_without_sentinel", None{}, LFor{["op"], "ProviderOp", LFor{["auth"], "AuthSetting", LClaim{CEq{Ap{Nm{"is_gate_allow"}, Pa{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Nm{"auth"}}, Nm{"FlagUnset"}}, Nm{"EnvAbsent"}}, Nm{"false"}}}}, Nm{"false"}}}}}}

law text_rt_default_off_without_sentinel:
  {show_rt(rt_default_off_without_sentinel()) == law_text(laws_in(laws_rt()), "default_off_without_sentinel") : String}
def text_rt_default_off_without_sentinel():
  {==}

law reads_rt_default_off_without_sentinel:
  {is_rt_law(rt_default_off_without_sentinel()) == True{} : Bool}
def reads_rt_default_off_without_sentinel():
  {==}

def bend_default_off_without_sentinel() -> BendLaw:
  BendLaw{"default_off_without_sentinel", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "auth", "K.AuthSetting", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"is_gate_allow", [], BTOne{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BVar{"auth"}, BTMore{Sp{1n}, BCon{"K.FlagUnset", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}

law text_bend_default_off_without_sentinel:
  {show_bend(bend_default_off_without_sentinel()) == "law default_off_without_sentinel:\n  for op: K.ProviderOp\n  for auth: K.AuthSetting\n  {is_gate_allow(K.decide_provider_gate(op, auth, K.FlagUnset{}, K.EnvAbsent{}, False{})) == False{} : Bool}" : String}
def text_bend_default_off_without_sentinel():
  {==}

law reads_bend_default_off_without_sentinel:
  {is_bend_law(bend_default_off_without_sentinel()) == True{} : Bool}
def reads_bend_default_off_without_sentinel():
  {==}

law from_rattle_default_off_without_sentinel:
  for +ops: Ops
  for proved: says_rt(ops, rt_default_off_without_sentinel(), Nil{}, True{})
  says_bend(ops, bend_default_off_without_sentinel(), False{})
def from_rattle_default_off_without_sentinel(ops, proved):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_default_off_without_sentinel:
  for +ops: Ops
  for given: says_bend(ops, bend_default_off_without_sentinel(), True{})
  says_rt(ops, rt_default_off_without_sentinel(), Nil{}, False{})
def to_rattle_default_off_without_sentinel(ops, given):
  match ops:
    case Ops{_, g1, g2}:
      match g1 g2:
        case OpsG1{_, _, _, _, _, _, _, _} OpsG2{_, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_default_off_without_sentinel:
  for proved: says_rt(real_ops(), rt_default_off_without_sentinel(), Nil{}, True{})
  for op: K.ProviderOp
  for auth: K.AuthSetting
  {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagUnset{}, K.EnvAbsent{}, False{})) == False{} : Bool}
def real_from_rattle_default_off_without_sentinel(proved, op, auth):
  from_rattle_default_off_without_sentinel(real_ops(), proved, op, auth)

law real_to_rattle_default_off_without_sentinel:
  for given: @op: K.ProviderOp -> @auth: K.AuthSetting -> {L.is_gate_allow(K.decide_provider_gate(op, auth, K.FlagUnset{}, K.EnvAbsent{}, False{})) == False{} : Bool}
  says_rt(real_ops(), rt_default_off_without_sentinel(), Nil{}, False{})
def real_to_rattle_default_off_without_sentinel(given):
  to_rattle_default_off_without_sentinel(real_ops(), op => auth => given(op, auth))

# --- subscription_non_interference ---
def rt_subscription_non_interference() -> RtLaw:
  RtLaw{"subscription_non_interference", None{}, LFor{["pflag1", "pflag2"], "TriFlag", LFor{["penv1", "penv2"], "EnvBoolParse", LFor{["pauth1", "pauth2"], "AuthSetting", LFor{["s1", "s2"], "Bool", LFor{["sflag"], "TriFlag", LFor{["senv"], "EnvBoolParse", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_subscription_enabled"}, Nm{"pflag1"}}, Nm{"penv1"}}, Nm{"pauth1"}}, Nm{"s1"}}, Nm{"sflag"}}, Nm{"senv"}}, Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_subscription_enabled"}, Nm{"pflag2"}}, Nm{"penv2"}}, Nm{"pauth2"}}, Nm{"s2"}}, Nm{"sflag"}}, Nm{"senv"}}}}}}}}}}}

law text_rt_subscription_non_interference:
  {show_rt(rt_subscription_non_interference()) == law_text(laws_in(laws_rt()), "subscription_non_interference") : String}
def text_rt_subscription_non_interference():
  {==}

law reads_rt_subscription_non_interference:
  {is_rt_law(rt_subscription_non_interference()) == True{} : Bool}
def reads_rt_subscription_non_interference():
  {==}

def bend_subscription_non_interference() -> BendLaw:
  BendLaw{"subscription_non_interference", BLawForVal{BQ1{}, "pflag1", "K.TriFlag", BLawForVal{BQ1{}, "pflag2", "K.TriFlag", BLawForVal{BQ1{}, "penv1", "K.EnvBoolParse", BLawForVal{BQ1{}, "penv2", "K.EnvBoolParse", BLawForVal{BQ1{}, "pauth1", "K.AuthSetting", BLawForVal{BQ1{}, "pauth2", "K.AuthSetting", BLawForVal{BQ1{}, "s1", "Bool", BLawForVal{BQ1{}, "s2", "Bool", BLawForVal{BQ1{}, "sflag", "K.TriFlag", BLawForVal{BQ1{}, "senv", "K.EnvBoolParse", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_subscription_enabled", [], BTMore{Em{}, BVar{"pflag1"}, BTMore{Sp{1n}, BVar{"penv1"}, BTMore{Sp{1n}, BVar{"pauth1"}, BTMore{Sp{1n}, BVar{"s1"}, BTMore{Sp{1n}, BVar{"sflag"}, BTOne{Sp{1n}, BVar{"senv"}}}}}}}}, Sp{1n}, Sp{1n}, BCall{"K.decide_subscription_enabled", [], BTMore{Em{}, BVar{"pflag2"}, BTMore{Sp{1n}, BVar{"penv2"}, BTMore{Sp{1n}, BVar{"pauth2"}, BTMore{Sp{1n}, BVar{"s2"}, BTMore{Sp{1n}, BVar{"sflag"}, BTOne{Sp{1n}, BVar{"senv"}}}}}}}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}}}}}}}

law text_bend_subscription_non_interference:
  {show_bend(bend_subscription_non_interference()) == "law subscription_non_interference:\n  for pflag1: K.TriFlag\n  for pflag2: K.TriFlag\n  for penv1: K.EnvBoolParse\n  for penv2: K.EnvBoolParse\n  for pauth1: K.AuthSetting\n  for pauth2: K.AuthSetting\n  for s1: Bool\n  for s2: Bool\n  for sflag: K.TriFlag\n  for senv: K.EnvBoolParse\n  {K.decide_subscription_enabled(pflag1, penv1, pauth1, s1, sflag, senv) == K.decide_subscription_enabled(pflag2, penv2, pauth2, s2, sflag, senv) : Bool}" : String}
def text_bend_subscription_non_interference():
  {==}

law reads_bend_subscription_non_interference:
  {is_bend_law(bend_subscription_non_interference()) == True{} : Bool}
def reads_bend_subscription_non_interference():
  {==}

law from_rattle_subscription_non_interference:
  for +ops: Ops
  for proved: says_rt(ops, rt_subscription_non_interference(), Nil{}, True{})
  says_bend(ops, bend_subscription_non_interference(), False{})
def from_rattle_subscription_non_interference(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law to_rattle_subscription_non_interference:
  for +ops: Ops
  for given: says_bend(ops, bend_subscription_non_interference(), True{})
  says_rt(ops, rt_subscription_non_interference(), Nil{}, False{})
def to_rattle_subscription_non_interference(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9)

law real_from_rattle_subscription_non_interference:
  for proved: says_rt(real_ops(), rt_subscription_non_interference(), Nil{}, True{})
  for pflag1: K.TriFlag
  for pflag2: K.TriFlag
  for penv1: K.EnvBoolParse
  for penv2: K.EnvBoolParse
  for pauth1: K.AuthSetting
  for pauth2: K.AuthSetting
  for s1: Bool
  for s2: Bool
  for sflag: K.TriFlag
  for senv: K.EnvBoolParse
  {K.decide_subscription_enabled(pflag1, penv1, pauth1, s1, sflag, senv) == K.decide_subscription_enabled(pflag2, penv2, pauth2, s2, sflag, senv) : Bool}
def real_from_rattle_subscription_non_interference(proved, pflag1, pflag2, penv1, penv2, pauth1, pauth2, s1, s2, sflag, senv):
  from_rattle_subscription_non_interference(real_ops(), proved, pflag1, pflag2, penv1, penv2, pauth1, pauth2, s1, s2, sflag, senv)

law real_to_rattle_subscription_non_interference:
  for given: @pflag1: K.TriFlag -> @pflag2: K.TriFlag -> @penv1: K.EnvBoolParse -> @penv2: K.EnvBoolParse -> @pauth1: K.AuthSetting -> @pauth2: K.AuthSetting -> @s1: Bool -> @s2: Bool -> @sflag: K.TriFlag -> @senv: K.EnvBoolParse -> {K.decide_subscription_enabled(pflag1, penv1, pauth1, s1, sflag, senv) == K.decide_subscription_enabled(pflag2, penv2, pauth2, s2, sflag, senv) : Bool}
  says_rt(real_ops(), rt_subscription_non_interference(), Nil{}, False{})
def real_to_rattle_subscription_non_interference(given):
  to_rattle_subscription_non_interference(real_ops(), pflag1 => pflag2 => penv1 => penv2 => pauth1 => pauth2 => s1 => s2 => sflag => senv => given(pflag1, pflag2, penv1, penv2, pauth1, pauth2, s1, s2, sflag, senv))

# --- sub_default_off ---
def rt_sub_default_off() -> RtLaw:
  RtLaw{"sub_default_off", None{}, LFor{["pflag"], "TriFlag", LFor{["penv"], "EnvBoolParse", LFor{["pauth"], "AuthSetting", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_subscription_enabled"}, Nm{"pflag"}}, Nm{"penv"}}, Nm{"pauth"}}, Nm{"sentinel"}}, Nm{"FlagUnset"}}, Nm{"EnvAbsent"}}, Nm{"false"}}}}}}}}

law text_rt_sub_default_off:
  {show_rt(rt_sub_default_off()) == law_text(laws_in(laws_rt()), "sub_default_off") : String}
def text_rt_sub_default_off():
  {==}

law reads_rt_sub_default_off:
  {is_rt_law(rt_sub_default_off()) == True{} : Bool}
def reads_rt_sub_default_off():
  {==}

def bend_sub_default_off() -> BendLaw:
  BendLaw{"sub_default_off", BLawForVal{BQ1{}, "pflag", "K.TriFlag", BLawForVal{BQ1{}, "penv", "K.EnvBoolParse", BLawForVal{BQ1{}, "pauth", "K.AuthSetting", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_subscription_enabled", [], BTMore{Em{}, BVar{"pflag"}, BTMore{Sp{1n}, BVar{"penv"}, BTMore{Sp{1n}, BVar{"pauth"}, BTMore{Sp{1n}, BVar{"sentinel"}, BTMore{Sp{1n}, BCon{"K.FlagUnset", BTNil{}}, BTOne{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}}

law text_bend_sub_default_off:
  {show_bend(bend_sub_default_off()) == "law sub_default_off:\n  for pflag: K.TriFlag\n  for penv: K.EnvBoolParse\n  for pauth: K.AuthSetting\n  for sentinel: Bool\n  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, K.FlagUnset{}, K.EnvAbsent{}) == False{} : Bool}" : String}
def text_bend_sub_default_off():
  {==}

law reads_bend_sub_default_off:
  {is_bend_law(bend_sub_default_off()) == True{} : Bool}
def reads_bend_sub_default_off():
  {==}

law from_rattle_sub_default_off:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_default_off(), Nil{}, True{})
  says_bend(ops, bend_sub_default_off(), False{})
def from_rattle_sub_default_off(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_sub_default_off:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_default_off(), True{})
  says_rt(ops, rt_sub_default_off(), Nil{}, False{})
def to_rattle_sub_default_off(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_sub_default_off:
  for proved: says_rt(real_ops(), rt_sub_default_off(), Nil{}, True{})
  for pflag: K.TriFlag
  for penv: K.EnvBoolParse
  for pauth: K.AuthSetting
  for sentinel: Bool
  {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, K.FlagUnset{}, K.EnvAbsent{}) == False{} : Bool}
def real_from_rattle_sub_default_off(proved, pflag, penv, pauth, sentinel):
  from_rattle_sub_default_off(real_ops(), proved, pflag, penv, pauth, sentinel)

law real_to_rattle_sub_default_off:
  for given: @pflag: K.TriFlag -> @penv: K.EnvBoolParse -> @pauth: K.AuthSetting -> @sentinel: Bool -> {K.decide_subscription_enabled(pflag, penv, pauth, sentinel, K.FlagUnset{}, K.EnvAbsent{}) == False{} : Bool}
  says_rt(real_ops(), rt_sub_default_off(), Nil{}, False{})
def real_to_rattle_sub_default_off(given):
  to_rattle_sub_default_off(real_ops(), pflag => penv => pauth => sentinel => given(pflag, penv, pauth, sentinel))

# --- cache_forced_runs_probe ---
def rt_cache_forced_runs_probe() -> RtLaw:
  RtLaw{"cache_forced_runs_probe", None{}, LFor{["ok", "meta"], "Bool", LFor{["now", "checked", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Nm{"true"}}, Nm{"ok"}}, Nm{"meta"}}, Nm{"now"}}, Nm{"checked"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_cache_forced_runs_probe:
  {show_rt(rt_cache_forced_runs_probe()) == law_text(laws_in(laws_rt()), "cache_forced_runs_probe") : String}
def text_rt_cache_forced_runs_probe():
  {==}

law reads_rt_cache_forced_runs_probe:
  {is_rt_law(rt_cache_forced_runs_probe()) == True{} : Bool}
def reads_rt_cache_forced_runs_probe():
  {==}

def bend_cache_forced_runs_probe() -> BendLaw:
  BendLaw{"cache_forced_runs_probe", BLawForVal{BQ1{}, "ok", "Bool", BLawForVal{BQ1{}, "meta", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "checked", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_cache_action", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"ok"}, BTMore{Sp{1n}, BVar{"meta"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"checked"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}

law text_bend_cache_forced_runs_probe:
  {show_bend(bend_cache_forced_runs_probe()) == "law cache_forced_runs_probe:\n  for ok: Bool\n  for meta: Bool\n  for now: Nat\n  for checked: Nat\n  for ttl: Nat\n  {K.decide_cache_action(True{}, ok, meta, now, checked, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_cache_forced_runs_probe():
  {==}

law reads_bend_cache_forced_runs_probe:
  {is_bend_law(bend_cache_forced_runs_probe()) == True{} : Bool}
def reads_bend_cache_forced_runs_probe():
  {==}

law from_rattle_cache_forced_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_cache_forced_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_cache_forced_runs_probe(), False{})
def from_rattle_cache_forced_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_cache_forced_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_cache_forced_runs_probe(), True{})
  says_rt(ops, rt_cache_forced_runs_probe(), Nil{}, False{})
def to_rattle_cache_forced_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_cache_forced_runs_probe:
  for proved: says_rt(real_ops(), rt_cache_forced_runs_probe(), Nil{}, True{})
  for ok: Bool
  for meta: Bool
  for now: Nat
  for checked: Nat
  for ttl: Nat
  {K.decide_cache_action(True{}, ok, meta, now, checked, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_cache_forced_runs_probe(proved, ok, meta, now, checked, ttl):
  from_rattle_cache_forced_runs_probe(real_ops(), proved, ok, meta, now, checked, ttl)

law real_to_rattle_cache_forced_runs_probe:
  for given: @ok: Bool -> @meta: Bool -> @now: Nat -> @checked: Nat -> @ttl: Nat -> {K.decide_cache_action(True{}, ok, meta, now, checked, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_cache_forced_runs_probe(), Nil{}, False{})
def real_to_rattle_cache_forced_runs_probe(given):
  to_rattle_cache_forced_runs_probe(real_ops(), ok => meta => now => checked => ttl => given(ok, meta, now, checked, ttl))

# --- cache_meta_mismatch_runs_probe ---
def rt_cache_meta_mismatch_runs_probe() -> RtLaw:
  RtLaw{"cache_meta_mismatch_runs_probe", None{}, LFor{["forced", "ok"], "Bool", LFor{["now", "checked", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Nm{"forced"}}, Nm{"ok"}}, Nm{"false"}}, Nm{"now"}}, Nm{"checked"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_cache_meta_mismatch_runs_probe:
  {show_rt(rt_cache_meta_mismatch_runs_probe()) == law_text(laws_in(laws_rt()), "cache_meta_mismatch_runs_probe") : String}
def text_rt_cache_meta_mismatch_runs_probe():
  {==}

law reads_rt_cache_meta_mismatch_runs_probe:
  {is_rt_law(rt_cache_meta_mismatch_runs_probe()) == True{} : Bool}
def reads_rt_cache_meta_mismatch_runs_probe():
  {==}

def bend_cache_meta_mismatch_runs_probe() -> BendLaw:
  BendLaw{"cache_meta_mismatch_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "ok", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "checked", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"ok"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"checked"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}

law text_bend_cache_meta_mismatch_runs_probe:
  {show_bend(bend_cache_meta_mismatch_runs_probe()) == "law cache_meta_mismatch_runs_probe:\n  for forced: Bool\n  for ok: Bool\n  for now: Nat\n  for checked: Nat\n  for ttl: Nat\n  {K.decide_cache_action(forced, ok, False{}, now, checked, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_cache_meta_mismatch_runs_probe():
  {==}

law reads_bend_cache_meta_mismatch_runs_probe:
  {is_bend_law(bend_cache_meta_mismatch_runs_probe()) == True{} : Bool}
def reads_bend_cache_meta_mismatch_runs_probe():
  {==}

law from_rattle_cache_meta_mismatch_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_cache_meta_mismatch_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_cache_meta_mismatch_runs_probe(), False{})
def from_rattle_cache_meta_mismatch_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_cache_meta_mismatch_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_cache_meta_mismatch_runs_probe(), True{})
  says_rt(ops, rt_cache_meta_mismatch_runs_probe(), Nil{}, False{})
def to_rattle_cache_meta_mismatch_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_cache_meta_mismatch_runs_probe:
  for proved: says_rt(real_ops(), rt_cache_meta_mismatch_runs_probe(), Nil{}, True{})
  for forced: Bool
  for ok: Bool
  for now: Nat
  for checked: Nat
  for ttl: Nat
  {K.decide_cache_action(forced, ok, False{}, now, checked, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_cache_meta_mismatch_runs_probe(proved, forced, ok, now, checked, ttl):
  from_rattle_cache_meta_mismatch_runs_probe(real_ops(), proved, forced, ok, now, checked, ttl)

law real_to_rattle_cache_meta_mismatch_runs_probe:
  for given: @forced: Bool -> @ok: Bool -> @now: Nat -> @checked: Nat -> @ttl: Nat -> {K.decide_cache_action(forced, ok, False{}, now, checked, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_cache_meta_mismatch_runs_probe(), Nil{}, False{})
def real_to_rattle_cache_meta_mismatch_runs_probe(given):
  to_rattle_cache_meta_mismatch_runs_probe(real_ops(), forced => ok => now => checked => ttl => given(forced, ok, now, checked, ttl))

# --- cache_clock_skew_runs_probe ---
def rt_cache_clock_skew_runs_probe() -> RtLaw:
  RtLaw{"cache_clock_skew_runs_probe", None{}, LFor{["forced", "ok", "meta"], "Bool", LFor{["now", "gap", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Nm{"forced"}}, Nm{"ok"}}, Nm{"meta"}}, Nm{"now"}}, Pa{Op{"+", Nm{"now"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_cache_clock_skew_runs_probe:
  {show_rt(rt_cache_clock_skew_runs_probe()) == law_text(laws_in(laws_rt()), "cache_clock_skew_runs_probe") : String}
def text_rt_cache_clock_skew_runs_probe():
  {==}

law reads_rt_cache_clock_skew_runs_probe:
  {is_rt_law(rt_cache_clock_skew_runs_probe()) == True{} : Bool}
def reads_rt_cache_clock_skew_runs_probe():
  {==}

def bend_cache_clock_skew_runs_probe() -> BendLaw:
  BendLaw{"cache_clock_skew_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "ok", "Bool", BLawForVal{BQ1{}, "meta", "Bool", BLawForVal{BQ2{}, "now", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"ok"}, BTMore{Sp{1n}, BVar{"meta"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"now"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}

law text_bend_cache_clock_skew_runs_probe:
  {show_bend(bend_cache_clock_skew_runs_probe()) == "law cache_clock_skew_runs_probe:\n  for forced: Bool\n  for ok: Bool\n  for meta: Bool\n  for +now: Nat\n  for gap: Nat\n  for ttl: Nat\n  {K.decide_cache_action(forced, ok, meta, now, Nat.add(now, Nat.add(1n, gap)), ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_cache_clock_skew_runs_probe():
  {==}

law reads_bend_cache_clock_skew_runs_probe:
  {is_bend_law(bend_cache_clock_skew_runs_probe()) == True{} : Bool}
def reads_bend_cache_clock_skew_runs_probe():
  {==}

law from_rattle_cache_clock_skew_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_cache_clock_skew_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_cache_clock_skew_runs_probe(), False{})
def from_rattle_cache_clock_skew_runs_probe(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_cache_clock_skew_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_cache_clock_skew_runs_probe(), True{})
  says_rt(ops, rt_cache_clock_skew_runs_probe(), Nil{}, False{})
def to_rattle_cache_clock_skew_runs_probe(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_cache_clock_skew_runs_probe:
  for proved: says_rt(real_ops(), rt_cache_clock_skew_runs_probe(), Nil{}, True{})
  for forced: Bool
  for ok: Bool
  for meta: Bool
  for +now: Nat
  for gap: Nat
  for ttl: Nat
  {K.decide_cache_action(forced, ok, meta, now, Nat.add(now, Nat.add(1n, gap)), ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_cache_clock_skew_runs_probe(proved, forced, ok, meta, now, gap, ttl):
  from_rattle_cache_clock_skew_runs_probe(real_ops(), proved, forced, ok, meta, now, gap, ttl)

law real_to_rattle_cache_clock_skew_runs_probe:
  for given: @forced: Bool -> @ok: Bool -> @meta: Bool -> @+now: Nat -> @gap: Nat -> @ttl: Nat -> {K.decide_cache_action(forced, ok, meta, now, Nat.add(now, Nat.add(1n, gap)), ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_cache_clock_skew_runs_probe(), Nil{}, False{})
def real_to_rattle_cache_clock_skew_runs_probe(given):
  to_rattle_cache_clock_skew_runs_probe(real_ops(), forced => ok => meta => now => gap => ttl => given(forced, ok, meta, now, gap, ttl))

# --- cache_expired_runs_probe ---
def rt_cache_expired_runs_probe() -> RtLaw:
  RtLaw{"cache_expired_runs_probe", None{}, LFor{["forced", "ok", "meta"], "Bool", LFor{["checked", "ttl", "extra"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_cache_action"}, Nm{"forced"}}, Nm{"ok"}}, Nm{"meta"}}, Pa{Op{"+", Nm{"checked"}, Pa{Op{"+", Nm{"ttl"}, Nm{"extra"}}}}}}, Nm{"checked"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_cache_expired_runs_probe:
  {show_rt(rt_cache_expired_runs_probe()) == law_text(laws_in(laws_rt()), "cache_expired_runs_probe") : String}
def text_rt_cache_expired_runs_probe():
  {==}

law reads_rt_cache_expired_runs_probe:
  {is_rt_law(rt_cache_expired_runs_probe()) == True{} : Bool}
def reads_rt_cache_expired_runs_probe():
  {==}

def bend_cache_expired_runs_probe() -> BendLaw:
  BendLaw{"cache_expired_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "ok", "Bool", BLawForVal{BQ1{}, "meta", "Bool", BLawForVal{BQ2{}, "checked", "Nat", BLawForVal{BQ2{}, "ttl", "Nat", BLawForVal{BQ2{}, "extra", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"ok"}, BTMore{Sp{1n}, BVar{"meta"}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"checked"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"ttl"}, BTOne{Sp{1n}, BVar{"extra"}}}}}}}, BTMore{Sp{1n}, BVar{"checked"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}

law text_bend_cache_expired_runs_probe:
  {show_bend(bend_cache_expired_runs_probe()) == "law cache_expired_runs_probe:\n  for forced: Bool\n  for ok: Bool\n  for meta: Bool\n  for +checked: Nat\n  for +ttl: Nat\n  for +extra: Nat\n  {K.decide_cache_action(forced, ok, meta, Nat.add(checked, Nat.add(ttl, extra)), checked, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_cache_expired_runs_probe():
  {==}

law reads_bend_cache_expired_runs_probe:
  {is_bend_law(bend_cache_expired_runs_probe()) == True{} : Bool}
def reads_bend_cache_expired_runs_probe():
  {==}

law from_rattle_cache_expired_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_cache_expired_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_cache_expired_runs_probe(), False{})
def from_rattle_cache_expired_runs_probe(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_cache_expired_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_cache_expired_runs_probe(), True{})
  says_rt(ops, rt_cache_expired_runs_probe(), Nil{}, False{})
def to_rattle_cache_expired_runs_probe(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_cache_expired_runs_probe:
  for proved: says_rt(real_ops(), rt_cache_expired_runs_probe(), Nil{}, True{})
  for forced: Bool
  for ok: Bool
  for meta: Bool
  for +checked: Nat
  for +ttl: Nat
  for +extra: Nat
  {K.decide_cache_action(forced, ok, meta, Nat.add(checked, Nat.add(ttl, extra)), checked, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_cache_expired_runs_probe(proved, forced, ok, meta, checked, ttl, extra):
  from_rattle_cache_expired_runs_probe(real_ops(), proved, forced, ok, meta, checked, ttl, extra)

law real_to_rattle_cache_expired_runs_probe:
  for given: @forced: Bool -> @ok: Bool -> @meta: Bool -> @+checked: Nat -> @+ttl: Nat -> @+extra: Nat -> {K.decide_cache_action(forced, ok, meta, Nat.add(checked, Nat.add(ttl, extra)), checked, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_cache_expired_runs_probe(), Nil{}, False{})
def real_to_rattle_cache_expired_runs_probe(given):
  to_rattle_cache_expired_runs_probe(real_ops(), forced => ok => meta => checked => ttl => extra => given(forced, ok, meta, checked, ttl, extra))

# --- explicit_exe_env_fails_closed ---
def rt_explicit_exe_env_fails_closed() -> RtLaw:
  RtLaw{"explicit_exe_env_fails_closed", None{}, LFor{["s"], "ExeSlot", LClaim{CEq{Ap{Ap{Nm{"decide_executable"}, Nm{"ExeNotExecutable"}}, Nm{"s"}}, Nm{"ExeFailClosed"}}}}}

law text_rt_explicit_exe_env_fails_closed:
  {show_rt(rt_explicit_exe_env_fails_closed()) == law_text(laws_in(laws_rt()), "explicit_exe_env_fails_closed") : String}
def text_rt_explicit_exe_env_fails_closed():
  {==}

law reads_rt_explicit_exe_env_fails_closed:
  {is_rt_law(rt_explicit_exe_env_fails_closed()) == True{} : Bool}
def reads_rt_explicit_exe_env_fails_closed():
  {==}

def bend_explicit_exe_env_fails_closed() -> BendLaw:
  BendLaw{"explicit_exe_env_fails_closed", BLawForVal{BQ1{}, "s", "K.ExeSlot", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_executable", [], BTMore{Em{}, BCon{"K.ExeNotExecutable", BTNil{}}, BTOne{Sp{1n}, BVar{"s"}}}}, Sp{1n}, Sp{1n}, BCon{"K.ExeFailClosed", BTNil{}}, Sp{1n}, Sp{1n}, "K.ExeDecision", Em{}}}}}

law text_bend_explicit_exe_env_fails_closed:
  {show_bend(bend_explicit_exe_env_fails_closed()) == "law explicit_exe_env_fails_closed:\n  for s: K.ExeSlot\n  {K.decide_executable(K.ExeNotExecutable{}, s) == K.ExeFailClosed{} : K.ExeDecision}" : String}
def text_bend_explicit_exe_env_fails_closed():
  {==}

law reads_bend_explicit_exe_env_fails_closed:
  {is_bend_law(bend_explicit_exe_env_fails_closed()) == True{} : Bool}
def reads_bend_explicit_exe_env_fails_closed():
  {==}

law from_rattle_explicit_exe_env_fails_closed:
  for +ops: Ops
  for proved: says_rt(ops, rt_explicit_exe_env_fails_closed(), Nil{}, True{})
  says_bend(ops, bend_explicit_exe_env_fails_closed(), False{})
def from_rattle_explicit_exe_env_fails_closed(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_explicit_exe_env_fails_closed:
  for +ops: Ops
  for given: says_bend(ops, bend_explicit_exe_env_fails_closed(), True{})
  says_rt(ops, rt_explicit_exe_env_fails_closed(), Nil{}, False{})
def to_rattle_explicit_exe_env_fails_closed(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_explicit_exe_env_fails_closed:
  for proved: says_rt(real_ops(), rt_explicit_exe_env_fails_closed(), Nil{}, True{})
  for s: K.ExeSlot
  {K.decide_executable(K.ExeNotExecutable{}, s) == K.ExeFailClosed{} : K.ExeDecision}
def real_from_rattle_explicit_exe_env_fails_closed(proved, s):
  from_rattle_explicit_exe_env_fails_closed(real_ops(), proved, s)

law real_to_rattle_explicit_exe_env_fails_closed:
  for given: @s: K.ExeSlot -> {K.decide_executable(K.ExeNotExecutable{}, s) == K.ExeFailClosed{} : K.ExeDecision}
  says_rt(real_ops(), rt_explicit_exe_env_fails_closed(), Nil{}, False{})
def real_to_rattle_explicit_exe_env_fails_closed(given):
  to_rattle_explicit_exe_env_fails_closed(real_ops(), s => given(s))

# --- explicit_exe_setting_fails_closed ---
def rt_explicit_exe_setting_fails_closed() -> RtLaw:
  RtLaw{"explicit_exe_setting_fails_closed", None{}, LClaim{CEq{Ap{Ap{Nm{"decide_executable"}, Nm{"ExeMissing"}}, Nm{"ExeNotExecutable"}}, Nm{"ExeFailClosed"}}}}

law text_rt_explicit_exe_setting_fails_closed:
  {show_rt(rt_explicit_exe_setting_fails_closed()) == law_text(laws_in(laws_rt()), "explicit_exe_setting_fails_closed") : String}
def text_rt_explicit_exe_setting_fails_closed():
  {==}

law reads_rt_explicit_exe_setting_fails_closed:
  {is_rt_law(rt_explicit_exe_setting_fails_closed()) == True{} : Bool}
def reads_rt_explicit_exe_setting_fails_closed():
  {==}

def bend_explicit_exe_setting_fails_closed() -> BendLaw:
  BendLaw{"explicit_exe_setting_fails_closed", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_executable", [], BTMore{Em{}, BCon{"K.ExeMissing", BTNil{}}, BTOne{Sp{1n}, BCon{"K.ExeNotExecutable", BTNil{}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ExeFailClosed", BTNil{}}, Sp{1n}, Sp{1n}, "K.ExeDecision", Em{}}}}

law text_bend_explicit_exe_setting_fails_closed:
  {show_bend(bend_explicit_exe_setting_fails_closed()) == "law explicit_exe_setting_fails_closed:\n  {K.decide_executable(K.ExeMissing{}, K.ExeNotExecutable{}) == K.ExeFailClosed{} : K.ExeDecision}" : String}
def text_bend_explicit_exe_setting_fails_closed():
  {==}

law reads_bend_explicit_exe_setting_fails_closed:
  {is_bend_law(bend_explicit_exe_setting_fails_closed()) == True{} : Bool}
def reads_bend_explicit_exe_setting_fails_closed():
  {==}

law from_rattle_explicit_exe_setting_fails_closed:
  for +ops: Ops
  for proved: says_rt(ops, rt_explicit_exe_setting_fails_closed(), Nil{}, True{})
  says_bend(ops, bend_explicit_exe_setting_fails_closed(), False{})
def from_rattle_explicit_exe_setting_fails_closed(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_explicit_exe_setting_fails_closed:
  for +ops: Ops
  for given: says_bend(ops, bend_explicit_exe_setting_fails_closed(), True{})
  says_rt(ops, rt_explicit_exe_setting_fails_closed(), Nil{}, False{})
def to_rattle_explicit_exe_setting_fails_closed(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_explicit_exe_setting_fails_closed:
  for proved: says_rt(real_ops(), rt_explicit_exe_setting_fails_closed(), Nil{}, True{})
  {K.decide_executable(K.ExeMissing{}, K.ExeNotExecutable{}) == K.ExeFailClosed{} : K.ExeDecision}
def real_from_rattle_explicit_exe_setting_fails_closed(proved):
  from_rattle_explicit_exe_setting_fails_closed(real_ops(), proved)

law real_to_rattle_explicit_exe_setting_fails_closed:
  for given: {K.decide_executable(K.ExeMissing{}, K.ExeNotExecutable{}) == K.ExeFailClosed{} : K.ExeDecision}
  says_rt(real_ops(), rt_explicit_exe_setting_fails_closed(), Nil{}, False{})
def real_to_rattle_explicit_exe_setting_fails_closed(given):
  to_rattle_explicit_exe_setting_fails_closed(real_ops(), given)

# --- oauth_personal_allowed_when_enabled ---
def rt_oauth_personal_allowed_when_enabled() -> RtLaw:
  RtLaw{"oauth_personal_allowed_when_enabled", None{}, LFor{["op"], "ProviderOp", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Pa{Ap{Nm{"AuthValid"}, Nm{"OauthPersonal"}}}}, Nm{"FlagOn"}}, Nm{"EnvAbsent"}}, Nm{"sentinel"}}, Ap{Nm{"GateAllow"}, Nm{"OauthPersonal"}}}}}}}

law text_rt_oauth_personal_allowed_when_enabled:
  {show_rt(rt_oauth_personal_allowed_when_enabled()) == law_text(laws_in(laws_rt()), "oauth_personal_allowed_when_enabled") : String}
def text_rt_oauth_personal_allowed_when_enabled():
  {==}

law reads_rt_oauth_personal_allowed_when_enabled:
  {is_rt_law(rt_oauth_personal_allowed_when_enabled()) == True{} : Bool}
def reads_rt_oauth_personal_allowed_when_enabled():
  {==}

def bend_oauth_personal_allowed_when_enabled() -> BendLaw:
  BendLaw{"oauth_personal_allowed_when_enabled", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BCon{"K.AuthValid", BTOne{Em{}, BCon{"K.OauthPersonal", BTNil{}}}}, BTMore{Sp{1n}, BCon{"K.FlagOn", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GateAllow", BTOne{Em{}, BCon{"K.OauthPersonal", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.GateVerdict", Em{}}}}}}

law text_bend_oauth_personal_allowed_when_enabled:
  {show_bend(bend_oauth_personal_allowed_when_enabled()) == "law oauth_personal_allowed_when_enabled:\n  for op: K.ProviderOp\n  for sentinel: Bool\n  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthPersonal{}} : K.GateVerdict}" : String}
def text_bend_oauth_personal_allowed_when_enabled():
  {==}

law reads_bend_oauth_personal_allowed_when_enabled:
  {is_bend_law(bend_oauth_personal_allowed_when_enabled()) == True{} : Bool}
def reads_bend_oauth_personal_allowed_when_enabled():
  {==}

law from_rattle_oauth_personal_allowed_when_enabled:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_personal_allowed_when_enabled(), Nil{}, True{})
  says_bend(ops, bend_oauth_personal_allowed_when_enabled(), False{})
def from_rattle_oauth_personal_allowed_when_enabled(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_oauth_personal_allowed_when_enabled:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_personal_allowed_when_enabled(), True{})
  says_rt(ops, rt_oauth_personal_allowed_when_enabled(), Nil{}, False{})
def to_rattle_oauth_personal_allowed_when_enabled(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_oauth_personal_allowed_when_enabled:
  for proved: says_rt(real_ops(), rt_oauth_personal_allowed_when_enabled(), Nil{}, True{})
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthPersonal{}} : K.GateVerdict}
def real_from_rattle_oauth_personal_allowed_when_enabled(proved, op, sentinel):
  from_rattle_oauth_personal_allowed_when_enabled(real_ops(), proved, op, sentinel)

law real_to_rattle_oauth_personal_allowed_when_enabled:
  for given: @op: K.ProviderOp -> @sentinel: Bool -> {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthPersonal{}} : K.GateVerdict}
  says_rt(real_ops(), rt_oauth_personal_allowed_when_enabled(), Nil{}, False{})
def real_to_rattle_oauth_personal_allowed_when_enabled(given):
  to_rattle_oauth_personal_allowed_when_enabled(real_ops(), op => sentinel => given(op, sentinel))

# --- oauth_business_allowed_when_enabled ---
def rt_oauth_business_allowed_when_enabled() -> RtLaw:
  RtLaw{"oauth_business_allowed_when_enabled", None{}, LFor{["op"], "ProviderOp", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Pa{Ap{Nm{"AuthValid"}, Nm{"OauthBusiness"}}}}, Nm{"FlagOn"}}, Nm{"EnvAbsent"}}, Nm{"sentinel"}}, Ap{Nm{"GateAllow"}, Nm{"OauthBusiness"}}}}}}}

law text_rt_oauth_business_allowed_when_enabled:
  {show_rt(rt_oauth_business_allowed_when_enabled()) == law_text(laws_in(laws_rt()), "oauth_business_allowed_when_enabled") : String}
def text_rt_oauth_business_allowed_when_enabled():
  {==}

law reads_rt_oauth_business_allowed_when_enabled:
  {is_rt_law(rt_oauth_business_allowed_when_enabled()) == True{} : Bool}
def reads_rt_oauth_business_allowed_when_enabled():
  {==}

def bend_oauth_business_allowed_when_enabled() -> BendLaw:
  BendLaw{"oauth_business_allowed_when_enabled", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BCon{"K.AuthValid", BTOne{Em{}, BCon{"K.OauthBusiness", BTNil{}}}}, BTMore{Sp{1n}, BCon{"K.FlagOn", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GateAllow", BTOne{Em{}, BCon{"K.OauthBusiness", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.GateVerdict", Em{}}}}}}

law text_bend_oauth_business_allowed_when_enabled:
  {show_bend(bend_oauth_business_allowed_when_enabled()) == "law oauth_business_allowed_when_enabled:\n  for op: K.ProviderOp\n  for sentinel: Bool\n  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthBusiness{}} : K.GateVerdict}" : String}
def text_bend_oauth_business_allowed_when_enabled():
  {==}

law reads_bend_oauth_business_allowed_when_enabled:
  {is_bend_law(bend_oauth_business_allowed_when_enabled()) == True{} : Bool}
def reads_bend_oauth_business_allowed_when_enabled():
  {==}

law from_rattle_oauth_business_allowed_when_enabled:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_business_allowed_when_enabled(), Nil{}, True{})
  says_bend(ops, bend_oauth_business_allowed_when_enabled(), False{})
def from_rattle_oauth_business_allowed_when_enabled(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_oauth_business_allowed_when_enabled:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_business_allowed_when_enabled(), True{})
  says_rt(ops, rt_oauth_business_allowed_when_enabled(), Nil{}, False{})
def to_rattle_oauth_business_allowed_when_enabled(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_oauth_business_allowed_when_enabled:
  for proved: says_rt(real_ops(), rt_oauth_business_allowed_when_enabled(), Nil{}, True{})
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthBusiness{}} : K.GateVerdict}
def real_from_rattle_oauth_business_allowed_when_enabled(proved, op, sentinel):
  from_rattle_oauth_business_allowed_when_enabled(real_ops(), proved, op, sentinel)

law real_to_rattle_oauth_business_allowed_when_enabled:
  for given: @op: K.ProviderOp -> @sentinel: Bool -> {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOn{}, K.EnvAbsent{}, sentinel) == K.GateAllow{K.OauthBusiness{}} : K.GateVerdict}
  says_rt(real_ops(), rt_oauth_business_allowed_when_enabled(), Nil{}, False{})
def real_to_rattle_oauth_business_allowed_when_enabled(given):
  to_rattle_oauth_business_allowed_when_enabled(real_ops(), op => sentinel => given(op, sentinel))

# --- oauth_personal_denied_when_disabled ---
def rt_oauth_personal_denied_when_disabled() -> RtLaw:
  RtLaw{"oauth_personal_denied_when_disabled", None{}, LFor{["op"], "ProviderOp", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Pa{Ap{Nm{"AuthValid"}, Nm{"OauthPersonal"}}}}, Nm{"FlagOff"}}, Nm{"EnvAbsent"}}, Nm{"sentinel"}}, Ap{Nm{"GateDeny"}, Nm{"DenyDisabled"}}}}}}}

law text_rt_oauth_personal_denied_when_disabled:
  {show_rt(rt_oauth_personal_denied_when_disabled()) == law_text(laws_in(laws_rt()), "oauth_personal_denied_when_disabled") : String}
def text_rt_oauth_personal_denied_when_disabled():
  {==}

law reads_rt_oauth_personal_denied_when_disabled:
  {is_rt_law(rt_oauth_personal_denied_when_disabled()) == True{} : Bool}
def reads_rt_oauth_personal_denied_when_disabled():
  {==}

def bend_oauth_personal_denied_when_disabled() -> BendLaw:
  BendLaw{"oauth_personal_denied_when_disabled", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BCon{"K.AuthValid", BTOne{Em{}, BCon{"K.OauthPersonal", BTNil{}}}}, BTMore{Sp{1n}, BCon{"K.FlagOff", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GateDeny", BTOne{Em{}, BCon{"K.DenyDisabled", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.GateVerdict", Em{}}}}}}

law text_bend_oauth_personal_denied_when_disabled:
  {show_bend(bend_oauth_personal_denied_when_disabled()) == "law oauth_personal_denied_when_disabled:\n  for op: K.ProviderOp\n  for sentinel: Bool\n  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}" : String}
def text_bend_oauth_personal_denied_when_disabled():
  {==}

law reads_bend_oauth_personal_denied_when_disabled:
  {is_bend_law(bend_oauth_personal_denied_when_disabled()) == True{} : Bool}
def reads_bend_oauth_personal_denied_when_disabled():
  {==}

law from_rattle_oauth_personal_denied_when_disabled:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_personal_denied_when_disabled(), Nil{}, True{})
  says_bend(ops, bend_oauth_personal_denied_when_disabled(), False{})
def from_rattle_oauth_personal_denied_when_disabled(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_oauth_personal_denied_when_disabled:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_personal_denied_when_disabled(), True{})
  says_rt(ops, rt_oauth_personal_denied_when_disabled(), Nil{}, False{})
def to_rattle_oauth_personal_denied_when_disabled(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_oauth_personal_denied_when_disabled:
  for proved: says_rt(real_ops(), rt_oauth_personal_denied_when_disabled(), Nil{}, True{})
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
def real_from_rattle_oauth_personal_denied_when_disabled(proved, op, sentinel):
  from_rattle_oauth_personal_denied_when_disabled(real_ops(), proved, op, sentinel)

law real_to_rattle_oauth_personal_denied_when_disabled:
  for given: @op: K.ProviderOp -> @sentinel: Bool -> {K.decide_provider_gate(op, K.AuthValid{K.OauthPersonal{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
  says_rt(real_ops(), rt_oauth_personal_denied_when_disabled(), Nil{}, False{})
def real_to_rattle_oauth_personal_denied_when_disabled(given):
  to_rattle_oauth_personal_denied_when_disabled(real_ops(), op => sentinel => given(op, sentinel))

# --- oauth_business_denied_when_disabled ---
def rt_oauth_business_denied_when_disabled() -> RtLaw:
  RtLaw{"oauth_business_denied_when_disabled", None{}, LFor{["op"], "ProviderOp", LFor{["sentinel"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"decide_provider_gate"}, Nm{"op"}}, Pa{Ap{Nm{"AuthValid"}, Nm{"OauthBusiness"}}}}, Nm{"FlagOff"}}, Nm{"EnvAbsent"}}, Nm{"sentinel"}}, Ap{Nm{"GateDeny"}, Nm{"DenyDisabled"}}}}}}}

law text_rt_oauth_business_denied_when_disabled:
  {show_rt(rt_oauth_business_denied_when_disabled()) == law_text(laws_in(laws_rt()), "oauth_business_denied_when_disabled") : String}
def text_rt_oauth_business_denied_when_disabled():
  {==}

law reads_rt_oauth_business_denied_when_disabled:
  {is_rt_law(rt_oauth_business_denied_when_disabled()) == True{} : Bool}
def reads_rt_oauth_business_denied_when_disabled():
  {==}

def bend_oauth_business_denied_when_disabled() -> BendLaw:
  BendLaw{"oauth_business_denied_when_disabled", BLawForVal{BQ1{}, "op", "K.ProviderOp", BLawForVal{BQ1{}, "sentinel", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_provider_gate", [], BTMore{Em{}, BVar{"op"}, BTMore{Sp{1n}, BCon{"K.AuthValid", BTOne{Em{}, BCon{"K.OauthBusiness", BTNil{}}}}, BTMore{Sp{1n}, BCon{"K.FlagOff", BTNil{}}, BTMore{Sp{1n}, BCon{"K.EnvAbsent", BTNil{}}, BTOne{Sp{1n}, BVar{"sentinel"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.GateDeny", BTOne{Em{}, BCon{"K.DenyDisabled", BTNil{}}}}, Sp{1n}, Sp{1n}, "K.GateVerdict", Em{}}}}}}

law text_bend_oauth_business_denied_when_disabled:
  {show_bend(bend_oauth_business_denied_when_disabled()) == "law oauth_business_denied_when_disabled:\n  for op: K.ProviderOp\n  for sentinel: Bool\n  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}" : String}
def text_bend_oauth_business_denied_when_disabled():
  {==}

law reads_bend_oauth_business_denied_when_disabled:
  {is_bend_law(bend_oauth_business_denied_when_disabled()) == True{} : Bool}
def reads_bend_oauth_business_denied_when_disabled():
  {==}

law from_rattle_oauth_business_denied_when_disabled:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_business_denied_when_disabled(), Nil{}, True{})
  says_bend(ops, bend_oauth_business_denied_when_disabled(), False{})
def from_rattle_oauth_business_denied_when_disabled(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_oauth_business_denied_when_disabled:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_business_denied_when_disabled(), True{})
  says_rt(ops, rt_oauth_business_denied_when_disabled(), Nil{}, False{})
def to_rattle_oauth_business_denied_when_disabled(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_oauth_business_denied_when_disabled:
  for proved: says_rt(real_ops(), rt_oauth_business_denied_when_disabled(), Nil{}, True{})
  for op: K.ProviderOp
  for sentinel: Bool
  {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
def real_from_rattle_oauth_business_denied_when_disabled(proved, op, sentinel):
  from_rattle_oauth_business_denied_when_disabled(real_ops(), proved, op, sentinel)

law real_to_rattle_oauth_business_denied_when_disabled:
  for given: @op: K.ProviderOp -> @sentinel: Bool -> {K.decide_provider_gate(op, K.AuthValid{K.OauthBusiness{}}, K.FlagOff{}, K.EnvAbsent{}, sentinel) == K.GateDeny{K.DenyDisabled{}} : K.GateVerdict}
  says_rt(real_ops(), rt_oauth_business_denied_when_disabled(), Nil{}, False{})
def real_to_rattle_oauth_business_denied_when_disabled(given):
  to_rattle_oauth_business_denied_when_disabled(real_ops(), op => sentinel => given(op, sentinel))

# --- model_cache_mtime_mismatch_runs_probe ---
def rt_model_cache_mtime_mismatch_runs_probe() -> RtLaw:
  RtLaw{"model_cache_mtime_mismatch_runs_probe", None{}, LFor{["forced", "has_entries", "schema_ok", "exe_known", "exe_matches", "mtime_known", "auth_known", "auth_matches"], "Bool", LFor{["now", "fetched_at", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"mtime_known"}}, Nm{"false"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_model_cache_mtime_mismatch_runs_probe:
  {show_rt(rt_model_cache_mtime_mismatch_runs_probe()) == law_text(laws_in(laws_rt()), "model_cache_mtime_mismatch_runs_probe") : String}
def text_rt_model_cache_mtime_mismatch_runs_probe():
  {==}

law reads_rt_model_cache_mtime_mismatch_runs_probe:
  {is_rt_law(rt_model_cache_mtime_mismatch_runs_probe()) == True{} : Bool}
def reads_rt_model_cache_mtime_mismatch_runs_probe():
  {==}

def bend_model_cache_mtime_mismatch_runs_probe() -> BendLaw:
  BendLaw{"model_cache_mtime_mismatch_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "has_entries", "Bool", BLawForVal{BQ1{}, "schema_ok", "Bool", BLawForVal{BQ1{}, "exe_known", "Bool", BLawForVal{BQ1{}, "exe_matches", "Bool", BLawForVal{BQ1{}, "mtime_known", "Bool", BLawForVal{BQ1{}, "auth_known", "Bool", BLawForVal{BQ1{}, "auth_matches", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "fetched_at", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"has_entries"}, BTMore{Sp{1n}, BVar{"schema_ok"}, BTMore{Sp{1n}, BVar{"exe_known"}, BTMore{Sp{1n}, BVar{"exe_matches"}, BTMore{Sp{1n}, BVar{"mtime_known"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"auth_known"}, BTMore{Sp{1n}, BVar{"auth_matches"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}}}}}}

law text_bend_model_cache_mtime_mismatch_runs_probe:
  {show_bend(bend_model_cache_mtime_mismatch_runs_probe()) == "law model_cache_mtime_mismatch_runs_probe:\n  for forced: Bool\n  for has_entries: Bool\n  for schema_ok: Bool\n  for exe_known: Bool\n  for exe_matches: Bool\n  for mtime_known: Bool\n  for auth_known: Bool\n  for auth_matches: Bool\n  for now: Nat\n  for fetched_at: Nat\n  for ttl: Nat\n  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, False{}, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_model_cache_mtime_mismatch_runs_probe():
  {==}

law reads_bend_model_cache_mtime_mismatch_runs_probe:
  {is_bend_law(bend_model_cache_mtime_mismatch_runs_probe()) == True{} : Bool}
def reads_bend_model_cache_mtime_mismatch_runs_probe():
  {==}

law from_rattle_model_cache_mtime_mismatch_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_mtime_mismatch_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_model_cache_mtime_mismatch_runs_probe(), False{})
def from_rattle_model_cache_mtime_mismatch_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_model_cache_mtime_mismatch_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_mtime_mismatch_runs_probe(), True{})
  says_rt(ops, rt_model_cache_mtime_mismatch_runs_probe(), Nil{}, False{})
def to_rattle_model_cache_mtime_mismatch_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_model_cache_mtime_mismatch_runs_probe:
  for proved: says_rt(real_ops(), rt_model_cache_mtime_mismatch_runs_probe(), Nil{}, True{})
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, False{}, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_model_cache_mtime_mismatch_runs_probe(proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, auth_known, auth_matches, now, fetched_at, ttl):
  from_rattle_model_cache_mtime_mismatch_runs_probe(real_ops(), proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, auth_known, auth_matches, now, fetched_at, ttl)

law real_to_rattle_model_cache_mtime_mismatch_runs_probe:
  for given: @forced: Bool -> @has_entries: Bool -> @schema_ok: Bool -> @exe_known: Bool -> @exe_matches: Bool -> @mtime_known: Bool -> @auth_known: Bool -> @auth_matches: Bool -> @now: Nat -> @fetched_at: Nat -> @ttl: Nat -> {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, False{}, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_mtime_mismatch_runs_probe(), Nil{}, False{})
def real_to_rattle_model_cache_mtime_mismatch_runs_probe(given):
  to_rattle_model_cache_mtime_mismatch_runs_probe(real_ops(), forced => has_entries => schema_ok => exe_known => exe_matches => mtime_known => auth_known => auth_matches => now => fetched_at => ttl => given(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, auth_known, auth_matches, now, fetched_at, ttl))

# --- model_cache_exe_mismatch_runs_probe ---
def rt_model_cache_exe_mismatch_runs_probe() -> RtLaw:
  RtLaw{"model_cache_exe_mismatch_runs_probe", None{}, LFor{["forced", "has_entries", "schema_ok", "exe_known", "mtime_known", "mtime_matches", "auth_known", "auth_matches"], "Bool", LFor{["now", "fetched_at", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"false"}}, Nm{"mtime_known"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_model_cache_exe_mismatch_runs_probe:
  {show_rt(rt_model_cache_exe_mismatch_runs_probe()) == law_text(laws_in(laws_rt()), "model_cache_exe_mismatch_runs_probe") : String}
def text_rt_model_cache_exe_mismatch_runs_probe():
  {==}

law reads_rt_model_cache_exe_mismatch_runs_probe:
  {is_rt_law(rt_model_cache_exe_mismatch_runs_probe()) == True{} : Bool}
def reads_rt_model_cache_exe_mismatch_runs_probe():
  {==}

def bend_model_cache_exe_mismatch_runs_probe() -> BendLaw:
  BendLaw{"model_cache_exe_mismatch_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "has_entries", "Bool", BLawForVal{BQ1{}, "schema_ok", "Bool", BLawForVal{BQ1{}, "exe_known", "Bool", BLawForVal{BQ1{}, "mtime_known", "Bool", BLawForVal{BQ1{}, "mtime_matches", "Bool", BLawForVal{BQ1{}, "auth_known", "Bool", BLawForVal{BQ1{}, "auth_matches", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "fetched_at", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"has_entries"}, BTMore{Sp{1n}, BVar{"schema_ok"}, BTMore{Sp{1n}, BVar{"exe_known"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"mtime_known"}, BTMore{Sp{1n}, BVar{"mtime_matches"}, BTMore{Sp{1n}, BVar{"auth_known"}, BTMore{Sp{1n}, BVar{"auth_matches"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}}}}}}

law text_bend_model_cache_exe_mismatch_runs_probe:
  {show_bend(bend_model_cache_exe_mismatch_runs_probe()) == "law model_cache_exe_mismatch_runs_probe:\n  for forced: Bool\n  for has_entries: Bool\n  for schema_ok: Bool\n  for exe_known: Bool\n  for mtime_known: Bool\n  for mtime_matches: Bool\n  for auth_known: Bool\n  for auth_matches: Bool\n  for now: Nat\n  for fetched_at: Nat\n  for ttl: Nat\n  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, False{}, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_model_cache_exe_mismatch_runs_probe():
  {==}

law reads_bend_model_cache_exe_mismatch_runs_probe:
  {is_bend_law(bend_model_cache_exe_mismatch_runs_probe()) == True{} : Bool}
def reads_bend_model_cache_exe_mismatch_runs_probe():
  {==}

law from_rattle_model_cache_exe_mismatch_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_exe_mismatch_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_model_cache_exe_mismatch_runs_probe(), False{})
def from_rattle_model_cache_exe_mismatch_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_model_cache_exe_mismatch_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_exe_mismatch_runs_probe(), True{})
  says_rt(ops, rt_model_cache_exe_mismatch_runs_probe(), Nil{}, False{})
def to_rattle_model_cache_exe_mismatch_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_model_cache_exe_mismatch_runs_probe:
  for proved: says_rt(real_ops(), rt_model_cache_exe_mismatch_runs_probe(), Nil{}, True{})
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, False{}, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_model_cache_exe_mismatch_runs_probe(proved, forced, has_entries, schema_ok, exe_known, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  from_rattle_model_cache_exe_mismatch_runs_probe(real_ops(), proved, forced, has_entries, schema_ok, exe_known, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl)

law real_to_rattle_model_cache_exe_mismatch_runs_probe:
  for given: @forced: Bool -> @has_entries: Bool -> @schema_ok: Bool -> @exe_known: Bool -> @mtime_known: Bool -> @mtime_matches: Bool -> @auth_known: Bool -> @auth_matches: Bool -> @now: Nat -> @fetched_at: Nat -> @ttl: Nat -> {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, False{}, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_exe_mismatch_runs_probe(), Nil{}, False{})
def real_to_rattle_model_cache_exe_mismatch_runs_probe(given):
  to_rattle_model_cache_exe_mismatch_runs_probe(real_ops(), forced => has_entries => schema_ok => exe_known => mtime_known => mtime_matches => auth_known => auth_matches => now => fetched_at => ttl => given(forced, has_entries, schema_ok, exe_known, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl))

# --- model_cache_auth_mismatch_runs_probe ---
def rt_model_cache_auth_mismatch_runs_probe() -> RtLaw:
  RtLaw{"model_cache_auth_mismatch_runs_probe", None{}, LFor{["forced", "has_entries", "schema_ok", "exe_known", "exe_matches", "mtime_known", "mtime_matches", "auth_known"], "Bool", LFor{["now", "fetched_at", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"mtime_known"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"false"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_model_cache_auth_mismatch_runs_probe:
  {show_rt(rt_model_cache_auth_mismatch_runs_probe()) == law_text(laws_in(laws_rt()), "model_cache_auth_mismatch_runs_probe") : String}
def text_rt_model_cache_auth_mismatch_runs_probe():
  {==}

law reads_rt_model_cache_auth_mismatch_runs_probe:
  {is_rt_law(rt_model_cache_auth_mismatch_runs_probe()) == True{} : Bool}
def reads_rt_model_cache_auth_mismatch_runs_probe():
  {==}

def bend_model_cache_auth_mismatch_runs_probe() -> BendLaw:
  BendLaw{"model_cache_auth_mismatch_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "has_entries", "Bool", BLawForVal{BQ1{}, "schema_ok", "Bool", BLawForVal{BQ1{}, "exe_known", "Bool", BLawForVal{BQ1{}, "exe_matches", "Bool", BLawForVal{BQ1{}, "mtime_known", "Bool", BLawForVal{BQ1{}, "mtime_matches", "Bool", BLawForVal{BQ1{}, "auth_known", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "fetched_at", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"has_entries"}, BTMore{Sp{1n}, BVar{"schema_ok"}, BTMore{Sp{1n}, BVar{"exe_known"}, BTMore{Sp{1n}, BVar{"exe_matches"}, BTMore{Sp{1n}, BVar{"mtime_known"}, BTMore{Sp{1n}, BVar{"mtime_matches"}, BTMore{Sp{1n}, BVar{"auth_known"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}}}}}}

law text_bend_model_cache_auth_mismatch_runs_probe:
  {show_bend(bend_model_cache_auth_mismatch_runs_probe()) == "law model_cache_auth_mismatch_runs_probe:\n  for forced: Bool\n  for has_entries: Bool\n  for schema_ok: Bool\n  for exe_known: Bool\n  for exe_matches: Bool\n  for mtime_known: Bool\n  for mtime_matches: Bool\n  for auth_known: Bool\n  for now: Nat\n  for fetched_at: Nat\n  for ttl: Nat\n  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, False{}, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_model_cache_auth_mismatch_runs_probe():
  {==}

law reads_bend_model_cache_auth_mismatch_runs_probe:
  {is_bend_law(bend_model_cache_auth_mismatch_runs_probe()) == True{} : Bool}
def reads_bend_model_cache_auth_mismatch_runs_probe():
  {==}

law from_rattle_model_cache_auth_mismatch_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_auth_mismatch_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_model_cache_auth_mismatch_runs_probe(), False{})
def from_rattle_model_cache_auth_mismatch_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_model_cache_auth_mismatch_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_auth_mismatch_runs_probe(), True{})
  says_rt(ops, rt_model_cache_auth_mismatch_runs_probe(), Nil{}, False{})
def to_rattle_model_cache_auth_mismatch_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_model_cache_auth_mismatch_runs_probe:
  for proved: says_rt(real_ops(), rt_model_cache_auth_mismatch_runs_probe(), Nil{}, True{})
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, False{}, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_model_cache_auth_mismatch_runs_probe(proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, now, fetched_at, ttl):
  from_rattle_model_cache_auth_mismatch_runs_probe(real_ops(), proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, now, fetched_at, ttl)

law real_to_rattle_model_cache_auth_mismatch_runs_probe:
  for given: @forced: Bool -> @has_entries: Bool -> @schema_ok: Bool -> @exe_known: Bool -> @exe_matches: Bool -> @mtime_known: Bool -> @mtime_matches: Bool -> @auth_known: Bool -> @now: Nat -> @fetched_at: Nat -> @ttl: Nat -> {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, False{}, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_auth_mismatch_runs_probe(), Nil{}, False{})
def real_to_rattle_model_cache_auth_mismatch_runs_probe(given):
  to_rattle_model_cache_auth_mismatch_runs_probe(real_ops(), forced => has_entries => schema_ok => exe_known => exe_matches => mtime_known => mtime_matches => auth_known => now => fetched_at => ttl => given(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, now, fetched_at, ttl))

# --- model_cache_legacy_schema_runs_probe ---
def rt_model_cache_legacy_schema_runs_probe() -> RtLaw:
  RtLaw{"model_cache_legacy_schema_runs_probe", None{}, LFor{["forced", "has_entries", "exe_known", "exe_matches", "mtime_known", "mtime_matches", "auth_known", "auth_matches"], "Bool", LFor{["now", "fetched_at", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"false"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"mtime_known"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_model_cache_legacy_schema_runs_probe:
  {show_rt(rt_model_cache_legacy_schema_runs_probe()) == law_text(laws_in(laws_rt()), "model_cache_legacy_schema_runs_probe") : String}
def text_rt_model_cache_legacy_schema_runs_probe():
  {==}

law reads_rt_model_cache_legacy_schema_runs_probe:
  {is_rt_law(rt_model_cache_legacy_schema_runs_probe()) == True{} : Bool}
def reads_rt_model_cache_legacy_schema_runs_probe():
  {==}

def bend_model_cache_legacy_schema_runs_probe() -> BendLaw:
  BendLaw{"model_cache_legacy_schema_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "has_entries", "Bool", BLawForVal{BQ1{}, "exe_known", "Bool", BLawForVal{BQ1{}, "exe_matches", "Bool", BLawForVal{BQ1{}, "mtime_known", "Bool", BLawForVal{BQ1{}, "mtime_matches", "Bool", BLawForVal{BQ1{}, "auth_known", "Bool", BLawForVal{BQ1{}, "auth_matches", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "fetched_at", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"has_entries"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"exe_known"}, BTMore{Sp{1n}, BVar{"exe_matches"}, BTMore{Sp{1n}, BVar{"mtime_known"}, BTMore{Sp{1n}, BVar{"mtime_matches"}, BTMore{Sp{1n}, BVar{"auth_known"}, BTMore{Sp{1n}, BVar{"auth_matches"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}}}}}}

law text_bend_model_cache_legacy_schema_runs_probe:
  {show_bend(bend_model_cache_legacy_schema_runs_probe()) == "law model_cache_legacy_schema_runs_probe:\n  for forced: Bool\n  for has_entries: Bool\n  for exe_known: Bool\n  for exe_matches: Bool\n  for mtime_known: Bool\n  for mtime_matches: Bool\n  for auth_known: Bool\n  for auth_matches: Bool\n  for now: Nat\n  for fetched_at: Nat\n  for ttl: Nat\n  {K.decide_model_cache_action(forced, has_entries, False{}, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_model_cache_legacy_schema_runs_probe():
  {==}

law reads_bend_model_cache_legacy_schema_runs_probe:
  {is_bend_law(bend_model_cache_legacy_schema_runs_probe()) == True{} : Bool}
def reads_bend_model_cache_legacy_schema_runs_probe():
  {==}

law from_rattle_model_cache_legacy_schema_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_legacy_schema_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_model_cache_legacy_schema_runs_probe(), False{})
def from_rattle_model_cache_legacy_schema_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_model_cache_legacy_schema_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_legacy_schema_runs_probe(), True{})
  says_rt(ops, rt_model_cache_legacy_schema_runs_probe(), Nil{}, False{})
def to_rattle_model_cache_legacy_schema_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_model_cache_legacy_schema_runs_probe:
  for proved: says_rt(real_ops(), rt_model_cache_legacy_schema_runs_probe(), Nil{}, True{})
  for forced: Bool
  for has_entries: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_known: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, False{}, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_model_cache_legacy_schema_runs_probe(proved, forced, has_entries, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  from_rattle_model_cache_legacy_schema_runs_probe(real_ops(), proved, forced, has_entries, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl)

law real_to_rattle_model_cache_legacy_schema_runs_probe:
  for given: @forced: Bool -> @has_entries: Bool -> @exe_known: Bool -> @exe_matches: Bool -> @mtime_known: Bool -> @mtime_matches: Bool -> @auth_known: Bool -> @auth_matches: Bool -> @now: Nat -> @fetched_at: Nat -> @ttl: Nat -> {K.decide_model_cache_action(forced, has_entries, False{}, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_legacy_schema_runs_probe(), Nil{}, False{})
def real_to_rattle_model_cache_legacy_schema_runs_probe(given):
  to_rattle_model_cache_legacy_schema_runs_probe(real_ops(), forced => has_entries => exe_known => exe_matches => mtime_known => mtime_matches => auth_known => auth_matches => now => fetched_at => ttl => given(forced, has_entries, exe_known, exe_matches, mtime_known, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl))

# --- model_cache_unknown_mtime_runs_probe ---
def rt_model_cache_unknown_mtime_runs_probe() -> RtLaw:
  RtLaw{"model_cache_unknown_mtime_runs_probe", None{}, LFor{["forced", "has_entries", "schema_ok", "exe_known", "exe_matches", "mtime_matches", "auth_known", "auth_matches"], "Bool", LFor{["now", "fetched_at", "ttl"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"forced"}}, Nm{"has_entries"}}, Nm{"schema_ok"}}, Nm{"exe_known"}}, Nm{"exe_matches"}}, Nm{"false"}}, Nm{"mtime_matches"}}, Nm{"auth_known"}}, Nm{"auth_matches"}}, Nm{"now"}}, Nm{"fetched_at"}}, Nm{"ttl"}}, Nm{"RunProbe"}}}}}}

law text_rt_model_cache_unknown_mtime_runs_probe:
  {show_rt(rt_model_cache_unknown_mtime_runs_probe()) == law_text(laws_in(laws_rt()), "model_cache_unknown_mtime_runs_probe") : String}
def text_rt_model_cache_unknown_mtime_runs_probe():
  {==}

law reads_rt_model_cache_unknown_mtime_runs_probe:
  {is_rt_law(rt_model_cache_unknown_mtime_runs_probe()) == True{} : Bool}
def reads_rt_model_cache_unknown_mtime_runs_probe():
  {==}

def bend_model_cache_unknown_mtime_runs_probe() -> BendLaw:
  BendLaw{"model_cache_unknown_mtime_runs_probe", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "has_entries", "Bool", BLawForVal{BQ1{}, "schema_ok", "Bool", BLawForVal{BQ1{}, "exe_known", "Bool", BLawForVal{BQ1{}, "exe_matches", "Bool", BLawForVal{BQ1{}, "mtime_matches", "Bool", BLawForVal{BQ1{}, "auth_known", "Bool", BLawForVal{BQ1{}, "auth_matches", "Bool", BLawForVal{BQ1{}, "now", "Nat", BLawForVal{BQ1{}, "fetched_at", "Nat", BLawForVal{BQ1{}, "ttl", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"has_entries"}, BTMore{Sp{1n}, BVar{"schema_ok"}, BTMore{Sp{1n}, BVar{"exe_known"}, BTMore{Sp{1n}, BVar{"exe_matches"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"mtime_matches"}, BTMore{Sp{1n}, BVar{"auth_known"}, BTMore{Sp{1n}, BVar{"auth_matches"}, BTMore{Sp{1n}, BVar{"now"}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"ttl"}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}}}}}}}}}

law text_bend_model_cache_unknown_mtime_runs_probe:
  {show_bend(bend_model_cache_unknown_mtime_runs_probe()) == "law model_cache_unknown_mtime_runs_probe:\n  for forced: Bool\n  for has_entries: Bool\n  for schema_ok: Bool\n  for exe_known: Bool\n  for exe_matches: Bool\n  for mtime_matches: Bool\n  for auth_known: Bool\n  for auth_matches: Bool\n  for now: Nat\n  for fetched_at: Nat\n  for ttl: Nat\n  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, False{}, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}" : String}
def text_bend_model_cache_unknown_mtime_runs_probe():
  {==}

law reads_bend_model_cache_unknown_mtime_runs_probe:
  {is_bend_law(bend_model_cache_unknown_mtime_runs_probe()) == True{} : Bool}
def reads_bend_model_cache_unknown_mtime_runs_probe():
  {==}

law from_rattle_model_cache_unknown_mtime_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_unknown_mtime_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_model_cache_unknown_mtime_runs_probe(), False{})
def from_rattle_model_cache_unknown_mtime_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law to_rattle_model_cache_unknown_mtime_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_unknown_mtime_runs_probe(), True{})
  says_rt(ops, rt_model_cache_unknown_mtime_runs_probe(), Nil{}, False{})
def to_rattle_model_cache_unknown_mtime_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => v10 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10)

law real_from_rattle_model_cache_unknown_mtime_runs_probe:
  for proved: says_rt(real_ops(), rt_model_cache_unknown_mtime_runs_probe(), Nil{}, True{})
  for forced: Bool
  for has_entries: Bool
  for schema_ok: Bool
  for exe_known: Bool
  for exe_matches: Bool
  for mtime_matches: Bool
  for auth_known: Bool
  for auth_matches: Bool
  for now: Nat
  for fetched_at: Nat
  for ttl: Nat
  {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, False{}, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
def real_from_rattle_model_cache_unknown_mtime_runs_probe(proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl):
  from_rattle_model_cache_unknown_mtime_runs_probe(real_ops(), proved, forced, has_entries, schema_ok, exe_known, exe_matches, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl)

law real_to_rattle_model_cache_unknown_mtime_runs_probe:
  for given: @forced: Bool -> @has_entries: Bool -> @schema_ok: Bool -> @exe_known: Bool -> @exe_matches: Bool -> @mtime_matches: Bool -> @auth_known: Bool -> @auth_matches: Bool -> @now: Nat -> @fetched_at: Nat -> @ttl: Nat -> {K.decide_model_cache_action(forced, has_entries, schema_ok, exe_known, exe_matches, False{}, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl) == K.RunProbe{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_unknown_mtime_runs_probe(), Nil{}, False{})
def real_to_rattle_model_cache_unknown_mtime_runs_probe(given):
  to_rattle_model_cache_unknown_mtime_runs_probe(real_ops(), forced => has_entries => schema_ok => exe_known => exe_matches => mtime_matches => auth_known => auth_matches => now => fetched_at => ttl => given(forced, has_entries, schema_ok, exe_known, exe_matches, mtime_matches, auth_known, auth_matches, now, fetched_at, ttl))

# --- model_cache_valid_within_ttl_uses_cached ---
def rt_model_cache_valid_within_ttl_uses_cached() -> RtLaw:
  RtLaw{"model_cache_valid_within_ttl_uses_cached", None{}, LFor{["fetched_at", "elapsed", "rem"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_cache_action"}, Nm{"false"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Pa{Op{"+", Nm{"fetched_at"}, Nm{"elapsed"}}}}, Nm{"fetched_at"}}, Pa{Op{"+", Nm{"elapsed"}, Pa{Op{"+", Nu{"1"}, Nm{"rem"}}}}}}, Nm{"UseCached"}}}}}

law text_rt_model_cache_valid_within_ttl_uses_cached:
  {show_rt(rt_model_cache_valid_within_ttl_uses_cached()) == law_text(laws_in(laws_rt()), "model_cache_valid_within_ttl_uses_cached") : String}
def text_rt_model_cache_valid_within_ttl_uses_cached():
  {==}

law reads_rt_model_cache_valid_within_ttl_uses_cached:
  {is_rt_law(rt_model_cache_valid_within_ttl_uses_cached()) == True{} : Bool}
def reads_rt_model_cache_valid_within_ttl_uses_cached():
  {==}

def bend_model_cache_valid_within_ttl_uses_cached() -> BendLaw:
  BendLaw{"model_cache_valid_within_ttl_uses_cached", BLawForVal{BQ2{}, "fetched_at", "Nat", BLawForVal{BQ2{}, "elapsed", "Nat", BLawForVal{BQ1{}, "rem", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_cache_action", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"fetched_at"}, BTOne{Sp{1n}, BVar{"elapsed"}}}}, BTMore{Sp{1n}, BVar{"fetched_at"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"elapsed"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"rem"}}}}}}}}}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.UseCached", BTNil{}}, Sp{1n}, Sp{1n}, "K.CacheAction", Em{}}}}}}}

law text_bend_model_cache_valid_within_ttl_uses_cached:
  {show_bend(bend_model_cache_valid_within_ttl_uses_cached()) == "law model_cache_valid_within_ttl_uses_cached:\n  for +fetched_at: Nat\n  for +elapsed: Nat\n  for rem: Nat\n  {K.decide_model_cache_action(False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, Nat.add(fetched_at, elapsed), fetched_at, Nat.add(elapsed, Nat.add(1n, rem))) == K.UseCached{} : K.CacheAction}" : String}
def text_bend_model_cache_valid_within_ttl_uses_cached():
  {==}

law reads_bend_model_cache_valid_within_ttl_uses_cached:
  {is_bend_law(bend_model_cache_valid_within_ttl_uses_cached()) == True{} : Bool}
def reads_bend_model_cache_valid_within_ttl_uses_cached():
  {==}

law from_rattle_model_cache_valid_within_ttl_uses_cached:
  for +ops: Ops
  for proved: says_rt(ops, rt_model_cache_valid_within_ttl_uses_cached(), Nil{}, True{})
  says_bend(ops, bend_model_cache_valid_within_ttl_uses_cached(), False{})
def from_rattle_model_cache_valid_within_ttl_uses_cached(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_model_cache_valid_within_ttl_uses_cached:
  for +ops: Ops
  for given: says_bend(ops, bend_model_cache_valid_within_ttl_uses_cached(), True{})
  says_rt(ops, rt_model_cache_valid_within_ttl_uses_cached(), Nil{}, False{})
def to_rattle_model_cache_valid_within_ttl_uses_cached(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_model_cache_valid_within_ttl_uses_cached:
  for proved: says_rt(real_ops(), rt_model_cache_valid_within_ttl_uses_cached(), Nil{}, True{})
  for +fetched_at: Nat
  for +elapsed: Nat
  for rem: Nat
  {K.decide_model_cache_action(False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, Nat.add(fetched_at, elapsed), fetched_at, Nat.add(elapsed, Nat.add(1n, rem))) == K.UseCached{} : K.CacheAction}
def real_from_rattle_model_cache_valid_within_ttl_uses_cached(proved, fetched_at, elapsed, rem):
  from_rattle_model_cache_valid_within_ttl_uses_cached(real_ops(), proved, fetched_at, elapsed, rem)

law real_to_rattle_model_cache_valid_within_ttl_uses_cached:
  for given: @+fetched_at: Nat -> @+elapsed: Nat -> @rem: Nat -> {K.decide_model_cache_action(False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, Nat.add(fetched_at, elapsed), fetched_at, Nat.add(elapsed, Nat.add(1n, rem))) == K.UseCached{} : K.CacheAction}
  says_rt(real_ops(), rt_model_cache_valid_within_ttl_uses_cached(), Nil{}, False{})
def real_to_rattle_model_cache_valid_within_ttl_uses_cached(given):
  to_rattle_model_cache_valid_within_ttl_uses_cached(real_ops(), fetched_at => elapsed => rem => given(fetched_at, elapsed, rem))

# --- refresh_denied_gate_uses_static ---
def rt_refresh_denied_gate_uses_static() -> RtLaw:
  RtLaw{"refresh_denied_gate_uses_static", None{}, LFor{["forced", "allow_network", "aborted"], "Bool", LFor{["disk_action"], "CacheAction", LFor{["probed_ok", "probed_meta"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"false"}}, Nm{"forced"}}, Nm{"allow_network"}}, Nm{"aborted"}}, Nm{"disk_action"}}, Nm{"probed_ok"}}, Nm{"probed_meta"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshUseStatic"}}}}}}}}

law text_rt_refresh_denied_gate_uses_static:
  {show_rt(rt_refresh_denied_gate_uses_static()) == law_text(laws_in(laws_rt()), "refresh_denied_gate_uses_static") : String}
def text_rt_refresh_denied_gate_uses_static():
  {==}

law reads_rt_refresh_denied_gate_uses_static:
  {is_rt_law(rt_refresh_denied_gate_uses_static()) == True{} : Bool}
def reads_rt_refresh_denied_gate_uses_static():
  {==}

def bend_refresh_denied_gate_uses_static() -> BendLaw:
  BendLaw{"refresh_denied_gate_uses_static", BLawForVal{BQ1{}, "forced", "Bool", BLawForVal{BQ1{}, "allow_network", "Bool", BLawForVal{BQ1{}, "aborted", "Bool", BLawForVal{BQ1{}, "disk_action", "K.CacheAction", BLawForVal{BQ1{}, "probed_ok", "Bool", BLawForVal{BQ1{}, "probed_meta", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"forced"}, BTMore{Sp{1n}, BVar{"allow_network"}, BTMore{Sp{1n}, BVar{"aborted"}, BTMore{Sp{1n}, BVar{"disk_action"}, BTMore{Sp{1n}, BVar{"probed_ok"}, BTMore{Sp{1n}, BVar{"probed_meta"}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshUseStatic", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}}}}}

law text_bend_refresh_denied_gate_uses_static:
  {show_bend(bend_refresh_denied_gate_uses_static()) == "law refresh_denied_gate_uses_static:\n  for forced: Bool\n  for allow_network: Bool\n  for aborted: Bool\n  for disk_action: K.CacheAction\n  for probed_ok: Bool\n  for probed_meta: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(False{}, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_denied_gate_uses_static():
  {==}

law reads_bend_refresh_denied_gate_uses_static:
  {is_bend_law(bend_refresh_denied_gate_uses_static()) == True{} : Bool}
def reads_bend_refresh_denied_gate_uses_static():
  {==}

law from_rattle_refresh_denied_gate_uses_static:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_denied_gate_uses_static(), Nil{}, True{})
  says_bend(ops, bend_refresh_denied_gate_uses_static(), False{})
def from_rattle_refresh_denied_gate_uses_static(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => proved(v0, v1, v2, v3, v4, v5, v6, v7)

law to_rattle_refresh_denied_gate_uses_static:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_denied_gate_uses_static(), True{})
  says_rt(ops, rt_refresh_denied_gate_uses_static(), Nil{}, False{})
def to_rattle_refresh_denied_gate_uses_static(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => given(v0, v1, v2, v3, v4, v5, v6, v7)

law real_from_rattle_refresh_denied_gate_uses_static:
  for proved: says_rt(real_ops(), rt_refresh_denied_gate_uses_static(), Nil{}, True{})
  for forced: Bool
  for allow_network: Bool
  for aborted: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(False{}, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}
def real_from_rattle_refresh_denied_gate_uses_static(proved, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at):
  from_rattle_refresh_denied_gate_uses_static(real_ops(), proved, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at)

law real_to_rattle_refresh_denied_gate_uses_static:
  for given: @forced: Bool -> @allow_network: Bool -> @aborted: Bool -> @disk_action: K.CacheAction -> @probed_ok: Bool -> @probed_meta: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(False{}, forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_denied_gate_uses_static(), Nil{}, False{})
def real_to_rattle_refresh_denied_gate_uses_static(given):
  to_rattle_refresh_denied_gate_uses_static(real_ops(), forced => allow_network => aborted => disk_action => probed_ok => probed_meta => probed_at => disk_at => given(forced, allow_network, aborted, disk_action, probed_ok, probed_meta, probed_at, disk_at))

# --- refresh_forced_with_network_runs_probe ---
def rt_refresh_forced_with_network_runs_probe() -> RtLaw:
  RtLaw{"refresh_forced_with_network_runs_probe", None{}, LFor{["disk_action"], "CacheAction", LFor{["probed_ok", "probed_meta"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"true"}}, Nm{"true"}}, Nm{"false"}}, Nm{"disk_action"}}, Nm{"probed_ok"}}, Nm{"probed_meta"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshRunProbe"}}}}}}}

law text_rt_refresh_forced_with_network_runs_probe:
  {show_rt(rt_refresh_forced_with_network_runs_probe()) == law_text(laws_in(laws_rt()), "refresh_forced_with_network_runs_probe") : String}
def text_rt_refresh_forced_with_network_runs_probe():
  {==}

law reads_rt_refresh_forced_with_network_runs_probe:
  {is_rt_law(rt_refresh_forced_with_network_runs_probe()) == True{} : Bool}
def reads_rt_refresh_forced_with_network_runs_probe():
  {==}

def bend_refresh_forced_with_network_runs_probe() -> BendLaw:
  BendLaw{"refresh_forced_with_network_runs_probe", BLawForVal{BQ1{}, "disk_action", "K.CacheAction", BLawForVal{BQ1{}, "probed_ok", "Bool", BLawForVal{BQ1{}, "probed_meta", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"disk_action"}, BTMore{Sp{1n}, BVar{"probed_ok"}, BTMore{Sp{1n}, BVar{"probed_meta"}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshRunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}}

law text_bend_refresh_forced_with_network_runs_probe:
  {show_bend(bend_refresh_forced_with_network_runs_probe()) == "law refresh_forced_with_network_runs_probe:\n  for disk_action: K.CacheAction\n  for probed_ok: Bool\n  for probed_meta: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(True{}, True{}, True{}, False{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_forced_with_network_runs_probe():
  {==}

law reads_bend_refresh_forced_with_network_runs_probe:
  {is_bend_law(bend_refresh_forced_with_network_runs_probe()) == True{} : Bool}
def reads_bend_refresh_forced_with_network_runs_probe():
  {==}

law from_rattle_refresh_forced_with_network_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_forced_with_network_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_refresh_forced_with_network_runs_probe(), False{})
def from_rattle_refresh_forced_with_network_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_refresh_forced_with_network_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_forced_with_network_runs_probe(), True{})
  says_rt(ops, rt_refresh_forced_with_network_runs_probe(), Nil{}, False{})
def to_rattle_refresh_forced_with_network_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_refresh_forced_with_network_runs_probe:
  for proved: says_rt(real_ops(), rt_refresh_forced_with_network_runs_probe(), Nil{}, True{})
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, True{}, True{}, False{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}
def real_from_rattle_refresh_forced_with_network_runs_probe(proved, disk_action, probed_ok, probed_meta, probed_at, disk_at):
  from_rattle_refresh_forced_with_network_runs_probe(real_ops(), proved, disk_action, probed_ok, probed_meta, probed_at, disk_at)

law real_to_rattle_refresh_forced_with_network_runs_probe:
  for given: @disk_action: K.CacheAction -> @probed_ok: Bool -> @probed_meta: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(True{}, True{}, True{}, False{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_forced_with_network_runs_probe(), Nil{}, False{})
def real_to_rattle_refresh_forced_with_network_runs_probe(given):
  to_rattle_refresh_forced_with_network_runs_probe(real_ops(), disk_action => probed_ok => probed_meta => probed_at => disk_at => given(disk_action, probed_ok, probed_meta, probed_at, disk_at))

# --- refresh_forced_aborted_never_probes ---
def rt_refresh_forced_aborted_never_probes() -> RtLaw:
  RtLaw{"refresh_forced_aborted_never_probes", None{}, LFor{["allow_network"], "Bool", LFor{["disk_action"], "CacheAction", LFor{["probed_ok", "probed_meta"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"true"}}, Nm{"allow_network"}}, Nm{"true"}}, Nm{"disk_action"}}, Nm{"probed_ok"}}, Nm{"probed_meta"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshUseStatic"}}}}}}}}

law text_rt_refresh_forced_aborted_never_probes:
  {show_rt(rt_refresh_forced_aborted_never_probes()) == law_text(laws_in(laws_rt()), "refresh_forced_aborted_never_probes") : String}
def text_rt_refresh_forced_aborted_never_probes():
  {==}

law reads_rt_refresh_forced_aborted_never_probes:
  {is_rt_law(rt_refresh_forced_aborted_never_probes()) == True{} : Bool}
def reads_rt_refresh_forced_aborted_never_probes():
  {==}

def bend_refresh_forced_aborted_never_probes() -> BendLaw:
  BendLaw{"refresh_forced_aborted_never_probes", BLawForVal{BQ1{}, "allow_network", "Bool", BLawForVal{BQ1{}, "disk_action", "K.CacheAction", BLawForVal{BQ1{}, "probed_ok", "Bool", BLawForVal{BQ1{}, "probed_meta", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"allow_network"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"disk_action"}, BTMore{Sp{1n}, BVar{"probed_ok"}, BTMore{Sp{1n}, BVar{"probed_meta"}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshUseStatic", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}}}

law text_bend_refresh_forced_aborted_never_probes:
  {show_bend(bend_refresh_forced_aborted_never_probes()) == "law refresh_forced_aborted_never_probes:\n  for allow_network: Bool\n  for disk_action: K.CacheAction\n  for probed_ok: Bool\n  for probed_meta: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(True{}, True{}, allow_network, True{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_forced_aborted_never_probes():
  {==}

law reads_bend_refresh_forced_aborted_never_probes:
  {is_bend_law(bend_refresh_forced_aborted_never_probes()) == True{} : Bool}
def reads_bend_refresh_forced_aborted_never_probes():
  {==}

law from_rattle_refresh_forced_aborted_never_probes:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_forced_aborted_never_probes(), Nil{}, True{})
  says_bend(ops, bend_refresh_forced_aborted_never_probes(), False{})
def from_rattle_refresh_forced_aborted_never_probes(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_refresh_forced_aborted_never_probes:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_forced_aborted_never_probes(), True{})
  says_rt(ops, rt_refresh_forced_aborted_never_probes(), Nil{}, False{})
def to_rattle_refresh_forced_aborted_never_probes(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_refresh_forced_aborted_never_probes:
  for proved: says_rt(real_ops(), rt_refresh_forced_aborted_never_probes(), Nil{}, True{})
  for allow_network: Bool
  for disk_action: K.CacheAction
  for probed_ok: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, True{}, allow_network, True{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}
def real_from_rattle_refresh_forced_aborted_never_probes(proved, allow_network, disk_action, probed_ok, probed_meta, probed_at, disk_at):
  from_rattle_refresh_forced_aborted_never_probes(real_ops(), proved, allow_network, disk_action, probed_ok, probed_meta, probed_at, disk_at)

law real_to_rattle_refresh_forced_aborted_never_probes:
  for given: @allow_network: Bool -> @disk_action: K.CacheAction -> @probed_ok: Bool -> @probed_meta: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(True{}, True{}, allow_network, True{}, disk_action, probed_ok, probed_meta, probed_at, disk_at) == K.RefreshUseStatic{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_forced_aborted_never_probes(), Nil{}, False{})
def real_to_rattle_refresh_forced_aborted_never_probes(given):
  to_rattle_refresh_forced_aborted_never_probes(real_ops(), allow_network => disk_action => probed_ok => probed_meta => probed_at => disk_at => given(allow_network, disk_action, probed_ok, probed_meta, probed_at, disk_at))

# --- refresh_probed_newer_beats_disk ---
def rt_refresh_probed_newer_beats_disk() -> RtLaw:
  RtLaw{"refresh_probed_newer_beats_disk", None{}, LFor{["allow_network", "aborted"], "Bool", LFor{["disk_at", "gap"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"false"}}, Nm{"allow_network"}}, Nm{"aborted"}}, Nm{"UseCached"}}, Nm{"true"}}, Nm{"true"}}, Pa{Op{"+", Nm{"disk_at"}, Pa{Op{"+", Nu{"1"}, Nm{"gap"}}}}}}, Nm{"disk_at"}}, Nm{"RefreshUseProbed"}}}}}}

law text_rt_refresh_probed_newer_beats_disk:
  {show_rt(rt_refresh_probed_newer_beats_disk()) == law_text(laws_in(laws_rt()), "refresh_probed_newer_beats_disk") : String}
def text_rt_refresh_probed_newer_beats_disk():
  {==}

law reads_rt_refresh_probed_newer_beats_disk:
  {is_rt_law(rt_refresh_probed_newer_beats_disk()) == True{} : Bool}
def reads_rt_refresh_probed_newer_beats_disk():
  {==}

def bend_refresh_probed_newer_beats_disk() -> BendLaw:
  BendLaw{"refresh_probed_newer_beats_disk", BLawForVal{BQ1{}, "allow_network", "Bool", BLawForVal{BQ1{}, "aborted", "Bool", BLawForVal{BQ2{}, "disk_at", "Nat", BLawForVal{BQ1{}, "gap", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"allow_network"}, BTMore{Sp{1n}, BVar{"aborted"}, BTMore{Sp{1n}, BCon{"K.UseCached", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"disk_at"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"gap"}}}}}}}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshUseProbed", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}

law text_bend_refresh_probed_newer_beats_disk:
  {show_bend(bend_refresh_probed_newer_beats_disk()) == "law refresh_probed_newer_beats_disk:\n  for allow_network: Bool\n  for aborted: Bool\n  for +disk_at: Nat\n  for gap: Nat\n  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, True{}, True{}, Nat.add(disk_at, Nat.add(1n, gap)), disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_probed_newer_beats_disk():
  {==}

law reads_bend_refresh_probed_newer_beats_disk:
  {is_bend_law(bend_refresh_probed_newer_beats_disk()) == True{} : Bool}
def reads_bend_refresh_probed_newer_beats_disk():
  {==}

law from_rattle_refresh_probed_newer_beats_disk:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_probed_newer_beats_disk(), Nil{}, True{})
  says_bend(ops, bend_refresh_probed_newer_beats_disk(), False{})
def from_rattle_refresh_probed_newer_beats_disk(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_refresh_probed_newer_beats_disk:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_probed_newer_beats_disk(), True{})
  says_rt(ops, rt_refresh_probed_newer_beats_disk(), Nil{}, False{})
def to_rattle_refresh_probed_newer_beats_disk(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_refresh_probed_newer_beats_disk:
  for proved: says_rt(real_ops(), rt_refresh_probed_newer_beats_disk(), Nil{}, True{})
  for allow_network: Bool
  for aborted: Bool
  for +disk_at: Nat
  for gap: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, True{}, True{}, Nat.add(disk_at, Nat.add(1n, gap)), disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}
def real_from_rattle_refresh_probed_newer_beats_disk(proved, allow_network, aborted, disk_at, gap):
  from_rattle_refresh_probed_newer_beats_disk(real_ops(), proved, allow_network, aborted, disk_at, gap)

law real_to_rattle_refresh_probed_newer_beats_disk:
  for given: @allow_network: Bool -> @aborted: Bool -> @+disk_at: Nat -> @gap: Nat -> {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, True{}, True{}, Nat.add(disk_at, Nat.add(1n, gap)), disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_probed_newer_beats_disk(), Nil{}, False{})
def real_to_rattle_refresh_probed_newer_beats_disk(given):
  to_rattle_refresh_probed_newer_beats_disk(real_ops(), allow_network => aborted => disk_at => gap => given(allow_network, aborted, disk_at, gap))

# --- refresh_stale_disk_uses_matching_probed ---
def rt_refresh_stale_disk_uses_matching_probed() -> RtLaw:
  RtLaw{"refresh_stale_disk_uses_matching_probed", None{}, LFor{["allow_network", "aborted"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"false"}}, Nm{"allow_network"}}, Nm{"aborted"}}, Nm{"RunProbe"}}, Nm{"true"}}, Nm{"true"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshUseProbed"}}}}}}

law text_rt_refresh_stale_disk_uses_matching_probed:
  {show_rt(rt_refresh_stale_disk_uses_matching_probed()) == law_text(laws_in(laws_rt()), "refresh_stale_disk_uses_matching_probed") : String}
def text_rt_refresh_stale_disk_uses_matching_probed():
  {==}

law reads_rt_refresh_stale_disk_uses_matching_probed:
  {is_rt_law(rt_refresh_stale_disk_uses_matching_probed()) == True{} : Bool}
def reads_rt_refresh_stale_disk_uses_matching_probed():
  {==}

def bend_refresh_stale_disk_uses_matching_probed() -> BendLaw:
  BendLaw{"refresh_stale_disk_uses_matching_probed", BLawForVal{BQ1{}, "allow_network", "Bool", BLawForVal{BQ1{}, "aborted", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"allow_network"}, BTMore{Sp{1n}, BVar{"aborted"}, BTMore{Sp{1n}, BCon{"K.RunProbe", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshUseProbed", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}

law text_bend_refresh_stale_disk_uses_matching_probed:
  {show_bend(bend_refresh_stale_disk_uses_matching_probed()) == "law refresh_stale_disk_uses_matching_probed:\n  for allow_network: Bool\n  for aborted: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.RunProbe{}, True{}, True{}, probed_at, disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_stale_disk_uses_matching_probed():
  {==}

law reads_bend_refresh_stale_disk_uses_matching_probed:
  {is_bend_law(bend_refresh_stale_disk_uses_matching_probed()) == True{} : Bool}
def reads_bend_refresh_stale_disk_uses_matching_probed():
  {==}

law from_rattle_refresh_stale_disk_uses_matching_probed:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_stale_disk_uses_matching_probed(), Nil{}, True{})
  says_bend(ops, bend_refresh_stale_disk_uses_matching_probed(), False{})
def from_rattle_refresh_stale_disk_uses_matching_probed(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_refresh_stale_disk_uses_matching_probed:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_stale_disk_uses_matching_probed(), True{})
  says_rt(ops, rt_refresh_stale_disk_uses_matching_probed(), Nil{}, False{})
def to_rattle_refresh_stale_disk_uses_matching_probed(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_refresh_stale_disk_uses_matching_probed:
  for proved: says_rt(real_ops(), rt_refresh_stale_disk_uses_matching_probed(), Nil{}, True{})
  for allow_network: Bool
  for aborted: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.RunProbe{}, True{}, True{}, probed_at, disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}
def real_from_rattle_refresh_stale_disk_uses_matching_probed(proved, allow_network, aborted, probed_at, disk_at):
  from_rattle_refresh_stale_disk_uses_matching_probed(real_ops(), proved, allow_network, aborted, probed_at, disk_at)

law real_to_rattle_refresh_stale_disk_uses_matching_probed:
  for given: @allow_network: Bool -> @aborted: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.RunProbe{}, True{}, True{}, probed_at, disk_at) == K.RefreshUseProbed{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_stale_disk_uses_matching_probed(), Nil{}, False{})
def real_to_rattle_refresh_stale_disk_uses_matching_probed(given):
  to_rattle_refresh_stale_disk_uses_matching_probed(real_ops(), allow_network => aborted => probed_at => disk_at => given(allow_network, aborted, probed_at, disk_at))

# --- refresh_valid_disk_without_probed_uses_disk ---
def rt_refresh_valid_disk_without_probed_uses_disk() -> RtLaw:
  RtLaw{"refresh_valid_disk_without_probed_uses_disk", None{}, LFor{["allow_network", "aborted", "probed_meta"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"false"}}, Nm{"allow_network"}}, Nm{"aborted"}}, Nm{"UseCached"}}, Nm{"false"}}, Nm{"probed_meta"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshUseDisk"}}}}}}

law text_rt_refresh_valid_disk_without_probed_uses_disk:
  {show_rt(rt_refresh_valid_disk_without_probed_uses_disk()) == law_text(laws_in(laws_rt()), "refresh_valid_disk_without_probed_uses_disk") : String}
def text_rt_refresh_valid_disk_without_probed_uses_disk():
  {==}

law reads_rt_refresh_valid_disk_without_probed_uses_disk:
  {is_rt_law(rt_refresh_valid_disk_without_probed_uses_disk()) == True{} : Bool}
def reads_rt_refresh_valid_disk_without_probed_uses_disk():
  {==}

def bend_refresh_valid_disk_without_probed_uses_disk() -> BendLaw:
  BendLaw{"refresh_valid_disk_without_probed_uses_disk", BLawForVal{BQ1{}, "allow_network", "Bool", BLawForVal{BQ1{}, "aborted", "Bool", BLawForVal{BQ1{}, "probed_meta", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"allow_network"}, BTMore{Sp{1n}, BVar{"aborted"}, BTMore{Sp{1n}, BCon{"K.UseCached", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"probed_meta"}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshUseDisk", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}}}

law text_bend_refresh_valid_disk_without_probed_uses_disk:
  {show_bend(bend_refresh_valid_disk_without_probed_uses_disk()) == "law refresh_valid_disk_without_probed_uses_disk:\n  for allow_network: Bool\n  for aborted: Bool\n  for probed_meta: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, False{}, probed_meta, probed_at, disk_at) == K.RefreshUseDisk{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_valid_disk_without_probed_uses_disk():
  {==}

law reads_bend_refresh_valid_disk_without_probed_uses_disk:
  {is_bend_law(bend_refresh_valid_disk_without_probed_uses_disk()) == True{} : Bool}
def reads_bend_refresh_valid_disk_without_probed_uses_disk():
  {==}

law from_rattle_refresh_valid_disk_without_probed_uses_disk:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_valid_disk_without_probed_uses_disk(), Nil{}, True{})
  says_bend(ops, bend_refresh_valid_disk_without_probed_uses_disk(), False{})
def from_rattle_refresh_valid_disk_without_probed_uses_disk(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_refresh_valid_disk_without_probed_uses_disk:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_valid_disk_without_probed_uses_disk(), True{})
  says_rt(ops, rt_refresh_valid_disk_without_probed_uses_disk(), Nil{}, False{})
def to_rattle_refresh_valid_disk_without_probed_uses_disk(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_refresh_valid_disk_without_probed_uses_disk:
  for proved: says_rt(real_ops(), rt_refresh_valid_disk_without_probed_uses_disk(), Nil{}, True{})
  for allow_network: Bool
  for aborted: Bool
  for probed_meta: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, False{}, probed_meta, probed_at, disk_at) == K.RefreshUseDisk{} : K.ModelRefreshSource}
def real_from_rattle_refresh_valid_disk_without_probed_uses_disk(proved, allow_network, aborted, probed_meta, probed_at, disk_at):
  from_rattle_refresh_valid_disk_without_probed_uses_disk(real_ops(), proved, allow_network, aborted, probed_meta, probed_at, disk_at)

law real_to_rattle_refresh_valid_disk_without_probed_uses_disk:
  for given: @allow_network: Bool -> @aborted: Bool -> @probed_meta: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(True{}, False{}, allow_network, aborted, K.UseCached{}, False{}, probed_meta, probed_at, disk_at) == K.RefreshUseDisk{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_valid_disk_without_probed_uses_disk(), Nil{}, False{})
def real_to_rattle_refresh_valid_disk_without_probed_uses_disk(given):
  to_rattle_refresh_valid_disk_without_probed_uses_disk(real_ops(), allow_network => aborted => probed_meta => probed_at => disk_at => given(allow_network, aborted, probed_meta, probed_at, disk_at))

# --- refresh_stale_disk_mismatched_probe_runs_probe ---
def rt_refresh_stale_disk_mismatched_probe_runs_probe() -> RtLaw:
  RtLaw{"refresh_stale_disk_mismatched_probe_runs_probe", None{}, LFor{["probed_ok"], "Bool", LFor{["probed_at", "disk_at"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"decide_model_refresh_source"}, Nm{"true"}}, Nm{"false"}}, Nm{"true"}}, Nm{"false"}}, Nm{"RunProbe"}}, Nm{"probed_ok"}}, Nm{"false"}}, Nm{"probed_at"}}, Nm{"disk_at"}}, Nm{"RefreshRunProbe"}}}}}}

law text_rt_refresh_stale_disk_mismatched_probe_runs_probe:
  {show_rt(rt_refresh_stale_disk_mismatched_probe_runs_probe()) == law_text(laws_in(laws_rt()), "refresh_stale_disk_mismatched_probe_runs_probe") : String}
def text_rt_refresh_stale_disk_mismatched_probe_runs_probe():
  {==}

law reads_rt_refresh_stale_disk_mismatched_probe_runs_probe:
  {is_rt_law(rt_refresh_stale_disk_mismatched_probe_runs_probe()) == True{} : Bool}
def reads_rt_refresh_stale_disk_mismatched_probe_runs_probe():
  {==}

def bend_refresh_stale_disk_mismatched_probe_runs_probe() -> BendLaw:
  BendLaw{"refresh_stale_disk_mismatched_probe_runs_probe", BLawForVal{BQ1{}, "probed_ok", "Bool", BLawForVal{BQ1{}, "probed_at", "Nat", BLawForVal{BQ1{}, "disk_at", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.decide_model_refresh_source", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"K.RunProbe", BTNil{}}, BTMore{Sp{1n}, BVar{"probed_ok"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"probed_at"}, BTOne{Sp{1n}, BVar{"disk_at"}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.RefreshRunProbe", BTNil{}}, Sp{1n}, Sp{1n}, "K.ModelRefreshSource", Em{}}}}}}}

law text_bend_refresh_stale_disk_mismatched_probe_runs_probe:
  {show_bend(bend_refresh_stale_disk_mismatched_probe_runs_probe()) == "law refresh_stale_disk_mismatched_probe_runs_probe:\n  for probed_ok: Bool\n  for probed_at: Nat\n  for disk_at: Nat\n  {K.decide_model_refresh_source(True{}, False{}, True{}, False{}, K.RunProbe{}, probed_ok, False{}, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}" : String}
def text_bend_refresh_stale_disk_mismatched_probe_runs_probe():
  {==}

law reads_bend_refresh_stale_disk_mismatched_probe_runs_probe:
  {is_bend_law(bend_refresh_stale_disk_mismatched_probe_runs_probe()) == True{} : Bool}
def reads_bend_refresh_stale_disk_mismatched_probe_runs_probe():
  {==}

law from_rattle_refresh_stale_disk_mismatched_probe_runs_probe:
  for +ops: Ops
  for proved: says_rt(ops, rt_refresh_stale_disk_mismatched_probe_runs_probe(), Nil{}, True{})
  says_bend(ops, bend_refresh_stale_disk_mismatched_probe_runs_probe(), False{})
def from_rattle_refresh_stale_disk_mismatched_probe_runs_probe(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_refresh_stale_disk_mismatched_probe_runs_probe:
  for +ops: Ops
  for given: says_bend(ops, bend_refresh_stale_disk_mismatched_probe_runs_probe(), True{})
  says_rt(ops, rt_refresh_stale_disk_mismatched_probe_runs_probe(), Nil{}, False{})
def to_rattle_refresh_stale_disk_mismatched_probe_runs_probe(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_refresh_stale_disk_mismatched_probe_runs_probe:
  for proved: says_rt(real_ops(), rt_refresh_stale_disk_mismatched_probe_runs_probe(), Nil{}, True{})
  for probed_ok: Bool
  for probed_at: Nat
  for disk_at: Nat
  {K.decide_model_refresh_source(True{}, False{}, True{}, False{}, K.RunProbe{}, probed_ok, False{}, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}
def real_from_rattle_refresh_stale_disk_mismatched_probe_runs_probe(proved, probed_ok, probed_at, disk_at):
  from_rattle_refresh_stale_disk_mismatched_probe_runs_probe(real_ops(), proved, probed_ok, probed_at, disk_at)

law real_to_rattle_refresh_stale_disk_mismatched_probe_runs_probe:
  for given: @probed_ok: Bool -> @probed_at: Nat -> @disk_at: Nat -> {K.decide_model_refresh_source(True{}, False{}, True{}, False{}, K.RunProbe{}, probed_ok, False{}, probed_at, disk_at) == K.RefreshRunProbe{} : K.ModelRefreshSource}
  says_rt(real_ops(), rt_refresh_stale_disk_mismatched_probe_runs_probe(), Nil{}, False{})
def real_to_rattle_refresh_stale_disk_mismatched_probe_runs_probe(given):
  to_rattle_refresh_stale_disk_mismatched_probe_runs_probe(real_ops(), probed_ok => probed_at => disk_at => given(probed_ok, probed_at, disk_at))

