import Base
import ./Original.bend as K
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
    SData{DataDecl{"EnvLane", [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}]}},
    SOther{""},
    SData{DataDecl{"EnvVarClass", [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}]}},
    SOther{""},
    SData{DataDecl{"ValState", [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}]}},
    SOther{""},
    SData{DataDecl{"EnvKeep", [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}]}},
    SOther{""},
    SData{DataDecl{"HostOs", [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}]}},
    SOther{""},
    SData{DataDecl{"RuntimeDirAction", [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}]}},
    SOther{""},
    SData{DataDecl{"DbusAction", [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}]}},
    SOther{""},
    SOther{"unfoldable pub filter_env_var : EnvLane → EnvVarClass → ValState → EnvKeep"},
    SOther{"filter_env_var lane cls val = (elim (lane) [ LaneGeminiKey ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGcpPlatform ↦ DropVar ]) | LaneAgentPlatform ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) ]) | LaneSub ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) | LaneOauth ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) ])"},
    SOther{""},
    SOther{"unfoldable pub resolve_linux_runtime_dir : HostOs → ValState → Bool → Bool → RuntimeDirAction"},
    SOther{"resolve_linux_runtime_dir os current has_uid run_user_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepRuntimeDir | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) ]) | OsDarwin ↦ LeaveRuntimeDirUnset | OsWin32 ↦ LeaveRuntimeDirUnset ])"},
    SOther{""},
    SOther{"unfoldable pub resolve_linux_dbus : HostOs → ValState → Bool → Bool → DbusAction"},
    SOther{"resolve_linux_dbus os current has_uid bus_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepDbus | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) ]) | OsDarwin ↦ LeaveDbusUnset | OsWin32 ↦ LeaveDbusUnset ])"},
    SOther{""},
    SOther{"abbrev pub missing_one : Bool → ℕ"},
    SOther{"missing_one present = (elim (present) [ true ↦ 0 | false ↦ 1 ])"},
    SOther{""},
    SOther{"unfoldable pub loopback_append_count : Bool → Bool → Bool → ℕ"},
    SOther{"loopback_append_count has_localhost has_ipv4 has_ipv6 = (((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))"},
    SOther{""},
    SOther{"abbrev pub loopback_append_count_fits : Bool → Bool → Bool → Bool"},
    SOther{"loopback_append_count_fits has_localhost has_ipv4 has_ipv6 = (((ltb ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))) (18446744073709551616))) && ((ltb ((((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))) (18446744073709551616))))"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data EnvLane : Type 0 where", "  LaneSub : EnvLane", "  LaneGeminiKey : EnvLane", "  LaneAgentPlatform : EnvLane", "  LaneOauth : EnvLane", "", "pub data EnvVarClass : Type 0 where", "  VarAllowlisted : EnvVarClass", "  VarCaCert : EnvVarClass", "  VarGeminiKey : EnvVarClass", "  VarGcpPlatform : EnvVarClass", "  VarForbidden : EnvVarClass", "", "pub data ValState : Type 0 where", "  ValAbsent : ValState", "  ValEmpty : ValState", "  ValNonEmpty : ValState", "", "pub data EnvKeep : Type 0 where", "  DropVar : EnvKeep", "  KeepVar : EnvKeep", "", "pub data HostOs : Type 0 where", "  OsLinux : HostOs", "  OsDarwin : HostOs", "  OsWin32 : HostOs", "", "pub data RuntimeDirAction : Type 0 where", "  KeepRuntimeDir : RuntimeDirAction", "  UseRunUserUid : RuntimeDirAction", "  LeaveRuntimeDirUnset : RuntimeDirAction", "", "pub data DbusAction : Type 0 where", "  KeepDbus : DbusAction", "  UseRunUserBus : DbusAction", "  LeaveDbusUnset : DbusAction", "", "unfoldable pub filter_env_var : EnvLane → EnvVarClass → ValState → EnvKeep", "filter_env_var lane cls val = (elim (lane) [ LaneGeminiKey ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGcpPlatform ↦ DropVar ]) | LaneAgentPlatform ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) ]) | LaneSub ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) | LaneOauth ↦ (elim (cls) [ VarForbidden ↦ DropVar | VarAllowlisted ↦ (elim (val) [ ValAbsent ↦ DropVar | ValEmpty ↦ KeepVar | ValNonEmpty ↦ KeepVar ]) | VarCaCert ↦ (elim (val) [ ValNonEmpty ↦ KeepVar | ValAbsent ↦ DropVar | ValEmpty ↦ DropVar ]) | VarGeminiKey ↦ DropVar | VarGcpPlatform ↦ DropVar ]) ])", "", "unfoldable pub resolve_linux_runtime_dir : HostOs → ValState → Bool → Bool → RuntimeDirAction", "resolve_linux_runtime_dir os current has_uid run_user_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepRuntimeDir | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (run_user_exists) [ true ↦ UseRunUserUid | false ↦ LeaveRuntimeDirUnset ]) | false ↦ LeaveRuntimeDirUnset ]) ]) | OsDarwin ↦ LeaveRuntimeDirUnset | OsWin32 ↦ LeaveRuntimeDirUnset ])", "", "unfoldable pub resolve_linux_dbus : HostOs → ValState → Bool → Bool → DbusAction", "resolve_linux_dbus os current has_uid bus_exists = (elim (os) [ OsLinux ↦ (elim (current) [ ValNonEmpty ↦ KeepDbus | ValAbsent ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) | ValEmpty ↦ (elim (has_uid) [ true ↦ (elim (bus_exists) [ true ↦ UseRunUserBus | false ↦ LeaveDbusUnset ]) | false ↦ LeaveDbusUnset ]) ]) | OsDarwin ↦ LeaveDbusUnset | OsWin32 ↦ LeaveDbusUnset ])", "", "abbrev pub missing_one : Bool → ℕ", "missing_one present = (elim (present) [ true ↦ 0 | false ↦ 1 ])", "", "unfoldable pub loopback_append_count : Bool → Bool → Bool → ℕ", "loopback_append_count has_localhost has_ipv4 has_ipv6 = (((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))", "", "abbrev pub loopback_append_count_fits : Bool → Bool → Bool → Bool", "loopback_append_count_fits has_localhost has_ipv4 has_ipv6 = (((ltb ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))) (18446744073709551616))) && ((ltb ((((missing_one (has_localhost))) + ((((missing_one (has_ipv4))) + ((missing_one (has_ipv6))))))) (18446744073709551616))))"] : List<&2, String>}:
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
    Note{"// `leb a b` is true when a ≤ b."},
    Note{""},
    Specs{"senpi_env", [["DropVar", "EnvLane", "EnvVarClass", "KeepVar", "LaneAgentPlatform", "LaneGeminiKey"], ["LaneOauth", "LaneSub", "LeaveDbusUnset", "OsDarwin", "OsLinux", "OsWin32"], ["UseRunUserUid", "ValAbsent", "ValEmpty", "ValNonEmpty", "ValState", "VarCaCert"], ["VarForbidden", "VarGcpPlatform", "VarGeminiKey", "filter_env_var"], ["loopback_append_count", "resolve_linux_dbus", "resolve_linux_runtime_dir"]]},
    Has{KLaw{[], "forbidden_always_dropped", None{}, ["", "        (lane : EnvLane) → (val : ValState) →", "        filter_env_var lane VarForbidden val ≡ DropVar", "    "]}},
    Has{KLaw{[], "sub_drops_gemini_key", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneSub VarGeminiKey val ≡ DropVar", "    "]}},
    Has{KLaw{[], "sub_drops_gcp", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneSub VarGcpPlatform val ≡ DropVar", "    "]}},
    Has{KLaw{[], "gemini_drops_gcp", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneGeminiKey VarGcpPlatform val ≡ DropVar", "    "]}},
    Has{KLaw{[], "gcp_drops_gemini", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneAgentPlatform VarGeminiKey val ≡ DropVar", "    "]}},
    Has{KLaw{[], "empty_ca_dropped", None{}, ["", "        (lane : EnvLane) →", "        filter_env_var lane VarCaCert ValEmpty ≡ DropVar", "    "]}},
    Has{KLaw{[], "nonempty_ca_kept", None{}, ["", "        (lane : EnvLane) →", "        filter_env_var lane VarCaCert ValNonEmpty ≡ KeepVar", "    "]}},
    Has{KLaw{[], "empty_gemini_auth_dropped", None{}, ["", "        (lane : EnvLane) →", "        filter_env_var lane VarGeminiKey ValEmpty ≡ DropVar", "    "]}},
    Has{KLaw{[], "empty_gcp_auth_dropped", None{}, ["", "        (lane : EnvLane) →", "        filter_env_var lane VarGcpPlatform ValEmpty ≡ DropVar", "    "]}},
    Has{KLaw{[], "absent_always_dropped", None{}, ["", "        (lane : EnvLane) → (cls : EnvVarClass) →", "        filter_env_var lane cls ValAbsent ≡ DropVar", "    "]}},
    Has{KLaw{[], "empty_xdg_uses_run_user", None{}, ["", "        resolve_linux_runtime_dir OsLinux ValEmpty true true ≡ UseRunUserUid", "    "]}},
    Has{KLaw{[], "non_linux_darwin_no_dbus_fallback", None{}, ["", "        (cur : ValState) → (has_uid bus_exists : Bool) →", "        resolve_linux_dbus OsDarwin cur has_uid bus_exists ≡ LeaveDbusUnset", "    "]}},
    Has{KLaw{[], "non_linux_win32_no_dbus_fallback", None{}, ["", "        (cur : ValState) → (has_uid bus_exists : Bool) →", "        resolve_linux_dbus OsWin32 cur has_uid bus_exists ≡ LeaveDbusUnset", "    "]}},
    Has{KLaw{[], "loopback_append_bounded", None{}, ["", "        (h1 h2 h3 : Bool) →", "        leb (loopback_append_count h1 h2 h3) 3 ≡ true", "    "]}},
    Has{KLaw{[], "oauth_drops_gemini_key", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneOauth VarGeminiKey val ≡ DropVar", "    "]}},
    Has{KLaw{[], "oauth_drops_gcp", None{}, ["", "        (val : ValState) →", "        filter_env_var LaneOauth VarGcpPlatform val ≡ DropVar", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "// `leb a b` is true when a ≤ b.", "", "ghost {", "    from Rattle.senpi_env.specs use", "        DropVar, EnvLane, EnvVarClass, KeepVar, LaneAgentPlatform, LaneGeminiKey,", "        LaneOauth, LaneSub, LeaveDbusUnset, OsDarwin, OsLinux, OsWin32,", "        UseRunUserUid, ValAbsent, ValEmpty, ValNonEmpty, ValState, VarCaCert,", "        VarForbidden, VarGcpPlatform, VarGeminiKey, filter_env_var,", "        loopback_append_count, resolve_linux_dbus, resolve_linux_runtime_dir", "};", "", "#[total]", "pub fn forbidden_always_dropped()", "    ensures {", "        (lane : EnvLane) → (val : ValState) →", "        filter_env_var lane VarForbidden val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn sub_drops_gemini_key()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneSub VarGeminiKey val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn sub_drops_gcp()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneSub VarGcpPlatform val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn gemini_drops_gcp()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneGeminiKey VarGcpPlatform val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn gcp_drops_gemini()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneAgentPlatform VarGeminiKey val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn empty_ca_dropped()", "    ensures {", "        (lane : EnvLane) →", "        filter_env_var lane VarCaCert ValEmpty ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn nonempty_ca_kept()", "    ensures {", "        (lane : EnvLane) →", "        filter_env_var lane VarCaCert ValNonEmpty ≡ KeepVar", "    }", "{}", "", "#[total]", "pub fn empty_gemini_auth_dropped()", "    ensures {", "        (lane : EnvLane) →", "        filter_env_var lane VarGeminiKey ValEmpty ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn empty_gcp_auth_dropped()", "    ensures {", "        (lane : EnvLane) →", "        filter_env_var lane VarGcpPlatform ValEmpty ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn absent_always_dropped()", "    ensures {", "        (lane : EnvLane) → (cls : EnvVarClass) →", "        filter_env_var lane cls ValAbsent ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn empty_xdg_uses_run_user()", "    ensures {", "        resolve_linux_runtime_dir OsLinux ValEmpty true true ≡ UseRunUserUid", "    }", "{}", "", "#[total]", "pub fn non_linux_darwin_no_dbus_fallback()", "    ensures {", "        (cur : ValState) → (has_uid bus_exists : Bool) →", "        resolve_linux_dbus OsDarwin cur has_uid bus_exists ≡ LeaveDbusUnset", "    }", "{}", "", "#[total]", "pub fn non_linux_win32_no_dbus_fallback()", "    ensures {", "        (cur : ValState) → (has_uid bus_exists : Bool) →", "        resolve_linux_dbus OsWin32 cur has_uid bus_exists ≡ LeaveDbusUnset", "    }", "{}", "", "#[total]", "pub fn loopback_append_bounded()", "    ensures {", "        (h1 h2 h3 : Bool) →", "        leb (loopback_append_count h1 h2 h3) 3 ≡ true", "    }", "{}", "", "#[total]", "pub fn oauth_drops_gemini_key()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneOauth VarGeminiKey val ≡ DropVar", "    }", "{}", "", "#[total]", "pub fn oauth_drops_gcp()", "    ensures {", "        (val : ValState) →", "        filter_env_var LaneOauth VarGcpPlatform val ≡ DropVar", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  laws_rt_0()

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_env") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["forbidden_always_dropped", "sub_drops_gemini_key", "sub_drops_gcp", "gemini_drops_gcp", "gcp_drops_gemini", "empty_ca_dropped", "nonempty_ca_kept", "empty_gemini_auth_dropped", "empty_gcp_auth_dropped", "absent_always_dropped", "empty_xdg_uses_run_user", "non_linux_darwin_no_dbus_fallback", "non_linux_win32_no_dbus_fallback", "loopback_append_bounded", "oauth_drops_gemini_key", "oauth_drops_gcp"] : List<&2, String>}:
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
    -f_filter_env_var: K.EnvLane -> K.EnvVarClass -> K.ValState -> K.EnvKeep,
    -f_loopback_append_count: Bool -> Bool -> Bool -> Nat,
    -f_resolve_linux_dbus: K.HostOs -> K.ValState -> Bool -> Bool -> K.DbusAction,
    -f_resolve_linux_runtime_dir: K.HostOs -> K.ValState -> Bool -> Bool -> K.RuntimeDirAction
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => K.filter_env_var(v0, v1, v2), v0 => v1 => v2 => K.loopback_append_count(v0, v1, v2), v0 => v1 => v2 => v3 => K.resolve_linux_dbus(v0, v1, v2, v3), v0 => v1 => v2 => v3 => K.resolve_linux_runtime_dir(v0, v1, v2, v3)}
  }

def AddOne_g(gg: OpsG0) -> Type:
  match gg:
    case OpsG0{_, _, _, _, _, _, add, _}: @-n: Nat -> {add(n, 1n) == 1n+n : Nat}

def AddOne(ops: Ops) -> Type:
  match ops:
    case Ops{gg, _}: AddOne_g(gg)

type Ty is Data:
  Bad{}
  Num{}
  Boo{}
  T_DbusAction{}
  T_EnvKeep{}
  T_EnvLane{}
  T_EnvVarClass{}
  T_HostOs{}
  T_RuntimeDirAction{}
  T_ValState{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_DbusAction{}: K.DbusAction
    case T_EnvKeep{}: K.EnvKeep
    case T_EnvLane{}: K.EnvLane
    case T_EnvVarClass{}: K.EnvVarClass
    case T_HostOs{}: K.HostOs
    case T_RuntimeDirAction{}: K.RuntimeDirAction
    case T_ValState{}: K.ValState

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_DbusAction{}: "DbusAction"
    case T_EnvKeep{}: "EnvKeep"
    case T_EnvLane{}: "EnvLane"
    case T_EnvVarClass{}: "EnvVarClass"
    case T_HostOs{}: "HostOs"
    case T_RuntimeDirAction{}: "RuntimeDirAction"
    case T_ValState{}: "ValState"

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

def rt_type_of_go_7(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 76), Bool.pick(Ty, U32.is_eq(c, 75), Bool.pick(Ty, String.eq(r, "eep"), T_EnvKeep{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 86), Bool.pick(Ty, U32.is_eq(c, 76), Bool.pick(Ty, String.eq(r, "ane"), T_EnvLane{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 86), Bool.pick(Ty, String.eq(r, "arClass"), T_EnvVarClass{}, Bad{}), Bad{})))

def rt_type_of_n_6(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_7(c, r)

def rt_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 118), rt_type_of_n_6(r), Bad{})

def rt_type_of_n_4(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_5(c, r)

def rt_type_of_go_3(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 110), rt_type_of_n_4(r), Bad{})

def rt_type_of_n_2(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_3(c, r)

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_lt(c, 68), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "ool"), Boo{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "busAction"), T_DbusAction{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), rt_type_of_n_2(r), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 86), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_eq(c, 72), Bool.pick(Ty, String.eq(r, "ostOs"), T_HostOs{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 82), Bool.pick(Ty, String.eq(r, "untimeDirAction"), T_RuntimeDirAction{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 86), Bool.pick(Ty, String.eq(r, "alState"), T_ValState{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{}))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_go_11(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 76), Bool.pick(Ty, U32.is_eq(c, 75), Bool.pick(Ty, String.eq(r, "eep"), T_EnvKeep{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 86), Bool.pick(Ty, U32.is_eq(c, 76), Bool.pick(Ty, String.eq(r, "ane"), T_EnvLane{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 86), Bool.pick(Ty, String.eq(r, "arClass"), T_EnvVarClass{}, Bad{}), Bad{})))

def bend_type_of_n_10(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_11(c, r)

def bend_type_of_go_9(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 118), bend_type_of_n_10(r), Bad{})

def bend_type_of_n_8(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_9(c, r)

def bend_type_of_go_7(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_eq(c, 110), bend_type_of_n_8(r), Bad{})

def bend_type_of_n_6(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: bend_type_of_go_7(c, r)

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_eq(c, 68), Bool.pick(Ty, String.eq(r, "busAction"), T_DbusAction{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 69), bend_type_of_n_6(r), Bad{})), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_eq(c, 72), Bool.pick(Ty, String.eq(r, "ostOs"), T_HostOs{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 86), Bool.pick(Ty, U32.is_eq(c, 82), Bool.pick(Ty, String.eq(r, "untimeDirAction"), T_RuntimeDirAction{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 86), Bool.pick(Ty, String.eq(r, "alState"), T_ValState{}, Bad{}), Bad{}))))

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

def same_T_DbusAction(-ops: Ops, loose: Bool, -x: K.DbusAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DbusAction{}, y}: {x == y : K.DbusAction}
    case _: bad_prop(loose)

def same_T_EnvKeep(-ops: Ops, loose: Bool, -x: K.EnvKeep, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvKeep{}, y}: {x == y : K.EnvKeep}
    case _: bad_prop(loose)

def same_T_EnvLane(-ops: Ops, loose: Bool, -x: K.EnvLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvLane{}, y}: {x == y : K.EnvLane}
    case _: bad_prop(loose)

def same_T_EnvVarClass(-ops: Ops, loose: Bool, -x: K.EnvVarClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvVarClass{}, y}: {x == y : K.EnvVarClass}
    case _: bad_prop(loose)

def same_T_HostOs(-ops: Ops, loose: Bool, -x: K.HostOs, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HostOs{}, y}: {x == y : K.HostOs}
    case _: bad_prop(loose)

def same_T_RuntimeDirAction(-ops: Ops, loose: Bool, -x: K.RuntimeDirAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_RuntimeDirAction{}, y}: {x == y : K.RuntimeDirAction}
    case _: bad_prop(loose)

def same_T_ValState(-ops: Ops, loose: Bool, -x: K.ValState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ValState{}, y}: {x == y : K.ValState}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_DbusAction{}, x}: same_T_DbusAction(ops, loose, x, v)
    case Val{T_EnvKeep{}, x}: same_T_EnvKeep(ops, loose, x, v)
    case Val{T_EnvLane{}, x}: same_T_EnvLane(ops, loose, x, v)
    case Val{T_EnvVarClass{}, x}: same_T_EnvVarClass(ops, loose, x, v)
    case Val{T_HostOs{}, x}: same_T_HostOs(ops, loose, x, v)
    case Val{T_RuntimeDirAction{}, x}: same_T_RuntimeDirAction(ops, loose, x, v)
    case Val{T_ValState{}, x}: same_T_ValState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_DbusAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DbusAction{}, x}: same_T_DbusAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_EnvKeep(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvKeep{}, x}: same_T_EnvKeep(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_EnvLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvLane{}, x}: same_T_EnvLane(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_EnvVarClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvVarClass{}, x}: same_T_EnvVarClass(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_HostOs(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HostOs{}, x}: same_T_HostOs(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_RuntimeDirAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_RuntimeDirAction{}, x}: same_T_RuntimeDirAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ValState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ValState{}, x}: same_T_ValState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_DbusAction{}: same_at_T_DbusAction(ops, loose, u, v)
    case T_EnvKeep{}: same_at_T_EnvKeep(ops, loose, u, v)
    case T_EnvLane{}: same_at_T_EnvLane(ops, loose, u, v)
    case T_EnvVarClass{}: same_at_T_EnvVarClass(ops, loose, u, v)
    case T_HostOs{}: same_at_T_HostOs(ops, loose, u, v)
    case T_RuntimeDirAction{}: same_at_T_RuntimeDirAction(ops, loose, u, v)
    case T_ValState{}: same_at_T_ValState(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_DbusAction(-ops: Ops, loose: Bool, -x: K.DbusAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_DbusAction{}, y}: {x != y : K.DbusAction}
    case _: bad_prop(loose)

def diff_T_EnvKeep(-ops: Ops, loose: Bool, -x: K.EnvKeep, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvKeep{}, y}: {x != y : K.EnvKeep}
    case _: bad_prop(loose)

def diff_T_EnvLane(-ops: Ops, loose: Bool, -x: K.EnvLane, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvLane{}, y}: {x != y : K.EnvLane}
    case _: bad_prop(loose)

def diff_T_EnvVarClass(-ops: Ops, loose: Bool, -x: K.EnvVarClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_EnvVarClass{}, y}: {x != y : K.EnvVarClass}
    case _: bad_prop(loose)

def diff_T_HostOs(-ops: Ops, loose: Bool, -x: K.HostOs, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HostOs{}, y}: {x != y : K.HostOs}
    case _: bad_prop(loose)

def diff_T_RuntimeDirAction(-ops: Ops, loose: Bool, -x: K.RuntimeDirAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_RuntimeDirAction{}, y}: {x != y : K.RuntimeDirAction}
    case _: bad_prop(loose)

def diff_T_ValState(-ops: Ops, loose: Bool, -x: K.ValState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ValState{}, y}: {x != y : K.ValState}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_DbusAction{}, x}: diff_T_DbusAction(ops, loose, x, v)
    case Val{T_EnvKeep{}, x}: diff_T_EnvKeep(ops, loose, x, v)
    case Val{T_EnvLane{}, x}: diff_T_EnvLane(ops, loose, x, v)
    case Val{T_EnvVarClass{}, x}: diff_T_EnvVarClass(ops, loose, x, v)
    case Val{T_HostOs{}, x}: diff_T_HostOs(ops, loose, x, v)
    case Val{T_RuntimeDirAction{}, x}: diff_T_RuntimeDirAction(ops, loose, x, v)
    case Val{T_ValState{}, x}: diff_T_ValState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_DbusAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_DbusAction{}, x}: diff_T_DbusAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_EnvKeep(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvKeep{}, x}: diff_T_EnvKeep(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_EnvLane(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvLane{}, x}: diff_T_EnvLane(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_EnvVarClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_EnvVarClass{}, x}: diff_T_EnvVarClass(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_HostOs(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HostOs{}, x}: diff_T_HostOs(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_RuntimeDirAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_RuntimeDirAction{}, x}: diff_T_RuntimeDirAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ValState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ValState{}, x}: diff_T_ValState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_DbusAction{}: diff_at_T_DbusAction(ops, loose, u, v)
    case T_EnvKeep{}: diff_at_T_EnvKeep(ops, loose, u, v)
    case T_EnvLane{}: diff_at_T_EnvLane(ops, loose, u, v)
    case T_EnvVarClass{}: diff_at_T_EnvVarClass(ops, loose, u, v)
    case T_HostOs{}: diff_at_T_HostOs(ops, loose, u, v)
    case T_RuntimeDirAction{}: diff_at_T_RuntimeDirAction(ops, loose, u, v)
    case T_ValState{}: diff_at_T_ValState(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_KeepDbus(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.KeepDbus{}}
    case _: bad(ops)

def c_UseRunUserBus(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.UseRunUserBus{}}
    case _: bad(ops)

def c_LeaveDbusUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.LeaveDbusUnset{}}
    case _: bad(ops)

def c_DropVar(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvKeep{}, K.DropVar{}}
    case _: bad(ops)

def c_KeepVar(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvKeep{}, K.KeepVar{}}
    case _: bad(ops)

def c_LaneSub(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneSub{}}
    case _: bad(ops)

def c_LaneGeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneGeminiKey{}}
    case _: bad(ops)

def c_LaneAgentPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneAgentPlatform{}}
    case _: bad(ops)

def c_LaneOauth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneOauth{}}
    case _: bad(ops)

def c_VarAllowlisted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarAllowlisted{}}
    case _: bad(ops)

def c_VarCaCert(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarCaCert{}}
    case _: bad(ops)

def c_VarGeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarGeminiKey{}}
    case _: bad(ops)

def c_VarGcpPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarGcpPlatform{}}
    case _: bad(ops)

def c_VarForbidden(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarForbidden{}}
    case _: bad(ops)

def c_OsLinux(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsLinux{}}
    case _: bad(ops)

def c_OsDarwin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsDarwin{}}
    case _: bad(ops)

def c_OsWin32(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsWin32{}}
    case _: bad(ops)

def c_KeepRuntimeDir(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.KeepRuntimeDir{}}
    case _: bad(ops)

def c_UseRunUserUid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.UseRunUserUid{}}
    case _: bad(ops)

def c_LeaveRuntimeDirUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.LeaveRuntimeDirUnset{}}
    case _: bad(ops)

def c_ValAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValAbsent{}}
    case _: bad(ops)

def c_ValEmpty(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValEmpty{}}
    case _: bad(ops)

def c_ValNonEmpty(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValNonEmpty{}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_KeepDbus(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.KeepDbus{}}
    case _: bad(ops)

def bc_K_UseRunUserBus(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.UseRunUserBus{}}
    case _: bad(ops)

def bc_K_LeaveDbusUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_DbusAction{}, K.LeaveDbusUnset{}}
    case _: bad(ops)

def bc_K_DropVar(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvKeep{}, K.DropVar{}}
    case _: bad(ops)

def bc_K_KeepVar(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvKeep{}, K.KeepVar{}}
    case _: bad(ops)

def bc_K_LaneSub(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneSub{}}
    case _: bad(ops)

def bc_K_LaneGeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneGeminiKey{}}
    case _: bad(ops)

def bc_K_LaneAgentPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneAgentPlatform{}}
    case _: bad(ops)

def bc_K_LaneOauth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvLane{}, K.LaneOauth{}}
    case _: bad(ops)

def bc_K_VarAllowlisted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarAllowlisted{}}
    case _: bad(ops)

def bc_K_VarCaCert(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarCaCert{}}
    case _: bad(ops)

def bc_K_VarGeminiKey(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarGeminiKey{}}
    case _: bad(ops)

def bc_K_VarGcpPlatform(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarGcpPlatform{}}
    case _: bad(ops)

def bc_K_VarForbidden(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_EnvVarClass{}, K.VarForbidden{}}
    case _: bad(ops)

def bc_K_OsLinux(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsLinux{}}
    case _: bad(ops)

def bc_K_OsDarwin(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsDarwin{}}
    case _: bad(ops)

def bc_K_OsWin32(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HostOs{}, K.OsWin32{}}
    case _: bad(ops)

def bc_K_KeepRuntimeDir(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.KeepRuntimeDir{}}
    case _: bad(ops)

def bc_K_UseRunUserUid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.UseRunUserUid{}}
    case _: bad(ops)

def bc_K_LeaveRuntimeDirUnset(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RuntimeDirAction{}, K.LeaveRuntimeDirUnset{}}
    case _: bad(ops)

def bc_K_ValAbsent(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValAbsent{}}
    case _: bad(ops)

def bc_K_ValEmpty(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValEmpty{}}
    case _: bad(ops)

def bc_K_ValNonEmpty(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ValState{}, K.ValNonEmpty{}}
    case _: bad(ops)

def p_leb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_leb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_leb_g(ops, gg, xs)

def p_ltb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_ltb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_ltb_g(ops, gg, xs)

def p_eqb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, fn, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_eqb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_eqb_g(ops, gg, xs)

def p_min_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_min(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_min_g(ops, gg, xs)

def p_max_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, fn, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def p_max(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_max_g(ops, gg, xs)

def p_not_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def p_not(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_not_g(ops, gg, xs)

def p_geb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{fn, _, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_geb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_geb_g(ops, gg, xs)

def p_gtb_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Boo{}, fn(a1, a0)}
    case _ _: bad(ops)

def p_gtb(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: p_gtb_g(ops, gg, xs)

def opfn_o_add_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, fn, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_add(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: opfn_o_add_g(ops, gg, xs)

def opfn_o_sub_g(-ops: Ops, gg: OpsG0, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG0{_, _, _, _, _, _, _, fn} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_sub(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: opfn_o_sub_g(ops, gg, xs)

def opfn_o_mul_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{fn, _, _, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Nil{}}}: Val{Num{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_mul(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: opfn_o_mul_g(ops, gg, xs)

def opfn_o_and_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, fn, _, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_and(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: opfn_o_and_g(ops, gg, xs)

def opfn_o_or_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, fn, _, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Nil{}}}: Val{Boo{}, fn(a0, a1)}
    case _ _: bad(ops)

def opfn_o_or(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: opfn_o_or_g(ops, gg, xs)

def fn_filter_env_var_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _} Con{Val{T_EnvLane{}, a0}, Con{Val{T_EnvVarClass{}, a1}, Con{Val{T_ValState{}, a2}, Nil{}}}}: Val{T_EnvKeep{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_filter_env_var(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: fn_filter_env_var_g(ops, gg, xs)

def fn_loopback_append_count_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{Num{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_loopback_append_count(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: fn_loopback_append_count_g(ops, gg, xs)

def fn_resolve_linux_dbus_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _} Con{Val{T_HostOs{}, a0}, Con{Val{T_ValState{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_DbusAction{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_resolve_linux_dbus(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: fn_resolve_linux_dbus_g(ops, gg, xs)

def fn_resolve_linux_runtime_dir_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn} Con{Val{T_HostOs{}, a0}, Con{Val{T_ValState{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Nil{}}}}}: Val{T_RuntimeDirAction{}, fn(a0, a1, a2, a3)}
    case _ _: bad(ops)

def fn_resolve_linux_runtime_dir(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: fn_resolve_linux_runtime_dir_g(ops, gg, xs)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bus"), c_KeepDbus(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "untimeDir"), c_KeepRuntimeDir(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ar"), c_KeepVar(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_8(ops, xs, r), bad(ops))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_4(ops, xs, r), bad(ops))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gentPlatform"), c_LaneAgentPlatform(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eminiKey"), c_LaneGeminiKey(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "auth"), c_LaneOauth(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), c_LaneSub(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_17(ops, xs, c, r)

def name_val_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_16(ops, xs, r), bad(ops))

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

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "aveDbusUnset"), c_LeaveDbusUnset(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "aveRuntimeDirUnset"), c_LeaveRuntimeDirUnset(ops, xs), bad(ops)))

def name_val_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_12(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_18(ops, xs, r), bad(ops)))

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_11(ops, xs, c, r)

def name_val_t_go_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arwin"), c_OsDarwin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 87), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "inux"), c_OsLinux(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 87), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "in32"), c_OsWin32(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_22(ops, xs, c, r)

def name_val_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), name_val_t_n_21(ops, xs, r), bad(ops))

def name_val_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_20(ops, xs, c, r)

def name_val_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seRunUserBus"), c_UseRunUserBus(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seRunUserUid"), c_UseRunUserUid(ops, xs), bad(ops)))

def name_val_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), c_ValAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mpty"), c_ValEmpty(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "onEmpty"), c_ValNonEmpty(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_29(ops, xs, c, r)

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eminiKey"), c_VarGeminiKey(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpPlatform"), c_VarGcpPlatform(ops, xs), bad(ops)))

def name_val_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "llowlisted"), c_VarAllowlisted(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "aCert"), c_VarCaCert(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "orbidden"), c_VarForbidden(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), name_val_t_n_32(ops, xs, r), bad(ops))))

def name_val_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_31(ops, xs, c, r)

def name_val_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_28(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_30(ops, xs, r), bad(ops)))

def name_val_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_27(ops, xs, c, r)

def name_val_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_26(ops, xs, r), bad(ops))

def name_val_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_25(ops, xs, c, r)

def name_val_t_n_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "alse"), c_false(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ilter_env_var"), fn_filter_env_var(ops, xs), bad(ops)))

def name_val_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b"), p_leb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "opback_append_count"), fn_loopback_append_count(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "b"), p_ltb(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_35(ops, xs, c, r)

def name_val_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_n_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "esolve_linux_dbus"), fn_resolve_linux_dbus(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "esolve_linux_runtime_dir"), fn_resolve_linux_runtime_dir(ops, xs), bad(ops)))

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ropVar"), c_DropVar(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), name_val_t_n_10(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), name_val_t_n_19(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), name_val_t_n_23(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), name_val_t_n_24(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), name_val_t_n_33(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_34(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_36(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_37(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_true(ops, xs), bad(ops)), bad(ops))))))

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
    case Ops{gg, _}: do_o_add_g(ops, gg, x, y)

def do_o_sub_g(-ops: Ops, gg: OpsG0, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG0{_, _, _, _, _, _, _, fn} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_sub(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{gg, _}: do_o_sub_g(ops, gg, x, y)

def do_o_mul_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{fn, _, _, _, _, _, _} Val{Num{}, a0} Val{Num{}, a1}: Val{Num{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_mul(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: do_o_mul_g(ops, gg, x, y)

def do_o_and_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, fn, _, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_and(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: do_o_and_g(ops, gg, x, y)

def do_o_or_g(-ops: Ops, gg: OpsG1, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match gg x y:
    case OpsG1{_, _, fn, _, _, _, _} Val{Boo{}, a0} Val{Boo{}, a1}: Val{Boo{}, fn(a0, a1)}
    case _ _ _: bad(ops)

def do_o_or(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg}: do_o_or_g(ops, gg, x, y)

def op_val(+ops: Ops, +o: String, +x: Val<Ty, El(ops)>, +y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(o, "+"), do_o_add(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "-"), do_o_sub(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "*"), do_o_mul(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "&&"), do_o_and(ops, x, y), Bool.pick(Val<Ty, El(ops)>, String.eq(o, "||"), do_o_or(ops, x, y), bad(ops))))))

def bend_str(-ops: Ops, s: String) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_cons(-ops: Ops, h: Val<Ty, El(ops)>, tl: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_list(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  bad(ops)

def bend_ctr_t_go_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bus"), bc_K_KeepDbus(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "untimeDir"), bc_K_KeepRuntimeDir(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ar"), bc_K_KeepVar(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_12(ops, xs, r), bad(ops))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_8(ops, xs, r), bad(ops))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gentPlatform"), bc_K_LaneAgentPlatform(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eminiKey"), bc_K_LaneGeminiKey(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "auth"), bc_K_LaneOauth(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ub"), bc_K_LaneSub(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_21(ops, xs, c, r)

def bend_ctr_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_20(ops, xs, r), bad(ops))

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

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "aveDbusUnset"), bc_K_LeaveDbusUnset(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "aveRuntimeDirUnset"), bc_K_LeaveRuntimeDirUnset(ops, xs), bad(ops)))

def bend_ctr_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_22(ops, xs, r), bad(ops)))

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_15(ops, xs, c, r)

def bend_ctr_t_go_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "arwin"), bc_K_OsDarwin(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 87), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "inux"), bc_K_OsLinux(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 87), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "in32"), bc_K_OsWin32(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_26(ops, xs, c, r)

def bend_ctr_t_go_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), bend_ctr_t_n_25(ops, xs, r), bad(ops))

def bend_ctr_t_n_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_24(ops, xs, c, r)

def bend_ctr_t_n_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seRunUserBus"), bc_K_UseRunUserBus(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "seRunUserUid"), bc_K_UseRunUserUid(ops, xs), bad(ops)))

def bend_ctr_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "bsent"), bc_K_ValAbsent(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "mpty"), bc_K_ValEmpty(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "onEmpty"), bc_K_ValNonEmpty(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_33(ops, xs, c, r)

def bend_ctr_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eminiKey"), bc_K_VarGeminiKey(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "cpPlatform"), bc_K_VarGcpPlatform(ops, xs), bad(ops)))

def bend_ctr_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "llowlisted"), bc_K_VarAllowlisted(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "aCert"), bc_K_VarCaCert(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "orbidden"), bc_K_VarForbidden(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), bend_ctr_t_n_36(ops, xs, r), bad(ops))))

def bend_ctr_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_35(ops, xs, c, r)

def bend_ctr_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_ctr_t_n_32(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_34(ops, xs, r), bad(ops)))

def bend_ctr_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_31(ops, xs, c, r)

def bend_ctr_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_30(ops, xs, r), bad(ops))

def bend_ctr_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_29(ops, xs, c, r)

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ropVar"), bc_K_DropVar(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 76), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 76), bend_ctr_t_n_14(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), bend_ctr_t_n_23(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 86), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), bend_ctr_t_n_27(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 86), bend_ctr_t_n_28(ops, xs, r), bad(ops)))))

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
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "esolve_linux_dbus"), fn_resolve_linux_dbus(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "esolve_linux_runtime_dir"), fn_resolve_linux_runtime_dir(ops, xs), bad(ops)))

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ilter_env_var"), fn_filter_env_var(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oopback_append_count"), fn_loopback_append_count(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_call_t_n_16(ops, xs, r), bad(ops))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_17(ops, xs, r), bad(ops))))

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
def fold_T_DbusAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "DbusAction", R, []), -a_1: ctor_alg(real_ops(), "DbusAction", R, []), -a_2: ctor_alg(real_ops(), "DbusAction", R, []), x: K.DbusAction) -> Boxed<R>:
  match x:
    case K.KeepDbus{}: Boxed{a_0}
    case K.UseRunUserBus{}: Boxed{a_1}
    case K.LeaveDbusUnset{}: Boxed{a_2}

def fold_T_DbusAction(-R: Type, algs: data_algs(real_ops(), "DbusAction", R, [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}]), x: K.DbusAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_DbusAction_go(R, a_0, a_1, a_2, x)

def in_T_DbusAction() -> data_algs(real_ops(), "DbusAction", K.DbusAction, [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}]):
  AlgCons{K.KeepDbus{}, AlgCons{K.UseRunUserBus{}, AlgCons{K.LeaveDbusUnset{}, AlgNil{}}}}

law in_fold_T_DbusAction:
  for x: K.DbusAction
  {fold_T_DbusAction_go(K.DbusAction, (K.KeepDbus{}), (K.UseRunUserBus{}), (K.LeaveDbusUnset{}), x) == Boxed{x} : Boxed<K.DbusAction>}
def in_fold_T_DbusAction(x):
  match x:
    case K.KeepDbus{}: {==}
    case K.UseRunUserBus{}: {==}
    case K.LeaveDbusUnset{}: {==}

law iso_T_DbusAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "DbusAction", R, [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}])
  ctors_step(real_ops(), "DbusAction", T_DbusAction{}, R, fold_T_DbusAction(R, algs), [CtorDecl{"KeepDbus", [], "DbusAction"}, CtorDecl{"UseRunUserBus", [], "DbusAction"}, CtorDecl{"LeaveDbusUnset", [], "DbusAction"}], algs, in_T_DbusAction())
def iso_T_DbusAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_DbusAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_DbusAction{}), T_DbusAction{}, fold_T_DbusAction, in_T_DbusAction())
def data_iso_T_DbusAction():
  Tuple{iso_T_DbusAction_step, in_fold_T_DbusAction}

def fold_T_EnvKeep_go(-R: Type, -a_0: ctor_alg(real_ops(), "EnvKeep", R, []), -a_1: ctor_alg(real_ops(), "EnvKeep", R, []), x: K.EnvKeep) -> Boxed<R>:
  match x:
    case K.DropVar{}: Boxed{a_0}
    case K.KeepVar{}: Boxed{a_1}

def fold_T_EnvKeep(-R: Type, algs: data_algs(real_ops(), "EnvKeep", R, [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}]), x: K.EnvKeep) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_EnvKeep_go(R, a_0, a_1, x)

def in_T_EnvKeep() -> data_algs(real_ops(), "EnvKeep", K.EnvKeep, [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}]):
  AlgCons{K.DropVar{}, AlgCons{K.KeepVar{}, AlgNil{}}}

law in_fold_T_EnvKeep:
  for x: K.EnvKeep
  {fold_T_EnvKeep_go(K.EnvKeep, (K.DropVar{}), (K.KeepVar{}), x) == Boxed{x} : Boxed<K.EnvKeep>}
def in_fold_T_EnvKeep(x):
  match x:
    case K.DropVar{}: {==}
    case K.KeepVar{}: {==}

law iso_T_EnvKeep_step:
  for -R: Type
  for algs: data_algs(real_ops(), "EnvKeep", R, [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}])
  ctors_step(real_ops(), "EnvKeep", T_EnvKeep{}, R, fold_T_EnvKeep(R, algs), [CtorDecl{"DropVar", [], "EnvKeep"}, CtorDecl{"KeepVar", [], "EnvKeep"}], algs, in_T_EnvKeep())
def iso_T_EnvKeep_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_EnvKeep:
  data_iso(real_ops(), spec_datas(), ty_name(T_EnvKeep{}), T_EnvKeep{}, fold_T_EnvKeep, in_T_EnvKeep())
def data_iso_T_EnvKeep():
  Tuple{iso_T_EnvKeep_step, in_fold_T_EnvKeep}

def fold_T_EnvLane_go(-R: Type, -a_0: ctor_alg(real_ops(), "EnvLane", R, []), -a_1: ctor_alg(real_ops(), "EnvLane", R, []), -a_2: ctor_alg(real_ops(), "EnvLane", R, []), -a_3: ctor_alg(real_ops(), "EnvLane", R, []), x: K.EnvLane) -> Boxed<R>:
  match x:
    case K.LaneSub{}: Boxed{a_0}
    case K.LaneGeminiKey{}: Boxed{a_1}
    case K.LaneAgentPlatform{}: Boxed{a_2}
    case K.LaneOauth{}: Boxed{a_3}

def fold_T_EnvLane(-R: Type, algs: data_algs(real_ops(), "EnvLane", R, [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}]), x: K.EnvLane) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_EnvLane_go(R, a_0, a_1, a_2, a_3, x)

def in_T_EnvLane() -> data_algs(real_ops(), "EnvLane", K.EnvLane, [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}]):
  AlgCons{K.LaneSub{}, AlgCons{K.LaneGeminiKey{}, AlgCons{K.LaneAgentPlatform{}, AlgCons{K.LaneOauth{}, AlgNil{}}}}}

law in_fold_T_EnvLane:
  for x: K.EnvLane
  {fold_T_EnvLane_go(K.EnvLane, (K.LaneSub{}), (K.LaneGeminiKey{}), (K.LaneAgentPlatform{}), (K.LaneOauth{}), x) == Boxed{x} : Boxed<K.EnvLane>}
def in_fold_T_EnvLane(x):
  match x:
    case K.LaneSub{}: {==}
    case K.LaneGeminiKey{}: {==}
    case K.LaneAgentPlatform{}: {==}
    case K.LaneOauth{}: {==}

law iso_T_EnvLane_step:
  for -R: Type
  for algs: data_algs(real_ops(), "EnvLane", R, [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}])
  ctors_step(real_ops(), "EnvLane", T_EnvLane{}, R, fold_T_EnvLane(R, algs), [CtorDecl{"LaneSub", [], "EnvLane"}, CtorDecl{"LaneGeminiKey", [], "EnvLane"}, CtorDecl{"LaneAgentPlatform", [], "EnvLane"}, CtorDecl{"LaneOauth", [], "EnvLane"}], algs, in_T_EnvLane())
def iso_T_EnvLane_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_EnvLane:
  data_iso(real_ops(), spec_datas(), ty_name(T_EnvLane{}), T_EnvLane{}, fold_T_EnvLane, in_T_EnvLane())
def data_iso_T_EnvLane():
  Tuple{iso_T_EnvLane_step, in_fold_T_EnvLane}

def fold_T_EnvVarClass_go(-R: Type, -a_0: ctor_alg(real_ops(), "EnvVarClass", R, []), -a_1: ctor_alg(real_ops(), "EnvVarClass", R, []), -a_2: ctor_alg(real_ops(), "EnvVarClass", R, []), -a_3: ctor_alg(real_ops(), "EnvVarClass", R, []), -a_4: ctor_alg(real_ops(), "EnvVarClass", R, []), x: K.EnvVarClass) -> Boxed<R>:
  match x:
    case K.VarAllowlisted{}: Boxed{a_0}
    case K.VarCaCert{}: Boxed{a_1}
    case K.VarGeminiKey{}: Boxed{a_2}
    case K.VarGcpPlatform{}: Boxed{a_3}
    case K.VarForbidden{}: Boxed{a_4}

def fold_T_EnvVarClass(-R: Type, algs: data_algs(real_ops(), "EnvVarClass", R, [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}]), x: K.EnvVarClass) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}: fold_T_EnvVarClass_go(R, a_0, a_1, a_2, a_3, a_4, x)

def in_T_EnvVarClass() -> data_algs(real_ops(), "EnvVarClass", K.EnvVarClass, [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}]):
  AlgCons{K.VarAllowlisted{}, AlgCons{K.VarCaCert{}, AlgCons{K.VarGeminiKey{}, AlgCons{K.VarGcpPlatform{}, AlgCons{K.VarForbidden{}, AlgNil{}}}}}}

law in_fold_T_EnvVarClass:
  for x: K.EnvVarClass
  {fold_T_EnvVarClass_go(K.EnvVarClass, (K.VarAllowlisted{}), (K.VarCaCert{}), (K.VarGeminiKey{}), (K.VarGcpPlatform{}), (K.VarForbidden{}), x) == Boxed{x} : Boxed<K.EnvVarClass>}
def in_fold_T_EnvVarClass(x):
  match x:
    case K.VarAllowlisted{}: {==}
    case K.VarCaCert{}: {==}
    case K.VarGeminiKey{}: {==}
    case K.VarGcpPlatform{}: {==}
    case K.VarForbidden{}: {==}

law iso_T_EnvVarClass_step:
  for -R: Type
  for algs: data_algs(real_ops(), "EnvVarClass", R, [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}])
  ctors_step(real_ops(), "EnvVarClass", T_EnvVarClass{}, R, fold_T_EnvVarClass(R, algs), [CtorDecl{"VarAllowlisted", [], "EnvVarClass"}, CtorDecl{"VarCaCert", [], "EnvVarClass"}, CtorDecl{"VarGeminiKey", [], "EnvVarClass"}, CtorDecl{"VarGcpPlatform", [], "EnvVarClass"}, CtorDecl{"VarForbidden", [], "EnvVarClass"}], algs, in_T_EnvVarClass())
def iso_T_EnvVarClass_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}

law data_iso_T_EnvVarClass:
  data_iso(real_ops(), spec_datas(), ty_name(T_EnvVarClass{}), T_EnvVarClass{}, fold_T_EnvVarClass, in_T_EnvVarClass())
def data_iso_T_EnvVarClass():
  Tuple{iso_T_EnvVarClass_step, in_fold_T_EnvVarClass}

def fold_T_HostOs_go(-R: Type, -a_0: ctor_alg(real_ops(), "HostOs", R, []), -a_1: ctor_alg(real_ops(), "HostOs", R, []), -a_2: ctor_alg(real_ops(), "HostOs", R, []), x: K.HostOs) -> Boxed<R>:
  match x:
    case K.OsLinux{}: Boxed{a_0}
    case K.OsDarwin{}: Boxed{a_1}
    case K.OsWin32{}: Boxed{a_2}

def fold_T_HostOs(-R: Type, algs: data_algs(real_ops(), "HostOs", R, [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}]), x: K.HostOs) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_HostOs_go(R, a_0, a_1, a_2, x)

def in_T_HostOs() -> data_algs(real_ops(), "HostOs", K.HostOs, [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}]):
  AlgCons{K.OsLinux{}, AlgCons{K.OsDarwin{}, AlgCons{K.OsWin32{}, AlgNil{}}}}

law in_fold_T_HostOs:
  for x: K.HostOs
  {fold_T_HostOs_go(K.HostOs, (K.OsLinux{}), (K.OsDarwin{}), (K.OsWin32{}), x) == Boxed{x} : Boxed<K.HostOs>}
def in_fold_T_HostOs(x):
  match x:
    case K.OsLinux{}: {==}
    case K.OsDarwin{}: {==}
    case K.OsWin32{}: {==}

law iso_T_HostOs_step:
  for -R: Type
  for algs: data_algs(real_ops(), "HostOs", R, [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}])
  ctors_step(real_ops(), "HostOs", T_HostOs{}, R, fold_T_HostOs(R, algs), [CtorDecl{"OsLinux", [], "HostOs"}, CtorDecl{"OsDarwin", [], "HostOs"}, CtorDecl{"OsWin32", [], "HostOs"}], algs, in_T_HostOs())
def iso_T_HostOs_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_HostOs:
  data_iso(real_ops(), spec_datas(), ty_name(T_HostOs{}), T_HostOs{}, fold_T_HostOs, in_T_HostOs())
def data_iso_T_HostOs():
  Tuple{iso_T_HostOs_step, in_fold_T_HostOs}

def fold_T_RuntimeDirAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "RuntimeDirAction", R, []), -a_1: ctor_alg(real_ops(), "RuntimeDirAction", R, []), -a_2: ctor_alg(real_ops(), "RuntimeDirAction", R, []), x: K.RuntimeDirAction) -> Boxed<R>:
  match x:
    case K.KeepRuntimeDir{}: Boxed{a_0}
    case K.UseRunUserUid{}: Boxed{a_1}
    case K.LeaveRuntimeDirUnset{}: Boxed{a_2}

def fold_T_RuntimeDirAction(-R: Type, algs: data_algs(real_ops(), "RuntimeDirAction", R, [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}]), x: K.RuntimeDirAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_RuntimeDirAction_go(R, a_0, a_1, a_2, x)

def in_T_RuntimeDirAction() -> data_algs(real_ops(), "RuntimeDirAction", K.RuntimeDirAction, [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}]):
  AlgCons{K.KeepRuntimeDir{}, AlgCons{K.UseRunUserUid{}, AlgCons{K.LeaveRuntimeDirUnset{}, AlgNil{}}}}

law in_fold_T_RuntimeDirAction:
  for x: K.RuntimeDirAction
  {fold_T_RuntimeDirAction_go(K.RuntimeDirAction, (K.KeepRuntimeDir{}), (K.UseRunUserUid{}), (K.LeaveRuntimeDirUnset{}), x) == Boxed{x} : Boxed<K.RuntimeDirAction>}
def in_fold_T_RuntimeDirAction(x):
  match x:
    case K.KeepRuntimeDir{}: {==}
    case K.UseRunUserUid{}: {==}
    case K.LeaveRuntimeDirUnset{}: {==}

law iso_T_RuntimeDirAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "RuntimeDirAction", R, [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}])
  ctors_step(real_ops(), "RuntimeDirAction", T_RuntimeDirAction{}, R, fold_T_RuntimeDirAction(R, algs), [CtorDecl{"KeepRuntimeDir", [], "RuntimeDirAction"}, CtorDecl{"UseRunUserUid", [], "RuntimeDirAction"}, CtorDecl{"LeaveRuntimeDirUnset", [], "RuntimeDirAction"}], algs, in_T_RuntimeDirAction())
def iso_T_RuntimeDirAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_RuntimeDirAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_RuntimeDirAction{}), T_RuntimeDirAction{}, fold_T_RuntimeDirAction, in_T_RuntimeDirAction())
def data_iso_T_RuntimeDirAction():
  Tuple{iso_T_RuntimeDirAction_step, in_fold_T_RuntimeDirAction}

def fold_T_ValState_go(-R: Type, -a_0: ctor_alg(real_ops(), "ValState", R, []), -a_1: ctor_alg(real_ops(), "ValState", R, []), -a_2: ctor_alg(real_ops(), "ValState", R, []), x: K.ValState) -> Boxed<R>:
  match x:
    case K.ValAbsent{}: Boxed{a_0}
    case K.ValEmpty{}: Boxed{a_1}
    case K.ValNonEmpty{}: Boxed{a_2}

def fold_T_ValState(-R: Type, algs: data_algs(real_ops(), "ValState", R, [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}]), x: K.ValState) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}: fold_T_ValState_go(R, a_0, a_1, a_2, x)

def in_T_ValState() -> data_algs(real_ops(), "ValState", K.ValState, [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}]):
  AlgCons{K.ValAbsent{}, AlgCons{K.ValEmpty{}, AlgCons{K.ValNonEmpty{}, AlgNil{}}}}

law in_fold_T_ValState:
  for x: K.ValState
  {fold_T_ValState_go(K.ValState, (K.ValAbsent{}), (K.ValEmpty{}), (K.ValNonEmpty{}), x) == Boxed{x} : Boxed<K.ValState>}
def in_fold_T_ValState(x):
  match x:
    case K.ValAbsent{}: {==}
    case K.ValEmpty{}: {==}
    case K.ValNonEmpty{}: {==}

law iso_T_ValState_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ValState", R, [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}])
  ctors_step(real_ops(), "ValState", T_ValState{}, R, fold_T_ValState(R, algs), [CtorDecl{"ValAbsent", [], "ValState"}, CtorDecl{"ValEmpty", [], "ValState"}, CtorDecl{"ValNonEmpty", [], "ValState"}], algs, in_T_ValState())
def iso_T_ValState_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgNil{}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}

law data_iso_T_ValState:
  data_iso(real_ops(), spec_datas(), ty_name(T_ValState{}), T_ValState{}, fold_T_ValState, in_T_ValState())
def data_iso_T_ValState():
  Tuple{iso_T_ValState_step, in_fold_T_ValState}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- forbidden_always_dropped ---
def rt_forbidden_always_dropped() -> RtLaw:
  RtLaw{"forbidden_always_dropped", None{}, LFor{["lane"], "EnvLane", LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"VarForbidden"}}, Nm{"val"}}, Nm{"DropVar"}}}}}}

law text_rt_forbidden_always_dropped:
  {show_rt(rt_forbidden_always_dropped()) == law_text(laws_in(laws_rt()), "forbidden_always_dropped") : String}
def text_rt_forbidden_always_dropped():
  {==}

law reads_rt_forbidden_always_dropped:
  {is_rt_law(rt_forbidden_always_dropped()) == True{} : Bool}
def reads_rt_forbidden_always_dropped():
  {==}

def bend_forbidden_always_dropped() -> BendLaw:
  BendLaw{"forbidden_always_dropped", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.VarForbidden", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}}

law text_bend_forbidden_always_dropped:
  {show_bend(bend_forbidden_always_dropped()) == "law forbidden_always_dropped:\n  for lane: K.EnvLane\n  for val: K.ValState\n  {K.filter_env_var(lane, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_forbidden_always_dropped():
  {==}

law reads_bend_forbidden_always_dropped:
  {is_bend_law(bend_forbidden_always_dropped()) == True{} : Bool}
def reads_bend_forbidden_always_dropped():
  {==}

law from_rattle_forbidden_always_dropped:
  for +ops: Ops
  for proved: says_rt(ops, rt_forbidden_always_dropped(), Nil{}, True{})
  says_bend(ops, bend_forbidden_always_dropped(), False{})
def from_rattle_forbidden_always_dropped(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_forbidden_always_dropped:
  for +ops: Ops
  for given: says_bend(ops, bend_forbidden_always_dropped(), True{})
  says_rt(ops, rt_forbidden_always_dropped(), Nil{}, False{})
def to_rattle_forbidden_always_dropped(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_forbidden_always_dropped:
  for proved: says_rt(real_ops(), rt_forbidden_always_dropped(), Nil{}, True{})
  for lane: K.EnvLane
  for val: K.ValState
  {K.filter_env_var(lane, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_forbidden_always_dropped(proved, lane, val):
  from_rattle_forbidden_always_dropped(real_ops(), proved, lane, val)

law real_to_rattle_forbidden_always_dropped:
  for given: @lane: K.EnvLane -> @val: K.ValState -> {K.filter_env_var(lane, K.VarForbidden{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_forbidden_always_dropped(), Nil{}, False{})
def real_to_rattle_forbidden_always_dropped(given):
  to_rattle_forbidden_always_dropped(real_ops(), lane => val => given(lane, val))

# --- sub_drops_gemini_key ---
def rt_sub_drops_gemini_key() -> RtLaw:
  RtLaw{"sub_drops_gemini_key", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneSub"}}, Nm{"VarGeminiKey"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_sub_drops_gemini_key:
  {show_rt(rt_sub_drops_gemini_key()) == law_text(laws_in(laws_rt()), "sub_drops_gemini_key") : String}
def text_rt_sub_drops_gemini_key():
  {==}

law reads_rt_sub_drops_gemini_key:
  {is_rt_law(rt_sub_drops_gemini_key()) == True{} : Bool}
def reads_rt_sub_drops_gemini_key():
  {==}

def bend_sub_drops_gemini_key() -> BendLaw:
  BendLaw{"sub_drops_gemini_key", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneSub", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGeminiKey", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_sub_drops_gemini_key:
  {show_bend(bend_sub_drops_gemini_key()) == "law sub_drops_gemini_key:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneSub{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_sub_drops_gemini_key():
  {==}

law reads_bend_sub_drops_gemini_key:
  {is_bend_law(bend_sub_drops_gemini_key()) == True{} : Bool}
def reads_bend_sub_drops_gemini_key():
  {==}

law from_rattle_sub_drops_gemini_key:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_drops_gemini_key(), Nil{}, True{})
  says_bend(ops, bend_sub_drops_gemini_key(), False{})
def from_rattle_sub_drops_gemini_key(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_sub_drops_gemini_key:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_drops_gemini_key(), True{})
  says_rt(ops, rt_sub_drops_gemini_key(), Nil{}, False{})
def to_rattle_sub_drops_gemini_key(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_sub_drops_gemini_key:
  for proved: says_rt(real_ops(), rt_sub_drops_gemini_key(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_sub_drops_gemini_key(proved, val):
  from_rattle_sub_drops_gemini_key(real_ops(), proved, val)

law real_to_rattle_sub_drops_gemini_key:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneSub{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_sub_drops_gemini_key(), Nil{}, False{})
def real_to_rattle_sub_drops_gemini_key(given):
  to_rattle_sub_drops_gemini_key(real_ops(), val => given(val))

# --- sub_drops_gcp ---
def rt_sub_drops_gcp() -> RtLaw:
  RtLaw{"sub_drops_gcp", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneSub"}}, Nm{"VarGcpPlatform"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_sub_drops_gcp:
  {show_rt(rt_sub_drops_gcp()) == law_text(laws_in(laws_rt()), "sub_drops_gcp") : String}
def text_rt_sub_drops_gcp():
  {==}

law reads_rt_sub_drops_gcp:
  {is_rt_law(rt_sub_drops_gcp()) == True{} : Bool}
def reads_rt_sub_drops_gcp():
  {==}

def bend_sub_drops_gcp() -> BendLaw:
  BendLaw{"sub_drops_gcp", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneSub", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGcpPlatform", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_sub_drops_gcp:
  {show_bend(bend_sub_drops_gcp()) == "law sub_drops_gcp:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneSub{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_sub_drops_gcp():
  {==}

law reads_bend_sub_drops_gcp:
  {is_bend_law(bend_sub_drops_gcp()) == True{} : Bool}
def reads_bend_sub_drops_gcp():
  {==}

law from_rattle_sub_drops_gcp:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_drops_gcp(), Nil{}, True{})
  says_bend(ops, bend_sub_drops_gcp(), False{})
def from_rattle_sub_drops_gcp(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_sub_drops_gcp:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_drops_gcp(), True{})
  says_rt(ops, rt_sub_drops_gcp(), Nil{}, False{})
def to_rattle_sub_drops_gcp(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_sub_drops_gcp:
  for proved: says_rt(real_ops(), rt_sub_drops_gcp(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneSub{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_sub_drops_gcp(proved, val):
  from_rattle_sub_drops_gcp(real_ops(), proved, val)

law real_to_rattle_sub_drops_gcp:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneSub{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_sub_drops_gcp(), Nil{}, False{})
def real_to_rattle_sub_drops_gcp(given):
  to_rattle_sub_drops_gcp(real_ops(), val => given(val))

# --- gemini_drops_gcp ---
def rt_gemini_drops_gcp() -> RtLaw:
  RtLaw{"gemini_drops_gcp", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneGeminiKey"}}, Nm{"VarGcpPlatform"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_gemini_drops_gcp:
  {show_rt(rt_gemini_drops_gcp()) == law_text(laws_in(laws_rt()), "gemini_drops_gcp") : String}
def text_rt_gemini_drops_gcp():
  {==}

law reads_rt_gemini_drops_gcp:
  {is_rt_law(rt_gemini_drops_gcp()) == True{} : Bool}
def reads_rt_gemini_drops_gcp():
  {==}

def bend_gemini_drops_gcp() -> BendLaw:
  BendLaw{"gemini_drops_gcp", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneGeminiKey", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGcpPlatform", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_gemini_drops_gcp:
  {show_bend(bend_gemini_drops_gcp()) == "law gemini_drops_gcp:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_gemini_drops_gcp():
  {==}

law reads_bend_gemini_drops_gcp:
  {is_bend_law(bend_gemini_drops_gcp()) == True{} : Bool}
def reads_bend_gemini_drops_gcp():
  {==}

law from_rattle_gemini_drops_gcp:
  for +ops: Ops
  for proved: says_rt(ops, rt_gemini_drops_gcp(), Nil{}, True{})
  says_bend(ops, bend_gemini_drops_gcp(), False{})
def from_rattle_gemini_drops_gcp(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_gemini_drops_gcp:
  for +ops: Ops
  for given: says_bend(ops, bend_gemini_drops_gcp(), True{})
  says_rt(ops, rt_gemini_drops_gcp(), Nil{}, False{})
def to_rattle_gemini_drops_gcp(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_gemini_drops_gcp:
  for proved: says_rt(real_ops(), rt_gemini_drops_gcp(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneGeminiKey{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_gemini_drops_gcp(proved, val):
  from_rattle_gemini_drops_gcp(real_ops(), proved, val)

law real_to_rattle_gemini_drops_gcp:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneGeminiKey{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_gemini_drops_gcp(), Nil{}, False{})
def real_to_rattle_gemini_drops_gcp(given):
  to_rattle_gemini_drops_gcp(real_ops(), val => given(val))

# --- gcp_drops_gemini ---
def rt_gcp_drops_gemini() -> RtLaw:
  RtLaw{"gcp_drops_gemini", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneAgentPlatform"}}, Nm{"VarGeminiKey"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_gcp_drops_gemini:
  {show_rt(rt_gcp_drops_gemini()) == law_text(laws_in(laws_rt()), "gcp_drops_gemini") : String}
def text_rt_gcp_drops_gemini():
  {==}

law reads_rt_gcp_drops_gemini:
  {is_rt_law(rt_gcp_drops_gemini()) == True{} : Bool}
def reads_rt_gcp_drops_gemini():
  {==}

def bend_gcp_drops_gemini() -> BendLaw:
  BendLaw{"gcp_drops_gemini", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneAgentPlatform", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGeminiKey", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_gcp_drops_gemini:
  {show_bend(bend_gcp_drops_gemini()) == "law gcp_drops_gemini:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_gcp_drops_gemini():
  {==}

law reads_bend_gcp_drops_gemini:
  {is_bend_law(bend_gcp_drops_gemini()) == True{} : Bool}
def reads_bend_gcp_drops_gemini():
  {==}

law from_rattle_gcp_drops_gemini:
  for +ops: Ops
  for proved: says_rt(ops, rt_gcp_drops_gemini(), Nil{}, True{})
  says_bend(ops, bend_gcp_drops_gemini(), False{})
def from_rattle_gcp_drops_gemini(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_gcp_drops_gemini:
  for +ops: Ops
  for given: says_bend(ops, bend_gcp_drops_gemini(), True{})
  says_rt(ops, rt_gcp_drops_gemini(), Nil{}, False{})
def to_rattle_gcp_drops_gemini(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_gcp_drops_gemini:
  for proved: says_rt(real_ops(), rt_gcp_drops_gemini(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_gcp_drops_gemini(proved, val):
  from_rattle_gcp_drops_gemini(real_ops(), proved, val)

law real_to_rattle_gcp_drops_gemini:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneAgentPlatform{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_gcp_drops_gemini(), Nil{}, False{})
def real_to_rattle_gcp_drops_gemini(given):
  to_rattle_gcp_drops_gemini(real_ops(), val => given(val))

# --- empty_ca_dropped ---
def rt_empty_ca_dropped() -> RtLaw:
  RtLaw{"empty_ca_dropped", None{}, LFor{["lane"], "EnvLane", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"VarCaCert"}}, Nm{"ValEmpty"}}, Nm{"DropVar"}}}}}

law text_rt_empty_ca_dropped:
  {show_rt(rt_empty_ca_dropped()) == law_text(laws_in(laws_rt()), "empty_ca_dropped") : String}
def text_rt_empty_ca_dropped():
  {==}

law reads_rt_empty_ca_dropped:
  {is_rt_law(rt_empty_ca_dropped()) == True{} : Bool}
def reads_rt_empty_ca_dropped():
  {==}

def bend_empty_ca_dropped() -> BendLaw:
  BendLaw{"empty_ca_dropped", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.VarCaCert", BTNil{}}, BTOne{Sp{1n}, BCon{"K.ValEmpty", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_empty_ca_dropped:
  {show_bend(bend_empty_ca_dropped()) == "law empty_ca_dropped:\n  for lane: K.EnvLane\n  {K.filter_env_var(lane, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_empty_ca_dropped():
  {==}

law reads_bend_empty_ca_dropped:
  {is_bend_law(bend_empty_ca_dropped()) == True{} : Bool}
def reads_bend_empty_ca_dropped():
  {==}

law from_rattle_empty_ca_dropped:
  for +ops: Ops
  for proved: says_rt(ops, rt_empty_ca_dropped(), Nil{}, True{})
  says_bend(ops, bend_empty_ca_dropped(), False{})
def from_rattle_empty_ca_dropped(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_empty_ca_dropped:
  for +ops: Ops
  for given: says_bend(ops, bend_empty_ca_dropped(), True{})
  says_rt(ops, rt_empty_ca_dropped(), Nil{}, False{})
def to_rattle_empty_ca_dropped(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_empty_ca_dropped:
  for proved: says_rt(real_ops(), rt_empty_ca_dropped(), Nil{}, True{})
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_empty_ca_dropped(proved, lane):
  from_rattle_empty_ca_dropped(real_ops(), proved, lane)

law real_to_rattle_empty_ca_dropped:
  for given: @lane: K.EnvLane -> {K.filter_env_var(lane, K.VarCaCert{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_empty_ca_dropped(), Nil{}, False{})
def real_to_rattle_empty_ca_dropped(given):
  to_rattle_empty_ca_dropped(real_ops(), lane => given(lane))

# --- nonempty_ca_kept ---
def rt_nonempty_ca_kept() -> RtLaw:
  RtLaw{"nonempty_ca_kept", None{}, LFor{["lane"], "EnvLane", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"VarCaCert"}}, Nm{"ValNonEmpty"}}, Nm{"KeepVar"}}}}}

law text_rt_nonempty_ca_kept:
  {show_rt(rt_nonempty_ca_kept()) == law_text(laws_in(laws_rt()), "nonempty_ca_kept") : String}
def text_rt_nonempty_ca_kept():
  {==}

law reads_rt_nonempty_ca_kept:
  {is_rt_law(rt_nonempty_ca_kept()) == True{} : Bool}
def reads_rt_nonempty_ca_kept():
  {==}

def bend_nonempty_ca_kept() -> BendLaw:
  BendLaw{"nonempty_ca_kept", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.VarCaCert", BTNil{}}, BTOne{Sp{1n}, BCon{"K.ValNonEmpty", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.KeepVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_nonempty_ca_kept:
  {show_bend(bend_nonempty_ca_kept()) == "law nonempty_ca_kept:\n  for lane: K.EnvLane\n  {K.filter_env_var(lane, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}" : String}
def text_bend_nonempty_ca_kept():
  {==}

law reads_bend_nonempty_ca_kept:
  {is_bend_law(bend_nonempty_ca_kept()) == True{} : Bool}
def reads_bend_nonempty_ca_kept():
  {==}

law from_rattle_nonempty_ca_kept:
  for +ops: Ops
  for proved: says_rt(ops, rt_nonempty_ca_kept(), Nil{}, True{})
  says_bend(ops, bend_nonempty_ca_kept(), False{})
def from_rattle_nonempty_ca_kept(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_nonempty_ca_kept:
  for +ops: Ops
  for given: says_bend(ops, bend_nonempty_ca_kept(), True{})
  says_rt(ops, rt_nonempty_ca_kept(), Nil{}, False{})
def to_rattle_nonempty_ca_kept(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_nonempty_ca_kept:
  for proved: says_rt(real_ops(), rt_nonempty_ca_kept(), Nil{}, True{})
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
def real_from_rattle_nonempty_ca_kept(proved, lane):
  from_rattle_nonempty_ca_kept(real_ops(), proved, lane)

law real_to_rattle_nonempty_ca_kept:
  for given: @lane: K.EnvLane -> {K.filter_env_var(lane, K.VarCaCert{}, K.ValNonEmpty{}) == K.KeepVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_nonempty_ca_kept(), Nil{}, False{})
def real_to_rattle_nonempty_ca_kept(given):
  to_rattle_nonempty_ca_kept(real_ops(), lane => given(lane))

# --- empty_gemini_auth_dropped ---
def rt_empty_gemini_auth_dropped() -> RtLaw:
  RtLaw{"empty_gemini_auth_dropped", None{}, LFor{["lane"], "EnvLane", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"VarGeminiKey"}}, Nm{"ValEmpty"}}, Nm{"DropVar"}}}}}

law text_rt_empty_gemini_auth_dropped:
  {show_rt(rt_empty_gemini_auth_dropped()) == law_text(laws_in(laws_rt()), "empty_gemini_auth_dropped") : String}
def text_rt_empty_gemini_auth_dropped():
  {==}

law reads_rt_empty_gemini_auth_dropped:
  {is_rt_law(rt_empty_gemini_auth_dropped()) == True{} : Bool}
def reads_rt_empty_gemini_auth_dropped():
  {==}

def bend_empty_gemini_auth_dropped() -> BendLaw:
  BendLaw{"empty_gemini_auth_dropped", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.VarGeminiKey", BTNil{}}, BTOne{Sp{1n}, BCon{"K.ValEmpty", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_empty_gemini_auth_dropped:
  {show_bend(bend_empty_gemini_auth_dropped()) == "law empty_gemini_auth_dropped:\n  for lane: K.EnvLane\n  {K.filter_env_var(lane, K.VarGeminiKey{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_empty_gemini_auth_dropped():
  {==}

law reads_bend_empty_gemini_auth_dropped:
  {is_bend_law(bend_empty_gemini_auth_dropped()) == True{} : Bool}
def reads_bend_empty_gemini_auth_dropped():
  {==}

law from_rattle_empty_gemini_auth_dropped:
  for +ops: Ops
  for proved: says_rt(ops, rt_empty_gemini_auth_dropped(), Nil{}, True{})
  says_bend(ops, bend_empty_gemini_auth_dropped(), False{})
def from_rattle_empty_gemini_auth_dropped(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_empty_gemini_auth_dropped:
  for +ops: Ops
  for given: says_bend(ops, bend_empty_gemini_auth_dropped(), True{})
  says_rt(ops, rt_empty_gemini_auth_dropped(), Nil{}, False{})
def to_rattle_empty_gemini_auth_dropped(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_empty_gemini_auth_dropped:
  for proved: says_rt(real_ops(), rt_empty_gemini_auth_dropped(), Nil{}, True{})
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarGeminiKey{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_empty_gemini_auth_dropped(proved, lane):
  from_rattle_empty_gemini_auth_dropped(real_ops(), proved, lane)

law real_to_rattle_empty_gemini_auth_dropped:
  for given: @lane: K.EnvLane -> {K.filter_env_var(lane, K.VarGeminiKey{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_empty_gemini_auth_dropped(), Nil{}, False{})
def real_to_rattle_empty_gemini_auth_dropped(given):
  to_rattle_empty_gemini_auth_dropped(real_ops(), lane => given(lane))

# --- empty_gcp_auth_dropped ---
def rt_empty_gcp_auth_dropped() -> RtLaw:
  RtLaw{"empty_gcp_auth_dropped", None{}, LFor{["lane"], "EnvLane", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"VarGcpPlatform"}}, Nm{"ValEmpty"}}, Nm{"DropVar"}}}}}

law text_rt_empty_gcp_auth_dropped:
  {show_rt(rt_empty_gcp_auth_dropped()) == law_text(laws_in(laws_rt()), "empty_gcp_auth_dropped") : String}
def text_rt_empty_gcp_auth_dropped():
  {==}

law reads_rt_empty_gcp_auth_dropped:
  {is_rt_law(rt_empty_gcp_auth_dropped()) == True{} : Bool}
def reads_rt_empty_gcp_auth_dropped():
  {==}

def bend_empty_gcp_auth_dropped() -> BendLaw:
  BendLaw{"empty_gcp_auth_dropped", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BCon{"K.VarGcpPlatform", BTNil{}}, BTOne{Sp{1n}, BCon{"K.ValEmpty", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_empty_gcp_auth_dropped:
  {show_bend(bend_empty_gcp_auth_dropped()) == "law empty_gcp_auth_dropped:\n  for lane: K.EnvLane\n  {K.filter_env_var(lane, K.VarGcpPlatform{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_empty_gcp_auth_dropped():
  {==}

law reads_bend_empty_gcp_auth_dropped:
  {is_bend_law(bend_empty_gcp_auth_dropped()) == True{} : Bool}
def reads_bend_empty_gcp_auth_dropped():
  {==}

law from_rattle_empty_gcp_auth_dropped:
  for +ops: Ops
  for proved: says_rt(ops, rt_empty_gcp_auth_dropped(), Nil{}, True{})
  says_bend(ops, bend_empty_gcp_auth_dropped(), False{})
def from_rattle_empty_gcp_auth_dropped(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_empty_gcp_auth_dropped:
  for +ops: Ops
  for given: says_bend(ops, bend_empty_gcp_auth_dropped(), True{})
  says_rt(ops, rt_empty_gcp_auth_dropped(), Nil{}, False{})
def to_rattle_empty_gcp_auth_dropped(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_empty_gcp_auth_dropped:
  for proved: says_rt(real_ops(), rt_empty_gcp_auth_dropped(), Nil{}, True{})
  for lane: K.EnvLane
  {K.filter_env_var(lane, K.VarGcpPlatform{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_empty_gcp_auth_dropped(proved, lane):
  from_rattle_empty_gcp_auth_dropped(real_ops(), proved, lane)

law real_to_rattle_empty_gcp_auth_dropped:
  for given: @lane: K.EnvLane -> {K.filter_env_var(lane, K.VarGcpPlatform{}, K.ValEmpty{}) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_empty_gcp_auth_dropped(), Nil{}, False{})
def real_to_rattle_empty_gcp_auth_dropped(given):
  to_rattle_empty_gcp_auth_dropped(real_ops(), lane => given(lane))

# --- absent_always_dropped ---
def rt_absent_always_dropped() -> RtLaw:
  RtLaw{"absent_always_dropped", None{}, LFor{["lane"], "EnvLane", LFor{["cls"], "EnvVarClass", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"lane"}}, Nm{"cls"}}, Nm{"ValAbsent"}}, Nm{"DropVar"}}}}}}

law text_rt_absent_always_dropped:
  {show_rt(rt_absent_always_dropped()) == law_text(laws_in(laws_rt()), "absent_always_dropped") : String}
def text_rt_absent_always_dropped():
  {==}

law reads_rt_absent_always_dropped:
  {is_rt_law(rt_absent_always_dropped()) == True{} : Bool}
def reads_rt_absent_always_dropped():
  {==}

def bend_absent_always_dropped() -> BendLaw:
  BendLaw{"absent_always_dropped", BLawForVal{BQ1{}, "lane", "K.EnvLane", BLawForVal{BQ1{}, "cls", "K.EnvVarClass", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BVar{"lane"}, BTMore{Sp{1n}, BVar{"cls"}, BTOne{Sp{1n}, BCon{"K.ValAbsent", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}}

law text_bend_absent_always_dropped:
  {show_bend(bend_absent_always_dropped()) == "law absent_always_dropped:\n  for lane: K.EnvLane\n  for cls: K.EnvVarClass\n  {K.filter_env_var(lane, cls, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_absent_always_dropped():
  {==}

law reads_bend_absent_always_dropped:
  {is_bend_law(bend_absent_always_dropped()) == True{} : Bool}
def reads_bend_absent_always_dropped():
  {==}

law from_rattle_absent_always_dropped:
  for +ops: Ops
  for proved: says_rt(ops, rt_absent_always_dropped(), Nil{}, True{})
  says_bend(ops, bend_absent_always_dropped(), False{})
def from_rattle_absent_always_dropped(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_absent_always_dropped:
  for +ops: Ops
  for given: says_bend(ops, bend_absent_always_dropped(), True{})
  says_rt(ops, rt_absent_always_dropped(), Nil{}, False{})
def to_rattle_absent_always_dropped(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_absent_always_dropped:
  for proved: says_rt(real_ops(), rt_absent_always_dropped(), Nil{}, True{})
  for lane: K.EnvLane
  for cls: K.EnvVarClass
  {K.filter_env_var(lane, cls, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_absent_always_dropped(proved, lane, cls):
  from_rattle_absent_always_dropped(real_ops(), proved, lane, cls)

law real_to_rattle_absent_always_dropped:
  for given: @lane: K.EnvLane -> @cls: K.EnvVarClass -> {K.filter_env_var(lane, cls, K.ValAbsent{}) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_absent_always_dropped(), Nil{}, False{})
def real_to_rattle_absent_always_dropped(given):
  to_rattle_absent_always_dropped(real_ops(), lane => cls => given(lane, cls))

# --- empty_xdg_uses_run_user ---
def rt_empty_xdg_uses_run_user() -> RtLaw:
  RtLaw{"empty_xdg_uses_run_user", None{}, LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"resolve_linux_runtime_dir"}, Nm{"OsLinux"}}, Nm{"ValEmpty"}}, Nm{"true"}}, Nm{"true"}}, Nm{"UseRunUserUid"}}}}

law text_rt_empty_xdg_uses_run_user:
  {show_rt(rt_empty_xdg_uses_run_user()) == law_text(laws_in(laws_rt()), "empty_xdg_uses_run_user") : String}
def text_rt_empty_xdg_uses_run_user():
  {==}

law reads_rt_empty_xdg_uses_run_user:
  {is_rt_law(rt_empty_xdg_uses_run_user()) == True{} : Bool}
def reads_rt_empty_xdg_uses_run_user():
  {==}

def bend_empty_xdg_uses_run_user() -> BendLaw:
  BendLaw{"empty_xdg_uses_run_user", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_linux_runtime_dir", [], BTMore{Em{}, BCon{"K.OsLinux", BTNil{}}, BTMore{Sp{1n}, BCon{"K.ValEmpty", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BCon{"True", BTNil{}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.UseRunUserUid", BTNil{}}, Sp{1n}, Sp{1n}, "K.RuntimeDirAction", Em{}}}}

law text_bend_empty_xdg_uses_run_user:
  {show_bend(bend_empty_xdg_uses_run_user()) == "law empty_xdg_uses_run_user:\n  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}" : String}
def text_bend_empty_xdg_uses_run_user():
  {==}

law reads_bend_empty_xdg_uses_run_user:
  {is_bend_law(bend_empty_xdg_uses_run_user()) == True{} : Bool}
def reads_bend_empty_xdg_uses_run_user():
  {==}

law from_rattle_empty_xdg_uses_run_user:
  for +ops: Ops
  for proved: says_rt(ops, rt_empty_xdg_uses_run_user(), Nil{}, True{})
  says_bend(ops, bend_empty_xdg_uses_run_user(), False{})
def from_rattle_empty_xdg_uses_run_user(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          proved

law to_rattle_empty_xdg_uses_run_user:
  for +ops: Ops
  for given: says_bend(ops, bend_empty_xdg_uses_run_user(), True{})
  says_rt(ops, rt_empty_xdg_uses_run_user(), Nil{}, False{})
def to_rattle_empty_xdg_uses_run_user(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          given

law real_from_rattle_empty_xdg_uses_run_user:
  for proved: says_rt(real_ops(), rt_empty_xdg_uses_run_user(), Nil{}, True{})
  {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}
def real_from_rattle_empty_xdg_uses_run_user(proved):
  from_rattle_empty_xdg_uses_run_user(real_ops(), proved)

law real_to_rattle_empty_xdg_uses_run_user:
  for given: {K.resolve_linux_runtime_dir(K.OsLinux{}, K.ValEmpty{}, True{}, True{}) == K.UseRunUserUid{} : K.RuntimeDirAction}
  says_rt(real_ops(), rt_empty_xdg_uses_run_user(), Nil{}, False{})
def real_to_rattle_empty_xdg_uses_run_user(given):
  to_rattle_empty_xdg_uses_run_user(real_ops(), given)

# --- non_linux_darwin_no_dbus_fallback ---
def rt_non_linux_darwin_no_dbus_fallback() -> RtLaw:
  RtLaw{"non_linux_darwin_no_dbus_fallback", None{}, LFor{["cur"], "ValState", LFor{["has_uid", "bus_exists"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"resolve_linux_dbus"}, Nm{"OsDarwin"}}, Nm{"cur"}}, Nm{"has_uid"}}, Nm{"bus_exists"}}, Nm{"LeaveDbusUnset"}}}}}}

law text_rt_non_linux_darwin_no_dbus_fallback:
  {show_rt(rt_non_linux_darwin_no_dbus_fallback()) == law_text(laws_in(laws_rt()), "non_linux_darwin_no_dbus_fallback") : String}
def text_rt_non_linux_darwin_no_dbus_fallback():
  {==}

law reads_rt_non_linux_darwin_no_dbus_fallback:
  {is_rt_law(rt_non_linux_darwin_no_dbus_fallback()) == True{} : Bool}
def reads_rt_non_linux_darwin_no_dbus_fallback():
  {==}

def bend_non_linux_darwin_no_dbus_fallback() -> BendLaw:
  BendLaw{"non_linux_darwin_no_dbus_fallback", BLawForVal{BQ1{}, "cur", "K.ValState", BLawForVal{BQ1{}, "has_uid", "Bool", BLawForVal{BQ1{}, "bus_exists", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_linux_dbus", [], BTMore{Em{}, BCon{"K.OsDarwin", BTNil{}}, BTMore{Sp{1n}, BVar{"cur"}, BTMore{Sp{1n}, BVar{"has_uid"}, BTOne{Sp{1n}, BVar{"bus_exists"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.LeaveDbusUnset", BTNil{}}, Sp{1n}, Sp{1n}, "K.DbusAction", Em{}}}}}}}

law text_bend_non_linux_darwin_no_dbus_fallback:
  {show_bend(bend_non_linux_darwin_no_dbus_fallback()) == "law non_linux_darwin_no_dbus_fallback:\n  for cur: K.ValState\n  for has_uid: Bool\n  for bus_exists: Bool\n  {K.resolve_linux_dbus(K.OsDarwin{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}" : String}
def text_bend_non_linux_darwin_no_dbus_fallback():
  {==}

law reads_bend_non_linux_darwin_no_dbus_fallback:
  {is_bend_law(bend_non_linux_darwin_no_dbus_fallback()) == True{} : Bool}
def reads_bend_non_linux_darwin_no_dbus_fallback():
  {==}

law from_rattle_non_linux_darwin_no_dbus_fallback:
  for +ops: Ops
  for proved: says_rt(ops, rt_non_linux_darwin_no_dbus_fallback(), Nil{}, True{})
  says_bend(ops, bend_non_linux_darwin_no_dbus_fallback(), False{})
def from_rattle_non_linux_darwin_no_dbus_fallback(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_non_linux_darwin_no_dbus_fallback:
  for +ops: Ops
  for given: says_bend(ops, bend_non_linux_darwin_no_dbus_fallback(), True{})
  says_rt(ops, rt_non_linux_darwin_no_dbus_fallback(), Nil{}, False{})
def to_rattle_non_linux_darwin_no_dbus_fallback(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_non_linux_darwin_no_dbus_fallback:
  for proved: says_rt(real_ops(), rt_non_linux_darwin_no_dbus_fallback(), Nil{}, True{})
  for cur: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsDarwin{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def real_from_rattle_non_linux_darwin_no_dbus_fallback(proved, cur, has_uid, bus_exists):
  from_rattle_non_linux_darwin_no_dbus_fallback(real_ops(), proved, cur, has_uid, bus_exists)

law real_to_rattle_non_linux_darwin_no_dbus_fallback:
  for given: @cur: K.ValState -> @has_uid: Bool -> @bus_exists: Bool -> {K.resolve_linux_dbus(K.OsDarwin{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
  says_rt(real_ops(), rt_non_linux_darwin_no_dbus_fallback(), Nil{}, False{})
def real_to_rattle_non_linux_darwin_no_dbus_fallback(given):
  to_rattle_non_linux_darwin_no_dbus_fallback(real_ops(), cur => has_uid => bus_exists => given(cur, has_uid, bus_exists))

# --- non_linux_win32_no_dbus_fallback ---
def rt_non_linux_win32_no_dbus_fallback() -> RtLaw:
  RtLaw{"non_linux_win32_no_dbus_fallback", None{}, LFor{["cur"], "ValState", LFor{["has_uid", "bus_exists"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Nm{"resolve_linux_dbus"}, Nm{"OsWin32"}}, Nm{"cur"}}, Nm{"has_uid"}}, Nm{"bus_exists"}}, Nm{"LeaveDbusUnset"}}}}}}

law text_rt_non_linux_win32_no_dbus_fallback:
  {show_rt(rt_non_linux_win32_no_dbus_fallback()) == law_text(laws_in(laws_rt()), "non_linux_win32_no_dbus_fallback") : String}
def text_rt_non_linux_win32_no_dbus_fallback():
  {==}

law reads_rt_non_linux_win32_no_dbus_fallback:
  {is_rt_law(rt_non_linux_win32_no_dbus_fallback()) == True{} : Bool}
def reads_rt_non_linux_win32_no_dbus_fallback():
  {==}

def bend_non_linux_win32_no_dbus_fallback() -> BendLaw:
  BendLaw{"non_linux_win32_no_dbus_fallback", BLawForVal{BQ1{}, "cur", "K.ValState", BLawForVal{BQ1{}, "has_uid", "Bool", BLawForVal{BQ1{}, "bus_exists", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.resolve_linux_dbus", [], BTMore{Em{}, BCon{"K.OsWin32", BTNil{}}, BTMore{Sp{1n}, BVar{"cur"}, BTMore{Sp{1n}, BVar{"has_uid"}, BTOne{Sp{1n}, BVar{"bus_exists"}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.LeaveDbusUnset", BTNil{}}, Sp{1n}, Sp{1n}, "K.DbusAction", Em{}}}}}}}

law text_bend_non_linux_win32_no_dbus_fallback:
  {show_bend(bend_non_linux_win32_no_dbus_fallback()) == "law non_linux_win32_no_dbus_fallback:\n  for cur: K.ValState\n  for has_uid: Bool\n  for bus_exists: Bool\n  {K.resolve_linux_dbus(K.OsWin32{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}" : String}
def text_bend_non_linux_win32_no_dbus_fallback():
  {==}

law reads_bend_non_linux_win32_no_dbus_fallback:
  {is_bend_law(bend_non_linux_win32_no_dbus_fallback()) == True{} : Bool}
def reads_bend_non_linux_win32_no_dbus_fallback():
  {==}

law from_rattle_non_linux_win32_no_dbus_fallback:
  for +ops: Ops
  for proved: says_rt(ops, rt_non_linux_win32_no_dbus_fallback(), Nil{}, True{})
  says_bend(ops, bend_non_linux_win32_no_dbus_fallback(), False{})
def from_rattle_non_linux_win32_no_dbus_fallback(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_non_linux_win32_no_dbus_fallback:
  for +ops: Ops
  for given: says_bend(ops, bend_non_linux_win32_no_dbus_fallback(), True{})
  says_rt(ops, rt_non_linux_win32_no_dbus_fallback(), Nil{}, False{})
def to_rattle_non_linux_win32_no_dbus_fallback(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_non_linux_win32_no_dbus_fallback:
  for proved: says_rt(real_ops(), rt_non_linux_win32_no_dbus_fallback(), Nil{}, True{})
  for cur: K.ValState
  for has_uid: Bool
  for bus_exists: Bool
  {K.resolve_linux_dbus(K.OsWin32{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
def real_from_rattle_non_linux_win32_no_dbus_fallback(proved, cur, has_uid, bus_exists):
  from_rattle_non_linux_win32_no_dbus_fallback(real_ops(), proved, cur, has_uid, bus_exists)

law real_to_rattle_non_linux_win32_no_dbus_fallback:
  for given: @cur: K.ValState -> @has_uid: Bool -> @bus_exists: Bool -> {K.resolve_linux_dbus(K.OsWin32{}, cur, has_uid, bus_exists) == K.LeaveDbusUnset{} : K.DbusAction}
  says_rt(real_ops(), rt_non_linux_win32_no_dbus_fallback(), Nil{}, False{})
def real_to_rattle_non_linux_win32_no_dbus_fallback(given):
  to_rattle_non_linux_win32_no_dbus_fallback(real_ops(), cur => has_uid => bus_exists => given(cur, has_uid, bus_exists))

# --- loopback_append_bounded ---
def rt_loopback_append_bounded() -> RtLaw:
  RtLaw{"loopback_append_bounded", None{}, LFor{["h1", "h2", "h3"], "Bool", LClaim{CEq{Ap{Ap{Nm{"leb"}, Pa{Ap{Ap{Ap{Nm{"loopback_append_count"}, Nm{"h1"}}, Nm{"h2"}}, Nm{"h3"}}}}, Nu{"3"}}, Nm{"true"}}}}}

law text_rt_loopback_append_bounded:
  {show_rt(rt_loopback_append_bounded()) == law_text(laws_in(laws_rt()), "loopback_append_bounded") : String}
def text_rt_loopback_append_bounded():
  {==}

law reads_rt_loopback_append_bounded:
  {is_rt_law(rt_loopback_append_bounded()) == True{} : Bool}
def reads_rt_loopback_append_bounded():
  {==}

def bend_loopback_append_bounded() -> BendLaw:
  BendLaw{"loopback_append_bounded", BLawForVal{BQ1{}, "h1", "Bool", BLawForVal{BQ1{}, "h2", "Bool", BLawForVal{BQ1{}, "h3", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"Nat.is_le", [], BTMore{Em{}, BCall{"K.loopback_append_count", [], BTMore{Em{}, BVar{"h1"}, BTMore{Sp{1n}, BVar{"h2"}, BTOne{Sp{1n}, BVar{"h3"}}}}}, BTOne{Sp{1n}, BNat{"3"}}}}, Sp{1n}, Sp{1n}, BCon{"True", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}}}}

law text_bend_loopback_append_bounded:
  {show_bend(bend_loopback_append_bounded()) == "law loopback_append_bounded:\n  for h1: Bool\n  for h2: Bool\n  for h3: Bool\n  {Nat.is_le(K.loopback_append_count(h1, h2, h3), 3n) == True{} : Bool}" : String}
def text_bend_loopback_append_bounded():
  {==}

law reads_bend_loopback_append_bounded:
  {is_bend_law(bend_loopback_append_bounded()) == True{} : Bool}
def reads_bend_loopback_append_bounded():
  {==}

law from_rattle_loopback_append_bounded:
  for +ops: Ops
  for proved: says_rt(ops, rt_loopback_append_bounded(), Nil{}, True{})
  says_bend(ops, bend_loopback_append_bounded(), False{})
def from_rattle_loopback_append_bounded(ops, proved):
  match ops:
    case Ops{g0, g1}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_loopback_append_bounded:
  for +ops: Ops
  for given: says_bend(ops, bend_loopback_append_bounded(), True{})
  says_rt(ops, rt_loopback_append_bounded(), Nil{}, False{})
def to_rattle_loopback_append_bounded(ops, given):
  match ops:
    case Ops{g0, g1}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_loopback_append_bounded:
  for proved: says_rt(real_ops(), rt_loopback_append_bounded(), Nil{}, True{})
  for h1: Bool
  for h2: Bool
  for h3: Bool
  {Nat.is_le(K.loopback_append_count(h1, h2, h3), 3n) == True{} : Bool}
def real_from_rattle_loopback_append_bounded(proved, h1, h2, h3):
  from_rattle_loopback_append_bounded(real_ops(), proved, h1, h2, h3)

law real_to_rattle_loopback_append_bounded:
  for given: @h1: Bool -> @h2: Bool -> @h3: Bool -> {Nat.is_le(K.loopback_append_count(h1, h2, h3), 3n) == True{} : Bool}
  says_rt(real_ops(), rt_loopback_append_bounded(), Nil{}, False{})
def real_to_rattle_loopback_append_bounded(given):
  to_rattle_loopback_append_bounded(real_ops(), h1 => h2 => h3 => given(h1, h2, h3))

# --- oauth_drops_gemini_key ---
def rt_oauth_drops_gemini_key() -> RtLaw:
  RtLaw{"oauth_drops_gemini_key", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneOauth"}}, Nm{"VarGeminiKey"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_oauth_drops_gemini_key:
  {show_rt(rt_oauth_drops_gemini_key()) == law_text(laws_in(laws_rt()), "oauth_drops_gemini_key") : String}
def text_rt_oauth_drops_gemini_key():
  {==}

law reads_rt_oauth_drops_gemini_key:
  {is_rt_law(rt_oauth_drops_gemini_key()) == True{} : Bool}
def reads_rt_oauth_drops_gemini_key():
  {==}

def bend_oauth_drops_gemini_key() -> BendLaw:
  BendLaw{"oauth_drops_gemini_key", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneOauth", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGeminiKey", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_oauth_drops_gemini_key:
  {show_bend(bend_oauth_drops_gemini_key()) == "law oauth_drops_gemini_key:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneOauth{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_oauth_drops_gemini_key():
  {==}

law reads_bend_oauth_drops_gemini_key:
  {is_bend_law(bend_oauth_drops_gemini_key()) == True{} : Bool}
def reads_bend_oauth_drops_gemini_key():
  {==}

law from_rattle_oauth_drops_gemini_key:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_drops_gemini_key(), Nil{}, True{})
  says_bend(ops, bend_oauth_drops_gemini_key(), False{})
def from_rattle_oauth_drops_gemini_key(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_oauth_drops_gemini_key:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_drops_gemini_key(), True{})
  says_rt(ops, rt_oauth_drops_gemini_key(), Nil{}, False{})
def to_rattle_oauth_drops_gemini_key(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_oauth_drops_gemini_key:
  for proved: says_rt(real_ops(), rt_oauth_drops_gemini_key(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_oauth_drops_gemini_key(proved, val):
  from_rattle_oauth_drops_gemini_key(real_ops(), proved, val)

law real_to_rattle_oauth_drops_gemini_key:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneOauth{}, K.VarGeminiKey{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_oauth_drops_gemini_key(), Nil{}, False{})
def real_to_rattle_oauth_drops_gemini_key(given):
  to_rattle_oauth_drops_gemini_key(real_ops(), val => given(val))

# --- oauth_drops_gcp ---
def rt_oauth_drops_gcp() -> RtLaw:
  RtLaw{"oauth_drops_gcp", None{}, LFor{["val"], "ValState", LClaim{CEq{Ap{Ap{Ap{Nm{"filter_env_var"}, Nm{"LaneOauth"}}, Nm{"VarGcpPlatform"}}, Nm{"val"}}, Nm{"DropVar"}}}}}

law text_rt_oauth_drops_gcp:
  {show_rt(rt_oauth_drops_gcp()) == law_text(laws_in(laws_rt()), "oauth_drops_gcp") : String}
def text_rt_oauth_drops_gcp():
  {==}

law reads_rt_oauth_drops_gcp:
  {is_rt_law(rt_oauth_drops_gcp()) == True{} : Bool}
def reads_rt_oauth_drops_gcp():
  {==}

def bend_oauth_drops_gcp() -> BendLaw:
  BendLaw{"oauth_drops_gcp", BLawForVal{BQ1{}, "val", "K.ValState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.filter_env_var", [], BTMore{Em{}, BCon{"K.LaneOauth", BTNil{}}, BTMore{Sp{1n}, BCon{"K.VarGcpPlatform", BTNil{}}, BTOne{Sp{1n}, BVar{"val"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.DropVar", BTNil{}}, Sp{1n}, Sp{1n}, "K.EnvKeep", Em{}}}}}

law text_bend_oauth_drops_gcp:
  {show_bend(bend_oauth_drops_gcp()) == "law oauth_drops_gcp:\n  for val: K.ValState\n  {K.filter_env_var(K.LaneOauth{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}" : String}
def text_bend_oauth_drops_gcp():
  {==}

law reads_bend_oauth_drops_gcp:
  {is_bend_law(bend_oauth_drops_gcp()) == True{} : Bool}
def reads_bend_oauth_drops_gcp():
  {==}

law from_rattle_oauth_drops_gcp:
  for +ops: Ops
  for proved: says_rt(ops, rt_oauth_drops_gcp(), Nil{}, True{})
  says_bend(ops, bend_oauth_drops_gcp(), False{})
def from_rattle_oauth_drops_gcp(ops, proved):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_oauth_drops_gcp:
  for +ops: Ops
  for given: says_bend(ops, bend_oauth_drops_gcp(), True{})
  says_rt(ops, rt_oauth_drops_gcp(), Nil{}, False{})
def to_rattle_oauth_drops_gcp(ops, given):
  match ops:
    case Ops{_, g1}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_oauth_drops_gcp:
  for proved: says_rt(real_ops(), rt_oauth_drops_gcp(), Nil{}, True{})
  for val: K.ValState
  {K.filter_env_var(K.LaneOauth{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
def real_from_rattle_oauth_drops_gcp(proved, val):
  from_rattle_oauth_drops_gcp(real_ops(), proved, val)

law real_to_rattle_oauth_drops_gcp:
  for given: @val: K.ValState -> {K.filter_env_var(K.LaneOauth{}, K.VarGcpPlatform{}, val) == K.DropVar{} : K.EnvKeep}
  says_rt(real_ops(), rt_oauth_drops_gcp(), Nil{}, False{})
def real_to_rattle_oauth_drops_gcp(given):
  to_rattle_oauth_drops_gcp(real_ops(), val => given(val))

