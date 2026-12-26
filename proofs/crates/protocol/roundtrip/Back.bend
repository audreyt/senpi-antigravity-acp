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


# ---------------------------------------------------------------------------
# Crate table (constructors, signatures, and bijections proved against spec()).
# ---------------------------------------------------------------------------
type Ty is Data:
  Big{}
  Num{}
  Boo{}
  T_ErrClass{}
  T_NoticeAction{}
  T_McpMethod{}
  T_HttpRoute{}
  T_BodyReadStatus{}
  T_HttpMethod{}
  T_RpcFrameKind{}
  T_ClientTransportState{}
  T_SubAppendVerdict{}

def El(t: Ty) -> Data:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_ErrClass{}: K.ErrClass
    case T_NoticeAction{}: K.NoticeAction
    case T_McpMethod{}: K.McpMethod
    case T_HttpRoute{}: K.HttpRoute
    case T_BodyReadStatus{}: K.BodyReadStatus
    case T_HttpMethod{}: K.HttpMethod
    case T_RpcFrameKind{}: K.RpcFrameKind
    case T_ClientTransportState{}: K.ClientTransportState
    case T_SubAppendVerdict{}: K.SubAppendVerdict

def OrigTy(t: Ty) -> Type:
  match t:
    case Big{}: B.Bin
    case Num{}: Nat
    case Boo{}: Bool
    case T_ErrClass{}: K.ErrClass
    case T_NoticeAction{}: K.NoticeAction
    case T_McpMethod{}: K.McpMethod
    case T_HttpRoute{}: K.HttpRoute
    case T_BodyReadStatus{}: K.BodyReadStatus
    case T_HttpMethod{}: K.HttpMethod
    case T_RpcFrameKind{}: K.RpcFrameKind
    case T_ClientTransportState{}: K.ClientTransportState
    case T_SubAppendVerdict{}: K.SubAppendVerdict

def antt_type(t: Ty) -> String:
  match t:
    case Big{}: "ℕ"
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_ErrClass{}: "ErrClass"
    case T_NoticeAction{}: "NoticeAction"
    case T_McpMethod{}: "McpMethod"
    case T_HttpRoute{}: "HttpRoute"
    case T_BodyReadStatus{}: "BodyReadStatus"
    case T_HttpMethod{}: "HttpMethod"
    case T_RpcFrameKind{}: "RpcFrameKind"
    case T_ClientTransportState{}: "ClientTransportState"
    case T_SubAppendVerdict{}: "SubAppendVerdict"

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

def fits_check_sub_output_append_fits(+a0: Nat, +a1: Nat, +a2: Nat) -> Bool:
  match a0 a1 a2:
    case +cur_len +add_len +max_len:
      B.fits_u64(Nat.add(cur_len, add_len))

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

def c_ErrAborted(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ErrClass{}, K.ErrAborted{}}
    case _: Bad{}

def c_ErrAuth(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ErrClass{}, K.ErrAuth{}}
    case _: Bad{}

def c_ErrRateLimit(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ErrClass{}, K.ErrRateLimit{}}
    case _: Bad{}

def c_ErrOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ErrClass{}, K.ErrOther{}}
    case _: Bad{}

def c_NoticeIgnore(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_NoticeAction{}, K.NoticeIgnore{}}
    case _: Bad{}

def c_NoticeHold(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_NoticeAction{}, K.NoticeHold{}}
    case _: Bad{}

def c_NoticeFlush(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_NoticeAction{}, K.NoticeFlush{}}
    case _: Bad{}

def c_NoticeTrigger429(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_NoticeAction{}, K.NoticeTrigger429{}}
    case _: Bad{}

def c_McpInit(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_McpMethod{}, K.McpInit{}}
    case _: Bad{}

def c_McpPingOrDiscover(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_McpMethod{}, K.McpPingOrDiscover{}}
    case _: Bad{}

def c_McpToolsList(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_McpMethod{}, K.McpToolsList{}}
    case _: Bad{}

def c_McpToolsCall(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_McpMethod{}, K.McpToolsCall{}}
    case _: Bad{}

def c_McpUnknown(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_McpMethod{}, K.McpUnknown{}}
    case _: Bad{}

def c_Route404(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route404{}}
    case _: Bad{}

def c_Route401(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route401{}}
    case _: Bad{}

def c_Route405(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route405{}}
    case _: Bad{}

def c_Route204(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route204{}}
    case _: Bad{}

def c_Route413(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route413{}}
    case _: Bad{}

def c_RouteSilentDrop(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.RouteSilentDrop{}}
    case _: Bad{}

def c_Route400Parse(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route400Parse{}}
    case _: Bad{}

def c_Route400Invalid(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route400Invalid{}}
    case _: Bad{}

def c_Route202Notify(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.Route202Notify{}}
    case _: Bad{}

def c_RouteRpcResult(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.RouteRpcResult{}}
    case _: Bad{}

def c_RouteRpcToolsCall(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.RouteRpcToolsCall{}}
    case _: Bad{}

def c_RouteRpcMethodNotFound(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpRoute{}, K.RouteRpcMethodNotFound{}}
    case _: Bad{}

def c_BodyNotRead(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BodyReadStatus{}, K.BodyNotRead{}}
    case _: Bad{}

def c_BodyOk(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BodyReadStatus{}, K.BodyOk{}}
    case _: Bad{}

def c_BodyTooLarge(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BodyReadStatus{}, K.BodyTooLarge{}}
    case _: Bad{}

def c_BodyAborted(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_BodyReadStatus{}, K.BodyAborted{}}
    case _: Bad{}

def c_HttpGet(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpMethod{}, K.HttpGet{}}
    case _: Bad{}

def c_HttpPost(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpMethod{}, K.HttpPost{}}
    case _: Bad{}

def c_HttpDelete(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpMethod{}, K.HttpDelete{}}
    case _: Bad{}

def c_HttpOther(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_HttpMethod{}, K.HttpOther{}}
    case _: Bad{}

def c_FrameIgnore(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RpcFrameKind{}, K.FrameIgnore{}}
    case _: Bad{}

def c_FrameMatchResponse(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RpcFrameKind{}, K.FrameMatchResponse{}}
    case _: Bad{}

def c_FrameServerRequest(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RpcFrameKind{}, K.FrameServerRequest{}}
    case _: Bad{}

def c_FrameNotification(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_RpcFrameKind{}, K.FrameNotification{}}
    case _: Bad{}

def c_ConnOpen(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ClientTransportState{}, K.ConnOpen{}}
    case _: Bad{}

def c_ConnClosed(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_ClientTransportState{}, K.ConnClosed{}}
    case _: Bad{}

def c_SubAccept(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SubAppendVerdict{}, K.SubAccept{}}
    case _: Bad{}

def c_SubOverflowCancel(xs: List<&2, Val>) -> Val:
  match xs:
    case Nil{}: Ok{T_SubAppendVerdict{}, K.SubOverflowCancel{}}
    case _: Bad{}

def g_check_sub_output_append_fits(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{Boo{}, fits_check_sub_output_append_fits(a0, a1, a2)}
    case _: Bad{}

def f_classify_error(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Nil{}}}}: Ok{T_ErrClass{}, K.classify_error(a0, a1, a2)}
    case _: Bad{}

def f_keep_conversation_on_error(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ErrClass{}, +a0}, Nil{}}: Ok{Boo{}, K.keep_conversation_on_error(a0)}
    case _: Bad{}

def f_notice_step_eval(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Nil{}}}}}: Ok{T_NoticeAction{}, K.notice_step_eval(a0, a1, a2, a3)}
    case _: Bad{}

def f_step_notice(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Num{}, +a3}, Con{Ok{Num{}, +a4}, Nil{}}}}}}: Ok{T_NoticeAction{}, K.step_notice(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_route_bridge_rpc(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_McpMethod{}, +a0}, Con{Ok{Boo{}, +a1}, Nil{}}}: Ok{T_HttpRoute{}, K.route_bridge_rpc(a0, a1)}
    case _: Bad{}

def f_route_bridge_body_ok(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{T_McpMethod{}, +a4}, Con{Ok{Boo{}, +a5}, Nil{}}}}}}}: Ok{T_HttpRoute{}, K.route_bridge_body_ok(a0, a1, a2, a3, a4, a5)}
    case _: Bad{}

def f_route_bridge_post(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_BodyReadStatus{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{T_McpMethod{}, +a5}, Con{Ok{Boo{}, +a6}, Nil{}}}}}}}}: Ok{T_HttpRoute{}, K.route_bridge_post(a0, a1, a2, a3, a4, a5, a6)}
    case _: Bad{}

def f_route_bridge_http(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{T_HttpMethod{}, +a2}, Con{Ok{T_BodyReadStatus{}, +a3}, Con{Ok{Boo{}, +a4}, Con{Ok{Boo{}, +a5}, Con{Ok{Boo{}, +a6}, Con{Ok{Boo{}, +a7}, Con{Ok{T_McpMethod{}, +a8}, Con{Ok{Boo{}, +a9}, Nil{}}}}}}}}}}}: Ok{T_HttpRoute{}, K.route_bridge_http(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)}
    case _: Bad{}

def f_classify_jsonrpc_frame(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Con{Ok{Boo{}, +a1}, Con{Ok{Boo{}, +a2}, Con{Ok{Boo{}, +a3}, Con{Ok{Boo{}, +a4}, Nil{}}}}}}: Ok{T_RpcFrameKind{}, K.classify_jsonrpc_frame(a0, a1, a2, a3, a4)}
    case _: Bad{}

def f_on_stdin_error(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{T_ClientTransportState{}, +a0}, Nil{}}: Ok{T_ClientTransportState{}, K.on_stdin_error(a0)}
    case _: Bad{}

def f_sub_verdict_of(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Boo{}, +a0}, Nil{}}: Ok{T_SubAppendVerdict{}, K.sub_verdict_of(a0)}
    case _: Bad{}

def f_check_sub_output_append(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, +a0}, Con{Ok{Num{}, +a1}, Con{Ok{Num{}, +a2}, Nil{}}}}: Ok{T_SubAppendVerdict{}, K.check_sub_output_append(a0, a1, a2)}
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
    case Con{Ok{Boo{}, c}, Con{Ok{T_ErrClass{}, x}, Con{Ok{T_ErrClass{}, y}, Nil{}}}}: Ok{T_ErrClass{}, Bool.pick(K.ErrClass, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_NoticeAction{}, x}, Con{Ok{T_NoticeAction{}, y}, Nil{}}}}: Ok{T_NoticeAction{}, Bool.pick(K.NoticeAction, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_McpMethod{}, x}, Con{Ok{T_McpMethod{}, y}, Nil{}}}}: Ok{T_McpMethod{}, Bool.pick(K.McpMethod, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HttpRoute{}, x}, Con{Ok{T_HttpRoute{}, y}, Nil{}}}}: Ok{T_HttpRoute{}, Bool.pick(K.HttpRoute, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_BodyReadStatus{}, x}, Con{Ok{T_BodyReadStatus{}, y}, Nil{}}}}: Ok{T_BodyReadStatus{}, Bool.pick(K.BodyReadStatus, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_HttpMethod{}, x}, Con{Ok{T_HttpMethod{}, y}, Nil{}}}}: Ok{T_HttpMethod{}, Bool.pick(K.HttpMethod, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_RpcFrameKind{}, x}, Con{Ok{T_RpcFrameKind{}, y}, Nil{}}}}: Ok{T_RpcFrameKind{}, Bool.pick(K.RpcFrameKind, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_ClientTransportState{}, x}, Con{Ok{T_ClientTransportState{}, y}, Nil{}}}}: Ok{T_ClientTransportState{}, Bool.pick(K.ClientTransportState, c, x, y)}
    case Con{Ok{Boo{}, c}, Con{Ok{T_SubAppendVerdict{}, x}, Con{Ok{T_SubAppendVerdict{}, y}, Nil{}}}}: Ok{T_SubAppendVerdict{}, Bool.pick(K.SubAppendVerdict, c, x, y)}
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
  lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 65), _ => lazy_val(String.eq(r, "borted"), _ => c_BodyAborted(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "otRead"), _ => c_BodyNotRead(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "k"), _ => c_BodyOk(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => lazy_val(String.eq(r, "ooLarge"), _ => c_BodyTooLarge(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_8(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_9(xs, c, r)

def name_t_go_7(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 121), _ => name_t_n_8(xs, r), _ => Bad{})

def name_t_n_6(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_7(xs, c, r)

def name_t_go_5(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_6(xs, r), _ => Bad{})

def name_t_n_4(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_5(xs, c, r)

def name_t_go_3(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_4(xs, r), _ => Bad{})

def name_t_n_2(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_3(xs, c, r)

def name_t_n_10(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "onnOpen"), _ => c_ConnOpen(xs), _ => lazy_val(String.eq(s, "onnClosed"), _ => c_ConnClosed(xs), _ => Bad{}))

def name_t_n_17(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "borted"), _ => c_ErrAborted(xs), _ => lazy_val(String.eq(s, "uth"), _ => c_ErrAuth(xs), _ => Bad{}))

def name_t_go_16(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_eq(c, 65), _ => name_t_n_17(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ther"), _ => c_ErrOther(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => lazy_val(String.eq(r, "ateLimit"), _ => c_ErrRateLimit(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_15(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_16(xs, c, r)

def name_t_go_14(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_15(xs, r), _ => Bad{})

def name_t_n_13(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_14(xs, c, r)

def name_t_go_12(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_13(xs, r), _ => Bad{})

def name_t_n_11(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_12(xs, c, r)

def name_t_go_27(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "gnore"), _ => c_FrameIgnore(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 77), _ => lazy_val(String.eq(r, "atchResponse"), _ => c_FrameMatchResponse(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 78), _ => lazy_val(String.eq(r, "otification"), _ => c_FrameNotification(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "erverRequest"), _ => c_FrameServerRequest(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_26(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_27(xs, c, r)

def name_t_go_25(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_26(xs, r), _ => Bad{})

def name_t_n_24(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_25(xs, c, r)

def name_t_go_23(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 109), _ => name_t_n_24(xs, r), _ => Bad{})

def name_t_n_22(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_23(xs, c, r)

def name_t_go_21(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 97), _ => name_t_n_22(xs, r), _ => Bad{})

def name_t_n_20(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_21(xs, c, r)

def name_t_go_19(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_20(xs, r), _ => Bad{})

def name_t_n_18(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_19(xs, c, r)

def name_t_go_35(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 79), _ => lazy_val(U32.is_lt(c, 71), _ => lazy_val(U32.is_eq(c, 68), _ => lazy_val(String.eq(r, "elete"), _ => c_HttpDelete(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 71), _ => lazy_val(String.eq(r, "et"), _ => c_HttpGet(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 79), _ => lazy_val(String.eq(r, "ther"), _ => c_HttpOther(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "ost"), _ => c_HttpPost(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_34(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_35(xs, c, r)

def name_t_go_33(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 112), _ => name_t_n_34(xs, r), _ => Bad{})

def name_t_n_32(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_33(xs, c, r)

def name_t_go_31(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_32(xs, r), _ => Bad{})

def name_t_n_30(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_31(xs, c, r)

def name_t_go_29(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_30(xs, r), _ => Bad{})

def name_t_n_28(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_29(xs, c, r)

def name_t_n_42(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "oolsList"), _ => c_McpToolsList(xs), _ => lazy_val(String.eq(s, "oolsCall"), _ => c_McpToolsCall(xs), _ => Bad{}))

def name_t_go_41(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_lt(c, 80), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "nit"), _ => c_McpInit(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 80), _ => lazy_val(String.eq(r, "ingOrDiscover"), _ => c_McpPingOrDiscover(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 85), _ => lazy_val(U32.is_eq(c, 84), _ => name_t_n_42(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 85), _ => lazy_val(String.eq(r, "nknown"), _ => c_McpUnknown(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_40(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_41(xs, c, r)

def name_t_go_39(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 112), _ => name_t_n_40(xs, r), _ => Bad{})

def name_t_n_38(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_39(xs, c, r)

def name_t_go_37(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_38(xs, r), _ => Bad{})

def name_t_n_36(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_37(xs, c, r)

def name_t_go_54(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 73), _ => lazy_val(U32.is_lt(c, 72), _ => lazy_val(U32.is_eq(c, 70), _ => lazy_val(String.eq(r, "lush"), _ => c_NoticeFlush(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 72), _ => lazy_val(String.eq(r, "old"), _ => c_NoticeHold(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 84), _ => lazy_val(U32.is_eq(c, 73), _ => lazy_val(String.eq(r, "gnore"), _ => c_NoticeIgnore(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 84), _ => lazy_val(String.eq(r, "rigger429"), _ => c_NoticeTrigger429(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_53(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_54(xs, c, r)

def name_t_go_52(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_53(xs, r), _ => Bad{})

def name_t_n_51(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_52(xs, c, r)

def name_t_go_50(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 99), _ => name_t_n_51(xs, r), _ => Bad{})

def name_t_n_49(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_50(xs, c, r)

def name_t_go_48(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_49(xs, r), _ => Bad{})

def name_t_n_47(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_48(xs, c, r)

def name_t_go_46(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_47(xs, r), _ => Bad{})

def name_t_n_45(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_46(xs, c, r)

def name_t_go_44(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_45(xs, r), _ => Bad{})

def name_t_n_43(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_44(xs, c, r)

def name_t_n_65(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "04"), _ => c_Route204(xs), _ => lazy_val(String.eq(s, "02Notify"), _ => c_Route202Notify(xs), _ => Bad{}))

def name_t_n_70(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "Parse"), _ => c_Route400Parse(xs), _ => lazy_val(String.eq(s, "Invalid"), _ => c_Route400Invalid(xs), _ => Bad{}))

def name_t_go_69(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 52), _ => lazy_val(U32.is_lt(c, 49), _ => lazy_val(U32.is_eq(c, 48), _ => name_t_n_70(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 49), _ => lazy_val(String.eq(r, ""), _ => c_Route401(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 53), _ => lazy_val(U32.is_eq(c, 52), _ => lazy_val(String.eq(r, ""), _ => c_Route404(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 53), _ => lazy_val(String.eq(r, ""), _ => c_Route405(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_68(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_69(xs, c, r)

def name_t_go_67(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 49), _ => lazy_val(U32.is_eq(c, 48), _ => name_t_n_68(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 49), _ => lazy_val(String.eq(r, "3"), _ => c_Route413(xs), _ => Bad{}), _ => Bad{}))

def name_t_n_66(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_67(xs, c, r)

def name_t_n_71(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "pcResult"), _ => c_RouteRpcResult(xs), _ => lazy_val(String.eq(s, "pcToolsCall"), _ => c_RouteRpcToolsCall(xs), _ => lazy_val(String.eq(s, "pcMethodNotFound"), _ => c_RouteRpcMethodNotFound(xs), _ => Bad{})))

def name_t_go_64(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_lt(c, 52), _ => lazy_val(U32.is_eq(c, 50), _ => name_t_n_65(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 52), _ => name_t_n_66(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_71(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 83), _ => lazy_val(String.eq(r, "ilentDrop"), _ => c_RouteSilentDrop(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_63(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_64(xs, c, r)

def name_t_go_62(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_63(xs, r), _ => Bad{})

def name_t_n_61(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_62(xs, c, r)

def name_t_go_60(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_61(xs, r), _ => Bad{})

def name_t_n_59(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_60(xs, c, r)

def name_t_go_58(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 117), _ => name_t_n_59(xs, r), _ => Bad{})

def name_t_n_57(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_58(xs, c, r)

def name_t_go_56(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_57(xs, r), _ => Bad{})

def name_t_n_55(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_56(xs, c, r)

def name_t_n_72(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "ubAccept"), _ => c_SubAccept(xs), _ => lazy_val(String.eq(s, "ubOverflowCancel"), _ => c_SubOverflowCancel(xs), _ => Bad{}))

def name_t_n_73(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "it_and"), _ => p_bit_and(xs), _ => lazy_val(String.eq(s, "it_or"), _ => p_bit_or(xs), _ => lazy_val(String.eq(s, "it_xor"), _ => p_bit_xor(xs), _ => Bad{})))

def name_t_n_76(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eck_sub_output_append_fits"), _ => g_check_sub_output_append_fits(xs), _ => lazy_val(String.eq(s, "eck_sub_output_append"), _ => f_check_sub_output_append(xs), _ => Bad{}))

def name_t_n_77(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "assify_error"), _ => f_classify_error(xs), _ => lazy_val(String.eq(s, "assify_jsonrpc_frame"), _ => f_classify_jsonrpc_frame(xs), _ => Bad{}))

def name_t_go_75(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 104), _ => name_t_n_76(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_77(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "nd"), _ => p_cond(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_74(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_75(xs, c, r)

def name_t_n_78(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "eb"), _ => p_leb(xs), _ => lazy_val(String.eq(s, "tb"), _ => p_ltb(xs), _ => Bad{}))

def name_t_n_79(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "in"), _ => p_min(xs), _ => lazy_val(String.eq(s, "ax"), _ => p_max(xs), _ => Bad{}))

def name_t_n_80(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "otice_step_eval"), _ => f_notice_step_eval(xs), _ => lazy_val(String.eq(s, "ot"), _ => p_not(xs), _ => Bad{}))

def name_t_go_106(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 112), _ => lazy_val(U32.is_lt(c, 104), _ => lazy_val(U32.is_eq(c, 98), _ => lazy_val(String.eq(r, "ody_ok"), _ => f_route_bridge_body_ok(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 104), _ => lazy_val(String.eq(r, "ttp"), _ => f_route_bridge_http(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 112), _ => lazy_val(String.eq(r, "ost"), _ => f_route_bridge_post(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => lazy_val(String.eq(r, "pc"), _ => f_route_bridge_rpc(xs), _ => Bad{}), _ => Bad{})))

def name_t_n_105(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_106(xs, c, r)

def name_t_go_104(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_105(xs, r), _ => Bad{})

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
  lazy_val(U32.is_eq(c, 103), _ => name_t_n_101(xs, r), _ => Bad{})

def name_t_n_99(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_100(xs, c, r)

def name_t_go_98(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 100), _ => name_t_n_99(xs, r), _ => Bad{})

def name_t_n_97(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_98(xs, c, r)

def name_t_go_96(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 105), _ => name_t_n_97(xs, r), _ => Bad{})

def name_t_n_95(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_96(xs, c, r)

def name_t_go_94(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 114), _ => name_t_n_95(xs, r), _ => Bad{})

def name_t_n_93(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_94(xs, c, r)

def name_t_go_92(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 98), _ => name_t_n_93(xs, r), _ => Bad{})

def name_t_n_91(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_92(xs, c, r)

def name_t_go_90(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 95), _ => name_t_n_91(xs, r), _ => Bad{})

def name_t_n_89(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_90(xs, c, r)

def name_t_go_88(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 101), _ => name_t_n_89(xs, r), _ => Bad{})

def name_t_n_87(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_88(xs, c, r)

def name_t_go_86(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 116), _ => name_t_n_87(xs, r), _ => Bad{})

def name_t_n_85(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_86(xs, c, r)

def name_t_go_84(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 117), _ => name_t_n_85(xs, r), _ => Bad{})

def name_t_n_83(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_84(xs, c, r)

def name_t_go_82(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_eq(c, 111), _ => name_t_n_83(xs, r), _ => Bad{})

def name_t_n_81(+xs: List<&2, Val>, +s: String) -> Val:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: name_t_go_82(xs, c, r)

def name_t_n_107(+xs: List<&2, Val>, +s: String) -> Val:
  lazy_val(String.eq(s, "uc"), _ => c_suc(xs), _ => lazy_val(String.eq(s, "tep_notice"), _ => f_step_notice(xs), _ => lazy_val(String.eq(s, "ub_verdict_of"), _ => f_sub_verdict_of(xs), _ => Bad{})))

def name_t_go_1(+xs: List<&2, Val>, +c: U32, +r: String) -> Val:
  lazy_val(U32.is_lt(c, 101), _ => lazy_val(U32.is_lt(c, 77), _ => lazy_val(U32.is_lt(c, 69), _ => lazy_val(U32.is_lt(c, 67), _ => lazy_val(U32.is_eq(c, 66), _ => name_t_n_2(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 67), _ => name_t_n_10(xs, r), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 70), _ => lazy_val(U32.is_eq(c, 69), _ => name_t_n_11(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 72), _ => lazy_val(U32.is_eq(c, 70), _ => name_t_n_18(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 72), _ => name_t_n_28(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 83), _ => lazy_val(U32.is_lt(c, 78), _ => lazy_val(U32.is_eq(c, 77), _ => name_t_n_36(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 82), _ => lazy_val(U32.is_eq(c, 78), _ => name_t_n_43(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 82), _ => name_t_n_55(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 98), _ => lazy_val(U32.is_eq(c, 83), _ => name_t_n_72(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 99), _ => lazy_val(U32.is_eq(c, 98), _ => name_t_n_73(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 99), _ => name_t_n_74(xs, r), _ => Bad{}))))), _ => lazy_val(U32.is_lt(c, 110), _ => lazy_val(U32.is_lt(c, 107), _ => lazy_val(U32.is_lt(c, 102), _ => lazy_val(U32.is_eq(c, 101), _ => lazy_val(String.eq(r, "qb"), _ => p_eqb(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 102), _ => lazy_val(String.eq(r, "alse"), _ => c_false(xs), _ => Bad{}), _ => Bad{})), _ => lazy_val(U32.is_lt(c, 108), _ => lazy_val(U32.is_eq(c, 107), _ => lazy_val(String.eq(r, "eep_conversation_on_error"), _ => f_keep_conversation_on_error(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 109), _ => lazy_val(U32.is_eq(c, 108), _ => name_t_n_78(xs, r), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 109), _ => name_t_n_79(xs, r), _ => Bad{})))), _ => lazy_val(U32.is_lt(c, 115), _ => lazy_val(U32.is_lt(c, 111), _ => lazy_val(U32.is_eq(c, 110), _ => name_t_n_80(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 114), _ => lazy_val(U32.is_eq(c, 111), _ => lazy_val(String.eq(r, "n_stdin_error"), _ => f_on_stdin_error(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 114), _ => name_t_n_81(xs, r), _ => Bad{}))), _ => lazy_val(U32.is_lt(c, 116), _ => lazy_val(U32.is_eq(c, 115), _ => name_t_n_107(xs, r), _ => Bad{}), _ => lazy_val(U32.is_lt(c, 122), _ => lazy_val(U32.is_eq(c, 116), _ => lazy_val(String.eq(r, "rue"), _ => c_true(xs), _ => Bad{}), _ => Bad{}), _ => lazy_val(U32.is_eq(c, 122), _ => lazy_val(String.eq(r, "ero"), _ => c_zero(xs), _ => Bad{}), _ => Bad{}))))))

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
    case Ok{T_ErrClass{}, K.ErrAborted{}}: Some{Open{"ErrAborted", []}}
    case Ok{T_ErrClass{}, K.ErrAuth{}}: Some{Open{"ErrAuth", []}}
    case Ok{T_ErrClass{}, K.ErrRateLimit{}}: Some{Open{"ErrRateLimit", []}}
    case Ok{T_ErrClass{}, K.ErrOther{}}: Some{Open{"ErrOther", []}}
    case Ok{T_NoticeAction{}, K.NoticeIgnore{}}: Some{Open{"NoticeIgnore", []}}
    case Ok{T_NoticeAction{}, K.NoticeHold{}}: Some{Open{"NoticeHold", []}}
    case Ok{T_NoticeAction{}, K.NoticeFlush{}}: Some{Open{"NoticeFlush", []}}
    case Ok{T_NoticeAction{}, K.NoticeTrigger429{}}: Some{Open{"NoticeTrigger429", []}}
    case Ok{T_McpMethod{}, K.McpInit{}}: Some{Open{"McpInit", []}}
    case Ok{T_McpMethod{}, K.McpPingOrDiscover{}}: Some{Open{"McpPingOrDiscover", []}}
    case Ok{T_McpMethod{}, K.McpToolsList{}}: Some{Open{"McpToolsList", []}}
    case Ok{T_McpMethod{}, K.McpToolsCall{}}: Some{Open{"McpToolsCall", []}}
    case Ok{T_McpMethod{}, K.McpUnknown{}}: Some{Open{"McpUnknown", []}}
    case Ok{T_HttpRoute{}, K.Route404{}}: Some{Open{"Route404", []}}
    case Ok{T_HttpRoute{}, K.Route401{}}: Some{Open{"Route401", []}}
    case Ok{T_HttpRoute{}, K.Route405{}}: Some{Open{"Route405", []}}
    case Ok{T_HttpRoute{}, K.Route204{}}: Some{Open{"Route204", []}}
    case Ok{T_HttpRoute{}, K.Route413{}}: Some{Open{"Route413", []}}
    case Ok{T_HttpRoute{}, K.RouteSilentDrop{}}: Some{Open{"RouteSilentDrop", []}}
    case Ok{T_HttpRoute{}, K.Route400Parse{}}: Some{Open{"Route400Parse", []}}
    case Ok{T_HttpRoute{}, K.Route400Invalid{}}: Some{Open{"Route400Invalid", []}}
    case Ok{T_HttpRoute{}, K.Route202Notify{}}: Some{Open{"Route202Notify", []}}
    case Ok{T_HttpRoute{}, K.RouteRpcResult{}}: Some{Open{"RouteRpcResult", []}}
    case Ok{T_HttpRoute{}, K.RouteRpcToolsCall{}}: Some{Open{"RouteRpcToolsCall", []}}
    case Ok{T_HttpRoute{}, K.RouteRpcMethodNotFound{}}: Some{Open{"RouteRpcMethodNotFound", []}}
    case Ok{T_BodyReadStatus{}, K.BodyNotRead{}}: Some{Open{"BodyNotRead", []}}
    case Ok{T_BodyReadStatus{}, K.BodyOk{}}: Some{Open{"BodyOk", []}}
    case Ok{T_BodyReadStatus{}, K.BodyTooLarge{}}: Some{Open{"BodyTooLarge", []}}
    case Ok{T_BodyReadStatus{}, K.BodyAborted{}}: Some{Open{"BodyAborted", []}}
    case Ok{T_HttpMethod{}, K.HttpGet{}}: Some{Open{"HttpGet", []}}
    case Ok{T_HttpMethod{}, K.HttpPost{}}: Some{Open{"HttpPost", []}}
    case Ok{T_HttpMethod{}, K.HttpDelete{}}: Some{Open{"HttpDelete", []}}
    case Ok{T_HttpMethod{}, K.HttpOther{}}: Some{Open{"HttpOther", []}}
    case Ok{T_RpcFrameKind{}, K.FrameIgnore{}}: Some{Open{"FrameIgnore", []}}
    case Ok{T_RpcFrameKind{}, K.FrameMatchResponse{}}: Some{Open{"FrameMatchResponse", []}}
    case Ok{T_RpcFrameKind{}, K.FrameServerRequest{}}: Some{Open{"FrameServerRequest", []}}
    case Ok{T_RpcFrameKind{}, K.FrameNotification{}}: Some{Open{"FrameNotification", []}}
    case Ok{T_ClientTransportState{}, K.ConnOpen{}}: Some{Open{"ConnOpen", []}}
    case Ok{T_ClientTransportState{}, K.ConnClosed{}}: Some{Open{"ConnClosed", []}}
    case Ok{T_SubAppendVerdict{}, K.SubAccept{}}: Some{Open{"SubAccept", []}}
    case Ok{T_SubAppendVerdict{}, K.SubOverflowCancel{}}: Some{Open{"SubOverflowCancel", []}}
    case _: None{}

def is_constructor_go_9(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_eq(c, 65), _ => lazy_bool(String.eq(r, "borted"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "otRead"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "k"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 84), _ => lazy_bool(String.eq(r, "ooLarge"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_8(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_9(c, r)

def is_constructor_go_7(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 121), _ => is_constructor_n_8(r), _ => False{})

def is_constructor_n_6(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_7(c, r)

def is_constructor_go_5(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 100), _ => is_constructor_n_6(r), _ => False{})

def is_constructor_n_4(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_5(c, r)

def is_constructor_go_3(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 111), _ => is_constructor_n_4(r), _ => False{})

def is_constructor_n_2(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_3(c, r)

def is_constructor_n_10(+s: String) -> Bool:
  lazy_bool(String.eq(s, "onnOpen"), _ => True{}, _ => lazy_bool(String.eq(s, "onnClosed"), _ => True{}, _ => False{}))

def is_constructor_n_17(+s: String) -> Bool:
  lazy_bool(String.eq(s, "borted"), _ => True{}, _ => lazy_bool(String.eq(s, "uth"), _ => True{}, _ => False{}))

def is_constructor_go_16(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_eq(c, 65), _ => is_constructor_n_17(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ther"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 82), _ => lazy_bool(String.eq(r, "ateLimit"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_15(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_16(c, r)

def is_constructor_go_14(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_15(r), _ => False{})

def is_constructor_n_13(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_14(c, r)

def is_constructor_go_12(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_13(r), _ => False{})

def is_constructor_n_11(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_12(c, r)

def is_constructor_go_27(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "gnore"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 77), _ => lazy_bool(String.eq(r, "atchResponse"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 78), _ => lazy_bool(String.eq(r, "otification"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "erverRequest"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_26(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_27(c, r)

def is_constructor_go_25(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_26(r), _ => False{})

def is_constructor_n_24(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_25(c, r)

def is_constructor_go_23(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 109), _ => is_constructor_n_24(r), _ => False{})

def is_constructor_n_22(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_23(c, r)

def is_constructor_go_21(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 97), _ => is_constructor_n_22(r), _ => False{})

def is_constructor_n_20(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_21(c, r)

def is_constructor_go_19(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 114), _ => is_constructor_n_20(r), _ => False{})

def is_constructor_n_18(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_19(c, r)

def is_constructor_go_35(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 79), _ => lazy_bool(U32.is_lt(c, 71), _ => lazy_bool(U32.is_eq(c, 68), _ => lazy_bool(String.eq(r, "elete"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 71), _ => lazy_bool(String.eq(r, "et"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 79), _ => lazy_bool(String.eq(r, "ther"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "ost"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_34(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_35(c, r)

def is_constructor_go_33(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 112), _ => is_constructor_n_34(r), _ => False{})

def is_constructor_n_32(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_33(c, r)

def is_constructor_go_31(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_32(r), _ => False{})

def is_constructor_n_30(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_31(c, r)

def is_constructor_go_29(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_30(r), _ => False{})

def is_constructor_n_28(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_29(c, r)

def is_constructor_n_42(+s: String) -> Bool:
  lazy_bool(String.eq(s, "oolsList"), _ => True{}, _ => lazy_bool(String.eq(s, "oolsCall"), _ => True{}, _ => False{}))

def is_constructor_go_41(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_lt(c, 80), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "nit"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 80), _ => lazy_bool(String.eq(r, "ingOrDiscover"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 85), _ => lazy_bool(U32.is_eq(c, 84), _ => is_constructor_n_42(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 85), _ => lazy_bool(String.eq(r, "nknown"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_40(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_41(c, r)

def is_constructor_go_39(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 112), _ => is_constructor_n_40(r), _ => False{})

def is_constructor_n_38(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_39(c, r)

def is_constructor_go_37(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 99), _ => is_constructor_n_38(r), _ => False{})

def is_constructor_n_36(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_37(c, r)

def is_constructor_go_54(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 73), _ => lazy_bool(U32.is_lt(c, 72), _ => lazy_bool(U32.is_eq(c, 70), _ => lazy_bool(String.eq(r, "lush"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 72), _ => lazy_bool(String.eq(r, "old"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 84), _ => lazy_bool(U32.is_eq(c, 73), _ => lazy_bool(String.eq(r, "gnore"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 84), _ => lazy_bool(String.eq(r, "rigger429"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_53(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_54(c, r)

def is_constructor_go_52(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_53(r), _ => False{})

def is_constructor_n_51(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_52(c, r)

def is_constructor_go_50(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 99), _ => is_constructor_n_51(r), _ => False{})

def is_constructor_n_49(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_50(c, r)

def is_constructor_go_48(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 105), _ => is_constructor_n_49(r), _ => False{})

def is_constructor_n_47(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_48(c, r)

def is_constructor_go_46(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_47(r), _ => False{})

def is_constructor_n_45(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_46(c, r)

def is_constructor_go_44(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 111), _ => is_constructor_n_45(r), _ => False{})

def is_constructor_n_43(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_44(c, r)

def is_constructor_n_65(+s: String) -> Bool:
  lazy_bool(String.eq(s, "04"), _ => True{}, _ => lazy_bool(String.eq(s, "02Notify"), _ => True{}, _ => False{}))

def is_constructor_n_70(+s: String) -> Bool:
  lazy_bool(String.eq(s, "Parse"), _ => True{}, _ => lazy_bool(String.eq(s, "Invalid"), _ => True{}, _ => False{}))

def is_constructor_go_69(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 52), _ => lazy_bool(U32.is_lt(c, 49), _ => lazy_bool(U32.is_eq(c, 48), _ => is_constructor_n_70(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 49), _ => lazy_bool(String.eq(r, ""), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 53), _ => lazy_bool(U32.is_eq(c, 52), _ => lazy_bool(String.eq(r, ""), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 53), _ => lazy_bool(String.eq(r, ""), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_68(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_69(c, r)

def is_constructor_go_67(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 49), _ => lazy_bool(U32.is_eq(c, 48), _ => is_constructor_n_68(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 49), _ => lazy_bool(String.eq(r, "3"), _ => True{}, _ => False{}), _ => False{}))

def is_constructor_n_66(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_67(c, r)

def is_constructor_n_71(+s: String) -> Bool:
  lazy_bool(String.eq(s, "pcResult"), _ => True{}, _ => lazy_bool(String.eq(s, "pcToolsCall"), _ => True{}, _ => lazy_bool(String.eq(s, "pcMethodNotFound"), _ => True{}, _ => False{})))

def is_constructor_go_64(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_lt(c, 52), _ => lazy_bool(U32.is_eq(c, 50), _ => is_constructor_n_65(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 52), _ => is_constructor_n_66(r), _ => False{})), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_71(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => lazy_bool(String.eq(r, "ilentDrop"), _ => True{}, _ => False{}), _ => False{})))

def is_constructor_n_63(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_64(c, r)

def is_constructor_go_62(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 101), _ => is_constructor_n_63(r), _ => False{})

def is_constructor_n_61(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_62(c, r)

def is_constructor_go_60(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 116), _ => is_constructor_n_61(r), _ => False{})

def is_constructor_n_59(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_60(c, r)

def is_constructor_go_58(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 117), _ => is_constructor_n_59(r), _ => False{})

def is_constructor_n_57(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_58(c, r)

def is_constructor_go_56(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_eq(c, 111), _ => is_constructor_n_57(r), _ => False{})

def is_constructor_n_55(+s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, r}: is_constructor_go_56(c, r)

def is_constructor_n_72(+s: String) -> Bool:
  lazy_bool(String.eq(s, "ubAccept"), _ => True{}, _ => lazy_bool(String.eq(s, "ubOverflowCancel"), _ => True{}, _ => False{}))

def is_constructor_go_1(+c: U32, +r: String) -> Bool:
  lazy_bool(U32.is_lt(c, 78), _ => lazy_bool(U32.is_lt(c, 70), _ => lazy_bool(U32.is_lt(c, 67), _ => lazy_bool(U32.is_eq(c, 66), _ => is_constructor_n_2(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 69), _ => lazy_bool(U32.is_eq(c, 67), _ => is_constructor_n_10(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 69), _ => is_constructor_n_11(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 72), _ => lazy_bool(U32.is_eq(c, 70), _ => is_constructor_n_18(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 77), _ => lazy_bool(U32.is_eq(c, 72), _ => is_constructor_n_28(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 77), _ => is_constructor_n_36(r), _ => False{})))), _ => lazy_bool(U32.is_lt(c, 102), _ => lazy_bool(U32.is_lt(c, 82), _ => lazy_bool(U32.is_eq(c, 78), _ => is_constructor_n_43(r), _ => False{}), _ => lazy_bool(U32.is_lt(c, 83), _ => lazy_bool(U32.is_eq(c, 82), _ => is_constructor_n_55(r), _ => False{}), _ => lazy_bool(U32.is_eq(c, 83), _ => is_constructor_n_72(r), _ => False{}))), _ => lazy_bool(U32.is_lt(c, 116), _ => lazy_bool(U32.is_lt(c, 115), _ => lazy_bool(U32.is_eq(c, 102), _ => lazy_bool(String.eq(r, "alse"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 115), _ => lazy_bool(String.eq(r, "uc"), _ => True{}, _ => False{}), _ => False{})), _ => lazy_bool(U32.is_lt(c, 122), _ => lazy_bool(U32.is_eq(c, 116), _ => lazy_bool(String.eq(r, "rue"), _ => True{}, _ => False{}), _ => False{}), _ => lazy_bool(U32.is_eq(c, 122), _ => lazy_bool(String.eq(r, "ero"), _ => True{}, _ => False{}), _ => False{})))))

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




law back_classify_error_1:
  for is_auth: Bool
  for is_rate_limit: Bool
  {K.classify_error(True{}, is_auth, is_rate_limit) == K.ErrAborted{} : K.ErrClass}
def back_classify_error_1(is_auth, is_rate_limit):
  {==}

law back_classify_error_2:
  for is_rate_limit: Bool
  {K.classify_error(False{}, True{}, is_rate_limit) == K.ErrAuth{} : K.ErrClass}
def back_classify_error_2(is_rate_limit):
  {==}

law back_classify_error_3:
  {K.classify_error(False{}, False{}, True{}) == K.ErrRateLimit{} : K.ErrClass}
def back_classify_error_3():
  {==}

law back_classify_error_4:
  {K.classify_error(False{}, False{}, False{}) == K.ErrOther{} : K.ErrClass}
def back_classify_error_4():
  {==}

law back_keep_conversation_on_error_1:
  {K.keep_conversation_on_error(K.ErrAborted{}) == True{} : Bool}
def back_keep_conversation_on_error_1():
  {==}

law back_keep_conversation_on_error_2:
  {K.keep_conversation_on_error(K.ErrRateLimit{}) == True{} : Bool}
def back_keep_conversation_on_error_2():
  {==}

law back_keep_conversation_on_error_3:
  {K.keep_conversation_on_error(K.ErrAuth{}) == False{} : Bool}
def back_keep_conversation_on_error_3():
  {==}

law back_keep_conversation_on_error_4:
  {K.keep_conversation_on_error(K.ErrOther{}) == False{} : Bool}
def back_keep_conversation_on_error_4():
  {==}

law back_notice_step_eval_1:
  for fits_len: Bool
  {K.notice_step_eval(True{}, True{}, True{}, fits_len) == K.NoticeTrigger429{} : K.NoticeAction}
def back_notice_step_eval_1(fits_len):
  {==}

law back_notice_step_eval_2:
  {K.notice_step_eval(True{}, True{}, False{}, True{}) == K.NoticeHold{} : K.NoticeAction}
def back_notice_step_eval_2():
  {==}

law back_notice_step_eval_3:
  {K.notice_step_eval(True{}, True{}, False{}, False{}) == K.NoticeFlush{} : K.NoticeAction}
def back_notice_step_eval_3():
  {==}

law back_notice_step_eval_4:
  for fits_len: Bool
  {K.notice_step_eval(True{}, False{}, True{}, fits_len) == K.NoticeTrigger429{} : K.NoticeAction}
def back_notice_step_eval_4(fits_len):
  {==}

law back_notice_step_eval_5:
  for fits_len: Bool
  {K.notice_step_eval(True{}, False{}, False{}, fits_len) == K.NoticeFlush{} : K.NoticeAction}
def back_notice_step_eval_5(fits_len):
  {==}

law back_notice_step_eval_6:
  for fits_len: Bool
  {K.notice_step_eval(False{}, True{}, True{}, fits_len) == K.NoticeTrigger429{} : K.NoticeAction}
def back_notice_step_eval_6(fits_len):
  {==}

law back_notice_step_eval_7:
  {K.notice_step_eval(False{}, True{}, False{}, True{}) == K.NoticeHold{} : K.NoticeAction}
def back_notice_step_eval_7():
  {==}

law back_notice_step_eval_8:
  {K.notice_step_eval(False{}, True{}, False{}, False{}) == K.NoticeFlush{} : K.NoticeAction}
def back_notice_step_eval_8():
  {==}

law back_notice_step_eval_9:
  for fits_len: Bool
  {K.notice_step_eval(False{}, False{}, True{}, fits_len) == K.NoticeTrigger429{} : K.NoticeAction}
def back_notice_step_eval_9(fits_len):
  {==}

law back_notice_step_eval_10:
  for fits_len: Bool
  {K.notice_step_eval(False{}, False{}, False{}, fits_len) == K.NoticeIgnore{} : K.NoticeAction}
def back_notice_step_eval_10(fits_len):
  {==}

law back_step_notice_1:
  for has_held: Bool
  for is_retry_prefix: Bool
  for is_quota_hit: Bool
  for next_len: Nat
  for max_len: Nat
  {K.step_notice(has_held, is_retry_prefix, is_quota_hit, next_len, max_len) == K.notice_step_eval(has_held, is_retry_prefix, is_quota_hit, Nat.is_le(next_len, max_len)) : K.NoticeAction}
def back_step_notice_1(has_held, is_retry_prefix, is_quota_hit, next_len, max_len):
  {==}

law back_route_bridge_rpc_1:
  for tool_name_ok: Bool
  {K.route_bridge_rpc(K.McpInit{}, tool_name_ok) == K.RouteRpcResult{} : K.HttpRoute}
def back_route_bridge_rpc_1(tool_name_ok):
  {==}

law back_route_bridge_rpc_2:
  for tool_name_ok: Bool
  {K.route_bridge_rpc(K.McpPingOrDiscover{}, tool_name_ok) == K.RouteRpcResult{} : K.HttpRoute}
def back_route_bridge_rpc_2(tool_name_ok):
  {==}

law back_route_bridge_rpc_3:
  for tool_name_ok: Bool
  {K.route_bridge_rpc(K.McpToolsList{}, tool_name_ok) == K.RouteRpcResult{} : K.HttpRoute}
def back_route_bridge_rpc_3(tool_name_ok):
  {==}

law back_route_bridge_rpc_4:
  {K.route_bridge_rpc(K.McpToolsCall{}, True{}) == K.RouteRpcToolsCall{} : K.HttpRoute}
def back_route_bridge_rpc_4():
  {==}

law back_route_bridge_rpc_5:
  {K.route_bridge_rpc(K.McpToolsCall{}, False{}) == K.Route400Invalid{} : K.HttpRoute}
def back_route_bridge_rpc_5():
  {==}

law back_route_bridge_rpc_6:
  for tool_name_ok: Bool
  {K.route_bridge_rpc(K.McpUnknown{}, tool_name_ok) == K.RouteRpcMethodNotFound{} : K.HttpRoute}
def back_route_bridge_rpc_6(tool_name_ok):
  {==}

law back_route_bridge_body_ok_1:
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_body_ok(False{}, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route401{} : K.HttpRoute}
def back_route_bridge_body_ok_1(json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_body_ok_2:
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_body_ok(True{}, False{}, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route400Parse{} : K.HttpRoute}
def back_route_bridge_body_ok_2(rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_body_ok_3:
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_body_ok(True{}, True{}, False{}, has_id, mcp_method, tool_name_ok) == K.Route400Invalid{} : K.HttpRoute}
def back_route_bridge_body_ok_3(has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_body_ok_4:
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_body_ok(True{}, True{}, True{}, False{}, mcp_method, tool_name_ok) == K.Route202Notify{} : K.HttpRoute}
def back_route_bridge_body_ok_4(mcp_method, tool_name_ok):
  {==}

law back_route_bridge_body_ok_5:
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_body_ok(True{}, True{}, True{}, True{}, mcp_method, tool_name_ok) == K.route_bridge_rpc(mcp_method, tool_name_ok) : K.HttpRoute}
def back_route_bridge_body_ok_5(mcp_method, tool_name_ok):
  {==}

law back_route_bridge_post_1:
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_post(K.BodyNotRead{}, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route400Invalid{} : K.HttpRoute}
def back_route_bridge_post_1(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_post_2:
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_post(K.BodyAborted{}, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.RouteSilentDrop{} : K.HttpRoute}
def back_route_bridge_post_2(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_post_3:
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_post(K.BodyTooLarge{}, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route413{} : K.HttpRoute}
def back_route_bridge_post_3(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_post_4:
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_post(K.BodyOk{}, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.route_bridge_body_ok(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) : K.HttpRoute}
def back_route_bridge_post_4(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_1:
  for auth_ok_pre: Bool
  for method: K.HttpMethod
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(False{}, auth_ok_pre, method, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route404{} : K.HttpRoute}
def back_route_bridge_http_1(auth_ok_pre, method, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_2:
  for method: K.HttpMethod
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(True{}, False{}, method, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route401{} : K.HttpRoute}
def back_route_bridge_http_2(method, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_3:
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpGet{}, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route405{} : K.HttpRoute}
def back_route_bridge_http_3(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_4:
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpDelete{}, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route204{} : K.HttpRoute}
def back_route_bridge_http_4(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_5:
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpOther{}, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.Route405{} : K.HttpRoute}
def back_route_bridge_http_5(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_route_bridge_http_6:
  for body_status: K.BodyReadStatus
  for auth_ok_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mcp_method: K.McpMethod
  for tool_name_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) == K.route_bridge_post(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok) : K.HttpRoute}
def back_route_bridge_http_6(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok):
  {==}

law back_classify_jsonrpc_frame_1:
  for has_method: Bool
  for has_id: Bool
  for id_is_safe_int: Bool
  for id_matches_pending: Bool
  {K.classify_jsonrpc_frame(False{}, has_method, has_id, id_is_safe_int, id_matches_pending) == K.FrameIgnore{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_1(has_method, has_id, id_is_safe_int, id_matches_pending):
  {==}

law back_classify_jsonrpc_frame_2:
  for id_is_safe_int: Bool
  for id_matches_pending: Bool
  {K.classify_jsonrpc_frame(True{}, True{}, True{}, id_is_safe_int, id_matches_pending) == K.FrameServerRequest{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_2(id_is_safe_int, id_matches_pending):
  {==}

law back_classify_jsonrpc_frame_3:
  for id_is_safe_int: Bool
  for id_matches_pending: Bool
  {K.classify_jsonrpc_frame(True{}, True{}, False{}, id_is_safe_int, id_matches_pending) == K.FrameNotification{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_3(id_is_safe_int, id_matches_pending):
  {==}

law back_classify_jsonrpc_frame_4:
  {K.classify_jsonrpc_frame(True{}, False{}, True{}, True{}, True{}) == K.FrameMatchResponse{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_4():
  {==}

law back_classify_jsonrpc_frame_5:
  {K.classify_jsonrpc_frame(True{}, False{}, True{}, True{}, False{}) == K.FrameIgnore{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_5():
  {==}

law back_classify_jsonrpc_frame_6:
  for id_matches_pending: Bool
  {K.classify_jsonrpc_frame(True{}, False{}, True{}, False{}, id_matches_pending) == K.FrameIgnore{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_6(id_matches_pending):
  {==}

law back_classify_jsonrpc_frame_7:
  for id_is_safe_int: Bool
  for id_matches_pending: Bool
  {K.classify_jsonrpc_frame(True{}, False{}, False{}, id_is_safe_int, id_matches_pending) == K.FrameIgnore{} : K.RpcFrameKind}
def back_classify_jsonrpc_frame_7(id_is_safe_int, id_matches_pending):
  {==}

law back_on_stdin_error_1:
  for state: K.ClientTransportState
  {K.on_stdin_error(state) == K.ConnClosed{} : K.ClientTransportState}
def back_on_stdin_error_1(state):
  {==}

law back_sub_verdict_of_1:
  {K.sub_verdict_of(True{}) == K.SubAccept{} : K.SubAppendVerdict}
def back_sub_verdict_of_1():
  {==}

law back_sub_verdict_of_2:
  {K.sub_verdict_of(False{}) == K.SubOverflowCancel{} : K.SubAppendVerdict}
def back_sub_verdict_of_2():
  {==}

law back_check_sub_output_append_1:
  for cur_len: Nat
  for add_len: Nat
  for max_len: Nat
  {K.check_sub_output_append(cur_len, add_len, max_len) == K.sub_verdict_of(Nat.is_le(Nat.add(cur_len, add_len), max_len)) : K.SubAppendVerdict}
def back_check_sub_output_append_1(cur_len, add_len, max_len):
  {==}
# ---------------------------------------------------------------------------
# Single syntax tree for the whole specs/Lib.antt file.
# ---------------------------------------------------------------------------
def d_classify_error() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"classify_error"}, Nm{"is_aborted"}}, Nm{"is_auth"}}, Nm{"is_rate_limit"}}, Pa{El{Pa{Nm{"is_aborted"}}, Ar{"true", [], Nm{"ErrAborted"}, Ar{"false", [], Pa{El{Pa{Nm{"is_auth"}}, Ar{"true", [], Nm{"ErrAuth"}, Ar{"false", [], Pa{El{Pa{Nm{"is_rate_limit"}}, Ar{"true", [], Nm{"ErrRateLimit"}, Ar{"false", [], Nm{"ErrOther"}, No{}}}}}, No{}}}}}, No{}}}}}}]

def d_keep_conversation_on_error() -> List<&2, Eq>:
  [Eq{Ap{Nm{"keep_conversation_on_error"}, Nm{"cls"}}, Pa{El{Pa{Nm{"cls"}}, Ar{"ErrAborted", [], Nm{"true"}, Ar{"ErrRateLimit", [], Nm{"true"}, Ar{"ErrAuth", [], Nm{"false"}, Ar{"ErrOther", [], Nm{"false"}, No{}}}}}}}}]

def d_notice_step_eval() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Nm{"notice_step_eval"}, Nm{"has_held"}}, Nm{"is_retry_prefix"}}, Nm{"is_quota_hit"}}, Nm{"fits_len"}}, Pa{El{Pa{Nm{"has_held"}}, Ar{"true", [], Pa{El{Pa{Nm{"is_retry_prefix"}}, Ar{"true", [], Pa{El{Pa{Nm{"is_quota_hit"}}, Ar{"true", [], Nm{"NoticeTrigger429"}, Ar{"false", [], Pa{El{Pa{Nm{"fits_len"}}, Ar{"true", [], Nm{"NoticeHold"}, Ar{"false", [], Nm{"NoticeFlush"}, No{}}}}}, No{}}}}}, Ar{"false", [], Pa{El{Pa{Nm{"is_quota_hit"}}, Ar{"true", [], Nm{"NoticeTrigger429"}, Ar{"false", [], Nm{"NoticeFlush"}, No{}}}}}, No{}}}}}, Ar{"false", [], Pa{El{Pa{Nm{"is_retry_prefix"}}, Ar{"true", [], Pa{El{Pa{Nm{"is_quota_hit"}}, Ar{"true", [], Nm{"NoticeTrigger429"}, Ar{"false", [], Pa{El{Pa{Nm{"fits_len"}}, Ar{"true", [], Nm{"NoticeHold"}, Ar{"false", [], Nm{"NoticeFlush"}, No{}}}}}, No{}}}}}, Ar{"false", [], Pa{El{Pa{Nm{"is_quota_hit"}}, Ar{"true", [], Nm{"NoticeTrigger429"}, Ar{"false", [], Nm{"NoticeIgnore"}, No{}}}}}, No{}}}}}, No{}}}}}}]

def d_step_notice() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"step_notice"}, Nm{"has_held"}}, Nm{"is_retry_prefix"}}, Nm{"is_quota_hit"}}, Nm{"next_len"}}, Nm{"max_len"}}, Pa{Ap{Ap{Ap{Ap{Nm{"notice_step_eval"}, Pa{Nm{"has_held"}}}, Pa{Nm{"is_retry_prefix"}}}, Pa{Nm{"is_quota_hit"}}}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Nm{"next_len"}}}, Pa{Nm{"max_len"}}}}}}}}]

def d_route_bridge_rpc() -> List<&2, Eq>:
  [Eq{Ap{Ap{Nm{"route_bridge_rpc"}, Nm{"mcp_method"}}, Nm{"tool_name_ok"}}, Pa{El{Pa{Nm{"mcp_method"}}, Ar{"McpInit", [], Nm{"RouteRpcResult"}, Ar{"McpPingOrDiscover", [], Nm{"RouteRpcResult"}, Ar{"McpToolsList", [], Nm{"RouteRpcResult"}, Ar{"McpToolsCall", [], Pa{El{Pa{Nm{"tool_name_ok"}}, Ar{"true", [], Nm{"RouteRpcToolsCall"}, Ar{"false", [], Nm{"Route400Invalid"}, No{}}}}}, Ar{"McpUnknown", [], Nm{"RouteRpcMethodNotFound"}, No{}}}}}}}}}]

def d_route_bridge_body_ok() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_body_ok"}, Nm{"auth_ok_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mcp_method"}}, Nm{"tool_name_ok"}}, Pa{El{Pa{Nm{"auth_ok_post"}}, Ar{"false", [], Nm{"Route401"}, Ar{"true", [], Pa{El{Pa{Nm{"json_ok"}}, Ar{"false", [], Nm{"Route400Parse"}, Ar{"true", [], Pa{El{Pa{Nm{"rpc_valid"}}, Ar{"false", [], Nm{"Route400Invalid"}, Ar{"true", [], Pa{El{Pa{Nm{"has_id"}}, Ar{"false", [], Nm{"Route202Notify"}, Ar{"true", [], Pa{Ap{Ap{Nm{"route_bridge_rpc"}, Pa{Nm{"mcp_method"}}}, Pa{Nm{"tool_name_ok"}}}}, No{}}}}}, No{}}}}}, No{}}}}}, No{}}}}}}]

def d_route_bridge_post() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_post"}, Nm{"body_status"}}, Nm{"auth_ok_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mcp_method"}}, Nm{"tool_name_ok"}}, Pa{El{Pa{Nm{"body_status"}}, Ar{"BodyNotRead", [], Nm{"Route400Invalid"}, Ar{"BodyAborted", [], Nm{"RouteSilentDrop"}, Ar{"BodyTooLarge", [], Nm{"Route413"}, Ar{"BodyOk", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_body_ok"}, Pa{Nm{"auth_ok_post"}}}, Pa{Nm{"json_ok"}}}, Pa{Nm{"rpc_valid"}}}, Pa{Nm{"has_id"}}}, Pa{Nm{"mcp_method"}}}, Pa{Nm{"tool_name_ok"}}}}, No{}}}}}}}}]

def d_route_bridge_http() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_http"}, Nm{"path_ok"}}, Nm{"auth_ok_pre"}}, Nm{"method"}}, Nm{"body_status"}}, Nm{"auth_ok_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mcp_method"}}, Nm{"tool_name_ok"}}, Pa{El{Pa{Nm{"path_ok"}}, Ar{"false", [], Nm{"Route404"}, Ar{"true", [], Pa{El{Pa{Nm{"auth_ok_pre"}}, Ar{"false", [], Nm{"Route401"}, Ar{"true", [], Pa{El{Pa{Nm{"method"}}, Ar{"HttpGet", [], Nm{"Route405"}, Ar{"HttpDelete", [], Nm{"Route204"}, Ar{"HttpOther", [], Nm{"Route405"}, Ar{"HttpPost", [], Pa{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_post"}, Pa{Nm{"body_status"}}}, Pa{Nm{"auth_ok_post"}}}, Pa{Nm{"json_ok"}}}, Pa{Nm{"rpc_valid"}}}, Pa{Nm{"has_id"}}}, Pa{Nm{"mcp_method"}}}, Pa{Nm{"tool_name_ok"}}}}, No{}}}}}}}, No{}}}}}, No{}}}}}}]

def d_classify_jsonrpc_frame() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Ap{Ap{Nm{"classify_jsonrpc_frame"}, Nm{"is_object"}}, Nm{"has_method"}}, Nm{"has_id"}}, Nm{"id_is_safe_int"}}, Nm{"id_matches_pending"}}, Pa{El{Pa{Nm{"is_object"}}, Ar{"false", [], Nm{"FrameIgnore"}, Ar{"true", [], Pa{El{Pa{Nm{"has_method"}}, Ar{"true", [], Pa{El{Pa{Nm{"has_id"}}, Ar{"true", [], Nm{"FrameServerRequest"}, Ar{"false", [], Nm{"FrameNotification"}, No{}}}}}, Ar{"false", [], Pa{El{Pa{Nm{"has_id"}}, Ar{"true", [], Pa{El{Pa{Nm{"id_is_safe_int"}}, Ar{"true", [], Pa{El{Pa{Nm{"id_matches_pending"}}, Ar{"true", [], Nm{"FrameMatchResponse"}, Ar{"false", [], Nm{"FrameIgnore"}, No{}}}}}, Ar{"false", [], Nm{"FrameIgnore"}, No{}}}}}, Ar{"false", [], Nm{"FrameIgnore"}, No{}}}}}, No{}}}}}, No{}}}}}}]

def d_on_stdin_error() -> List<&2, Eq>:
  [Eq{Ap{Nm{"on_stdin_error"}, Nm{"state"}}, Nm{"ConnClosed"}}]

def d_sub_verdict_of() -> List<&2, Eq>:
  [Eq{Ap{Nm{"sub_verdict_of"}, Nm{"fits"}}, Pa{El{Pa{Nm{"fits"}}, Ar{"true", [], Nm{"SubAccept"}, Ar{"false", [], Nm{"SubOverflowCancel"}, No{}}}}}}]

def d_check_sub_output_append() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"check_sub_output_append"}, Nm{"cur_len"}}, Nm{"add_len"}}, Nm{"max_len"}}, Pa{Ap{Nm{"sub_verdict_of"}, Pa{Pa{Ap{Ap{Nm{"leb"}, Pa{Pa{Op{"+", Pa{Nm{"cur_len"}}, Pa{Nm{"add_len"}}}}}}, Pa{Nm{"max_len"}}}}}}}}]

def d_check_sub_output_append_fits() -> List<&2, Eq>:
  [Eq{Ap{Ap{Ap{Nm{"check_sub_output_append_fits"}, Nm{"cur_len"}}, Nm{"add_len"}}, Nm{"max_len"}}, Pa{Ap{Ap{Nm{"ltb"}, Pa{Pa{Op{"+", Pa{Nm{"cur_len"}}, Pa{Nm{"add_len"}}}}}}, Pa{Nu{"18446744073709551616"}}}}}]

def spec() -> SpecFile:
  SpecFile{
  [ImpFrom{"RattleGenerated.Prelude", ["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "ltb", "max", "min", "not", "true", "ℕ", "[]", "◌&&◌", "◌+◌", "◌∷◌", "◌||◌"]}, ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}],
  [
    IDef{DefDecl{KAbbrev{}, "str_eq", ["List ℕ", "List ℕ", "Bool"], [Eq{Ap{Ap{Nm{"str_eq"}, Nm{"a"}}, Nm{"b"}}, Ap{Ap{Nm{"text_eq"}, Nm{"a"}}, Nm{"b"}}}]}},
    IDef{DefDecl{KAbbrev{}, "str_is_empty", ["List ℕ", "Bool"], [Eq{Ap{Nm{"str_is_empty"}, Nm{"[]"}}, Nm{"true"}}, Eq{Ap{Nm{"str_is_empty"}, Pa{Op{"∷", Nm{"_"}, Nm{"_"}}}}, Nm{"false"}}]}},
    IData{DataDecl{"ErrClass", [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}]}},
    IData{DataDecl{"NoticeAction", [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}]}},
    IData{DataDecl{"McpMethod", [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}]}},
    IData{DataDecl{"HttpRoute", [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}]}},
    IData{DataDecl{"BodyReadStatus", [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}]}},
    IData{DataDecl{"HttpMethod", [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}]}},
    IData{DataDecl{"RpcFrameKind", [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}]}},
    IData{DataDecl{"ClientTransportState", [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}]}},
    IData{DataDecl{"SubAppendVerdict", [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}]}},
    IDef{DefDecl{KUnfoldable{}, "classify_error", ["Bool", "Bool", "Bool", "ErrClass"], d_classify_error()}},
    IDef{DefDecl{KUnfoldable{}, "keep_conversation_on_error", ["ErrClass", "Bool"], d_keep_conversation_on_error()}},
    IDef{DefDecl{KUnfoldable{}, "notice_step_eval", ["Bool", "Bool", "Bool", "Bool", "NoticeAction"], d_notice_step_eval()}},
    IDef{DefDecl{KUnfoldable{}, "step_notice", ["Bool", "Bool", "Bool", "ℕ", "ℕ", "NoticeAction"], d_step_notice()}},
    IDef{DefDecl{KUnfoldable{}, "route_bridge_rpc", ["McpMethod", "Bool", "HttpRoute"], d_route_bridge_rpc()}},
    IDef{DefDecl{KUnfoldable{}, "route_bridge_body_ok", ["Bool", "Bool", "Bool", "Bool", "McpMethod", "Bool", "HttpRoute"], d_route_bridge_body_ok()}},
    IDef{DefDecl{KUnfoldable{}, "route_bridge_post", ["BodyReadStatus", "Bool", "Bool", "Bool", "Bool", "McpMethod", "Bool", "HttpRoute"], d_route_bridge_post()}},
    IDef{DefDecl{KUnfoldable{}, "route_bridge_http", ["Bool", "Bool", "HttpMethod", "BodyReadStatus", "Bool", "Bool", "Bool", "Bool", "McpMethod", "Bool", "HttpRoute"], d_route_bridge_http()}},
    IDef{DefDecl{KUnfoldable{}, "classify_jsonrpc_frame", ["Bool", "Bool", "Bool", "Bool", "Bool", "RpcFrameKind"], d_classify_jsonrpc_frame()}},
    IDef{DefDecl{KUnfoldable{}, "on_stdin_error", ["ClientTransportState", "ClientTransportState"], d_on_stdin_error()}},
    IDef{DefDecl{KUnfoldable{}, "sub_verdict_of", ["Bool", "SubAppendVerdict"], d_sub_verdict_of()}},
    IDef{DefDecl{KUnfoldable{}, "check_sub_output_append", ["ℕ", "ℕ", "ℕ", "SubAppendVerdict"], d_check_sub_output_append()}},
    IDef{DefDecl{KAbbrev{}, "check_sub_output_append_fits", ["ℕ", "ℕ", "ℕ", "Bool"], d_check_sub_output_append_fits()}}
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
    "pub data ErrClass : Type 0 where",
    "  ErrAborted : ErrClass",
    "  ErrAuth : ErrClass",
    "  ErrRateLimit : ErrClass",
    "  ErrOther : ErrClass",
    "",
    "pub data NoticeAction : Type 0 where",
    "  NoticeIgnore : NoticeAction",
    "  NoticeHold : NoticeAction",
    "  NoticeFlush : NoticeAction",
    "  NoticeTrigger429 : NoticeAction",
    "",
    "pub data McpMethod : Type 0 where",
    "  McpInit : McpMethod",
    "  McpPingOrDiscover : McpMethod",
    "  McpToolsList : McpMethod",
    "  McpToolsCall : McpMethod",
    "  McpUnknown : McpMethod",
    "",
    "pub data HttpRoute : Type 0 where",
    "  Route404 : HttpRoute",
    "  Route401 : HttpRoute",
    "  Route405 : HttpRoute",
    "  Route204 : HttpRoute",
    "  Route413 : HttpRoute",
    "  RouteSilentDrop : HttpRoute",
    "  Route400Parse : HttpRoute",
    "  Route400Invalid : HttpRoute",
    "  Route202Notify : HttpRoute",
    "  RouteRpcResult : HttpRoute",
    "  RouteRpcToolsCall : HttpRoute",
    "  RouteRpcMethodNotFound : HttpRoute",
    "",
    "pub data BodyReadStatus : Type 0 where",
    "  BodyNotRead : BodyReadStatus",
    "  BodyOk : BodyReadStatus",
    "  BodyTooLarge : BodyReadStatus",
    "  BodyAborted : BodyReadStatus",
    "",
    "pub data HttpMethod : Type 0 where",
    "  HttpGet : HttpMethod",
    "  HttpPost : HttpMethod",
    "  HttpDelete : HttpMethod",
    "  HttpOther : HttpMethod",
    "",
    "pub data RpcFrameKind : Type 0 where",
    "  FrameIgnore : RpcFrameKind",
    "  FrameMatchResponse : RpcFrameKind",
    "  FrameServerRequest : RpcFrameKind",
    "  FrameNotification : RpcFrameKind",
    "",
    "pub data ClientTransportState : Type 0 where",
    "  ConnOpen : ClientTransportState",
    "  ConnClosed : ClientTransportState",
    "",
    "pub data SubAppendVerdict : Type 0 where",
    "  SubAccept : SubAppendVerdict",
    "  SubOverflowCancel : SubAppendVerdict",
    "",
    "unfoldable pub classify_error : Bool → Bool → Bool → ErrClass",
    "classify_error is_aborted is_auth is_rate_limit = (elim (is_aborted) [ true ↦ ErrAborted | false ↦ (elim (is_auth) [ true ↦ ErrAuth | false ↦ (elim (is_rate_limit) [ true ↦ ErrRateLimit | false ↦ ErrOther ]) ]) ])",
    "",
    "unfoldable pub keep_conversation_on_error : ErrClass → Bool",
    "keep_conversation_on_error cls = (elim (cls) [ ErrAborted ↦ true | ErrRateLimit ↦ true | ErrAuth ↦ false | ErrOther ↦ false ])",
    "",
    "unfoldable pub notice_step_eval : Bool → Bool → Bool → Bool → NoticeAction",
    "notice_step_eval has_held is_retry_prefix is_quota_hit fits_len = (elim (has_held) [ true ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeIgnore ]) ]) ])",
    "",
    "unfoldable pub step_notice : Bool → Bool → Bool → ℕ → ℕ → NoticeAction",
    "step_notice has_held is_retry_prefix is_quota_hit next_len max_len = (notice_step_eval (has_held) (is_retry_prefix) (is_quota_hit) ((leb (next_len) (max_len))))",
    "",
    "unfoldable pub route_bridge_rpc : McpMethod → Bool → HttpRoute",
    "route_bridge_rpc mcp_method tool_name_ok = (elim (mcp_method) [ McpInit ↦ RouteRpcResult | McpPingOrDiscover ↦ RouteRpcResult | McpToolsList ↦ RouteRpcResult | McpToolsCall ↦ (elim (tool_name_ok) [ true ↦ RouteRpcToolsCall | false ↦ Route400Invalid ]) | McpUnknown ↦ RouteRpcMethodNotFound ])",
    "",
    "unfoldable pub route_bridge_body_ok : Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute",
    "route_bridge_body_ok auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (auth_ok_post) [ false ↦ Route401 | true ↦ (elim (json_ok) [ false ↦ Route400Parse | true ↦ (elim (rpc_valid) [ false ↦ Route400Invalid | true ↦ (elim (has_id) [ false ↦ Route202Notify | true ↦ (route_bridge_rpc (mcp_method) (tool_name_ok)) ]) ]) ]) ])",
    "",
    "unfoldable pub route_bridge_post : BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute",
    "route_bridge_post body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (body_status) [ BodyNotRead ↦ Route400Invalid | BodyAborted ↦ RouteSilentDrop | BodyTooLarge ↦ Route413 | BodyOk ↦ (route_bridge_body_ok (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ])",
    "",
    "unfoldable pub route_bridge_http : Bool → Bool → HttpMethod → BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute",
    "route_bridge_http path_ok auth_ok_pre method body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (path_ok) [ false ↦ Route404 | true ↦ (elim (auth_ok_pre) [ false ↦ Route401 | true ↦ (elim (method) [ HttpGet ↦ Route405 | HttpDelete ↦ Route204 | HttpOther ↦ Route405 | HttpPost ↦ (route_bridge_post (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ]) ]) ])",
    "",
    "unfoldable pub classify_jsonrpc_frame : Bool → Bool → Bool → Bool → Bool → RpcFrameKind",
    "classify_jsonrpc_frame is_object has_method has_id id_is_safe_int id_matches_pending = (elim (is_object) [ false ↦ FrameIgnore | true ↦ (elim (has_method) [ true ↦ (elim (has_id) [ true ↦ FrameServerRequest | false ↦ FrameNotification ]) | false ↦ (elim (has_id) [ true ↦ (elim (id_is_safe_int) [ true ↦ (elim (id_matches_pending) [ true ↦ FrameMatchResponse | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) ]) ])",
    "",
    "unfoldable pub on_stdin_error : ClientTransportState → ClientTransportState",
    "on_stdin_error state = ConnClosed",
    "",
    "unfoldable pub sub_verdict_of : Bool → SubAppendVerdict",
    "sub_verdict_of fits = (elim (fits) [ true ↦ SubAccept | false ↦ SubOverflowCancel ])",
    "",
    "unfoldable pub check_sub_output_append : ℕ → ℕ → ℕ → SubAppendVerdict",
    "check_sub_output_append cur_len add_len max_len = (sub_verdict_of ((leb (((cur_len) + (add_len))) (max_len))))",
    "",
    "abbrev pub check_sub_output_append_fits : ℕ → ℕ → ℕ → Bool",
    "check_sub_output_append_fits cur_len add_len max_len = (ltb (((cur_len) + (add_len))) (18446744073709551616))"
  ] : List<&2, String>}:
  {==}

def file_text_exact() -> {unlines(show_file(spec())) == "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n\npub data ErrClass : Type 0 where\n  ErrAborted : ErrClass\n  ErrAuth : ErrClass\n  ErrRateLimit : ErrClass\n  ErrOther : ErrClass\n\npub data NoticeAction : Type 0 where\n  NoticeIgnore : NoticeAction\n  NoticeHold : NoticeAction\n  NoticeFlush : NoticeAction\n  NoticeTrigger429 : NoticeAction\n\npub data McpMethod : Type 0 where\n  McpInit : McpMethod\n  McpPingOrDiscover : McpMethod\n  McpToolsList : McpMethod\n  McpToolsCall : McpMethod\n  McpUnknown : McpMethod\n\npub data HttpRoute : Type 0 where\n  Route404 : HttpRoute\n  Route401 : HttpRoute\n  Route405 : HttpRoute\n  Route204 : HttpRoute\n  Route413 : HttpRoute\n  RouteSilentDrop : HttpRoute\n  Route400Parse : HttpRoute\n  Route400Invalid : HttpRoute\n  Route202Notify : HttpRoute\n  RouteRpcResult : HttpRoute\n  RouteRpcToolsCall : HttpRoute\n  RouteRpcMethodNotFound : HttpRoute\n\npub data BodyReadStatus : Type 0 where\n  BodyNotRead : BodyReadStatus\n  BodyOk : BodyReadStatus\n  BodyTooLarge : BodyReadStatus\n  BodyAborted : BodyReadStatus\n\npub data HttpMethod : Type 0 where\n  HttpGet : HttpMethod\n  HttpPost : HttpMethod\n  HttpDelete : HttpMethod\n  HttpOther : HttpMethod\n\npub data RpcFrameKind : Type 0 where\n  FrameIgnore : RpcFrameKind\n  FrameMatchResponse : RpcFrameKind\n  FrameServerRequest : RpcFrameKind\n  FrameNotification : RpcFrameKind\n\npub data ClientTransportState : Type 0 where\n  ConnOpen : ClientTransportState\n  ConnClosed : ClientTransportState\n\npub data SubAppendVerdict : Type 0 where\n  SubAccept : SubAppendVerdict\n  SubOverflowCancel : SubAppendVerdict\n\nunfoldable pub classify_error : Bool → Bool → Bool → ErrClass\nclassify_error is_aborted is_auth is_rate_limit = (elim (is_aborted) [ true ↦ ErrAborted | false ↦ (elim (is_auth) [ true ↦ ErrAuth | false ↦ (elim (is_rate_limit) [ true ↦ ErrRateLimit | false ↦ ErrOther ]) ]) ])\n\nunfoldable pub keep_conversation_on_error : ErrClass → Bool\nkeep_conversation_on_error cls = (elim (cls) [ ErrAborted ↦ true | ErrRateLimit ↦ true | ErrAuth ↦ false | ErrOther ↦ false ])\n\nunfoldable pub notice_step_eval : Bool → Bool → Bool → Bool → NoticeAction\nnotice_step_eval has_held is_retry_prefix is_quota_hit fits_len = (elim (has_held) [ true ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeIgnore ]) ]) ])\n\nunfoldable pub step_notice : Bool → Bool → Bool → ℕ → ℕ → NoticeAction\nstep_notice has_held is_retry_prefix is_quota_hit next_len max_len = (notice_step_eval (has_held) (is_retry_prefix) (is_quota_hit) ((leb (next_len) (max_len))))\n\nunfoldable pub route_bridge_rpc : McpMethod → Bool → HttpRoute\nroute_bridge_rpc mcp_method tool_name_ok = (elim (mcp_method) [ McpInit ↦ RouteRpcResult | McpPingOrDiscover ↦ RouteRpcResult | McpToolsList ↦ RouteRpcResult | McpToolsCall ↦ (elim (tool_name_ok) [ true ↦ RouteRpcToolsCall | false ↦ Route400Invalid ]) | McpUnknown ↦ RouteRpcMethodNotFound ])\n\nunfoldable pub route_bridge_body_ok : Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute\nroute_bridge_body_ok auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (auth_ok_post) [ false ↦ Route401 | true ↦ (elim (json_ok) [ false ↦ Route400Parse | true ↦ (elim (rpc_valid) [ false ↦ Route400Invalid | true ↦ (elim (has_id) [ false ↦ Route202Notify | true ↦ (route_bridge_rpc (mcp_method) (tool_name_ok)) ]) ]) ]) ])\n\nunfoldable pub route_bridge_post : BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute\nroute_bridge_post body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (body_status) [ BodyNotRead ↦ Route400Invalid | BodyAborted ↦ RouteSilentDrop | BodyTooLarge ↦ Route413 | BodyOk ↦ (route_bridge_body_ok (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ])\n\nunfoldable pub route_bridge_http : Bool → Bool → HttpMethod → BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute\nroute_bridge_http path_ok auth_ok_pre method body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (path_ok) [ false ↦ Route404 | true ↦ (elim (auth_ok_pre) [ false ↦ Route401 | true ↦ (elim (method) [ HttpGet ↦ Route405 | HttpDelete ↦ Route204 | HttpOther ↦ Route405 | HttpPost ↦ (route_bridge_post (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ]) ]) ])\n\nunfoldable pub classify_jsonrpc_frame : Bool → Bool → Bool → Bool → Bool → RpcFrameKind\nclassify_jsonrpc_frame is_object has_method has_id id_is_safe_int id_matches_pending = (elim (is_object) [ false ↦ FrameIgnore | true ↦ (elim (has_method) [ true ↦ (elim (has_id) [ true ↦ FrameServerRequest | false ↦ FrameNotification ]) | false ↦ (elim (has_id) [ true ↦ (elim (id_is_safe_int) [ true ↦ (elim (id_matches_pending) [ true ↦ FrameMatchResponse | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) ]) ])\n\nunfoldable pub on_stdin_error : ClientTransportState → ClientTransportState\non_stdin_error state = ConnClosed\n\nunfoldable pub sub_verdict_of : Bool → SubAppendVerdict\nsub_verdict_of fits = (elim (fits) [ true ↦ SubAccept | false ↦ SubOverflowCancel ])\n\nunfoldable pub check_sub_output_append : ℕ → ℕ → ℕ → SubAppendVerdict\ncheck_sub_output_append cur_len add_len max_len = (sub_verdict_of ((leb (((cur_len) + (add_len))) (max_len))))\n\nabbrev pub check_sub_output_append_fits : ℕ → ℕ → ℕ → Bool\ncheck_sub_output_append_fits cur_len add_len max_len = (ltb (((cur_len) + (add_len))) (18446744073709551616))\n" : String}:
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
  lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_eq(c, 65), _ => lazy_rgs(String.eq(r, "borted"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "otRead"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "k"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 84), _ => lazy_rgs(String.eq(r, "ooLarge"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_8(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_9(c, r)

def rg_of_go_7(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 121), _ => rg_of_n_8(r), _ => None{})

def rg_of_n_6(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_7(c, r)

def rg_of_go_5(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_6(r), _ => None{})

def rg_of_n_4(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_5(c, r)

def rg_of_go_3(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_4(r), _ => None{})

def rg_of_n_2(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_3(c, r)

def rg_of_n_10(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "onnOpen"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "onnClosed"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_17(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "borted"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "uth"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_16(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_eq(c, 65), _ => rg_of_n_17(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 82), _ => lazy_rgs(String.eq(r, "ateLimit"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_15(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_16(c, r)

def rg_of_go_14(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_15(r), _ => None{})

def rg_of_n_13(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_14(c, r)

def rg_of_go_12(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_13(r), _ => None{})

def rg_of_n_11(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_12(c, r)

def rg_of_go_27(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "gnore"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 77), _ => lazy_rgs(String.eq(r, "atchResponse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 78), _ => lazy_rgs(String.eq(r, "otification"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "erverRequest"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_26(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_27(c, r)

def rg_of_go_25(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_26(r), _ => None{})

def rg_of_n_24(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_25(c, r)

def rg_of_go_23(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 109), _ => rg_of_n_24(r), _ => None{})

def rg_of_n_22(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_23(c, r)

def rg_of_go_21(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 97), _ => rg_of_n_22(r), _ => None{})

def rg_of_n_20(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_21(c, r)

def rg_of_go_19(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_20(r), _ => None{})

def rg_of_n_18(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_19(c, r)

def rg_of_go_35(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 79), _ => lazy_rgs(U32.is_lt(c, 71), _ => lazy_rgs(U32.is_eq(c, 68), _ => lazy_rgs(String.eq(r, "elete"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 71), _ => lazy_rgs(String.eq(r, "et"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 79), _ => lazy_rgs(String.eq(r, "ther"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "ost"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_34(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_35(c, r)

def rg_of_go_33(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_34(r), _ => None{})

def rg_of_n_32(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_33(c, r)

def rg_of_go_31(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_32(r), _ => None{})

def rg_of_n_30(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_31(c, r)

def rg_of_go_29(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_30(r), _ => None{})

def rg_of_n_28(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_29(c, r)

def rg_of_n_42(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "oolsList"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "oolsCall"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_41(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_lt(c, 80), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "nit"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 80), _ => lazy_rgs(String.eq(r, "ingOrDiscover"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 85), _ => lazy_rgs(U32.is_eq(c, 84), _ => rg_of_n_42(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 85), _ => lazy_rgs(String.eq(r, "nknown"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_40(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_41(c, r)

def rg_of_go_39(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 112), _ => rg_of_n_40(r), _ => None{})

def rg_of_n_38(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_39(c, r)

def rg_of_go_37(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_38(r), _ => None{})

def rg_of_n_36(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_37(c, r)

def rg_of_go_54(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 73), _ => lazy_rgs(U32.is_lt(c, 72), _ => lazy_rgs(U32.is_eq(c, 70), _ => lazy_rgs(String.eq(r, "lush"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 72), _ => lazy_rgs(String.eq(r, "old"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 84), _ => lazy_rgs(U32.is_eq(c, 73), _ => lazy_rgs(String.eq(r, "gnore"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 84), _ => lazy_rgs(String.eq(r, "rigger429"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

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

def rg_of_go_50(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_51(r), _ => None{})

def rg_of_n_49(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_50(c, r)

def rg_of_go_48(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_49(r), _ => None{})

def rg_of_n_47(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_48(c, r)

def rg_of_go_46(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_47(r), _ => None{})

def rg_of_n_45(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_46(c, r)

def rg_of_go_44(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_45(r), _ => None{})

def rg_of_n_43(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_44(c, r)

def rg_of_n_65(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "04"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "02Notify"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_70(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "Parse"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "Invalid"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_go_69(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 52), _ => lazy_rgs(U32.is_lt(c, 49), _ => lazy_rgs(U32.is_eq(c, 48), _ => rg_of_n_70(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 49), _ => lazy_rgs(String.eq(r, ""), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 53), _ => lazy_rgs(U32.is_eq(c, 52), _ => lazy_rgs(String.eq(r, ""), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 53), _ => lazy_rgs(String.eq(r, ""), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_68(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_69(c, r)

def rg_of_go_67(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 49), _ => lazy_rgs(U32.is_eq(c, 48), _ => rg_of_n_68(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 49), _ => lazy_rgs(String.eq(r, "3"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}))

def rg_of_n_66(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_67(c, r)

def rg_of_n_71(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "pcResult"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "pcToolsCall"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "pcMethodNotFound"), _ => Some{Rgs{[], [], Free{}}}, _ => None{})))

def rg_of_go_64(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_lt(c, 52), _ => lazy_rgs(U32.is_eq(c, 50), _ => rg_of_n_65(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 52), _ => rg_of_n_66(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_71(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => lazy_rgs(String.eq(r, "ilentDrop"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})))

def rg_of_n_63(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_64(c, r)

def rg_of_go_62(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_63(r), _ => None{})

def rg_of_n_61(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_62(c, r)

def rg_of_go_60(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_61(r), _ => None{})

def rg_of_n_59(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_60(c, r)

def rg_of_go_58(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_59(r), _ => None{})

def rg_of_n_57(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_58(c, r)

def rg_of_go_56(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_57(r), _ => None{})

def rg_of_n_55(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_56(c, r)

def rg_of_n_72(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "ubAccept"), _ => Some{Rgs{[], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ubOverflowCancel"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}))

def rg_of_n_75(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "eck_sub_output_append"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "eck_sub_output_append_fits"), _ => Some{Rgs{[Whole{}, Whole{}, Whole{}], [], Free{}}}, _ => None{}))

def rg_of_n_76(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "assify_error"), _ => Some{Rgs{[Free{}, Free{}, Free{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "assify_jsonrpc_frame"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}))

def rg_of_go_74(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 108), _ => lazy_rgs(U32.is_eq(c, 104), _ => rg_of_n_75(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 108), _ => rg_of_n_76(r), _ => None{}))

def rg_of_n_73(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_74(c, r)

def rg_of_go_102(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 112), _ => lazy_rgs(U32.is_lt(c, 104), _ => lazy_rgs(U32.is_eq(c, 98), _ => lazy_rgs(String.eq(r, "ody_ok"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 104), _ => lazy_rgs(String.eq(r, "ttp"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 112), _ => lazy_rgs(String.eq(r, "ost"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => lazy_rgs(String.eq(r, "pc"), _ => Some{Rgs{[Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{})))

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
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_99(r), _ => None{})

def rg_of_n_97(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_98(c, r)

def rg_of_go_96(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 103), _ => rg_of_n_97(r), _ => None{})

def rg_of_n_95(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_96(c, r)

def rg_of_go_94(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 100), _ => rg_of_n_95(r), _ => None{})

def rg_of_n_93(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_94(c, r)

def rg_of_go_92(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 105), _ => rg_of_n_93(r), _ => None{})

def rg_of_n_91(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_92(c, r)

def rg_of_go_90(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_91(r), _ => None{})

def rg_of_n_89(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_90(c, r)

def rg_of_go_88(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 98), _ => rg_of_n_89(r), _ => None{})

def rg_of_n_87(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_88(c, r)

def rg_of_go_86(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 95), _ => rg_of_n_87(r), _ => None{})

def rg_of_n_85(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_86(c, r)

def rg_of_go_84(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 101), _ => rg_of_n_85(r), _ => None{})

def rg_of_n_83(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_84(c, r)

def rg_of_go_82(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 116), _ => rg_of_n_83(r), _ => None{})

def rg_of_n_81(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_82(c, r)

def rg_of_go_80(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 117), _ => rg_of_n_81(r), _ => None{})

def rg_of_n_79(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_80(c, r)

def rg_of_go_78(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_eq(c, 111), _ => rg_of_n_79(r), _ => None{})

def rg_of_n_77(+s: String) -> Maybe<&2, Rgs>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{c}, r}: rg_of_go_78(c, r)

def rg_of_n_103(+s: String) -> Maybe<&2, Rgs>:
  lazy_rgs(String.eq(s, "uc"), _ => Some{Rgs{[Whole{}], [Whole{}], Whole{}}}, _ => lazy_rgs(String.eq(s, "tep_notice"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Whole{}, Whole{}], [], Free{}}}, _ => lazy_rgs(String.eq(s, "ub_verdict_of"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{})))

def rg_of_go_1(+c: U32, +r: String) -> Maybe<&2, Rgs>:
  lazy_rgs(U32.is_lt(c, 99), _ => lazy_rgs(U32.is_lt(c, 72), _ => lazy_rgs(U32.is_lt(c, 69), _ => lazy_rgs(U32.is_lt(c, 67), _ => lazy_rgs(U32.is_eq(c, 66), _ => rg_of_n_2(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 67), _ => rg_of_n_10(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 70), _ => lazy_rgs(U32.is_eq(c, 69), _ => rg_of_n_11(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 70), _ => rg_of_n_18(r), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 78), _ => lazy_rgs(U32.is_lt(c, 77), _ => lazy_rgs(U32.is_eq(c, 72), _ => rg_of_n_28(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 77), _ => rg_of_n_36(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 82), _ => lazy_rgs(U32.is_eq(c, 78), _ => rg_of_n_43(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 83), _ => lazy_rgs(U32.is_eq(c, 82), _ => rg_of_n_55(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 83), _ => rg_of_n_72(r), _ => None{}))))), _ => lazy_rgs(U32.is_lt(c, 111), _ => lazy_rgs(U32.is_lt(c, 107), _ => lazy_rgs(U32.is_lt(c, 102), _ => lazy_rgs(U32.is_eq(c, 99), _ => rg_of_n_73(r), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 102), _ => lazy_rgs(String.eq(r, "alse"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 110), _ => lazy_rgs(U32.is_eq(c, 107), _ => lazy_rgs(String.eq(r, "eep_conversation_on_error"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 110), _ => lazy_rgs(String.eq(r, "otice_step_eval"), _ => Some{Rgs{[Free{}, Free{}, Free{}, Free{}], [], Free{}}}, _ => None{}), _ => None{}))), _ => lazy_rgs(U32.is_lt(c, 115), _ => lazy_rgs(U32.is_lt(c, 114), _ => lazy_rgs(U32.is_eq(c, 111), _ => lazy_rgs(String.eq(r, "n_stdin_error"), _ => Some{Rgs{[Free{}], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 114), _ => rg_of_n_77(r), _ => None{})), _ => lazy_rgs(U32.is_lt(c, 116), _ => lazy_rgs(U32.is_eq(c, 115), _ => rg_of_n_103(r), _ => None{}), _ => lazy_rgs(U32.is_lt(c, 122), _ => lazy_rgs(U32.is_eq(c, 116), _ => lazy_rgs(String.eq(r, "rue"), _ => Some{Rgs{[], [], Free{}}}, _ => None{}), _ => None{}), _ => lazy_rgs(U32.is_eq(c, 122), _ => lazy_rgs(String.eq(r, "ero"), _ => Some{Rgs{[], [], Low{}}}, _ => None{}), _ => None{}))))))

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
law data_count_ErrClass:
  {data_ctor_count(spec(), "ErrClass") == Some{4n} : Maybe<&2, Nat>}
def data_count_ErrClass():
  {==}

law ctor_sig_ErrAborted:
  {find_ctor(spec(), "ErrClass", "ErrAborted") == Some{CtorDecl{"ErrAborted", map_antt([]), antt_type(T_ErrClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ErrAborted():
  {==}

law ctor_open_ErrAborted:
  {open(name("ErrAborted", [])) == Some{Open{"ErrAborted", []}} : Maybe<&2, Open>}
def ctor_open_ErrAborted():
  {==}

law ctor_sig_ErrAuth:
  {find_ctor(spec(), "ErrClass", "ErrAuth") == Some{CtorDecl{"ErrAuth", map_antt([]), antt_type(T_ErrClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ErrAuth():
  {==}

law ctor_open_ErrAuth:
  {open(name("ErrAuth", [])) == Some{Open{"ErrAuth", []}} : Maybe<&2, Open>}
def ctor_open_ErrAuth():
  {==}

law ctor_sig_ErrRateLimit:
  {find_ctor(spec(), "ErrClass", "ErrRateLimit") == Some{CtorDecl{"ErrRateLimit", map_antt([]), antt_type(T_ErrClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ErrRateLimit():
  {==}

law ctor_open_ErrRateLimit:
  {open(name("ErrRateLimit", [])) == Some{Open{"ErrRateLimit", []}} : Maybe<&2, Open>}
def ctor_open_ErrRateLimit():
  {==}

law ctor_sig_ErrOther:
  {find_ctor(spec(), "ErrClass", "ErrOther") == Some{CtorDecl{"ErrOther", map_antt([]), antt_type(T_ErrClass{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ErrOther():
  {==}

law ctor_open_ErrOther:
  {open(name("ErrOther", [])) == Some{Open{"ErrOther", []}} : Maybe<&2, Open>}
def ctor_open_ErrOther():
  {==}

law data_roundtrip_ErrClass:
  for +x: K.ErrClass
  {apply_open(open(Ok{T_ErrClass{}, x})) == Ok{T_ErrClass{}, x} : Val}
def data_roundtrip_ErrClass(x):
  match x:
    case K.ErrAborted{}: {==}
    case K.ErrAuth{}: {==}
    case K.ErrRateLimit{}: {==}
    case K.ErrOther{}: {==}

law data_closed_ErrClass:
  for +x: K.ErrClass
  {ctor_in_data(spec(), "ErrClass", open_name(open(Ok{T_ErrClass{}, x}))) == True{} : Bool}
def data_closed_ErrClass(x):
  match x:
    case K.ErrAborted{}: {==}
    case K.ErrAuth{}: {==}
    case K.ErrRateLimit{}: {==}
    case K.ErrOther{}: {==}

law data_count_NoticeAction:
  {data_ctor_count(spec(), "NoticeAction") == Some{4n} : Maybe<&2, Nat>}
def data_count_NoticeAction():
  {==}

law ctor_sig_NoticeIgnore:
  {find_ctor(spec(), "NoticeAction", "NoticeIgnore") == Some{CtorDecl{"NoticeIgnore", map_antt([]), antt_type(T_NoticeAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoticeIgnore():
  {==}

law ctor_open_NoticeIgnore:
  {open(name("NoticeIgnore", [])) == Some{Open{"NoticeIgnore", []}} : Maybe<&2, Open>}
def ctor_open_NoticeIgnore():
  {==}

law ctor_sig_NoticeHold:
  {find_ctor(spec(), "NoticeAction", "NoticeHold") == Some{CtorDecl{"NoticeHold", map_antt([]), antt_type(T_NoticeAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoticeHold():
  {==}

law ctor_open_NoticeHold:
  {open(name("NoticeHold", [])) == Some{Open{"NoticeHold", []}} : Maybe<&2, Open>}
def ctor_open_NoticeHold():
  {==}

law ctor_sig_NoticeFlush:
  {find_ctor(spec(), "NoticeAction", "NoticeFlush") == Some{CtorDecl{"NoticeFlush", map_antt([]), antt_type(T_NoticeAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoticeFlush():
  {==}

law ctor_open_NoticeFlush:
  {open(name("NoticeFlush", [])) == Some{Open{"NoticeFlush", []}} : Maybe<&2, Open>}
def ctor_open_NoticeFlush():
  {==}

law ctor_sig_NoticeTrigger429:
  {find_ctor(spec(), "NoticeAction", "NoticeTrigger429") == Some{CtorDecl{"NoticeTrigger429", map_antt([]), antt_type(T_NoticeAction{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_NoticeTrigger429():
  {==}

law ctor_open_NoticeTrigger429:
  {open(name("NoticeTrigger429", [])) == Some{Open{"NoticeTrigger429", []}} : Maybe<&2, Open>}
def ctor_open_NoticeTrigger429():
  {==}

law data_roundtrip_NoticeAction:
  for +x: K.NoticeAction
  {apply_open(open(Ok{T_NoticeAction{}, x})) == Ok{T_NoticeAction{}, x} : Val}
def data_roundtrip_NoticeAction(x):
  match x:
    case K.NoticeIgnore{}: {==}
    case K.NoticeHold{}: {==}
    case K.NoticeFlush{}: {==}
    case K.NoticeTrigger429{}: {==}

law data_closed_NoticeAction:
  for +x: K.NoticeAction
  {ctor_in_data(spec(), "NoticeAction", open_name(open(Ok{T_NoticeAction{}, x}))) == True{} : Bool}
def data_closed_NoticeAction(x):
  match x:
    case K.NoticeIgnore{}: {==}
    case K.NoticeHold{}: {==}
    case K.NoticeFlush{}: {==}
    case K.NoticeTrigger429{}: {==}

law data_count_McpMethod:
  {data_ctor_count(spec(), "McpMethod") == Some{5n} : Maybe<&2, Nat>}
def data_count_McpMethod():
  {==}

law ctor_sig_McpInit:
  {find_ctor(spec(), "McpMethod", "McpInit") == Some{CtorDecl{"McpInit", map_antt([]), antt_type(T_McpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_McpInit():
  {==}

law ctor_open_McpInit:
  {open(name("McpInit", [])) == Some{Open{"McpInit", []}} : Maybe<&2, Open>}
def ctor_open_McpInit():
  {==}

law ctor_sig_McpPingOrDiscover:
  {find_ctor(spec(), "McpMethod", "McpPingOrDiscover") == Some{CtorDecl{"McpPingOrDiscover", map_antt([]), antt_type(T_McpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_McpPingOrDiscover():
  {==}

law ctor_open_McpPingOrDiscover:
  {open(name("McpPingOrDiscover", [])) == Some{Open{"McpPingOrDiscover", []}} : Maybe<&2, Open>}
def ctor_open_McpPingOrDiscover():
  {==}

law ctor_sig_McpToolsList:
  {find_ctor(spec(), "McpMethod", "McpToolsList") == Some{CtorDecl{"McpToolsList", map_antt([]), antt_type(T_McpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_McpToolsList():
  {==}

law ctor_open_McpToolsList:
  {open(name("McpToolsList", [])) == Some{Open{"McpToolsList", []}} : Maybe<&2, Open>}
def ctor_open_McpToolsList():
  {==}

law ctor_sig_McpToolsCall:
  {find_ctor(spec(), "McpMethod", "McpToolsCall") == Some{CtorDecl{"McpToolsCall", map_antt([]), antt_type(T_McpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_McpToolsCall():
  {==}

law ctor_open_McpToolsCall:
  {open(name("McpToolsCall", [])) == Some{Open{"McpToolsCall", []}} : Maybe<&2, Open>}
def ctor_open_McpToolsCall():
  {==}

law ctor_sig_McpUnknown:
  {find_ctor(spec(), "McpMethod", "McpUnknown") == Some{CtorDecl{"McpUnknown", map_antt([]), antt_type(T_McpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_McpUnknown():
  {==}

law ctor_open_McpUnknown:
  {open(name("McpUnknown", [])) == Some{Open{"McpUnknown", []}} : Maybe<&2, Open>}
def ctor_open_McpUnknown():
  {==}

law data_roundtrip_McpMethod:
  for +x: K.McpMethod
  {apply_open(open(Ok{T_McpMethod{}, x})) == Ok{T_McpMethod{}, x} : Val}
def data_roundtrip_McpMethod(x):
  match x:
    case K.McpInit{}: {==}
    case K.McpPingOrDiscover{}: {==}
    case K.McpToolsList{}: {==}
    case K.McpToolsCall{}: {==}
    case K.McpUnknown{}: {==}

law data_closed_McpMethod:
  for +x: K.McpMethod
  {ctor_in_data(spec(), "McpMethod", open_name(open(Ok{T_McpMethod{}, x}))) == True{} : Bool}
def data_closed_McpMethod(x):
  match x:
    case K.McpInit{}: {==}
    case K.McpPingOrDiscover{}: {==}
    case K.McpToolsList{}: {==}
    case K.McpToolsCall{}: {==}
    case K.McpUnknown{}: {==}

law data_count_HttpRoute:
  {data_ctor_count(spec(), "HttpRoute") == Some{12n} : Maybe<&2, Nat>}
def data_count_HttpRoute():
  {==}

law ctor_sig_Route404:
  {find_ctor(spec(), "HttpRoute", "Route404") == Some{CtorDecl{"Route404", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route404():
  {==}

law ctor_open_Route404:
  {open(name("Route404", [])) == Some{Open{"Route404", []}} : Maybe<&2, Open>}
def ctor_open_Route404():
  {==}

law ctor_sig_Route401:
  {find_ctor(spec(), "HttpRoute", "Route401") == Some{CtorDecl{"Route401", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route401():
  {==}

law ctor_open_Route401:
  {open(name("Route401", [])) == Some{Open{"Route401", []}} : Maybe<&2, Open>}
def ctor_open_Route401():
  {==}

law ctor_sig_Route405:
  {find_ctor(spec(), "HttpRoute", "Route405") == Some{CtorDecl{"Route405", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route405():
  {==}

law ctor_open_Route405:
  {open(name("Route405", [])) == Some{Open{"Route405", []}} : Maybe<&2, Open>}
def ctor_open_Route405():
  {==}

law ctor_sig_Route204:
  {find_ctor(spec(), "HttpRoute", "Route204") == Some{CtorDecl{"Route204", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route204():
  {==}

law ctor_open_Route204:
  {open(name("Route204", [])) == Some{Open{"Route204", []}} : Maybe<&2, Open>}
def ctor_open_Route204():
  {==}

law ctor_sig_Route413:
  {find_ctor(spec(), "HttpRoute", "Route413") == Some{CtorDecl{"Route413", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route413():
  {==}

law ctor_open_Route413:
  {open(name("Route413", [])) == Some{Open{"Route413", []}} : Maybe<&2, Open>}
def ctor_open_Route413():
  {==}

law ctor_sig_RouteSilentDrop:
  {find_ctor(spec(), "HttpRoute", "RouteSilentDrop") == Some{CtorDecl{"RouteSilentDrop", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RouteSilentDrop():
  {==}

law ctor_open_RouteSilentDrop:
  {open(name("RouteSilentDrop", [])) == Some{Open{"RouteSilentDrop", []}} : Maybe<&2, Open>}
def ctor_open_RouteSilentDrop():
  {==}

law ctor_sig_Route400Parse:
  {find_ctor(spec(), "HttpRoute", "Route400Parse") == Some{CtorDecl{"Route400Parse", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route400Parse():
  {==}

law ctor_open_Route400Parse:
  {open(name("Route400Parse", [])) == Some{Open{"Route400Parse", []}} : Maybe<&2, Open>}
def ctor_open_Route400Parse():
  {==}

law ctor_sig_Route400Invalid:
  {find_ctor(spec(), "HttpRoute", "Route400Invalid") == Some{CtorDecl{"Route400Invalid", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route400Invalid():
  {==}

law ctor_open_Route400Invalid:
  {open(name("Route400Invalid", [])) == Some{Open{"Route400Invalid", []}} : Maybe<&2, Open>}
def ctor_open_Route400Invalid():
  {==}

law ctor_sig_Route202Notify:
  {find_ctor(spec(), "HttpRoute", "Route202Notify") == Some{CtorDecl{"Route202Notify", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_Route202Notify():
  {==}

law ctor_open_Route202Notify:
  {open(name("Route202Notify", [])) == Some{Open{"Route202Notify", []}} : Maybe<&2, Open>}
def ctor_open_Route202Notify():
  {==}

law ctor_sig_RouteRpcResult:
  {find_ctor(spec(), "HttpRoute", "RouteRpcResult") == Some{CtorDecl{"RouteRpcResult", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RouteRpcResult():
  {==}

law ctor_open_RouteRpcResult:
  {open(name("RouteRpcResult", [])) == Some{Open{"RouteRpcResult", []}} : Maybe<&2, Open>}
def ctor_open_RouteRpcResult():
  {==}

law ctor_sig_RouteRpcToolsCall:
  {find_ctor(spec(), "HttpRoute", "RouteRpcToolsCall") == Some{CtorDecl{"RouteRpcToolsCall", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RouteRpcToolsCall():
  {==}

law ctor_open_RouteRpcToolsCall:
  {open(name("RouteRpcToolsCall", [])) == Some{Open{"RouteRpcToolsCall", []}} : Maybe<&2, Open>}
def ctor_open_RouteRpcToolsCall():
  {==}

law ctor_sig_RouteRpcMethodNotFound:
  {find_ctor(spec(), "HttpRoute", "RouteRpcMethodNotFound") == Some{CtorDecl{"RouteRpcMethodNotFound", map_antt([]), antt_type(T_HttpRoute{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_RouteRpcMethodNotFound():
  {==}

law ctor_open_RouteRpcMethodNotFound:
  {open(name("RouteRpcMethodNotFound", [])) == Some{Open{"RouteRpcMethodNotFound", []}} : Maybe<&2, Open>}
def ctor_open_RouteRpcMethodNotFound():
  {==}

law data_roundtrip_HttpRoute:
  for +x: K.HttpRoute
  {apply_open(open(Ok{T_HttpRoute{}, x})) == Ok{T_HttpRoute{}, x} : Val}
def data_roundtrip_HttpRoute(x):
  match x:
    case K.Route404{}: {==}
    case K.Route401{}: {==}
    case K.Route405{}: {==}
    case K.Route204{}: {==}
    case K.Route413{}: {==}
    case K.RouteSilentDrop{}: {==}
    case K.Route400Parse{}: {==}
    case K.Route400Invalid{}: {==}
    case K.Route202Notify{}: {==}
    case K.RouteRpcResult{}: {==}
    case K.RouteRpcToolsCall{}: {==}
    case K.RouteRpcMethodNotFound{}: {==}

law data_closed_HttpRoute:
  for +x: K.HttpRoute
  {ctor_in_data(spec(), "HttpRoute", open_name(open(Ok{T_HttpRoute{}, x}))) == True{} : Bool}
def data_closed_HttpRoute(x):
  match x:
    case K.Route404{}: {==}
    case K.Route401{}: {==}
    case K.Route405{}: {==}
    case K.Route204{}: {==}
    case K.Route413{}: {==}
    case K.RouteSilentDrop{}: {==}
    case K.Route400Parse{}: {==}
    case K.Route400Invalid{}: {==}
    case K.Route202Notify{}: {==}
    case K.RouteRpcResult{}: {==}
    case K.RouteRpcToolsCall{}: {==}
    case K.RouteRpcMethodNotFound{}: {==}

law data_count_BodyReadStatus:
  {data_ctor_count(spec(), "BodyReadStatus") == Some{4n} : Maybe<&2, Nat>}
def data_count_BodyReadStatus():
  {==}

law ctor_sig_BodyNotRead:
  {find_ctor(spec(), "BodyReadStatus", "BodyNotRead") == Some{CtorDecl{"BodyNotRead", map_antt([]), antt_type(T_BodyReadStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BodyNotRead():
  {==}

law ctor_open_BodyNotRead:
  {open(name("BodyNotRead", [])) == Some{Open{"BodyNotRead", []}} : Maybe<&2, Open>}
def ctor_open_BodyNotRead():
  {==}

law ctor_sig_BodyOk:
  {find_ctor(spec(), "BodyReadStatus", "BodyOk") == Some{CtorDecl{"BodyOk", map_antt([]), antt_type(T_BodyReadStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BodyOk():
  {==}

law ctor_open_BodyOk:
  {open(name("BodyOk", [])) == Some{Open{"BodyOk", []}} : Maybe<&2, Open>}
def ctor_open_BodyOk():
  {==}

law ctor_sig_BodyTooLarge:
  {find_ctor(spec(), "BodyReadStatus", "BodyTooLarge") == Some{CtorDecl{"BodyTooLarge", map_antt([]), antt_type(T_BodyReadStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BodyTooLarge():
  {==}

law ctor_open_BodyTooLarge:
  {open(name("BodyTooLarge", [])) == Some{Open{"BodyTooLarge", []}} : Maybe<&2, Open>}
def ctor_open_BodyTooLarge():
  {==}

law ctor_sig_BodyAborted:
  {find_ctor(spec(), "BodyReadStatus", "BodyAborted") == Some{CtorDecl{"BodyAborted", map_antt([]), antt_type(T_BodyReadStatus{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_BodyAborted():
  {==}

law ctor_open_BodyAborted:
  {open(name("BodyAborted", [])) == Some{Open{"BodyAborted", []}} : Maybe<&2, Open>}
def ctor_open_BodyAborted():
  {==}

law data_roundtrip_BodyReadStatus:
  for +x: K.BodyReadStatus
  {apply_open(open(Ok{T_BodyReadStatus{}, x})) == Ok{T_BodyReadStatus{}, x} : Val}
def data_roundtrip_BodyReadStatus(x):
  match x:
    case K.BodyNotRead{}: {==}
    case K.BodyOk{}: {==}
    case K.BodyTooLarge{}: {==}
    case K.BodyAborted{}: {==}

law data_closed_BodyReadStatus:
  for +x: K.BodyReadStatus
  {ctor_in_data(spec(), "BodyReadStatus", open_name(open(Ok{T_BodyReadStatus{}, x}))) == True{} : Bool}
def data_closed_BodyReadStatus(x):
  match x:
    case K.BodyNotRead{}: {==}
    case K.BodyOk{}: {==}
    case K.BodyTooLarge{}: {==}
    case K.BodyAborted{}: {==}

law data_count_HttpMethod:
  {data_ctor_count(spec(), "HttpMethod") == Some{4n} : Maybe<&2, Nat>}
def data_count_HttpMethod():
  {==}

law ctor_sig_HttpGet:
  {find_ctor(spec(), "HttpMethod", "HttpGet") == Some{CtorDecl{"HttpGet", map_antt([]), antt_type(T_HttpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HttpGet():
  {==}

law ctor_open_HttpGet:
  {open(name("HttpGet", [])) == Some{Open{"HttpGet", []}} : Maybe<&2, Open>}
def ctor_open_HttpGet():
  {==}

law ctor_sig_HttpPost:
  {find_ctor(spec(), "HttpMethod", "HttpPost") == Some{CtorDecl{"HttpPost", map_antt([]), antt_type(T_HttpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HttpPost():
  {==}

law ctor_open_HttpPost:
  {open(name("HttpPost", [])) == Some{Open{"HttpPost", []}} : Maybe<&2, Open>}
def ctor_open_HttpPost():
  {==}

law ctor_sig_HttpDelete:
  {find_ctor(spec(), "HttpMethod", "HttpDelete") == Some{CtorDecl{"HttpDelete", map_antt([]), antt_type(T_HttpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HttpDelete():
  {==}

law ctor_open_HttpDelete:
  {open(name("HttpDelete", [])) == Some{Open{"HttpDelete", []}} : Maybe<&2, Open>}
def ctor_open_HttpDelete():
  {==}

law ctor_sig_HttpOther:
  {find_ctor(spec(), "HttpMethod", "HttpOther") == Some{CtorDecl{"HttpOther", map_antt([]), antt_type(T_HttpMethod{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_HttpOther():
  {==}

law ctor_open_HttpOther:
  {open(name("HttpOther", [])) == Some{Open{"HttpOther", []}} : Maybe<&2, Open>}
def ctor_open_HttpOther():
  {==}

law data_roundtrip_HttpMethod:
  for +x: K.HttpMethod
  {apply_open(open(Ok{T_HttpMethod{}, x})) == Ok{T_HttpMethod{}, x} : Val}
def data_roundtrip_HttpMethod(x):
  match x:
    case K.HttpGet{}: {==}
    case K.HttpPost{}: {==}
    case K.HttpDelete{}: {==}
    case K.HttpOther{}: {==}

law data_closed_HttpMethod:
  for +x: K.HttpMethod
  {ctor_in_data(spec(), "HttpMethod", open_name(open(Ok{T_HttpMethod{}, x}))) == True{} : Bool}
def data_closed_HttpMethod(x):
  match x:
    case K.HttpGet{}: {==}
    case K.HttpPost{}: {==}
    case K.HttpDelete{}: {==}
    case K.HttpOther{}: {==}

law data_count_RpcFrameKind:
  {data_ctor_count(spec(), "RpcFrameKind") == Some{4n} : Maybe<&2, Nat>}
def data_count_RpcFrameKind():
  {==}

law ctor_sig_FrameIgnore:
  {find_ctor(spec(), "RpcFrameKind", "FrameIgnore") == Some{CtorDecl{"FrameIgnore", map_antt([]), antt_type(T_RpcFrameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FrameIgnore():
  {==}

law ctor_open_FrameIgnore:
  {open(name("FrameIgnore", [])) == Some{Open{"FrameIgnore", []}} : Maybe<&2, Open>}
def ctor_open_FrameIgnore():
  {==}

law ctor_sig_FrameMatchResponse:
  {find_ctor(spec(), "RpcFrameKind", "FrameMatchResponse") == Some{CtorDecl{"FrameMatchResponse", map_antt([]), antt_type(T_RpcFrameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FrameMatchResponse():
  {==}

law ctor_open_FrameMatchResponse:
  {open(name("FrameMatchResponse", [])) == Some{Open{"FrameMatchResponse", []}} : Maybe<&2, Open>}
def ctor_open_FrameMatchResponse():
  {==}

law ctor_sig_FrameServerRequest:
  {find_ctor(spec(), "RpcFrameKind", "FrameServerRequest") == Some{CtorDecl{"FrameServerRequest", map_antt([]), antt_type(T_RpcFrameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FrameServerRequest():
  {==}

law ctor_open_FrameServerRequest:
  {open(name("FrameServerRequest", [])) == Some{Open{"FrameServerRequest", []}} : Maybe<&2, Open>}
def ctor_open_FrameServerRequest():
  {==}

law ctor_sig_FrameNotification:
  {find_ctor(spec(), "RpcFrameKind", "FrameNotification") == Some{CtorDecl{"FrameNotification", map_antt([]), antt_type(T_RpcFrameKind{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_FrameNotification():
  {==}

law ctor_open_FrameNotification:
  {open(name("FrameNotification", [])) == Some{Open{"FrameNotification", []}} : Maybe<&2, Open>}
def ctor_open_FrameNotification():
  {==}

law data_roundtrip_RpcFrameKind:
  for +x: K.RpcFrameKind
  {apply_open(open(Ok{T_RpcFrameKind{}, x})) == Ok{T_RpcFrameKind{}, x} : Val}
def data_roundtrip_RpcFrameKind(x):
  match x:
    case K.FrameIgnore{}: {==}
    case K.FrameMatchResponse{}: {==}
    case K.FrameServerRequest{}: {==}
    case K.FrameNotification{}: {==}

law data_closed_RpcFrameKind:
  for +x: K.RpcFrameKind
  {ctor_in_data(spec(), "RpcFrameKind", open_name(open(Ok{T_RpcFrameKind{}, x}))) == True{} : Bool}
def data_closed_RpcFrameKind(x):
  match x:
    case K.FrameIgnore{}: {==}
    case K.FrameMatchResponse{}: {==}
    case K.FrameServerRequest{}: {==}
    case K.FrameNotification{}: {==}

law data_count_ClientTransportState:
  {data_ctor_count(spec(), "ClientTransportState") == Some{2n} : Maybe<&2, Nat>}
def data_count_ClientTransportState():
  {==}

law ctor_sig_ConnOpen:
  {find_ctor(spec(), "ClientTransportState", "ConnOpen") == Some{CtorDecl{"ConnOpen", map_antt([]), antt_type(T_ClientTransportState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ConnOpen():
  {==}

law ctor_open_ConnOpen:
  {open(name("ConnOpen", [])) == Some{Open{"ConnOpen", []}} : Maybe<&2, Open>}
def ctor_open_ConnOpen():
  {==}

law ctor_sig_ConnClosed:
  {find_ctor(spec(), "ClientTransportState", "ConnClosed") == Some{CtorDecl{"ConnClosed", map_antt([]), antt_type(T_ClientTransportState{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_ConnClosed():
  {==}

law ctor_open_ConnClosed:
  {open(name("ConnClosed", [])) == Some{Open{"ConnClosed", []}} : Maybe<&2, Open>}
def ctor_open_ConnClosed():
  {==}

law data_roundtrip_ClientTransportState:
  for +x: K.ClientTransportState
  {apply_open(open(Ok{T_ClientTransportState{}, x})) == Ok{T_ClientTransportState{}, x} : Val}
def data_roundtrip_ClientTransportState(x):
  match x:
    case K.ConnOpen{}: {==}
    case K.ConnClosed{}: {==}

law data_closed_ClientTransportState:
  for +x: K.ClientTransportState
  {ctor_in_data(spec(), "ClientTransportState", open_name(open(Ok{T_ClientTransportState{}, x}))) == True{} : Bool}
def data_closed_ClientTransportState(x):
  match x:
    case K.ConnOpen{}: {==}
    case K.ConnClosed{}: {==}

law data_count_SubAppendVerdict:
  {data_ctor_count(spec(), "SubAppendVerdict") == Some{2n} : Maybe<&2, Nat>}
def data_count_SubAppendVerdict():
  {==}

law ctor_sig_SubAccept:
  {find_ctor(spec(), "SubAppendVerdict", "SubAccept") == Some{CtorDecl{"SubAccept", map_antt([]), antt_type(T_SubAppendVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_SubAccept():
  {==}

law ctor_open_SubAccept:
  {open(name("SubAccept", [])) == Some{Open{"SubAccept", []}} : Maybe<&2, Open>}
def ctor_open_SubAccept():
  {==}

law ctor_sig_SubOverflowCancel:
  {find_ctor(spec(), "SubAppendVerdict", "SubOverflowCancel") == Some{CtorDecl{"SubOverflowCancel", map_antt([]), antt_type(T_SubAppendVerdict{})}} : Maybe<&2, CtorDecl>}
def ctor_sig_SubOverflowCancel():
  {==}

law ctor_open_SubOverflowCancel:
  {open(name("SubOverflowCancel", [])) == Some{Open{"SubOverflowCancel", []}} : Maybe<&2, Open>}
def ctor_open_SubOverflowCancel():
  {==}

law data_roundtrip_SubAppendVerdict:
  for +x: K.SubAppendVerdict
  {apply_open(open(Ok{T_SubAppendVerdict{}, x})) == Ok{T_SubAppendVerdict{}, x} : Val}
def data_roundtrip_SubAppendVerdict(x):
  match x:
    case K.SubAccept{}: {==}
    case K.SubOverflowCancel{}: {==}

law data_closed_SubAppendVerdict:
  for +x: K.SubAppendVerdict
  {ctor_in_data(spec(), "SubAppendVerdict", open_name(open(Ok{T_SubAppendVerdict{}, x}))) == True{} : Bool}
def data_closed_SubAppendVerdict(x):
  match x:
    case K.SubAccept{}: {==}
    case K.SubOverflowCancel{}: {==}

# ---------------------------------------------------------------------------
# Signature ties and meaning proofs for every function, read from spec().
# ---------------------------------------------------------------------------
def sig_classify_error() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}], T_ErrClass{}}

law sig_match_classify_error:
  {def_sig(spec(), "classify_error") == Some{antt_sig(sig_classify_error())} : Maybe<&2, List<&2, String>>}
def sig_match_classify_error():
  {==}

law def_eqs_classify_error:
  {def_eqs(spec(), "classify_error") == d_classify_error() : List<&2, Eq>}
def def_eqs_classify_error():
  {==}

def sig_type_classify_error() -> fn_type(sig_classify_error()):
  a0 => a1 => a2 => K.classify_error(a0, a1, a2)

law mean_classify_error:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  {run(d_classify_error(), "classify_error", [Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_ErrClass{}, K.classify_error(a0, a1, a2)} : Val}
def mean_classify_error(a0, a1, a2):
  match a0 a1 a2:
    case True{} +is_auth +is_rate_limit:
      {==}
    case False{} True{} +is_rate_limit:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def sig_keep_conversation_on_error() -> SigTy:
  SigTy{[T_ErrClass{}], Boo{}}

law sig_match_keep_conversation_on_error:
  {def_sig(spec(), "keep_conversation_on_error") == Some{antt_sig(sig_keep_conversation_on_error())} : Maybe<&2, List<&2, String>>}
def sig_match_keep_conversation_on_error():
  {==}

law def_eqs_keep_conversation_on_error:
  {def_eqs(spec(), "keep_conversation_on_error") == d_keep_conversation_on_error() : List<&2, Eq>}
def def_eqs_keep_conversation_on_error():
  {==}

def sig_type_keep_conversation_on_error() -> fn_type(sig_keep_conversation_on_error()):
  a0 => K.keep_conversation_on_error(a0)

law mean_keep_conversation_on_error:
  for +a0: K.ErrClass
  {run(d_keep_conversation_on_error(), "keep_conversation_on_error", [Ok{T_ErrClass{}, a0}]) == Ok{Boo{}, K.keep_conversation_on_error(a0)} : Val}
def mean_keep_conversation_on_error(a0):
  match a0:
    case K.ErrAborted{}:
      {==}
    case K.ErrRateLimit{}:
      {==}
    case K.ErrAuth{}:
      {==}
    case K.ErrOther{}:
      {==}

def sig_notice_step_eval() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}], T_NoticeAction{}}

law sig_match_notice_step_eval:
  {def_sig(spec(), "notice_step_eval") == Some{antt_sig(sig_notice_step_eval())} : Maybe<&2, List<&2, String>>}
def sig_match_notice_step_eval():
  {==}

law def_eqs_notice_step_eval:
  {def_eqs(spec(), "notice_step_eval") == d_notice_step_eval() : List<&2, Eq>}
def def_eqs_notice_step_eval():
  {==}

def sig_type_notice_step_eval() -> fn_type(sig_notice_step_eval()):
  a0 => a1 => a2 => a3 => K.notice_step_eval(a0, a1, a2, a3)

law mean_notice_step_eval:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  {run(d_notice_step_eval(), "notice_step_eval", [Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_NoticeAction{}, K.notice_step_eval(a0, a1, a2, a3)} : Val}
def mean_notice_step_eval(a0, a1, a2, a3):
  match a0 a1 a2 a3:
    case True{} True{} True{} +fits_len:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} +fits_len:
      {==}
    case True{} False{} False{} +fits_len:
      {==}
    case False{} True{} True{} +fits_len:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} +fits_len:
      {==}
    case False{} False{} False{} +fits_len:
      {==}

def sig_step_notice() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Num{}, Num{}], T_NoticeAction{}}

law sig_match_step_notice:
  {def_sig(spec(), "step_notice") == Some{antt_sig(sig_step_notice())} : Maybe<&2, List<&2, String>>}
def sig_match_step_notice():
  {==}

law def_eqs_step_notice:
  {def_eqs(spec(), "step_notice") == d_step_notice() : List<&2, Eq>}
def def_eqs_step_notice():
  {==}

def sig_type_step_notice() -> fn_type(sig_step_notice()):
  a0 => a1 => a2 => a3 => a4 => K.step_notice(a0, a1, a2, a3, a4)

def typed_step_notice(a0: rg_type(rg_at(rg_needs("step_notice"), 0n), Bool), a1: rg_type(rg_at(rg_needs("step_notice"), 1n), Bool), a2: rg_type(rg_at(rg_needs("step_notice"), 2n), Bool), a3: rg_type(rg_at(rg_needs("step_notice"), 3n), Nat), a4: rg_type(rg_at(rg_needs("step_notice"), 4n), Nat)) -> rg_type(rg_gives("step_notice"), K.NoticeAction):
  K.step_notice(a0, a1, a2, a3, a4)

law mean_step_notice:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Nat
  for +a4: Nat
  {run(d_step_notice(), "step_notice", [Ok{Num{}, a4}, Ok{Num{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_NoticeAction{}, K.step_notice(a0, a1, a2, a3, a4)} : Val}
def mean_step_notice(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case +has_held +is_retry_prefix +is_quota_hit +next_len +max_len:
      {==}

def sig_route_bridge_rpc() -> SigTy:
  SigTy{[T_McpMethod{}, Boo{}], T_HttpRoute{}}

law sig_match_route_bridge_rpc:
  {def_sig(spec(), "route_bridge_rpc") == Some{antt_sig(sig_route_bridge_rpc())} : Maybe<&2, List<&2, String>>}
def sig_match_route_bridge_rpc():
  {==}

law def_eqs_route_bridge_rpc:
  {def_eqs(spec(), "route_bridge_rpc") == d_route_bridge_rpc() : List<&2, Eq>}
def def_eqs_route_bridge_rpc():
  {==}

def sig_type_route_bridge_rpc() -> fn_type(sig_route_bridge_rpc()):
  a0 => a1 => K.route_bridge_rpc(a0, a1)

law mean_route_bridge_rpc:
  for +a0: K.McpMethod
  for +a1: Bool
  {run(d_route_bridge_rpc(), "route_bridge_rpc", [Ok{Boo{}, a1}, Ok{T_McpMethod{}, a0}]) == Ok{T_HttpRoute{}, K.route_bridge_rpc(a0, a1)} : Val}
def mean_route_bridge_rpc(a0, a1):
  match a0 a1:
    case K.McpInit{} +tool_name_ok:
      {==}
    case K.McpPingOrDiscover{} +tool_name_ok:
      {==}
    case K.McpToolsList{} +tool_name_ok:
      {==}
    case K.McpToolsCall{} True{}:
      {==}
    case K.McpToolsCall{} False{}:
      {==}
    case K.McpUnknown{} +tool_name_ok:
      {==}

def sig_route_bridge_body_ok() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, T_McpMethod{}, Boo{}], T_HttpRoute{}}

law sig_match_route_bridge_body_ok:
  {def_sig(spec(), "route_bridge_body_ok") == Some{antt_sig(sig_route_bridge_body_ok())} : Maybe<&2, List<&2, String>>}
def sig_match_route_bridge_body_ok():
  {==}

law def_eqs_route_bridge_body_ok:
  {def_eqs(spec(), "route_bridge_body_ok") == d_route_bridge_body_ok() : List<&2, Eq>}
def def_eqs_route_bridge_body_ok():
  {==}

def sig_type_route_bridge_body_ok() -> fn_type(sig_route_bridge_body_ok()):
  a0 => a1 => a2 => a3 => a4 => a5 => K.route_bridge_body_ok(a0, a1, a2, a3, a4, a5)

law mean_route_bridge_body_ok:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: K.McpMethod
  for +a5: Bool
  {run(d_route_bridge_body_ok(), "route_bridge_body_ok", [Ok{Boo{}, a5}, Ok{T_McpMethod{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_HttpRoute{}, K.route_bridge_body_ok(a0, a1, a2, a3, a4, a5)} : Val}
def mean_route_bridge_body_ok(a0, a1, a2, a3, a4, a5):
  match a0 a1 a2 a3 a4 a5:
    case False{} +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} False{} +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} True{} False{} +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} True{} True{} False{} +mcp_method +tool_name_ok:
      {==}
    case True{} True{} True{} True{} +mcp_method +tool_name_ok:
      {==}

def sig_route_bridge_post() -> SigTy:
  SigTy{[T_BodyReadStatus{}, Boo{}, Boo{}, Boo{}, Boo{}, T_McpMethod{}, Boo{}], T_HttpRoute{}}

law sig_match_route_bridge_post:
  {def_sig(spec(), "route_bridge_post") == Some{antt_sig(sig_route_bridge_post())} : Maybe<&2, List<&2, String>>}
def sig_match_route_bridge_post():
  {==}

law def_eqs_route_bridge_post:
  {def_eqs(spec(), "route_bridge_post") == d_route_bridge_post() : List<&2, Eq>}
def def_eqs_route_bridge_post():
  {==}

def sig_type_route_bridge_post() -> fn_type(sig_route_bridge_post()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => K.route_bridge_post(a0, a1, a2, a3, a4, a5, a6)

law mean_route_bridge_post:
  for +a0: K.BodyReadStatus
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  for +a5: K.McpMethod
  for +a6: Bool
  {run(d_route_bridge_post(), "route_bridge_post", [Ok{Boo{}, a6}, Ok{T_McpMethod{}, a5}, Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{T_BodyReadStatus{}, a0}]) == Ok{T_HttpRoute{}, K.route_bridge_post(a0, a1, a2, a3, a4, a5, a6)} : Val}
def mean_route_bridge_post(a0, a1, a2, a3, a4, a5, a6):
  match a0 a1 a2 a3 a4 a5 a6:
    case K.BodyNotRead{} +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case K.BodyAborted{} +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case K.BodyTooLarge{} +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case K.BodyOk{} +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}

def sig_route_bridge_http() -> SigTy:
  SigTy{[Boo{}, Boo{}, T_HttpMethod{}, T_BodyReadStatus{}, Boo{}, Boo{}, Boo{}, Boo{}, T_McpMethod{}, Boo{}], T_HttpRoute{}}

law sig_match_route_bridge_http:
  {def_sig(spec(), "route_bridge_http") == Some{antt_sig(sig_route_bridge_http())} : Maybe<&2, List<&2, String>>}
def sig_match_route_bridge_http():
  {==}

law def_eqs_route_bridge_http:
  {def_eqs(spec(), "route_bridge_http") == d_route_bridge_http() : List<&2, Eq>}
def def_eqs_route_bridge_http():
  {==}

def sig_type_route_bridge_http() -> fn_type(sig_route_bridge_http()):
  a0 => a1 => a2 => a3 => a4 => a5 => a6 => a7 => a8 => a9 => K.route_bridge_http(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)

law mean_route_bridge_http:
  for +a0: Bool
  for +a1: Bool
  for +a2: K.HttpMethod
  for +a3: K.BodyReadStatus
  for +a4: Bool
  for +a5: Bool
  for +a6: Bool
  for +a7: Bool
  for +a8: K.McpMethod
  for +a9: Bool
  {run(d_route_bridge_http(), "route_bridge_http", [Ok{Boo{}, a9}, Ok{T_McpMethod{}, a8}, Ok{Boo{}, a7}, Ok{Boo{}, a6}, Ok{Boo{}, a5}, Ok{Boo{}, a4}, Ok{T_BodyReadStatus{}, a3}, Ok{T_HttpMethod{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_HttpRoute{}, K.route_bridge_http(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)} : Val}
def mean_route_bridge_http(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9:
    case False{} +auth_ok_pre +method +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      match method:
        case K.HttpGet{}:
          {==}
        case K.HttpPost{}:
          {==}
        case K.HttpDelete{}:
          {==}
        case K.HttpOther{}:
          {==}
    case True{} False{} +method +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      match method:
        case K.HttpGet{}:
          {==}
        case K.HttpPost{}:
          {==}
        case K.HttpDelete{}:
          {==}
        case K.HttpOther{}:
          {==}
    case True{} True{} K.HttpGet{} +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} True{} K.HttpDelete{} +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} True{} K.HttpOther{} +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}
    case True{} True{} K.HttpPost{} +body_status +auth_ok_post +json_ok +rpc_valid +has_id +mcp_method +tool_name_ok:
      {==}

def sig_classify_jsonrpc_frame() -> SigTy:
  SigTy{[Boo{}, Boo{}, Boo{}, Boo{}, Boo{}], T_RpcFrameKind{}}

law sig_match_classify_jsonrpc_frame:
  {def_sig(spec(), "classify_jsonrpc_frame") == Some{antt_sig(sig_classify_jsonrpc_frame())} : Maybe<&2, List<&2, String>>}
def sig_match_classify_jsonrpc_frame():
  {==}

law def_eqs_classify_jsonrpc_frame:
  {def_eqs(spec(), "classify_jsonrpc_frame") == d_classify_jsonrpc_frame() : List<&2, Eq>}
def def_eqs_classify_jsonrpc_frame():
  {==}

def sig_type_classify_jsonrpc_frame() -> fn_type(sig_classify_jsonrpc_frame()):
  a0 => a1 => a2 => a3 => a4 => K.classify_jsonrpc_frame(a0, a1, a2, a3, a4)

law mean_classify_jsonrpc_frame:
  for +a0: Bool
  for +a1: Bool
  for +a2: Bool
  for +a3: Bool
  for +a4: Bool
  {run(d_classify_jsonrpc_frame(), "classify_jsonrpc_frame", [Ok{Boo{}, a4}, Ok{Boo{}, a3}, Ok{Boo{}, a2}, Ok{Boo{}, a1}, Ok{Boo{}, a0}]) == Ok{T_RpcFrameKind{}, K.classify_jsonrpc_frame(a0, a1, a2, a3, a4)} : Val}
def mean_classify_jsonrpc_frame(a0, a1, a2, a3, a4):
  match a0 a1 a2 a3 a4:
    case False{} +has_method +has_id +id_is_safe_int +id_matches_pending:
      {==}
    case True{} True{} True{} +id_is_safe_int +id_matches_pending:
      {==}
    case True{} True{} False{} +id_is_safe_int +id_matches_pending:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} +id_matches_pending:
      {==}
    case True{} False{} False{} +id_is_safe_int +id_matches_pending:
      {==}

def sig_on_stdin_error() -> SigTy:
  SigTy{[T_ClientTransportState{}], T_ClientTransportState{}}

law sig_match_on_stdin_error:
  {def_sig(spec(), "on_stdin_error") == Some{antt_sig(sig_on_stdin_error())} : Maybe<&2, List<&2, String>>}
def sig_match_on_stdin_error():
  {==}

law def_eqs_on_stdin_error:
  {def_eqs(spec(), "on_stdin_error") == d_on_stdin_error() : List<&2, Eq>}
def def_eqs_on_stdin_error():
  {==}

def sig_type_on_stdin_error() -> fn_type(sig_on_stdin_error()):
  a0 => K.on_stdin_error(a0)

law mean_on_stdin_error:
  for +a0: K.ClientTransportState
  {run(d_on_stdin_error(), "on_stdin_error", [Ok{T_ClientTransportState{}, a0}]) == Ok{T_ClientTransportState{}, K.on_stdin_error(a0)} : Val}
def mean_on_stdin_error(a0):
  match a0:
    case +state:
      {==}

def sig_sub_verdict_of() -> SigTy:
  SigTy{[Boo{}], T_SubAppendVerdict{}}

law sig_match_sub_verdict_of:
  {def_sig(spec(), "sub_verdict_of") == Some{antt_sig(sig_sub_verdict_of())} : Maybe<&2, List<&2, String>>}
def sig_match_sub_verdict_of():
  {==}

law def_eqs_sub_verdict_of:
  {def_eqs(spec(), "sub_verdict_of") == d_sub_verdict_of() : List<&2, Eq>}
def def_eqs_sub_verdict_of():
  {==}

def sig_type_sub_verdict_of() -> fn_type(sig_sub_verdict_of()):
  a0 => K.sub_verdict_of(a0)

law mean_sub_verdict_of:
  for +a0: Bool
  {run(d_sub_verdict_of(), "sub_verdict_of", [Ok{Boo{}, a0}]) == Ok{T_SubAppendVerdict{}, K.sub_verdict_of(a0)} : Val}
def mean_sub_verdict_of(a0):
  match a0:
    case True{}:
      {==}
    case False{}:
      {==}

def sig_check_sub_output_append() -> SigTy:
  SigTy{[Num{}, Num{}, Num{}], T_SubAppendVerdict{}}

law sig_match_check_sub_output_append:
  {def_sig(spec(), "check_sub_output_append") == Some{antt_sig(sig_check_sub_output_append())} : Maybe<&2, List<&2, String>>}
def sig_match_check_sub_output_append():
  {==}

law def_eqs_check_sub_output_append:
  {def_eqs(spec(), "check_sub_output_append") == d_check_sub_output_append() : List<&2, Eq>}
def def_eqs_check_sub_output_append():
  {==}

def sig_type_check_sub_output_append() -> fn_type(sig_check_sub_output_append()):
  a0 => a1 => a2 => K.check_sub_output_append(a0, a1, a2)

def typed_check_sub_output_append(a0: rg_type(rg_at(rg_needs("check_sub_output_append"), 0n), Nat), a1: rg_type(rg_at(rg_needs("check_sub_output_append"), 1n), Nat), a2: rg_type(rg_at(rg_needs("check_sub_output_append"), 2n), Nat)) -> rg_type(rg_gives("check_sub_output_append"), K.SubAppendVerdict):
  K.check_sub_output_append(a0, a1, a2)

law mean_check_sub_output_append:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_check_sub_output_append(), "check_sub_output_append", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{T_SubAppendVerdict{}, K.check_sub_output_append(a0, a1, a2)} : Val}
def mean_check_sub_output_append(a0, a1, a2):
  match a0 a1 a2:
    case +cur_len +add_len +max_len:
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

law sig_match_check_sub_output_append_fits:
  {def_sig(spec(), "check_sub_output_append_fits") == Some{antt_sig(SigTy{[Num{}, Num{}, Num{}], Boo{}})} : Maybe<&2, List<&2, String>>}
def sig_match_check_sub_output_append_fits():
  {==}

law def_eqs_check_sub_output_append_fits:
  {def_eqs(spec(), "check_sub_output_append_fits") == d_check_sub_output_append_fits() : List<&2, Eq>}
def def_eqs_check_sub_output_append_fits():
  {==}

law mean_check_sub_output_append_fits:
  for +a0: Nat
  for +a1: Nat
  for +a2: Nat
  {run(d_check_sub_output_append_fits(), "check_sub_output_append_fits", [Ok{Num{}, a2}, Ok{Num{}, a1}, Ok{Num{}, a0}]) == Ok{Boo{}, fits_check_sub_output_append_fits(a0, a1, a2)} : Val}
def mean_check_sub_output_append_fits(a0, a1, a2):
  match a0 a1 a2:
    case +cur_len +add_len +max_len:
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
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ErrClass", [Member{"ErrAborted", [], [], "ErrAborted"}, Member{"ErrAuth", [], [], "ErrAuth"}, Member{"ErrRateLimit", [], [], "ErrRateLimit"}, Member{"ErrOther", [], [], "ErrOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "NoticeAction", [Member{"NoticeIgnore", [], [], "NoticeIgnore"}, Member{"NoticeHold", [], [], "NoticeHold"}, Member{"NoticeFlush", [], [], "NoticeFlush"}, Member{"NoticeTrigger429", [], [], "NoticeTrigger429"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "McpMethod", [Member{"McpInit", [], [], "McpInit"}, Member{"McpPingOrDiscover", [], [], "McpPingOrDiscover"}, Member{"McpToolsList", [], [], "McpToolsList"}, Member{"McpToolsCall", [], [], "McpToolsCall"}, Member{"McpUnknown", [], [], "McpUnknown"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "HttpRoute", [Member{"Route404", [], [], "Route404"}, Member{"Route401", [], [], "Route401"}, Member{"Route405", [], [], "Route405"}, Member{"Route204", [], [], "Route204"}, Member{"Route413", [], [], "Route413"}, Member{"RouteSilentDrop", [], [], "RouteSilentDrop"}, Member{"Route400Parse", [], [], "Route400Parse"}, Member{"Route400Invalid", [], [], "Route400Invalid"}, Member{"Route202Notify", [], [], "Route202Notify"}, Member{"RouteRpcResult", [], [], "RouteRpcResult"}, Member{"RouteRpcToolsCall", [], [], "RouteRpcToolsCall"}, Member{"RouteRpcMethodNotFound", [], [], "RouteRpcMethodNotFound"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "BodyReadStatus", [Member{"BodyNotRead", [], [], "BodyNotRead"}, Member{"BodyOk", [], [], "BodyOk"}, Member{"BodyTooLarge", [], [], "BodyTooLarge"}, Member{"BodyAborted", [], [], "BodyAborted"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "HttpMethod", [Member{"HttpGet", [], [], "HttpGet"}, Member{"HttpPost", [], [], "HttpPost"}, Member{"HttpDelete", [], [], "HttpDelete"}, Member{"HttpOther", [], [], "HttpOther"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "RpcFrameKind", [Member{"FrameIgnore", [], [], "FrameIgnore"}, Member{"FrameMatchResponse", [], [], "FrameMatchResponse"}, Member{"FrameServerRequest", [], [], "FrameServerRequest"}, Member{"FrameNotification", [], [], "FrameNotification"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "ClientTransportState", [Member{"ConnOpen", [], [], "ConnOpen"}, Member{"ConnClosed", [], [], "ConnClosed"}], False{}},
    KType{["#[derive(Clone, Copy)]"], Enum{}, "SubAppendVerdict", [Member{"SubAccept", [], [], "SubAccept"}, Member{"SubOverflowCancel", [], [], "SubOverflowCancel"}], False{}},
    KFn{True{}, [], "classify_error", [Member{"is_aborted", [], ["bool"], ""}, Member{"is_auth", [], ["bool"], ""}, Member{"is_rate_limit", [], ["bool"], ""}], "ErrClass", None{}, "classify_error", ["    match is_aborted {", "        true => ErrClass::ErrAborted,", "        false => match is_auth {", "                true => ErrClass::ErrAuth,", "                false => match is_rate_limit {", "                        true => ErrClass::ErrRateLimit,", "                        false => ErrClass::ErrOther,", "                    },", "            },", "    }"]},
    KFn{True{}, [], "keep_conversation_on_error", [Member{"cls", [], ["ErrClass"], ""}], "bool", None{}, "keep_conversation_on_error", ["    match cls {", "        ErrClass::ErrAborted => true,", "        ErrClass::ErrRateLimit => true,", "        ErrClass::ErrAuth => false,", "        ErrClass::ErrOther => false,", "    }"]},
    KFn{True{}, [], "notice_step_eval", [Member{"has_held", [], ["bool"], ""}, Member{"is_retry_prefix", [], ["bool"], ""}, Member{"is_quota_hit", [], ["bool"], ""}, Member{"fits_len", [], ["bool"], ""}], "NoticeAction", None{}, "notice_step_eval", ["    match has_held {", "        true => match is_retry_prefix {", "                true => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => match fits_len {", "                                true => NoticeAction::NoticeHold,", "                                false => NoticeAction::NoticeFlush,", "                            },", "                    },", "                false => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => NoticeAction::NoticeFlush,", "                    },", "            },", "        false => match is_retry_prefix {", "                true => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => match fits_len {", "                                true => NoticeAction::NoticeHold,", "                                false => NoticeAction::NoticeFlush,", "                            },", "                    },", "                false => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => NoticeAction::NoticeIgnore,", "                    },", "            },", "    }"]},
    KFn{True{}, [], "step_notice", [Member{"has_held", [], ["bool"], ""}, Member{"is_retry_prefix", [], ["bool"], ""}, Member{"is_quota_hit", [], ["bool"], ""}, Member{"next_len", [], ["u64"], ""}, Member{"max_len", [], ["u64"], ""}], "NoticeAction", None{}, "step_notice", ["    notice_step_eval(has_held, is_retry_prefix, is_quota_hit, next_len <= max_len)"]},
    KFn{True{}, [], "route_bridge_rpc", [Member{"mcp_method", [], ["McpMethod"], ""}, Member{"tool_name_ok", [], ["bool"], ""}], "HttpRoute", None{}, "route_bridge_rpc", ["    match mcp_method {", "        McpMethod::McpInit => HttpRoute::RouteRpcResult,", "        McpMethod::McpPingOrDiscover => HttpRoute::RouteRpcResult,", "        McpMethod::McpToolsList => HttpRoute::RouteRpcResult,", "        McpMethod::McpToolsCall => match tool_name_ok {", "                true => HttpRoute::RouteRpcToolsCall,", "                false => HttpRoute::Route400Invalid,", "            },", "        McpMethod::McpUnknown => HttpRoute::RouteRpcMethodNotFound,", "    }"]},
    KFn{True{}, [], "route_bridge_body_ok", [Member{"auth_ok_post", [], ["bool"], ""}, Member{"json_ok", [], ["bool"], ""}, Member{"rpc_valid", [], ["bool"], ""}, Member{"has_id", [], ["bool"], ""}, Member{"mcp_method", [], ["McpMethod"], ""}, Member{"tool_name_ok", [], ["bool"], ""}], "HttpRoute", None{}, "route_bridge_body_ok", ["    match auth_ok_post {", "        false => HttpRoute::Route401,", "        true => match json_ok {", "                false => HttpRoute::Route400Parse,", "                true => match rpc_valid {", "                        false => HttpRoute::Route400Invalid,", "                        true => match has_id {", "                                false => HttpRoute::Route202Notify,", "                                true => route_bridge_rpc(mcp_method, tool_name_ok),", "                            },", "                    },", "            },", "    }"]},
    KFn{True{}, [], "route_bridge_post", [Member{"body_status", [], ["BodyReadStatus"], ""}, Member{"auth_ok_post", [], ["bool"], ""}, Member{"json_ok", [], ["bool"], ""}, Member{"rpc_valid", [], ["bool"], ""}, Member{"has_id", [], ["bool"], ""}, Member{"mcp_method", [], ["McpMethod"], ""}, Member{"tool_name_ok", [], ["bool"], ""}], "HttpRoute", None{}, "route_bridge_post", ["    match body_status {", "        BodyReadStatus::BodyNotRead => HttpRoute::Route400Invalid,", "        BodyReadStatus::BodyAborted => HttpRoute::RouteSilentDrop,", "        BodyReadStatus::BodyTooLarge => HttpRoute::Route413,", "        BodyReadStatus::BodyOk => route_bridge_body_ok(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok),", "    }"]}
  ]

def kernel_text_0() -> {show_kernel(kernel_0()) == ["use core::marker::Model;", "", "#[derive(Clone, Copy)]", "pub enum ErrClass {", "    ErrAborted,", "    ErrAuth,", "    ErrRateLimit,", "    ErrOther,", "}", "", "impl Model for ErrClass {", "    ghost Value = { specs.ErrClass };", "    ghost ErrAborted = { specs.ErrAborted };", "    ghost ErrAuth = { specs.ErrAuth };", "    ghost ErrRateLimit = { specs.ErrRateLimit };", "    ghost ErrOther = { specs.ErrOther };", "}", "", "#[derive(Clone, Copy)]", "pub enum NoticeAction {", "    NoticeIgnore,", "    NoticeHold,", "    NoticeFlush,", "    NoticeTrigger429,", "}", "", "impl Model for NoticeAction {", "    ghost Value = { specs.NoticeAction };", "    ghost NoticeIgnore = { specs.NoticeIgnore };", "    ghost NoticeHold = { specs.NoticeHold };", "    ghost NoticeFlush = { specs.NoticeFlush };", "    ghost NoticeTrigger429 = { specs.NoticeTrigger429 };", "}", "", "#[derive(Clone, Copy)]", "pub enum McpMethod {", "    McpInit,", "    McpPingOrDiscover,", "    McpToolsList,", "    McpToolsCall,", "    McpUnknown,", "}", "", "impl Model for McpMethod {", "    ghost Value = { specs.McpMethod };", "    ghost McpInit = { specs.McpInit };", "    ghost McpPingOrDiscover = { specs.McpPingOrDiscover };", "    ghost McpToolsList = { specs.McpToolsList };", "    ghost McpToolsCall = { specs.McpToolsCall };", "    ghost McpUnknown = { specs.McpUnknown };", "}", "", "#[derive(Clone, Copy)]", "pub enum HttpRoute {", "    Route404,", "    Route401,", "    Route405,", "    Route204,", "    Route413,", "    RouteSilentDrop,", "    Route400Parse,", "    Route400Invalid,", "    Route202Notify,", "    RouteRpcResult,", "    RouteRpcToolsCall,", "    RouteRpcMethodNotFound,", "}", "", "impl Model for HttpRoute {", "    ghost Value = { specs.HttpRoute };", "    ghost Route404 = { specs.Route404 };", "    ghost Route401 = { specs.Route401 };", "    ghost Route405 = { specs.Route405 };", "    ghost Route204 = { specs.Route204 };", "    ghost Route413 = { specs.Route413 };", "    ghost RouteSilentDrop = { specs.RouteSilentDrop };", "    ghost Route400Parse = { specs.Route400Parse };", "    ghost Route400Invalid = { specs.Route400Invalid };", "    ghost Route202Notify = { specs.Route202Notify };", "    ghost RouteRpcResult = { specs.RouteRpcResult };", "    ghost RouteRpcToolsCall = { specs.RouteRpcToolsCall };", "    ghost RouteRpcMethodNotFound = { specs.RouteRpcMethodNotFound };", "}", "", "#[derive(Clone, Copy)]", "pub enum BodyReadStatus {", "    BodyNotRead,", "    BodyOk,", "    BodyTooLarge,", "    BodyAborted,", "}", "", "impl Model for BodyReadStatus {", "    ghost Value = { specs.BodyReadStatus };", "    ghost BodyNotRead = { specs.BodyNotRead };", "    ghost BodyOk = { specs.BodyOk };", "    ghost BodyTooLarge = { specs.BodyTooLarge };", "    ghost BodyAborted = { specs.BodyAborted };", "}", "", "#[derive(Clone, Copy)]", "pub enum HttpMethod {", "    HttpGet,", "    HttpPost,", "    HttpDelete,", "    HttpOther,", "}", "", "impl Model for HttpMethod {", "    ghost Value = { specs.HttpMethod };", "    ghost HttpGet = { specs.HttpGet };", "    ghost HttpPost = { specs.HttpPost };", "    ghost HttpDelete = { specs.HttpDelete };", "    ghost HttpOther = { specs.HttpOther };", "}", "", "#[derive(Clone, Copy)]", "pub enum RpcFrameKind {", "    FrameIgnore,", "    FrameMatchResponse,", "    FrameServerRequest,", "    FrameNotification,", "}", "", "impl Model for RpcFrameKind {", "    ghost Value = { specs.RpcFrameKind };", "    ghost FrameIgnore = { specs.FrameIgnore };", "    ghost FrameMatchResponse = { specs.FrameMatchResponse };", "    ghost FrameServerRequest = { specs.FrameServerRequest };", "    ghost FrameNotification = { specs.FrameNotification };", "}", "", "#[derive(Clone, Copy)]", "pub enum ClientTransportState {", "    ConnOpen,", "    ConnClosed,", "}", "", "impl Model for ClientTransportState {", "    ghost Value = { specs.ClientTransportState };", "    ghost ConnOpen = { specs.ConnOpen };", "    ghost ConnClosed = { specs.ConnClosed };", "}", "", "#[derive(Clone, Copy)]", "pub enum SubAppendVerdict {", "    SubAccept,", "    SubOverflowCancel,", "}", "", "impl Model for SubAppendVerdict {", "    ghost Value = { specs.SubAppendVerdict };", "    ghost SubAccept = { specs.SubAccept };", "    ghost SubOverflowCancel = { specs.SubOverflowCancel };", "}", "", "#[total]", "pub fn classify_error(is_aborted: bool, is_auth: bool, is_rate_limit: bool) -> ErrClass", "    ensures def_eq { result ≡ specs.classify_error (is_aborted) (is_auth) (is_rate_limit) }", "{", "    match is_aborted {", "        true => ErrClass::ErrAborted,", "        false => match is_auth {", "                true => ErrClass::ErrAuth,", "                false => match is_rate_limit {", "                        true => ErrClass::ErrRateLimit,", "                        false => ErrClass::ErrOther,", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn keep_conversation_on_error(cls: ErrClass) -> bool", "    ensures def_eq { result ≡ specs.keep_conversation_on_error (cls) }", "{", "    match cls {", "        ErrClass::ErrAborted => true,", "        ErrClass::ErrRateLimit => true,", "        ErrClass::ErrAuth => false,", "        ErrClass::ErrOther => false,", "    }", "}", "", "#[total]", "pub fn notice_step_eval(has_held: bool, is_retry_prefix: bool, is_quota_hit: bool, fits_len: bool) -> NoticeAction", "    ensures def_eq { result ≡ specs.notice_step_eval (has_held) (is_retry_prefix) (is_quota_hit) (fits_len) }", "{", "    match has_held {", "        true => match is_retry_prefix {", "                true => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => match fits_len {", "                                true => NoticeAction::NoticeHold,", "                                false => NoticeAction::NoticeFlush,", "                            },", "                    },", "                false => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => NoticeAction::NoticeFlush,", "                    },", "            },", "        false => match is_retry_prefix {", "                true => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => match fits_len {", "                                true => NoticeAction::NoticeHold,", "                                false => NoticeAction::NoticeFlush,", "                            },", "                    },", "                false => match is_quota_hit {", "                        true => NoticeAction::NoticeTrigger429,", "                        false => NoticeAction::NoticeIgnore,", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn step_notice(has_held: bool, is_retry_prefix: bool, is_quota_hit: bool, next_len: u64, max_len: u64) -> NoticeAction", "    ensures def_eq { result ≡ specs.step_notice (has_held) (is_retry_prefix) (is_quota_hit) (next_len) (max_len) }", "{", "    notice_step_eval(has_held, is_retry_prefix, is_quota_hit, next_len <= max_len)", "}", "", "#[total]", "pub fn route_bridge_rpc(mcp_method: McpMethod, tool_name_ok: bool) -> HttpRoute", "    ensures def_eq { result ≡ specs.route_bridge_rpc (mcp_method) (tool_name_ok) }", "{", "    match mcp_method {", "        McpMethod::McpInit => HttpRoute::RouteRpcResult,", "        McpMethod::McpPingOrDiscover => HttpRoute::RouteRpcResult,", "        McpMethod::McpToolsList => HttpRoute::RouteRpcResult,", "        McpMethod::McpToolsCall => match tool_name_ok {", "                true => HttpRoute::RouteRpcToolsCall,", "                false => HttpRoute::Route400Invalid,", "            },", "        McpMethod::McpUnknown => HttpRoute::RouteRpcMethodNotFound,", "    }", "}", "", "#[total]", "pub fn route_bridge_body_ok(auth_ok_post: bool, json_ok: bool, rpc_valid: bool, has_id: bool, mcp_method: McpMethod, tool_name_ok: bool) -> HttpRoute", "    ensures def_eq { result ≡ specs.route_bridge_body_ok (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok) }", "{", "    match auth_ok_post {", "        false => HttpRoute::Route401,", "        true => match json_ok {", "                false => HttpRoute::Route400Parse,", "                true => match rpc_valid {", "                        false => HttpRoute::Route400Invalid,", "                        true => match has_id {", "                                false => HttpRoute::Route202Notify,", "                                true => route_bridge_rpc(mcp_method, tool_name_ok),", "                            },", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn route_bridge_post(body_status: BodyReadStatus, auth_ok_post: bool, json_ok: bool, rpc_valid: bool, has_id: bool, mcp_method: McpMethod, tool_name_ok: bool) -> HttpRoute", "    ensures def_eq { result ≡ specs.route_bridge_post (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok) }", "{", "    match body_status {", "        BodyReadStatus::BodyNotRead => HttpRoute::Route400Invalid,", "        BodyReadStatus::BodyAborted => HttpRoute::RouteSilentDrop,", "        BodyReadStatus::BodyTooLarge => HttpRoute::Route413,", "        BodyReadStatus::BodyOk => route_bridge_body_ok(auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok),", "    }", "}", ""] : List<&2, String>}:
  {==}

def kernel_1() -> List<&2, KItem>:
  [
    KFn{True{}, [], "route_bridge_http", [Member{"path_ok", [], ["bool"], ""}, Member{"auth_ok_pre", [], ["bool"], ""}, Member{"method", [], ["HttpMethod"], ""}, Member{"body_status", [], ["BodyReadStatus"], ""}, Member{"auth_ok_post", [], ["bool"], ""}, Member{"json_ok", [], ["bool"], ""}, Member{"rpc_valid", [], ["bool"], ""}, Member{"has_id", [], ["bool"], ""}, Member{"mcp_method", [], ["McpMethod"], ""}, Member{"tool_name_ok", [], ["bool"], ""}], "HttpRoute", None{}, "route_bridge_http", ["    match path_ok {", "        false => HttpRoute::Route404,", "        true => match auth_ok_pre {", "                false => HttpRoute::Route401,", "                true => match method {", "                        HttpMethod::HttpGet => HttpRoute::Route405,", "                        HttpMethod::HttpDelete => HttpRoute::Route204,", "                        HttpMethod::HttpOther => HttpRoute::Route405,", "                        HttpMethod::HttpPost => route_bridge_post(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok),", "                    },", "            },", "    }"]},
    KFn{True{}, [], "classify_jsonrpc_frame", [Member{"is_object", [], ["bool"], ""}, Member{"has_method", [], ["bool"], ""}, Member{"has_id", [], ["bool"], ""}, Member{"id_is_safe_int", [], ["bool"], ""}, Member{"id_matches_pending", [], ["bool"], ""}], "RpcFrameKind", None{}, "classify_jsonrpc_frame", ["    match is_object {", "        false => RpcFrameKind::FrameIgnore,", "        true => match has_method {", "                true => match has_id {", "                        true => RpcFrameKind::FrameServerRequest,", "                        false => RpcFrameKind::FrameNotification,", "                    },", "                false => match has_id {", "                        true => match id_is_safe_int {", "                                true => match id_matches_pending {", "                                        true => RpcFrameKind::FrameMatchResponse,", "                                        b2r_local0 => RpcFrameKind::FrameIgnore,", "                                    },", "                                b2r_local1 => RpcFrameKind::FrameIgnore,", "                            },", "                        b2r_local2 => RpcFrameKind::FrameIgnore,", "                    },", "            },", "    }"]},
    KFn{True{}, [], "on_stdin_error", [Member{"state", [], ["ClientTransportState"], ""}], "ClientTransportState", None{}, "on_stdin_error", ["    ClientTransportState::ConnClosed"]},
    KFn{True{}, [], "sub_verdict_of", [Member{"fits", [], ["bool"], ""}], "SubAppendVerdict", None{}, "sub_verdict_of", ["    match fits {", "        true => SubAppendVerdict::SubAccept,", "        false => SubAppendVerdict::SubOverflowCancel,", "    }"]},
    KFn{True{}, [], "check_sub_output_append", [Member{"cur_len", [], ["u64"], ""}, Member{"add_len", [], ["u64"], ""}, Member{"max_len", [], ["u64"], ""}], "SubAppendVerdict", Some{"check_sub_output_append_fits"}, "check_sub_output_append", ["    sub_verdict_of((cur_len + add_len) <= max_len)"]}
  ]

def kernel_text_1() -> {show_kernel(kernel_1()) == ["#[total]", "pub fn route_bridge_http(path_ok: bool, auth_ok_pre: bool, method: HttpMethod, body_status: BodyReadStatus, auth_ok_post: bool, json_ok: bool, rpc_valid: bool, has_id: bool, mcp_method: McpMethod, tool_name_ok: bool) -> HttpRoute", "    ensures def_eq { result ≡ specs.route_bridge_http (path_ok) (auth_ok_pre) (method) (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok) }", "{", "    match path_ok {", "        false => HttpRoute::Route404,", "        true => match auth_ok_pre {", "                false => HttpRoute::Route401,", "                true => match method {", "                        HttpMethod::HttpGet => HttpRoute::Route405,", "                        HttpMethod::HttpDelete => HttpRoute::Route204,", "                        HttpMethod::HttpOther => HttpRoute::Route405,", "                        HttpMethod::HttpPost => route_bridge_post(body_status, auth_ok_post, json_ok, rpc_valid, has_id, mcp_method, tool_name_ok),", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn classify_jsonrpc_frame(is_object: bool, has_method: bool, has_id: bool, id_is_safe_int: bool, id_matches_pending: bool) -> RpcFrameKind", "    ensures def_eq { result ≡ specs.classify_jsonrpc_frame (is_object) (has_method) (has_id) (id_is_safe_int) (id_matches_pending) }", "{", "    match is_object {", "        false => RpcFrameKind::FrameIgnore,", "        true => match has_method {", "                true => match has_id {", "                        true => RpcFrameKind::FrameServerRequest,", "                        false => RpcFrameKind::FrameNotification,", "                    },", "                false => match has_id {", "                        true => match id_is_safe_int {", "                                true => match id_matches_pending {", "                                        true => RpcFrameKind::FrameMatchResponse,", "                                        b2r_local0 => RpcFrameKind::FrameIgnore,", "                                    },", "                                b2r_local1 => RpcFrameKind::FrameIgnore,", "                            },", "                        b2r_local2 => RpcFrameKind::FrameIgnore,", "                    },", "            },", "    }", "}", "", "#[total]", "pub fn on_stdin_error(state: ClientTransportState) -> ClientTransportState", "    ensures def_eq { result ≡ specs.on_stdin_error (state) }", "{", "    ClientTransportState::ConnClosed", "}", "", "#[total]", "pub fn sub_verdict_of(fits: bool) -> SubAppendVerdict", "    ensures def_eq { result ≡ specs.sub_verdict_of (fits) }", "{", "    match fits {", "        true => SubAppendVerdict::SubAccept,", "        false => SubAppendVerdict::SubOverflowCancel,", "    }", "}", "", "#[total]", "pub fn check_sub_output_append(cur_len: u64, add_len: u64, max_len: u64) -> SubAppendVerdict", "    requires fits { specs.check_sub_output_append_fits (cur_len) (add_len) (max_len) ≡ true }", "    ensures def_eq { result ≡ specs.check_sub_output_append (cur_len) (add_len) (max_len) }", "{", "    sub_verdict_of((cur_len + add_len) <= max_len)", "}", ""] : List<&2, String>}:
  {==}

def kernel() -> List<&2, KItem>:
  List.append(&2, KItem, kernel_0(), kernel_1())

def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:
  {==}

def kernel_functions() -> {functions(kernel()) == ["classify_error", "keep_conversation_on_error", "notice_step_eval", "step_notice", "route_bridge_rpc", "route_bridge_body_ok", "route_bridge_post", "route_bridge_http", "classify_jsonrpc_frame", "on_stdin_error", "sub_verdict_of", "check_sub_output_append"] : List<&2, String>}:
  {==}

def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:
  {==}

def file_rules_out() -> {rules_out(spec(), functions(kernel())) == [] : List<&2, String>}:
  {==}
