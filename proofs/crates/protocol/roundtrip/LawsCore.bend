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
    SData{DataDecl{"ErrClass", [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}]}},
    SOther{""},
    SData{DataDecl{"NoticeAction", [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}]}},
    SOther{""},
    SData{DataDecl{"McpMethod", [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}]}},
    SOther{""},
    SData{DataDecl{"HttpRoute", [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}]}},
    SOther{""},
    SData{DataDecl{"BodyReadStatus", [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}]}},
    SOther{""},
    SData{DataDecl{"HttpMethod", [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}]}},
    SOther{""},
    SData{DataDecl{"RpcFrameKind", [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}]}},
    SOther{""},
    SData{DataDecl{"ClientTransportState", [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}]}},
    SOther{""},
    SData{DataDecl{"SubAppendVerdict", [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}]}},
    SOther{""},
    SOther{"unfoldable pub classify_error : Bool → Bool → Bool → ErrClass"},
    SOther{"classify_error is_aborted is_auth is_rate_limit = (elim (is_aborted) [ true ↦ ErrAborted | false ↦ (elim (is_auth) [ true ↦ ErrAuth | false ↦ (elim (is_rate_limit) [ true ↦ ErrRateLimit | false ↦ ErrOther ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub keep_conversation_on_error : ErrClass → Bool"},
    SOther{"keep_conversation_on_error cls = (elim (cls) [ ErrAborted ↦ true | ErrRateLimit ↦ true | ErrAuth ↦ false | ErrOther ↦ false ])"},
    SOther{""},
    SOther{"unfoldable pub notice_step_eval : Bool → Bool → Bool → Bool → NoticeAction"},
    SOther{"notice_step_eval has_held is_retry_prefix is_quota_hit fits_len = (elim (has_held) [ true ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeIgnore ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub step_notice : Bool → Bool → Bool → ℕ → ℕ → NoticeAction"},
    SOther{"step_notice has_held is_retry_prefix is_quota_hit next_len max_len = (notice_step_eval (has_held) (is_retry_prefix) (is_quota_hit) ((leb (next_len) (max_len))))"},
    SOther{""},
    SOther{"unfoldable pub route_bridge_rpc : McpMethod → Bool → HttpRoute"},
    SOther{"route_bridge_rpc mcp_method tool_name_ok = (elim (mcp_method) [ McpInit ↦ RouteRpcResult | McpPingOrDiscover ↦ RouteRpcResult | McpToolsList ↦ RouteRpcResult | McpToolsCall ↦ (elim (tool_name_ok) [ true ↦ RouteRpcToolsCall | false ↦ Route400Invalid ]) | McpUnknown ↦ RouteRpcMethodNotFound ])"},
    SOther{""},
    SOther{"unfoldable pub route_bridge_body_ok : Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute"},
    SOther{"route_bridge_body_ok auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (auth_ok_post) [ false ↦ Route401 | true ↦ (elim (json_ok) [ false ↦ Route400Parse | true ↦ (elim (rpc_valid) [ false ↦ Route400Invalid | true ↦ (elim (has_id) [ false ↦ Route202Notify | true ↦ (route_bridge_rpc (mcp_method) (tool_name_ok)) ]) ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub route_bridge_post : BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute"},
    SOther{"route_bridge_post body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (body_status) [ BodyNotRead ↦ Route400Invalid | BodyAborted ↦ RouteSilentDrop | BodyTooLarge ↦ Route413 | BodyOk ↦ (route_bridge_body_ok (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ])"},
    SOther{""},
    SOther{"unfoldable pub route_bridge_http : Bool → Bool → HttpMethod → BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute"},
    SOther{"route_bridge_http path_ok auth_ok_pre method body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (path_ok) [ false ↦ Route404 | true ↦ (elim (auth_ok_pre) [ false ↦ Route401 | true ↦ (elim (method) [ HttpGet ↦ Route405 | HttpDelete ↦ Route204 | HttpOther ↦ Route405 | HttpPost ↦ (route_bridge_post (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub classify_jsonrpc_frame : Bool → Bool → Bool → Bool → Bool → RpcFrameKind"},
    SOther{"classify_jsonrpc_frame is_object has_method has_id id_is_safe_int id_matches_pending = (elim (is_object) [ false ↦ FrameIgnore | true ↦ (elim (has_method) [ true ↦ (elim (has_id) [ true ↦ FrameServerRequest | false ↦ FrameNotification ]) | false ↦ (elim (has_id) [ true ↦ (elim (id_is_safe_int) [ true ↦ (elim (id_matches_pending) [ true ↦ FrameMatchResponse | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) ]) ])"},
    SOther{""},
    SOther{"unfoldable pub on_stdin_error : ClientTransportState → ClientTransportState"},
    SOther{"on_stdin_error state = ConnClosed"},
    SOther{""},
    SOther{"unfoldable pub sub_verdict_of : Bool → SubAppendVerdict"},
    SOther{"sub_verdict_of fits = (elim (fits) [ true ↦ SubAccept | false ↦ SubOverflowCancel ])"},
    SOther{""},
    SOther{"unfoldable pub check_sub_output_append : ℕ → ℕ → ℕ → SubAppendVerdict"},
    SOther{"check_sub_output_append cur_len add_len max_len = (sub_verdict_of ((leb (((cur_len) + (add_len))) (max_len))))"},
    SOther{""},
    SOther{"abbrev pub check_sub_output_append_fits : ℕ → ℕ → ℕ → Bool"},
    SOther{"check_sub_output_append_fits cur_len add_len max_len = (ltb (((cur_len) + (add_len))) (18446744073709551616))"}
  ]

def spec_parts_text_0() -> {show_spec_parts(spec_parts_0()) == ["from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌", "from Rattle.core.specs.Traits.Cmp use text_eq", "", "abbrev pub str_eq : List ℕ → List ℕ → Bool", "str_eq a b = text_eq a b", "", "abbrev pub str_is_empty : List ℕ → Bool", "str_is_empty [] = true", "str_is_empty (_ ∷ _) = false", "", "pub data ErrClass : Type 0 where", "  ErrAborted : ErrClass", "  ErrAuth : ErrClass", "  ErrRateLimit : ErrClass", "  ErrOther : ErrClass", "", "pub data NoticeAction : Type 0 where", "  NoticeIgnore : NoticeAction", "  NoticeHold : NoticeAction", "  NoticeFlush : NoticeAction", "  NoticeTrigger429 : NoticeAction", "", "pub data McpMethod : Type 0 where", "  McpInit : McpMethod", "  McpPingOrDiscover : McpMethod", "  McpToolsList : McpMethod", "  McpToolsCall : McpMethod", "  McpUnknown : McpMethod", "", "pub data HttpRoute : Type 0 where", "  Route404 : HttpRoute", "  Route401 : HttpRoute", "  Route405 : HttpRoute", "  Route204 : HttpRoute", "  Route413 : HttpRoute", "  RouteSilentDrop : HttpRoute", "  Route400Parse : HttpRoute", "  Route400Invalid : HttpRoute", "  Route202Notify : HttpRoute", "  RouteRpcResult : HttpRoute", "  RouteRpcToolsCall : HttpRoute", "  RouteRpcMethodNotFound : HttpRoute", "", "pub data BodyReadStatus : Type 0 where", "  BodyNotRead : BodyReadStatus", "  BodyOk : BodyReadStatus", "  BodyTooLarge : BodyReadStatus", "  BodyAborted : BodyReadStatus", "", "pub data HttpMethod : Type 0 where", "  HttpGet : HttpMethod", "  HttpPost : HttpMethod", "  HttpDelete : HttpMethod", "  HttpOther : HttpMethod", "", "pub data RpcFrameKind : Type 0 where", "  FrameIgnore : RpcFrameKind", "  FrameMatchResponse : RpcFrameKind", "  FrameServerRequest : RpcFrameKind", "  FrameNotification : RpcFrameKind", "", "pub data ClientTransportState : Type 0 where", "  ConnOpen : ClientTransportState", "  ConnClosed : ClientTransportState", "", "pub data SubAppendVerdict : Type 0 where", "  SubAccept : SubAppendVerdict", "  SubOverflowCancel : SubAppendVerdict", "", "unfoldable pub classify_error : Bool → Bool → Bool → ErrClass", "classify_error is_aborted is_auth is_rate_limit = (elim (is_aborted) [ true ↦ ErrAborted | false ↦ (elim (is_auth) [ true ↦ ErrAuth | false ↦ (elim (is_rate_limit) [ true ↦ ErrRateLimit | false ↦ ErrOther ]) ]) ])", "", "unfoldable pub keep_conversation_on_error : ErrClass → Bool", "keep_conversation_on_error cls = (elim (cls) [ ErrAborted ↦ true | ErrRateLimit ↦ true | ErrAuth ↦ false | ErrOther ↦ false ])", "", "unfoldable pub notice_step_eval : Bool → Bool → Bool → Bool → NoticeAction", "notice_step_eval has_held is_retry_prefix is_quota_hit fits_len = (elim (has_held) [ true ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_retry_prefix) [ true ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ (elim (fits_len) [ true ↦ NoticeHold | false ↦ NoticeFlush ]) ]) | false ↦ (elim (is_quota_hit) [ true ↦ NoticeTrigger429 | false ↦ NoticeIgnore ]) ]) ])", "", "unfoldable pub step_notice : Bool → Bool → Bool → ℕ → ℕ → NoticeAction", "step_notice has_held is_retry_prefix is_quota_hit next_len max_len = (notice_step_eval (has_held) (is_retry_prefix) (is_quota_hit) ((leb (next_len) (max_len))))", "", "unfoldable pub route_bridge_rpc : McpMethod → Bool → HttpRoute", "route_bridge_rpc mcp_method tool_name_ok = (elim (mcp_method) [ McpInit ↦ RouteRpcResult | McpPingOrDiscover ↦ RouteRpcResult | McpToolsList ↦ RouteRpcResult | McpToolsCall ↦ (elim (tool_name_ok) [ true ↦ RouteRpcToolsCall | false ↦ Route400Invalid ]) | McpUnknown ↦ RouteRpcMethodNotFound ])", "", "unfoldable pub route_bridge_body_ok : Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute", "route_bridge_body_ok auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (auth_ok_post) [ false ↦ Route401 | true ↦ (elim (json_ok) [ false ↦ Route400Parse | true ↦ (elim (rpc_valid) [ false ↦ Route400Invalid | true ↦ (elim (has_id) [ false ↦ Route202Notify | true ↦ (route_bridge_rpc (mcp_method) (tool_name_ok)) ]) ]) ]) ])", "", "unfoldable pub route_bridge_post : BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute", "route_bridge_post body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (body_status) [ BodyNotRead ↦ Route400Invalid | BodyAborted ↦ RouteSilentDrop | BodyTooLarge ↦ Route413 | BodyOk ↦ (route_bridge_body_ok (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ])", "", "unfoldable pub route_bridge_http : Bool → Bool → HttpMethod → BodyReadStatus → Bool → Bool → Bool → Bool → McpMethod → Bool → HttpRoute", "route_bridge_http path_ok auth_ok_pre method body_status auth_ok_post json_ok rpc_valid has_id mcp_method tool_name_ok = (elim (path_ok) [ false ↦ Route404 | true ↦ (elim (auth_ok_pre) [ false ↦ Route401 | true ↦ (elim (method) [ HttpGet ↦ Route405 | HttpDelete ↦ Route204 | HttpOther ↦ Route405 | HttpPost ↦ (route_bridge_post (body_status) (auth_ok_post) (json_ok) (rpc_valid) (has_id) (mcp_method) (tool_name_ok)) ]) ]) ])", "", "unfoldable pub classify_jsonrpc_frame : Bool → Bool → Bool → Bool → Bool → RpcFrameKind", "classify_jsonrpc_frame is_object has_method has_id id_is_safe_int id_matches_pending = (elim (is_object) [ false ↦ FrameIgnore | true ↦ (elim (has_method) [ true ↦ (elim (has_id) [ true ↦ FrameServerRequest | false ↦ FrameNotification ]) | false ↦ (elim (has_id) [ true ↦ (elim (id_is_safe_int) [ true ↦ (elim (id_matches_pending) [ true ↦ FrameMatchResponse | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) | false ↦ FrameIgnore ]) ]) ])", "", "unfoldable pub on_stdin_error : ClientTransportState → ClientTransportState", "on_stdin_error state = ConnClosed", "", "unfoldable pub sub_verdict_of : Bool → SubAppendVerdict", "sub_verdict_of fits = (elim (fits) [ true ↦ SubAccept | false ↦ SubOverflowCancel ])", "", "unfoldable pub check_sub_output_append : ℕ → ℕ → ℕ → SubAppendVerdict", "check_sub_output_append cur_len add_len max_len = (sub_verdict_of ((leb (((cur_len) + (add_len))) (max_len))))", "", "abbrev pub check_sub_output_append_fits : ℕ → ℕ → ℕ → Bool", "check_sub_output_append_fits cur_len add_len max_len = (ltb (((cur_len) + (add_len))) (18446744073709551616))"] : List<&2, String>}:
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
    Note{"// `a ≢ b` means a and b differ."},
    Note{""},
    Specs{"senpi_protocol", [["BodyOk", "BodyReadStatus", "BodyTooLarge", "ClientTransportState", "ConnClosed"], ["ErrAborted", "ErrAuth", "ErrOther", "ErrRateLimit", "FrameIgnore", "HttpMethod"], ["HttpPost", "McpMethod", "NoticeHold", "NoticeTrigger429", "Route401", "Route404"], ["Route413", "SubOverflowCancel", "check_sub_output_append", "classify_error"], ["classify_jsonrpc_frame", "keep_conversation_on_error", "on_stdin_error"], ["route_bridge_http", "step_notice"]]},
    Has{KLaw{[], "aborted_dominates_all_errors", None{}, ["", "        (is_auth is_rl : Bool) →", "        classify_error true is_auth is_rl ≡ ErrAborted", "    "]}},
    Has{KLaw{[], "auth_dominates_rate_limit_and_other", None{}, ["", "        (is_rl : Bool) →", "        classify_error false true is_rl ≡ ErrAuth", "    "]}},
    Has{KLaw{[], "rate_limit_when_no_abort_or_auth", None{}, ["", "        classify_error false false true ≡ ErrRateLimit", "    "]}},
    Has{KLaw{[], "other_when_no_flags", None{}, ["", "        classify_error false false false ≡ ErrOther", "    "]}},
    Has{KLaw{[], "auth_never_keeps_conversation", None{}, ["", "        keep_conversation_on_error ErrAuth ≡ false", "    "]}},
    Has{KLaw{[], "other_never_keeps_conversation", None{}, ["", "        keep_conversation_on_error ErrOther ≡ false", "    "]}},
    Has{KLaw{[], "quota_hit_always_triggers_429", None{}, ["", "        (has_held is_prefix : Bool) → (next_len max_len : ℕ) →", "        step_notice has_held is_prefix true next_len max_len ≡ NoticeTrigger429", "    "]}},
    Has{KLaw{[], "overlong_notice_never_held", None{}, ["", "        (has_held is_prefix : Bool) → (max_len excess : ℕ) →", "        step_notice has_held is_prefix false (max_len + (1 + excess)) max_len", "        ≢ NoticeHold", "    "]}},
    Has{KLaw{[], "wrong_path_always_404", None{}, ["", "        (auth_pre : Bool) → (m : HttpMethod) → (bs : BodyReadStatus) →", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            false", "            auth_pre", "            m", "            bs", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route404", "    "]}},
    Has{KLaw{[], "unauthed_pre_always_401", None{}, ["", "        (m : HttpMethod) → (bs : BodyReadStatus) →", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            true", "            false", "            m", "            bs", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route401", "    "]}},
    Has{KLaw{[], "unauthed_post_always_401", None{}, ["", "        (json_ok rpc_valid has_id : Bool) → (mm : McpMethod) → (tn_ok : Bool) →", "        route_bridge_http", "            true", "            true", "            HttpPost", "            BodyOk", "            false", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route401", "    "]}},
    Has{KLaw{[], "body_too_large_returns_413", None{}, ["", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            true", "            true", "            HttpPost", "            BodyTooLarge", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route413", "    "]}},
    Has{KLaw{[], "non_int_id_never_matches_response", None{}, ["", "        (is_obj has_id matches : Bool) →", "        classify_jsonrpc_frame is_obj false has_id false matches ≡ FrameIgnore", "    "]}},
    Has{KLaw{[], "unmatched_id_never_matches_response", None{}, ["", "        (is_obj has_id safe_int : Bool) →", "        classify_jsonrpc_frame is_obj false has_id safe_int false ≡ FrameIgnore", "    "]}},
    Has{KLaw{[], "stdin_error_always_closes", None{}, ["", "        (st : ClientTransportState) →", "        on_stdin_error st ≡ ConnClosed", "    "]}},
    Has{KLaw{[], "sub_append_never_exceeds_max", None{}, ["", "        (cur_len add_len max_len excess : ℕ) →", "        (cur_len + add_len) ≡ (max_len + (1 + excess)) →", "        check_sub_output_append cur_len add_len max_len ≡ SubOverflowCancel", "    "]}}
  ]

def laws_rt_text_0() -> {show_parts(laws_rt_0()) == ["// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.", "//", "// `(x : T) →` means for every x of type T. Any other `p →` means if p.", "// `a ≡ b` means a equals b.", "// `a ≢ b` means a and b differ.", "", "ghost {", "    from Rattle.senpi_protocol.specs use", "        BodyOk, BodyReadStatus, BodyTooLarge, ClientTransportState, ConnClosed,", "        ErrAborted, ErrAuth, ErrOther, ErrRateLimit, FrameIgnore, HttpMethod,", "        HttpPost, McpMethod, NoticeHold, NoticeTrigger429, Route401, Route404,", "        Route413, SubOverflowCancel, check_sub_output_append, classify_error,", "        classify_jsonrpc_frame, keep_conversation_on_error, on_stdin_error,", "        route_bridge_http, step_notice", "};", "", "#[total]", "pub fn aborted_dominates_all_errors()", "    ensures {", "        (is_auth is_rl : Bool) →", "        classify_error true is_auth is_rl ≡ ErrAborted", "    }", "{}", "", "#[total]", "pub fn auth_dominates_rate_limit_and_other()", "    ensures {", "        (is_rl : Bool) →", "        classify_error false true is_rl ≡ ErrAuth", "    }", "{}", "", "#[total]", "pub fn rate_limit_when_no_abort_or_auth()", "    ensures {", "        classify_error false false true ≡ ErrRateLimit", "    }", "{}", "", "#[total]", "pub fn other_when_no_flags()", "    ensures {", "        classify_error false false false ≡ ErrOther", "    }", "{}", "", "#[total]", "pub fn auth_never_keeps_conversation()", "    ensures {", "        keep_conversation_on_error ErrAuth ≡ false", "    }", "{}", "", "#[total]", "pub fn other_never_keeps_conversation()", "    ensures {", "        keep_conversation_on_error ErrOther ≡ false", "    }", "{}", "", "#[total]", "pub fn quota_hit_always_triggers_429()", "    ensures {", "        (has_held is_prefix : Bool) → (next_len max_len : ℕ) →", "        step_notice has_held is_prefix true next_len max_len ≡ NoticeTrigger429", "    }", "{}", "", "#[total]", "pub fn overlong_notice_never_held()", "    ensures {", "        (has_held is_prefix : Bool) → (max_len excess : ℕ) →", "        step_notice has_held is_prefix false (max_len + (1 + excess)) max_len", "        ≢ NoticeHold", "    }", "{}", "", "#[total]", "pub fn wrong_path_always_404()", "    ensures {", "        (auth_pre : Bool) → (m : HttpMethod) → (bs : BodyReadStatus) →", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            false", "            auth_pre", "            m", "            bs", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route404", "    }", "{}", "", "#[total]", "pub fn unauthed_pre_always_401()", "    ensures {", "        (m : HttpMethod) → (bs : BodyReadStatus) →", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            true", "            false", "            m", "            bs", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route401", "    }", "{}", "", "#[total]", "pub fn unauthed_post_always_401()", "    ensures {", "        (json_ok rpc_valid has_id : Bool) → (mm : McpMethod) → (tn_ok : Bool) →", "        route_bridge_http", "            true", "            true", "            HttpPost", "            BodyOk", "            false", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route401", "    }", "{}", "", "#[total]", "pub fn body_too_large_returns_413()", "    ensures {", "        (auth_post json_ok rpc_valid has_id : Bool) → (mm : McpMethod) →", "        (tn_ok : Bool) →", "        route_bridge_http", "            true", "            true", "            HttpPost", "            BodyTooLarge", "            auth_post", "            json_ok", "            rpc_valid", "            has_id", "            mm", "            tn_ok", "        ≡ Route413", "    }", "{}", "", "#[total]", "pub fn non_int_id_never_matches_response()", "    ensures {", "        (is_obj has_id matches : Bool) →", "        classify_jsonrpc_frame is_obj false has_id false matches ≡ FrameIgnore", "    }", "{}", "", "#[total]", "pub fn unmatched_id_never_matches_response()", "    ensures {", "        (is_obj has_id safe_int : Bool) →", "        classify_jsonrpc_frame is_obj false has_id safe_int false ≡ FrameIgnore", "    }", "{}", "", "#[total]", "pub fn stdin_error_always_closes()", "    ensures {", "        (st : ClientTransportState) →", "        on_stdin_error st ≡ ConnClosed", "    }", "{}", "", "#[total]", "pub fn sub_append_never_exceeds_max()", "    ensures {", "        (cur_len add_len max_len excess : ℕ) →", "        (cur_len + add_len) ≡ (max_len + (1 + excess)) →", "        check_sub_output_append cur_len add_len max_len ≡ SubOverflowCancel", "    }", "{}", ""] : List<&2, String>}:
  {==}

def laws_rt() -> List<&2, Part>:
  laws_rt_0()

def laws_rt_closed() -> {parts_ok(laws_rt(), "senpi_protocol") == True{} : Bool}:
  {==}

def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ["aborted_dominates_all_errors", "auth_dominates_rate_limit_and_other", "rate_limit_when_no_abort_or_auth", "other_when_no_flags", "auth_never_keeps_conversation", "other_never_keeps_conversation", "quota_hit_always_triggers_429", "overlong_notice_never_held", "wrong_path_always_404", "unauthed_pre_always_401", "unauthed_post_always_401", "body_too_large_returns_413", "non_int_id_never_matches_response", "unmatched_id_never_matches_response", "stdin_error_always_closes", "sub_append_never_exceeds_max"] : List<&2, String>}:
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
    -f_check_sub_output_append: Nat -> Nat -> Nat -> K.SubAppendVerdict,
    -f_classify_error: Bool -> Bool -> Bool -> K.ErrClass,
    -f_classify_jsonrpc_frame: Bool -> Bool -> Bool -> Bool -> Bool -> K.RpcFrameKind,
    -f_keep_conversation_on_error: K.ErrClass -> Bool,
    -f_on_stdin_error: K.ClientTransportState -> K.ClientTransportState
  }

type OpsG2 is Data:
  OpsG2{
    -f_route_bridge_http: Bool -> Bool -> K.HttpMethod -> K.BodyReadStatus -> Bool -> Bool -> Bool -> Bool -> K.McpMethod -> Bool -> K.HttpRoute,
    -f_step_notice: Bool -> Bool -> Bool -> Nat -> Nat -> K.NoticeAction
  }

type Ops is Data:
  Ops{g0: OpsG0, g1: OpsG1, g2: OpsG2}

def real_ops() -> Ops:
  Ops{
    OpsG0{v0 => v1 => Nat.is_le(v0, v1), v0 => v1 => Nat.is_lt(v0, v1), v0 => v1 => Nat.is_eq(v0, v1), v0 => v1 => Nat.min(v0, v1), v0 => v1 => Nat.max(v0, v1), v0 => Bool.not(v0), v0 => v1 => Nat.add(v0, v1), v0 => v1 => Nat.sub(v0, v1)},
    OpsG1{v0 => v1 => Nat.mul(v0, v1), v0 => v1 => Bool.and(v0, v1), v0 => v1 => Bool.or(v0, v1), v0 => v1 => v2 => K.check_sub_output_append(v0, v1, v2), v0 => v1 => v2 => K.classify_error(v0, v1, v2), v0 => v1 => v2 => v3 => v4 => K.classify_jsonrpc_frame(v0, v1, v2, v3, v4), v0 => K.keep_conversation_on_error(v0), v0 => K.on_stdin_error(v0)},
    OpsG2{v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => v9 => K.route_bridge_http(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9), v0 => v1 => v2 => v3 => v4 => K.step_notice(v0, v1, v2, v3, v4)}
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
  T_BodyReadStatus{}
  T_ClientTransportState{}
  T_ErrClass{}
  T_HttpMethod{}
  T_HttpRoute{}
  T_McpMethod{}
  T_NoticeAction{}
  T_RpcFrameKind{}
  T_SubAppendVerdict{}

def El(ops: Ops, t: Ty) -> Type:
  match t:
    case Bad{}: Unit
    case Num{}: Nat
    case Boo{}: Bool
    case T_BodyReadStatus{}: K.BodyReadStatus
    case T_ClientTransportState{}: K.ClientTransportState
    case T_ErrClass{}: K.ErrClass
    case T_HttpMethod{}: K.HttpMethod
    case T_HttpRoute{}: K.HttpRoute
    case T_McpMethod{}: K.McpMethod
    case T_NoticeAction{}: K.NoticeAction
    case T_RpcFrameKind{}: K.RpcFrameKind
    case T_SubAppendVerdict{}: K.SubAppendVerdict

def is_bad(t: Ty) -> Bool:
  match t:
    case Bad{}: True{}
    case _: False{}

def ty_name(t: Ty) -> String:
  match t:
    case Bad{}: ""
    case Num{}: "ℕ"
    case Boo{}: "Bool"
    case T_BodyReadStatus{}: "BodyReadStatus"
    case T_ClientTransportState{}: "ClientTransportState"
    case T_ErrClass{}: "ErrClass"
    case T_HttpMethod{}: "HttpMethod"
    case T_HttpRoute{}: "HttpRoute"
    case T_McpMethod{}: "McpMethod"
    case T_NoticeAction{}: "NoticeAction"
    case T_RpcFrameKind{}: "RpcFrameKind"
    case T_SubAppendVerdict{}: "SubAppendVerdict"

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
  Bool.pick(Ty, String.eq(s, "ool"), Boo{}, Bool.pick(Ty, String.eq(s, "odyReadStatus"), T_BodyReadStatus{}, Bad{}))

def rt_type_of_n_3(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ttpMethod"), T_HttpMethod{}, Bool.pick(Ty, String.eq(s, "ttpRoute"), T_HttpRoute{}, Bad{}))

def rt_type_of_go_1(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 77), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), rt_type_of_n_2(r), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "lientTransportState"), T_ClientTransportState{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_eq(c, 69), Bool.pick(Ty, String.eq(r, "rrClass"), T_ErrClass{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 72), rt_type_of_n_3(r), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_lt(c, 78), Bool.pick(Ty, U32.is_eq(c, 77), Bool.pick(Ty, String.eq(r, "cpMethod"), T_McpMethod{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 78), Bool.pick(Ty, String.eq(r, "oticeAction"), T_NoticeAction{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_eq(c, 82), Bool.pick(Ty, String.eq(r, "pcFrameKind"), T_RpcFrameKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_lt(c, 8469), Bool.pick(Ty, U32.is_eq(c, 83), Bool.pick(Ty, String.eq(r, "ubAppendVerdict"), T_SubAppendVerdict{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 8469), Bool.pick(Ty, String.eq(r, ""), Num{}, Bad{}), Bad{})))))

def rt_type_of(+s: String) -> Ty:
  match s:
    case SNil{}: Bad{}
    case SCon{Chr{c}, r}: rt_type_of_go_1(c, r)

def bend_type_of_n_6(+s: String) -> Ty:
  Bool.pick(Ty, String.eq(s, "ttpMethod"), T_HttpMethod{}, Bool.pick(Ty, String.eq(s, "ttpRoute"), T_HttpRoute{}, Bad{}))

def bend_type_of_go_5(+c: U32, +r: String) -> Ty:
  Bool.pick(Ty, U32.is_lt(c, 77), Bool.pick(Ty, U32.is_lt(c, 69), Bool.pick(Ty, U32.is_lt(c, 67), Bool.pick(Ty, U32.is_eq(c, 66), Bool.pick(Ty, String.eq(r, "odyReadStatus"), T_BodyReadStatus{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 67), Bool.pick(Ty, String.eq(r, "lientTransportState"), T_ClientTransportState{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 72), Bool.pick(Ty, U32.is_eq(c, 69), Bool.pick(Ty, String.eq(r, "rrClass"), T_ErrClass{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 72), bend_type_of_n_6(r), Bad{}))), Bool.pick(Ty, U32.is_lt(c, 82), Bool.pick(Ty, U32.is_lt(c, 78), Bool.pick(Ty, U32.is_eq(c, 77), Bool.pick(Ty, String.eq(r, "cpMethod"), T_McpMethod{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 78), Bool.pick(Ty, String.eq(r, "oticeAction"), T_NoticeAction{}, Bad{}), Bad{})), Bool.pick(Ty, U32.is_lt(c, 83), Bool.pick(Ty, U32.is_eq(c, 82), Bool.pick(Ty, String.eq(r, "pcFrameKind"), T_RpcFrameKind{}, Bad{}), Bad{}), Bool.pick(Ty, U32.is_eq(c, 83), Bool.pick(Ty, String.eq(r, "ubAppendVerdict"), T_SubAppendVerdict{}, Bad{}), Bad{}))))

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

def same_T_BodyReadStatus(-ops: Ops, loose: Bool, -x: K.BodyReadStatus, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BodyReadStatus{}, y}: {x == y : K.BodyReadStatus}
    case _: bad_prop(loose)

def same_T_ClientTransportState(-ops: Ops, loose: Bool, -x: K.ClientTransportState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClientTransportState{}, y}: {x == y : K.ClientTransportState}
    case _: bad_prop(loose)

def same_T_ErrClass(-ops: Ops, loose: Bool, -x: K.ErrClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ErrClass{}, y}: {x == y : K.ErrClass}
    case _: bad_prop(loose)

def same_T_HttpMethod(-ops: Ops, loose: Bool, -x: K.HttpMethod, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HttpMethod{}, y}: {x == y : K.HttpMethod}
    case _: bad_prop(loose)

def same_T_HttpRoute(-ops: Ops, loose: Bool, -x: K.HttpRoute, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HttpRoute{}, y}: {x == y : K.HttpRoute}
    case _: bad_prop(loose)

def same_T_McpMethod(-ops: Ops, loose: Bool, -x: K.McpMethod, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_McpMethod{}, y}: {x == y : K.McpMethod}
    case _: bad_prop(loose)

def same_T_NoticeAction(-ops: Ops, loose: Bool, -x: K.NoticeAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_NoticeAction{}, y}: {x == y : K.NoticeAction}
    case _: bad_prop(loose)

def same_T_RpcFrameKind(-ops: Ops, loose: Bool, -x: K.RpcFrameKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_RpcFrameKind{}, y}: {x == y : K.RpcFrameKind}
    case _: bad_prop(loose)

def same_T_SubAppendVerdict(-ops: Ops, loose: Bool, -x: K.SubAppendVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SubAppendVerdict{}, y}: {x == y : K.SubAppendVerdict}
    case _: bad_prop(loose)

def same_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case Val{T_BodyReadStatus{}, x}: same_T_BodyReadStatus(ops, loose, x, v)
    case Val{T_ClientTransportState{}, x}: same_T_ClientTransportState(ops, loose, x, v)
    case Val{T_ErrClass{}, x}: same_T_ErrClass(ops, loose, x, v)
    case Val{T_HttpMethod{}, x}: same_T_HttpMethod(ops, loose, x, v)
    case Val{T_HttpRoute{}, x}: same_T_HttpRoute(ops, loose, x, v)
    case Val{T_McpMethod{}, x}: same_T_McpMethod(ops, loose, x, v)
    case Val{T_NoticeAction{}, x}: same_T_NoticeAction(ops, loose, x, v)
    case Val{T_RpcFrameKind{}, x}: same_T_RpcFrameKind(ops, loose, x, v)
    case Val{T_SubAppendVerdict{}, x}: same_T_SubAppendVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: same_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: same_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_BodyReadStatus(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BodyReadStatus{}, x}: same_T_BodyReadStatus(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ClientTransportState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClientTransportState{}, x}: same_T_ClientTransportState(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_ErrClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ErrClass{}, x}: same_T_ErrClass(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_HttpMethod(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HttpMethod{}, x}: same_T_HttpMethod(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_HttpRoute(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HttpRoute{}, x}: same_T_HttpRoute(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_McpMethod(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_McpMethod{}, x}: same_T_McpMethod(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_NoticeAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_NoticeAction{}, x}: same_T_NoticeAction(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_RpcFrameKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_RpcFrameKind{}, x}: same_T_RpcFrameKind(ops, loose, x, v)
    case _: bad_prop(loose)

def same_at_T_SubAppendVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SubAppendVerdict{}, x}: same_T_SubAppendVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def same_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: same_at_Num(ops, loose, u, v)
    case Boo{}: same_at_Boo(ops, loose, u, v)
    case T_BodyReadStatus{}: same_at_T_BodyReadStatus(ops, loose, u, v)
    case T_ClientTransportState{}: same_at_T_ClientTransportState(ops, loose, u, v)
    case T_ErrClass{}: same_at_T_ErrClass(ops, loose, u, v)
    case T_HttpMethod{}: same_at_T_HttpMethod(ops, loose, u, v)
    case T_HttpRoute{}: same_at_T_HttpRoute(ops, loose, u, v)
    case T_McpMethod{}: same_at_T_McpMethod(ops, loose, u, v)
    case T_NoticeAction{}: same_at_T_NoticeAction(ops, loose, u, v)
    case T_RpcFrameKind{}: same_at_T_RpcFrameKind(ops, loose, u, v)
    case T_SubAppendVerdict{}: same_at_T_SubAppendVerdict(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def diff_Num(-ops: Ops, loose: Bool, -x: Nat, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Num{}, y}: {x != y : Nat}
    case _: bad_prop(loose)

def diff_Boo(-ops: Ops, loose: Bool, -x: Bool, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{Boo{}, y}: {x != y : Bool}
    case _: bad_prop(loose)

def diff_T_BodyReadStatus(-ops: Ops, loose: Bool, -x: K.BodyReadStatus, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_BodyReadStatus{}, y}: {x != y : K.BodyReadStatus}
    case _: bad_prop(loose)

def diff_T_ClientTransportState(-ops: Ops, loose: Bool, -x: K.ClientTransportState, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ClientTransportState{}, y}: {x != y : K.ClientTransportState}
    case _: bad_prop(loose)

def diff_T_ErrClass(-ops: Ops, loose: Bool, -x: K.ErrClass, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_ErrClass{}, y}: {x != y : K.ErrClass}
    case _: bad_prop(loose)

def diff_T_HttpMethod(-ops: Ops, loose: Bool, -x: K.HttpMethod, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HttpMethod{}, y}: {x != y : K.HttpMethod}
    case _: bad_prop(loose)

def diff_T_HttpRoute(-ops: Ops, loose: Bool, -x: K.HttpRoute, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_HttpRoute{}, y}: {x != y : K.HttpRoute}
    case _: bad_prop(loose)

def diff_T_McpMethod(-ops: Ops, loose: Bool, -x: K.McpMethod, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_McpMethod{}, y}: {x != y : K.McpMethod}
    case _: bad_prop(loose)

def diff_T_NoticeAction(-ops: Ops, loose: Bool, -x: K.NoticeAction, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_NoticeAction{}, y}: {x != y : K.NoticeAction}
    case _: bad_prop(loose)

def diff_T_RpcFrameKind(-ops: Ops, loose: Bool, -x: K.RpcFrameKind, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_RpcFrameKind{}, y}: {x != y : K.RpcFrameKind}
    case _: bad_prop(loose)

def diff_T_SubAppendVerdict(-ops: Ops, loose: Bool, -x: K.SubAppendVerdict, v: Val<Ty, El(ops)>) -> Type:
  match v:
    case Val{T_SubAppendVerdict{}, y}: {x != y : K.SubAppendVerdict}
    case _: bad_prop(loose)

def diff_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case Val{T_BodyReadStatus{}, x}: diff_T_BodyReadStatus(ops, loose, x, v)
    case Val{T_ClientTransportState{}, x}: diff_T_ClientTransportState(ops, loose, x, v)
    case Val{T_ErrClass{}, x}: diff_T_ErrClass(ops, loose, x, v)
    case Val{T_HttpMethod{}, x}: diff_T_HttpMethod(ops, loose, x, v)
    case Val{T_HttpRoute{}, x}: diff_T_HttpRoute(ops, loose, x, v)
    case Val{T_McpMethod{}, x}: diff_T_McpMethod(ops, loose, x, v)
    case Val{T_NoticeAction{}, x}: diff_T_NoticeAction(ops, loose, x, v)
    case Val{T_RpcFrameKind{}, x}: diff_T_RpcFrameKind(ops, loose, x, v)
    case Val{T_SubAppendVerdict{}, x}: diff_T_SubAppendVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Num(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Num{}, x}: diff_Num(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_Boo(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{Boo{}, x}: diff_Boo(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_BodyReadStatus(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_BodyReadStatus{}, x}: diff_T_BodyReadStatus(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ClientTransportState(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ClientTransportState{}, x}: diff_T_ClientTransportState(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_ErrClass(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_ErrClass{}, x}: diff_T_ErrClass(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_HttpMethod(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HttpMethod{}, x}: diff_T_HttpMethod(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_HttpRoute(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_HttpRoute{}, x}: diff_T_HttpRoute(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_McpMethod(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_McpMethod{}, x}: diff_T_McpMethod(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_NoticeAction(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_NoticeAction{}, x}: diff_T_NoticeAction(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_RpcFrameKind(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_RpcFrameKind{}, x}: diff_T_RpcFrameKind(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_at_T_SubAppendVerdict(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match u:
    case Val{T_SubAppendVerdict{}, x}: diff_T_SubAppendVerdict(ops, loose, x, v)
    case _: bad_prop(loose)

def diff_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:
  match ty:
    case Num{}: diff_at_Num(ops, loose, u, v)
    case Boo{}: diff_at_Boo(ops, loose, u, v)
    case T_BodyReadStatus{}: diff_at_T_BodyReadStatus(ops, loose, u, v)
    case T_ClientTransportState{}: diff_at_T_ClientTransportState(ops, loose, u, v)
    case T_ErrClass{}: diff_at_T_ErrClass(ops, loose, u, v)
    case T_HttpMethod{}: diff_at_T_HttpMethod(ops, loose, u, v)
    case T_HttpRoute{}: diff_at_T_HttpRoute(ops, loose, u, v)
    case T_McpMethod{}: diff_at_T_McpMethod(ops, loose, u, v)
    case T_NoticeAction{}: diff_at_T_NoticeAction(ops, loose, u, v)
    case T_RpcFrameKind{}: diff_at_T_RpcFrameKind(ops, loose, u, v)
    case T_SubAppendVerdict{}: diff_at_T_SubAppendVerdict(ops, loose, u, v)
    case Bad{}: bad_prop(loose)

def c_true(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def c_false(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def c_BodyNotRead(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyNotRead{}}
    case _: bad(ops)

def c_BodyOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyOk{}}
    case _: bad(ops)

def c_BodyTooLarge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyTooLarge{}}
    case _: bad(ops)

def c_BodyAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyAborted{}}
    case _: bad(ops)

def c_ConnOpen(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClientTransportState{}, K.ConnOpen{}}
    case _: bad(ops)

def c_ConnClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClientTransportState{}, K.ConnClosed{}}
    case _: bad(ops)

def c_ErrAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrAborted{}}
    case _: bad(ops)

def c_ErrAuth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrAuth{}}
    case _: bad(ops)

def c_ErrRateLimit(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrRateLimit{}}
    case _: bad(ops)

def c_ErrOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrOther{}}
    case _: bad(ops)

def c_HttpGet(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpGet{}}
    case _: bad(ops)

def c_HttpPost(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpPost{}}
    case _: bad(ops)

def c_HttpDelete(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpDelete{}}
    case _: bad(ops)

def c_HttpOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpOther{}}
    case _: bad(ops)

def c_Route404(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route404{}}
    case _: bad(ops)

def c_Route401(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route401{}}
    case _: bad(ops)

def c_Route405(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route405{}}
    case _: bad(ops)

def c_Route204(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route204{}}
    case _: bad(ops)

def c_Route413(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route413{}}
    case _: bad(ops)

def c_RouteSilentDrop(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteSilentDrop{}}
    case _: bad(ops)

def c_Route400Parse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route400Parse{}}
    case _: bad(ops)

def c_Route400Invalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route400Invalid{}}
    case _: bad(ops)

def c_Route202Notify(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route202Notify{}}
    case _: bad(ops)

def c_RouteRpcResult(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcResult{}}
    case _: bad(ops)

def c_RouteRpcToolsCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcToolsCall{}}
    case _: bad(ops)

def c_RouteRpcMethodNotFound(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcMethodNotFound{}}
    case _: bad(ops)

def c_McpInit(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpInit{}}
    case _: bad(ops)

def c_McpPingOrDiscover(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpPingOrDiscover{}}
    case _: bad(ops)

def c_McpToolsList(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpToolsList{}}
    case _: bad(ops)

def c_McpToolsCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpToolsCall{}}
    case _: bad(ops)

def c_McpUnknown(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpUnknown{}}
    case _: bad(ops)

def c_NoticeIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeIgnore{}}
    case _: bad(ops)

def c_NoticeHold(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeHold{}}
    case _: bad(ops)

def c_NoticeFlush(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeFlush{}}
    case _: bad(ops)

def c_NoticeTrigger429(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeTrigger429{}}
    case _: bad(ops)

def c_FrameIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameIgnore{}}
    case _: bad(ops)

def c_FrameMatchResponse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameMatchResponse{}}
    case _: bad(ops)

def c_FrameServerRequest(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameServerRequest{}}
    case _: bad(ops)

def c_FrameNotification(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameNotification{}}
    case _: bad(ops)

def c_SubAccept(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SubAppendVerdict{}, K.SubAccept{}}
    case _: bad(ops)

def c_SubOverflowCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SubAppendVerdict{}, K.SubOverflowCancel{}}
    case _: bad(ops)

def bc_True(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, True{}}
    case _: bad(ops)

def bc_False(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{Boo{}, False{}}
    case _: bad(ops)

def bc_K_BodyNotRead(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyNotRead{}}
    case _: bad(ops)

def bc_K_BodyOk(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyOk{}}
    case _: bad(ops)

def bc_K_BodyTooLarge(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyTooLarge{}}
    case _: bad(ops)

def bc_K_BodyAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_BodyReadStatus{}, K.BodyAborted{}}
    case _: bad(ops)

def bc_K_ConnOpen(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClientTransportState{}, K.ConnOpen{}}
    case _: bad(ops)

def bc_K_ConnClosed(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ClientTransportState{}, K.ConnClosed{}}
    case _: bad(ops)

def bc_K_ErrAborted(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrAborted{}}
    case _: bad(ops)

def bc_K_ErrAuth(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrAuth{}}
    case _: bad(ops)

def bc_K_ErrRateLimit(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrRateLimit{}}
    case _: bad(ops)

def bc_K_ErrOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_ErrClass{}, K.ErrOther{}}
    case _: bad(ops)

def bc_K_HttpGet(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpGet{}}
    case _: bad(ops)

def bc_K_HttpPost(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpPost{}}
    case _: bad(ops)

def bc_K_HttpDelete(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpDelete{}}
    case _: bad(ops)

def bc_K_HttpOther(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpMethod{}, K.HttpOther{}}
    case _: bad(ops)

def bc_K_Route404(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route404{}}
    case _: bad(ops)

def bc_K_Route401(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route401{}}
    case _: bad(ops)

def bc_K_Route405(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route405{}}
    case _: bad(ops)

def bc_K_Route204(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route204{}}
    case _: bad(ops)

def bc_K_Route413(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route413{}}
    case _: bad(ops)

def bc_K_RouteSilentDrop(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteSilentDrop{}}
    case _: bad(ops)

def bc_K_Route400Parse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route400Parse{}}
    case _: bad(ops)

def bc_K_Route400Invalid(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route400Invalid{}}
    case _: bad(ops)

def bc_K_Route202Notify(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.Route202Notify{}}
    case _: bad(ops)

def bc_K_RouteRpcResult(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcResult{}}
    case _: bad(ops)

def bc_K_RouteRpcToolsCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcToolsCall{}}
    case _: bad(ops)

def bc_K_RouteRpcMethodNotFound(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_HttpRoute{}, K.RouteRpcMethodNotFound{}}
    case _: bad(ops)

def bc_K_McpInit(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpInit{}}
    case _: bad(ops)

def bc_K_McpPingOrDiscover(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpPingOrDiscover{}}
    case _: bad(ops)

def bc_K_McpToolsList(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpToolsList{}}
    case _: bad(ops)

def bc_K_McpToolsCall(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpToolsCall{}}
    case _: bad(ops)

def bc_K_McpUnknown(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_McpMethod{}, K.McpUnknown{}}
    case _: bad(ops)

def bc_K_NoticeIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeIgnore{}}
    case _: bad(ops)

def bc_K_NoticeHold(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeHold{}}
    case _: bad(ops)

def bc_K_NoticeFlush(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeFlush{}}
    case _: bad(ops)

def bc_K_NoticeTrigger429(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_NoticeAction{}, K.NoticeTrigger429{}}
    case _: bad(ops)

def bc_K_FrameIgnore(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameIgnore{}}
    case _: bad(ops)

def bc_K_FrameMatchResponse(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameMatchResponse{}}
    case _: bad(ops)

def bc_K_FrameServerRequest(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameServerRequest{}}
    case _: bad(ops)

def bc_K_FrameNotification(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_RpcFrameKind{}, K.FrameNotification{}}
    case _: bad(ops)

def bc_K_SubAccept(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SubAppendVerdict{}, K.SubAccept{}}
    case _: bad(ops)

def bc_K_SubOverflowCancel(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: Val{T_SubAppendVerdict{}, K.SubOverflowCancel{}}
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

def fn_check_sub_output_append_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, fn, _, _, _, _} Con{Val{Num{}, a0}, Con{Val{Num{}, a1}, Con{Val{Num{}, a2}, Nil{}}}}: Val{T_SubAppendVerdict{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_check_sub_output_append(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_check_sub_output_append_g(ops, gg, xs)

def fn_classify_error_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, fn, _, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Nil{}}}}: Val{T_ErrClass{}, fn(a0, a1, a2)}
    case _ _: bad(ops)

def fn_classify_error(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_classify_error_g(ops, gg, xs)

def fn_classify_jsonrpc_frame_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, fn, _, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Boo{}, a3}, Con{Val{Boo{}, a4}, Nil{}}}}}}: Val{T_RpcFrameKind{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_classify_jsonrpc_frame(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_classify_jsonrpc_frame_g(ops, gg, xs)

def fn_keep_conversation_on_error_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, fn, _} Con{Val{T_ErrClass{}, a0}, Nil{}}: Val{Boo{}, fn(a0)}
    case _ _: bad(ops)

def fn_keep_conversation_on_error(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_keep_conversation_on_error_g(ops, gg, xs)

def fn_on_stdin_error_g(-ops: Ops, gg: OpsG1, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG1{_, _, _, _, _, _, _, fn} Con{Val{T_ClientTransportState{}, a0}, Nil{}}: Val{T_ClientTransportState{}, fn(a0)}
    case _ _: bad(ops)

def fn_on_stdin_error(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, gg, _}: fn_on_stdin_error_g(ops, gg, xs)

def fn_route_bridge_http_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{fn, _} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{T_HttpMethod{}, a2}, Con{Val{T_BodyReadStatus{}, a3}, Con{Val{Boo{}, a4}, Con{Val{Boo{}, a5}, Con{Val{Boo{}, a6}, Con{Val{Boo{}, a7}, Con{Val{T_McpMethod{}, a8}, Con{Val{Boo{}, a9}, Nil{}}}}}}}}}}}: Val{T_HttpRoute{}, fn(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)}
    case _ _: bad(ops)

def fn_route_bridge_http(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_route_bridge_http_g(ops, gg, xs)

def fn_step_notice_g(-ops: Ops, gg: OpsG2, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match gg xs:
    case OpsG2{_, fn} Con{Val{Boo{}, a0}, Con{Val{Boo{}, a1}, Con{Val{Boo{}, a2}, Con{Val{Num{}, a3}, Con{Val{Num{}, a4}, Nil{}}}}}}: Val{T_NoticeAction{}, fn(a0, a1, a2, a3, a4)}
    case _ _: bad(ops)

def fn_step_notice(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ops:
    case Ops{_, _, gg}: fn_step_notice_g(ops, gg, xs)

def name_val_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "borted"), c_BodyAborted(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otRead"), c_BodyNotRead(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "k"), c_BodyOk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ooLarge"), c_BodyTooLarge(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_9(ops, xs, c, r)

def name_val_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 121), name_val_t_n_8(ops, xs, r), bad(ops))

def name_val_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_7(ops, xs, c, r)

def name_val_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), name_val_t_n_6(ops, xs, r), bad(ops))

def name_val_t_n_4(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_5(ops, xs, c, r)

def name_val_t_go_3(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), name_val_t_n_4(ops, xs, r), bad(ops))

def name_val_t_n_2(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_3(ops, xs, c, r)

def name_val_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "onnOpen"), c_ConnOpen(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "onnClosed"), c_ConnClosed(ops, xs), bad(ops)))

def name_val_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "borted"), c_ErrAborted(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uth"), c_ErrAuth(ops, xs), bad(ops)))

def name_val_t_go_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), name_val_t_n_17(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), c_ErrOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ateLimit"), c_ErrRateLimit(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_16(ops, xs, c, r)

def name_val_t_go_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_15(ops, xs, r), bad(ops))

def name_val_t_n_13(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_14(ops, xs, c, r)

def name_val_t_go_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_13(ops, xs, r), bad(ops))

def name_val_t_n_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_12(ops, xs, c, r)

def name_val_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), c_FrameIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "atchResponse"), c_FrameMatchResponse(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otification"), c_FrameNotification(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "erverRequest"), c_FrameServerRequest(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_27(ops, xs, c, r)

def name_val_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_26(ops, xs, r), bad(ops))

def name_val_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_25(ops, xs, c, r)

def name_val_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_24(ops, xs, r), bad(ops))

def name_val_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_23(ops, xs, c, r)

def name_val_t_go_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), name_val_t_n_22(ops, xs, r), bad(ops))

def name_val_t_n_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_21(ops, xs, c, r)

def name_val_t_go_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), name_val_t_n_20(ops, xs, r), bad(ops))

def name_val_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_19(ops, xs, c, r)

def name_val_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "elete"), c_HttpDelete(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "et"), c_HttpGet(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), c_HttpOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ost"), c_HttpPost(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_35(ops, xs, c, r)

def name_val_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_34(ops, xs, r), bad(ops))

def name_val_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_33(ops, xs, c, r)

def name_val_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_32(ops, xs, r), bad(ops))

def name_val_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_31(ops, xs, c, r)

def name_val_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_30(ops, xs, r), bad(ops))

def name_val_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_29(ops, xs, c, r)

def name_val_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "oolsList"), c_McpToolsList(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "oolsCall"), c_McpToolsCall(ops, xs), bad(ops)))

def name_val_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nit"), c_McpInit(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ingOrDiscover"), c_McpPingOrDiscover(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), name_val_t_n_42(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nknown"), c_McpUnknown(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_41(ops, xs, c, r)

def name_val_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_40(ops, xs, r), bad(ops))

def name_val_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_39(ops, xs, c, r)

def name_val_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_38(ops, xs, r), bad(ops))

def name_val_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_37(ops, xs, c, r)

def name_val_t_go_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "lush"), c_NoticeFlush(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "old"), c_NoticeHold(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), c_NoticeIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rigger429"), c_NoticeTrigger429(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_54(ops, xs, c, r)

def name_val_t_go_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_53(ops, xs, r), bad(ops))

def name_val_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_52(ops, xs, c, r)

def name_val_t_go_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_51(ops, xs, r), bad(ops))

def name_val_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_50(ops, xs, c, r)

def name_val_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), name_val_t_n_49(ops, xs, r), bad(ops))

def name_val_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_48(ops, xs, c, r)

def name_val_t_go_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_47(ops, xs, r), bad(ops))

def name_val_t_n_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_46(ops, xs, c, r)

def name_val_t_go_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), name_val_t_n_45(ops, xs, r), bad(ops))

def name_val_t_n_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_44(ops, xs, c, r)

def name_val_t_n_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "04"), c_Route204(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "02Notify"), c_Route202Notify(ops, xs), bad(ops)))

def name_val_t_n_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Parse"), c_Route400Parse(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Invalid"), c_Route400Invalid(ops, xs), bad(ops)))

def name_val_t_go_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 52), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 49), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 48), name_val_t_n_70(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Route401(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 53), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 52), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Route404(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 53), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), c_Route405(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_69(ops, xs, c, r)

def name_val_t_go_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 49), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 48), name_val_t_n_68(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "3"), c_Route413(ops, xs), bad(ops)), bad(ops)))

def name_val_t_n_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_67(ops, xs, c, r)

def name_val_t_go_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ethodNotFound"), c_RouteRpcMethodNotFound(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esult"), c_RouteRpcResult(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oolsCall"), c_RouteRpcToolsCall(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_76(ops, xs, c, r)

def name_val_t_go_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_75(ops, xs, r), bad(ops))

def name_val_t_n_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_74(ops, xs, c, r)

def name_val_t_go_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), name_val_t_n_73(ops, xs, r), bad(ops))

def name_val_t_n_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_72(ops, xs, c, r)

def name_val_t_go_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 52), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 50), name_val_t_n_65(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 52), name_val_t_n_66(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_71(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ilentDrop"), c_RouteSilentDrop(ops, xs), bad(ops)), bad(ops))))

def name_val_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_64(ops, xs, c, r)

def name_val_t_go_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), name_val_t_n_63(ops, xs, r), bad(ops))

def name_val_t_n_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_62(ops, xs, c, r)

def name_val_t_go_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), name_val_t_n_61(ops, xs, r), bad(ops))

def name_val_t_n_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_60(ops, xs, c, r)

def name_val_t_go_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), name_val_t_n_59(ops, xs, r), bad(ops))

def name_val_t_n_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_58(ops, xs, c, r)

def name_val_t_go_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), name_val_t_n_57(ops, xs, r), bad(ops))

def name_val_t_n_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_56(ops, xs, c, r)

def name_val_t_n_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ubAccept"), c_SubAccept(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ubOverflowCancel"), c_SubOverflowCancel(ops, xs), bad(ops)))

def name_val_t_n_80(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "assify_error"), fn_classify_error(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "assify_jsonrpc_frame"), fn_classify_jsonrpc_frame(ops, xs), bad(ops)))

def name_val_t_go_79(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eck_sub_output_append"), fn_check_sub_output_append(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_80(ops, xs, r), bad(ops)))

def name_val_t_n_78(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: name_val_t_go_79(ops, xs, c, r)

def name_val_t_n_81(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "eb"), p_leb(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "tb"), p_ltb(ops, xs), bad(ops)))

def name_val_t_n_82(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "in"), p_min(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ax"), p_max(ops, xs), bad(ops)))

def name_val_t_go_1(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 101), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), name_val_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), name_val_t_n_10(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), name_val_t_n_11(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), name_val_t_n_18(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), name_val_t_n_28(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), name_val_t_n_36(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), name_val_t_n_43(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), name_val_t_n_55(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 99), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), name_val_t_n_77(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), name_val_t_n_78(ops, xs, r), bad(ops)))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 110), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 107), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 102), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "qb"), p_eqb(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 102), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "alse"), c_false(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eep_conversation_on_error"), fn_keep_conversation_on_error(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 109), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), name_val_t_n_81(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), name_val_t_n_82(ops, xs, r), bad(ops))))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 110), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ot"), p_not(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n_stdin_error"), fn_on_stdin_error(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oute_bridge_http"), fn_route_bridge_http(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 116), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tep_notice"), fn_step_notice(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rue"), c_true(ops, xs), bad(ops)), bad(ops)))))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "borted"), bc_K_BodyAborted(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otRead"), bc_K_BodyNotRead(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "k"), bc_K_BodyOk(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ooLarge"), bc_K_BodyTooLarge(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_12(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_13(ops, xs, c, r)

def bend_ctr_t_go_11(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 121), bend_ctr_t_n_12(ops, xs, r), bad(ops))

def bend_ctr_t_n_10(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_11(ops, xs, c, r)

def bend_ctr_t_go_9(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 100), bend_ctr_t_n_10(ops, xs, r), bad(ops))

def bend_ctr_t_n_8(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_9(ops, xs, c, r)

def bend_ctr_t_go_7(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_ctr_t_n_8(ops, xs, r), bad(ops))

def bend_ctr_t_n_6(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_7(ops, xs, c, r)

def bend_ctr_t_n_14(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "onnOpen"), bc_K_ConnOpen(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "onnClosed"), bc_K_ConnClosed(ops, xs), bad(ops)))

def bend_ctr_t_n_21(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "borted"), bc_K_ErrAborted(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "uth"), bc_K_ErrAuth(ops, xs), bad(ops)))

def bend_ctr_t_go_20(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 65), bend_ctr_t_n_21(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), bc_K_ErrOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ateLimit"), bc_K_ErrRateLimit(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_19(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_20(ops, xs, c, r)

def bend_ctr_t_go_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_19(ops, xs, r), bad(ops))

def bend_ctr_t_n_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_18(ops, xs, c, r)

def bend_ctr_t_go_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_17(ops, xs, r), bad(ops))

def bend_ctr_t_n_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_16(ops, xs, c, r)

def bend_ctr_t_go_31(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), bc_K_FrameIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "atchResponse"), bc_K_FrameMatchResponse(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "otification"), bc_K_FrameNotification(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "erverRequest"), bc_K_FrameServerRequest(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_30(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_31(ops, xs, c, r)

def bend_ctr_t_go_29(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_30(ops, xs, r), bad(ops))

def bend_ctr_t_n_28(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_29(ops, xs, c, r)

def bend_ctr_t_go_27(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 109), bend_ctr_t_n_28(ops, xs, r), bad(ops))

def bend_ctr_t_n_26(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_27(ops, xs, c, r)

def bend_ctr_t_go_25(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 97), bend_ctr_t_n_26(ops, xs, r), bad(ops))

def bend_ctr_t_n_24(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_25(ops, xs, c, r)

def bend_ctr_t_go_23(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), bend_ctr_t_n_24(ops, xs, r), bad(ops))

def bend_ctr_t_n_22(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_23(ops, xs, c, r)

def bend_ctr_t_go_39(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 79), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 71), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 68), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "elete"), bc_K_HttpDelete(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 71), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "et"), bc_K_HttpGet(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 79), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ther"), bc_K_HttpOther(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ost"), bc_K_HttpPost(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_38(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_39(ops, xs, c, r)

def bend_ctr_t_go_37(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_38(ops, xs, r), bad(ops))

def bend_ctr_t_n_36(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_37(ops, xs, c, r)

def bend_ctr_t_go_35(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_36(ops, xs, r), bad(ops))

def bend_ctr_t_n_34(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_35(ops, xs, c, r)

def bend_ctr_t_go_33(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_34(ops, xs, r), bad(ops))

def bend_ctr_t_n_32(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_33(ops, xs, c, r)

def bend_ctr_t_n_46(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "oolsList"), bc_K_McpToolsList(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "oolsCall"), bc_K_McpToolsCall(ops, xs), bad(ops)))

def bend_ctr_t_go_45(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 80), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nit"), bc_K_McpInit(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 80), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ingOrDiscover"), bc_K_McpPingOrDiscover(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 85), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), bend_ctr_t_n_46(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 85), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "nknown"), bc_K_McpUnknown(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_44(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_45(ops, xs, c, r)

def bend_ctr_t_go_43(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_44(ops, xs, r), bad(ops))

def bend_ctr_t_n_42(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_43(ops, xs, c, r)

def bend_ctr_t_go_41(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_ctr_t_n_42(ops, xs, r), bad(ops))

def bend_ctr_t_n_40(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_41(ops, xs, c, r)

def bend_ctr_t_go_58(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 73), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "lush"), bc_K_NoticeFlush(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "old"), bc_K_NoticeHold(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 73), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "gnore"), bc_K_NoticeIgnore(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "rigger429"), bc_K_NoticeTrigger429(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_57(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_58(ops, xs, c, r)

def bend_ctr_t_go_56(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_57(ops, xs, r), bad(ops))

def bend_ctr_t_n_55(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_56(ops, xs, c, r)

def bend_ctr_t_go_54(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_ctr_t_n_55(ops, xs, r), bad(ops))

def bend_ctr_t_n_53(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_54(ops, xs, c, r)

def bend_ctr_t_go_52(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 105), bend_ctr_t_n_53(ops, xs, r), bad(ops))

def bend_ctr_t_n_51(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_52(ops, xs, c, r)

def bend_ctr_t_go_50(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_51(ops, xs, r), bad(ops))

def bend_ctr_t_n_49(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_50(ops, xs, c, r)

def bend_ctr_t_go_48(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_ctr_t_n_49(ops, xs, r), bad(ops))

def bend_ctr_t_n_47(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_48(ops, xs, c, r)

def bend_ctr_t_n_69(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "04"), bc_K_Route204(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "02Notify"), bc_K_Route202Notify(ops, xs), bad(ops)))

def bend_ctr_t_n_74(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Parse"), bc_K_Route400Parse(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "Invalid"), bc_K_Route400Invalid(ops, xs), bad(ops)))

def bend_ctr_t_go_73(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 52), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 49), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 48), bend_ctr_t_n_74(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Route401(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 53), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 52), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Route404(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 53), Bool.pick(Val<Ty, El(ops)>, String.eq(r, ""), bc_K_Route405(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_72(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_73(ops, xs, c, r)

def bend_ctr_t_go_71(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 49), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 48), bend_ctr_t_n_72(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 49), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "3"), bc_K_Route413(ops, xs), bad(ops)), bad(ops)))

def bend_ctr_t_n_70(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_71(ops, xs, c, r)

def bend_ctr_t_go_80(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ethodNotFound"), bc_K_RouteRpcMethodNotFound(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 84), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "esult"), bc_K_RouteRpcResult(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 84), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oolsCall"), bc_K_RouteRpcToolsCall(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_79(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_80(ops, xs, c, r)

def bend_ctr_t_go_78(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_ctr_t_n_79(ops, xs, r), bad(ops))

def bend_ctr_t_n_77(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_78(ops, xs, c, r)

def bend_ctr_t_go_76(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 112), bend_ctr_t_n_77(ops, xs, r), bad(ops))

def bend_ctr_t_n_75(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_76(ops, xs, c, r)

def bend_ctr_t_go_68(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 52), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 50), bend_ctr_t_n_69(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 52), bend_ctr_t_n_70(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_75(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "ilentDrop"), bc_K_RouteSilentDrop(ops, xs), bad(ops)), bad(ops))))

def bend_ctr_t_n_67(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_68(ops, xs, c, r)

def bend_ctr_t_go_66(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 101), bend_ctr_t_n_67(ops, xs, r), bad(ops))

def bend_ctr_t_n_65(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_66(ops, xs, c, r)

def bend_ctr_t_go_64(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 116), bend_ctr_t_n_65(ops, xs, r), bad(ops))

def bend_ctr_t_n_63(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_64(ops, xs, c, r)

def bend_ctr_t_go_62(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 117), bend_ctr_t_n_63(ops, xs, r), bad(ops))

def bend_ctr_t_n_61(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_62(ops, xs, c, r)

def bend_ctr_t_go_60(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), bend_ctr_t_n_61(ops, xs, r), bad(ops))

def bend_ctr_t_n_59(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_ctr_t_go_60(ops, xs, c, r)

def bend_ctr_t_n_81(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ubAccept"), bc_K_SubAccept(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "ubOverflowCancel"), bc_K_SubOverflowCancel(ops, xs), bad(ops)))

def bend_ctr_t_go_5(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 72), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 69), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 67), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_ctr_t_n_6(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 67), bend_ctr_t_n_14(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 70), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 69), bend_ctr_t_n_15(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 70), bend_ctr_t_n_22(ops, xs, r), bad(ops)))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 77), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 72), bend_ctr_t_n_32(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 77), bend_ctr_t_n_40(ops, xs, r), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 82), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_ctr_t_n_47(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 83), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 82), bend_ctr_t_n_59(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 83), bend_ctr_t_n_81(ops, xs, r), bad(ops))))))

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

def bend_call_t_n_18(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, String.eq(s, "assify_error"), fn_classify_error(ops, xs), Bool.pick(Val<Ty, El(ops)>, String.eq(s, "assify_jsonrpc_frame"), fn_classify_jsonrpc_frame(ops, xs), bad(ops)))

def bend_call_t_go_17(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 108), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 104), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eck_sub_output_append"), fn_check_sub_output_append(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 108), bend_call_t_n_18(ops, xs, r), bad(ops)))

def bend_call_t_n_16(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +s: String) -> Val<Ty, El(ops)>:
  match s:
    case SNil{}: bad(ops)
    case SCon{Chr{c}, r}: bend_call_t_go_17(ops, xs, c, r)

def bend_call_t_go_15(+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>, +c: U32, +r: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 111), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 107), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 99), bend_call_t_n_16(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 107), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "eep_conversation_on_error"), fn_keep_conversation_on_error(ops, xs), bad(ops)), bad(ops))), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 114), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 111), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "n_stdin_error"), fn_on_stdin_error(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 115), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 114), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "oute_bridge_http"), fn_route_bridge_http(ops, xs), bad(ops)), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 115), Bool.pick(Val<Ty, El(ops)>, String.eq(r, "tep_notice"), fn_step_notice(ops, xs), bad(ops)), bad(ops)))))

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
  Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 75), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 66), bend_call_t_n_2(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_lt(c, 78), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 75), bend_call_t_n_12(ops, xs, r), bad(ops)), Bool.pick(Val<Ty, El(ops)>, U32.is_eq(c, 78), bend_call_t_n_19(ops, xs, r), bad(ops))))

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
def fold_T_BodyReadStatus_go(-R: Type, -a_0: ctor_alg(real_ops(), "BodyReadStatus", R, []), -a_1: ctor_alg(real_ops(), "BodyReadStatus", R, []), -a_2: ctor_alg(real_ops(), "BodyReadStatus", R, []), -a_3: ctor_alg(real_ops(), "BodyReadStatus", R, []), x: K.BodyReadStatus) -> Boxed<R>:
  match x:
    case K.BodyNotRead{}: Boxed{a_0}
    case K.BodyOk{}: Boxed{a_1}
    case K.BodyTooLarge{}: Boxed{a_2}
    case K.BodyAborted{}: Boxed{a_3}

def fold_T_BodyReadStatus(-R: Type, algs: data_algs(real_ops(), "BodyReadStatus", R, [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}]), x: K.BodyReadStatus) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_BodyReadStatus_go(R, a_0, a_1, a_2, a_3, x)

def in_T_BodyReadStatus() -> data_algs(real_ops(), "BodyReadStatus", K.BodyReadStatus, [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}]):
  AlgCons{K.BodyNotRead{}, AlgCons{K.BodyOk{}, AlgCons{K.BodyTooLarge{}, AlgCons{K.BodyAborted{}, AlgNil{}}}}}

law in_fold_T_BodyReadStatus:
  for x: K.BodyReadStatus
  {fold_T_BodyReadStatus_go(K.BodyReadStatus, (K.BodyNotRead{}), (K.BodyOk{}), (K.BodyTooLarge{}), (K.BodyAborted{}), x) == Boxed{x} : Boxed<K.BodyReadStatus>}
def in_fold_T_BodyReadStatus(x):
  match x:
    case K.BodyNotRead{}: {==}
    case K.BodyOk{}: {==}
    case K.BodyTooLarge{}: {==}
    case K.BodyAborted{}: {==}

law iso_T_BodyReadStatus_step:
  for -R: Type
  for algs: data_algs(real_ops(), "BodyReadStatus", R, [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}])
  ctors_step(real_ops(), "BodyReadStatus", T_BodyReadStatus{}, R, fold_T_BodyReadStatus(R, algs), [CtorDecl{"BodyNotRead", [], "BodyReadStatus"}, CtorDecl{"BodyOk", [], "BodyReadStatus"}, CtorDecl{"BodyTooLarge", [], "BodyReadStatus"}, CtorDecl{"BodyAborted", [], "BodyReadStatus"}], algs, in_T_BodyReadStatus())
def iso_T_BodyReadStatus_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_BodyReadStatus:
  data_iso(real_ops(), spec_datas(), ty_name(T_BodyReadStatus{}), T_BodyReadStatus{}, fold_T_BodyReadStatus, in_T_BodyReadStatus())
def data_iso_T_BodyReadStatus():
  Tuple{iso_T_BodyReadStatus_step, in_fold_T_BodyReadStatus}

def fold_T_ClientTransportState_go(-R: Type, -a_0: ctor_alg(real_ops(), "ClientTransportState", R, []), -a_1: ctor_alg(real_ops(), "ClientTransportState", R, []), x: K.ClientTransportState) -> Boxed<R>:
  match x:
    case K.ConnOpen{}: Boxed{a_0}
    case K.ConnClosed{}: Boxed{a_1}

def fold_T_ClientTransportState(-R: Type, algs: data_algs(real_ops(), "ClientTransportState", R, [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}]), x: K.ClientTransportState) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_ClientTransportState_go(R, a_0, a_1, x)

def in_T_ClientTransportState() -> data_algs(real_ops(), "ClientTransportState", K.ClientTransportState, [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}]):
  AlgCons{K.ConnOpen{}, AlgCons{K.ConnClosed{}, AlgNil{}}}

law in_fold_T_ClientTransportState:
  for x: K.ClientTransportState
  {fold_T_ClientTransportState_go(K.ClientTransportState, (K.ConnOpen{}), (K.ConnClosed{}), x) == Boxed{x} : Boxed<K.ClientTransportState>}
def in_fold_T_ClientTransportState(x):
  match x:
    case K.ConnOpen{}: {==}
    case K.ConnClosed{}: {==}

law iso_T_ClientTransportState_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ClientTransportState", R, [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}])
  ctors_step(real_ops(), "ClientTransportState", T_ClientTransportState{}, R, fold_T_ClientTransportState(R, algs), [CtorDecl{"ConnOpen", [], "ClientTransportState"}, CtorDecl{"ConnClosed", [], "ClientTransportState"}], algs, in_T_ClientTransportState())
def iso_T_ClientTransportState_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_ClientTransportState:
  data_iso(real_ops(), spec_datas(), ty_name(T_ClientTransportState{}), T_ClientTransportState{}, fold_T_ClientTransportState, in_T_ClientTransportState())
def data_iso_T_ClientTransportState():
  Tuple{iso_T_ClientTransportState_step, in_fold_T_ClientTransportState}

def fold_T_ErrClass_go(-R: Type, -a_0: ctor_alg(real_ops(), "ErrClass", R, []), -a_1: ctor_alg(real_ops(), "ErrClass", R, []), -a_2: ctor_alg(real_ops(), "ErrClass", R, []), -a_3: ctor_alg(real_ops(), "ErrClass", R, []), x: K.ErrClass) -> Boxed<R>:
  match x:
    case K.ErrAborted{}: Boxed{a_0}
    case K.ErrAuth{}: Boxed{a_1}
    case K.ErrRateLimit{}: Boxed{a_2}
    case K.ErrOther{}: Boxed{a_3}

def fold_T_ErrClass(-R: Type, algs: data_algs(real_ops(), "ErrClass", R, [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}]), x: K.ErrClass) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_ErrClass_go(R, a_0, a_1, a_2, a_3, x)

def in_T_ErrClass() -> data_algs(real_ops(), "ErrClass", K.ErrClass, [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}]):
  AlgCons{K.ErrAborted{}, AlgCons{K.ErrAuth{}, AlgCons{K.ErrRateLimit{}, AlgCons{K.ErrOther{}, AlgNil{}}}}}

law in_fold_T_ErrClass:
  for x: K.ErrClass
  {fold_T_ErrClass_go(K.ErrClass, (K.ErrAborted{}), (K.ErrAuth{}), (K.ErrRateLimit{}), (K.ErrOther{}), x) == Boxed{x} : Boxed<K.ErrClass>}
def in_fold_T_ErrClass(x):
  match x:
    case K.ErrAborted{}: {==}
    case K.ErrAuth{}: {==}
    case K.ErrRateLimit{}: {==}
    case K.ErrOther{}: {==}

law iso_T_ErrClass_step:
  for -R: Type
  for algs: data_algs(real_ops(), "ErrClass", R, [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}])
  ctors_step(real_ops(), "ErrClass", T_ErrClass{}, R, fold_T_ErrClass(R, algs), [CtorDecl{"ErrAborted", [], "ErrClass"}, CtorDecl{"ErrAuth", [], "ErrClass"}, CtorDecl{"ErrRateLimit", [], "ErrClass"}, CtorDecl{"ErrOther", [], "ErrClass"}], algs, in_T_ErrClass())
def iso_T_ErrClass_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_ErrClass:
  data_iso(real_ops(), spec_datas(), ty_name(T_ErrClass{}), T_ErrClass{}, fold_T_ErrClass, in_T_ErrClass())
def data_iso_T_ErrClass():
  Tuple{iso_T_ErrClass_step, in_fold_T_ErrClass}

def fold_T_HttpMethod_go(-R: Type, -a_0: ctor_alg(real_ops(), "HttpMethod", R, []), -a_1: ctor_alg(real_ops(), "HttpMethod", R, []), -a_2: ctor_alg(real_ops(), "HttpMethod", R, []), -a_3: ctor_alg(real_ops(), "HttpMethod", R, []), x: K.HttpMethod) -> Boxed<R>:
  match x:
    case K.HttpGet{}: Boxed{a_0}
    case K.HttpPost{}: Boxed{a_1}
    case K.HttpDelete{}: Boxed{a_2}
    case K.HttpOther{}: Boxed{a_3}

def fold_T_HttpMethod(-R: Type, algs: data_algs(real_ops(), "HttpMethod", R, [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}]), x: K.HttpMethod) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_HttpMethod_go(R, a_0, a_1, a_2, a_3, x)

def in_T_HttpMethod() -> data_algs(real_ops(), "HttpMethod", K.HttpMethod, [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}]):
  AlgCons{K.HttpGet{}, AlgCons{K.HttpPost{}, AlgCons{K.HttpDelete{}, AlgCons{K.HttpOther{}, AlgNil{}}}}}

law in_fold_T_HttpMethod:
  for x: K.HttpMethod
  {fold_T_HttpMethod_go(K.HttpMethod, (K.HttpGet{}), (K.HttpPost{}), (K.HttpDelete{}), (K.HttpOther{}), x) == Boxed{x} : Boxed<K.HttpMethod>}
def in_fold_T_HttpMethod(x):
  match x:
    case K.HttpGet{}: {==}
    case K.HttpPost{}: {==}
    case K.HttpDelete{}: {==}
    case K.HttpOther{}: {==}

law iso_T_HttpMethod_step:
  for -R: Type
  for algs: data_algs(real_ops(), "HttpMethod", R, [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}])
  ctors_step(real_ops(), "HttpMethod", T_HttpMethod{}, R, fold_T_HttpMethod(R, algs), [CtorDecl{"HttpGet", [], "HttpMethod"}, CtorDecl{"HttpPost", [], "HttpMethod"}, CtorDecl{"HttpDelete", [], "HttpMethod"}, CtorDecl{"HttpOther", [], "HttpMethod"}], algs, in_T_HttpMethod())
def iso_T_HttpMethod_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_HttpMethod:
  data_iso(real_ops(), spec_datas(), ty_name(T_HttpMethod{}), T_HttpMethod{}, fold_T_HttpMethod, in_T_HttpMethod())
def data_iso_T_HttpMethod():
  Tuple{iso_T_HttpMethod_step, in_fold_T_HttpMethod}

def fold_T_HttpRoute_go(-R: Type, -a_0: ctor_alg(real_ops(), "HttpRoute", R, []), -a_1: ctor_alg(real_ops(), "HttpRoute", R, []), -a_2: ctor_alg(real_ops(), "HttpRoute", R, []), -a_3: ctor_alg(real_ops(), "HttpRoute", R, []), -a_4: ctor_alg(real_ops(), "HttpRoute", R, []), -a_5: ctor_alg(real_ops(), "HttpRoute", R, []), -a_6: ctor_alg(real_ops(), "HttpRoute", R, []), -a_7: ctor_alg(real_ops(), "HttpRoute", R, []), -a_8: ctor_alg(real_ops(), "HttpRoute", R, []), -a_9: ctor_alg(real_ops(), "HttpRoute", R, []), -a_10: ctor_alg(real_ops(), "HttpRoute", R, []), -a_11: ctor_alg(real_ops(), "HttpRoute", R, []), x: K.HttpRoute) -> Boxed<R>:
  match x:
    case K.Route404{}: Boxed{a_0}
    case K.Route401{}: Boxed{a_1}
    case K.Route405{}: Boxed{a_2}
    case K.Route204{}: Boxed{a_3}
    case K.Route413{}: Boxed{a_4}
    case K.RouteSilentDrop{}: Boxed{a_5}
    case K.Route400Parse{}: Boxed{a_6}
    case K.Route400Invalid{}: Boxed{a_7}
    case K.Route202Notify{}: Boxed{a_8}
    case K.RouteRpcResult{}: Boxed{a_9}
    case K.RouteRpcToolsCall{}: Boxed{a_10}
    case K.RouteRpcMethodNotFound{}: Boxed{a_11}

def fold_T_HttpRoute(-R: Type, algs: data_algs(real_ops(), "HttpRoute", R, [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}]), x: K.HttpRoute) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgCons{a_8, AlgCons{a_9, AlgCons{a_10, AlgCons{a_11, AlgNil{}}}}}}}}}}}}}: fold_T_HttpRoute_go(R, a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, x)

def in_T_HttpRoute() -> data_algs(real_ops(), "HttpRoute", K.HttpRoute, [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}]):
  AlgCons{K.Route404{}, AlgCons{K.Route401{}, AlgCons{K.Route405{}, AlgCons{K.Route204{}, AlgCons{K.Route413{}, AlgCons{K.RouteSilentDrop{}, AlgCons{K.Route400Parse{}, AlgCons{K.Route400Invalid{}, AlgCons{K.Route202Notify{}, AlgCons{K.RouteRpcResult{}, AlgCons{K.RouteRpcToolsCall{}, AlgCons{K.RouteRpcMethodNotFound{}, AlgNil{}}}}}}}}}}}}}

law in_fold_T_HttpRoute:
  for x: K.HttpRoute
  {fold_T_HttpRoute_go(K.HttpRoute, (K.Route404{}), (K.Route401{}), (K.Route405{}), (K.Route204{}), (K.Route413{}), (K.RouteSilentDrop{}), (K.Route400Parse{}), (K.Route400Invalid{}), (K.Route202Notify{}), (K.RouteRpcResult{}), (K.RouteRpcToolsCall{}), (K.RouteRpcMethodNotFound{}), x) == Boxed{x} : Boxed<K.HttpRoute>}
def in_fold_T_HttpRoute(x):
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

law iso_T_HttpRoute_step:
  for -R: Type
  for algs: data_algs(real_ops(), "HttpRoute", R, [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}])
  ctors_step(real_ops(), "HttpRoute", T_HttpRoute{}, R, fold_T_HttpRoute(R, algs), [CtorDecl{"Route404", [], "HttpRoute"}, CtorDecl{"Route401", [], "HttpRoute"}, CtorDecl{"Route405", [], "HttpRoute"}, CtorDecl{"Route204", [], "HttpRoute"}, CtorDecl{"Route413", [], "HttpRoute"}, CtorDecl{"RouteSilentDrop", [], "HttpRoute"}, CtorDecl{"Route400Parse", [], "HttpRoute"}, CtorDecl{"Route400Invalid", [], "HttpRoute"}, CtorDecl{"Route202Notify", [], "HttpRoute"}, CtorDecl{"RouteRpcResult", [], "HttpRoute"}, CtorDecl{"RouteRpcToolsCall", [], "HttpRoute"}, CtorDecl{"RouteRpcMethodNotFound", [], "HttpRoute"}], algs, in_T_HttpRoute())
def iso_T_HttpRoute_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgCons{a_5, AlgCons{a_6, AlgCons{a_7, AlgCons{a_8, AlgCons{a_9, AlgCons{a_10, AlgCons{a_11, AlgNil{}}}}}}}}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}

law data_iso_T_HttpRoute:
  data_iso(real_ops(), spec_datas(), ty_name(T_HttpRoute{}), T_HttpRoute{}, fold_T_HttpRoute, in_T_HttpRoute())
def data_iso_T_HttpRoute():
  Tuple{iso_T_HttpRoute_step, in_fold_T_HttpRoute}

def fold_T_McpMethod_go(-R: Type, -a_0: ctor_alg(real_ops(), "McpMethod", R, []), -a_1: ctor_alg(real_ops(), "McpMethod", R, []), -a_2: ctor_alg(real_ops(), "McpMethod", R, []), -a_3: ctor_alg(real_ops(), "McpMethod", R, []), -a_4: ctor_alg(real_ops(), "McpMethod", R, []), x: K.McpMethod) -> Boxed<R>:
  match x:
    case K.McpInit{}: Boxed{a_0}
    case K.McpPingOrDiscover{}: Boxed{a_1}
    case K.McpToolsList{}: Boxed{a_2}
    case K.McpToolsCall{}: Boxed{a_3}
    case K.McpUnknown{}: Boxed{a_4}

def fold_T_McpMethod(-R: Type, algs: data_algs(real_ops(), "McpMethod", R, [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}]), x: K.McpMethod) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}: fold_T_McpMethod_go(R, a_0, a_1, a_2, a_3, a_4, x)

def in_T_McpMethod() -> data_algs(real_ops(), "McpMethod", K.McpMethod, [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}]):
  AlgCons{K.McpInit{}, AlgCons{K.McpPingOrDiscover{}, AlgCons{K.McpToolsList{}, AlgCons{K.McpToolsCall{}, AlgCons{K.McpUnknown{}, AlgNil{}}}}}}

law in_fold_T_McpMethod:
  for x: K.McpMethod
  {fold_T_McpMethod_go(K.McpMethod, (K.McpInit{}), (K.McpPingOrDiscover{}), (K.McpToolsList{}), (K.McpToolsCall{}), (K.McpUnknown{}), x) == Boxed{x} : Boxed<K.McpMethod>}
def in_fold_T_McpMethod(x):
  match x:
    case K.McpInit{}: {==}
    case K.McpPingOrDiscover{}: {==}
    case K.McpToolsList{}: {==}
    case K.McpToolsCall{}: {==}
    case K.McpUnknown{}: {==}

law iso_T_McpMethod_step:
  for -R: Type
  for algs: data_algs(real_ops(), "McpMethod", R, [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}])
  ctors_step(real_ops(), "McpMethod", T_McpMethod{}, R, fold_T_McpMethod(R, algs), [CtorDecl{"McpInit", [], "McpMethod"}, CtorDecl{"McpPingOrDiscover", [], "McpMethod"}, CtorDecl{"McpToolsList", [], "McpMethod"}, CtorDecl{"McpToolsCall", [], "McpMethod"}, CtorDecl{"McpUnknown", [], "McpMethod"}], algs, in_T_McpMethod())
def iso_T_McpMethod_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgCons{a_4, AlgNil{}}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}

law data_iso_T_McpMethod:
  data_iso(real_ops(), spec_datas(), ty_name(T_McpMethod{}), T_McpMethod{}, fold_T_McpMethod, in_T_McpMethod())
def data_iso_T_McpMethod():
  Tuple{iso_T_McpMethod_step, in_fold_T_McpMethod}

def fold_T_NoticeAction_go(-R: Type, -a_0: ctor_alg(real_ops(), "NoticeAction", R, []), -a_1: ctor_alg(real_ops(), "NoticeAction", R, []), -a_2: ctor_alg(real_ops(), "NoticeAction", R, []), -a_3: ctor_alg(real_ops(), "NoticeAction", R, []), x: K.NoticeAction) -> Boxed<R>:
  match x:
    case K.NoticeIgnore{}: Boxed{a_0}
    case K.NoticeHold{}: Boxed{a_1}
    case K.NoticeFlush{}: Boxed{a_2}
    case K.NoticeTrigger429{}: Boxed{a_3}

def fold_T_NoticeAction(-R: Type, algs: data_algs(real_ops(), "NoticeAction", R, [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}]), x: K.NoticeAction) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_NoticeAction_go(R, a_0, a_1, a_2, a_3, x)

def in_T_NoticeAction() -> data_algs(real_ops(), "NoticeAction", K.NoticeAction, [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}]):
  AlgCons{K.NoticeIgnore{}, AlgCons{K.NoticeHold{}, AlgCons{K.NoticeFlush{}, AlgCons{K.NoticeTrigger429{}, AlgNil{}}}}}

law in_fold_T_NoticeAction:
  for x: K.NoticeAction
  {fold_T_NoticeAction_go(K.NoticeAction, (K.NoticeIgnore{}), (K.NoticeHold{}), (K.NoticeFlush{}), (K.NoticeTrigger429{}), x) == Boxed{x} : Boxed<K.NoticeAction>}
def in_fold_T_NoticeAction(x):
  match x:
    case K.NoticeIgnore{}: {==}
    case K.NoticeHold{}: {==}
    case K.NoticeFlush{}: {==}
    case K.NoticeTrigger429{}: {==}

law iso_T_NoticeAction_step:
  for -R: Type
  for algs: data_algs(real_ops(), "NoticeAction", R, [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}])
  ctors_step(real_ops(), "NoticeAction", T_NoticeAction{}, R, fold_T_NoticeAction(R, algs), [CtorDecl{"NoticeIgnore", [], "NoticeAction"}, CtorDecl{"NoticeHold", [], "NoticeAction"}, CtorDecl{"NoticeFlush", [], "NoticeAction"}, CtorDecl{"NoticeTrigger429", [], "NoticeAction"}], algs, in_T_NoticeAction())
def iso_T_NoticeAction_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_NoticeAction:
  data_iso(real_ops(), spec_datas(), ty_name(T_NoticeAction{}), T_NoticeAction{}, fold_T_NoticeAction, in_T_NoticeAction())
def data_iso_T_NoticeAction():
  Tuple{iso_T_NoticeAction_step, in_fold_T_NoticeAction}

def fold_T_RpcFrameKind_go(-R: Type, -a_0: ctor_alg(real_ops(), "RpcFrameKind", R, []), -a_1: ctor_alg(real_ops(), "RpcFrameKind", R, []), -a_2: ctor_alg(real_ops(), "RpcFrameKind", R, []), -a_3: ctor_alg(real_ops(), "RpcFrameKind", R, []), x: K.RpcFrameKind) -> Boxed<R>:
  match x:
    case K.FrameIgnore{}: Boxed{a_0}
    case K.FrameMatchResponse{}: Boxed{a_1}
    case K.FrameServerRequest{}: Boxed{a_2}
    case K.FrameNotification{}: Boxed{a_3}

def fold_T_RpcFrameKind(-R: Type, algs: data_algs(real_ops(), "RpcFrameKind", R, [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}]), x: K.RpcFrameKind) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}: fold_T_RpcFrameKind_go(R, a_0, a_1, a_2, a_3, x)

def in_T_RpcFrameKind() -> data_algs(real_ops(), "RpcFrameKind", K.RpcFrameKind, [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}]):
  AlgCons{K.FrameIgnore{}, AlgCons{K.FrameMatchResponse{}, AlgCons{K.FrameServerRequest{}, AlgCons{K.FrameNotification{}, AlgNil{}}}}}

law in_fold_T_RpcFrameKind:
  for x: K.RpcFrameKind
  {fold_T_RpcFrameKind_go(K.RpcFrameKind, (K.FrameIgnore{}), (K.FrameMatchResponse{}), (K.FrameServerRequest{}), (K.FrameNotification{}), x) == Boxed{x} : Boxed<K.RpcFrameKind>}
def in_fold_T_RpcFrameKind(x):
  match x:
    case K.FrameIgnore{}: {==}
    case K.FrameMatchResponse{}: {==}
    case K.FrameServerRequest{}: {==}
    case K.FrameNotification{}: {==}

law iso_T_RpcFrameKind_step:
  for -R: Type
  for algs: data_algs(real_ops(), "RpcFrameKind", R, [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}])
  ctors_step(real_ops(), "RpcFrameKind", T_RpcFrameKind{}, R, fold_T_RpcFrameKind(R, algs), [CtorDecl{"FrameIgnore", [], "RpcFrameKind"}, CtorDecl{"FrameMatchResponse", [], "RpcFrameKind"}, CtorDecl{"FrameServerRequest", [], "RpcFrameKind"}, CtorDecl{"FrameNotification", [], "RpcFrameKind"}], algs, in_T_RpcFrameKind())
def iso_T_RpcFrameKind_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgCons{a_2, AlgCons{a_3, AlgNil{}}}}}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}

law data_iso_T_RpcFrameKind:
  data_iso(real_ops(), spec_datas(), ty_name(T_RpcFrameKind{}), T_RpcFrameKind{}, fold_T_RpcFrameKind, in_T_RpcFrameKind())
def data_iso_T_RpcFrameKind():
  Tuple{iso_T_RpcFrameKind_step, in_fold_T_RpcFrameKind}

def fold_T_SubAppendVerdict_go(-R: Type, -a_0: ctor_alg(real_ops(), "SubAppendVerdict", R, []), -a_1: ctor_alg(real_ops(), "SubAppendVerdict", R, []), x: K.SubAppendVerdict) -> Boxed<R>:
  match x:
    case K.SubAccept{}: Boxed{a_0}
    case K.SubOverflowCancel{}: Boxed{a_1}

def fold_T_SubAppendVerdict(-R: Type, algs: data_algs(real_ops(), "SubAppendVerdict", R, [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}]), x: K.SubAppendVerdict) -> Boxed<R>:
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}: fold_T_SubAppendVerdict_go(R, a_0, a_1, x)

def in_T_SubAppendVerdict() -> data_algs(real_ops(), "SubAppendVerdict", K.SubAppendVerdict, [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}]):
  AlgCons{K.SubAccept{}, AlgCons{K.SubOverflowCancel{}, AlgNil{}}}

law in_fold_T_SubAppendVerdict:
  for x: K.SubAppendVerdict
  {fold_T_SubAppendVerdict_go(K.SubAppendVerdict, (K.SubAccept{}), (K.SubOverflowCancel{}), x) == Boxed{x} : Boxed<K.SubAppendVerdict>}
def in_fold_T_SubAppendVerdict(x):
  match x:
    case K.SubAccept{}: {==}
    case K.SubOverflowCancel{}: {==}

law iso_T_SubAppendVerdict_step:
  for -R: Type
  for algs: data_algs(real_ops(), "SubAppendVerdict", R, [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}])
  ctors_step(real_ops(), "SubAppendVerdict", T_SubAppendVerdict{}, R, fold_T_SubAppendVerdict(R, algs), [CtorDecl{"SubAccept", [], "SubAppendVerdict"}, CtorDecl{"SubOverflowCancel", [], "SubAppendVerdict"}], algs, in_T_SubAppendVerdict())
def iso_T_SubAppendVerdict_step(R, algs):
  match algs:
    case AlgCons{a_0, AlgCons{a_1, AlgNil{}}}:
      Tuple{{==}, Tuple{{==}, Unit{}}}

law data_iso_T_SubAppendVerdict:
  data_iso(real_ops(), spec_datas(), ty_name(T_SubAppendVerdict{}), T_SubAppendVerdict{}, fold_T_SubAppendVerdict, in_T_SubAppendVerdict())
def data_iso_T_SubAppendVerdict():
  Tuple{iso_T_SubAppendVerdict_step, in_fold_T_SubAppendVerdict}


# ---------------------------------------------------------------------------
# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.
# ---------------------------------------------------------------------------
# --- aborted_dominates_all_errors ---
def rt_aborted_dominates_all_errors() -> RtLaw:
  RtLaw{"aborted_dominates_all_errors", None{}, LFor{["is_auth", "is_rl"], "Bool", LClaim{CEq{Ap{Ap{Ap{Nm{"classify_error"}, Nm{"true"}}, Nm{"is_auth"}}, Nm{"is_rl"}}, Nm{"ErrAborted"}}}}}

law text_rt_aborted_dominates_all_errors:
  {show_rt(rt_aborted_dominates_all_errors()) == law_text(laws_in(laws_rt()), "aborted_dominates_all_errors") : String}
def text_rt_aborted_dominates_all_errors():
  {==}

law reads_rt_aborted_dominates_all_errors:
  {is_rt_law(rt_aborted_dominates_all_errors()) == True{} : Bool}
def reads_rt_aborted_dominates_all_errors():
  {==}

def bend_aborted_dominates_all_errors() -> BendLaw:
  BendLaw{"aborted_dominates_all_errors", BLawForVal{BQ1{}, "is_auth", "Bool", BLawForVal{BQ1{}, "is_rl", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_error", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"is_auth"}, BTOne{Sp{1n}, BVar{"is_rl"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ErrAborted", BTNil{}}, Sp{1n}, Sp{1n}, "K.ErrClass", Em{}}}}}}

law text_bend_aborted_dominates_all_errors:
  {show_bend(bend_aborted_dominates_all_errors()) == "law aborted_dominates_all_errors:\n  for is_auth: Bool\n  for is_rl: Bool\n  {K.classify_error(True{}, is_auth, is_rl) == K.ErrAborted{} : K.ErrClass}" : String}
def text_bend_aborted_dominates_all_errors():
  {==}

law reads_bend_aborted_dominates_all_errors:
  {is_bend_law(bend_aborted_dominates_all_errors()) == True{} : Bool}
def reads_bend_aborted_dominates_all_errors():
  {==}

law from_rattle_aborted_dominates_all_errors:
  for +ops: Ops
  for proved: says_rt(ops, rt_aborted_dominates_all_errors(), Nil{}, True{})
  says_bend(ops, bend_aborted_dominates_all_errors(), False{})
def from_rattle_aborted_dominates_all_errors(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => proved(v0, v1)

law to_rattle_aborted_dominates_all_errors:
  for +ops: Ops
  for given: says_bend(ops, bend_aborted_dominates_all_errors(), True{})
  says_rt(ops, rt_aborted_dominates_all_errors(), Nil{}, False{})
def to_rattle_aborted_dominates_all_errors(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => given(v0, v1)

law real_from_rattle_aborted_dominates_all_errors:
  for proved: says_rt(real_ops(), rt_aborted_dominates_all_errors(), Nil{}, True{})
  for is_auth: Bool
  for is_rl: Bool
  {K.classify_error(True{}, is_auth, is_rl) == K.ErrAborted{} : K.ErrClass}
def real_from_rattle_aborted_dominates_all_errors(proved, is_auth, is_rl):
  from_rattle_aborted_dominates_all_errors(real_ops(), proved, is_auth, is_rl)

law real_to_rattle_aborted_dominates_all_errors:
  for given: @is_auth: Bool -> @is_rl: Bool -> {K.classify_error(True{}, is_auth, is_rl) == K.ErrAborted{} : K.ErrClass}
  says_rt(real_ops(), rt_aborted_dominates_all_errors(), Nil{}, False{})
def real_to_rattle_aborted_dominates_all_errors(given):
  to_rattle_aborted_dominates_all_errors(real_ops(), is_auth => is_rl => given(is_auth, is_rl))

# --- auth_dominates_rate_limit_and_other ---
def rt_auth_dominates_rate_limit_and_other() -> RtLaw:
  RtLaw{"auth_dominates_rate_limit_and_other", None{}, LFor{["is_rl"], "Bool", LClaim{CEq{Ap{Ap{Ap{Nm{"classify_error"}, Nm{"false"}}, Nm{"true"}}, Nm{"is_rl"}}, Nm{"ErrAuth"}}}}}

law text_rt_auth_dominates_rate_limit_and_other:
  {show_rt(rt_auth_dominates_rate_limit_and_other()) == law_text(laws_in(laws_rt()), "auth_dominates_rate_limit_and_other") : String}
def text_rt_auth_dominates_rate_limit_and_other():
  {==}

law reads_rt_auth_dominates_rate_limit_and_other:
  {is_rt_law(rt_auth_dominates_rate_limit_and_other()) == True{} : Bool}
def reads_rt_auth_dominates_rate_limit_and_other():
  {==}

def bend_auth_dominates_rate_limit_and_other() -> BendLaw:
  BendLaw{"auth_dominates_rate_limit_and_other", BLawForVal{BQ1{}, "is_rl", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_error", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTOne{Sp{1n}, BVar{"is_rl"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ErrAuth", BTNil{}}, Sp{1n}, Sp{1n}, "K.ErrClass", Em{}}}}}

law text_bend_auth_dominates_rate_limit_and_other:
  {show_bend(bend_auth_dominates_rate_limit_and_other()) == "law auth_dominates_rate_limit_and_other:\n  for is_rl: Bool\n  {K.classify_error(False{}, True{}, is_rl) == K.ErrAuth{} : K.ErrClass}" : String}
def text_bend_auth_dominates_rate_limit_and_other():
  {==}

law reads_bend_auth_dominates_rate_limit_and_other:
  {is_bend_law(bend_auth_dominates_rate_limit_and_other()) == True{} : Bool}
def reads_bend_auth_dominates_rate_limit_and_other():
  {==}

law from_rattle_auth_dominates_rate_limit_and_other:
  for +ops: Ops
  for proved: says_rt(ops, rt_auth_dominates_rate_limit_and_other(), Nil{}, True{})
  says_bend(ops, bend_auth_dominates_rate_limit_and_other(), False{})
def from_rattle_auth_dominates_rate_limit_and_other(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_auth_dominates_rate_limit_and_other:
  for +ops: Ops
  for given: says_bend(ops, bend_auth_dominates_rate_limit_and_other(), True{})
  says_rt(ops, rt_auth_dominates_rate_limit_and_other(), Nil{}, False{})
def to_rattle_auth_dominates_rate_limit_and_other(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_auth_dominates_rate_limit_and_other:
  for proved: says_rt(real_ops(), rt_auth_dominates_rate_limit_and_other(), Nil{}, True{})
  for is_rl: Bool
  {K.classify_error(False{}, True{}, is_rl) == K.ErrAuth{} : K.ErrClass}
def real_from_rattle_auth_dominates_rate_limit_and_other(proved, is_rl):
  from_rattle_auth_dominates_rate_limit_and_other(real_ops(), proved, is_rl)

law real_to_rattle_auth_dominates_rate_limit_and_other:
  for given: @is_rl: Bool -> {K.classify_error(False{}, True{}, is_rl) == K.ErrAuth{} : K.ErrClass}
  says_rt(real_ops(), rt_auth_dominates_rate_limit_and_other(), Nil{}, False{})
def real_to_rattle_auth_dominates_rate_limit_and_other(given):
  to_rattle_auth_dominates_rate_limit_and_other(real_ops(), is_rl => given(is_rl))

# --- rate_limit_when_no_abort_or_auth ---
def rt_rate_limit_when_no_abort_or_auth() -> RtLaw:
  RtLaw{"rate_limit_when_no_abort_or_auth", None{}, LClaim{CEq{Ap{Ap{Ap{Nm{"classify_error"}, Nm{"false"}}, Nm{"false"}}, Nm{"true"}}, Nm{"ErrRateLimit"}}}}

law text_rt_rate_limit_when_no_abort_or_auth:
  {show_rt(rt_rate_limit_when_no_abort_or_auth()) == law_text(laws_in(laws_rt()), "rate_limit_when_no_abort_or_auth") : String}
def text_rt_rate_limit_when_no_abort_or_auth():
  {==}

law reads_rt_rate_limit_when_no_abort_or_auth:
  {is_rt_law(rt_rate_limit_when_no_abort_or_auth()) == True{} : Bool}
def reads_rt_rate_limit_when_no_abort_or_auth():
  {==}

def bend_rate_limit_when_no_abort_or_auth() -> BendLaw:
  BendLaw{"rate_limit_when_no_abort_or_auth", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_error", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BCon{"True", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ErrRateLimit", BTNil{}}, Sp{1n}, Sp{1n}, "K.ErrClass", Em{}}}}

law text_bend_rate_limit_when_no_abort_or_auth:
  {show_bend(bend_rate_limit_when_no_abort_or_auth()) == "law rate_limit_when_no_abort_or_auth:\n  {K.classify_error(False{}, False{}, True{}) == K.ErrRateLimit{} : K.ErrClass}" : String}
def text_bend_rate_limit_when_no_abort_or_auth():
  {==}

law reads_bend_rate_limit_when_no_abort_or_auth:
  {is_bend_law(bend_rate_limit_when_no_abort_or_auth()) == True{} : Bool}
def reads_bend_rate_limit_when_no_abort_or_auth():
  {==}

law from_rattle_rate_limit_when_no_abort_or_auth:
  for +ops: Ops
  for proved: says_rt(ops, rt_rate_limit_when_no_abort_or_auth(), Nil{}, True{})
  says_bend(ops, bend_rate_limit_when_no_abort_or_auth(), False{})
def from_rattle_rate_limit_when_no_abort_or_auth(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_rate_limit_when_no_abort_or_auth:
  for +ops: Ops
  for given: says_bend(ops, bend_rate_limit_when_no_abort_or_auth(), True{})
  says_rt(ops, rt_rate_limit_when_no_abort_or_auth(), Nil{}, False{})
def to_rattle_rate_limit_when_no_abort_or_auth(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_rate_limit_when_no_abort_or_auth:
  for proved: says_rt(real_ops(), rt_rate_limit_when_no_abort_or_auth(), Nil{}, True{})
  {K.classify_error(False{}, False{}, True{}) == K.ErrRateLimit{} : K.ErrClass}
def real_from_rattle_rate_limit_when_no_abort_or_auth(proved):
  from_rattle_rate_limit_when_no_abort_or_auth(real_ops(), proved)

law real_to_rattle_rate_limit_when_no_abort_or_auth:
  for given: {K.classify_error(False{}, False{}, True{}) == K.ErrRateLimit{} : K.ErrClass}
  says_rt(real_ops(), rt_rate_limit_when_no_abort_or_auth(), Nil{}, False{})
def real_to_rattle_rate_limit_when_no_abort_or_auth(given):
  to_rattle_rate_limit_when_no_abort_or_auth(real_ops(), given)

# --- other_when_no_flags ---
def rt_other_when_no_flags() -> RtLaw:
  RtLaw{"other_when_no_flags", None{}, LClaim{CEq{Ap{Ap{Ap{Nm{"classify_error"}, Nm{"false"}}, Nm{"false"}}, Nm{"false"}}, Nm{"ErrOther"}}}}

law text_rt_other_when_no_flags:
  {show_rt(rt_other_when_no_flags()) == law_text(laws_in(laws_rt()), "other_when_no_flags") : String}
def text_rt_other_when_no_flags():
  {==}

law reads_rt_other_when_no_flags:
  {is_rt_law(rt_other_when_no_flags()) == True{} : Bool}
def reads_rt_other_when_no_flags():
  {==}

def bend_other_when_no_flags() -> BendLaw:
  BendLaw{"other_when_no_flags", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_error", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.ErrOther", BTNil{}}, Sp{1n}, Sp{1n}, "K.ErrClass", Em{}}}}

law text_bend_other_when_no_flags:
  {show_bend(bend_other_when_no_flags()) == "law other_when_no_flags:\n  {K.classify_error(False{}, False{}, False{}) == K.ErrOther{} : K.ErrClass}" : String}
def text_bend_other_when_no_flags():
  {==}

law reads_bend_other_when_no_flags:
  {is_bend_law(bend_other_when_no_flags()) == True{} : Bool}
def reads_bend_other_when_no_flags():
  {==}

law from_rattle_other_when_no_flags:
  for +ops: Ops
  for proved: says_rt(ops, rt_other_when_no_flags(), Nil{}, True{})
  says_bend(ops, bend_other_when_no_flags(), False{})
def from_rattle_other_when_no_flags(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_other_when_no_flags:
  for +ops: Ops
  for given: says_bend(ops, bend_other_when_no_flags(), True{})
  says_rt(ops, rt_other_when_no_flags(), Nil{}, False{})
def to_rattle_other_when_no_flags(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_other_when_no_flags:
  for proved: says_rt(real_ops(), rt_other_when_no_flags(), Nil{}, True{})
  {K.classify_error(False{}, False{}, False{}) == K.ErrOther{} : K.ErrClass}
def real_from_rattle_other_when_no_flags(proved):
  from_rattle_other_when_no_flags(real_ops(), proved)

law real_to_rattle_other_when_no_flags:
  for given: {K.classify_error(False{}, False{}, False{}) == K.ErrOther{} : K.ErrClass}
  says_rt(real_ops(), rt_other_when_no_flags(), Nil{}, False{})
def real_to_rattle_other_when_no_flags(given):
  to_rattle_other_when_no_flags(real_ops(), given)

# --- auth_never_keeps_conversation ---
def rt_auth_never_keeps_conversation() -> RtLaw:
  RtLaw{"auth_never_keeps_conversation", None{}, LClaim{CEq{Ap{Nm{"keep_conversation_on_error"}, Nm{"ErrAuth"}}, Nm{"false"}}}}

law text_rt_auth_never_keeps_conversation:
  {show_rt(rt_auth_never_keeps_conversation()) == law_text(laws_in(laws_rt()), "auth_never_keeps_conversation") : String}
def text_rt_auth_never_keeps_conversation():
  {==}

law reads_rt_auth_never_keeps_conversation:
  {is_rt_law(rt_auth_never_keeps_conversation()) == True{} : Bool}
def reads_rt_auth_never_keeps_conversation():
  {==}

def bend_auth_never_keeps_conversation() -> BendLaw:
  BendLaw{"auth_never_keeps_conversation", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.keep_conversation_on_error", [], BTOne{Em{}, BCon{"K.ErrAuth", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_auth_never_keeps_conversation:
  {show_bend(bend_auth_never_keeps_conversation()) == "law auth_never_keeps_conversation:\n  {K.keep_conversation_on_error(K.ErrAuth{}) == False{} : Bool}" : String}
def text_bend_auth_never_keeps_conversation():
  {==}

law reads_bend_auth_never_keeps_conversation:
  {is_bend_law(bend_auth_never_keeps_conversation()) == True{} : Bool}
def reads_bend_auth_never_keeps_conversation():
  {==}

law from_rattle_auth_never_keeps_conversation:
  for +ops: Ops
  for proved: says_rt(ops, rt_auth_never_keeps_conversation(), Nil{}, True{})
  says_bend(ops, bend_auth_never_keeps_conversation(), False{})
def from_rattle_auth_never_keeps_conversation(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_auth_never_keeps_conversation:
  for +ops: Ops
  for given: says_bend(ops, bend_auth_never_keeps_conversation(), True{})
  says_rt(ops, rt_auth_never_keeps_conversation(), Nil{}, False{})
def to_rattle_auth_never_keeps_conversation(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_auth_never_keeps_conversation:
  for proved: says_rt(real_ops(), rt_auth_never_keeps_conversation(), Nil{}, True{})
  {K.keep_conversation_on_error(K.ErrAuth{}) == False{} : Bool}
def real_from_rattle_auth_never_keeps_conversation(proved):
  from_rattle_auth_never_keeps_conversation(real_ops(), proved)

law real_to_rattle_auth_never_keeps_conversation:
  for given: {K.keep_conversation_on_error(K.ErrAuth{}) == False{} : Bool}
  says_rt(real_ops(), rt_auth_never_keeps_conversation(), Nil{}, False{})
def real_to_rattle_auth_never_keeps_conversation(given):
  to_rattle_auth_never_keeps_conversation(real_ops(), given)

# --- other_never_keeps_conversation ---
def rt_other_never_keeps_conversation() -> RtLaw:
  RtLaw{"other_never_keeps_conversation", None{}, LClaim{CEq{Ap{Nm{"keep_conversation_on_error"}, Nm{"ErrOther"}}, Nm{"false"}}}}

law text_rt_other_never_keeps_conversation:
  {show_rt(rt_other_never_keeps_conversation()) == law_text(laws_in(laws_rt()), "other_never_keeps_conversation") : String}
def text_rt_other_never_keeps_conversation():
  {==}

law reads_rt_other_never_keeps_conversation:
  {is_rt_law(rt_other_never_keeps_conversation()) == True{} : Bool}
def reads_rt_other_never_keeps_conversation():
  {==}

def bend_other_never_keeps_conversation() -> BendLaw:
  BendLaw{"other_never_keeps_conversation", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.keep_conversation_on_error", [], BTOne{Em{}, BCon{"K.ErrOther", BTNil{}}}}, Sp{1n}, Sp{1n}, BCon{"False", BTNil{}}, Sp{1n}, Sp{1n}, "Bool", Em{}}}}

law text_bend_other_never_keeps_conversation:
  {show_bend(bend_other_never_keeps_conversation()) == "law other_never_keeps_conversation:\n  {K.keep_conversation_on_error(K.ErrOther{}) == False{} : Bool}" : String}
def text_bend_other_never_keeps_conversation():
  {==}

law reads_bend_other_never_keeps_conversation:
  {is_bend_law(bend_other_never_keeps_conversation()) == True{} : Bool}
def reads_bend_other_never_keeps_conversation():
  {==}

law from_rattle_other_never_keeps_conversation:
  for +ops: Ops
  for proved: says_rt(ops, rt_other_never_keeps_conversation(), Nil{}, True{})
  says_bend(ops, bend_other_never_keeps_conversation(), False{})
def from_rattle_other_never_keeps_conversation(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          proved

law to_rattle_other_never_keeps_conversation:
  for +ops: Ops
  for given: says_bend(ops, bend_other_never_keeps_conversation(), True{})
  says_rt(ops, rt_other_never_keeps_conversation(), Nil{}, False{})
def to_rattle_other_never_keeps_conversation(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          given

law real_from_rattle_other_never_keeps_conversation:
  for proved: says_rt(real_ops(), rt_other_never_keeps_conversation(), Nil{}, True{})
  {K.keep_conversation_on_error(K.ErrOther{}) == False{} : Bool}
def real_from_rattle_other_never_keeps_conversation(proved):
  from_rattle_other_never_keeps_conversation(real_ops(), proved)

law real_to_rattle_other_never_keeps_conversation:
  for given: {K.keep_conversation_on_error(K.ErrOther{}) == False{} : Bool}
  says_rt(real_ops(), rt_other_never_keeps_conversation(), Nil{}, False{})
def real_to_rattle_other_never_keeps_conversation(given):
  to_rattle_other_never_keeps_conversation(real_ops(), given)

# --- quota_hit_always_triggers_429 ---
def rt_quota_hit_always_triggers_429() -> RtLaw:
  RtLaw{"quota_hit_always_triggers_429", None{}, LFor{["has_held", "is_prefix"], "Bool", LFor{["next_len", "max_len"], "ℕ", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"step_notice"}, Nm{"has_held"}}, Nm{"is_prefix"}}, Nm{"true"}}, Nm{"next_len"}}, Nm{"max_len"}}, Nm{"NoticeTrigger429"}}}}}}

law text_rt_quota_hit_always_triggers_429:
  {show_rt(rt_quota_hit_always_triggers_429()) == law_text(laws_in(laws_rt()), "quota_hit_always_triggers_429") : String}
def text_rt_quota_hit_always_triggers_429():
  {==}

law reads_rt_quota_hit_always_triggers_429:
  {is_rt_law(rt_quota_hit_always_triggers_429()) == True{} : Bool}
def reads_rt_quota_hit_always_triggers_429():
  {==}

def bend_quota_hit_always_triggers_429() -> BendLaw:
  BendLaw{"quota_hit_always_triggers_429", BLawForVal{BQ1{}, "has_held", "Bool", BLawForVal{BQ1{}, "is_prefix", "Bool", BLawForVal{BQ1{}, "next_len", "Nat", BLawForVal{BQ1{}, "max_len", "Nat", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.step_notice", [], BTMore{Em{}, BVar{"has_held"}, BTMore{Sp{1n}, BVar{"is_prefix"}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BVar{"next_len"}, BTOne{Sp{1n}, BVar{"max_len"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.NoticeTrigger429", BTNil{}}, Sp{1n}, Sp{1n}, "K.NoticeAction", Em{}}}}}}}}

law text_bend_quota_hit_always_triggers_429:
  {show_bend(bend_quota_hit_always_triggers_429()) == "law quota_hit_always_triggers_429:\n  for has_held: Bool\n  for is_prefix: Bool\n  for next_len: Nat\n  for max_len: Nat\n  {K.step_notice(has_held, is_prefix, True{}, next_len, max_len) == K.NoticeTrigger429{} : K.NoticeAction}" : String}
def text_bend_quota_hit_always_triggers_429():
  {==}

law reads_bend_quota_hit_always_triggers_429:
  {is_bend_law(bend_quota_hit_always_triggers_429()) == True{} : Bool}
def reads_bend_quota_hit_always_triggers_429():
  {==}

law from_rattle_quota_hit_always_triggers_429:
  for +ops: Ops
  for proved: says_rt(ops, rt_quota_hit_always_triggers_429(), Nil{}, True{})
  says_bend(ops, bend_quota_hit_always_triggers_429(), False{})
def from_rattle_quota_hit_always_triggers_429(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_quota_hit_always_triggers_429:
  for +ops: Ops
  for given: says_bend(ops, bend_quota_hit_always_triggers_429(), True{})
  says_rt(ops, rt_quota_hit_always_triggers_429(), Nil{}, False{})
def to_rattle_quota_hit_always_triggers_429(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_quota_hit_always_triggers_429:
  for proved: says_rt(real_ops(), rt_quota_hit_always_triggers_429(), Nil{}, True{})
  for has_held: Bool
  for is_prefix: Bool
  for next_len: Nat
  for max_len: Nat
  {K.step_notice(has_held, is_prefix, True{}, next_len, max_len) == K.NoticeTrigger429{} : K.NoticeAction}
def real_from_rattle_quota_hit_always_triggers_429(proved, has_held, is_prefix, next_len, max_len):
  from_rattle_quota_hit_always_triggers_429(real_ops(), proved, has_held, is_prefix, next_len, max_len)

law real_to_rattle_quota_hit_always_triggers_429:
  for given: @has_held: Bool -> @is_prefix: Bool -> @next_len: Nat -> @max_len: Nat -> {K.step_notice(has_held, is_prefix, True{}, next_len, max_len) == K.NoticeTrigger429{} : K.NoticeAction}
  says_rt(real_ops(), rt_quota_hit_always_triggers_429(), Nil{}, False{})
def real_to_rattle_quota_hit_always_triggers_429(given):
  to_rattle_quota_hit_always_triggers_429(real_ops(), has_held => is_prefix => next_len => max_len => given(has_held, is_prefix, next_len, max_len))

# --- overlong_notice_never_held ---
def rt_overlong_notice_never_held() -> RtLaw:
  RtLaw{"overlong_notice_never_held", None{}, LFor{["has_held", "is_prefix"], "Bool", LFor{["max_len", "excess"], "ℕ", LClaim{CNe{Ap{Ap{Ap{Ap{Ap{Nm{"step_notice"}, Nm{"has_held"}}, Nm{"is_prefix"}}, Nm{"false"}}, Pa{Op{"+", Nm{"max_len"}, Pa{Op{"+", Nu{"1"}, Nm{"excess"}}}}}}, Nm{"max_len"}}, Nm{"NoticeHold"}}}}}}

law text_rt_overlong_notice_never_held:
  {show_rt(rt_overlong_notice_never_held()) == law_text(laws_in(laws_rt()), "overlong_notice_never_held") : String}
def text_rt_overlong_notice_never_held():
  {==}

law reads_rt_overlong_notice_never_held:
  {is_rt_law(rt_overlong_notice_never_held()) == True{} : Bool}
def reads_rt_overlong_notice_never_held():
  {==}

def bend_overlong_notice_never_held() -> BendLaw:
  BendLaw{"overlong_notice_never_held", BLawForVal{BQ1{}, "has_held", "Bool", BLawForVal{BQ1{}, "is_prefix", "Bool", BLawForVal{BQ2{}, "max_len", "Nat", BLawForVal{BQ1{}, "excess", "Nat", BLawEnd{Sp{2n}, BPNe{Em{}, BCall{"K.step_notice", [], BTMore{Em{}, BVar{"has_held"}, BTMore{Sp{1n}, BVar{"is_prefix"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"max_len"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"excess"}}}}}}}, BTOne{Sp{1n}, BVar{"max_len"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.NoticeHold", BTNil{}}, Sp{1n}, Sp{1n}, "K.NoticeAction", Em{}}}}}}}}

law text_bend_overlong_notice_never_held:
  {show_bend(bend_overlong_notice_never_held()) == "law overlong_notice_never_held:\n  for has_held: Bool\n  for is_prefix: Bool\n  for +max_len: Nat\n  for excess: Nat\n  {K.step_notice(has_held, is_prefix, False{}, Nat.add(max_len, Nat.add(1n, excess)), max_len) != K.NoticeHold{} : K.NoticeAction}" : String}
def text_bend_overlong_notice_never_held():
  {==}

law reads_bend_overlong_notice_never_held:
  {is_bend_law(bend_overlong_notice_never_held()) == True{} : Bool}
def reads_bend_overlong_notice_never_held():
  {==}

law from_rattle_overlong_notice_never_held:
  for +ops: Ops
  for proved: says_rt(ops, rt_overlong_notice_never_held(), Nil{}, True{})
  says_bend(ops, bend_overlong_notice_never_held(), False{})
def from_rattle_overlong_notice_never_held(ops, proved):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _}:
          v0 => v1 => v2 => v3 => proved(v0, v1, v2, v3)

law to_rattle_overlong_notice_never_held:
  for +ops: Ops
  for given: says_bend(ops, bend_overlong_notice_never_held(), True{})
  says_rt(ops, rt_overlong_notice_never_held(), Nil{}, False{})
def to_rattle_overlong_notice_never_held(ops, given):
  match ops:
    case Ops{g0, _, g2}:
      match g0 g2:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG2{_, _}:
          v0 => v1 => v2 => v3 => given(v0, v1, v2, v3)

law real_from_rattle_overlong_notice_never_held:
  for proved: says_rt(real_ops(), rt_overlong_notice_never_held(), Nil{}, True{})
  for has_held: Bool
  for is_prefix: Bool
  for +max_len: Nat
  for excess: Nat
  {K.step_notice(has_held, is_prefix, False{}, Nat.add(max_len, Nat.add(1n, excess)), max_len) != K.NoticeHold{} : K.NoticeAction}
def real_from_rattle_overlong_notice_never_held(proved, has_held, is_prefix, max_len, excess):
  from_rattle_overlong_notice_never_held(real_ops(), proved, has_held, is_prefix, max_len, excess)

law real_to_rattle_overlong_notice_never_held:
  for given: @has_held: Bool -> @is_prefix: Bool -> @+max_len: Nat -> @excess: Nat -> {K.step_notice(has_held, is_prefix, False{}, Nat.add(max_len, Nat.add(1n, excess)), max_len) != K.NoticeHold{} : K.NoticeAction}
  says_rt(real_ops(), rt_overlong_notice_never_held(), Nil{}, False{})
def real_to_rattle_overlong_notice_never_held(given):
  to_rattle_overlong_notice_never_held(real_ops(), has_held => is_prefix => max_len => excess => given(has_held, is_prefix, max_len, excess))

# --- wrong_path_always_404 ---
def rt_wrong_path_always_404() -> RtLaw:
  RtLaw{"wrong_path_always_404", None{}, LFor{["auth_pre"], "Bool", LFor{["m"], "HttpMethod", LFor{["bs"], "BodyReadStatus", LFor{["auth_post", "json_ok", "rpc_valid", "has_id"], "Bool", LFor{["mm"], "McpMethod", LFor{["tn_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_http"}, Nm{"false"}}, Nm{"auth_pre"}}, Nm{"m"}}, Nm{"bs"}}, Nm{"auth_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mm"}}, Nm{"tn_ok"}}, Nm{"Route404"}}}}}}}}}}

law text_rt_wrong_path_always_404:
  {show_rt(rt_wrong_path_always_404()) == law_text(laws_in(laws_rt()), "wrong_path_always_404") : String}
def text_rt_wrong_path_always_404():
  {==}

law reads_rt_wrong_path_always_404:
  {is_rt_law(rt_wrong_path_always_404()) == True{} : Bool}
def reads_rt_wrong_path_always_404():
  {==}

def bend_wrong_path_always_404() -> BendLaw:
  BendLaw{"wrong_path_always_404", BLawForVal{BQ1{}, "auth_pre", "Bool", BLawForVal{BQ1{}, "m", "K.HttpMethod", BLawForVal{BQ1{}, "bs", "K.BodyReadStatus", BLawForVal{BQ1{}, "auth_post", "Bool", BLawForVal{BQ1{}, "json_ok", "Bool", BLawForVal{BQ1{}, "rpc_valid", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "mm", "K.McpMethod", BLawForVal{BQ1{}, "tn_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.route_bridge_http", [], BTMore{Em{}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"auth_pre"}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"bs"}, BTMore{Sp{1n}, BVar{"auth_post"}, BTMore{Sp{1n}, BVar{"json_ok"}, BTMore{Sp{1n}, BVar{"rpc_valid"}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BVar{"mm"}, BTOne{Sp{1n}, BVar{"tn_ok"}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Route404", BTNil{}}, Sp{1n}, Sp{1n}, "K.HttpRoute", Em{}}}}}}}}}}}}}

law text_bend_wrong_path_always_404:
  {show_bend(bend_wrong_path_always_404()) == "law wrong_path_always_404:\n  for auth_pre: Bool\n  for m: K.HttpMethod\n  for bs: K.BodyReadStatus\n  for auth_post: Bool\n  for json_ok: Bool\n  for rpc_valid: Bool\n  for has_id: Bool\n  for mm: K.McpMethod\n  for tn_ok: Bool\n  {K.route_bridge_http(False{}, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route404{} : K.HttpRoute}" : String}
def text_bend_wrong_path_always_404():
  {==}

law reads_bend_wrong_path_always_404:
  {is_bend_law(bend_wrong_path_always_404()) == True{} : Bool}
def reads_bend_wrong_path_always_404():
  {==}

law from_rattle_wrong_path_always_404:
  for +ops: Ops
  for proved: says_rt(ops, rt_wrong_path_always_404(), Nil{}, True{})
  says_bend(ops, bend_wrong_path_always_404(), False{})
def from_rattle_wrong_path_always_404(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => proved(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law to_rattle_wrong_path_always_404:
  for +ops: Ops
  for given: says_bend(ops, bend_wrong_path_always_404(), True{})
  says_rt(ops, rt_wrong_path_always_404(), Nil{}, False{})
def to_rattle_wrong_path_always_404(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => v8 => given(v0, v1, v2, v3, v4, v5, v6, v7, v8)

law real_from_rattle_wrong_path_always_404:
  for proved: says_rt(real_ops(), rt_wrong_path_always_404(), Nil{}, True{})
  for auth_pre: Bool
  for m: K.HttpMethod
  for bs: K.BodyReadStatus
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(False{}, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route404{} : K.HttpRoute}
def real_from_rattle_wrong_path_always_404(proved, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  from_rattle_wrong_path_always_404(real_ops(), proved, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok)

law real_to_rattle_wrong_path_always_404:
  for given: @auth_pre: Bool -> @m: K.HttpMethod -> @bs: K.BodyReadStatus -> @auth_post: Bool -> @json_ok: Bool -> @rpc_valid: Bool -> @has_id: Bool -> @mm: K.McpMethod -> @tn_ok: Bool -> {K.route_bridge_http(False{}, auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route404{} : K.HttpRoute}
  says_rt(real_ops(), rt_wrong_path_always_404(), Nil{}, False{})
def real_to_rattle_wrong_path_always_404(given):
  to_rattle_wrong_path_always_404(real_ops(), auth_pre => m => bs => auth_post => json_ok => rpc_valid => has_id => mm => tn_ok => given(auth_pre, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok))

# --- unauthed_pre_always_401 ---
def rt_unauthed_pre_always_401() -> RtLaw:
  RtLaw{"unauthed_pre_always_401", None{}, LFor{["m"], "HttpMethod", LFor{["bs"], "BodyReadStatus", LFor{["auth_post", "json_ok", "rpc_valid", "has_id"], "Bool", LFor{["mm"], "McpMethod", LFor{["tn_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_http"}, Nm{"true"}}, Nm{"false"}}, Nm{"m"}}, Nm{"bs"}}, Nm{"auth_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mm"}}, Nm{"tn_ok"}}, Nm{"Route401"}}}}}}}}}

law text_rt_unauthed_pre_always_401:
  {show_rt(rt_unauthed_pre_always_401()) == law_text(laws_in(laws_rt()), "unauthed_pre_always_401") : String}
def text_rt_unauthed_pre_always_401():
  {==}

law reads_rt_unauthed_pre_always_401:
  {is_rt_law(rt_unauthed_pre_always_401()) == True{} : Bool}
def reads_rt_unauthed_pre_always_401():
  {==}

def bend_unauthed_pre_always_401() -> BendLaw:
  BendLaw{"unauthed_pre_always_401", BLawForVal{BQ1{}, "m", "K.HttpMethod", BLawForVal{BQ1{}, "bs", "K.BodyReadStatus", BLawForVal{BQ1{}, "auth_post", "Bool", BLawForVal{BQ1{}, "json_ok", "Bool", BLawForVal{BQ1{}, "rpc_valid", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "mm", "K.McpMethod", BLawForVal{BQ1{}, "tn_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.route_bridge_http", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"m"}, BTMore{Sp{1n}, BVar{"bs"}, BTMore{Sp{1n}, BVar{"auth_post"}, BTMore{Sp{1n}, BVar{"json_ok"}, BTMore{Sp{1n}, BVar{"rpc_valid"}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BVar{"mm"}, BTOne{Sp{1n}, BVar{"tn_ok"}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Route401", BTNil{}}, Sp{1n}, Sp{1n}, "K.HttpRoute", Em{}}}}}}}}}}}}

law text_bend_unauthed_pre_always_401:
  {show_bend(bend_unauthed_pre_always_401()) == "law unauthed_pre_always_401:\n  for m: K.HttpMethod\n  for bs: K.BodyReadStatus\n  for auth_post: Bool\n  for json_ok: Bool\n  for rpc_valid: Bool\n  for has_id: Bool\n  for mm: K.McpMethod\n  for tn_ok: Bool\n  {K.route_bridge_http(True{}, False{}, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}" : String}
def text_bend_unauthed_pre_always_401():
  {==}

law reads_bend_unauthed_pre_always_401:
  {is_bend_law(bend_unauthed_pre_always_401()) == True{} : Bool}
def reads_bend_unauthed_pre_always_401():
  {==}

law from_rattle_unauthed_pre_always_401:
  for +ops: Ops
  for proved: says_rt(ops, rt_unauthed_pre_always_401(), Nil{}, True{})
  says_bend(ops, bend_unauthed_pre_always_401(), False{})
def from_rattle_unauthed_pre_always_401(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => proved(v0, v1, v2, v3, v4, v5, v6, v7)

law to_rattle_unauthed_pre_always_401:
  for +ops: Ops
  for given: says_bend(ops, bend_unauthed_pre_always_401(), True{})
  says_rt(ops, rt_unauthed_pre_always_401(), Nil{}, False{})
def to_rattle_unauthed_pre_always_401(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => v6 => v7 => given(v0, v1, v2, v3, v4, v5, v6, v7)

law real_from_rattle_unauthed_pre_always_401:
  for proved: says_rt(real_ops(), rt_unauthed_pre_always_401(), Nil{}, True{})
  for m: K.HttpMethod
  for bs: K.BodyReadStatus
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, False{}, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}
def real_from_rattle_unauthed_pre_always_401(proved, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  from_rattle_unauthed_pre_always_401(real_ops(), proved, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok)

law real_to_rattle_unauthed_pre_always_401:
  for given: @m: K.HttpMethod -> @bs: K.BodyReadStatus -> @auth_post: Bool -> @json_ok: Bool -> @rpc_valid: Bool -> @has_id: Bool -> @mm: K.McpMethod -> @tn_ok: Bool -> {K.route_bridge_http(True{}, False{}, m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}
  says_rt(real_ops(), rt_unauthed_pre_always_401(), Nil{}, False{})
def real_to_rattle_unauthed_pre_always_401(given):
  to_rattle_unauthed_pre_always_401(real_ops(), m => bs => auth_post => json_ok => rpc_valid => has_id => mm => tn_ok => given(m, bs, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok))

# --- unauthed_post_always_401 ---
def rt_unauthed_post_always_401() -> RtLaw:
  RtLaw{"unauthed_post_always_401", None{}, LFor{["json_ok", "rpc_valid", "has_id"], "Bool", LFor{["mm"], "McpMethod", LFor{["tn_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_http"}, Nm{"true"}}, Nm{"true"}}, Nm{"HttpPost"}}, Nm{"BodyOk"}}, Nm{"false"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mm"}}, Nm{"tn_ok"}}, Nm{"Route401"}}}}}}}

law text_rt_unauthed_post_always_401:
  {show_rt(rt_unauthed_post_always_401()) == law_text(laws_in(laws_rt()), "unauthed_post_always_401") : String}
def text_rt_unauthed_post_always_401():
  {==}

law reads_rt_unauthed_post_always_401:
  {is_rt_law(rt_unauthed_post_always_401()) == True{} : Bool}
def reads_rt_unauthed_post_always_401():
  {==}

def bend_unauthed_post_always_401() -> BendLaw:
  BendLaw{"unauthed_post_always_401", BLawForVal{BQ1{}, "json_ok", "Bool", BLawForVal{BQ1{}, "rpc_valid", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "mm", "K.McpMethod", BLawForVal{BQ1{}, "tn_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.route_bridge_http", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"K.HttpPost", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BodyOk", BTNil{}}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"json_ok"}, BTMore{Sp{1n}, BVar{"rpc_valid"}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BVar{"mm"}, BTOne{Sp{1n}, BVar{"tn_ok"}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Route401", BTNil{}}, Sp{1n}, Sp{1n}, "K.HttpRoute", Em{}}}}}}}}}

law text_bend_unauthed_post_always_401:
  {show_bend(bend_unauthed_post_always_401()) == "law unauthed_post_always_401:\n  for json_ok: Bool\n  for rpc_valid: Bool\n  for has_id: Bool\n  for mm: K.McpMethod\n  for tn_ok: Bool\n  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyOk{}, False{}, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}" : String}
def text_bend_unauthed_post_always_401():
  {==}

law reads_bend_unauthed_post_always_401:
  {is_bend_law(bend_unauthed_post_always_401()) == True{} : Bool}
def reads_bend_unauthed_post_always_401():
  {==}

law from_rattle_unauthed_post_always_401:
  for +ops: Ops
  for proved: says_rt(ops, rt_unauthed_post_always_401(), Nil{}, True{})
  says_bend(ops, bend_unauthed_post_always_401(), False{})
def from_rattle_unauthed_post_always_401(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_unauthed_post_always_401:
  for +ops: Ops
  for given: says_bend(ops, bend_unauthed_post_always_401(), True{})
  says_rt(ops, rt_unauthed_post_always_401(), Nil{}, False{})
def to_rattle_unauthed_post_always_401(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_unauthed_post_always_401:
  for proved: says_rt(real_ops(), rt_unauthed_post_always_401(), Nil{}, True{})
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyOk{}, False{}, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}
def real_from_rattle_unauthed_post_always_401(proved, json_ok, rpc_valid, has_id, mm, tn_ok):
  from_rattle_unauthed_post_always_401(real_ops(), proved, json_ok, rpc_valid, has_id, mm, tn_ok)

law real_to_rattle_unauthed_post_always_401:
  for given: @json_ok: Bool -> @rpc_valid: Bool -> @has_id: Bool -> @mm: K.McpMethod -> @tn_ok: Bool -> {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyOk{}, False{}, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route401{} : K.HttpRoute}
  says_rt(real_ops(), rt_unauthed_post_always_401(), Nil{}, False{})
def real_to_rattle_unauthed_post_always_401(given):
  to_rattle_unauthed_post_always_401(real_ops(), json_ok => rpc_valid => has_id => mm => tn_ok => given(json_ok, rpc_valid, has_id, mm, tn_ok))

# --- body_too_large_returns_413 ---
def rt_body_too_large_returns_413() -> RtLaw:
  RtLaw{"body_too_large_returns_413", None{}, LFor{["auth_post", "json_ok", "rpc_valid", "has_id"], "Bool", LFor{["mm"], "McpMethod", LFor{["tn_ok"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Ap{Nm{"route_bridge_http"}, Nm{"true"}}, Nm{"true"}}, Nm{"HttpPost"}}, Nm{"BodyTooLarge"}}, Nm{"auth_post"}}, Nm{"json_ok"}}, Nm{"rpc_valid"}}, Nm{"has_id"}}, Nm{"mm"}}, Nm{"tn_ok"}}, Nm{"Route413"}}}}}}}

law text_rt_body_too_large_returns_413:
  {show_rt(rt_body_too_large_returns_413()) == law_text(laws_in(laws_rt()), "body_too_large_returns_413") : String}
def text_rt_body_too_large_returns_413():
  {==}

law reads_rt_body_too_large_returns_413:
  {is_rt_law(rt_body_too_large_returns_413()) == True{} : Bool}
def reads_rt_body_too_large_returns_413():
  {==}

def bend_body_too_large_returns_413() -> BendLaw:
  BendLaw{"body_too_large_returns_413", BLawForVal{BQ1{}, "auth_post", "Bool", BLawForVal{BQ1{}, "json_ok", "Bool", BLawForVal{BQ1{}, "rpc_valid", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "mm", "K.McpMethod", BLawForVal{BQ1{}, "tn_ok", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.route_bridge_http", [], BTMore{Em{}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"True", BTNil{}}, BTMore{Sp{1n}, BCon{"K.HttpPost", BTNil{}}, BTMore{Sp{1n}, BCon{"K.BodyTooLarge", BTNil{}}, BTMore{Sp{1n}, BVar{"auth_post"}, BTMore{Sp{1n}, BVar{"json_ok"}, BTMore{Sp{1n}, BVar{"rpc_valid"}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BVar{"mm"}, BTOne{Sp{1n}, BVar{"tn_ok"}}}}}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.Route413", BTNil{}}, Sp{1n}, Sp{1n}, "K.HttpRoute", Em{}}}}}}}}}}

law text_bend_body_too_large_returns_413:
  {show_bend(bend_body_too_large_returns_413()) == "law body_too_large_returns_413:\n  for auth_post: Bool\n  for json_ok: Bool\n  for rpc_valid: Bool\n  for has_id: Bool\n  for mm: K.McpMethod\n  for tn_ok: Bool\n  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyTooLarge{}, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route413{} : K.HttpRoute}" : String}
def text_bend_body_too_large_returns_413():
  {==}

law reads_bend_body_too_large_returns_413:
  {is_bend_law(bend_body_too_large_returns_413()) == True{} : Bool}
def reads_bend_body_too_large_returns_413():
  {==}

law from_rattle_body_too_large_returns_413:
  for +ops: Ops
  for proved: says_rt(ops, rt_body_too_large_returns_413(), Nil{}, True{})
  says_bend(ops, bend_body_too_large_returns_413(), False{})
def from_rattle_body_too_large_returns_413(ops, proved):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => proved(v0, v1, v2, v3, v4, v5)

law to_rattle_body_too_large_returns_413:
  for +ops: Ops
  for given: says_bend(ops, bend_body_too_large_returns_413(), True{})
  says_rt(ops, rt_body_too_large_returns_413(), Nil{}, False{})
def to_rattle_body_too_large_returns_413(ops, given):
  match ops:
    case Ops{_, _, g2}:
      match g2:
        case OpsG2{_, _}:
          v0 => v1 => v2 => v3 => v4 => v5 => given(v0, v1, v2, v3, v4, v5)

law real_from_rattle_body_too_large_returns_413:
  for proved: says_rt(real_ops(), rt_body_too_large_returns_413(), Nil{}, True{})
  for auth_post: Bool
  for json_ok: Bool
  for rpc_valid: Bool
  for has_id: Bool
  for mm: K.McpMethod
  for tn_ok: Bool
  {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyTooLarge{}, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route413{} : K.HttpRoute}
def real_from_rattle_body_too_large_returns_413(proved, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok):
  from_rattle_body_too_large_returns_413(real_ops(), proved, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok)

law real_to_rattle_body_too_large_returns_413:
  for given: @auth_post: Bool -> @json_ok: Bool -> @rpc_valid: Bool -> @has_id: Bool -> @mm: K.McpMethod -> @tn_ok: Bool -> {K.route_bridge_http(True{}, True{}, K.HttpPost{}, K.BodyTooLarge{}, auth_post, json_ok, rpc_valid, has_id, mm, tn_ok) == K.Route413{} : K.HttpRoute}
  says_rt(real_ops(), rt_body_too_large_returns_413(), Nil{}, False{})
def real_to_rattle_body_too_large_returns_413(given):
  to_rattle_body_too_large_returns_413(real_ops(), auth_post => json_ok => rpc_valid => has_id => mm => tn_ok => given(auth_post, json_ok, rpc_valid, has_id, mm, tn_ok))

# --- non_int_id_never_matches_response ---
def rt_non_int_id_never_matches_response() -> RtLaw:
  RtLaw{"non_int_id_never_matches_response", None{}, LFor{["is_obj", "has_id", "matches"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"classify_jsonrpc_frame"}, Nm{"is_obj"}}, Nm{"false"}}, Nm{"has_id"}}, Nm{"false"}}, Nm{"matches"}}, Nm{"FrameIgnore"}}}}}

law text_rt_non_int_id_never_matches_response:
  {show_rt(rt_non_int_id_never_matches_response()) == law_text(laws_in(laws_rt()), "non_int_id_never_matches_response") : String}
def text_rt_non_int_id_never_matches_response():
  {==}

law reads_rt_non_int_id_never_matches_response:
  {is_rt_law(rt_non_int_id_never_matches_response()) == True{} : Bool}
def reads_rt_non_int_id_never_matches_response():
  {==}

def bend_non_int_id_never_matches_response() -> BendLaw:
  BendLaw{"non_int_id_never_matches_response", BLawForVal{BQ1{}, "is_obj", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "matches", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_jsonrpc_frame", [], BTMore{Em{}, BVar{"is_obj"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTOne{Sp{1n}, BVar{"matches"}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.FrameIgnore", BTNil{}}, Sp{1n}, Sp{1n}, "K.RpcFrameKind", Em{}}}}}}}

law text_bend_non_int_id_never_matches_response:
  {show_bend(bend_non_int_id_never_matches_response()) == "law non_int_id_never_matches_response:\n  for is_obj: Bool\n  for has_id: Bool\n  for matches: Bool\n  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, False{}, matches) == K.FrameIgnore{} : K.RpcFrameKind}" : String}
def text_bend_non_int_id_never_matches_response():
  {==}

law reads_bend_non_int_id_never_matches_response:
  {is_bend_law(bend_non_int_id_never_matches_response()) == True{} : Bool}
def reads_bend_non_int_id_never_matches_response():
  {==}

law from_rattle_non_int_id_never_matches_response:
  for +ops: Ops
  for proved: says_rt(ops, rt_non_int_id_never_matches_response(), Nil{}, True{})
  says_bend(ops, bend_non_int_id_never_matches_response(), False{})
def from_rattle_non_int_id_never_matches_response(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_non_int_id_never_matches_response:
  for +ops: Ops
  for given: says_bend(ops, bend_non_int_id_never_matches_response(), True{})
  says_rt(ops, rt_non_int_id_never_matches_response(), Nil{}, False{})
def to_rattle_non_int_id_never_matches_response(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_non_int_id_never_matches_response:
  for proved: says_rt(real_ops(), rt_non_int_id_never_matches_response(), Nil{}, True{})
  for is_obj: Bool
  for has_id: Bool
  for matches: Bool
  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, False{}, matches) == K.FrameIgnore{} : K.RpcFrameKind}
def real_from_rattle_non_int_id_never_matches_response(proved, is_obj, has_id, matches):
  from_rattle_non_int_id_never_matches_response(real_ops(), proved, is_obj, has_id, matches)

law real_to_rattle_non_int_id_never_matches_response:
  for given: @is_obj: Bool -> @has_id: Bool -> @matches: Bool -> {K.classify_jsonrpc_frame(is_obj, False{}, has_id, False{}, matches) == K.FrameIgnore{} : K.RpcFrameKind}
  says_rt(real_ops(), rt_non_int_id_never_matches_response(), Nil{}, False{})
def real_to_rattle_non_int_id_never_matches_response(given):
  to_rattle_non_int_id_never_matches_response(real_ops(), is_obj => has_id => matches => given(is_obj, has_id, matches))

# --- unmatched_id_never_matches_response ---
def rt_unmatched_id_never_matches_response() -> RtLaw:
  RtLaw{"unmatched_id_never_matches_response", None{}, LFor{["is_obj", "has_id", "safe_int"], "Bool", LClaim{CEq{Ap{Ap{Ap{Ap{Ap{Nm{"classify_jsonrpc_frame"}, Nm{"is_obj"}}, Nm{"false"}}, Nm{"has_id"}}, Nm{"safe_int"}}, Nm{"false"}}, Nm{"FrameIgnore"}}}}}

law text_rt_unmatched_id_never_matches_response:
  {show_rt(rt_unmatched_id_never_matches_response()) == law_text(laws_in(laws_rt()), "unmatched_id_never_matches_response") : String}
def text_rt_unmatched_id_never_matches_response():
  {==}

law reads_rt_unmatched_id_never_matches_response:
  {is_rt_law(rt_unmatched_id_never_matches_response()) == True{} : Bool}
def reads_rt_unmatched_id_never_matches_response():
  {==}

def bend_unmatched_id_never_matches_response() -> BendLaw:
  BendLaw{"unmatched_id_never_matches_response", BLawForVal{BQ1{}, "is_obj", "Bool", BLawForVal{BQ1{}, "has_id", "Bool", BLawForVal{BQ1{}, "safe_int", "Bool", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.classify_jsonrpc_frame", [], BTMore{Em{}, BVar{"is_obj"}, BTMore{Sp{1n}, BCon{"False", BTNil{}}, BTMore{Sp{1n}, BVar{"has_id"}, BTMore{Sp{1n}, BVar{"safe_int"}, BTOne{Sp{1n}, BCon{"False", BTNil{}}}}}}}}, Sp{1n}, Sp{1n}, BCon{"K.FrameIgnore", BTNil{}}, Sp{1n}, Sp{1n}, "K.RpcFrameKind", Em{}}}}}}}

law text_bend_unmatched_id_never_matches_response:
  {show_bend(bend_unmatched_id_never_matches_response()) == "law unmatched_id_never_matches_response:\n  for is_obj: Bool\n  for has_id: Bool\n  for safe_int: Bool\n  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, safe_int, False{}) == K.FrameIgnore{} : K.RpcFrameKind}" : String}
def text_bend_unmatched_id_never_matches_response():
  {==}

law reads_bend_unmatched_id_never_matches_response:
  {is_bend_law(bend_unmatched_id_never_matches_response()) == True{} : Bool}
def reads_bend_unmatched_id_never_matches_response():
  {==}

law from_rattle_unmatched_id_never_matches_response:
  for +ops: Ops
  for proved: says_rt(ops, rt_unmatched_id_never_matches_response(), Nil{}, True{})
  says_bend(ops, bend_unmatched_id_never_matches_response(), False{})
def from_rattle_unmatched_id_never_matches_response(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => proved(v0, v1, v2)

law to_rattle_unmatched_id_never_matches_response:
  for +ops: Ops
  for given: says_bend(ops, bend_unmatched_id_never_matches_response(), True{})
  says_rt(ops, rt_unmatched_id_never_matches_response(), Nil{}, False{})
def to_rattle_unmatched_id_never_matches_response(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => given(v0, v1, v2)

law real_from_rattle_unmatched_id_never_matches_response:
  for proved: says_rt(real_ops(), rt_unmatched_id_never_matches_response(), Nil{}, True{})
  for is_obj: Bool
  for has_id: Bool
  for safe_int: Bool
  {K.classify_jsonrpc_frame(is_obj, False{}, has_id, safe_int, False{}) == K.FrameIgnore{} : K.RpcFrameKind}
def real_from_rattle_unmatched_id_never_matches_response(proved, is_obj, has_id, safe_int):
  from_rattle_unmatched_id_never_matches_response(real_ops(), proved, is_obj, has_id, safe_int)

law real_to_rattle_unmatched_id_never_matches_response:
  for given: @is_obj: Bool -> @has_id: Bool -> @safe_int: Bool -> {K.classify_jsonrpc_frame(is_obj, False{}, has_id, safe_int, False{}) == K.FrameIgnore{} : K.RpcFrameKind}
  says_rt(real_ops(), rt_unmatched_id_never_matches_response(), Nil{}, False{})
def real_to_rattle_unmatched_id_never_matches_response(given):
  to_rattle_unmatched_id_never_matches_response(real_ops(), is_obj => has_id => safe_int => given(is_obj, has_id, safe_int))

# --- stdin_error_always_closes ---
def rt_stdin_error_always_closes() -> RtLaw:
  RtLaw{"stdin_error_always_closes", None{}, LFor{["st"], "ClientTransportState", LClaim{CEq{Ap{Nm{"on_stdin_error"}, Nm{"st"}}, Nm{"ConnClosed"}}}}}

law text_rt_stdin_error_always_closes:
  {show_rt(rt_stdin_error_always_closes()) == law_text(laws_in(laws_rt()), "stdin_error_always_closes") : String}
def text_rt_stdin_error_always_closes():
  {==}

law reads_rt_stdin_error_always_closes:
  {is_rt_law(rt_stdin_error_always_closes()) == True{} : Bool}
def reads_rt_stdin_error_always_closes():
  {==}

def bend_stdin_error_always_closes() -> BendLaw:
  BendLaw{"stdin_error_always_closes", BLawForVal{BQ1{}, "st", "K.ClientTransportState", BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.on_stdin_error", [], BTOne{Em{}, BVar{"st"}}}, Sp{1n}, Sp{1n}, BCon{"K.ConnClosed", BTNil{}}, Sp{1n}, Sp{1n}, "K.ClientTransportState", Em{}}}}}

law text_bend_stdin_error_always_closes:
  {show_bend(bend_stdin_error_always_closes()) == "law stdin_error_always_closes:\n  for st: K.ClientTransportState\n  {K.on_stdin_error(st) == K.ConnClosed{} : K.ClientTransportState}" : String}
def text_bend_stdin_error_always_closes():
  {==}

law reads_bend_stdin_error_always_closes:
  {is_bend_law(bend_stdin_error_always_closes()) == True{} : Bool}
def reads_bend_stdin_error_always_closes():
  {==}

law from_rattle_stdin_error_always_closes:
  for +ops: Ops
  for proved: says_rt(ops, rt_stdin_error_always_closes(), Nil{}, True{})
  says_bend(ops, bend_stdin_error_always_closes(), False{})
def from_rattle_stdin_error_always_closes(ops, proved):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => proved(v0)

law to_rattle_stdin_error_always_closes:
  for +ops: Ops
  for given: says_bend(ops, bend_stdin_error_always_closes(), True{})
  says_rt(ops, rt_stdin_error_always_closes(), Nil{}, False{})
def to_rattle_stdin_error_always_closes(ops, given):
  match ops:
    case Ops{_, g1, _}:
      match g1:
        case OpsG1{_, _, _, _, _, _, _, _}:
          v0 => given(v0)

law real_from_rattle_stdin_error_always_closes:
  for proved: says_rt(real_ops(), rt_stdin_error_always_closes(), Nil{}, True{})
  for st: K.ClientTransportState
  {K.on_stdin_error(st) == K.ConnClosed{} : K.ClientTransportState}
def real_from_rattle_stdin_error_always_closes(proved, st):
  from_rattle_stdin_error_always_closes(real_ops(), proved, st)

law real_to_rattle_stdin_error_always_closes:
  for given: @st: K.ClientTransportState -> {K.on_stdin_error(st) == K.ConnClosed{} : K.ClientTransportState}
  says_rt(real_ops(), rt_stdin_error_always_closes(), Nil{}, False{})
def real_to_rattle_stdin_error_always_closes(given):
  to_rattle_stdin_error_always_closes(real_ops(), st => given(st))

# --- sub_append_never_exceeds_max ---
def rt_sub_append_never_exceeds_max() -> RtLaw:
  RtLaw{"sub_append_never_exceeds_max", None{}, LFor{["cur_len", "add_len", "max_len", "excess"], "ℕ", LCond{CEq{Pa{Op{"+", Nm{"cur_len"}, Nm{"add_len"}}}, Pa{Op{"+", Nm{"max_len"}, Pa{Op{"+", Nu{"1"}, Nm{"excess"}}}}}}, LClaim{CEq{Ap{Ap{Ap{Nm{"check_sub_output_append"}, Nm{"cur_len"}}, Nm{"add_len"}}, Nm{"max_len"}}, Nm{"SubOverflowCancel"}}}}}}

law text_rt_sub_append_never_exceeds_max:
  {show_rt(rt_sub_append_never_exceeds_max()) == law_text(laws_in(laws_rt()), "sub_append_never_exceeds_max") : String}
def text_rt_sub_append_never_exceeds_max():
  {==}

law reads_rt_sub_append_never_exceeds_max:
  {is_rt_law(rt_sub_append_never_exceeds_max()) == True{} : Bool}
def reads_rt_sub_append_never_exceeds_max():
  {==}

def bend_sub_append_never_exceeds_max() -> BendLaw:
  BendLaw{"sub_append_never_exceeds_max", BLawForVal{BQ1{}, "cur_len", "Nat", BLawForVal{BQ1{}, "add_len", "Nat", BLawForVal{BQ2{}, "max_len", "Nat", BLawForVal{BQ1{}, "excess", "Nat", BLawForProp{BQ1{}, "e", BPEq{Em{}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"cur_len"}, BTOne{Sp{1n}, BVar{"add_len"}}}}, Sp{1n}, Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BVar{"max_len"}, BTOne{Sp{1n}, BCall{"Nat.add", [], BTMore{Em{}, BNat{"1"}, BTOne{Sp{1n}, BVar{"excess"}}}}}}}, Sp{1n}, Sp{1n}, "Nat", Em{}}, BLawEnd{Sp{2n}, BPEq{Em{}, BCall{"K.check_sub_output_append", [], BTMore{Em{}, BVar{"cur_len"}, BTMore{Sp{1n}, BVar{"add_len"}, BTOne{Sp{1n}, BVar{"max_len"}}}}}, Sp{1n}, Sp{1n}, BCon{"K.SubOverflowCancel", BTNil{}}, Sp{1n}, Sp{1n}, "K.SubAppendVerdict", Em{}}}}}}}}}

law text_bend_sub_append_never_exceeds_max:
  {show_bend(bend_sub_append_never_exceeds_max()) == "law sub_append_never_exceeds_max:\n  for cur_len: Nat\n  for add_len: Nat\n  for +max_len: Nat\n  for excess: Nat\n  for e: {Nat.add(cur_len, add_len) == Nat.add(max_len, Nat.add(1n, excess)) : Nat}\n  {K.check_sub_output_append(cur_len, add_len, max_len) == K.SubOverflowCancel{} : K.SubAppendVerdict}" : String}
def text_bend_sub_append_never_exceeds_max():
  {==}

law reads_bend_sub_append_never_exceeds_max:
  {is_bend_law(bend_sub_append_never_exceeds_max()) == True{} : Bool}
def reads_bend_sub_append_never_exceeds_max():
  {==}

law from_rattle_sub_append_never_exceeds_max:
  for +ops: Ops
  for proved: says_rt(ops, rt_sub_append_never_exceeds_max(), Nil{}, True{})
  says_bend(ops, bend_sub_append_never_exceeds_max(), False{})
def from_rattle_sub_append_never_exceeds_max(ops, proved):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => proved(v0, v1, v2, v3, v4)

law to_rattle_sub_append_never_exceeds_max:
  for +ops: Ops
  for given: says_bend(ops, bend_sub_append_never_exceeds_max(), True{})
  says_rt(ops, rt_sub_append_never_exceeds_max(), Nil{}, False{})
def to_rattle_sub_append_never_exceeds_max(ops, given):
  match ops:
    case Ops{g0, g1, _}:
      match g0 g1:
        case OpsG0{_, _, _, _, _, _, _, _} OpsG1{_, _, _, _, _, _, _, _}:
          v0 => v1 => v2 => v3 => v4 => given(v0, v1, v2, v3, v4)

law real_from_rattle_sub_append_never_exceeds_max:
  for proved: says_rt(real_ops(), rt_sub_append_never_exceeds_max(), Nil{}, True{})
  for cur_len: Nat
  for add_len: Nat
  for +max_len: Nat
  for excess: Nat
  for e: {Nat.add(cur_len, add_len) == Nat.add(max_len, Nat.add(1n, excess)) : Nat}
  {K.check_sub_output_append(cur_len, add_len, max_len) == K.SubOverflowCancel{} : K.SubAppendVerdict}
def real_from_rattle_sub_append_never_exceeds_max(proved, cur_len, add_len, max_len, excess, e):
  from_rattle_sub_append_never_exceeds_max(real_ops(), proved, cur_len, add_len, max_len, excess, e)

law real_to_rattle_sub_append_never_exceeds_max:
  for given: @cur_len: Nat -> @add_len: Nat -> @+max_len: Nat -> @excess: Nat -> @e: {Nat.add(cur_len, add_len) == Nat.add(max_len, Nat.add(1n, excess)) : Nat} -> {K.check_sub_output_append(cur_len, add_len, max_len) == K.SubOverflowCancel{} : K.SubAppendVerdict}
  says_rt(real_ops(), rt_sub_append_never_exceeds_max(), Nil{}, False{})
def real_to_rattle_sub_append_never_exceeds_max(given):
  to_rattle_sub_append_never_exceeds_max(real_ops(), cur_len => add_len => max_len => excess => e => given(cur_len, add_len, max_len, excess, e))

