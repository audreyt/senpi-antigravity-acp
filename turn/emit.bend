import Base
import ./kernel.bend as K

# Exhaust the finite input space in lexicographic order, first argument high.
def bit(n: Nat, place: Nat) -> Bool:
  Nat.is_eq(Nat.mod(Nat.div(n, place), 2n), 1n)

def boolean(b: Bool) -> String:
  match b:
    case True{}: "true"
    case False{}: "false"

def route(+n: Nat) -> String:
  boolean(K.route(bit(n, 8n), bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def plan(+n: Nat) -> String:
  Nat.show(K.plan(bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def accept(+n: Nat) -> String:
  boolean(K.accept(bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def fault(+n: Nat) -> String:
  Nat.show(K.fault(bit(n, 4n), bit(n, 2n), bit(n, 1n)))

def boundary(+n: Nat) -> String:
  Nat.show(K.boundary(bit(n, 8n), bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def claim(+n: Nat) -> String:
  boolean(K.claim(bit(n, 8n), bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def merge(+n: Nat) -> String:
  Nat.show(K.merge(bit(n, 2n), bit(n, 1n)))
def table(~f: Nat -> String, count: Nat) -> String:
  List.show(~&2, ~Nat, ~f, List.range(count))

def main() -> IO(Unit):
  a = "{\"route\":" ++ table(~(x => route(x)), 16n) ++ ",\"plan\":" ++ table(~(x => plan(x)), 8n)
  b = ",\"accept\":" ++ table(~(x => accept(x)), 8n) ++ ",\"fault\":" ++ table(~(x => fault(x)), 8n)
  c = ",\"boundary\":" ++ table(~(x => boundary(x)), 16n) ++ ",\"claim\":" ++ table(~(x => claim(x)), 16n)
  d = ",\"merge\":" ++ table(~(x => merge(x)), 4n)
  e = ",\"cap\":" ++ table(~(x => Nat.show(Nat.mul(K.cap(bit(x, 1n)), 1024n))), 2n)
  IO.print(a ++ b ++ c ++ d ++ e ++ "}")
