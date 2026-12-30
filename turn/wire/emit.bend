import Base
import ./kernel.bend as K

def bit(n: Nat, place: Nat) -> Bool:
  Nat.is_eq(Nat.mod(Nat.div(n, place), 2n), 1n)

def boolean(b: Bool) -> String:
  match b:
    case True{}: "true"
    case False{}: "false"

def row(+n: Nat) -> String:
  boolean(K.bridge(bit(n, 8n), bit(n, 4n), bit(n, 2n), bit(n, 1n)))

def main() -> IO(Unit):
  IO.print(List.show(~&2, ~Nat, ~(x => row(x)), List.range(16n)))
