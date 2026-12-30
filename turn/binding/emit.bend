import Base
import ./kernel.bend as K

def bit(n: Nat, place: Nat) -> Bool:
  Nat.is_eq(Nat.mod(Nat.div(n, place), 2n), 1n)

def boolean(b: Bool) -> String:
  match b:
    case True{}: "true"
    case False{}: "false"

def agree(+n: Nat) -> String:
  boolean(K.agree(bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def binds(+n: Nat) -> String:
  boolean(K.binds(bit(n, 4n), bit(n, 2n), bit(n, 1n)))
def release(+n: Nat) -> String:
  boolean(K.release(bit(n, 8n), bit(n, 4n), bit(n, 2n), bit(n, 1n)))

def main() -> IO(Unit):
  a = "{\"agree\":" ++ List.show(~&2, ~Nat, ~(x => agree(x)), List.range(8n))
  b = ",\"binds\":" ++ List.show(~&2, ~Nat, ~(x => binds(x)), List.range(8n))
  c = ",\"release\":" ++ List.show(~&2, ~Nat, ~(x => release(x)), List.range(16n))
  IO.print(a ++ b ++ c ++ "}")
