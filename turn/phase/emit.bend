import Base
import ./kernel.bend as K

def row(+n: Nat) -> String:
  List.show(~&2, ~Nat, ~Nat.show, [K.step(n, 0n), K.step(n, 1n), K.step(n, 2n), K.step(n, 3n), K.step(n, 4n)])

def main() -> IO(Unit):
  IO.print(List.show(~&2, ~Nat, ~(x => row(x)), List.range(4n)))
