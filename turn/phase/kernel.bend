import Base

# 0 idle, 1 active, 2 parked, 3 closed, 4 invalid; events start, park, result, finish, close.
def step(st: Nat, event: Nat) -> Nat:
  match event:
    case 0n:
      Bool.pick(Nat, Nat.is_eq(st, 0n), 1n, 4n)
    case 1n:
      Bool.pick(Nat, Nat.is_eq(st, 1n), 2n, 4n)
    case 2n:
      Bool.pick(Nat, Nat.is_eq(st, 2n), 1n, 4n)
    case 3n:
      Bool.pick(Nat, Nat.is_eq(st, 1n), 0n, 4n)
    case 4n:
      3n
    case 5n+_:
      4n
