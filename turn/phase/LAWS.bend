import Base
import ./kernel.bend as K

law begin:
  {K.step(0n, 0n) == 1n : Nat}
law one_prompt:
  {K.step(1n, 0n) == 4n : Nat}
law park:
  {K.step(1n, 1n) == 2n : Nat}
law deliver_once:
  {K.step(2n, 2n) == 1n : Nat}
law no_second_result:
  {K.step(1n, 2n) == 4n : Nat}
law done:
  {K.step(1n, 3n) == 0n : Nat}
law no_early_finish:
  {K.step(2n, 3n) == 4n : Nat}
law cancel:
  for st: Nat
  {K.step(st, 4n) == 3n : Nat}
law closed:
  {K.step(3n, 0n) == 4n : Nat}
law invalid:
  for st: Nat
  for more: Nat
  {K.step(st, Nat.add(5n, more)) == 4n : Nat}
