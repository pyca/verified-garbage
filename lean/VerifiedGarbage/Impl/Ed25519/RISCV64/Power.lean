module

public import VerifiedGarbage.Impl.Ed25519.RISCV64.Field
public import VerifiedGarbage.Spec.X25519

/-! A fixed addition chain shared by inversion and square-root recovery, on
RISC-V, as on PPC64LE (`Impl/Ed25519/PPC64LE/Power.lean`). -/

@[expose] public section

namespace VG.Impl.Ed25519.RISCV64
open VG.RISCV64

def mulP (o a b : Slot) : Prog isa := mul (offset o) (offset a) (offset b)

/-- `a` squared `n` times into `o`, the squarings after the first in a loop
counted by `t1`, which the inlined products do not write. -/
def sqn (o a : Slot) (n : Nat) : Prog isa :=
  .seq (mulP o a a) <|
  .seq (.block [.li .t1 ((n - 1 : Nat) : Int)]) <|
    .loop (.seq (mulP o o o) (.block [.addi .t1 .t1 (-1)])) (.nonzero .t1)

/-- Slot `o` squared in place `t1` times (`t1 ≥ 1`), the squarings in a loop
counted by `t1`, which the inlined products do not write. -/
def sqLoop (o : Slot) : Prog isa :=
  .loop (.seq (mulP o o o) (.block [.addi .t1 .t1 (-1)])) (.nonzero .t1)

/-- `vg_gf25519_r32_sq16` and `vg_gf25519_r32_sq17`: slot `o` squared in
place `a1` times, the working space in `a3`. The loop starts 16 bytes in
(`align 4`), on a fixed offset of the function's 64-byte line. -/
def sqFn (o : Slot) : Prog isa := .seq (.block [.logicImm .or .t1 .a1 0, .align 4]) (sqLoop o)

/-- A call of `sqFn o`, `n` squarings (the count in `a1`: a call may change
`t0`–`t6`). -/
def sqCall (o : Slot) (n : Nat) : Prog isa :=
  .seq (.block [.li .a1 n]) (.call s!"vg_gf25519_r32_sq{o.val}" (sqFn o))

/-- Slot `a` copied to slot `o`, then squared there `n` times. -/
def sqnC (o a : Slot) (n : Nat) : Prog isa := .seq (.block (copyField o a)) (sqCall o n)

/-- From z in slot 2, leave z^(2^250 - 1) in slot 15 and z^11 in slot 14,
using slots 16 and 17: its squarings by the two loops of `sqFn`, the others
inlined. -/
def chain250 : Prog isa :=
  .seq (mulP 14 2 2) <|
  .seq (mulP 15 14 14) <| .seq (mulP 15 15 15) <|
  .seq (mulP 15 2 15) <| .seq (mulP 14 14 15) <|
  .seq (mulP 16 14 14) <| .seq (mulP 15 15 16) <|
  .seq (sqnC 16 15 5) <| .seq (mulP 15 16 15) <|
  .seq (sqnC 16 15 10) <| .seq (mulP 16 16 15) <|
  .seq (sqnC 17 16 20) <| .seq (mulP 16 17 16) <|
  .seq (sqCall 16 10) <| .seq (mulP 15 16 15) <|
  .seq (sqnC 16 15 50) <| .seq (mulP 16 16 15) <|
  .seq (sqnC 17 16 100) <| .seq (mulP 16 17 16) <|
  .seq (sqCall 16 50) (mulP 15 16 15)

/-- `vg_gf25519_r32_pow250` (`Proof/X25519/Field32Contract.lean`): `ws` moved to
`a3`, the return address kept in `a0` (which nothing in the chain writes:
a call may change `t0`–`t6`), the chain, and both back. It uses only
caller-saved registers. -/
def pow250Fn : Prog isa :=
  .seq (.block [.addi .a3 .a0 0, .addi .a0 .ra 0])
    (.seq chain250 (.block [.addi .ra .a0 0, .addi .a0 .a3 0]))

/-- A call of `vg_gf25519_r32_pow250`, the working space in `a3` before and
after (the callee keeps it in `a0`). -/
def power250 : Prog isa :=
  .seq (.block [.addi .a0 .a3 0])
    (.seq (.call "vg_gf25519_r32_pow250" pow250Fn) (.block [.addi .a3 .a0 0]))

/-- `[o] = [a] · [b]`, by a call of `vg_gf25519_r32_mul`. -/
def mulPc (o a b : Slot) : Prog isa := mulCall (offset o) (offset a) (offset b)

/-- Slot `o` squared `n` times in place, in a loop counted by `t1`. -/
def sqnLoop (o : Slot) (n : Nat) : Prog isa :=
  .seq (.block [.li .t1 n]) <|
    .loop (.seq (mulP o o o) (.block [.addi .t1 .t1 (-1)])) (.nonzero .t1)

def invert : Prog isa := .seq power250 (.seq (sqnLoop 15 5) (mulPc 15 15 14))

def rootPower : Prog isa := .seq power250 (.seq (sqnLoop 15 2) (mulPc 15 15 2))

end VG.Impl.Ed25519.RISCV64
