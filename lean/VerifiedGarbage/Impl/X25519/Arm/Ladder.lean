module

public import VerifiedGarbage.Impl.Ed25519.Arm.MulFn

/-!
# X25519: 32-bit ARM implementation, the ladder

`vg_x25519(out = r0, scalar = r1, point = r2, scratch = r3)`, with the
elements, their encoding and the bits of the scalar of `Impl/X25519/Arm.lean`.
Its field arithmetic is calls of the functions that Ed25519 without `umaal`
uses (`Impl/Ed25519/Arm/MulFn.lean`): `mulCall false`, `addIn false` and
`subIn false`, with the product at `ACC` and the registers they save at
`SAVE`, both of Ed25519's layout, between the elements and `BITS`.

The ladder follows RFC 7748 §5 operation by operation (with `a24 · E` a
multiplication by the constant element `A24`), over the bits of the scalar
from 254 down to 0. The inversion `z2^(p-2)` is square-and-multiply over the
bits of `p - 2 = 2²⁵⁵ - 21` from 254 down to 0: every bit but 4 and 2 is 1.
Both count in `r10`, the register that no function they call writes. `swap`
and `out` are in the working space (`SWAP`, `OUT`), after the saved registers.
RFC 7748's swap after the loop is left out: it is by bit 0 of the clamped
scalar, which is 0.

The only branches are on the counters, and every address is a pointer plus a
constant or a counter, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.X25519.Arm

open VG.Arm
open VG.Impl.Ed25519.Arm (mulCall addIn subIn)

/-- Where `out` is kept. -/
def OUT : Nat := 36

/-- Where the last bit of the scalar is kept. -/
def SWAP : Nat := 40

/-! ## The ladder -/

/-- The start of an iteration of the ladder, for the bit `t = r10 - 1`: `k_t`
from `BITS`, `swap = k_t`, and the swaps by the mask `-(swap ^ k_t)`, of the
old `swap`. -/
def stepHead : List Instr :=
  [.dp .sub .r10 .r10 (.imm 1), .dp .add .r1 .r0 (.reg .r10), .ldrb .r1 .r1 BITS,
    .ldr .r2 .r0 SWAP, .str .r1 .r0 SWAP, .dp .eor .r2 .r2 (.reg .r1), .mov .r9 (.imm 0),
    .dp .sub .r9 .r9 (.reg .r2)] ++ cswap X2 X3 ++ cswap Z2 Z3

/-- One iteration of the ladder: `stepHead`, then the formulas of RFC 7748 §5
in order. -/
def step : Prog isa :=
  .seq (.block stepHead) <|
  .seq (addIn false A X2 Z2) <| .seq (mulCall false AA A A) <| .seq (subIn false B X2 Z2) <|
  .seq (mulCall false BB B B) <| .seq (subIn false E AA BB) <| .seq (addIn false C X3 Z3) <|
  .seq (subIn false D X3 Z3) <| .seq (mulCall false DA D A) <| .seq (mulCall false CB C B) <|
  .seq (addIn false X3 DA CB) <| .seq (mulCall false X3 X3 X3) <| .seq (subIn false Z3 DA CB) <|
  .seq (mulCall false Z3 Z3 Z3) <| .seq (mulCall false Z3 X1 Z3) <| .seq (mulCall false X2 AA BB) <|
  .seq (mulCall false Z2 A24 E) <| .seq (addIn false Z2 AA Z2) <| .seq (mulCall false Z2 E Z2)
    (.block [.cmp .r10 (.imm 0)])

/-- The 255 iterations, for `t` from 254 down to 0, with `swap = 0`. -/
def ladder : Prog isa :=
  .seq (.block [.mov .r1 (.imm 0), .str .r1 .r0 SWAP, .mov .r10 (.imm 255)]) (.loop step .ne)

/-! ## Inversion

`[R] = [Z2]^(p-2)`, square-and-multiply over the bits of `p - 2` from 254
down to 0 (`t = r10 - 1`): `R = R²`, then `R = R · Z2` unless `t` is 4 or 2. -/

/-- `[R] = 1`. -/
def one : List Instr :=
  [.mov .r1 (.imm 1), .mov .r2 (.imm 0), .str .r1 .r0 R] ++ storeN .r2 (R + 4) 15

def invStep : Prog isa :=
  .seq (.block [.dp .sub .r10 .r10 (.imm 1)]) <| .seq (mulCall false R R R) <|
  .seq (.block [.cmp .r10 (.imm 4)]) <|
  .seq (.ite .eq (.block [])
      (.seq (.block [.cmp .r10 (.imm 2)]) (.ite .eq (.block []) (mulCall false R R Z2))))
    (.block [.cmp .r10 (.imm 0)])

def invert : Prog isa :=
  .seq (.block (one ++ [.mov .r10 (.imm 255)])) (.loop invStep .ne)

/-- The function but for its output: `[X2]` is the result, not reduced, and
`out` is at `OUT`. -/
def x25519Main : Prog isa :=
  .seq (.block setup) <| .seq (.block [.str .r12 .r0 OUT]) <| .seq bits <| .seq ladder <|
    .seq invert (mulCall false X2 X2 R)

/-- `[X2]` reduced and stored to `out` (`r12`), and the registers restored. -/
def output : Prog isa := .block (freeze ++ restore)

/-- `vg_x25519`. -/
def x25519 : Prog isa := .seq x25519Main (.seq (.block [.ldr .r12 .r0 OUT]) output)

end VG.Impl.X25519.Arm
