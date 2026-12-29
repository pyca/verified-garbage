module

public import VerifiedGarbage.TCB.Arm.Isa

/-! # In-place one-bit left shift with a materialized carry

The carry lives in `r5`, so decrementing the public loop counter cannot
clobber it. This is the shift used by fixed-iteration RSA key division.
-/

@[expose] public section

namespace VG.Impl.Bignum.Arm
open VG VG.Arm

/-- The shifted word has a zero low bit, so OR inserts the incoming carry. -/
def shiftLeftStep : List Instr :=
  [.ldr .r4 .r0 0, .dp .orr .r3 .r5 (.shifted .r4 .lsl 1),
   .mov .r5 (.shifted .r4 .lsr 31), .str .r3 .r0 0,
   .dp .add .r0 .r0 (.imm 4), .subs .lr .lr (.imm 1)]

/-- Shift `lr` native words at `r0` left by one bit, inserting `r5` (0 or
1) at the bottom and returning the top bit in `r5`. The count is public
and nonzero; the words and carry may be secret. -/
def shiftLeft : Prog isa := .loop (.block shiftLeftStep) .ne

end VG.Impl.Bignum.Arm
