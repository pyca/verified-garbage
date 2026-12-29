module

public import VerifiedGarbage.Impl.Sm4.Circuit
meta import VerifiedGarbage.Impl.Sm4.Circuit
public import VerifiedGarbage.Impl.Aes.Arm.Sbox
meta import VerifiedGarbage.Impl.Aes.Arm.Sbox
public import VerifiedGarbage.Impl.Aes.Circuit
meta import VerifiedGarbage.Impl.Aes.Circuit
public import VerifiedGarbage.TCB.Arm.Isa
meta import VerifiedGarbage.TCB.Arm.Isa

/-!
# The bitsliced SM4 S-box on ARMv7

The circuit `Circuit.sbox` on the eight planes of the state (`q j` holds bit
`j` of 32 bytes: a word of eight blocks), in place: the inversions are moved
through the gates by De Morgan's laws, to `bic`, `orr` and five final `mvn`s.
The temporaries are `r10`, `r12` and `lr`, and values that no register has
room for are in slots 0–19 of the scratch buffer at `r8`. The proofs check
the code against all 256 inputs.
-/

@[expose] public section

namespace VG.Impl.Sm4.Arm

open VG.Arm VG.Impl.Aes.Arm

/-- The S-box on the state in `q 0 … q 7`, in place. -/
def sboxCode : List Instr := [
  stS 0 .r0, eorR .r0 .r3 .r0, eorR .r12 .r4 .r2, eorR .r10 .r7 .r3, eorR .lr .r7 .r2, stS 1 .lr,
  eorR .lr .r5 .r12, eorR .r2 .r6 .r2, stS 2 .r2, eorR .r2 .r5 .r10, stS 3 .r2, eorR .r2 .r0 .lr,
  stS 4 .r2, eorR .r3 .r3 .lr, stS 5 .r3, eorR .r4 .r7 .r4, eorR .r2 .r1 .r10, stS 6 .r2,
  eorR .r10 .r7 .r12, stS 7 .r10, eorR .lr .r0 .r10, eorR .lr .r6 .lr, stS 8 .lr, eorR .r0 .r1 .r0,
  andR .r2 .lr .r2, eorR .lr .r5 .r0, eorR .r5 .r5 .r10, eorR .r10 .r6 .r5, stS 9 .r10,
  eorR .r6 .r6 .r4, eorR .r7 .r7 .r0, stS 10 .r7, eorR .r4 .r0 .r4, stS 11 .r4,
  .dp .bic .r7 .r10 (.reg .r7), eorR .r10 .r1 .r10, stS 12 .r10, .dp .bic .r3 .lr (.reg .r3),
  eorR .r0 .r12 .r0, stS 13 .r0, eorR .r5 .r1 .r5, stS 14 .r5, .dp .bic .r5 .r10 (.reg .r5),
  .dp .bic .r0 .r4 (.reg .r0), eorR .r7 .r7 .r0, eorR .r4 .r2 .r5, eorR .r3 .r3 .r5, eorR .r3 .r3 .r7,
  ldS .r5 4, andR .r5 .r1 .r5, ldS .r2 2, ldS .r10 3, .dp .bic .r10 .r2 (.reg .r10),
  eorR .r10 .r10 .r5, eorR .r7 .r10 .r7, eorR .r12 .r12 .lr, eorR .r7 .r7 .r12, eorR .r10 .lr .r2,
  stS 15 .r10, ldS .r12 7, andR .r10 .r10 .r12, eorR .r0 .r10 .r0, eorR .r4 .r4 .r0, ldS .r10 0,
  eorR .r12 .r10 .r12, eorR .r10 .r10 .r6, eorR .r2 .r1 .r2, eorR .r6 .lr .r6, eorR .r4 .r4 .r6,
  ldS .r6 1, eorR .r6 .r3 .r6, .dp .bic .r3 .r2 (.reg .r12), eorR .r3 .r3 .r5, eorR .r0 .r3 .r0,
  eorR .r3 .r1 .r10, eorR .r0 .r0 .r3, eorR .r3 .r6 .r4, eorR .r5 .r7 .r0, .dp .bic .r6 .r7 (.reg .r6),
  eorR .r10 .r4 .r6, eorR .r6 .r0 .r6, .dp .bic .r5 .r10 (.reg .r5), .dp .orr .r10 .r3 (.reg .r6),
  eorR .r4 .r10 .r4, eorR .r5 .r5 .r0, stS 16 .r5, eorR .r10 .r6 .r5, .dp .bic .r0 .r10 (.reg .r0),
  eorR .r7 .r7 .r5, eorR .r7 .r0 .r7, .dp .bic .r2 .r2 (.reg .r4), eorR .r10 .r4 .r5,
  .dp .bic .lr .lr (.reg .r7), .dp .orr .r12 .r4 (.reg .r12), eorR .r0 .r6 .r0, eorR .r6 .r5 .r7,
  .dp .orr .r0 .r4 (.reg .r0), eorR .r0 .r3 .r0, eorR .r4 .r4 .r0, ldS .r3 4,
  .dp .bic .r3 .r3 (.reg .r4), stS 17 .r3, .dp .bic .r4 .r1 (.reg .r4), ldS .r1 5,
  .dp .orr .r1 .r7 (.reg .r1), ldS .r3 14, .dp .bic .r3 .r6 (.reg .r3), eorR .r5 .r3 .r12, ldS .r12 12,
  andR .r6 .r6 .r12, ldS .r12 11, andR .r12 .r10 .r12, eorR .r4 .r4 .r12, eorR .r6 .r6 .r12,
  eorR .r7 .r0 .r7, ldS .r12 15, .dp .bic .r12 .r12 (.reg .r7), eorR .r3 .r3 .r1, stS 18 .r3,
  ldS .r3 7, .dp .bic .r3 .r3 (.reg .r7), eorR .r12 .r12 .r6, stS 19 .r12, eorR .r1 .r1 .r3,
  ldS .r3 13, .dp .bic .r3 .r10 (.reg .r3), eorR .r7 .r10 .r7, eorR .r3 .r3 .lr, ldS .r12 2,
  andR .r10 .r0 .r12, eorR .r12 .r10 .r3, eorR .r2 .r2 .r12, ldS .r12 9, .dp .bic .r12 .r12 (.reg .r7),
  eorR .r10 .r10 .r12, eorR .r12 .r12 .r1, eorR .r6 .r6 .r12, ldS .r12 3,
  .dp .bic .r12 .r0 (.reg .r12), ldS .r0 10, .dp .orr .r0 .r7 (.reg .r0), ldS .r7 17, eorR .r7 .r7 .r5,
  eorR .r5 .r12 .r5, eorR .r7 .r6 .r7, eorR .r7 .lr .r7, eorR .r3 .r3 .r5, eorR .lr .r0 .r2,
  eorR .r0 .r0 .r7, eorR .r7 .r10 .r4, eorR .r4 .r6 .r3, ldS .r6 16, ldS .r3 8,
  .dp .bic .r3 .r3 (.reg .r6), eorR .r5 .r3 .r5, ldS .r10 6, .dp .bic .r6 .r10 (.reg .r6),
  eorR .r6 .r6 .lr, eorR .r6 .r5 .r6, eorR .r1 .r1 .r5, ldS .r5 19, eorR .r10 .lr .r5,
  eorR .r1 .r2 .r1, eorR .r3 .r3 .r5, ldS .r5 17, eorR .r2 .r5 .r10, ldS .r5 18, eorR .r5 .r10 .r5,
  eorR .r2 .r12 .r2, .mvn .r1 (.reg .r1), .mvn .r2 (.reg .r2), .mvn .r4 (.reg .r4),
  .mvn .r6 (.reg .r6), .mvn .r7 (.reg .r7)]

end VG.Impl.Sm4.Arm
