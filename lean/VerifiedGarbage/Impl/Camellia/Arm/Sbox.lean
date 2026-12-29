module

public import VerifiedGarbage.Impl.Camellia.Circuit
meta import VerifiedGarbage.Impl.Camellia.Circuit
public import VerifiedGarbage.Impl.Aes.Arm.Sbox
meta import VerifiedGarbage.Impl.Aes.Arm.Sbox

/-!
# The bitsliced Camellia S-box on ARMv7

The circuit `Circuit.sbox` (`SBOX1`) on the eight planes of the state (`q j`
holds bit `j` of 32 bytes: a word of eight blocks), in place: the inversions
are moved through the gates by De Morgan's laws, to `bic`, `orr` and three
final `mvn`s. The temporaries are `r10`, `r12` and `lr`, and values that no
register has room for are in slots 0–21 of the scratch buffer at `r8`. The
proofs check the code against all 256 inputs.
-/

@[expose] public section

namespace VG.Impl.Camellia.Arm

open VG.Arm VG.Impl.Aes.Arm

/-- `SBOX1` on the state in `q 0 … q 7`, in place. -/
def sboxCode : List Instr := [
  stS 0 .r7, eorR .r12 .r7 .r1, eorR .lr .r3 .r0, stS 1 .lr, eorR .lr .r2 .r12, eorR .r7 .r7 .r6,
  eorR .r10 .r5 .r3, eorR .r3 .r6 .r3, eorR .r7 .r4 .r7, stS 2 .r7, eorR .r3 .lr .r3, stS 3 .r3,
  eorR .r3 .r5 .r1, eorR .r7 .r6 .r0, eorR .r6 .r6 .r10, eorR .r12 .r12 .r6, stS 4 .r12,
  eorR .r12 .r4 .r1, eorR .r6 .r1 .r6, stS 5 .r6, eorR .r6 .r5 .r0, eorR .r0 .r0 .r10,
  eorR .r1 .r4 .r7, stS 6 .r1, eorR .r4 .r4 .lr, stS 7 .r4, eorR .r5 .r5 .lr, stS 8 .r5,
  eorR .r6 .r4 .r6, stS 9 .r6, .dp .bic .r6 .r4 (.reg .r6), eorR .r4 .r10 .r4, stS 10 .r4,
  andR .r4 .r1 .r4, eorR .r5 .r10 .r12, eorR .r1 .r2 .r7, eorR .r3 .r1 .r3, stS 11 .r3,
  eorR .r5 .r1 .r5, stS 12 .r5, eorR .r1 .r0 .r12, stS 13 .r1, .dp .orr .r5 .r1 (.reg .r5),
  eorR .r1 .r2 .r12, stS 14 .r1, ldS .r12 2, .dp .bic .r1 .r12 (.reg .r1), ldS .r12 0,
  .dp .orr .r3 .r12 (.reg .r3), eorR .r6 .r6 .r1, eorR .r3 .r3 .r1, eorR .r1 .lr .r7,
  eorR .r7 .r12 .r7, stS 15 .r7, ldS .r12 5, .dp .orr .r7 .r12 (.reg .r7), eorR .r5 .r5 .r4,
  eorR .r4 .r7 .r4, eorR .r7 .lr .r2, eorR .r12 .r7 .r0, eorR .r10 .r10 .r1, eorR .r6 .r6 .r4,
  eorR .r2 .r2 .r0, eorR .r0 .lr .r0, eorR .r3 .r3 .r5, eorR .r3 .r3 .r10, eorR .r6 .r6 .r12,
  .dp .bic .lr .r2 (.reg .r0), ldS .r10 4, ldS .r12 8, andR .r10 .r10 .r12, eorR .r12 .r10 .lr,
  eorR .r5 .r12 .r5, ldS .r12 1, .dp .bic .r10 .r1 (.reg .r12), eorR .r5 .r5 .r7, eorR .r7 .r10 .lr,
  andR .r10 .r3 .r5, eorR .r4 .r7 .r4, ldS .r7 3, eorR .r4 .r4 .r7, eorR .r7 .r6 .r10,
  eorR .lr .r5 .r4, .dp .bic .r7 .lr (.reg .r7), eorR .r7 .r7 .r4, eorR .lr .r4 .r10,
  eorR .r10 .lr .r7, eorR .r3 .r3 .r6, andR .r4 .r4 .r10, .dp .bic .r10 .lr (.reg .r3),
  eorR .lr .lr .r4, eorR .r5 .r5 .r7, eorR .r6 .r10 .r6, .dp .orr .r12 .r6 (.reg .r12),
  .dp .bic .r1 .r1 (.reg .r6), .dp .bic .lr .lr (.reg .r6), eorR .r4 .r4 .r5, eorR .r3 .r3 .lr,
  eorR .r5 .r6 .r3, .dp .bic .r0 .r5 (.reg .r0), eorR .r0 .r0 .r12, stS 16 .r0, ldS .r0 4,
  .dp .bic .r0 .r0 (.reg .r3), stS 17 .r0, ldS .r0 9, .dp .bic .r0 .r7 (.reg .r0), andR .r5 .r5 .r2,
  stS 18 .r5, eorR .r5 .r0 .r1, stS 19 .r5, ldS .r5 8, .dp .bic .r5 .r5 (.reg .r3), eorR .r2 .r7 .r4,
  eorR .r6 .r6 .r7, eorR .r3 .r3 .r4, ldS .r1 11, .dp .bic .r1 .r4 (.reg .r1), eorR .lr .r6 .r3,
  ldS .r10 0, .dp .bic .r4 .r4 (.reg .r10), ldS .r10 7, andR .r7 .r7 .r10, ldS .r10 12,
  .dp .bic .r10 .lr (.reg .r10), eorR .r5 .r1 .r5, eorR .r1 .r1 .r10, ldS .r10 2, andR .r10 .r2 .r10,
  eorR .r0 .r10 .r0, stS 20 .r0, ldS .r0 13, .dp .bic .r0 .lr (.reg .r0), eorR .r7 .r7 .r1, ldS .lr 10,
  .dp .bic .lr .lr (.reg .r6), eorR .r10 .r10 .r0, eorR .r12 .r12 .r10, eorR .r10 .r10 .r7,
  stS 21 .r10, ldS .r10 14, .dp .bic .r2 .r2 (.reg .r10), ldS .r10 6, .dp .bic .r6 .r10 (.reg .r6),
  ldS .r10 5, .dp .orr .r10 .r3 (.reg .r10), eorR .r5 .r5 .r12, ldS .r12 15,
  .dp .orr .r3 .r3 (.reg .r12), eorR .r12 .lr .r3, eorR .r1 .r6 .r1, eorR .lr .lr .r10,
  eorR .r6 .r6 .r12, eorR .r3 .r3 .r2, eorR .r0 .r0 .r6, eorR .r1 .lr .r1, eorR .lr .r4 .lr,
  eorR .r2 .r2 .r4, eorR .r6 .r6 .r2, eorR .r10 .r10 .r3, ldS .r4 20, eorR .r4 .r12 .r4,
  eorR .r6 .r6 .r5, ldS .r5 19, eorR .r3 .r5 .r3, ldS .r12 18, eorR .r7 .r12 .r7, eorR .r3 .r7 .r3,
  ldS .r7 16, eorR .r2 .r7 .r2, eorR .r12 .r12 .r7, eorR .r7 .r12 .r5, eorR .r5 .r0 .r2,
  eorR .r7 .r7 .r1, ldS .r2 17, eorR .r1 .r2 .r12, ldS .r2 21, eorR .r12 .r1 .r2, eorR .r2 .r2 .lr,
  eorR .r0 .r1 .r0, eorR .r1 .r10 .r12, .mvn .r4 (.reg .r4), .mvn .r5 (.reg .r5), .mvn .r6 (.reg .r6)]

end VG.Impl.Camellia.Arm
