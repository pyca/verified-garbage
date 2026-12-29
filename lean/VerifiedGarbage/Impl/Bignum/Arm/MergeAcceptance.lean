module

public import VerifiedGarbage.TCB.Arm.Isa

/-! # Accumulate secret CRT validation results without branching

The saved bit at stack offset 48 is ANDed with r5. The accumulated bit
is returned in r5 and saved back to the same caller-clobbered frame slot.
-/

@[expose] public section

namespace VG.Impl.Bignum.Arm
open VG VG.Arm

def mergeAcceptance : List Instr :=
  [.addSp .r12 48, .ldr .r1 .r12 0, .dp .and .r5 .r5 (.reg .r1), .str .r5 .r12 0]

end VG.Impl.Bignum.Arm
