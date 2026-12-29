module

public import VerifiedGarbage.Impl.Bignum.Arm.Sub

/-! # Subtract r4:r3 from the zero-extended r6, into r5:r2 -/

@[expose] public section

namespace VG.Impl.Bignum.Arm
open VG VG.Arm

def sub64High : List Instr :=
  [.mov .r5 (.imm 0), .dp .sub .r5 .r5 (.reg .r4), .dp .sub .r5 .r5 (.reg .r8)]

def sub64 : List Instr := subWord .r2 .r8 .r6 .r3 ++ sub64High

end VG.Impl.Bignum.Arm
