module

public import VerifiedGarbage.TCB.AArch64.Isa

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized
open VG.AArch64

/-- Ordinary-form twiddle multiplication using its exact reciprocal. -/
def fastMul (d tmp z recip q : VReg) : List Instr :=
  [.vop (.sqdmulh tmp d recip), .vop (.mul d d z), .vop (.mls d tmp q)]

/-- Signed Montgomery reduction of the four 64-bit lanes of `lo` and `hi`: the high halves less
those of the products of `q` and what makes their low halves the same. -/
def signedReduce (lo hi t d qi q : VReg) : List Instr :=
  [.vop (.perm .uzp1 .s4 t lo hi),.vop (.perm .uzp2 .s4 d lo hi),
   .vop (.mul t t qi),.vop (.sqdmulh t t q),
   .vop (.shift .sshr .s4 t t 1),.vop (.sub .s4 d d t)]

end VG.Impl.MlDsa.AArch64.Optimized
