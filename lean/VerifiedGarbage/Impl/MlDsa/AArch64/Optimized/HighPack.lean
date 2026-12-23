module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Round.Round

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.HighPack
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Round
open VG.Impl.MlDsa.AArch64.Arith (movW)

def vc (d : VReg) (n : Nat) : List Instr :=
  movW .x9 (BitVec.ofNat 32 n) ++ ([.vop (.dup .s4 d .x9)] : List Instr)
/-- What `split` reads: the multiplier, the rounding term, `m = (q - 1)/(2γ₂)` and `2γ₂`. -/
def constants (g : Nat) : List Instr :=
  vc .v18 (dMul g) ++ vc .v19 (2^(dShift g-1)) ++ vc .v20 (dMod g) ++ vc .v21 (2*g)
/-- `Decompose` of the signed lanes of `v0`, which may lie up to 4096 below 0 or
above `q`: the high part to `v1`, the signed low part to `v0`. Where the
rounded quotient is `m`, `v2` is -1: the high part is then 0, and the low part
one less. -/
def split (g : Nat) : List Instr :=
  [.vop (.sqdmulh .v1 .v0 .v18), .vop (.add .s4 .v1 .v1 .v19),
   .vop (.shift .sshr .s4 .v1 .v1 (dShift g)), .vop (.cmeq .s4 .v2 .v1 .v20),
   .vop (.mls .v0 .v1 .v21), .vop (.add .s4 .v0 .v0 .v2), .vop (.logic .bic .v1 .v1 .v2)]

end VG.Impl.MlDsa.AArch64.Optimized.HighPack
