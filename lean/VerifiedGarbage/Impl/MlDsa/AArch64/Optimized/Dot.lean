module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Arithmetic
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized
open VG VG.AArch64

/-- One term of the selected fused dot/inverse accumulator. Both polynomial
families are contiguous, with 1024 bytes per polynomial. -/
def dotTerm (off k : Nat) : List Instr :=
  ([.ldrq .v16 .x13 (1024*k+off),.ldrq .v17 .x14 (1024*k+off)] : List Instr) ++
  (if k=0 then [.vop (.smull false .v18 .v16 .v17),.vop (.smull true .v19 .v16 .v17)]
   else [.vop (.smlal false .v18 .v16 .v17),.vop (.smlal true .v19 .v16 .v17)])

/-- One signed Montgomery reduction after all terms. -/
def dotReduce (d : VReg) : List Instr := signedReduce .v18 .v19 .v20 d .v30 .v31

def dotLoad (n : Nat) (d : VReg) (off : Nat) : List Instr :=
  (List.range n).flatMap (dotTerm off) ++ dotReduce d

/-- The exact eight-bank loader consumed by the selected first inverse pass. -/
def inverseDotLoads (n : Nat) : List Instr :=
  (List.finRange 8).flatMap fun j => dotLoad n Inverse.Alloc.first.regs[j.val] (16*j.val)

end VG.Impl.MlDsa.AArch64.Optimized
