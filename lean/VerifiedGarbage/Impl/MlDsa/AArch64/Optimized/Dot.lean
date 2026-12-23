module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized
open VG VG.AArch64

/-- One term of the selected fused dot/inverse accumulator. Both polynomial
families are contiguous, with 1024 bytes per polynomial. -/
def dotTerm (off k : Nat) : List Instr :=
  ([.ldrq .v16 .x13 (1024*k+off),.ldrq .v17 .x14 (1024*k+off)] : List Instr) ++
  (if k=0 then [.vop (.umull false .v18 .v16 .v17),.vop (.umull true .v19 .v16 .v17)]
   else [.vop (.umlal false .v18 .v16 .v17),.vop (.umlal true .v19 .v16 .v17)])

/-- One signed Montgomery reduction after all terms: the high halves less those of the products of
`q` and what makes their low halves the same. -/
def dotReduce (d : VReg) : List Instr :=
  [.vop (.perm .uzp1 .s4 .v20 .v18 .v19),.vop (.perm .uzp2 .s4 d .v18 .v19),
   .vop (.mul .v20 .v20 .v30),.vop (.sqdmulh .v20 .v20 .v31),
   .vop (.shift .sshr .s4 .v20 .v20 1),.vop (.sub .s4 d d .v20)]

def dotLoad (n : Nat) (d : VReg) (off : Nat) : List Instr :=
  (List.range n).flatMap (dotTerm off) ++ dotReduce d

/-- The exact eight-bank loader consumed by the selected first inverse pass. -/
def inverseDotLoads (n : Nat) : List Instr :=
  (List.finRange 8).flatMap fun j => dotLoad n Inverse.Alloc.first.regs[j.val] (16*j.val)

end VG.Impl.MlDsa.AArch64.Optimized
