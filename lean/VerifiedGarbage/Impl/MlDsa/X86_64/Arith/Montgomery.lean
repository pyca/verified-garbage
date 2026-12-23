module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Shoup
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Dot
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksLanes

/-! # Montgomery-scaled AVX2 products for ML-DSA -/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov yconst rcxLoop toY)

/-- Four products scaled by `2⁻³²`, reduced into `[0,q)`. -/
def montMulCore : List Instr :=
  ([.xop (.pshufd .xmm12 .xmm13 0xF5)] : List Instr) ++ vmont .xmm3 .xmm13 .xmm12 .xmm2 .xmm4 ++ vcsub .xmm3 .xmm2

def montMulAvx2 : Prog isa := ymulFn montMulCore

/-- `d ← d mod q` for doublewords in `[0, 2q)`, with a temporary `t`. -/
def vcsubS (d t : XReg) : List Instr := [xmov t d, xb .psubd t .xmm15, xb .pminud d t]

/-! ## A row's sum of products -/

/-- The coefficients of `a[j]` and `b[j]`. -/
def dotLoads (j : Nat) : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .r10 (1024 * j)), .vmovdquLoad .l256 .xmm1 (at_ .rdx (1024 * j))]

/-- Eight coefficients of the sum of the `c` products, scaled by `2⁻³²`. -/
def dotBody (c : Nat) : List Instr :=
  (List.range c).flatMap (fun j => dotLoads j ++ toY (dotOp j)) ++ toY (dotRed ++ vcsubS .xmm5 .xmm2) ++
    [.vmovdquStore .l256 (at_ .r8 0) .xmm5, .alu .add .r8 (.imm 32), .alu .add .r10 (.imm 32),
      .alu .add .rdx (.imm 32)]

/-- `vg_mldsa_dot{c}_avx2`: the sum of the `c` products scaled by `2⁻³²`. -/
def dotAvx2 (c : Nat) : Prog isa :=
  .seq (.block (yconsts ++ [.mov .r8 (.reg .rdi), .mov .r10 (.reg .rsi)])) (.seq (rcxLoop 32 (dotBody c)) (.block yepi))

/-- The AVX2 code: products scaled by `2⁻³²`, and an inverse NTT that makes up for it. -/
def Backend.avx2Combined : Backend :=
  ⟨Shoup.ntt, Shoup.nttInv, montMulAvx2, addAvx2, subAvx2, Round.W1.highPack true,
    Round.lowBitsAvx2, Round.normLtAvx2, Round.makeHintAvx2, Round.W1.useHintPack true, Sample.Rej8.rej8 (some false),
    Sample.Mask4.expandMask4Avx2, Sample.Streams4.streams4Avx2, "_avx2", true, dotAvx2 4, dotAvx2 5, dotAvx2 6, dotAvx2 7,
    dotAvx2 8, Small.addWindows true, Pack.bitUnpackAvx2, Pack.unpackT1Avx2,
    Round.RowPack.rowPack true, Pack.bitPackAvx2, Sample.rejBoundedAvx2, "_avx2", "_avx2",
    Sample.Mask8.expandMask8 (some false), fun ℓ => some (Sample.Lanes.masksLanes false "_avx2" (Sample.Lanes.schedOf ℓ)),
    Sample.Rej8.rejh (some false) .eight, Sample.Rej8.rejh (some false) .four⟩

end VG.Impl.MlDsa.X86_64.Arith
