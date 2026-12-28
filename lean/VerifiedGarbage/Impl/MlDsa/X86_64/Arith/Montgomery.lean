module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Shoup
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Dot
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksLanes

/-! # Montgomery-scaled AVX2 products for ML-DSA -/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov yconst rcxLoop toY)

/-- `d ← d mod q` for doublewords in `[0, 2q)`, with a temporary `t`. -/
def vcsubS (d t : XReg) : List Instr := [xmov t d, xb .psubd t .xmm15, xb .pminud d t]

/-! ## A row's sum of products

Its operands are signed, `NTT`'s output in `(-11q, 11q)` for the first product
and otherwise the matrix's entries in `[0, q)` by `NTT`'s output, so that the
sum of eight products is below `198 q²` in size, and its Montgomery reduction,
with a signed multiple `m q`, in `(-q, q)`, which `NTT⁻¹` takes. -/

/-- The signed products of the doublewords of `xmm0` and `xmm1` in the
quadwords of `xmm5` (even doublewords) and `xmm6` (odd ones). -/
def dotFstS : List Instr :=
  [.xop (.pshufd .xmm6 .xmm0 0xF5), .xop (.pshufd .xmm3 .xmm1 0xF5), xb .pmuldq .xmm6 .xmm3,
    xb .pmuldq .xmm0 .xmm1, xmov .xmm5 .xmm0]

/-- Those products added to `xmm5` and `xmm6`. -/
def dotMacS : List Instr :=
  [.xop (.pshufd .xmm2 .xmm0 0xF5), .xop (.pshufd .xmm3 .xmm1 0xF5), xb .pmuldq .xmm2 .xmm3,
    xb .pmuldq .xmm0 .xmm1, xb .paddq .xmm5 .xmm0, xb .paddq .xmm6 .xmm2]

/-- The `j`th product: the first one starts the sums, the others are added to them. -/
def dotOpS : Nat → List Instr
  | 0 => dotFstS
  | _ + 1 => dotMacS

/-- `d ← d + m q` for a signed `m`, whose low doublewords are 0. -/
def redcS (d : XReg) : List Instr := [xmov .xmm2 d, xb .pmuludq .xmm2 .xmm14, xb .pmuldq .xmm2 .xmm15, xb .paddq d .xmm2]

/-- The sums times `2⁻³²`, merged into the doublewords of `xmm5`, in `(-q, q)`. -/
def dotRedS : List Instr :=
  redcS .xmm5 ++ ([.xop (.shift .psrlq .xmm5 32)] : List Instr) ++ redcS .xmm6 ++ [xb .por .xmm5 .xmm6]

/-- The coefficients of `a[j]` and `b[j]`. -/
def dotLoads (j : Nat) : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .r10 (1024 * j)), .vmovdquLoad .l256 .xmm1 (at_ .rdx (1024 * j))]

/-- Eight coefficients of the sum of the `c` products, scaled by `2⁻³²`. -/
def dotBody (c : Nat) : List Instr :=
  (List.range c).flatMap (fun j => dotLoads j ++ toY (dotOpS j)) ++ toY dotRedS ++
    [.vmovdquStore .l256 (at_ .r8 0) .xmm5, .alu .add .r8 (.imm 32), .alu .add .r10 (.imm 32),
      .alu .add .rdx (.imm 32)]

/-- `vg_mldsa_dot{c}_avx2`: the sum of the `c` products scaled by `2⁻³²`. -/
def dotAvx2 (c : Nat) : Prog isa :=
  .seq (.block (yconsts ++ [.mov .r8 (.reg .rdi), .mov .r10 (.reg .rsi)])) (.seq (rcxLoop 32 (dotBody c)) (.block yepi))

/-- The AVX2 code: products scaled by `2⁻³²`, and an inverse NTT that makes up for it. -/
def Backend.avx2Combined : Backend :=
  ⟨Shoup.ntt, Shoup.nttInv, subAvx2, Round.W1.highPack true,
    Round.lowBitsAvx2, Round.normLtAvx2, T0.hintT0 .avx2, Round.W1.useHintPack true, Sample.Rej8.rej8 (some false),
    Sample.Mask4.expandMask4Avx2, Sample.Streams.streams, "_avx2", true, dotAvx2 4, dotAvx2 5, dotAvx2 6, dotAvx2 7,
    dotAvx2 8, Small.addWindows true, Pack.bitUnpackAvx2, Pack.unpackT1Avx2,
    Round.RowPack.rowPack true, Pack.bitPackAvx2, Sample.rejBoundedAvx2, "_avx2", "_avx2", "_avx2",
    Sample.Mask8.expandMask8 (some false), fun ℓ => some (Sample.Lanes.aheadAvx2 ℓ),
    Sample.Rej8.rejh (some false) .eight, Sample.Rej8.rejh (some false) .four, Small.smallTableY, .byte, Small.windows,
    fromCopy "vg_mldsa_ntt_avx2" Shoup.ntt, false, .avx⟩

end VG.Impl.MlDsa.X86_64.Arith
