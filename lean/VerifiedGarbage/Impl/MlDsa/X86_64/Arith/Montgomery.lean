module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Lazy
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

/-- `d ← d + q` for the doublewords of `d` in `(-q, 0)`, with those in `[0, q)`
unchanged and a temporary `t`: the smaller of `d` and `d + q`, unsigned. -/
def vcaddS (d t : XReg) : List Instr := [xmov t d, xb .paddd t .xmm15, xb .pminud d t]

/-- `d ← d mod q` for doublewords in `[0, 2q)`, with a temporary `t`. -/
def vcsubS (d t : XReg) : List Instr := [xmov t d, xb .psubd t .xmm15, xb .pminud d t]

/-- The butterflies of Algorithm 42 on signed doublewords without reductions:
`xmm0 ← xmm0 + xmm1` and `xmm3 ← ζ · (xmm1 - xmm0)`. The sums and differences
of coefficients in `(-b q, b q)` are in `(-2b q, 2b q)`, which a doubleword
holds for `b ≤ 128`, and the product is in `(-q, q)`. -/
def ibflyS : List Instr :=
  [xmov .xmm3 .xmm1, xb .psubd .xmm3 .xmm0, xb .paddd .xmm0 .xmm1] ++ vmontS .xmm3 .xmm13 .xmm12 .xmm2 .xmm4

/-- `ibflyS` on `a` and `b`, with the difference to `o` and a zeta
`ζ · 2³² mod q` in every doubleword of `z` (which is then its own odd
doublewords): `a ← a + b` and `o ← ζ · (b - a)`. -/
def ibfR (a b o z : XReg) : List Instr :=
  [xmov o b, xb .psubd o a, xb .paddd a b] ++ vmontS o z z .xmm2 .xmm4

/-- The layers with `len = 64` and `len = 128` and the multiplication by
`R/256` on the coefficients `j`, `j + 64`, `j + 128` and `j + 192` in `xmm0`,
`xmm1`, `xmm5` and `xmm6`, with the zetas `3` and `2` in `xmm7` and `xmm8`,
zeta `1` times `R/256` in `xmm9` and `R/256` in `xmm11`: the results, reduced,
in `xmm0`, `xmm3`, `xmm6` and `xmm5`. -/
def lastCore : List Instr :=
  ibfR .xmm0 .xmm1 .xmm3 .xmm7 ++ ibfR .xmm5 .xmm6 .xmm1 .xmm8 ++ ibfR .xmm0 .xmm5 .xmm6 .xmm9 ++
    ibfR .xmm3 .xmm1 .xmm5 .xmm9 ++ vmontS .xmm0 .xmm11 .xmm11 .xmm2 .xmm4 ++ vcaddS .xmm0 .xmm2 ++
    vmontS .xmm3 .xmm11 .xmm11 .xmm2 .xmm4 ++ vcaddS .xmm3 .xmm2 ++ vcaddS .xmm6 .xmm2 ++ vcaddS .xmm5 .xmm2

/-- The loads of `ylast`'s eight coefficients `j`, `j + 64`, `j + 128` and `j + 192`. -/
def lastLoads : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rdx 0), .vmovdquLoad .l256 .xmm1 (at_ .rdx 256),
    .vmovdquLoad .l256 .xmm5 (at_ .rdx 512), .vmovdquLoad .l256 .xmm6 (at_ .rdx 768)]

/-- The stores of `ylast`'s results, and the next eight coefficients. -/
def lastStores : List Instr :=
  [.vmovdquStore .l256 (at_ .rdx 0) .xmm0, .vmovdquStore .l256 (at_ .rdx 256) .xmm3,
    .vmovdquStore .l256 (at_ .rdx 512) .xmm6, .vmovdquStore .l256 (at_ .rdx 768) .xmm5, .alu .add .rdx (.imm 32)]

/-- The last two layers of `NTT⁻¹` and the multiplication by `R/256`, in one
pass: `lastCore` in each lane, eight times, with the zetas as immediates. -/
def ylast : Prog isa :=
  .seq (.block (([.mov .rdx (.reg .rdi)] : List Instr) ++ yconst .xmm7 7861508 ++ yconst .xmm8 5771523 ++
      yconst .xmm9 4404704))
    (rcxLoop 8 (lastLoads ++ toY lastCore ++ lastStores))

/-- `NTT⁻¹` with Montgomery scaling: the eight layers with `ibflyS`, whose
coefficients stay in `(-256 q, 256 q)`, the last two of them with the
multiplication by `R/256`, which is in `xmm11` (`ylast`). -/
def montInvBody : Prog isa :=
  .seq (.block ypro) (.seq (.block (yconst .xmm11 41978)) (.seq (ylay1 ibflyS 1760 zeta1R (-32))
    (.seq (ylay2 ibflyS 1248 zeta2R (-32)) (.seq (ylay4 ibflyS 736 zeta2R (-32))
      (.seq (ylay ibflyS 8 248 (-8)) (.seq (ylay ibflyS 16 120 (-8)) (.seq (ylay ibflyS 32 56 (-8))
        (.seq ylast (.block yepi)))))))))

def montNttInvAvx2 : Prog isa := montInvBody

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
  ⟨lazyNtt, montNttInvAvx2, montMulAvx2, addAvx2, subAvx2, Round.W1.highPack true,
    Round.lowBitsAvx2, Round.normLtAvx2, Round.makeHintAvx2, Round.W1.useHintPack true, Sample.Rej8.rej8 (some false),
    Sample.Mask4.expandMask4Avx2, Sample.Streams4.streams4Avx2, "_avx2", true, dotAvx2 4, dotAvx2 5, dotAvx2 6, dotAvx2 7,
    dotAvx2 8, Small.addWindows true, Pack.bitUnpackAvx2, Pack.unpackT1Avx2,
    Round.RowPack.rowPack true, Pack.bitPackAvx2, Sample.rejBoundedAvx2, "_avx2", "_avx2",
    Sample.Mask8.expandMask8 (some false), fun ℓ => some (Sample.Lanes.masksLanes false "_avx2" (Sample.Lanes.schedOf ℓ))⟩

end VG.Impl.MlDsa.X86_64.Arith
