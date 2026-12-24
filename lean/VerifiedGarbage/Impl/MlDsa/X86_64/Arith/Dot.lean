module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Ntt

/-!
# ML-DSA on x86-64: a row's sum of products, four coefficients at a time

`vg_mldsa_dot{c}` sums the products of the coefficients of `c` pairs
of polynomials `a[j]`, `b[j]` (each below `3 q`) in quadwords: `pmuludq`
multiplies the even doublewords of its operands, and `pshufd` moves the odd
ones there, so `xmm5` accumulates the products of the even coefficients and
`xmm6` those of the odd ones (`dotMac`, and `dotFst` for the first product).
A sum of at most seven products is below `63 q² < 2³² q`, so one Montgomery
reduction of each quadword (`vredc`), merged as in `vmont`, leaves the sum
times `2⁻³²` below `2 q` (`dotRed`).

The SSE2 code (`dotSse2`), whose inverse NTT is not scaled, multiplies each
sum by `2⁶⁴ mod q` (in `xmm11`, `mulPro`) with `vmont` and reduces it
(`dotPlain`), which cancels the `2⁻³²`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop)

/-- The constants and `2⁶⁴ mod q` in the doublewords of `xmm11`. -/
def mulPro : List Instr :=
  vconsts ++ ([.mov32 .rax (.imm 2365951), .xop (.movq .xmm11 .rax), .xop (.pshufd .xmm11 .xmm11 0)] : List Instr)

/-- The products of the doublewords of `xmm0` and `xmm1` in the quadwords of
`xmm5` (even doublewords) and `xmm6` (odd ones). -/
def dotFst : List Instr :=
  [.xop (.pshufd .xmm6 .xmm0 0xF5), .xop (.pshufd .xmm3 .xmm1 0xF5), xb .pmuludq .xmm6 .xmm3,
    xb .pmuludq .xmm0 .xmm1, xmov .xmm5 .xmm0]

/-- The products of the doublewords of `xmm0` and `xmm1` added to the
quadwords of `xmm5` (even doublewords) and `xmm6` (odd ones). -/
def dotMac : List Instr :=
  [.xop (.pshufd .xmm2 .xmm0 0xF5), .xop (.pshufd .xmm3 .xmm1 0xF5), xb .pmuludq .xmm2 .xmm3,
    xb .pmuludq .xmm0 .xmm1, xb .paddq .xmm5 .xmm0, xb .paddq .xmm6 .xmm2]

/-- The `j`th product: the first one starts the sums, the others are added to them. -/
def dotOp : Nat → List Instr
  | 0 => dotFst
  | _ + 1 => dotMac

/-- The sums' Montgomery reductions: `(P + m q) / 2³²` of each quadword, in
`[0, 2q)`, merged into the doublewords of `xmm5`. -/
def dotRed : List Instr :=
  vredc .xmm5 .xmm2 ++ ([.xop (.shift .psrlq .xmm5 32)] : List Instr) ++ vredc .xmm6 .xmm2 ++ [xb .por .xmm5 .xmm6]

/-- The sum times `2⁻³²`, times `2⁶⁴ mod q` (in `xmm11`) times `2⁻³²`: the sum
modulo `q`. -/
def dotPlain : List Instr := vmont .xmm5 .xmm11 .xmm11 .xmm2 .xmm4 ++ vcsub .xmm5 .xmm2

/-- The coefficients of `a[j]` and `b[j]`. -/
def dotLoadsS (j : Nat) : List Instr := [.movdquLoad .xmm0 (at_ .r10 (1024 * j)), .movdquLoad .xmm1 (at_ .rdx (1024 * j))]

/-- Four coefficients of the sum of the `c` products. -/
def dotBodyS (c : Nat) : List Instr :=
  (List.range c).flatMap (fun j => dotLoadsS j ++ dotOp j) ++ dotRed ++ dotPlain ++
    [.movdquStore (at_ .r8 0) .xmm5, .alu .add .r8 (.imm 16), .alu .add .r10 (.imm 16), .alu .add .rdx (.imm 16)]

/-- `vg_mldsa_dot{c}`: the sum of the `c` products. -/
def dotSse2 (c : Nat) : Prog isa :=
  .seq (.block (mulPro ++ [.mov .r8 (.reg .rdi), .mov .r10 (.reg .rsi)])) (rcxLoop 64 (dotBodyS c))

end VG.Impl.MlDsa.X86_64.Arith
