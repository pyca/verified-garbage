module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx2

/-!
# ML-DSA on x86-64: the polynomial arithmetic with AVX2

The polynomial arithmetic on eight coefficients at a time, four in each 128-bit lane of
AVX2 registers: in each lane, the VEX.256 form of SSE2 code (`toY`,
`Impl/MlKem/X86_64/Avx.lean`) does what that code does to an `xmm`
register, with `q`, `-q⁻¹ mod 2³²` (and `2⁶⁴ mod q`) in both lanes of
`ymm15`, `ymm14` (and `ymm11`) (`yconsts`).

The NTT and its inverse are in `Shoup.lean`.

As in the SSE2 code, the products load the last eight coefficients of `h` to
`ymm6` first; the loop stores the first 248, and the last eight are stored
last. Every function clears the upper halves of the vector registers before
returning (`vzeroupper`). Every address and
branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop toY yconst)

/-- `q` in the doublewords of `ymm15` and `-q⁻¹ mod 2³²` in those of `ymm14`. -/
def yconsts : List Instr := yconst .xmm15 8380417 ++ yconst .xmm14 4236238847

/-- `vzeroupper`. -/
def yepi : List Instr := [.vop .vzeroupper]

/-! ## Products -/

/-- The constants and `2⁶⁴ mod q` in the doublewords of `ymm11`. -/
def ymulPro : List Instr := yconsts ++ yconst .xmm11 2365951

/-- The coefficients of `f`, `g` and `h` to `ymm3`, `ymm13` and `ymm5`. -/
def ymulLoads : List Instr :=
  [.vmovdquLoad .l256 .xmm3 (at_ .rsi 0), .vmovdquLoad .l256 .xmm13 (at_ .rdx 0),
    .vmovdquLoad .l256 .xmm5 (at_ .rdi 0)]

/-- Store `ymm3` to `h` and advance the three pointers. -/
def ymulTail : List Instr :=
  [.vmovdquStore .l256 (at_ .rdi 0) .xmm3, .alu .add .rdi (.imm 32), .alu .add .rsi (.imm 32),
    .alu .add .rdx (.imm 32)]

/-- The last eight coefficients, with those of `h` in `ymm6`, to `ymm3`. -/
def ymulLast (core : List Instr) : List Instr :=
  ([.vmovdquLoad .l256 .xmm3 (at_ .rsi 0), .vmovdquLoad .l256 .xmm13 (at_ .rdx 0),
    .vop (.vmovdqa .l256 .xmm5 .xmm6)] : List Instr) ++ toY core

/-- `mulFn` on eight coefficients at a time. -/
def ymulFn (core : List Instr) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .rdi), .vmovdquLoad .l256 .xmm6 (at_ .rdi 992)])
    (.seq (.seq (.block ymulPro) (.seq (rcxLoop 31 (ymulLoads ++ toY core ++ ymulTail)) (.block (ymulLast core))))
      (.block (([.vmovdquStore .l256 (at_ .rdi 0) .xmm3] : List Instr) ++ yepi)))

/-! ## Sums and differences -/

/-- The body of `add` and `sub` on eight coefficients at a time. -/
def yaccBody (op : XBinOp) (fix : List Instr) : List Instr :=
  ([.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rsi 0)] : List Instr) ++ toY (xb op .xmm0 .xmm1 :: fix) ++
    ([.vmovdquStore .l256 (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 32), .alu .add .rsi (.imm 32)] : List Instr)

def addAvx2 : Prog isa :=
  .seq (.block (yconst .xmm15 8380417)) (.seq (rcxLoop 32 (yaccBody .paddd (vcsub .xmm0 .xmm2))) (.block yepi))

def subAvx2 : Prog isa :=
  .seq (.block (yconst .xmm15 8380417)) (.seq (rcxLoop 32 (yaccBody .psubd (vcadd .xmm0 .xmm2))) (.block yepi))

end VG.Impl.MlDsa.X86_64.Arith
