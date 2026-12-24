module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx2

/-!
# ML-DSA on x86-64: the polynomial arithmetic with AVX2

The polynomial arithmetic on eight coefficients at a time, four in each 128-bit lane of
AVX2 registers: in each lane, the VEX.256 form of SSE2 code (`toY`,
`Impl/MlKem/X86_64/Avx.lean`) does what that code does to an `xmm`
register, with `q` and `-q⁻¹ mod 2³²` in both lanes of `ymm15` and `ymm14`
(`yconsts`).

The NTT and its inverse are in `Shoup.lean`.

Every function clears the upper halves of the vector registers before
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

/-- The body of `subAvx2`: a sum or difference by `op`, and `fix`, on eight coefficients at a time. -/
def yaccBody (op : XBinOp) (fix : List Instr) : List Instr :=
  ([.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rsi 0)] : List Instr) ++ toY (xb op .xmm0 .xmm1 :: fix) ++
    ([.vmovdquStore .l256 (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 32), .alu .add .rsi (.imm 32)] : List Instr)

def subAvx2 : Prog isa :=
  .seq (.block (yconst .xmm15 8380417)) (.seq (rcxLoop 32 (yaccBody .psubd (vcadd .xmm0 .xmm2))) (.block yepi))

end VG.Impl.MlDsa.X86_64.Arith
