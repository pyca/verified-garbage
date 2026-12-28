module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Z
public import VerifiedGarbage.Impl.Fe48.X86_64.Halves
meta import VerifiedGarbage.Impl.Fe48.X86_64.P384Z
meta import VerifiedGarbage.Impl.Fe48.X86_64.Halves

/-!
# P-384 on x86-64 with AVX512_IFMA: the code of the 512-bit products

The instructions `alloc` writes for `colsZBlk` and `foldZBlk` (`P384Z.lean`), written out: the kernel checks proofs
about these lists, and choosing the registers is too much for it to evaluate. The halves' code is the code on `ymm`
registers of one half, `colsZY`, on `zmm` registers (`zOf`). Each `#guard` checks, when this file is compiled, that
the lists are what `alloc` gives.
-/

@[expose] public section

-- The interpreter looks up each constant extracted from a literal at every evaluation of it.
set_option compiler.extract_closed false

namespace VG.Impl.Fe48.X86_64.P384Z

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- An instruction on `ymm` registers on `zmm` registers: each half does what it does, a constant in both halves. -/
def zOf : Instr → Instr
  | .eop o => match Halves.wideO o with
    | some o' => .e5op o'
    | none => .eop o
  | .evLoad d m => .e5Broadcast d m
  | i => i

/-- The columns of one half: `ymm0`–`ymm7` times `ymm8`–`ymm11`, into `ymm16`–`ymm27`. -/
def colsZY : List Instr := [
  .eop (.bin .vpxorq (.hi .xmm31) (.hi .xmm31) (.hi .xmm31)),
  .eop (.vpmadd52 true (.hi .xmm31) (.lo .xmm0) (.lo .xmm8)),
  .eop (.bin .vpxorq (.hi .xmm30) (.hi .xmm30) (.hi .xmm30)),
  .eop (.vpmadd52 true (.hi .xmm30) (.lo .xmm1) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm30) (.lo .xmm0) (.lo .xmm9)),
  .eop (.bin .vpxorq (.hi .xmm29) (.hi .xmm29) (.hi .xmm29)),
  .eop (.vpmadd52 true (.hi .xmm29) (.lo .xmm2) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm29) (.lo .xmm1) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm29) (.lo .xmm0) (.lo .xmm10)),
  .eop (.bin .vpxorq (.hi .xmm28) (.hi .xmm28) (.hi .xmm28)),
  .eop (.vpmadd52 true (.hi .xmm28) (.lo .xmm3) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm28) (.lo .xmm2) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm28) (.lo .xmm1) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm28) (.lo .xmm0) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm27) (.hi .xmm27) (.hi .xmm27)),
  .eop (.vpmadd52 true (.hi .xmm27) (.lo .xmm4) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm27) (.lo .xmm3) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm27) (.lo .xmm2) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm27) (.lo .xmm1) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm26) (.hi .xmm26) (.hi .xmm26)),
  .eop (.vpmadd52 true (.hi .xmm26) (.lo .xmm5) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm26) (.lo .xmm4) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm26) (.lo .xmm3) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm26) (.lo .xmm2) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm25) (.hi .xmm25) (.hi .xmm25)),
  .eop (.vpmadd52 true (.hi .xmm25) (.lo .xmm6) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm25) (.lo .xmm5) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm25) (.lo .xmm4) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm25) (.lo .xmm3) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm24) (.hi .xmm24) (.hi .xmm24)),
  .eop (.vpmadd52 true (.hi .xmm24) (.lo .xmm7) (.lo .xmm8)),
  .eop (.vpmadd52 true (.hi .xmm24) (.lo .xmm6) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm24) (.lo .xmm5) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm24) (.lo .xmm4) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm23) (.hi .xmm23) (.hi .xmm23)),
  .eop (.vpmadd52 true (.hi .xmm23) (.lo .xmm7) (.lo .xmm9)),
  .eop (.vpmadd52 true (.hi .xmm23) (.lo .xmm6) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm23) (.lo .xmm5) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm22) (.hi .xmm22) (.hi .xmm22)),
  .eop (.vpmadd52 true (.hi .xmm22) (.lo .xmm7) (.lo .xmm10)),
  .eop (.vpmadd52 true (.hi .xmm22) (.lo .xmm6) (.lo .xmm11)),
  .eop (.bin .vpxorq (.hi .xmm21) (.hi .xmm21) (.hi .xmm21)),
  .eop (.vpmadd52 true (.hi .xmm21) (.lo .xmm7) (.lo .xmm11)), .evLoad (.hi .xmm16) (at_ .r10 960),
  .eop (.vpmadd52 false (.hi .xmm16) (.lo .xmm0) (.lo .xmm8)), .evLoad (.hi .xmm20) (at_ .r10 1888),
  .eop (.vpmadd52 false (.hi .xmm20) (.lo .xmm1) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm20) (.lo .xmm0) (.lo .xmm9)), .eop (.shift .vpsllq (.hi .xmm31) (.hi .xmm31) 4),
  .eop (.bin .vpaddq (.hi .xmm17) (.hi .xmm20) (.hi .xmm31)), .evLoad (.hi .xmm31) (at_ .r10 1920),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm2) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm1) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm0) (.lo .xmm10)), .eop (.shift .vpsllq (.hi .xmm30) (.hi .xmm30) 4),
  .eop (.bin .vpaddq (.hi .xmm18) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm31) (at_ .r10 1952),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm3) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm2) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm1) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm0) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm30) (.hi .xmm29) 4),
  .eop (.bin .vpaddq (.hi .xmm19) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm31) (at_ .r10 1984),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm4) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm3) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm2) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm1) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm30) (.hi .xmm28) 4),
  .eop (.bin .vpaddq (.hi .xmm20) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm31) (at_ .r10 2016),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm5) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm4) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm3) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm31) (.lo .xmm2) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm30) (.hi .xmm27) 4),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm30) (at_ .r10 2048),
  .eop (.vpmadd52 false (.hi .xmm30) (.lo .xmm6) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm30) (.lo .xmm5) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm30) (.lo .xmm4) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm30) (.lo .xmm3) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm29) (.hi .xmm26) 4),
  .eop (.bin .vpaddq (.hi .xmm30) (.hi .xmm30) (.hi .xmm29)), .evLoad (.hi .xmm29) (at_ .r10 2080),
  .eop (.vpmadd52 false (.hi .xmm29) (.lo .xmm7) (.lo .xmm8)),
  .eop (.vpmadd52 false (.hi .xmm29) (.lo .xmm6) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm29) (.lo .xmm5) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm29) (.lo .xmm4) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm28) (.hi .xmm25) 4),
  .eop (.bin .vpaddq (.hi .xmm29) (.hi .xmm29) (.hi .xmm28)), .evLoad (.hi .xmm28) (at_ .r10 2112),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm7) (.lo .xmm9)),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm6) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm5) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm27) (.hi .xmm24) 4),
  .eop (.bin .vpaddq (.hi .xmm24) (.hi .xmm28) (.hi .xmm27)), .evLoad (.hi .xmm28) (at_ .r10 2144),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm7) (.lo .xmm10)),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm6) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm27) (.hi .xmm23) 4),
  .eop (.bin .vpaddq (.hi .xmm25) (.hi .xmm28) (.hi .xmm27)),
  .eop (.bin .vpxorq (.hi .xmm28) (.hi .xmm28) (.hi .xmm28)),
  .eop (.vpmadd52 false (.hi .xmm28) (.lo .xmm7) (.lo .xmm11)), .eop (.shift .vpsllq (.hi .xmm27) (.hi .xmm22) 4),
  .eop (.bin .vpaddq (.hi .xmm28) (.hi .xmm28) (.hi .xmm27)), .evLoad (.hi .xmm27) (at_ .r10 2176),
  .eop (.bin .vpsubq (.hi .xmm26) (.hi .xmm28) (.hi .xmm27)), .eop (.shift .vpsllq (.hi .xmm28) (.hi .xmm21) 4),
  .evLoad (.hi .xmm27) (at_ .r10 2208), .eop (.bin .vpsubq (.hi .xmm27) (.hi .xmm28) (.hi .xmm27)),
  .eop (.vmovdqa64 (.hi .xmm21) (.hi .xmm31)), .eop (.vmovdqa64 (.hi .xmm22) (.hi .xmm30)),
  .eop (.vmovdqa64 (.hi .xmm23) (.hi .xmm29))]

#guard colsZY = alloc { cfgZ with z := false } colsZBlk.1 (colsZBlk.2.zipIdx.map fun (v, i) => (v, 16 + i))
#guard colsZY.map zOf = alloc cfgZ colsZBlk.1 (colsZBlk.2.zipIdx.map fun (v, i) => (v, 16 + i))

/-- The halves' columns in `ymm16`–`ymm27` and `ymm0`–`ymm11` (from `2^192`), added and folded into `ymm0`–`ymm7`. -/
def foldZI : List Instr := [
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm20) (.lo .xmm0)),
  .eop (.bin .vpaddq (.hi .xmm30) (.hi .xmm21) (.lo .xmm1)),
  .eop (.bin .vpaddq (.hi .xmm29) (.hi .xmm22) (.lo .xmm2)),
  .eop (.bin .vpaddq (.hi .xmm28) (.hi .xmm23) (.lo .xmm3)),
  .eop (.bin .vpaddq (.hi .xmm24) (.hi .xmm24) (.lo .xmm4)),
  .eop (.bin .vpaddq (.hi .xmm25) (.hi .xmm25) (.lo .xmm5)),
  .eop (.bin .vpaddq (.hi .xmm26) (.hi .xmm26) (.lo .xmm6)),
  .eop (.bin .vpaddq (.hi .xmm27) (.hi .xmm27) (.lo .xmm7)), .evLoad (.hi .xmm23) (at_ .r10 2240),
  .eop (.bin .vpsubq (.hi .xmm23) (.lo .xmm8) (.hi .xmm23)), .evLoad (.hi .xmm22) (at_ .r10 2272),
  .eop (.bin .vpsubq (.hi .xmm22) (.lo .xmm9) (.hi .xmm22)), .evLoad (.hi .xmm21) (at_ .r10 2304),
  .eop (.bin .vpsubq (.hi .xmm21) (.lo .xmm10) (.hi .xmm21)), .evLoad (.hi .xmm20) (at_ .r10 2336),
  .eop (.bin .vpsubq (.hi .xmm20) (.lo .xmm11) (.hi .xmm20)),
  .evMadd52Load false (.hi .xmm24) (.hi .xmm21) (at_ .r10 1024),
  .eop (.bin .vpaddq (.hi .xmm24) (.hi .xmm24) (.hi .xmm21)),
  .evMadd52Load false (.hi .xmm25) (.hi .xmm20) (at_ .r10 1024),
  .eop (.bin .vpaddq (.hi .xmm25) (.hi .xmm25) (.hi .xmm20)), .eop (.vpsraq (.lo .xmm15) (.hi .xmm21) 20),
  .eop (.shift .vpsllq (.lo .xmm15) (.lo .xmm15) 4), .eop (.bin .vpaddq (.hi .xmm25) (.hi .xmm25) (.lo .xmm15)),
  .eop (.vpsraq (.lo .xmm15) (.hi .xmm20) 20), .eop (.shift .vpsllq (.lo .xmm15) (.lo .xmm15) 4),
  .eop (.bin .vpaddq (.hi .xmm26) (.hi .xmm26) (.lo .xmm15)),
  .eop (.bin .vpaddq (.hi .xmm28) (.hi .xmm28) (.hi .xmm20)),
  .eop (.bin .vpaddq (.hi .xmm28) (.hi .xmm28) (.hi .xmm22)), .eop (.vpsraq (.lo .xmm15) (.hi .xmm28) 32),
  .eop (.bin .vpsubq (.hi .xmm20) (.hi .xmm22) (.hi .xmm20)),
  .eop (.bin .vpaddq (.hi .xmm20) (.lo .xmm15) (.hi .xmm20)), .eop (.shift .vpsrlq (.lo .xmm15) (.hi .xmm20) 16),
  .eop (.bin .vpaddq (.hi .xmm24) (.hi .xmm24) (.lo .xmm15)),
  .eop (.bin .vpaddq (.hi .xmm16) (.hi .xmm16) (.hi .xmm24)), .eop (.vpsraq (.lo .xmm15) (.hi .xmm16) 32),
  .eop (.bin .vpsubq (.lo .xmm15) (.lo .xmm15) (.hi .xmm24)),
  .eop (.bin .vpaddq (.hi .xmm17) (.hi .xmm17) (.hi .xmm25)), .eop (.vpsraq (.lo .xmm14) (.hi .xmm17) 32),
  .eop (.bin .vpsubq (.lo .xmm14) (.lo .xmm14) (.hi .xmm25)),
  .eop (.bin .vpaddq (.hi .xmm18) (.hi .xmm18) (.hi .xmm26)),
  .eop (.bin .vpaddq (.hi .xmm18) (.hi .xmm18) (.hi .xmm24)), .eop (.vpsraq (.lo .xmm13) (.hi .xmm18) 32),
  .eop (.bin .vpsubq (.hi .xmm24) (.hi .xmm24) (.hi .xmm26)),
  .eop (.bin .vpaddq (.hi .xmm24) (.lo .xmm13) (.hi .xmm24)),
  .eop (.bin .vpaddq (.hi .xmm19) (.hi .xmm19) (.hi .xmm27)),
  .eop (.bin .vpaddq (.hi .xmm19) (.hi .xmm19) (.hi .xmm25)), .eop (.vpsraq (.lo .xmm13) (.hi .xmm19) 32),
  .eop (.bin .vpsubq (.hi .xmm25) (.hi .xmm25) (.hi .xmm27)),
  .eop (.bin .vpaddq (.hi .xmm25) (.lo .xmm13) (.hi .xmm25)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm23)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm26)), .eop (.vpsraq (.lo .xmm13) (.hi .xmm31) 32),
  .eop (.bin .vpsubq (.hi .xmm26) (.hi .xmm26) (.hi .xmm23)),
  .eop (.bin .vpaddq (.hi .xmm26) (.lo .xmm13) (.hi .xmm26)),
  .eop (.bin .vpaddq (.hi .xmm30) (.hi .xmm30) (.hi .xmm22)),
  .eop (.bin .vpaddq (.hi .xmm30) (.hi .xmm30) (.hi .xmm27)), .eop (.vpsraq (.lo .xmm13) (.hi .xmm30) 32),
  .eop (.bin .vpsubq (.hi .xmm27) (.hi .xmm27) (.hi .xmm22)),
  .eop (.bin .vpaddq (.hi .xmm27) (.lo .xmm13) (.hi .xmm27)),
  .eop (.bin .vpaddq (.hi .xmm29) (.hi .xmm29) (.hi .xmm21)),
  .eop (.bin .vpaddq (.hi .xmm29) (.hi .xmm29) (.hi .xmm23)), .eop (.vpsraq (.hi .xmm22) (.hi .xmm29) 32),
  .eop (.bin .vpsubq (.hi .xmm23) (.hi .xmm23) (.hi .xmm21)),
  .eop (.bin .vpaddq (.hi .xmm23) (.hi .xmm22) (.hi .xmm23)), .evLoad (.hi .xmm22) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm22) (.hi .xmm16) (.hi .xmm22)), .evLoad (.hi .xmm21) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm21) (.lo .xmm15) (.hi .xmm21)),
  .eop (.bin .vpaddq (.lo .xmm0) (.hi .xmm22) (.hi .xmm21)), .evLoad (.hi .xmm22) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm22) (.hi .xmm17) (.hi .xmm22)), .evLoad (.hi .xmm21) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm21) (.lo .xmm14) (.hi .xmm21)),
  .eop (.bin .vpaddq (.hi .xmm22) (.hi .xmm22) (.hi .xmm21)), .eop (.shift .vpsrlq (.hi .xmm21) (.lo .xmm15) 16),
  .eop (.bin .vpaddq (.lo .xmm1) (.hi .xmm22) (.hi .xmm21)), .evLoad (.hi .xmm22) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm22) (.hi .xmm18) (.hi .xmm22)), .evLoad (.hi .xmm21) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm21) (.hi .xmm24) (.hi .xmm21)),
  .eop (.bin .vpaddq (.hi .xmm22) (.hi .xmm22) (.hi .xmm21)), .eop (.shift .vpsrlq (.hi .xmm21) (.lo .xmm14) 16),
  .eop (.bin .vpaddq (.lo .xmm2) (.hi .xmm22) (.hi .xmm21)), .evLoad (.hi .xmm22) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm22) (.hi .xmm19) (.hi .xmm22)), .evLoad (.hi .xmm21) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm21) (.hi .xmm25) (.hi .xmm21)),
  .eop (.bin .vpaddq (.hi .xmm22) (.hi .xmm22) (.hi .xmm21)), .eop (.shift .vpsrlq (.hi .xmm24) (.hi .xmm24) 16),
  .eop (.bin .vpaddq (.lo .xmm3) (.hi .xmm22) (.hi .xmm24)), .evLoad (.hi .xmm24) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm24) (.hi .xmm31) (.hi .xmm24)), .evLoad (.hi .xmm31) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm31) (.hi .xmm26) (.hi .xmm31)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm24) (.hi .xmm31)), .eop (.shift .vpsrlq (.hi .xmm25) (.hi .xmm25) 16),
  .eop (.bin .vpaddq (.lo .xmm4) (.hi .xmm31) (.hi .xmm25)), .evLoad (.hi .xmm31) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm31) (.hi .xmm30) (.hi .xmm31)), .evLoad (.hi .xmm30) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm30) (.hi .xmm27) (.hi .xmm30)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm30)), .eop (.shift .vpsrlq (.hi .xmm30) (.hi .xmm26) 16),
  .eop (.bin .vpaddq (.lo .xmm5) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm31) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm31) (.hi .xmm29) (.hi .xmm31)), .evLoad (.hi .xmm30) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm30) (.hi .xmm23) (.hi .xmm30)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm30)), .eop (.shift .vpsrlq (.hi .xmm30) (.hi .xmm27) 16),
  .eop (.bin .vpaddq (.lo .xmm6) (.hi .xmm31) (.hi .xmm30)), .evLoad (.hi .xmm31) (at_ .r10 1056),
  .eop (.bin .vpandq (.hi .xmm31) (.hi .xmm28) (.hi .xmm31)), .evLoad (.hi .xmm30) (at_ .r10 1088),
  .eop (.bin .vpshufb (.hi .xmm30) (.hi .xmm20) (.hi .xmm30)),
  .eop (.bin .vpaddq (.hi .xmm31) (.hi .xmm31) (.hi .xmm30)), .eop (.shift .vpsrlq (.hi .xmm30) (.hi .xmm23) 16),
  .eop (.bin .vpaddq (.lo .xmm7) (.hi .xmm31) (.hi .xmm30))]

#guard foldZI = alloc cfgF foldZBlk.1 foldZBlk.2.zipIdx

/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`, whose limbs are below `2^52`, into `ymm0`–`ymm7`. -/
def mulZI : List Instr := insZ ++ colsZY.map zOf ++ extZ ++ foldZI

#guard mulZI = mulZCode

end VG.Impl.Fe48.X86_64.P384Z
