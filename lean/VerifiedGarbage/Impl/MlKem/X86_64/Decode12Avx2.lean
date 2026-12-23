module

public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2

/-!
# ML-KEM on x86-64: the constants of 12-bit decoding with AVX2

What the check of an encapsulation key with AVX2 (`CheckEkAvx2.lean`) loads to
decode eight coefficients at a time from 12 bytes, in the doublewords of an
AVX2 register, as `vg_mlkem_sample_ntt4_avx2` computes its candidates
(`Sample4.vcand`): the masks with which `vpshufb` puts the two bytes of a value
in the low half of its doubleword (`ymm8`; `ymm12` for the last group, loaded
from 4 bytes before it, as a load of 16 bytes there would read past the end),
the shifts of `vpsrlvd` (`ymm9`), the mask of 12 bits (`ymm10`) and `q`
(`ymm11`).
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- The constants of four quadwords (from the lowest) that the AVX2 code of
ML-KEM loads (`yconst4`), one after the other: the words of the static
`VG_MLKEM_YCONSTS`. -/
def ytab : List (BitVec 64) := [
  0x8080020180800100, 0x8080050480800403, 0x8080080780800706, 0x80800b0a80800a09,
  0x8080060580800504, 0x8080090880800807, 0x80800c0b80800b0a, 0x80800f0e80800e0d]

/-- The index in `ytab` of the constant `q₀, q₁, q₂, q₃` among those of the
quadwords `ws`, four at a time (their number if it is none of them). -/
def yfind (q₀ q₁ q₂ q₃ : BitVec 64) : List (BitVec 64) → Nat
  | a :: b :: c :: d :: t => if a = q₀ ∧ b = q₁ ∧ c = q₂ ∧ d = q₃ then 0 else yfind q₀ q₁ q₂ q₃ t + 1
  | _ => 0

/-- `ymm r` set to the quadwords `q₀, q₁, q₂, q₃` (from the lowest), from the
static `VG_MLKEM_YCONSTS` of them all (`ytab`), whose address goes to `rax`. -/
def yconst4 (r : XReg) (q₀ q₁ q₂ q₃ : BitVec 64) : List Instr :=
  [.leaSym .rax "VG_MLKEM_YCONSTS",
    .vmovdquTbl r (at_ .rax (32 * yfind q₀ q₁ q₂ q₃ ytab)) "VG_MLKEM_YCONSTS" ytab]

/-- The constants: the masks of `vpshufb` (`ymm8`, and `ymm12` for the last
group), the shifts (`ymm9`), `0xfff` (`ymm10`) and `q` (`ymm11`). -/
def d12Consts : List Instr :=
  yconst4 .xmm8 0x8080020180800100 0x8080050480800403 0x8080080780800706 0x80800b0a80800a09 ++
    yconst4 .xmm12 0x8080060580800504 0x8080090880800807 0x80800c0b80800b0a 0x80800f0e80800e0d ++
    [.movImm64 .rax 0x0000000400000000, .vop (.vmovq .xmm9 .rax), .vop (.vpbroadcastq .l256 .xmm9 .xmm9)] ++
    yconst .xmm10 0xfff ++ yconst .xmm11 3329

end VG.Impl.MlKem.X86_64
