module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512

/-!
# ML-DSA on x86-64: the encoding of `w₁` with AVX-512

`useHintPackZ` and `highPackZ` (`vg_mldsa_use_hint_pack_avx512`,
`vg_mldsa_high_pack_avx512`) take 64 coefficients at a time, sixteen to each
`zmm` register, and do in each 128-bit lane what `halfX` does, but with
logical shifts (`vpsraw` has no EVEX form in the model): where `hintX` masks
the hint by the sign of a word, `(x >>> 15) & h` is the same for a hint of 0
or 1 (`hintZ`), and `modZ` multiplies by the sign bit instead of masking with
it. Doubleword `k` of lane `l` of `zmm4` then holds the four fields of
coefficients `16 k + 4 l` to `16 k + 4 l + 3`: `vpermw` puts them in order,
and for fields of 6 bits `vpshufb` and `vpermt2d` close the gaps
(`vpermw` leaves each lane in the order `put6Y`'s `vpshufb` takes).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round.W1

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb)
open VG.Impl.MlDsa.X86_64.Round.Avx512 (zconst zsh)

/-- `f` in `xmm1`, plus 1 if `r₀ > 0` and less 1 if not, in `xmm0`, where the hint in `xmm2` and `xmm3` is 1; `c` in `xmm0`. -/
def hintZ (g : Nat) : List Instr :=
  [zb .vpackssdw .xmm2 .xmm2 .xmm3, zb .vpmulhw .xmm1 .xmm0 .xmm9, zsh .vpsrlw .xmm1 .xmm1 (wS g), zb .vpmullw .xmm3 .xmm1 .xmm14,
    zb .vpaddw .xmm3 .xmm3 .xmm15, zb .vpsubw .xmm3 .xmm3 .xmm0, zsh .vpsrlw .xmm3 .xmm3 15, zb .vpandq .xmm3 .xmm3 .xmm2,
    zb .vpaddw .xmm3 .xmm3 .xmm3, zb .vpsubw .xmm0 .xmm1 .xmm2, zb .vpaddw .xmm0 .xmm0 .xmm3]

/-- `x` modulo `m`, for `-1 ≤ x ≤ m`. -/
def modZ (u : Bool) (g : Nat) : List Instr :=
  if g = g32 then [zb .vpandq .xmm0 .xmm0 .xmm10]
  else (if u then [zsh .vpsrlw .xmm1 .xmm0 15, zb .vpmullw .xmm1 .xmm1 .xmm10, zb .vpaddw .xmm0 .xmm0 .xmm1] else []) ++
    [zb .vpsubw .xmm1 .xmm0 .xmm10, zsh .vpsrlw .xmm1 .xmm1 15, zb .vpmullw .xmm0 .xmm0 .xmm1]

/-- Eight fields from each lane, in four doublewords of `d`. -/
def halfZX (u : Bool) (g : Nat) (d : XReg) : List Instr :=
  [zb .vpaddd .xmm0 .xmm0 .xmm8, zb .vpaddd .xmm1 .xmm1 .xmm8, zsh .vpsrld .xmm0 .xmm0 8, zsh .vpsrld .xmm1 .xmm1 8,
    zb .vpackssdw .xmm0 .xmm0 .xmm1] ++
  (if u then hintZ g else [zb .vpmulhw .xmm0 .xmm0 .xmm9, zsh .vpsrlw .xmm0 .xmm0 (wS g)]) ++ modZ u g ++ [zb .vpmaddwd d .xmm0 .xmm11]

/-- The fields of the coefficients at byte `o`, and 64 further, to `d`. -/
def halfZ (u : Bool) (g o : Nat) (d : XReg) : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rsi o), .vmovdqu32Load .xmm1 (at_ .rsi (o + 64))] ++
    (if u then [.vmovdqu32Load .xmm2 (at_ .rdi o), .vmovdqu32Load .xmm3 (at_ .rdi (o + 64))] else []) ++ halfZX u g d

/-- Sixty-four fields, sixteen to each lane of `zmm4`. -/
def bodyZ (u : Bool) (g : Nat) : List Instr :=
  halfZ u g 0 .xmm4 ++ halfZ u g 128 .xmm0 ++ [zb .vpackssdw .xmm4 .xmm4 .xmm0, zb .vpmaddwd .xmm4 .xmm4 .xmm12]

/-- Where the fields of coefficients `4 i` to `4 i + 3` are. -/
def zsrc (i : Nat) : Nat := 4 * (i % 4) + i / 4

/-- The fields of 6 bits that doubleword `e` takes: those of `put6Y`'s order in each lane. -/
def zsrc6 (e : Nat) : Nat := zsrc (4 * (e / 4) + [0, 2, 1, 3].getD (e % 4) 0)

/-- Four words, or eight bytes, to a quadword. -/
def q4 (w : Nat) (f : Nat → Nat) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range (64 / w)).foldr (fun k acc => f (64 / w * i + k) + 2 ^ w * acc) 0)

/-- The rows of `vpermw` (fields of 4 and of 6 bits), `vpshufb` (`w1Tab`'s, in each lane) and `vpermt2d`. -/
def w1ZTab : List (BitVec 64) :=
  (List.range 8).map (q4 16 fun k => if k < 16 then 2 * zsrc k else 0) ++
  (List.range 8).map (q4 16 fun k => 2 * zsrc6 (k / 2) + k % 2) ++
  (List.range 8).map (fun i => w1Tab.getD (i % 2) 0) ++
  (List.range 8).map (q4 32 fun k => if k < 12 then 4 * (k / 3) + k % 3 else 0)

def w1ZTabName : String := "VG_MLDSA_W1_AVX512"

def zrow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d (at_ .rax (64 * k)) w1ZTabName w1ZTab

/-- The rows, before the constants overwrite `rax`. -/
def tabsZ (g : Nat) : List Instr :=
  .leaSym .rax w1ZTabName :: (if g = g32 then [zrow .xmm5 0] else [zrow .xmm5 1, zrow .xmm6 2, zrow .xmm7 3])

/-- The constants in each doubleword. -/
def cstsZ (u : Bool) (g : Nat) : List Instr :=
  zconst .xmm8 (BitVec.ofNat 32 (g + 255)) ++ zconst .xmm9 (two (wM g)) ++ zconst .xmm10 (two (wC g)) ++
    zconst .xmm11 (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1)) ++ zconst .xmm12 (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1)) ++
    (if u then zconst .xmm14 (two (g / 128)) ++ zconst .xmm15 (two (g / 256)) else [])

/-- The fields of 64 coefficients, in order, to `[r8]`, and `r8` after them. -/
def putZ (g : Nat) : List Instr :=
  if g = g32 then [.zop (.vpermw .xmm4 .xmm5 .xmm4), .vmovdquStore .l256 (at_ .r8 0) .xmm4, .alu .add .r8 (.imm 32)]
  else [.zop (.vpermw .xmm4 .xmm5 .xmm4), zb .vpshufb .xmm4 .xmm4 .xmm6, .zop (.vpermt2d .xmm4 .xmm7 .xmm4),
    .vmovdquStore .l256 (at_ .r8 0) .xmm4, .zop (.vextracti32x4 .xmm0 .xmm4 2), .vmovdquStore .l128 (at_ .r8 32) .xmm0,
    .alu .add .r8 (.imm 48)]

/-- 64 coefficients. -/
def stepZ (u : Bool) (g : Nat) : List Instr :=
  bodyZ u g ++ (putZ g ++ ((if u then [.alu .add .rdi (.imm 256)] else []) ++
    ([.alu .add .rsi (.imm 256), .alu .sub .rcx (.imm 1)] : List Instr)))

/-- All of them, for `γ₂ = g`. -/
def allZ (u : Bool) (g : Nat) : Prog isa :=
  .seq (.block (tabsZ g ++ (cstsZ u g ++ ([.mov32 .rcx (.imm 4)] : List Instr)))) (.loop (.block (stepZ u g)) .ne)

def w1Z (u : Bool) : Prog isa :=
  .seq (.block (pro u)) (.seq (.ite .e (allZ u g32) (allZ u g88)) (.block [.vop .vzeroupper]))

/-- `vg_mldsa_high_pack_avx512`. -/
def highPackZ : Prog isa := w1Z false

/-- `vg_mldsa_use_hint_pack_avx512`. -/
def useHintPackZ : Prog isa := w1Z true

end VG.Impl.MlDsa.X86_64.Round.W1
