module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Round

/-!
# ML-DSA on x86-64: sums, rounding and hints with AVX-512

`vg_mldsa_add_avx512`, `vg_mldsa_sub_avx512`, `vg_mldsa_low_bits_avx512`,
`vg_mldsa_norm_lt_avx512` and `vg_mldsa_make_hint_avx512` compute what the
functions of `AddSub.lean` and `Round.lean` do, on sixteen coefficients at a
time, in the doublewords of `zmm` registers.

`Decompose`: as `2⁹` divides `2γ₂`, the quotient `f = ⌊(a + γ₂ - 1)/(2γ₂)⌋`
is `⌊c / (2γ₂/2⁹)⌋` for `c = ⌊(a + γ₂ - 1)/2⁹⌋`, which is less than `2¹⁵`:
a product of words (`vpmaddwd`) and a shift give it (`quot`). Then `r₁` is `f`,
or 0 if `f = m`, and `r₀ = a - r₁ · 2γ₂`.

There is no branch on data: the functions branch once on the public `γ₂` (and
the bound of the norm), and every address depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round.Avx512

open VG VG.X86_64
open VG.Impl.MlKem.X86_64 (rcxLoop yconst at_)
open VG.Impl.MlDsa.X86_64.Arith (yepi)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb zadd)

/-- `v` in each doubleword of `zmm r`, through `rax`. -/
def zconst (r : XReg) (v : BitVec 32) : List Instr := yconst r v ++ [.zop (.vpbroadcastq r r)]

/-- `d ← a` shifted by the constant `n`. -/
def zsh (op : ZShiftOp) (d a : XReg) (n : Nat) : Instr := .zop (.vshift op d a (BitVec.ofNat 8 n))

def zld (d : XReg) (p : Reg) : Instr := .vmovdqu32Load d (at_ p 0)
def zst (p : Reg) (r : XReg) : Instr := .vmovdqu32Store (at_ p 0) r

/-! ## Sums and differences -/

def addZ : Prog isa :=
  .seq (.block (zconst .xmm15 qImm)) (.seq (rcxLoop 16 [zld .xmm0 .rdi, zld .xmm1 .rsi, zb .vpaddd .xmm0 .xmm0 .xmm1,
    zb .vpsubd .xmm1 .xmm0 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1, zst .rdi .xmm0, zadd .rdi 1, zadd .rsi 1]) (.block yepi))

def subZ : Prog isa :=
  .seq (.block (zconst .xmm15 qImm)) (.seq (rcxLoop 16 [zld .xmm0 .rdi, zld .xmm1 .rsi, zb .vpsubd .xmm0 .xmm0 .xmm1,
    zb .vpaddd .xmm1 .xmm0 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1, zst .rdi .xmm0, zadd .rdi 1, zadd .rsi 1]) (.block yepi))

/-! ## `Decompose` -/

/-- The multiplier and the shift of `quot`. -/
def qMul (g : Nat) : Nat := if g = g32 then 16401 else 22551
def qSh (g : Nat) : Nat := if g = g32 then 24 else 23

/-- The constants of `high`: `γ₂ - 1`, the multiplier, and `m - 1` as a mask or `m`. -/
def highCst (g : Nat) : List Instr :=
  zconst .xmm15 (BitVec.ofNat 32 (g - 1)) ++ zconst .xmm14 (BitVec.ofNat 32 (qMul g)) ++
    zconst .xmm13 (BitVec.ofNat 32 (if g = g32 then 15 else 44))

/-- `d ← r₁` of `a`, through `t`. -/
def high (g : Nat) (d a t : XReg) : List Instr :=
  [zb .vpaddd d a .xmm15, zsh .vpsrld d d 9, zb .vpmaddwd d d .xmm14, zsh .vpsrld d d (qSh g)] ++
    if g = g32 then [zb .vpandq d d .xmm13]
    else [zb .vpsubd t d .xmm13, zsh .vpsrad t t 31, zb .vpandq d d t]

/-- `d ← d · 2γ₂`, for `d < m`, through `t`. -/
def twoG (g : Nat) (d t : XReg) : List Instr :=
  if g = g32 then [zsh .vpslld t d 9, zsh .vpslld d d 19, zb .vpsubd d d t]
  else [zb .vpmullw d d .xmm11, zsh .vpslld d d 11]

/-- `γ₂` compared, `ptr` to `r10`, then `cst` and sixteen times `body` for the `γ₂`. -/
def byGamma (r ptr : Reg) (cst body : Nat → List Instr) (e : List Instr) : Prog isa :=
  .seq (.block (gammaCmp r ++ ([.mov .r10 (.reg ptr)] : List Instr)))
    (.seq (.ite .e (.seq (.block (cst g32)) (rcxLoop 16 (body g32))) (.seq (.block (cst g88)) (rcxLoop 16 (body g88)))) (.block e))

def lowBitsZ : Prog isa :=
  byGamma .rsi .rdx (fun g => highCst g ++ zconst .xmm12 qImm ++ zconst .xmm11 93)
    (fun g => [zld .xmm0 .rdi] ++ high g .xmm1 .xmm0 .xmm2 ++ twoG g .xmm1 .xmm2 ++
      [zb .vpsubd .xmm0 .xmm0 .xmm1, zb .vpaddd .xmm1 .xmm0 .xmm12, zb .vpminud .xmm0 .xmm0 .xmm1,
        zst .r10 .xmm0, zadd .rdi 1, zadd .r10 1]) yepi

/-! ## The norm

`a` is too large if `b ≤ a ≤ q - b`: if `a - b`, unsigned, is less than
`q + 1 - 2b`, for a `b` first made at most `(q + 1)/2`, which changes nothing.
The least of the `a - b` tells. -/

/-- The least of the doublewords of `zmm r` to all of them, through `t`. -/
def least (r t : XReg) : List Instr :=
  [.zop (.vshufi32x4 t r r 0x4E), zb .vpminud r r t, .zop (.vshufi32x4 t r r 0xB1), zb .vpminud r r t,
    .zop (.vpshufd t r 0x4E), zb .vpminud r r t, .zop (.vpshufd t r 0xB1), zb .vpminud r r t]

def normLtZ : Prog isa :=
  .seq (.block [.mov32 .rsi (.reg .rsi), .alu32 .cmp .rsi (.imm 4190209)]) <|
  .seq (.ite .b (.block []) (.block [.mov32 .rsi (.imm 4190209)])) <|
  .seq (.block ([.mov32 .rax (.reg .rsi), .vop (.vmovq .xmm15 .rax), .vop (.vpbroadcastd .l256 .xmm15 .xmm15),
    .zop (.vpbroadcastq .xmm15 .xmm15)] ++ zconst .xmm0 0xFFFFFFFF)) <|
  .seq (rcxLoop 16 [zld .xmm1 .rdi, zb .vpsubd .xmm1 .xmm1 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1, zadd .rdi 1]) <|
  .block (least .xmm0 .xmm1 ++ [.movqR .rax .xmm0, .mov32 .rax (.reg .rax), .alu .add .rsi (.reg .rsi), .alu .add .rax (.reg .rsi),
    .alu .sub .rax (.imm 8380418), .shift .shr .rax 63, .alu .xor .rax (.imm 1)] ++ yepi)

/-! ## The hints -/

/-- The sum of the doublewords of `zmm r` to all of them, through `t`. -/
def total (r t : XReg) : List Instr :=
  [.zop (.vshufi32x4 t r r 0x4E), zb .vpaddd r r t, .zop (.vshufi32x4 t r r 0xB1), zb .vpaddd r r t,
    .zop (.vpshufd t r 0x4E), zb .vpaddd r r t, .zop (.vpshufd t r 0xB1), zb .vpaddd r r t]

def makeHintZ : Prog isa :=
  byGamma .rdx .rcx (fun g => highCst g ++ zconst .xmm12 qImm ++ zconst .xmm11 63 ++ zconst .xmm10 0)
    (fun g => [zld .xmm0 .rsi, zld .xmm1 .rdi, zb .vpaddd .xmm1 .xmm1 .xmm0, zb .vpsubd .xmm2 .xmm1 .xmm12, zb .vpminud .xmm1 .xmm1 .xmm2] ++
      high g .xmm3 .xmm0 .xmm2 ++ high g .xmm0 .xmm1 .xmm2 ++
      [zb .vpxord .xmm0 .xmm0 .xmm3, zb .vpaddd .xmm0 .xmm0 .xmm11, zsh .vpsrld .xmm0 .xmm0 6, zb .vpaddd .xmm10 .xmm10 .xmm0,
        zst .r10 .xmm0, zadd .rdi 1, zadd .rsi 1, zadd .r10 1])
    (total .xmm10 .xmm0 ++ [.movqR .rax .xmm10, .mov32 .rax (.reg .rax)] ++ yepi)

end VG.Impl.MlDsa.X86_64.Round.Avx512
