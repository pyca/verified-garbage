module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx2

/-!
# ML-KEM on x86-64: K-PKE decryption with AVX2

`vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)` (`decrypt`),
in the steps of `Dec512.lean`, 16 coefficients at a time (32 for `m`). A
field of the ciphertext is moved to the top of a word but for its sign bit,
so that one rounded high product by `q` decompresses it.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Y

open VG VG.X86_64
open Z (ax r10Loop)

def yperm (d a : XReg) (o : BitVec 8) : Instr := .vop (.vpermq d a o)

/-! ## `u'` -/

/-- 16 values of `d` bits from `rdx`, each from bit `15 - d` of a word of `xmm0`. -/
def uFld (d : Nat) : List Instr :=
  [yld .xmm0 (at_ .rdx 0), yperm .xmm0 .xmm0 0x94, yb .vpshufb .xmm0 .xmm0 .xmm5] ++
  (if d = 10 then [] else [.vop (.vvar .vpsrlvd .l256 .xmm0 .xmm0 .xmm6), .vop (.vvar .vpsrlvq .l256 .xmm0 .xmm0 .xmm7)]) ++
  [yb .vpmullw .xmm0 .xmm0 .xmm4, ysh .psrlw .xmm0 .xmm0 1, yb .vpand .xmm0 .xmm0 .xmm3]

def uRows (d : Nat) : List Instr :=
  if d = 10 then [yrow .xmm5 235, yrow .xmm4 236, yrow .xmm3 237]
  else [yrow .xmm5 238, yrow .xmm6 239, yrow .xmm7 240, yrow .xmm4 241, yrow .xmm3 242]

/-- 16 coefficients of `u'`. -/
def uStep (d : Nat) : List Instr :=
  uFld d ++ [yb .vpmulhrsw .xmm0 .xmm0 .xmm15, yst (at_ .rcx 0) .xmm0, .alu .add .rdx (.imm (BitVec.ofNat 32 (2 * d))),
    .alu .add .rcx (.imm 32)]

/-! ## `ŝ` -/

def sRows : List Instr := [yrow .xmm5 199, yrow .xmm6 200]

/-- 16 coefficients of `ŝ[j]`, less `q`, to `xmm0`. -/
def sLd (j : Nat) : List Instr :=
  (if j = 0 then [yld .xmm0 (at_ .rdx 0), yperm .xmm0 .xmm0 0x94]
    else [yld .xmm0 (at_ .rdx (384 * j - 8)), yperm .xmm0 .xmm0 0xE9]) ++
  [yb .vpshufb .xmm0 .xmm0 .xmm5, ysh .psrlw .xmm1 .xmm0 4, .vop (.vpblendw .l256 .xmm0 .xmm0 .xmm1 0xAA),
    yb .vpand .xmm0 .xmm0 .xmm6, yb .vpsubw .xmm0 .xmm0 .xmm15]

def row12 (k : Nat) : Prog isa :=
  axLoop 32 16 (terms sLd k ++ sums ++ [yst (ax .rdi 0) .xmm0, .alu .add .rdx (.imm 24)])

/-! ## `m` -/

def mRows (d : Nat) : List Instr :=
  let o := if d = 4 then 243 else 246
  [yrow .xmm5 o, yrow .xmm6 (o + 1), yrow .xmm7 (o + 2), yrow .xmm8 249, yrow .xmm9 250]

/-- `q` is added to the words of `x` below 0. -/
def cadd (x t : XReg) : List Instr := [ysh .psraw t x 15, yb .vpand t t .xmm15, yb .vpaddw x x t]

/-- 16 coefficients of `v'` from the bytes of `x`, less those of `w` at `m`: ones where the bit of the message is set. -/
def mBits (x : XReg) (m : MemOp) : List Instr :=
  [yb .vpshufb x x .xmm5, yb .vpand x x .xmm6, yb .vpmullw x x .xmm7, yb .vpmulhrsw x x .xmm15, yld .xmm2 m] ++
  cadd .xmm2 .xmm3 ++ [yb .vpsubw x x .xmm2] ++ cadd x .xmm3 ++
  [yb .vpsubw .xmm3 .xmm8 x, yb .vpsubw x x .xmm9, yb .vpand x x .xmm3, ysh .psraw x x 15]

/-- 32 bits of `m`. -/
def mStep (d : Nat) : List Instr :=
  [.vbroadcasti128 .xmm0 (at_ .r11 0)] ++ mBits .xmm0 (at_ .rdi 0) ++
  [.vbroadcasti128 .xmm1 (at_ .r11 (4 * d - 16)), ysh .psrldq .xmm1 .xmm1 (BitVec.ofNat 8 (16 - 2 * d))] ++ mBits .xmm1 (at_ .rdi 32) ++
  [yb .vpacksswb .xmm0 .xmm0 .xmm1, yperm .xmm0 .xmm0 0xD8, .vpmovmskb .l256 .rax .xmm0, .store32 (at_ .r10 0) .rax,
    .alu .add .r11 (.imm (BitVec.ofNat 32 (4 * d))), .alu .add .rdi (.imm 64), .alu .add .r10 (.imm 4)]

/-- `vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)`. -/
def decrypt (k du dv : Nat) : Prog isa :=
  .seq (.block ([.leaSym .r9 yTbl, yrow .xmm15 0, .mov .r8 (.reg .rcx), .alu .add .r8 (.imm 2048)] ++ uRows du)) <|
  .seq (r10Loop (16 * k) (.block (uStep du))) <|
  .seq (.block ([.alu .sub .rcx (.imm (BitVec.ofNat 32 (512 * k))), .mov .r11 (.reg .r8)] ++ gRows)) <|
  .seq (r10Loop k (nttB fwdG)) <|
  .seq (.block (sRows ++ tRows ++ [.mov .r10 (.reg .rdi), .mov .rdi (.reg .r11), .mov .r11 (.reg .rdx), .mov .rdx (.reg .rsi)])) <|
  .seq (row12 k) <|
  .seq nttInv <|
  .seq (.block (mRows dv)) <|
  .seq (rcxLoop 8 (mStep dv))
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Y
