module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecAvx2

/-!
# ML-KEM on x86-64: K-PKE encryption with AVX2

`vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)`
(`encrypt`), in the steps of `Enc512.lean`, 16 coefficients at a time.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Y

open VG VG.X86_64
open Z (ax r10Loop)

/-! ## `e₂ + μ` -/

/-- The halves of `m`, and the constants of `muStep`. -/
def muRows : List Instr :=
  [.vbroadcasti128 .xmm3 (at_ .r8 0), .vbroadcasti128 .xmm4 (at_ .r8 16), yrow .xmm5 230, yrow .xmm6 231, yrow .xmm9 232,
    yrow .xmm7 233, yrow .xmm8 234]

/-- 16 coefficients of `μ`, of the word of `x` whose place is in `xmm7`, added to those at `m`. -/
def muHalf (x : XReg) (m : MemOp) : List Instr :=
  [yb .vpshufb .xmm0 x .xmm7, yb .vpand .xmm0 .xmm0 .xmm5, yb .vpmullw .xmm0 .xmm0 .xmm9, ysh .psraw .xmm0 .xmm0 15,
    yb .vpand .xmm0 .xmm0 .xmm6, .vbinLoad .vpaddw .l256 .xmm0 .xmm0 m, yst m .xmm0]

def muStep : List Instr :=
  muHalf .xmm3 (at_ .rax 0) ++ muHalf .xmm4 (at_ .rax 256) ++ [yb .vpaddw .xmm7 .xmm7 .xmm8, .alu .add .rax (.imm 32)]

/-! ## Compression -/

/-- The first row of the table for `Compress_d`. -/
def cRow (d : Nat) : Nat := if d = 10 then 202 else if d = 11 then 209 else if d = 4 then 216 else 223

/-- The constants of `cStep`. -/
def cRows (d : Nat) : List Instr :=
  [yrow .xmm12 (cRow d), yrow .xmm10 (cRow d + 1), yrow .xmm11 (cRow d + 2), yrow .xmm7 (cRow d + 3), yrow .xmm6 (cRow d + 4),
    yrow .xmm5 (cRow d + 5), yrow .xmm4 (cRow d + 6), yrow .xmm9 201, yrow .xmm8 197]

/-- `Compress_d` of 16 coefficients of the sum of the polynomials at `rdi` and `rdx`, from byte `o`, to
`x`, and each two of them next to each other in a doubleword. -/
def cLd (x t : XReg) (o : Nat) : List Instr :=
  [yld x (at_ .rdi o), .vbinLoad .vpaddw .l256 x x (at_ .rdx o), yb .vpaddw x x .xmm12] ++ mt x t .xmm10 .xmm11 ++ cadd x t ++
  [yb .vpsubw x .xmm9 x, yb .vpmullw x x .xmm8, yb .vpand x x .xmm7, yb .vpmaddwd x x .xmm6]

/-- 4 values of `d` bits next to each other in each quadword. -/
def quads (d : Nat) (x : XReg) : List Instr :=
  [.vop (.vvar .vpsllvd .l256 x x .xmm5), ysh .psrlq x x (BitVec.ofNat 8 (32 - 2 * d))]

/-- 8 values of `d` bits next to each other in each half, with `t` as a temporary. -/
def oct (d : Nat) (x t : XReg) : List Instr :=
  [ysh .psrldq t x 8, ysh .psllq t t (BitVec.ofNat 8 (4 * d)), yb .vpor x x t]

/-- The low 16 bytes of `xmm0` to `[r11]`, and those of its high half to `[r11 + d]`. -/
def out2 (d : Nat) : List Instr :=
  [.vmovdquStore .l128 (at_ .r11 0) .xmm0, .vop (.vextracti128 .xmm0 .xmm0 1), .vmovdquStore .l128 (at_ .r11 d) .xmm0]

/-- How many coefficients at a time. -/
def cN (d : Nat) : Nat := if d = 4 then 64 else if d = 5 then 32 else 16

/-- `cN d` values of `d` bits to `r11`. -/
def cPack (d : Nat) : List Instr :=
  if d = 10 then cLd .xmm0 .xmm1 0 ++ quads 10 .xmm0 ++ [yb .vpshufb .xmm0 .xmm0 .xmm4] ++ out2 10
  else if d = 11 then
    cLd .xmm0 .xmm1 0 ++ quads 11 .xmm0 ++
    [ysh .psrldq .xmm1 .xmm0 8, ysh .psllq .xmm1 .xmm1 44, .vop (.vvar .vpsrlvq .l256 .xmm0 .xmm0 .xmm4), yb .vpor .xmm0 .xmm0 .xmm1] ++
    out2 11
  else if d = 4 then
    cLd .xmm0 .xmm2 0 ++ ((List.range 3).flatMap fun i =>
      cLd .xmm1 .xmm2 (32 * (i + 1)) ++ [ysh .pslld .xmm1 .xmm1 (BitVec.ofNat 8 (8 * (i + 1))), yb .vpor .xmm0 .xmm0 .xmm1]) ++
    [yb .vpshufb .xmm0 .xmm0 .xmm5, .vop (.vpermd .xmm0 .xmm4 .xmm0), yst (at_ .r11 0) .xmm0]
  else
    cLd .xmm0 .xmm2 0 ++ quads 5 .xmm0 ++ oct 5 .xmm0 .xmm2 ++ cLd .xmm1 .xmm2 32 ++ quads 5 .xmm1 ++ oct 5 .xmm1 .xmm2 ++
    [.vop (.vperm2i128 .xmm2 .xmm0 .xmm1 0x20), .vop (.vperm2i128 .xmm3 .xmm0 .xmm1 0x31), yb .vpunpcklqdq .xmm0 .xmm2 .xmm3,
      yb .vpshufb .xmm0 .xmm0 .xmm4, .vop (.vextracti128 .xmm1 .xmm0 1), .vop (.vpalignr .l128 .xmm2 .xmm1 .xmm0 6),
      .vop (.vpalignr .l128 .xmm3 .xmm1 .xmm0 10), .vmovdquStore .l128 (at_ .r11 0) .xmm2, .vmovdquStore .l128 (at_ .r11 4) .xmm3]

def cStep (d : Nat) : List Instr :=
  cPack d ++ [.alu .add .rdi (.imm (BitVec.ofNat 32 (2 * cN d))), .alu .add .rdx (.imm (BitVec.ofNat 32 (2 * cN d))),
    .alu .add .r11 (.imm (BitVec.ofNat 32 (cN d / 8 * d)))]

/-- `Compress_d` of a polynomial. -/
def cPoly (d : Nat) : Prog isa := rcxLoop (256 / cN d) (cStep d)

/-- `vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)`. -/
def encrypt (k du dv : Nat) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .r9), .leaSym .r9 yTbl, yrow .xmm15 0] ++ muRows ++
    [.mov .r8 (.reg .r11), .mov .rax (.reg .rcx), .alu .add .rax (.imm (BitVec.ofNat 32 (1024 * k)))])) <|
  .seq (r10Loop 8 (.block muStep)) <|
  .seq (.block gRows) <|
  .seq (r10Loop k (nttB fwdG)) <|
  .seq (.block (sRows ++ tRows ++ [.mov .r10 (.reg .rcx), .mov .rax (.reg .rdi), .mov .rdi (.reg .r11), .mov .r11 (.reg .rax)])) <|
  .seq (row12 k) <|
  .seq (.block [.alu .add .rdi (.imm 1024), .mov .rdx (.reg .r10)]) <|
  .seq (r10Loop k (.seq (row (512 * k) k) (.block [.alu .add .rdi (.imm 1024), .alu .add .rsi (.imm 512)]))) <|
  .seq (.block [.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (k + 1))))]) <|
  .seq (r10Loop (k + 1) (.seq nttInv (.block [.alu .add .rdi (.imm 1024)]))) <|
  .seq (.block ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * k)))] ++ cRows du)) <|
  .seq (r10Loop k (.seq (cPoly du) (.block [.alu .add .rdi (.imm 512)]))) <|
  .seq (.block ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (k + 1))))] ++ cRows dv)) <|
  .seq (cPoly dv)
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Y
