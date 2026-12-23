module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx2

/-!
# ML-KEM on x86-64: K-PKE key generation with AVX2

`vg_mlkem*_kpke_keygen` (`keygen`), and its two parts for a caller that
samples a row of `Â` at a time, `vg_mlkem*_kpke_keygen_ntt` (`kgNtt`) and
`vg_mlkem*_kpke_keygen_row` (`kgRow`), in the steps of `Kg512.lean`, 16
coefficients at a time.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Y

open VG VG.X86_64
open Z (ax r10Loop)

/-- The constants of `put12`, with the rows `z` and `zn` of the zeta. -/
def pRows (z zn : Nat) : List Instr := [yrow .xmm12 z, yrow .xmm11 zn, yrow .xmm10 251, yrow .xmm9 252]

/-- The words of `xmm0` times the zeta, as 24 bytes to `o`. -/
def put12 (o : Reg) : List Instr :=
  mt .xmm0 .xmm1 .xmm12 .xmm11 ++
  [ysh .psraw .xmm1 .xmm0 15, yb .vpand .xmm1 .xmm1 .xmm15, yb .vpaddw .xmm0 .xmm0 .xmm1,
    yb .vpmaddwd .xmm0 .xmm0 .xmm10, yb .vpshufb .xmm0 .xmm0 .xmm9, .vop (.vextracti128 .xmm1 .xmm0 1),
    .vop (.vshift .psrldq .l128 .xmm2 .xmm0 8), .vop (.vshift .pslldq .l128 .xmm1 .xmm1 4), .vop (.vbin .vpor .l128 .xmm1 .xmm1 .xmm2),
    .vmovdquStore .l128 (at_ o 0) .xmm0, .vmovdquStore .l128 (at_ o 8) .xmm1, .alu .add o (.imm 24)]

/-- 16 coefficients of `ŝ`, from its second factor, to `dk`. -/
def dkStep : List Instr :=
  [yld .xmm0 (at_ .rsi 512), yb .vpshufb .xmm0 .xmm0 .xmm8] ++ put12 .rdi ++ [.alu .add .rsi (.imm 32)]

/-- `ŝ` as second factors of products at `rsi`, `ê` and `dk` at `rdi`, from `s` and `e` at `rcx`; `to` moves `r11`,
which is after `ŝ`, to where `ê` goes. -/
def nttP (k : Nat) (to : List Instr) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .rsi), .leaSym .r9 yTbl, yrow .xmm15 0] ++ gRows)) <|
  .seq (r10Loop k (nttB fwdG)) <|
  .seq (.block to) <|
  .seq (r10Loop k (nttB fwdW)) <|
  .seq (.block (pRows 253 197 ++ [yrow .xmm8 1])) <|
  r10Loop k (.seq (rcxLoop 16 dkStep) (.block [.alu .add .rsi (.imm 512)]))

/-- The constants of `rowP`. -/
def eRows : List Instr := tRows ++ pRows 5 6

/-- The row of `t̂` of `Â`'s at `rsi`, `ŝ` at `r8` and `ê`'s polynomial at `rdx` to `r11`. -/
def rowP (k : Nat) : Prog isa :=
  axLoop 32 16 (terms (fun j => [yld .xmm0 (ax .rsi (512 * j))]) k ++ sums ++ [.vbinLoad .vpaddw .l256 .xmm0 .xmm0 (ax .rdx 0)] ++ put12 .r11)

/-- `vg_mlkem*_kpke_keygen_ntt(dk = rdi, s = rsi, e = rdx, se = rcx, scratch = r8)`. -/
def kgNtt (k : Nat) : Prog isa := .seq (nttP k [.mov .r11 (.reg .rdx)]) (.block [.vop .vzeroupper])

/-- `vg_mlkem*_kpke_keygen_row(ek = rdi, a = rsi, s = rdx, e = rcx, scratch = r8)`. -/
def kgRow (k : Nat) : Prog isa :=
  .seq (.block ([.mov .r11 (.reg .rdi), .mov .r8 (.reg .rdx), .mov .rdx (.reg .rcx), .leaSym .r9 yTbl, yrow .xmm15 0] ++ eRows)) <|
  .seq (rowP k) (.block [.vop .vzeroupper])

/-- `vg_mlkem*_kpke_keygen(ek = rdi, dk = rsi, a = rdx, se = rcx, scratch = r8)`. -/
def keygen (k : Nat) : Prog isa :=
  .seq (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rsi), .mov .rsi (.reg .r8), .mov .r8 (.reg .rdx), .mov .rdx (.reg .rax)]) <|
  .seq (nttP k []) <|
  .seq (.block ([.mov .r11 (.reg .rdx), .mov .rdx (.reg .rsi), .mov .rax (.reg .rsi), .alu .sub .rax (.imm (BitVec.ofNat 32 (1024 * k))),
    .mov .rsi (.reg .r8), .mov .r8 (.reg .rax)] ++ eRows)) <|
  .seq (r10Loop k (.seq (rowP k) (.block [.alu .add .rdx (.imm 1024), .alu .add .rsi (.imm (BitVec.ofNat 32 (512 * k)))])))
    (.block [.vop .vzeroupper])

end VG.Impl.MlKem.X86_64.Y
