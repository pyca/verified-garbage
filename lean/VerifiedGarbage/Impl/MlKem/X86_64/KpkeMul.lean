module

public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Mul
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx

/-!
# ML-KEM on x86-64: the products of K-PKE in one call

`vg_mlkem*_decrypt_mul(w = rdi, s = rsi, u = rdx, scratch = rcx)`
(`Proof/MlKem/KpkeMulContract.lean`) computes `NTT⁻¹(ŝ^⊺ ∘ NTT(u'))` with the code
of `vg_mlkem_ntt`, `vg_mlkem_multiply_ntts`, `vg_mlkem_add` and
`vg_mlkem_inv_ntt` (`Bodies`) inlined, rather than called, which is most of the cost of a call. It keeps `scratch` in `rbx`, `w` in
`r11`, `ŝ[j]` in `r12`, `u'[j]` in `r13` and the count of the `k` terms
left in `r14`, and saves its caller's values of them (and of `r15`) at
`scratch + 3072`.
It sums the products in an accumulator at `w`, in the backend's own form
(`Bodies`): it sets up the table of the products (`Bodies.tab`) and zeroes
the accumulator; then for each `j`, it computes `NTT(u'[j])` to
`scratch + 1024` (`Bodies.nttO`: the NTT's code, but for the pointer its
last step stores through, `r10`) and adds its product with `ŝ[j]` to the
accumulator (`Bodies.mulAcc`); then `NTT⁻¹` of the accumulator, to `w`.
The code it inlines uses the first 1024 bytes of `scratch` as their
working space, and `scratch + 2048` and `scratch + 3328` for the products.

`vg_mlkem_keygen_mul(t = rdi, s = rsi, a = rdx, e = rcx, scratch = r8, k = r9)`
computes `ŝ = NTT(s)`, in place, and `t̂ = Â ∘ ŝ + NTT(e)` the same way, in
one MXCSR region. It keeps `scratch` in `rbx`, `ŝ` in `r12`, the row of `Â`
in `r13` and its counts in `r14`, with `k` in its bits from 16 on. A first
loop computes `NTT(s[j])` in place and `NTT(e[j])` to `t[j]` (`nttKS`, with
`t[j]` in `r11` and `e[j]` in `r15`); then, for each row `i` (`rowKS`, with
`t[i]` in `r15`), it sums the products `Â[i, j] ×_T ŝ[j]` in the
accumulator at `scratch + 1024` (in `r11`), the first stored there
(`Bodies.mulSet`) and the others added by a loop (`innerStepK`,
`Bodies.mulAcc`), and adds the sum to `t[i]` (`Bodies.fin`).

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- The code of the polynomial arithmetic of one backend, without the MXCSR
prologue and epilogue of its functions, around an accumulator of a sum of
products in a form of the backend's own: `u32`s with SSE2 (`Bodies.sse`). -/
structure Bodies where
  /-- `NTT` of the polynomial at `rdi` to the one at `r10`, with the working
  space at `rsi`. -/
  nttO : Prog isa
  /-- `NTT⁻¹` of the accumulator at `rdi`, to the polynomial at `rdi`, with
  the working space at `rsi`. -/
  inv : Prog isa
  /-- The accumulator at `rdi` of the zero polynomial. -/
  zero : Prog isa
  /-- Whatever `mulAcc` reads from `scratch = rcx + 3328` (256 bytes). -/
  tab : List Instr
  /-- The accumulator `o` at `rdi = r11 + 1024 o` plus `f = rsi ×_T g = rdx`,
  with the working space at `rcx` (1024 bytes) and at `rcx + 2048` (1024
  bytes), what `tab` left at `rcx + 3328`, and `rbx` equal to `rcx`. -/
  mulAcc : Nat → Prog isa
  /-- The polynomial at `rdi` plus the accumulator at `rsi`, to `rdi`. -/
  fin : Prog isa
  /-- The accumulator at `rdi` of `f = rsi ×_T g = rdx`, with what `mulAcc`
  has. -/
  mulSet : Prog isa

/-- `vg_mlkem_ntt`'s code, storing to `r10`. -/
def nttOB : Prog isa :=
  .seq vpro (.seq (vlay vbfly 128 1 2) (.seq (vlay vbfly 64 2 2) (.seq (vlay vbfly 32 4 2)
    (.seq (vlay vbfly 16 8 2) (.seq (vlay vbfly 8 16 2) (.seq (vlay4 vbfly 32 0x50 4)
      (.seq (vlay2 vbfly 64 0xE4 8) (.seq (.block [.mov .rdi (.reg .r10)]) vepi))))))))

/-- `vg_mlkem_inv_ntt`'s code. -/
def nttInvB : Prog isa :=
  .seq vpro (.seq (vlay2 vibfly 124 0x1B (-8)) (.seq (vlay4 vibfly 62 0x05 (-4))
    (.seq (vlay vibfly 8 31 (-2)) (.seq (vlay vibfly 16 15 (-2)) (.seq (vlay vibfly 32 7 (-2))
      (.seq (vlay vibfly 64 3 (-2)) (.seq (vlay vibfly 128 1 (-2)) (.seq vscale vepi))))))))

/-- `vg_mlkem_multiply_ntts`'s code. -/
def mulB : Prog isa := .seq (.block [.mov .r10 (.reg .rcx)]) (.seq (.block mulPro) (rcxLoop 16 mulBody))

/-- The polynomial at `rdi`, zeroed, sixteen bytes at a time. -/
def zeroB : Prog isa :=
  .seq (.block [xb .pxor .xmm0 .xmm0]) (rcxLoop 64 [.movdquStore (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 16)])

/-- `rdi += rsi ×_T rdx`, for `rdi = r11 + 1024 o`: the product to `rcx + 2048`,
with `vg_mlkem_multiply_ntts`'s code, then added to `rdi` (from `r11` again)
with `vg_mlkem_add`'s; `rbx` is `rcx` (`scratch`). -/
def mulAccB (o : Nat) : Prog isa :=
  .seq (.block (leaR .rdi .rcx 2048))
    (.seq mulB (.seq (.block ([.mov .rdi (.reg .r11), .alu .add .rdi (.imm (BitVec.ofNat 32 (1024 * o)))] ++
      leaR .rsi .rbx 2048)) X86_64.add))

def Bodies.sse : Bodies := ⟨nttOB, nttInvB, zeroB, [], mulAccB, X86_64.add, mulB⟩

namespace KpkeMul

/-- The callee-saved registers and where in `scratch` they are saved (`rbx`,
through which they are loaded back, last), but `rbp`, which the functions
never write. -/
def slots : List (Reg × Nat) := [(.r12, 3080), (.r13, 3088), (.r14, 3096), (.r15, 3104), (.rbx, 3112)]

/-- Save them through `rcx` (`scratch`). -/
def save : List Instr := slots.map fun p => .store (at_ .rcx p.2) p.1

/-- Load them back through `rbx` (`scratch`). -/
def restore : List Instr := slots.map fun p => .mov p.1 (.mem (at_ .rbx p.2))

/-- The table of the products, and the accumulator at `r11` zeroed. -/
def start (B : Bodies) : Prog isa :=
  .seq (.block ([.mov .rcx (.reg .rbx)] ++ B.tab ++ [.mov .rdi (.reg .r11)])) B.zero

/-- A term of the sum: `NTT(u'[j])` to `scratch + 1024`, and its product with
`ŝ[j]` added to the accumulator; then the next `j`. -/
def term (B : Bodies) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r13), .mov .rsi (.reg .rbx), .mov .r10 (.reg .rbx), .alu .add .r10 (.imm 1024)])
    (.seq B.nttO (.seq (.block [.mov .rdi (.reg .r11), .mov .rsi (.reg .r12), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm 1024), .mov .rcx (.reg .rbx)])
    (.seq (B.mulAcc 0) (.block [.alu .add .r12 (.imm 1024), .alu .add .r13 (.imm 1024), .alu .sub .r14 (.imm 1)]))))

/-! ### `vg_mlkem*_encrypt_mul` -/

/-- A term of sum `o`: `f ×_T ŷ[j]`, with `f` at `rsi` (set by `fs`) and
`ŷ[j]` at `scratch + 1024`, added to the accumulator of `u[o]` (at
`r11 + 1024 o`). -/
def prodAcc (B : Bodies) (fs : List Instr) (o : Nat) : Prog isa :=
  .seq (.block ([.mov .rdi (.reg .r11), .alu .add .rdi (.imm (BitVec.ofNat 32 (1024 * o)))] ++ fs ++
      [.mov .rdx (.reg .rbx), .alu .add .rdx (.imm 1024), .mov .rcx (.reg .rbx)])) (B.mulAcc o)

/-- A term `j` of a sum of `Â^⊺ ∘ ŷ`: `Â[j, i] ×_T ŷ[j]`, with `Â[j, i]` at `r12`,
added to the accumulator at `r11`; then the next `i`: `r11` and `r12` past
them, and the low byte of `r14` (the sums left) counting down. -/
def innerStep (B : Bodies) : Prog isa :=
  .seq (prodAcc B [.mov .rsi (.reg .r12)] 0)
    (.block [.alu .add .r11 (.imm 1024), .alu .add .r12 (.imm 1024), .alu .sub .r14 (.imm 1),
      .alu .test .r14 (.imm 255)])

/-- `rax = k`, from the bits of `r14` from 16 on. -/
def kOf : List Instr := [.mov .rax (.reg .r14), .shift .shr .rax 16]

/-- The terms `j`: `ŷ[j] = NTT(y[j])` to `scratch + 1024`, those of the `k`
sums of `Â^⊺ ∘ ŷ`, counted in the low byte of `r14` (whose bits from 8 to 15
count the outer loop, and from 16 on hold `k`), which leaves `r11` at the
accumulator of the last sum and `r12` at the next row of `Â`, and that of
`t̂^⊺ ∘ ŷ` (`t̂[j]` at `r15`); then the next `j`. -/
def termE (B : Bodies) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r13), .mov .rsi (.reg .rbx), .mov .r10 (.reg .rbx), .alu .add .r10 (.imm 1024)])
    (.seq B.nttO (.seq (.block (kOf ++ [.alu .add .r14 (.reg .rax)]))
      (.seq (.loop (innerStep B) .ne) (.seq (prodAcc B [.mov .rsi (.reg .r15)] 0)
      (.block (kOf ++ [.shift .shl .rax 10, .alu .sub .r11 (.reg .rax), .alu .add .r13 (.imm 1024),
        .alu .add .r15 (.imm 1024), .alu .sub .r14 (.imm 256)] ++ kOf ++
        [.shift .shl .rax 16, .alu .cmp .r14 (.reg .rax)]))))))

/-- `NTT⁻¹` of each of the `k + 1` sums. -/
def invE (B : Bodies) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r11), .mov .rsi (.reg .rbx)])
    (.seq B.inv (.block [.alu .add .r11 (.imm 1024), .alu .sub .r15 (.imm 1)]))

/-- Save the callee-saved registers through `r8` (`scratch`). -/
def saveE : List Instr := slots.map fun p => .store (at_ .r8 p.2) p.1

/-- An accumulator zeroed (at `r11`), then the next: `r11` past it, and the
low byte of `r14` counting down. -/
def zeroStep (B : Bodies) : Prog isa :=
  .seq (.seq (.block [.mov .rdi (.reg .r11)]) B.zero)
    (.block [.alu .add .r11 (.imm 1024), .alu .sub .r14 (.imm 1), .alu .test .r14 (.imm 255)])

/-- The table of the products, and the `k + 1` accumulators zeroed (`k` in
the bits of `r14` from 16 on), `r11` back at the first. -/
def startE (B : Bodies) : Prog isa :=
  .seq (.block ([.mov .rcx (.reg .rbx)] ++ B.tab ++ kOf ++ [.alu .add .rax (.imm 1), .alu .add .r14 (.reg .rax)]))
    (.seq (.loop (zeroStep B) .ne)
      (.block (kOf ++ [.alu .add .rax (.imm 1), .shift .shl .rax 10, .alu .sub .r11 (.reg .rax)])))

/-! ### `vg_mlkem*_keygen_mul` -/

/-- `NTT(s[j])` in place (at `r12`) and `NTT(e[j])` (at `r15`, by `nttE`,
`se` bytes apart) to `t[j]` (at `r11`); then the next `j`. -/
def nttKg (B : Bodies) (nttE : Prog isa) (se : BitVec 32) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .mov .rsi (.reg .rbx), .mov .r10 (.reg .r12)])
    (.seq B.nttO (.seq (.block [.mov .rdi (.reg .r15), .mov .rsi (.reg .rbx), .mov .r10 (.reg .r11)])
      (.seq nttE (.block [.alu .add .r12 (.imm 1024), .alu .add .r15 (.imm se), .alu .add .r11 (.imm 1024),
        .alu .sub .r14 (.imm 1)]))))

/-- `nttKg` of `e` as `u32`s. -/
def nttK (B : Bodies) : Prog isa := nttKg B B.nttO 1024

/-- Term `j` of row `i`: `Â[i, j] ×_T ŝ[j]`, with row `i` of `Â` at `r13` and
`ŝ` at `r12`, added to the accumulator at `r11`. -/
def prodK (B : Bodies) (j : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r11), .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * j))),
      .mov .rdx (.reg .r12), .alu .add .rdx (.imm (BitVec.ofNat 32 (1024 * j))), .mov .rcx (.reg .rbx)])
    (B.mulAcc 0)

/-- Term `0` of row `i`, stored to the accumulator. -/
def prodSetK (B : Bodies) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r11), .mov .rsi (.reg .r13), .mov .rdx (.reg .r12), .mov .rcx (.reg .rbx)]) B.mulSet

end KpkeMul

open KpkeMul in
/-- `vg_mlkem_decrypt_mul`, with the code of `B`: of every rank, which it
reads from `r8`. -/
def decryptMul (B : Bodies) : Prog isa :=
  .seq (.block (save ++ [.mov .rbx (.reg .rcx), .mov .r11 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx),
      .mov32 .r14 (.reg .r8)]))
    (.seq (.seq (start B) (.seq (.loop (term B) .ne)
      (.seq (.block [.mov .rdi (.reg .r11), .mov .rsi (.reg .rbx)]) B.inv)))
    (.block restore))

open KpkeMul in
/-- `vg_mlkem_encrypt_mul`, with the code of `B`, of the rank `k` in `r9`:
`r14 = 65536 k + 256 k` counts the outer loop in its bits from 8 to 15. -/
def encryptMul (B : Bodies) : Prog isa :=
  .seq (.block (saveE ++ [.mov .rbx (.reg .r8), .mov .r11 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rcx),
      .mov .r15 (.reg .rdx), .mov .r14 (.reg .r9), .shift .shl .r14 8, .alu .add .r14 (.reg .r9),
      .shift .shl .r14 8]))
    (.seq (.seq (startE B) (.seq (.loop (termE B) .ne)
      (.seq (.block [.mov .r15 (.reg .r14), .shift .shr .r15 16, .alu .add .r15 (.imm 1)]) (.loop (invE B) .ne))))
    (.block restore))

namespace KpkeMul

/-- `nttK`, the low byte of `r14` counting it (`test`). -/
def nttKS (B : Bodies) : Prog isa := .seq (nttK B) (.block [.alu .test .r14 (.imm 255)])

/-- A term `j` of a row of `keygen_mul`: `Â[i, j] ×_T ŝ[j]`, with `Â[i, j]` at
`r13` and `ŝ[j]` at `r12`, added to the accumulator at `r11`; then the next
`j`: `r13` and `r12` past them, and the low byte of `r14` counting down. -/
def innerStepK (B : Bodies) : Prog isa :=
  .seq (prodK B 0) (.block [.alu .add .r13 (.imm 1024), .alu .add .r12 (.imm 1024), .alu .sub .r14 (.imm 1),
    .alu .test .r14 (.imm 255)])

/-- Row `i` of `vg_mlkem_keygen_mul` (`k` in the bits of `r14` from 16 on):
the first term stored to the accumulator, the other `k - 1` added by a loop
counted in the low byte of `r14`, `ŝ` back at `r12`, and the sum added to
`t[i] = NTT(e[i])` (at `r15`); then the next `i`, counted in the bits of
`r14` from 8 to 15. -/
def rowKS (B : Bodies) : Prog isa :=
  .seq (prodSetK B) (.seq (.block (kOf ++ [.alu .sub .rax (.imm 1), .alu .add .r14 (.reg .rax),
      .alu .add .r13 (.imm 1024), .alu .add .r12 (.imm 1024)]))
    (.seq (.loop (innerStepK B) .ne)
    (.seq (.block (kOf ++ [.shift .shl .rax 10, .alu .sub .r12 (.reg .rax)]))
    (.seq (.seq (.block [.mov .rdi (.reg .r15), .mov .rsi (.reg .r11)]) B.fin)
      (.block ([.alu .add .r15 (.imm 1024), .alu .sub .r14 (.imm 256)] ++ kOf ++
        [.shift .shl .rax 16, .alu .cmp .r14 (.reg .rax)]))))))

/-- Between the loops of `vg_mlkem_keygen_mul`: `ŝ` at `r12` and `t` at `r15`
again, the accumulator at `r11 = scratch + 1024`, and the table of the
products. -/
def midKS (B : Bodies) : List Instr :=
  kOf ++ [.shift .shl .rax 10, .alu .sub .r12 (.reg .rax), .mov .r15 (.reg .r11), .alu .sub .r15 (.reg .rax),
    .mov .r11 (.reg .rbx), .alu .add .r11 (.imm 1024), .mov .rcx (.reg .rbx)] ++ B.tab

end KpkeMul

open KpkeMul in
/-- `vg_mlkem_keygen_mul`, with the code of `B`, of the rank `k` in `r9`:
`r14 = 65536 k + 256 k + k` counts the `NTT`s in its low byte, then the rows
in its bits from 8 to 15. -/
def keygenMulS (B : Bodies) : Prog isa :=
  .seq (.block (saveE ++ [.mov .rbx (.reg .r8), .mov .r11 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx),
      .mov .r15 (.reg .rcx), .mov .r14 (.reg .r9), .shift .shl .r14 8, .alu .add .r14 (.reg .r9),
      .shift .shl .r14 8, .alu .add .r14 (.reg .r9)]))
    (.seq (.seq (.loop (nttKS B) .ne) (.seq (.block (midKS B)) (.loop (rowKS B) .ne))) (.block restore))

end VG.Impl.MlKem.X86_64
