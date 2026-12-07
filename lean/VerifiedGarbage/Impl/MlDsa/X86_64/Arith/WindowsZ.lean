module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small

/-!
# ML-DSA on x86-64: the sum of windows with AVX-512

`vg_mldsa_add_windows_avx512`, with the arguments and the result of
`Small.addWindows`, computes all 256 coefficients in one pass: four `zmm`
registers sum the bytes of 64 coefficients each, and eight their even and odd
bytes as words. A byte shuffle (`vpshufb`) takes the odd bytes to words, and at
the end the words to doublewords, which `vpunpck{l,h}dq` put in order in each
128-bit lane; `vshufi32x4` then puts the lanes in order. The result, less the
bias, is reduced to `[0, q)` with two unsigned minimums.

The shuffles' selectors and `q` are rows of a table (`tab`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith.WindowsZ

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlDsa.X86_64.Arith.Small (rA rE rO)

/-! ## The table -/

/-- A row of 64 bytes: the 16 bytes `lo`, `hi` (as quadwords) in each lane. -/
def row (lo hi : BitVec 64) : List (BitVec 64) := [lo, hi, lo, hi, lo, hi, lo, hi]

/-- The rows: the even bytes of each word (`0`), the selector of the odd
bytes to words (`1`), of words 0 to 3 to doublewords (`2`) and of words 4 to 7
(`3`), and `q` in every doubleword (`4`). -/
def tab : List (BitVec 64) :=
  row 0x00ff00ff00ff00ff 0x00ff00ff00ff00ff ++ row 0x8007800580038001 0x800f800d800b8009 ++
    row 0x8080030280800100 0x8080070680800504 ++ row 0x80800b0a80800908 0x80800f0e80800d0c ++
    row 0x007fe001007fe001 0x007fe001007fe001

/-- The name of the table. -/
def tbl : String := "VG_MLDSA_ADD_WINDOWS_AVX512"

/-- Row `k` of the table, from `rax`, to `d`. -/
def trow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d (at_ .rax (64 * k)) tbl tab

/-! ## Instructions -/

/-- `op d, a, b`. -/
def zb (op : ZBinOp) (d a b : XReg) : Instr := .zop (.zbin op d a b)

/-- `vshufi32x4 d, a, b, n`. -/
def zsh (d a b : XReg) (n : BitVec 8) : Instr := .zop (.vshufi32x4 d a b n)

/-- `r ← 0` for each. -/
def zer (rs : List XReg) : List Instr := rs.map fun r => zb .vpxord r r r

/-! ## The sums of bytes -/

/-- A window added to the sums of bytes. -/
def win : Prog isa :=
  .seq (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rdx)])
    (.block ((List.range 4).flatMap (fun k => [.vmovdqu32Load .xmm13 (at_ .rax (64 * k)), zb .vpaddw (rA k) (rA k) .xmm13]) ++
      ([.alu .sub .r11 (.imm 1)] : List Instr)))

/-- The even bytes of `rA k` added to the words of `rE k`, and the odd to those of `rO k`. -/
def fl (k : Nat) : List Instr :=
  [zb .vpandq .xmm13 (rA k) .xmm12, zb .vpaddw (rE k) (rE k) .xmm13, zb .vpshufb (rA k) (rA k) .xmm14,
    zb .vpaddw (rO k) (rO k) (rA k)]

/-- `r11 = min r8 r10` windows next, of the `r10` left. -/
def count : Prog isa :=
  .seq (.block (zer [.xmm0, .xmm1, .xmm2, .xmm3] ++ ([.mov .r11 (.reg .r8), .alu .cmp .r10 (.reg .r8)] : List Instr)))
    (.seq (.ite .b (.block [.mov .r11 (.reg .r10)]) (.block [])) (.block [.alu .sub .r10 (.reg .r11)]))

/-- At most `r8` windows of the `r10` left. -/
def group : Prog isa :=
  .seq count (.seq (.loop win .ne)
    (.block ((List.range 4).flatMap fl ++ ([.alu .test .r10 (.reg .r10)] : List Instr))))

/-! ## The sums added to `f` -/

/-- The doublewords of the sums `k`, sixteen consecutive coefficients in each
lane of `rE k`, `rO k`, `xmm0` and `xmm1`; then put in order, the 64
coefficients in `xmm1`, `xmm2`, `xmm3` and `rE k`. -/
def spread (k : Nat) : List Instr :=
  [zb .vpshufb .xmm0 (rE k) .xmm12, zb .vpshufb .xmm1 (rE k) .xmm14, zb .vpshufb .xmm2 (rO k) .xmm12,
    zb .vpshufb .xmm3 (rO k) .xmm14,
    zb .vpunpckldq (rE k) .xmm0 .xmm2, zb .vpunpckhdq (rO k) .xmm0 .xmm2, zb .vpunpckldq .xmm0 .xmm1 .xmm3,
    zb .vpunpckhdq .xmm1 .xmm1 .xmm3,
    zsh .xmm2 (rE k) (rO k) 0x44, zsh (rE k) (rE k) (rO k) 0xEE, zsh .xmm3 .xmm0 .xmm1 0x44, zsh .xmm0 .xmm0 .xmm1 0xEE,
    zsh .xmm1 .xmm2 .xmm3 0x88, zsh .xmm2 .xmm2 .xmm3 0xDD, zsh .xmm3 (rE k) .xmm0 0x88, zsh (rE k) (rE k) .xmm0 0xDD]

/-- `r`, less the bias (`xmm13`), added to the coefficients at `[rdi + o]`,
modulo `q` (`xmm15`), with the temporary `t`. -/
def put (t r : XReg) (o : Nat) : List Instr :=
  [.vmovdqu32Load t (at_ .rdi o), zb .vpaddd r r t, zb .vpsubd r r .xmm13, zb .vpaddd t r .xmm15, zb .vpminud r r t,
    zb .vpsubd t r .xmm15, zb .vpminud r r t, .vmovdqu32Store (at_ .rdi o) r]

/-- The registers that hold the sums `k` of consecutive coefficients. -/
def outs (k : Nat) : List XReg := [.xmm1, .xmm2, .xmm3, rE k]

/-- The sums `k` added to `f`. -/
def fin (k : Nat) : List Instr :=
  spread k ++ (List.range 4).flatMap fun i => put (rO k) ((outs k).getD i .xmm0) (256 * k + 64 * i)

/-- The selectors of the words to doublewords, `q`, and the bias. -/
def finInit : List Instr :=
  [.leaSym .rax tbl, trow .xmm12 2, trow .xmm14 3, trow .xmm15 4, .vop (.vmovq .xmm13 .r9),
    .zop (.vpbroadcastq .xmm13 .xmm13), .zop (.vpshufd .xmm13 .xmm13 0)]

/-- The masks of the bytes, and the sums of words zero. -/
def init : List Instr :=
  [.leaSym .rax tbl, trow .xmm12 0, trow .xmm14 1] ++ zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] ++
    ([.mov .r10 (.reg .rcx)] : List Instr)

/-- `vg_mldsa_add_windows_avx512` -/
def addWindows : Prog isa :=
  .seq (.block init) (.seq (.loop group .ne)
    (.block (finInit ++ (List.range 4).flatMap fin ++ ([.vop .vzeroupper] : List Instr))))

end VG.Impl.MlDsa.X86_64.Arith.WindowsZ
