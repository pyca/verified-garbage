module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx2

/-!
# ML-DSA on x86-64: the NTT and its inverse with AVX2

Eight signed coefficients in each register, in `(-b q, b q)` for a `b` that
grows with the layers, so that only the last layer reduces them.

A coefficient `x` is multiplied by `ζ` as Shoup does by a constant: with
`z = ζ` in `(-q/2, q/2)`, and `z' = z · 2³² / q` rounded from the table too,
the high doubleword `h` of `x z'` is about `x z / q`, so that `x z - h q`,
of which the low doublewords suffice, is the product, in `(-q/4, 5q/4)` for any
`x` (`mul`). Only `h` needs the products of quadwords, of the even doublewords
and of the odd ones. The AVX-512 code (`Avx512.lean`) does the same.

The table (`tab`) has 100 rows of 32 bytes, and `r9` its address. A row holds
both constants of its zetas (`packed`): `z'` in the even doublewords, where
`vpmuldq` reads it, and `z` in the odd ones, which `vpshufd` copies to the even
ones too. The last layer, whose zetas differ within a pair of doublewords, has
a row for each. The rows are in the order in which `NTT` takes them, and `NTT⁻¹`
reads them backwards.

* `len ≥ 16`: two layers at once, on four registers of coefficients 64 (or
  16) apart, with each zeta in a whole register (`fwdQuad`, `invQuad`).
* `len < 16`: a layer at a time, on each group of 16 coefficients. `NTT` leaves
  a group's coefficients in an order of their own after the layers with `len`
  of 4 and 2, and `NTT⁻¹` after those with `len` of 1 and 2.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG VG.X86_64
open VG.Impl.MlKem.X86_64 (rcxLoop)

/-! ## Constants -/

/-- What a doubleword of a table is. -/
inductive Cst
  /-- `q`. -/
  | q
  /-- `11 q`. -/
  | q11
  /-- `2²³ - 1`. -/
  | m23
  /-- The index `i` of a permutation. -/
  | ix (i : Nat)
  /-- The multiple of `q` subtracted from an `x` with `⌊x / 2²³⌋ = i` modulo 32: `i q`, or for a negative `x` `(i - 33) q`. -/
  | kq (i : Nat)
  /-- The constant `zc k`, in `(-q/2, q/2)`. -/
  | z (k : Nat)
  /-- `z k` times `2³² / q`, rounded. -/
  | zn (k : Nat)
  deriving DecidableEq, Inhabited

/-- The constants of `Cst.z`, in `[0, q)`: the zeta `k`, or for `k = 256` zeta 1 times `2³²/256`, and for `k = 257` `2³²/256`. -/
def zc (k : Nat) : Nat := if k = 256 then 294725 else if k = 257 then 16382 else 1753 ^ Spec.MlDsa.bitRev8 k % 8380417

/-- `c` in `[0, q)`, as a doubleword in `(-q/2, q/2)`. -/
def centered (c : Nat) : Nat := if c ≤ 4190208 then c else 2 ^ 32 - (8380417 - c)

/-- `centered c · 2³² / q`, rounded, as a doubleword. -/
def quot (c : Nat) : Nat := (2 ^ 33 * c + 8380417) / 16760834 % 2 ^ 32

def Cst.val : Cst → Nat
  | .q => 8380417
  | .q11 => 92184587
  | .m23 => 8388607
  | .ix i => i
  | .kq i => (if i < 16 then i * 8380417 else 2 ^ 32 - (33 - i) * 8380417)
  | .z k => centered (zc k)
  | .zn k => quot (zc k)

namespace Shoup

/-! ## The table -/

/-- The row of the zetas `f 0`, …, `f 3`, one for each pair of doublewords. -/
def packed (f : Nat → Nat) : List Cst := (List.range 4).flatMap fun i => [.zn (f i), .z (f i)]

/-- The rows of the table: the constants; the zetas of two layers at a time, `m`, `2 m` and `2 m + 1`; those of the
layers with `len` of 8, 4, 2 and 1; and the two of the last layer of `NTT⁻¹`. -/
def rows : List (List Cst) :=
  [List.replicate 8 .q, List.replicate 8 .q11, List.replicate 8 .m23] ++
  [1, 4, 5, 6, 7].flatMap (fun m => [m, 2 * m, 2 * m + 1].map fun k => packed fun _ => k) ++
  (List.range 16).map (fun b => packed fun _ => 16 + b) ++
  (List.range 16).map (fun b => packed fun i => 32 + 2 * b + i / 2) ++
  (List.range 16).map (fun b => packed fun i => 64 + 4 * b + i) ++
  (List.range 16).flatMap (fun b => [(List.range 8).map fun i => .z (128 + 8 * b + i), (List.range 8).map fun i => .zn (128 + 8 * b + i)]) ++
  [packed fun _ => 256, packed fun _ => 257]

/-- The table, two doublewords in a word. -/
def tab : List (BitVec 64) :=
  rows.flatMap fun r => (List.range 4).map fun i =>
    BitVec.ofNat 64 ((r.getD (2 * i) .q).val + 2 ^ 32 * (r.getD (2 * i + 1) .q).val)

/-- The name of the table. -/
def tbl : String := "VG_MLDSA_ZETAS_AVX2"

/-! ## Instructions -/

/-- `op d, a, b`. -/
def yb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)

/-- The odd doublewords of `a`, twice each, to `d`. -/
def odd (d a : XReg) : Instr := .vop (.vpshufd .l256 d a 0xF5)

/-- The even doublewords of `a` and the odd ones of `b`. -/
def blend (d a b : XReg) : Instr := .vop (.vpblendd .l256 d a b 0xAA)

/-- The low lanes of `a` and `b`, and their high ones. -/
def lanes0 (d a b : XReg) : Instr := .vop (.vperm2i128 d a b 0x20)
def lanes1 (d a b : XReg) : Instr := .vop (.vperm2i128 d a b 0x31)

/-- Row `k` of the table to `d`, and row `k` after `r8`. -/
def row (d : XReg) (k : Nat) : Instr := .vmovdquTbl d { base := .r9, disp := 32 * k } tbl tab
def row8 (d : XReg) (k : Nat) : Instr := .vmovdquTbl d { base := .r9, index := some .r8, disp := 32 * k } tbl tab

/-- The eight coefficients `k` registers after `rdx` to `d`, and back. -/
def load (d : XReg) (k : Nat) : Instr := .vmovdquLoad .l256 d (at_ .rdx (32 * k))
def store (k : Nat) (r : XReg) : Instr := .vmovdquStore .l256 (at_ .rdx (32 * k)) r

/-- `x ← x · ζ`, with `z` in every doubleword of the register `z`, and `z'` in the even ones of `n` and, for the odd
places, of `n'`. -/
def mul (x z n n' : XReg) : List Instr :=
  [odd .xmm4 x, yb .vpmuldq .xmm2 x n, yb .vpmuldq .xmm4 .xmm4 n', odd .xmm2 .xmm2, blend .xmm2 .xmm2 .xmm4,
    yb .vpmulld x x z, yb .vpmulld .xmm2 .xmm2 .xmm15, yb .vpsubd x x .xmm2]

/-- The butterflies of Algorithm 41, `a ← a + ζ b` and `o ← a - ζ b`. -/
def bf (a b o z n n' : XReg) : List Instr := mul b z n n' ++ [yb .vpsubd o a b, yb .vpaddd a a b]

/-- Those of Algorithm 42, `a ← a + b` and `o ← ζ (b - a)`. -/
def ibf (a b o z n n' : XReg) : List Instr := [yb .vpsubd o b a, yb .vpaddd a a b] ++ mul o z n n'

/-- `x ← x mod q` for `x` in `(-11q, 11q)`: for `y = x + 11 q` and `k = ⌊y / 2²³⌋`, `y - k q` is in `[0, 2q)`, and is
`y mod 2²³ + 8191 k`, of which `vpmaddwd` by `q`, whose low word is `-8191`, gives the second term. -/
def red (x : XReg) : List Instr :=
  [yb .vpaddd x x .xmm11, .vop (.vshift .psrld .l256 .xmm2 x 23), yb .vpand x x .xmm10, yb .vpmaddwd .xmm2 .xmm2 .xmm15,
    yb .vpsubd x x .xmm2, yb .vpsubd .xmm2 x .xmm15, yb .vpminud x x .xmm2]

/-- `x ← x mod q` for `x` in `(-q, 2q)`. -/
def cadd (x : XReg) : List Instr :=
  [yb .vpaddd .xmm2 x .xmm15, yb .vpminud x x .xmm2, yb .vpsubd .xmm2 x .xmm15, yb .vpminud x x .xmm2]

/-- `rdx` at the first coefficient. -/
def first : Instr := .mov .rdx (.reg .rdi)

/-- `r8` at row `k` of the table. -/
def at_row (k : Nat) : Instr := .mov32 .r8 (.imm (BitVec.ofNat 32 (32 * k)))

/-- `k` registers (or rows) on, and back. -/
def fwdBy (r : Reg) (k : Nat) : Instr := .alu .add r (.imm (BitVec.ofNat 32 (32 * k)))
def back (k : Nat) : Instr := .alu .sub .r8 (.imm (BitVec.ofNat 32 (32 * k)))

/-- The address of the table, `q`, the first coefficient and row `k`. -/
def pro (k : Nat) : List Instr := [.leaSym .r9 tbl, row .xmm15 0, first, at_row k]

/-- The zetas of two layers, the three rows after `r8`: `z'` in the even doublewords of `xmm7`, `xmm9` and `xmm11`, and
`z` in all of `xmm8`, `xmm10` and `xmm12`. -/
def zetas3 : List Instr :=
  [row8 .xmm7 0, row8 .xmm9 1, row8 .xmm11 2, odd .xmm8 .xmm7, odd .xmm10 .xmm9, odd .xmm12 .xmm11]

/-- Four registers of coefficients `8 d` apart. -/
def load4 (d : Nat) : List Instr := [load .xmm0 0, load .xmm1 d, load .xmm5 (2 * d), load .xmm6 (3 * d)]

/-- A loop of `n` iterations, counted in `rax`. -/
def raxLoop (n : Nat) (c : Prog isa) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 n))]) (.loop (.seq c (.block [.alu .sub .rax (.imm 1)])) .ne)

/-! ## `NTT` -/

/-- Two layers on four registers. -/
def fwdQuad (d : Nat) : List Instr :=
  load4 d ++ bf .xmm0 .xmm5 .xmm3 .xmm8 .xmm7 .xmm7 ++ bf .xmm1 .xmm6 .xmm5 .xmm8 .xmm7 .xmm7 ++
    bf .xmm0 .xmm1 .xmm6 .xmm10 .xmm9 .xmm9 ++ bf .xmm3 .xmm5 .xmm1 .xmm12 .xmm11 .xmm11 ++
    [store 0 .xmm0, store d .xmm6, store (2 * d) .xmm3, store (3 * d) .xmm1]

/-- The butterflies of a group with its zetas at `r8`, and the next group. -/
def bfRow : List Instr :=
  [row8 .xmm12 0, odd .xmm13 .xmm12] ++ bf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm12 ++
    [store 0 .xmm0, store 1 .xmm3, fwdBy .rdx 2, fwdBy .r8 1]

/-- A group in the layers with `len` of 8, 4 and 2. -/
def fwd8 : List Instr := [load .xmm0 0, load .xmm1 1] ++ bfRow
def fwd4 : List Instr := [load .xmm5 0, load .xmm6 1, lanes0 .xmm0 .xmm5 .xmm6, lanes1 .xmm1 .xmm5 .xmm6] ++ bfRow
def fwd2 : List Instr :=
  [load .xmm5 0, load .xmm6 1, yb .vpunpcklqdq .xmm0 .xmm5 .xmm6, yb .vpunpckhqdq .xmm1 .xmm5 .xmm6] ++ bfRow

/-- With `[a₀, a₁, …]` in `a` and `[b₀, b₁, …]` in `b`: `[a₀, b₀, a₂, b₂, …]` to `d` and `[a₁, b₁, a₃, b₃, …]` to `e`. -/
def trn (d e a b : XReg) : List Instr :=
  [.vop (.vshift .pslldq .l256 .xmm2 b 4), .vop (.vshift .psrldq .l256 .xmm4 a 4), blend d a .xmm2, blend e .xmm4 b]

/-- A group of the last layer, whose zetas differ within a pair. -/
def fwd1 : List Instr :=
  [load .xmm5 0, load .xmm6 1] ++ trn .xmm0 .xmm1 .xmm5 .xmm6 ++ [row8 .xmm13 0, row8 .xmm12 1, odd .xmm14 .xmm12] ++
    bf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm14 ++ red .xmm0 ++ red .xmm3 ++
    [yb .vpunpckldq .xmm5 .xmm0 .xmm3, yb .vpunpckhdq .xmm6 .xmm0 .xmm3, lanes0 .xmm0 .xmm5 .xmm6, lanes1 .xmm1 .xmm5 .xmm6,
      store 0 .xmm0, store 1 .xmm1, fwdBy .rdx 2, fwdBy .r8 2]

def ntt : Prog isa :=
  .seq (.block (pro 3 ++ zetas3)) <| .seq (rcxLoop 8 (fwdQuad 8 ++ [fwdBy .rdx 1])) <| .seq (.block [first]) <|
  .seq (raxLoop 4 (.seq (.block (fwdBy .r8 3 :: zetas3)) (.seq (rcxLoop 2 (fwdQuad 2 ++ [fwdBy .rdx 1])) (.block [fwdBy .rdx 6])))) <|
  .seq (.block [first, fwdBy .r8 3]) <| .seq (rcxLoop 16 fwd8) <| .seq (.block [first]) <| .seq (rcxLoop 16 fwd4) <|
  .seq (.block [first]) <| .seq (rcxLoop 16 fwd2) <| .seq (.block [first, row .xmm11 1, row .xmm10 2]) <|
  .seq (rcxLoop 16 fwd1) (.block yepi)

/-! ## `NTT⁻¹` -/

/-- A group of the first layer. -/
def inv1 : List Instr :=
  [load .xmm5 0, load .xmm6 1, lanes1 .xmm0 .xmm6 .xmm5, lanes0 .xmm1 .xmm6 .xmm5,
    .vop (.vpshufd .l256 .xmm0 .xmm0 0x72), .vop (.vpshufd .l256 .xmm1 .xmm1 0x72),
    yb .vpunpcklqdq .xmm5 .xmm0 .xmm1, yb .vpunpckhqdq .xmm6 .xmm0 .xmm1, row8 .xmm13 0, row8 .xmm12 1, odd .xmm14 .xmm12] ++
    ibf .xmm5 .xmm6 .xmm3 .xmm13 .xmm12 .xmm14 ++ trn .xmm1 .xmm0 .xmm5 .xmm3 ++
    [store 0 .xmm0, store 1 .xmm1, fwdBy .rdx 2, back 2]

/-- The butterflies of a group in the next layers: its sums to `xmm0`, and the products to `xmm3`. -/
def ibfRow : List Instr :=
  [load .xmm0 0, load .xmm1 1, row8 .xmm12 0, odd .xmm13 .xmm12] ++ ibf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm12

/-- A group in the layers with `len` of 2, 4 and 8. -/
def inv2 : List Instr :=
  ibfRow ++ [yb .vpunpckhqdq .xmm5 .xmm0 .xmm3, yb .vpunpcklqdq .xmm6 .xmm0 .xmm3, store 0 .xmm5, store 1 .xmm6, fwdBy .rdx 2, back 1]
def inv4 : List Instr :=
  ibfRow ++ [lanes1 .xmm5 .xmm0 .xmm3, lanes0 .xmm6 .xmm0 .xmm3, store 0 .xmm5, store 1 .xmm6, fwdBy .rdx 2, back 1]
def inv8 : List Instr := ibfRow ++ [store 0 .xmm0, store 1 .xmm3, fwdBy .rdx 2, back 1]

/-- Two layers on four registers, with the zetas of `fwdQuad`. -/
def invQuad (d : Nat) : List Instr :=
  load4 d ++ ibf .xmm0 .xmm1 .xmm3 .xmm12 .xmm11 .xmm11 ++ ibf .xmm5 .xmm6 .xmm1 .xmm10 .xmm9 .xmm9 ++
    ibf .xmm0 .xmm5 .xmm6 .xmm8 .xmm7 .xmm7 ++ ibf .xmm3 .xmm1 .xmm5 .xmm8 .xmm7 .xmm7

def store4 (d : Nat) : List Instr := [store 0 .xmm0, store d .xmm3, store (2 * d) .xmm6, store (3 * d) .xmm5]

/-- The last two layers, the first zeta of which is scaled by `2³²/256`, as the other half of the coefficients is here. -/
def invLast : List Instr :=
  invQuad 8 ++ mul .xmm0 .xmm14 .xmm13 .xmm13 ++ mul .xmm3 .xmm14 .xmm13 .xmm13 ++ cadd .xmm0 ++ cadd .xmm3 ++ cadd .xmm6 ++
    cadd .xmm5 ++ store4 8 ++ [fwdBy .rdx 1]

def nttInv : Prog isa :=
  .seq (.block (pro 96)) <| .seq (rcxLoop 16 inv1) <| .seq (.block [first, fwdBy .r8 1]) <| .seq (rcxLoop 16 inv2) <|
  .seq (.block [first]) <| .seq (rcxLoop 16 inv4) <| .seq (.block [first]) <| .seq (rcxLoop 16 inv8) <|
  .seq (.block [first, back 2]) <|
  .seq (raxLoop 4 (.seq (.block zetas3) (.seq (rcxLoop 2 (invQuad 2 ++ store4 2 ++ [fwdBy .rdx 1])) (.block [fwdBy .rdx 6, back 3])))) <|
  .seq (.block [first, row .xmm7 98, row .xmm9 4, row .xmm11 5, row .xmm13 99, odd .xmm8 .xmm7, odd .xmm10 .xmm9,
    odd .xmm12 .xmm11, odd .xmm14 .xmm13]) <|
  .seq (rcxLoop 8 invLast) (.block yepi)

end Shoup

end VG.Impl.MlDsa.X86_64.Arith
