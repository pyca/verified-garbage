module

public import VerifiedGarbage.Spec.Argon2
public import VerifiedGarbage.Impl.Blake2.Arm.CompressB

/-!
# Argon2 compression G on ARMv7

`vg_argon2_compress(x = r0, y = r1, out = r2, scratch = r3)`.

* `r3` holds `scratch`, but in the loops below. `[0, 1024)` holds R = X XOR Y, and
  `[1024, 2048)` the block P permutes (word `k` at `1024 + 8k`). The caller's
  `r4`–`r10` and our return address (`lr`) are kept in `scratch[2048, 2080)`,
  and `out` in `scratch[2084, 2088)`.
* P runs on the rows in a loop, then on the columns in another: GB, which
  uses every other register but `r11`, addresses the words of row 0 (column 0) at `r3`,
  and each iteration moves `r3` on to the next row (column), 128 (16) bytes
  further, and back after the loop. The count of rows (columns) left is kept
  in the word at `r3 + 2088`, which moves with `r3`, beyond `out`'s. So the
  code has eight copies of GB, not 128.
* X XOR Y is stored, and the output written, in two more loops, of 16 words of
  32 bits an iteration, which move the pointers on and count down in `r6`.
* Each 64-bit word is a pair of 32-bit words, the low one first (as in
  memory), as in BLAKE2b (`Impl/Blake2/Arm/CompressB.lean`, whose exclusive or
  and rotations this uses). GB loads its four words into `r4`–`r10` and `r12`, computes
  its eight steps in registers, and stores them back; the rotations rename the
  registers, so the code takes each result from where it ends up. `r11`, the
  frame pointer, holds none of them.
* The model has only the 32-bit `mul` (no `umull`), so `addMul` computes the
  high half of the product of the low halves from four products of 16-bit
  halves (`mulHi`), and its low half with one more `mul`; four temporaries
  (`r0`–`r2` and one of `r6`, `r12`, `lr`) hold the partial products.
* Every address is `r0`–`r3` plus a constant, and the only branches are the
  loops', on their counts, which are public.
-/

@[expose] public section

namespace VG.Impl.Argon2.Arm

open VG.Arm
open VG.Impl.Sha512.Arm (ld st add64)
open VG.Impl.Blake2.Arm.B (xor64 rotr rotr')

/-- `++`, grouping to the right (see `Impl/Sha512/Arm.lean`). -/
local infixr:65 " +++ " => HAppend.hAppend

/-- `t2 :=` the high half of `x · y` (`x`, `y` 32 bits), from the four products
of their 16-bit halves: with `e = x₀y₁ + ⌊x₀y₀ / 2¹⁶⌋` (in `t0`) and
`f = x₁y₀ + e mod 2¹⁶` (in `t1`), both below 2³², the high half is
`x₁y₁ + ⌊e / 2¹⁶⌋ + ⌊f / 2¹⁶⌋`. `x` and `y` are kept; `t0`–`t3` are written. -/
def mulHi (x y t0 t1 t2 t3 : Reg) : List Instr :=
  [.mov t0 (.shifted x .lsl 16), .mov t0 (.shifted t0 .lsr 16),
   .mov t1 (.shifted y .lsl 16), .mov t1 (.shifted t1 .lsr 16),
   .mul t2 t0 t1, .mov t3 (.shifted y .lsr 16), .mul t0 t0 t3, .dp .add t0 t0 (.shifted t2 .lsr 16),
   .mov t2 (.shifted x .lsr 16), .mul t1 t2 t1, .mul t2 t2 t3,
   .mov t3 (.shifted t0 .lsl 16), .dp .add t1 t1 (.shifted t3 .lsr 16),
   .dp .add t2 t2 (.shifted t0 .lsr 16), .dp .add t2 t2 (.shifted t1 .lsr 16)]

/-- `(al, ah) := addMul((al, ah), (bl, bh))`: the product of the low halves
(`t0` low, `t2` high), doubled, then `b` added. -/
def addMul (al ah bl bh t0 t1 t2 t3 : Reg) : List Instr :=
  mulHi al bl t0 t1 t2 t3 +++ .mul t0 al bl :: add64 t0 t2 t0 t2 +++ add64 al ah t0 t2 +++
    add64 al ah bl bh

/-- GB (RFC 9106 §3.6) on the words at `[r3, #a]`, …, `[r3, #d]`, with the
registers renamed as in BLAKE2b's `G` (`Impl/Blake2/Arm/CompressB.lean`). -/
def gb (a b c d : Nat) : List Instr :=
  ld .r4 .r5 .r3 a +++ ld .r6 .r7 .r3 b +++ ld .r8 .r9 .r3 c +++ ld .r10 .r12 .r3 d +++
  -- a := addMul(a, b)
  addMul .r4 .r5 .r6 .r7 .r0 .r1 .r2 .lr +++
  -- d := (d ⊕ a) >>> 32: in (r12, r10)
  xor64 .r10 .r12 .r4 .r5 +++
  -- c := addMul(c, d)
  addMul .r8 .r9 .r12 .r10 .r0 .r1 .r2 .lr +++
  -- b := (b ⊕ c) >>> 24: in (lr, r7)
  xor64 .r6 .r7 .r8 .r9 +++ rotr 24 .lr .r6 .r7 +++
  -- a := addMul(a, b)
  addMul .r4 .r5 .lr .r7 .r0 .r1 .r2 .r6 +++
  -- d := (d ⊕ a) >>> 16: in (r6, r10)
  xor64 .r12 .r10 .r4 .r5 +++ rotr 16 .r6 .r12 .r10 +++
  -- c := addMul(c, d)
  addMul .r8 .r9 .r6 .r10 .r0 .r1 .r2 .r12 +++
  -- b := (b ⊕ c) >>> 63: in (r12, r7)
  xor64 .lr .r7 .r8 .r9 +++ rotr' 63 .r12 .lr .r7 +++
  st .r4 .r5 .r3 a +++ st .r12 .r7 .r3 b +++ st .r8 .r9 .r3 c +++ st .r6 .r10 .r3 d

/-- The word `k` of the permuted block. -/
def wOff (k : Nat) : Nat := 1024 + 8 * k

/-- GB on words `a, b, c, d` of the permuted block. -/
def gbAt (a b c d : Nat) : Prog isa := .block (gb (wOff a) (wOff b) (wOff c) (wOff d))

/-- P over a row or column selected by `index`. -/
def permuteAt (index : Fin 16 → Fin 128) : Prog isa :=
  let step (a b c d : Fin 16) := gbAt (index a).val (index b).val (index c).val (index d).val
  .seq (step 0 4 8 12) <| .seq (step 1 5 9 13) <|
  .seq (step 2 6 10 14) <| .seq (step 3 7 11 15) <|
  .seq (step 0 5 10 15) <| .seq (step 1 6 11 12) <|
  .seq (step 2 7 8 13) (step 3 4 9 14)

/-- Where a pass keeps the count of rows or columns left, from `r3`. -/
def ctrOff : Nat := 2088

/-- The end of an iteration of a pass: count down the rows or columns left,
move `r3` on by `stride` bytes, keep the count there, and compare it with 0. -/
def next (stride : Nat) : List Instr :=
  [.ldr .r0 .r3 ctrOff, .dp .sub .r0 .r0 (.imm 1), .dp .add .r3 .r3 (.imm (BitVec.ofNat 32 stride)),
    .str .r0 .r3 ctrOff, .cmp .r0 (.imm 0)]

/-- P on the eight rows (`index` is row 0, `stride` 128) or columns (column 0,
16): eight times P on `index` at `r3`, moving `r3` on by `stride`, then back. -/
def pass (index : Fin 16 → Fin 128) (stride : Nat) : Prog isa :=
  .seq (.block [.mov .r0 (.imm 8), .str .r0 .r3 ctrOff]) <|
  .seq (.loop (.seq (permuteAt index) (.block (next stride))) .ne)
    (.block [.dp .sub .r3 .r3 (.imm (BitVec.ofNat 32 (8 * stride)))])

/-- The rows, then the columns. -/
def rounds : Prog isa := .seq (pass (Spec.Argon2.rowIndex 0) 128) (pass (Spec.Argon2.colIndex 0) 16)

/-- Where the caller's registers and `out` are kept; nothing writes `r11`. -/
def saved : List (Reg × Nat) :=
  [(.r4, 2048), (.r5, 2052), (.r6, 2056), (.r7, 2060), (.r8, 2064), (.r9, 2068), (.r10, 2072),
   (.lr, 2076)]

def outOff : Nat := 2084

/-- What the prologue stores: the caller's registers and `out`. -/
def spill : List (Reg × Nat) := saved ++ [(.r2, outOff)]

/-- Save the caller's registers and `out`. -/
def prologue : List Instr := spill.map fun p => .str p.1 .r3 p.2

/-- 32-bit word `i` of X XOR Y, to both halves of scratch. -/
def initWord (i : Nat) : List Instr :=
  [.ldr .r4 .r0 (4 * i), .ldr .r5 .r1 (4 * i), .dp .eor .r4 .r4 (.reg .r5),
    .str .r4 .r3 (4 * i), .str .r4 .r3 (1024 + 4 * i)]

/-- 32-bit word `i` of the output: the permuted block XOR R, to `out` (`r2`). -/
def finishWord (i : Nat) : List Instr :=
  [.ldr .r4 .r3 (1024 + 4 * i), .ldr .r5 .r3 (4 * i), .dp .eor .r4 .r4 (.reg .r5),
    .str .r4 .r2 (4 * i)]

/-- Move the pointers `ps` on by 16 words, and count an iteration in `r6`. -/
def advance (ps : List Reg) : List Instr :=
  ps.map (fun p => .dp .add p p (.imm 64)) +++ [.subs .r6 .r6 (.imm 1)]

/-- X XOR Y to both halves of scratch, 16 words an iteration. -/
def init : Prog isa :=
  .seq (.loop (.block ((List.range 16).flatMap initWord +++ advance [.r0, .r1, .r3])) .ne)
    (.block [.dp .sub .r3 .r3 (.imm 1024)])

/-- Write the output (`out` loaded), 16 words an iteration. -/
def finish : Prog isa :=
  .seq (.block [.mov .r6 (.imm 16)])
    (.loop (.block ((List.range 16).flatMap finishWord +++ advance [.r2, .r3])) .ne)

/-- Restore `scratch` and the caller's registers. -/
def epilogue : List Instr :=
  .dp .sub .r3 .r3 (.imm 1024) :: saved.map (fun p => .ldr p.1 .r3 p.2)

def compress : Prog isa :=
  .seq (.seq (.block (prologue +++ [.mov .r6 (.imm 16)])) init) <|
  .seq rounds (.seq (.block [.ldr .r2 .r3 outOff]) (.seq finish (.block epilogue)))

end VG.Impl.Argon2.Arm
