module

public import VerifiedGarbage.Spec.Argon2
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Argon2 compression G on ARM64

Baseline instructions; no additional CPU feature is required. Inputs are x0
and x1, output x2, scratch x3. Scratch holds R at offset 0 and its permuted
copy at offset 1024; R and the output are computed two words at a time, in
v0 and v1. Each row or column is loaded into sixteen registers
(x0–x2, x4–x16), permuted there with x17 as the only temporary, and stored
back; the output pointer waits in v16 meanwhile. The initialization, the
rows, the columns and the output are each a loop of eight steps, which move
the pointers on and count in x19 (x3 starts the rows and the columns at the
permuted copy); the caller's x19 waits in v17. Every
address is a public pointer plus a fixed offset, and the only branches are on
the count; there are no calls or stack accesses.
-/

@[expose] public section

namespace VG.Impl.Argon2.AArch64

open VG.AArch64

/-- BlaMka addition `a ← a + b + 2 · lo(a) · lo(b)`: each UMADDL adds the
product of the low halves to one operand, `t` to `b` and `a` to itself. -/
def addMul (a b t : Reg) : List Instr := [.umaddl t a b b, .umaddl a a b a, .add .x a a t]

/-- One low-half product with three additions. Interleaving this with the
multiply-add form balances the multiplier and integer-add pipelines. -/
def addMulOnce (a b t : Reg) : List Instr :=
  [.umull t a b, .add .x a a b, .add .x a a t, .add .x a a t]

/-- Alternate the two equivalent arithmetic forms among independent chains. -/
def chainAdd (i : Nat) (a b : Reg) : List Instr :=
  if i % 2 = 1 then addMulOnce a b .x17 else addMul a b .x17

/-- Half of GB, parameterized by its two rotation counts. -/
def halfGB (a b c d t : Reg) (r1 r2 : Nat) : List Instr :=
  addMul a b t ++
  ([.logic .eor .x d d a, .ror .x d d r1] : List Instr) ++
  addMul c d t ++
  ([.logic .eor .x b b c, .ror .x b b r2] : List Instr)

/-- GB on registers `a`–`d`, with the temporary `t`. -/
def gb (a b c d t : Reg) : List Instr := halfGB a b c d t 32 24 ++ halfGB a b c d t 16 63

/-- The sixteen registers holding a row or column. -/
def lanes : Vector Reg 16 :=
  #v[.x0, .x1, .x2, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

/-- The register of word `j` of a row or column. -/
def lane (j : Fin 16) : Reg := lanes[j]

/-- GB on words `a,b,c,d` of the row or column in registers. -/
def gbOn (a b c d : Fin 16) : Prog isa := .block (gb (lane a) (lane b) (lane c) (lane d) .x17)

/-- Four independent GB chains, advanced one addition or rotation stage at
once. Every BlaMka step consumes `x17` before the next step reuses it. -/
def halfGBs (qs : List (Reg × Reg × Reg × Reg)) (r1 r2 : Nat) : List Instr :=
  qs.zipIdx.flatMap (fun ((a, b, _, _), i) => chainAdd i a b) ++
  qs.flatMap (fun (a, _, _, d) => [.logic .eor .x d d a, .ror .x d d r1]) ++
  qs.zipIdx.flatMap (fun ((_, _, c, d), i) => chainAdd i c d) ++
  qs.flatMap (fun (_, b, c, _) => [.logic .eor .x b b c, .ror .x b b r2])

def gbGroup (qs : List (Reg × Reg × Reg × Reg)) : Prog isa :=
  .block (halfGBs qs 32 24 ++ halfGBs qs 16 63)

/-- P on the sixteen registers, interleaving the four independent chains
within each half-round without additional registers or memory accesses. -/
def permute : Prog isa :=
  .seq (gbGroup [(lane 0, lane 4, lane 8, lane 12),
    (lane 1, lane 5, lane 9, lane 13), (lane 2, lane 6, lane 10, lane 14),
    (lane 3, lane 7, lane 11, lane 15)])
    (gbGroup [(lane 0, lane 5, lane 10, lane 15),
      (lane 1, lane 6, lane 11, lane 12), (lane 2, lane 7, lane 8, lane 13),
      (lane 3, lane 4, lane 9, lane 14)])

/-- The even word of pair `i` of a row or column. -/
def ev (i : Fin 8) : Fin 16 := ⟨2 * i.val, by omega⟩

/-- The odd word of pair `i`, next to the even one in the block. -/
def od (i : Fin 8) : Fin 16 := ⟨2 * i.val + 1, by omega⟩

/-- `x17`, for the pairs that a pair's offset does not reach from `x3`. -/
def far : Instr := .addImm .x .x17 .x3 512

/-- Load pair `i` of the row or column selected by `index`, from the part of
the permuted scratch block at `x3`. -/
def loadPair (index : Fin 16 → Fin 128) (i : Fin 8) : Instr :=
  let o := 8 * (index (ev i)).val
  if o < 512 then .ldp (lane (ev i)) (lane (od i)) .x3 o
  else .ldp (lane (ev i)) (lane (od i)) .x17 (o - 512)

/-- Store pair `i` of the row or column back. -/
def storePair (index : Fin 16 → Fin 128) (i : Fin 8) : Instr :=
  let o := 8 * (index (ev i)).val
  if o < 512 then .stp (lane (ev i)) (lane (od i)) .x3 o
  else .stp (lane (ev i)) (lane (od i)) .x17 (o - 512)

/-- P over a row or column selected by `index`. -/
def permuteAt (index : Fin 16 → Fin 128) : Prog isa :=
  .seq (.block (far :: (List.finRange 8).map (loadPair index))) <|
  .seq permute (.block (far :: (List.finRange 8).map (storePair index)))

/-- Copy two words of X XOR Y into both scratch blocks. -/
def initPair (i : Nat) : List Instr := [
  .ldrq .v0 .x0 (16 * i), .ldrq .v1 .x1 (16 * i),
  .vop (.logic .eor .v0 .v0 .v1),
  .strq .v0 .x3 (16 * i), .strq .v0 .x3 (1024 + 16 * i)]

/-- XOR the original R into two permuted words and write the output. -/
def finishPair (i : Nat) : List Instr := [
  .ldrq .v0 .x3 (1024 + 16 * i), .ldrq .v1 .x3 (16 * i),
  .vop (.logic .eor .v0 .v0 .v1), .strq .v0 .x2 (16 * i)]

/-- Load the count of a loop's steps. -/
def count : Instr := .movz .x .x19 8 0

/-- The end of a loop's step: move the pointers `rs` on by `n` bytes, and count. -/
def endStep (rs : List Reg) (n : Nat) : List Instr :=
  rs.map (fun r => .addImm .x r r n) ++ [.subImm .x .x19 .x19 1]

/-- Run `body` until the count is zero. -/
def steps (body : Prog isa) : Prog isa := .loop body (.nonzero .x .x19)

/-- One step of the initialization: 128 bytes. -/
def initStep : List Instr := (List.range 8).flatMap initPair ++ endStep [.x0, .x1, .x3] 128

/-- P on the row or column selected by `index` at the scratch pointer, which
moves on by `n` bytes. -/
def permuteStep (index : Fin 16 → Fin 128) (n : Nat) : Prog isa :=
  .seq (permuteAt index) (.block (endStep [.x3] n))

/-- One step of the output: 128 bytes. -/
def finishStep : List Instr := (List.range 8).flatMap finishPair ++ endStep [.x2, .x3] 128

/-- The complete compression function. The input pointers are `x0,x1`,
the output pointer is `x2`, and scratch is `x3`. -/
def compress : Prog isa :=
  .seq (.block [.vop (.dup .d2 .v17 .x19), count]) <|
  .seq (steps (.block initStep)) <|
  .seq (.block [.vop (.dup .d2 .v16 .x2), count]) <|
  .seq (steps (permuteStep (Spec.Argon2.rowIndex 0) 128)) <|
  .seq (.block [.subImm .x .x3 .x3 1024, count]) <|
  .seq (steps (permuteStep (Spec.Argon2.colIndex 0) 16)) <|
  .seq (.block [.subImm .x .x3 .x3 1152, .umov .x .x2 .v16 0, count]) <|
  .seq (steps (.block finishStep)) <|
  .block [.umov .x .x19 .v17 0]

end VG.Impl.Argon2.AArch64
