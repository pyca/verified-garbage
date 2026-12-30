module

public import VerifiedGarbage.Impl.AArch64Weave
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Argon2 compression G on ARM64

Baseline instructions; no additional CPU feature is required. Inputs are x0
and x1, output x2, scratch x3; x4 is zero to write the output and anything
else to XOR into it. An input may be the output block itself.

Four permutations P run at a time: two one after another in general registers
(x0–x2, x4–x16, with x17 and x23 as temporaries) and, interleaved with them,
two side by side in vector registers (v0–v7 and v16–v23, with v24–v29 as
temporaries and byte masks for two of the rotations in v30 and v31). The rows
are read from the inputs and their permutations written to scratch; the columns
are read from there, and their permutations written to the output with the
inputs, and the block to XOR, XORed in: the output's own old contents or, if
they are not wanted, a block of zeros in scratch. Both are a loop of two steps,
counted in x19, whose pointers (x3, and x20, x21, x22 and x27 for the inputs,
the output and the block to XOR; x24, x25 and x26 are 512 bytes past x20, x21
and x27) move on. Scratch holds the rows' permutations at offset 0, the
caller's x19–x27 at 1024 and the zeros at 2048. Every address is a public
pointer plus a fixed offset, and the only branches are on the count and x4;
there are no calls or stack accesses.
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

/-- The sixteen registers holding a row or column. -/
def lanes : Vector Reg 16 :=
  #v[.x0, .x1, .x2, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

/-- The register of word `j` of a row or column. -/
def lane (j : Fin 16) : Reg := lanes[j]

/-- Four independent GB chains, advanced one addition or rotation stage at
once. Every BlaMka step consumes `x17` before the next step reuses it. -/
def halfGBs (qs : List (Reg × Reg × Reg × Reg)) (r1 r2 : Nat) : List Instr :=
  qs.zipIdx.flatMap (fun ((a, b, _, _), i) => chainAdd i a b) ++
  qs.flatMap (fun (a, _, _, d) => [.logic .eor .x d d a, .ror .x d d r1]) ++
  qs.zipIdx.flatMap (fun ((_, _, c, d), i) => chainAdd i c d) ++
  qs.flatMap (fun (_, b, c, _) => [.logic .eor .x b b c, .ror .x b b r2])

def gbGroup (qs : List (Reg × Reg × Reg × Reg)) : List Instr :=
  halfGBs qs 32 24 ++ halfGBs qs 16 63

def columns : List (Reg × Reg × Reg × Reg) :=
  [(lane 0, lane 4, lane 8, lane 12), (lane 1, lane 5, lane 9, lane 13),
    (lane 2, lane 6, lane 10, lane 14), (lane 3, lane 7, lane 11, lane 15)]

def diagonals : List (Reg × Reg × Reg × Reg) :=
  [(lane 0, lane 5, lane 10, lane 15), (lane 1, lane 6, lane 11, lane 12),
    (lane 2, lane 7, lane 8, lane 13), (lane 3, lane 4, lane 9, lane 14)]

/-- P on the sixteen registers, interleaving the four independent chains
within each half-round without additional registers or memory accesses. -/
def permute : List Instr := gbGroup columns ++ gbGroup diagonals

/-! ## P in vector registers -/

/-- The steps of P on words two to a register: each `add` and `rot` works on two
registers, so on four words. -/
inductive VStep where
  /-- `a ← a + b + 2 · lo(a) · lo(b)` for `a` in `a0`, `a1` and `b` in `b0`, `b1`. -/
  | add (a0 a1 b0 b1 t0 t1 : VReg)
  /-- `d ← (d ⊕ a) ⋙ n` for `n` one of P's four counts. -/
  | rot (n : Nat) (d0 d1 a0 a1 t0 t1 : VReg)
  /-- The high word of `n` and the low word of `m`. -/
  | ext (d n m : VReg)
  deriving DecidableEq

def VStep.code : VStep → List VOp
  | .add a0 a1 b0 b1 t0 t1 => [
      .perm .uzp1 .s4 t0 a0 a1, .perm .uzp1 .s4 t1 b0 b1,
      .add .d2 a0 a0 b0, .add .d2 a1 a1 b1,
      .umlal false a0 t0 t1, .umlal true a1 t0 t1, .umlal false a0 t0 t1, .umlal true a1 t0 t1]
  | .rot n d0 d1 a0 a1 t0 t1 =>
    if n = 63 then [
      .logic .eor t0 d0 a0, .logic .eor t1 d1 a1, .add .d2 d0 t0 t0, .add .d2 d1 t1 t1,
      .shift .sri .d2 d0 t0 63, .shift .sri .d2 d1 t1 63]
    else [.logic .eor d0 d0 a0, .logic .eor d1 d1 a1] ++
      if n = 32 then [.rev .rev64s d0 d0, .rev .rev64s d1 d1]
      else let m := if n = 24 then .v30 else .v31; [.tbl d0 d0 m, .tbl d1 d1 m]
  | .ext d n m => [.ext d n m 8]

/-- GB on four columns at once, each of `a`–`d` in two registers. -/
def vgb (a0 a1 b0 b1 c0 c1 d0 d1 t0 t1 : VReg) : List VStep := [
  .add a0 a1 b0 b1 t0 t1, .rot 32 d0 d1 a0 a1 t0 t1, .add c0 c1 d0 d1 t0 t1, .rot 24 b0 b1 c0 c1 t0 t1,
  .add a0 a1 b0 b1 t0 t1, .rot 16 d0 d1 a0 a1 t0 t1, .add c0 c1 d0 d1 t0 t1, .rot 63 b0 b1 c0 c1 t0 t1]

/-- Register `i` of the first or second P. -/
def vlane (second : Bool) (i : Fin 8) : VReg :=
  if second then #v[.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23][i]
  else #v[.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7][i]

/-- Temporary `i` of the first or second P. -/
def vtemp (second : Bool) (i : Fin 3) : VReg :=
  if second then #v[.v27, .v28, .v29][i] else #v[.v24, .v25, .v26][i]

/-- The columns of P's four-by-four matrix of words. -/
def vcolumns (s : Bool) : List VStep :=
  let q := vlane s; let t := vtemp s
  vgb (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (t 0) (t 1)

/-- The diagonals: they are turned into columns and back, in part in
temporaries, which spares moves. -/
def vdiagonals (s : Bool) : List VStep :=
  let q := vlane s; let t := vtemp s
  ([.ext (t 0) (q 2) (q 3), .ext (q 3) (q 3) (q 2), .ext (t 1) (q 7) (q 6), .ext (q 7) (q 6) (q 7)] : List VStep) ++
  vgb (q 0) (q 1) (t 0) (q 3) (q 5) (q 4) (t 1) (q 7) (q 2) (q 6) ++
  ([.ext (q 2) (q 3) (t 0), .ext (q 3) (t 0) (q 3), .ext (q 6) (t 1) (q 7), .ext (q 7) (q 7) (t 1)] : List VStep)

def vcode (steps : List VStep) : List Instr := (steps.flatMap VStep.code).map .vop

/-- Both P's, instruction by instruction. -/
def vboth (steps : Bool → List VStep) : List Instr :=
  AArch64Weave.weave (vcode (steps false)) (vcode (steps true))

/-! ## Loads and stores -/

/-- The even word of pair `i` of a row or column. -/
def ev (i : Fin 8) : Fin 16 := ⟨2 * i.val, by omega⟩

/-- The odd word of pair `i`, next to the even one in the block. -/
def od (i : Fin 8) : Fin 16 := ⟨2 * i.val + 1, by omega⟩

/-- Load two words into `x17` and `x23` and XOR them into pair `i`. -/
def xorPair (i : Fin 8) (base : Reg) (o : Nat) : List Instr := [
  .ldp .x17 .x23 base o,
  .logic .eor .x (lane (ev i)) (lane (ev i)) .x17, .logic .eor .x (lane (od i)) (lane (od i)) .x23]

/-- Row `r` of a step, of the inputs' XOR. -/
def loadRow (r : Nat) : List Instr := (List.finRange 8).flatMap fun i =>
  .ldp (lane (ev i)) (lane (od i)) .x20 (128 * r + 16 * i.val) :: xorPair i .x21 (128 * r + 16 * i.val)

def storeRow (r : Nat) : List Instr := (List.finRange 8).map fun i =>
  .stp (lane (ev i)) (lane (od i)) .x3 (128 * r + 16 * i.val)

/-- Pair `i` of column `c` of a step is at this offset from `lo`, or from `hi`,
512 bytes on. -/
def colOff (c : Nat) (i : Fin 8) : Nat := 128 * (i.val % 4) + 16 * c

def near (i : Fin 8) (lo hi : Reg) : Reg := if i.val < 4 then lo else hi

def loadColumn (c : Nat) : List Instr := .addImm .x .x17 .x3 512 ::
  (List.finRange 8).map fun i => .ldp (lane (ev i)) (lane (od i)) (near i .x3 .x17) (colOff c i)

def storePair (c : Nat) (i : Fin 8) : List Instr :=
  if i.val < 4 then [.stp (lane (ev i)) (lane (od i)) .x22 (colOff c i)]
  else [.str .x (lane (ev i)) .x22 (512 + colOff c i), .str .x (lane (od i)) .x22 (512 + colOff c i + 8)]

/-- Write column `c` of a step to the output, with the inputs and the old block XORed in. -/
def storeColumn (c : Nat) : List Instr := (List.finRange 8).flatMap fun i =>
  xorPair i (near i .x20 .x24) (colOff c i) ++ xorPair i (near i .x21 .x25) (colOff c i) ++
  xorPair i (near i .x27 .x26) (colOff c i) ++ storePair c i

/-- Load two vectors and XOR them into `a` and `b`. -/
def vxorPair (a b t0 t1 : VReg) (base : Reg) (o : Nat) : List Instr := [
  .ldpq t0 t1 base o, .vop (.logic .eor a a t0), .vop (.logic .eor b b t1)]

/-- The third and fourth row of a step, of the inputs' XOR. -/
def vloadRows : List Instr := (List.finRange 8).flatMap fun k =>
  let s := decide (4 ≤ k.val)
  let a := vlane s ⟨2 * (k.val % 4), by omega⟩
  let b := vlane s ⟨2 * (k.val % 4) + 1, by omega⟩
  .ldpq a b .x20 (256 + 32 * k.val) :: vxorPair a b .v24 .v25 .x21 (256 + 32 * k.val)

def vstoreRows : List Instr := (List.finRange 8).map fun k =>
  let s := decide (4 ≤ k.val)
  .stpq (vlane s ⟨2 * (k.val % 4), by omega⟩) (vlane s ⟨2 * (k.val % 4) + 1, by omega⟩) .x3
    (256 + 32 * k.val)

/-- The third and fourth column of a step, side by side. -/
def vloadColumns : List Instr := (List.finRange 8).map fun i =>
  .ldpq (vlane false i) (vlane true i) .x3 (32 + 128 * i.val)

def vstoreColumns : List Instr := (List.finRange 8).flatMap fun i =>
  let a := vlane false i
  let b := vlane true i
  let o := 32 + 128 * i.val
  vxorPair a b .v24 .v25 .x20 o ++ vxorPair a b .v26 .v27 .x21 o ++ vxorPair a b .v28 .v29 .x27 o ++
    [.stpq a b .x22 o]

/-! ## The loops -/

/-- The end of a loop's step: move the pointers `rs` on by `n` bytes, and count. -/
def endStep (rs : List Reg) (n : Nat) : List Instr :=
  rs.map (fun r => .addImm .x r r n) ++ [.subImm .x .x19 .x19 1]

/-- Four P's: `load`, `store` and `vload`, `vstore` are the loads and stores of
the two in general registers and of the two in vector registers. -/
def four (load store : Nat → List Instr) (vload vstore : List Instr) : List Instr :=
  AArch64Weave.weave (load 0 ++ permute) (vload ++ vboth vcolumns) ++
  AArch64Weave.weave (store 0 ++ (load 1 ++ (permute ++ store 1))) (vboth vdiagonals) ++ vstore

def rowStep : List Instr :=
  four loadRow storeRow vloadRows vstoreRows ++ endStep [.x3, .x20, .x21] 512

/-- The pointers to the inputs' and the old block's second halves. -/
def halves : List Instr := [.addImm .x .x24 .x20 512, .addImm .x .x25 .x21 512, .addImm .x .x26 .x27 512]

def columnStep : List Instr :=
  halves ++ (four loadColumn storeColumn vloadColumns vstoreColumns ++
    endStep [.x3, .x20, .x21, .x22, .x27] 64)

/-- Two steps. -/
def twice (body : List Instr) : Prog isa :=
  .seq (.block [.movz .x .x19 2 0]) (.loop (.block body) (.nonzero .x .x19))

/-- Save the caller's registers and set up the pointers. -/
def save : List Instr := [
  .addImm .x .x17 .x3 1024, .stp .x19 .x20 .x17 0, .stp .x21 .x22 .x17 16, .stp .x23 .x24 .x17 32,
  .stp .x25 .x26 .x17 48, .str .x .x27 .x17 64,
  .addImm .x .x20 .x0 0, .addImm .x .x21 .x1 0, .addImm .x .x22 .x2 0, .addImm .x .x27 .x2 0]

/-- A block of zeros to XOR. -/
def zeros : List Instr := [.addImm .x .x27 .x3 2048, .vop (.movi0 .v0)] ++
  (List.finRange 32).map fun i => .stpq .v0 .v0 .x27 (32 * i.val)

/-- `x17 ← w` -/
def const64 (w : BitVec 64) : List Instr := [
  .movz .x .x17 (w.extractLsb' 0 16) 0, .movk .x .x17 (w.extractLsb' 16 16) 1,
  .movk .x .x17 (w.extractLsb' 32 16) 2, .movk .x .x17 (w.extractLsb' 48 16) 3]

/-- The masks with which `tbl` rotates words right by 24 and by 16 bits. -/
def masks : List Instr :=
  const64 0x0201000706050403 ++ .vop (.dup .d2 .v30 .x17) ::
  const64 0x0a09080f0e0d0c0b ++ .vop (.ins .d2 .v30 1 .x17) ::
  const64 0x0100070605040302 ++ .vop (.dup .d2 .v31 .x17) ::
  const64 0x09080f0e0d0c0b0a ++ [.vop (.ins .d2 .v31 1 .x17)]

def restore : List Instr := [
  .addImm .x .x17 .x3 896, .ldp .x19 .x20 .x17 0, .ldp .x21 .x22 .x17 16, .ldp .x23 .x24 .x17 32,
  .ldp .x25 .x26 .x17 48, .ldr .x .x27 .x17 64]

/-- The complete compression function. -/
def compress : Prog isa :=
  .seq (.block save) <|
  .seq (.ite (.zero .x .x4) (.block zeros) (.block [])) <|
  .seq (.block masks) <|
  .seq (twice rowStep) <|
  .seq (.block ([.x3, .x20, .x21].map fun r => .subImm .x r r 1024)) <|
  .seq (twice columnStep) <|
  .block restore

end VG.Impl.Argon2.AArch64
