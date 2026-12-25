module

public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on AArch64: multiples of the generator by sums in trees

The comb of 4 combs of 8 teeth in 12 columns (`Proof/P384/AArch64/TreeTerms.lean`), each column's four entries summed
by a tree of chords over a common scale, with the result so far (`Proof/P384/AArch64/TreeCol.lean`). A column is
steps of the field's operations on slots (`Step`): the entries' halves `(x / 2, y / 2)` in slots 0 to 7 (`x` of
entry `i` in slot `i`, `y` in slot `4 + i`), the result `(X, Y)` over its scale `W` in slots 10 to 12, which the
column replaces.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64.Tree

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th subs)

/-- The first column. -/
def firstSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 15, 14⟩,
  ⟨.mul, 19, 16, 13⟩,
  ⟨.sqr, 15, 17, 0⟩,
  ⟨.mul, 14, 15, 17⟩,
  ⟨.add, 16, 0, 1⟩,
  ⟨.muln, 13, 15, 16⟩,
  ⟨.add, 0, 4, 5⟩,
  ⟨.wmul, 8, 14, 0⟩,
  ⟨.sqr2, 1, 18, 13⟩,
  ⟨.add, 16, 1, 13⟩,
  ⟨.mulw, 4, 18, 16⟩,
  ⟨.add, 5, 2, 3⟩,
  ⟨.muln, 0, 15, 5⟩,
  ⟨.add, 13, 6, 7⟩,
  ⟨.wmul, 8, 14, 13⟩,
  ⟨.sqr2, 18, 19, 0⟩,
  ⟨.add, 16, 18, 0⟩,
  ⟨.mulw, 2, 19, 16⟩,
  ⟨.sub, 3, 18, 1⟩,
  ⟨.sub, 15, 2, 4⟩,
  ⟨.add, 5, 15, 15⟩,
  ⟨.sqr, 6, 3, 0⟩,
  ⟨.mul, 7, 6, 3⟩,
  ⟨.add, 14, 3, 3⟩,
  ⟨.mul, 12, 17, 14⟩,
  ⟨.add, 13, 1, 18⟩,
  ⟨.add, 13, 13, 13⟩,
  ⟨.muln, 0, 6, 13⟩,
  ⟨.add, 19, 4, 2⟩,
  ⟨.add, 19, 19, 19⟩,
  ⟨.add, 19, 19, 19⟩,
  ⟨.wmul, 8, 7, 19⟩,
  ⟨.sqr2, 10, 5, 0⟩,
  ⟨.add, 16, 10, 0⟩,
  ⟨.mulw, 11, 5, 16⟩]

/-- Every other column. -/
def colSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 12, 14⟩,
  ⟨.mul, 19, 12, 13⟩,
  ⟨.mul, 14, 18, 13⟩,
  ⟨.mul, 13, 15, 18⟩,
  ⟨.mul, 15, 16, 19⟩,
  ⟨.sqr, 18, 14, 0⟩,
  ⟨.mul, 16, 18, 14⟩,
  ⟨.sqr, 19, 17, 0⟩,
  ⟨.mul, 17, 19, 17⟩,
  ⟨.mul, 19, 10, 19⟩,
  ⟨.mul, 17, 11, 17⟩,
  ⟨.add, 0, 0, 1⟩,
  ⟨.muln, 1, 18, 0⟩,
  ⟨.add, 0, 4, 5⟩,
  ⟨.wmul, 8, 16, 0⟩,
  ⟨.sqr2, 4, 13, 1⟩,
  ⟨.add, 5, 4, 1⟩,
  ⟨.mulw, 0, 13, 5⟩,
  ⟨.add, 1, 2, 3⟩,
  ⟨.muln, 13, 18, 1⟩,
  ⟨.add, 5, 6, 7⟩,
  ⟨.wmul, 8, 16, 5⟩,
  ⟨.sqr2, 2, 15, 13⟩,
  ⟨.add, 3, 2, 13⟩,
  ⟨.mulw, 18, 15, 3⟩,
  ⟨.sub, 1, 4, 19⟩,
  ⟨.sub, 6, 2, 19⟩,
  ⟨.sub, 7, 0, 17⟩,
  ⟨.sub, 16, 18, 17⟩,
  ⟨.mul, 5, 1, 6⟩,
  ⟨.add, 13, 1, 1⟩,
  ⟨.add, 15, 6, 6⟩,
  ⟨.mul, 3, 7, 15⟩,
  ⟨.mul, 1, 16, 13⟩,
  ⟨.sqr, 6, 5, 0⟩,
  ⟨.mul, 7, 6, 5⟩,
  ⟨.add, 15, 5, 5⟩,
  ⟨.mul, 16, 14, 15⟩,
  ⟨.add, 13, 19, 4⟩,
  ⟨.add, 13, 13, 13⟩,
  ⟨.muln, 5, 6, 13⟩,
  ⟨.add, 14, 17, 0⟩,
  ⟨.add, 14, 14, 14⟩,
  ⟨.add, 14, 14, 14⟩,
  ⟨.wmul, 8, 7, 14⟩,
  ⟨.sqr2, 15, 3, 5⟩,
  ⟨.add, 4, 15, 5⟩,
  ⟨.mulw, 13, 3, 4⟩,
  ⟨.add, 0, 19, 2⟩,
  ⟨.add, 0, 0, 0⟩,
  ⟨.muln, 14, 6, 0⟩,
  ⟨.add, 5, 17, 18⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.wmul, 8, 7, 5⟩,
  ⟨.sqr2, 3, 1, 14⟩,
  ⟨.add, 4, 3, 14⟩,
  ⟨.mulw, 19, 1, 4⟩,
  ⟨.sub, 2, 3, 15⟩,
  ⟨.sub, 6, 19, 13⟩,
  ⟨.add, 0, 6, 6⟩,
  ⟨.sqr, 17, 2, 0⟩,
  ⟨.mul, 18, 17, 2⟩,
  ⟨.add, 7, 2, 2⟩,
  ⟨.mul, 12, 16, 7⟩,
  ⟨.add, 5, 15, 3⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.muln, 14, 17, 5⟩,
  ⟨.add, 1, 13, 19⟩,
  ⟨.add, 1, 1, 1⟩,
  ⟨.add, 1, 1, 1⟩,
  ⟨.wmul, 8, 18, 1⟩,
  ⟨.sqr2, 10, 0, 14⟩,
  ⟨.add, 4, 10, 14⟩,
  ⟨.mulw, 11, 0, 4⟩]

/-- The last steps: `Z = W³`, `X = X W` and `Y = Y · 1` (a product, so that it is below `p`), `1` in slot 14. -/
def finalSteps : List Step := [⟨.sqr, 13, 12, 0⟩, ⟨.mul, 2, 13, 12⟩, ⟨.mul, 0, 10, 12⟩, ⟨.mul, 1, 11, 14⟩]

/-! ## The code -/

/-- Words of the area: the digits', the table indices', and the entries looked up for six columns. -/
def DW : Nat := 960
def TGT : Nat := 1360
def BUF : Nat := 1424

/-- `c₀ = (2^384 - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ 384 - 1 - Spec.P384.curve.n) / 2

/-- `B = k + c₀` for `k` in slot 10, and the digits' words, by columns from the top: comb `c`'s digit of column `j` at
`DW + 32 j + 8 c`, its entry's number in bits 0 to 6 and its sign in bit 7. -/
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14 6 480 c0 4 8 12 DW
    [0, 1, 2, 3]

/-- The column `j`, in lane 0 of `v30`. -/
def setJ (j : Nat) : List Instr := [.movz .x .x1 (BitVec.ofNat 16 j) 0, .vop (.ins .d2 .v30 0 .x1)]

/-- `x2 = j` and `x4 = x0 + 32 j`, for the column `j` in lane 0 of `v30`. -/
def colPtr : List Instr := [.umov .x .x2 .v30 0, .lsl .x .x4 .x2 5, .add .x .x4 .x4 .x0]

/-- The entries' numbers of columns `j + off` to `j + off + 5`, for each comb a vector at `TGT + 16 c` whose byte `i < 6`
is column `j + off + i`'s, its other bytes `0`. -/
def idxs (off : Nat) : List Instr :=
  colPtr ++ (List.range 4).flatMap fun c =>
    [.movz .x .x1 0 0] ++ (List.range 6).flatMap (fun i =>
      [.ldr .x .x2 .x4 (DW + 32 * (off + i) + 8 * c), .andImm .x2 .x2 1 0 6, .lsl .x .x2 .x2 (8 * i),
       .logic .orr .x .x1 .x1 .x2]) ++
    [.str .x .x1 .x0 (TGT + 16 * c), .movz .x .x2 0 0, .str .x .x2 .x0 (TGT + 16 * c + 8)]

/-- The registers that receive two planes' bytes, zipped. -/
def Q8 (t : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7].getD t .v0

/-- Two planes of `128` bytes from `[x9, #q]`, looked up by the indices in `v20` (and `v21 = v20 - 64`), into `r`. -/
def plane (r : VReg) (q : Nat) : List Instr :=
  [.ldpq .v16 .v17 .x9 q, .ldpq .v18 .v19 .x9 (q + 32), .ldpq .v23 .v24 .x9 (q + 64), .ldpq .v25 .v26 .x9 (q + 96),
   .vop (.tblN false 4 r .v16 .v20), .vop (.tblN true 4 r .v23 .v21)]

/-- Sixteen planes from `x9` (which moves on by `2048`): bytes `16 g` to `16 g + 15` of six entries, entry `i` stored at
`[x6, #384 i]`. -/
def grp : List Instr :=
  ((List.range 8).flatMap fun t =>
    let q := 256 * (t % 4)
    plane .v28 q ++ plane .v31 (q + 128) ++ [.vop (.perm .zip1 .b16 (Q8 t) .v28 .v31)] ++
      (if t % 4 = 3 then [.addImm .x .x9 .x9 1024] else [])) ++
  [.vop (.perm .zip1 .h8 .v16 .v0 .v1), .vop (.perm .zip1 .h8 .v17 .v2 .v3), .vop (.perm .zip1 .h8 .v18 .v4 .v5),
   .vop (.perm .zip1 .h8 .v19 .v6 .v7), .vop (.perm .zip2 .h8 .v23 .v0 .v1), .vop (.perm .zip2 .h8 .v24 .v2 .v3),
   .vop (.perm .zip2 .h8 .v25 .v4 .v5), .vop (.perm .zip2 .h8 .v26 .v6 .v7),
   .vop (.perm .zip1 .s4 .v0 .v16 .v17), .vop (.perm .zip2 .s4 .v1 .v16 .v17), .vop (.perm .zip1 .s4 .v2 .v18 .v19),
   .vop (.perm .zip2 .s4 .v3 .v18 .v19), .vop (.perm .zip1 .s4 .v4 .v23 .v24), .vop (.perm .zip1 .s4 .v5 .v25 .v26),
   .vop (.perm .zip1 .d2 .v16 .v0 .v2), .vop (.perm .zip2 .d2 .v17 .v0 .v2), .vop (.perm .zip1 .d2 .v18 .v1 .v3),
   .vop (.perm .zip2 .d2 .v19 .v1 .v3), .vop (.perm .zip1 .d2 .v23 .v4 .v5), .vop (.perm .zip2 .d2 .v24 .v4 .v5),
   .strq .v16 .x6 0, .strq .v17 .x6 384, .strq .v18 .x6 768, .strq .v19 .x6 1152, .strq .v23 .x6 1536,
   .strq .v24 .x6 1920]

/-- The entries of six columns, from the indices at `TGT`: comb `c`'s of column `j + i` at `BUF + 384 i + 96 c`, the
halves of its coordinates `x` then `y`. -/
def look : Prog isa :=
  .call "vg_p384_tree_look" <|
  .seq (.block [.adrSym .x9 "VG_P384_TREE", .addImm .x .x6 .x0 BUF, .addImm .x .x8 .x0 TGT, .movz .x .x7 4 0]) <|
  .loop (.seq (.block [.ldrq .v20 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21),
      .movz .x .x5 6 0]) <|
    .seq (.loop (.block (grp ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5))
      (.block [.subImm .x .x7 .x7 1]))
    (.nonzero .x .x7)

/-- Column `j`'s entries (`j mod 6` in the six looked up) into slots 0 to 7: `x` of comb `c` in slot `c`, and `y` in slot
`4 + c`, negated for a negative digit (or, with `flip`, a positive one). -/
def moveSigned (flip : Bool) : List Instr :=
  colPtr ++ [.movz .x .x3 43 0, .mul .x .x3 .x2 .x3, .lsr .x .x3 .x3 8, .movz .x .x5 6 0, .mul .x .x3 .x3 .x5,
    .sub .x .x2 .x2 .x3, .lsl .x .x3 .x2 8, .lsl .x .x2 .x2 7, .add .x .x3 .x3 .x2, .add .x .x3 .x3 .x0,
    .addImm .x .x3 .x3 BUF] ++
  (List.range 4).flatMap fun c =>
    ld2 .x3 tl (96 * c) ++ sto tl c ++
    [.ldr .x .x5 .x4 (DW + 8 * c), .lsr .x .x5 .x5 7] ++ (if flip then [.movz .x .x6 1 0, .sub .x .x5 .x6 .x5] else []) ++
    ld2 .x3 tl (96 * c + 48) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x5 tl d6 ++
    sto tl (4 + c)

/-- A step whose operation is an addition or a subtraction inline, its operands' and result's addresses from `x0`;
any other a call. -/
def stepIn (s : Step) : List Instr :=
  [.addImm .x PA .x0 (48 * s.a), .addImm .x PB .x0 (48 * s.b)] ++
    (s.k.body ++ if s.k.wide then st2 .x0 (tl ++ th) WIDE else .addImm .x PA .x0 (48 * s.o) :: st2 PA tl 0)

def isLin (s : Step) : Bool := s.k == .add || s.k == .sub

def stepM (s : Step) : Prog isa := if isLin s then .block (stepIn s) else step s

def stepsM : List Step → Prog isa
  | [] => .block []
  | s :: ss => .seq (stepM s) (stepsM ss)

/-- A column's steps, a function: `x30` kept in lane 0 of `v29`. -/
def colFn (name : String) (ss : List Step) : Prog isa :=
  .call name (.seq (.block [.vop (.ins .d2 .v29 0 .x30)]) (.seq (stepsM ss) (.block [.umov .x .x30 .v29 0])))

def first : Prog isa := colFn "vg_p384_tree_first" firstSteps
def col : Prog isa := colFn "vg_p384_tree_col" colSteps

/-- The next column, and in `x16` how many are left. -/
def next : List Instr :=
  [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2]

/-- `1` in slot 14. -/
def one : List Instr :=
  [.movz .x .x1 1 0, .movz .x .x2 0 0, at_ PA 14, .stp .x1 .x2 PA 0, .stp .x2 .x2 PA 16, .stp .x2 .x2 PA 32]

/-- `k G` for the scalar `k` in slot 10: projective coordinates in slots 0 to 2. -/
def mult : Prog isa :=
  .seq digits <|
  .seq (.block (setJ 0 ++ idxs 0)) <|
  .seq look <|
  .seq (.block (moveSigned false)) <|
  .seq first <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block (moveSigned true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.block []) (.seq (.block (idxs 1)) look)) <|
      .seq col (.block next))
    (.nonzero .x .x16)) <|
  .seq (.block one) (steps finalSteps)

end VG.Impl.P384.AArch64.Tree
