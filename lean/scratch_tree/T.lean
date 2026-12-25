import VerifiedGarbage.Impl.P384.AArch64.Comb
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.Rust
open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th adds subs)

namespace TreeProto
def firstSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 15, 14⟩,
  ⟨.mul, 19, 16, 13⟩,
  ⟨.sqr, 20, 17, 0⟩,
  ⟨.mul, 21, 20, 17⟩,
  ⟨.add, 15, 0, 1⟩,
  ⟨.muln, 14, 20, 15⟩,
  ⟨.add, 16, 4, 5⟩,
  ⟨.wmul, 0, 21, 16⟩,
  ⟨.sqr2, 13, 18, 14⟩,
  ⟨.add, 0, 13, 14⟩,
  ⟨.mulw, 1, 18, 0⟩,
  ⟨.add, 15, 2, 3⟩,
  ⟨.muln, 4, 20, 15⟩,
  ⟨.add, 5, 6, 7⟩,
  ⟨.wmul, 0, 21, 5⟩,
  ⟨.sqr2, 16, 19, 4⟩,
  ⟨.add, 14, 16, 4⟩,
  ⟨.mulw, 18, 19, 14⟩,
  ⟨.sub, 0, 16, 13⟩,
  ⟨.sub, 2, 18, 1⟩,
  ⟨.add, 3, 2, 2⟩,
  ⟨.sqr, 20, 0, 0⟩,
  ⟨.mul, 15, 20, 0⟩,
  ⟨.add, 6, 0, 0⟩,
  ⟨.mul, 12, 17, 6⟩,
  ⟨.add, 7, 13, 16⟩,
  ⟨.add, 7, 7, 7⟩,
  ⟨.muln, 21, 20, 7⟩,
  ⟨.add, 5, 1, 18⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.wmul, 0, 15, 5⟩,
  ⟨.sqr2, 10, 3, 21⟩,
  ⟨.add, 4, 10, 21⟩,
  ⟨.mulw, 11, 3, 4⟩]

def colSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 12, 14⟩,
  ⟨.mul, 19, 12, 13⟩,
  ⟨.mul, 20, 18, 13⟩,
  ⟨.mul, 21, 15, 18⟩,
  ⟨.mul, 14, 16, 19⟩,
  ⟨.sqr, 13, 20, 0⟩,
  ⟨.mul, 15, 13, 20⟩,
  ⟨.sqr, 18, 17, 0⟩,
  ⟨.mul, 16, 18, 17⟩,
  ⟨.mul, 19, 10, 18⟩,
  ⟨.mul, 17, 11, 16⟩,
  ⟨.add, 18, 0, 1⟩,
  ⟨.muln, 16, 13, 18⟩,
  ⟨.add, 0, 4, 5⟩,
  ⟨.wmul, 0, 15, 0⟩,
  ⟨.sqr2, 1, 21, 16⟩,
  ⟨.add, 18, 1, 16⟩,
  ⟨.mulw, 4, 21, 18⟩,
  ⟨.add, 5, 2, 3⟩,
  ⟨.muln, 0, 13, 5⟩,
  ⟨.add, 16, 6, 7⟩,
  ⟨.wmul, 0, 15, 16⟩,
  ⟨.sqr2, 21, 14, 0⟩,
  ⟨.add, 18, 21, 0⟩,
  ⟨.mulw, 2, 14, 18⟩,
  ⟨.sub, 3, 1, 19⟩,
  ⟨.sub, 13, 21, 19⟩,
  ⟨.sub, 5, 4, 17⟩,
  ⟨.sub, 6, 2, 17⟩,
  ⟨.mul, 7, 3, 13⟩,
  ⟨.add, 15, 3, 3⟩,
  ⟨.add, 16, 13, 13⟩,
  ⟨.mul, 0, 5, 16⟩,
  ⟨.mul, 14, 6, 15⟩,
  ⟨.sqr, 18, 7, 0⟩,
  ⟨.mul, 3, 18, 7⟩,
  ⟨.add, 13, 7, 7⟩,
  ⟨.mul, 5, 20, 13⟩,
  ⟨.add, 16, 19, 1⟩,
  ⟨.add, 16, 16, 16⟩,
  ⟨.muln, 6, 18, 16⟩,
  ⟨.add, 15, 17, 4⟩,
  ⟨.add, 15, 15, 15⟩,
  ⟨.add, 15, 15, 15⟩,
  ⟨.wmul, 0, 3, 15⟩,
  ⟨.sqr2, 7, 0, 6⟩,
  ⟨.add, 20, 7, 6⟩,
  ⟨.mulw, 13, 0, 20⟩,
  ⟨.add, 1, 19, 21⟩,
  ⟨.add, 1, 1, 1⟩,
  ⟨.muln, 16, 18, 1⟩,
  ⟨.add, 4, 17, 2⟩,
  ⟨.add, 4, 4, 4⟩,
  ⟨.add, 4, 4, 4⟩,
  ⟨.wmul, 0, 3, 4⟩,
  ⟨.sqr2, 15, 14, 16⟩,
  ⟨.add, 6, 15, 16⟩,
  ⟨.mulw, 0, 14, 6⟩,
  ⟨.sub, 20, 15, 7⟩,
  ⟨.sub, 19, 0, 13⟩,
  ⟨.add, 21, 19, 19⟩,
  ⟨.sqr, 18, 20, 0⟩,
  ⟨.mul, 1, 18, 20⟩,
  ⟨.add, 17, 20, 20⟩,
  ⟨.mul, 12, 5, 17⟩,
  ⟨.add, 2, 7, 15⟩,
  ⟨.add, 2, 2, 2⟩,
  ⟨.muln, 3, 18, 2⟩,
  ⟨.add, 4, 13, 0⟩,
  ⟨.add, 4, 4, 4⟩,
  ⟨.add, 4, 4, 4⟩,
  ⟨.wmul, 0, 1, 4⟩,
  ⟨.sqr2, 10, 21, 3⟩,
  ⟨.add, 16, 10, 3⟩,
  ⟨.mulw, 11, 21, 16⟩]

def finalSteps : List Step := [
  ⟨.sqr, 13, 12, 0⟩,
  ⟨.mul, 2, 13, 12⟩,
  ⟨.mul, 0, 10, 12⟩]

def firstSteps7 : List Step := [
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
  ⟨.wmul, 0, 14, 0⟩,
  ⟨.sqr2, 1, 18, 13⟩,
  ⟨.add, 16, 1, 13⟩,
  ⟨.mulw, 4, 18, 16⟩,
  ⟨.add, 5, 2, 3⟩,
  ⟨.muln, 0, 15, 5⟩,
  ⟨.add, 13, 6, 7⟩,
  ⟨.wmul, 0, 14, 13⟩,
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
  ⟨.wmul, 0, 7, 19⟩,
  ⟨.sqr2, 10, 5, 0⟩,
  ⟨.add, 16, 10, 0⟩,
  ⟨.mulw, 11, 5, 16⟩]

def colSteps7 : List Step := [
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
  ⟨.wmul, 0, 16, 0⟩,
  ⟨.sqr2, 4, 13, 1⟩,
  ⟨.add, 5, 4, 1⟩,
  ⟨.mulw, 0, 13, 5⟩,
  ⟨.add, 1, 2, 3⟩,
  ⟨.muln, 13, 18, 1⟩,
  ⟨.add, 5, 6, 7⟩,
  ⟨.wmul, 0, 16, 5⟩,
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
  ⟨.wmul, 0, 7, 14⟩,
  ⟨.sqr2, 15, 3, 5⟩,
  ⟨.add, 4, 15, 5⟩,
  ⟨.mulw, 13, 3, 4⟩,
  ⟨.add, 0, 19, 2⟩,
  ⟨.add, 0, 0, 0⟩,
  ⟨.muln, 14, 6, 0⟩,
  ⟨.add, 5, 17, 18⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.wmul, 0, 7, 5⟩,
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
  ⟨.wmul, 0, 18, 1⟩,
  ⟨.sqr2, 10, 0, 14⟩,
  ⟨.add, 4, 10, 14⟩,
  ⟨.mulw, 11, 0, 4⟩]

def slotAt3 (n : Nat) : Reg × Nat :=
  if n < 10 then (.x0, 48 * n) else if n < 20 then (.x27, 48 * (n - 10)) else (.x26, 48 * (n - 20))
def stepAt3 (s : Step) : List Instr :=
  s.k.bodyAt (slotAt3 s.a).1 (slotAt3 s.a).2 (slotAt3 s.b).1 (slotAt3 s.b).2 ++
    if s.k.wide then st2 .x0 (tl ++ th) WIDE else st2 (slotAt3 s.o).1 tl (slotAt3 s.o).2
def TGT : Nat := 1440
def DWv : Nat := 1536
def Ex : List Nat := [0, 1, 2, 3]
def Ey : List Nat := [4, 5, 6, 7]
def Nx : List Nat := [22, 23, 24, 25]
def Ny : List Nat := [26, 27, 28, 29]
def scanOne (k : Nat) : List Instr :=
  let nx := Nx.getD k 0
  let ny := Ny.getD k 0
  [.ldrq .v24 .x0 (TGT + 16 * k), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))) ++
  ((List.range 12).flatMap fun _ => Comb.sel .x30 10 ++ [.addImm .x .x30 .x30 960]) ++ Comb.sel .x30 8 ++
  [.addImm .x .x30 .x30 768] ++
  (List.range 3).map (fun i => .strq (Q i) (slotAt3 nx).1 ((slotAt3 nx).2 + 16 * i)) ++
  (List.range 3).map (fun i => .strq (Q (i + 3)) (slotAt3 ny).1 ((slotAt3 ny).2 + 16 * i))
def scanAll : List Instr := (List.range 4).flatMap scanOne
def entry : List Instr :=
  [.vop (.ins .d2 .v29 0 .x30), .addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .movz .x .x1 1 0,
   .vop (.dup .d2 .v20 .x1), .adrSym .x30 "VG_P384_TREE"]
def leave : List Instr := [.umov .x .x30 .v29 0]
def scanLoopOne (k : Nat) : Prog isa :=
  let nx := Nx.getD k 0
  let ny := Ny.getD k 0
  .seq (.block ([.ldrq .v24 .x0 (TGT + 16 * k), .vop (.movi0 .v19), .movz .x .x5 12 0] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))))) <|
  .seq (.loop (.block (Comb.sel .x30 10 ++ [.addImm .x .x30 .x30 960, .subImm .x .x5 .x5 1])) (.nonzero .x .x5)) <|
  .block (Comb.sel .x30 8 ++ [.addImm .x .x30 .x30 768] ++
    (List.range 3).map (fun i => .strq (Q i) (slotAt3 nx).1 ((slotAt3 nx).2 + 16 * i)) ++
    (List.range 3).map (fun i => .strq (Q (i + 3)) (slotAt3 ny).1 ((slotAt3 ny).2 + 16 * i)))
def scanBody : Prog isa := .seq (.block entry) <| .seq (scanLoopOne 0) <| .seq (scanLoopOne 1) <| .seq (scanLoopOne 2) <| .seq (scanLoopOne 3) (.block leave)
def colBody (ss : List Step) (ns : Bool := false) : Prog isa := .block (entry ++ Impl.Weave.weave (ss.flatMap stepAt3) (if ns then [] else scanAll) ++ leave)
/-- x4 = x0 + 32 j for the column j in lane 0 of v30. -/
def colPtr : List Instr := [.umov .x .x2 .v30 0, .lsl .x .x4 .x2 5, .add .x .x4 .x4 .x0]
def targets (off : Nat) : List Instr :=
  colPtr ++ (List.range 4).flatMap fun k =>
    [.ldr .x .x1 .x4 (DWv + 32 * off + 8 * k), .andImm .x1 .x1 1 0 6, .str .x .x1 .x0 (TGT + 16 * k), .str .x .x1 .x0 (TGT + 16 * k + 8)]
def ldS (n : Nat) : List Instr := ld2 (slotAt3 n).1 tl (slotAt3 n).2
def stS (n : Nat) : List Instr := st2 (slotAt3 n).1 tl (slotAt3 n).2
/-- The scanned entries to the column's, y negated for a negative digit (or a positive one, with `flip`). -/
def moveSigned (flip : Bool) : List Instr :=
  colPtr ++ (List.range 4).flatMap fun k =>
    ldS (Nx.getD k 0) ++ stS (Ex.getD k 0) ++
    [.ldr .x .x3 .x4 (DWv + 8 * k), .lsr .x .x3 .x3 7] ++ (if flip then [.eorImm .x3 .x3 1 0 0] else []) ++
    ldS (Ny.getD k 0) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x3 tl d6 ++ stS (Ey.getD k 0)
def c0 : Nat := (2 ^ 384 - 1 - Spec.P384.curve.n) / 2
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14 6 480 c0 4 8 12 DWv [0, 1, 2, 3]
def setJ (j : Nat) : List Instr := [.movz .x .x1 (BitVec.ofNat 16 j) 0, .vop (.ins .d2 .v30 0 .x1)]
def mult (ns : Bool := false) : Prog isa :=
  let sfx := if ns then "_ns" else ""
  .seq digits <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ setJ 0 ++ targets 0)) <|
  .seq (.call "vg_p384_tree_scan" scanBody) <|
  .seq (.block (moveSigned false ++ targets 1)) <|
  .seq (.call ("vg_p384_tree_first" ++ sfx) (colBody firstSteps ns)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block (moveSigned true ++ targets 1)) <| .seq (.call ("vg_p384_tree_col" ++ sfx) (colBody colSteps ns)) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block (finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1)

/-! ## Version 2: TBL lookups of a whole table for four columns -/
def BUF : Nat := 1936
def lookComb : Prog isa :=
  .seq (.block [.ldrq .v24 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v26 64), .vop (.sub .b16 .v25 .v24 .v26), .movz .x .x5 6 0]) <|
  .loop (.block (
    ((List.range 8).flatMap fun t =>
      let o := 256 * (t % 4)
      let pl (r : VReg) (o : Nat) : List Instr :=
        [.ldpq .v16 .v17 .x30 o, .ldpq .v18 .v19 .x30 (o + 32), .ldpq .v20 .v21 .x30 (o + 64), .ldpq .v22 .v23 .x30 (o + 96),
         .vop (.tblN false 4 r .v16 .v24), .vop (.tblN true 4 r .v20 .v25)]
      pl .v26 o ++ pl .v27 (o + 128) ++ [.vop (.perm .zip1 .b16 (Q8 t) .v26 .v27)] ++
        (if t % 4 = 3 then [.addImm .x .x30 .x30 1024] else [])) ++
    [.vop (.perm .zip1 .h8 .v26 .v0 .v1), .vop (.perm .zip1 .h8 .v27 .v2 .v3), .vop (.perm .zip1 .h8 .v28 .v4 .v5), .vop (.perm .zip1 .h8 .v31 .v6 .v7),
     .vop (.perm .zip1 .s4 .v0 .v26 .v27), .vop (.perm .zip2 .s4 .v1 .v26 .v27), .vop (.perm .zip1 .s4 .v2 .v28 .v31), .vop (.perm .zip2 .s4 .v3 .v28 .v31),
     .vop (.perm .zip1 .d2 .v4 .v0 .v2), .vop (.perm .zip2 .d2 .v5 .v0 .v2), .vop (.perm .zip1 .d2 .v6 .v1 .v3), .vop (.perm .zip2 .d2 .v7 .v1 .v3),
     .strq .v4 .x6 0, .strq .v5 .x6 384, .strq .v6 .x6 768, .strq .v7 .x6 1152, .addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1]))
    (.nonzero .x .x5)
where Q8 (t : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7].getD t .v0
/-- The index vectors of the four combs, for columns j..j+3 (j in lane 0 of v30), at TGT. -/
def idxs : List Instr :=
  colPtr ++ (List.range 4).flatMap fun c =>
    [.movz .x .x1 0 0] ++ (List.range 4).flatMap (fun jj =>
      [.ldr .x .x2 .x4 (DWv + 32 * jj + 8 * c), .andImm .x2 .x2 1 0 6, .logicShift .orr .lsl .x .x1 .x1 .x2 (8 * jj)]) ++
    [.str .x .x1 .x0 (TGT + 16 * c), .movz .x .x2 0 0, .str .x .x2 .x0 (TGT + 16 * c + 8)]
def lookBody : Prog isa :=
  .seq (.block ([.vop (.ins .d2 .v29 0 .x30), .adrSym .x30 "VG_P384_TREE_T"] ++ idxs ++
    [.addImm .x .x8 .x0 TGT, .addImm .x .x6 .x0 BUF, .movz .x .x7 4 0])) <|
  .seq (.loop (.seq lookComb (.block [.subImm .x .x7 .x7 1])) (.nonzero .x .x7)) <|
  .block [.umov .x .x30 .v29 0]
/-- The entries of column j (lane 0 of v30) from the buffer to the column's slots, y negated for a negative digit (or a
positive one, with `flip`). -/
def moveSigned2 (flip : Bool) : List Instr :=
  colPtr ++ [.andImm .x2 .x2 1 0 1, .lsl .x .x3 .x2 8, .lsl .x .x2 .x2 7, .add .x .x3 .x3 .x2, .add .x .x3 .x3 .x0,
    .addImm .x .x3 .x3 BUF] ++
  (List.range 4).flatMap fun c =>
    ld2 .x3 tl (96 * c) ++ stS (Ex.getD c 0) ++
    [.ldr .x .x5 .x4 (DWv + 8 * c), .lsr .x .x5 .x5 7] ++ (if flip then [.eorImm .x5 .x5 1 0 0] else []) ++
    ld2 .x3 tl (96 * c + 48) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x5 tl d6 ++ stS (Ey.getD c 0)
def colB (ss : List Step) : Prog isa := .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ ss.flatMap stepAt3)
def colC (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <| .seq (VG.Impl.P384.AArch64.steps ss) (.block [.umov .x .x30 .v29 0])
def look : Prog isa := .call "vg_p384_tree_look" lookBody
def mult2 : Prog isa :=
  .seq digits <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ setJ 0)) <|
  .seq look <|
  .seq (.block (moveSigned2 false)) <|
  .seq (.call "vg_p384_tree_first2" (colB firstSteps)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block [.umov .x .x2 .v30 0, .andImm .x16 .x2 1 0 1]) <|
      .seq (.ite (.nonzero .x .x16) (.block []) look) <|
      .seq (.block (moveSigned2 true)) <| .seq (.call "vg_p384_tree_col2" (colB colSteps)) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block (finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1)


/-! ## Version 3: columns by calls, the next batch's lookups between them -/
/-- One group of 16 planes (x19 at its first), outputs at x0 + o (columns 384 apart), I in v20, I' in v21. -/
def grp3 (o : Nat) : List Instr :=
  ((List.range 8).flatMap fun t =>
    let q := 256 * (t % 4)
    let pl (r : VReg) (q : Nat) : List Instr :=
      [.ldpq .v16 .v17 .x19 q, .ldpq .v18 .v19 .x19 (q + 32), .ldpq .v24 .v25 .x19 (q + 64), .ldpq .v26 .v27 .x19 (q + 96),
       .vop (.tblN false 4 r .v16 .v20), .vop (.tblN true 4 r .v24 .v21)]
    pl .v28 q ++ pl .v31 (q + 128) ++ [.vop (.perm .zip1 .b16 (lookComb.Q8 t) .v28 .v31)] ++
      (if t % 4 = 3 then [.addImm .x .x19 .x19 1024] else [])) ++
  [.vop (.perm .zip1 .h8 .v16 .v0 .v1), .vop (.perm .zip1 .h8 .v17 .v2 .v3), .vop (.perm .zip1 .h8 .v18 .v4 .v5), .vop (.perm .zip1 .h8 .v19 .v6 .v7),
   .vop (.perm .zip1 .s4 .v0 .v16 .v17), .vop (.perm .zip2 .s4 .v1 .v16 .v17), .vop (.perm .zip1 .s4 .v2 .v18 .v19), .vop (.perm .zip2 .s4 .v3 .v18 .v19),
   .vop (.perm .zip1 .d2 .v4 .v0 .v2), .vop (.perm .zip2 .d2 .v5 .v0 .v2), .vop (.perm .zip1 .d2 .v6 .v1 .v3), .vop (.perm .zip2 .d2 .v7 .v1 .v3),
   .strq .v4 .x0 o, .strq .v5 .x0 (o + 384), .strq .v6 .x0 (o + 768), .strq .v7 .x0 (o + 1152)]
/-- The whole pass, unrolled: comb c's index vectors from TGT, its planes from x19. -/
def pass3 : List Instr :=
  (List.range 4).flatMap fun c =>
    [.ldrq .v20 .x0 (TGT + 16 * c), .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21)] ++
    (List.range 6).flatMap fun g => grp3 (BUF + 96 * c + 16 * g)
/-- Index vectors for the batch from column j + off. -/
def idxsAt (off : Nat) : List Instr :=
  colPtr ++ (List.range 4).flatMap fun c =>
    [.movz .x .x1 0 0] ++ (List.range 4).flatMap (fun jj =>
      [.ldr .x .x2 .x4 (DWv + 32 * (off + jj) + 8 * c), .andImm .x2 .x2 1 0 6, .logicShift .orr .lsl .x .x1 .x1 .x2 (8 * jj)]) ++
    [.str .x .x1 .x0 (TGT + 16 * c), .movz .x .x2 0 0, .str .x .x2 .x0 (TGT + 16 * c + 8)]
/-- Split a list into `n` nearly equal chunks. -/
def chunks {α} (xs : List α) (n : Nat) : List (List α) :=
  (List.range n).map fun i => (xs.drop (i * xs.length / n)).take ((i + 1) * xs.length / n - i * xs.length / n)
def stepsW : List Step → List (List Instr) → Prog isa
  | [], _ => .block []
  | s :: ss, c :: cs => .seq (.block c) (.seq (VG.Impl.P384.AArch64.step s) (stepsW ss cs))
  | s :: ss, [] => .seq (VG.Impl.P384.AArch64.step s) (stepsW ss [])
def colLook (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE_T"]) <|
  .seq (stepsW ss (chunks pass3 ss.length)) (.block [.umov .x .x30 .v29 0])
def mult3 : Prog isa :=
  .seq digits <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look <|
  .seq (.block (moveSigned2 false)) <|
  .seq (.call "vg_p384_tree_first3" (colC firstSteps)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned2 true ++ [.umov .x .x2 .v30 0, .andImm .x16 .x2 1 0 1, .subImm .x .x16 .x16 3, .subImm .x .x2 .x2 11])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col3" (colC colSteps))
              (.ite (.zero .x .x2) (.call "vg_p384_tree_col3" (colC colSteps)) (.seq (.block (idxsAt 1)) (.call "vg_p384_tree_col3l" (colLook colSteps))))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])


/-! ## Versions 4 and 5: columns by calls, the next column's scans between the calls (x19 the table pointer) -/
def scStart (k : Nat) : List Instr :=
  [.ldrq .v24 .x0 (TGT + 16 * k), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i)))
def scStore (k : Nat) : List Instr :=
  (List.range 3).map (fun i => .strq (Q i) .x0 (48 * Nx.getD k 0 + 16 * i)) ++
  (List.range 3).map (fun i => .strq (Q (i + 3)) .x0 (48 * Ny.getD k 0 + 16 * i))
/-- Chunk c of 64 (8 entries each), with the table events around it. -/
def scChunk (call : Bool) (c : Nat) : Prog isa :=
  let pre : List Instr := if c % 16 = 0 then scStart (c / 16) else []
  let post : List Instr := if c % 16 = 15 then scStore (c / 16) else []
  let body : Prog isa := if call then .call "vg_p384_tree_sc8" (.block (Comb.sel .x19 8 ++ [.addImm .x .x19 .x19 768]))
    else .block (Comb.sel .x19 8 ++ [.addImm .x .x19 .x19 768])
  .seq (.block pre) (.seq body (.block post))
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [p] => p
  | p :: ps => .seq p (seqs ps)
/-- Steps with the 64 chunks spread among them. -/
def colScan (call : Bool) (ss : List Step) : Prog isa :=
  let n := ss.length
  let ps := (List.range n).map fun i =>
    let lo := i * 64 / n
    let hi := (i + 1) * 64 / n
    .seq (seqs ((List.range (hi - lo)).map fun t => scChunk call (lo + t))) (VG.Impl.P384.AArch64.step (ss.getD i ⟨.add, 0, 0, 0⟩))
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE", .movz .x .x1 1 0, .vop (.dup .d2 .v20 .x1)]) <|
  .seq (seqs ps) (.block [.umov .x .x30 .v29 0])
def mult45 (call : Bool) : Prog isa :=
  let sfx := if call then "5" else "4"
  .seq digits <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0 ++ targets 0)) <|
  .seq (.call "vg_p384_tree_scan" scanBody) <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned false ++ targets 1)) <|
  .seq (.call ("vg_p384_tree_first" ++ sfx) (colScan call firstSteps)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned true ++ targets 1)) <|
      .seq (.call ("vg_p384_tree_col" ++ sfx) (colScan call colSteps)) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])


/-! ## TBL forms with smaller tables -/
def Q8' (t : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7].getD t .v0
def transp : List Instr :=
  [.vop (.perm .zip1 .h8 .v26 .v0 .v1), .vop (.perm .zip1 .h8 .v27 .v2 .v3), .vop (.perm .zip1 .h8 .v28 .v4 .v5), .vop (.perm .zip1 .h8 .v31 .v6 .v7),
   .vop (.perm .zip1 .s4 .v0 .v26 .v27), .vop (.perm .zip2 .s4 .v1 .v26 .v27), .vop (.perm .zip1 .s4 .v2 .v28 .v31), .vop (.perm .zip2 .s4 .v3 .v28 .v31),
   .vop (.perm .zip1 .d2 .v4 .v0 .v2), .vop (.perm .zip2 .d2 .v5 .v0 .v2), .vop (.perm .zip1 .d2 .v6 .v1 .v3), .vop (.perm .zip2 .d2 .v7 .v1 .v3),
   .strq .v4 .x6 0, .strq .v5 .x6 384, .strq .v6 .x6 768, .strq .v7 .x6 1152, .addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1]
/-- Two-register tables: idx, idx-32, idx-64, idx-96 in v20..v23. -/
def lookComb2 : Prog isa :=
  .seq (.block [.ldrq .v20 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v26 32), .vop (.sub .b16 .v21 .v20 .v26), .vop (.sub .b16 .v22 .v21 .v26),
      .vop (.sub .b16 .v23 .v22 .v26), .movz .x .x5 6 0]) <|
  .loop (.block (
    ((List.range 8).flatMap fun t =>
      let o := 256 * (t % 4)
      let pl (r : VReg) (o : Nat) : List Instr :=
        [.ldpq .v16 .v17 .x30 o, .ldpq .v18 .v19 .x30 (o + 32), .ldpq .v24 .v25 .x30 (o + 64), .ldpq .v26 .v27 .x30 (o + 96),
         .vop (.tblN false 2 r .v16 .v20), .vop (.tblN true 2 r .v18 .v21), .vop (.tblN true 2 r .v24 .v22), .vop (.tblN true 2 r .v26 .v23)]
      pl .v28 o ++ pl .v31 (o + 128) ++ [.vop (.perm .zip1 .b16 (Q8' t) .v28 .v31)] ++
        (if t % 4 = 3 then [.addImm .x .x30 .x30 1024] else [])) ++ transp))
    (.nonzero .x .x5)
def V16 : List VReg := [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]
/-- One-register tables: idx - 16 r in v16..v23, table registers v24, v25 in turn. -/
def lookComb1 : Prog isa :=
  .seq (.block ([.ldrq .v16 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v26 16)] ++
      (List.range 7).map (fun r => .vop (.sub .b16 (V16.getD (r+1) .v16) (V16.getD r .v16) .v26)) ++ [.movz .x .x5 6 0])) <|
  .loop (.block (
    ((List.range 8).flatMap fun t =>
      let o := 256 * (t % 4)
      let pl (r : VReg) (o : Nat) : List Instr :=
        [.ldpq .v24 .v25 .x30 o, .vop (.tbl r .v24 .v16), .vop (.tblN true 1 r .v25 .v17),
         .ldpq .v24 .v25 .x30 (o + 32), .vop (.tblN true 1 r .v24 .v18), .vop (.tblN true 1 r .v25 .v19),
         .ldpq .v24 .v25 .x30 (o + 64), .vop (.tblN true 1 r .v24 .v20), .vop (.tblN true 1 r .v25 .v21),
         .ldpq .v24 .v25 .x30 (o + 96), .vop (.tblN true 1 r .v24 .v22), .vop (.tblN true 1 r .v25 .v23)]
      pl .v28 o ++ pl .v31 (o + 128) ++ [.vop (.perm .zip1 .b16 (Q8' t) .v28 .v31)] ++
        (if t % 4 = 3 then [.addImm .x .x30 .x30 1024] else [])) ++ transp))
    (.nonzero .x .x5)
def lookBodyW (lc : Prog isa) : Prog isa :=
  .seq (.block ([.vop (.ins .d2 .v29 0 .x30), .adrSym .x30 "VG_P384_TREE_T"] ++ idxs ++
    [.addImm .x .x8 .x0 TGT, .addImm .x .x6 .x0 BUF, .movz .x .x7 4 0])) <|
  .seq (.loop (.seq lc (.block [.subImm .x .x7 .x7 1])) (.nonzero .x .x7)) <|
  .block [.umov .x .x30 .v29 0]


/-! ## Version 6: products by calls, additions and subtractions inline -/
def isLin (s : Step) : Bool := s.k == .add || s.k == .sub
/-- A step: inline if linear (bases x26/x27 set first, since calls change them), else a call. -/
def stepM (s : Step) : Prog isa :=
  if isLin s then .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ stepAt3 s) else VG.Impl.P384.AArch64.step s
def stepsM : List Step → Prog isa
  | [] => .block []
  | s :: ss => .seq (stepM s) (stepsM ss)
def stepsMW : List Step → List (List Instr) → Prog isa
  | [], _ => .block []
  | s :: ss, c :: cs => .seq (.block c) (.seq (stepM s) (stepsMW ss cs))
  | s :: ss, [] => .seq (stepM s) (stepsMW ss [])
def colM (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <| .seq (stepsM ss) (.block [.umov .x .x30 .v29 0])
def colMLook (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE_T"]) <|
  .seq (stepsMW ss (chunks pass3 ss.length)) (.block [.umov .x .x30 .v29 0])
def mult6 : Prog isa :=
  .seq digits <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look <|
  .seq (.block (moveSigned2 false)) <|
  .seq (.call "vg_p384_tree_first6" (colM firstSteps)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned2 true ++ [.umov .x .x2 .v30 0, .andImm .x16 .x2 1 0 1, .subImm .x .x16 .x16 3, .subImm .x .x2 .x2 11])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col6" (colM colSteps))
              (.ite (.zero .x .x2) (.call "vg_p384_tree_col6" (colM colSteps)) (.seq (.block (idxsAt 1)) (.call "vg_p384_tree_col6l" (colMLook colSteps))))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])


/-! ## Version 7: six columns a pass (slots 0-19, DW 960, TGT 1360, BUF 1424) -/
def DW7 : Nat := 960
def TGT7 : Nat := 1360
def BUF7 : Nat := 1424
/-- One group of 16 planes from x19, outputs at [ob, o + 384 jj] for jj < 6, I in v20, I' in v21. -/
def grp7 (ob : Reg) (o : Nat) : List Instr :=
  ((List.range 8).flatMap fun t =>
    let q := 256 * (t % 4)
    let pl (r : VReg) (q : Nat) : List Instr :=
      [.ldpq .v16 .v17 .x19 q, .ldpq .v18 .v19 .x19 (q + 32), .ldpq .v24 .v25 .x19 (q + 64), .ldpq .v26 .v27 .x19 (q + 96),
       .vop (.tblN false 4 r .v16 .v20), .vop (.tblN true 4 r .v24 .v21)]
    pl .v28 q ++ pl .v31 (q + 128) ++ [.vop (.perm .zip1 .b16 (Q8' t) .v28 .v31)] ++
      (if t % 4 = 3 then [.addImm .x .x19 .x19 1024] else [])) ++
  [.vop (.perm .zip1 .h8 .v16 .v0 .v1), .vop (.perm .zip1 .h8 .v17 .v2 .v3), .vop (.perm .zip1 .h8 .v18 .v4 .v5), .vop (.perm .zip1 .h8 .v19 .v6 .v7),
   .vop (.perm .zip2 .h8 .v24 .v0 .v1), .vop (.perm .zip2 .h8 .v25 .v2 .v3), .vop (.perm .zip2 .h8 .v26 .v4 .v5), .vop (.perm .zip2 .h8 .v27 .v6 .v7),
   .vop (.perm .zip1 .s4 .v0 .v16 .v17), .vop (.perm .zip2 .s4 .v1 .v16 .v17), .vop (.perm .zip1 .s4 .v2 .v18 .v19), .vop (.perm .zip2 .s4 .v3 .v18 .v19),
   .vop (.perm .zip1 .s4 .v4 .v24 .v25), .vop (.perm .zip1 .s4 .v5 .v26 .v27),
   .vop (.perm .zip1 .d2 .v16 .v0 .v2), .vop (.perm .zip2 .d2 .v17 .v0 .v2), .vop (.perm .zip1 .d2 .v18 .v1 .v3), .vop (.perm .zip2 .d2 .v19 .v1 .v3),
   .vop (.perm .zip1 .d2 .v24 .v4 .v5), .vop (.perm .zip2 .d2 .v25 .v4 .v5),
   .strq .v16 ob o, .strq .v17 ob (o + 384), .strq .v18 ob (o + 768), .strq .v19 ob (o + 1152), .strq .v24 ob (o + 1536), .strq .v25 ob (o + 1920)]
def combIdx7 (c : Nat) : List Instr := [.ldrq .v20 .x0 (TGT7 + 16 * c), .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21)]
def pass7 : List Instr :=
  (List.range 4).flatMap fun c => combIdx7 c ++ (List.range 6).flatMap fun g => grp7 .x0 (BUF7 + 96 * c + 16 * g)
/-- x4 = x0 + 32 j. -/
def idxs7 (off : Nat) : List Instr :=
  colPtr ++ (List.range 4).flatMap fun c =>
    [.movz .x .x1 0 0] ++ (List.range 6).flatMap (fun jj =>
      [.ldr .x .x2 .x4 (DW7 + 32 * (off + jj) + 8 * c), .andImm .x2 .x2 1 0 6, .logicShift .orr .lsl .x .x1 .x1 .x2 (8 * jj)]) ++
    [.str .x .x1 .x0 (TGT7 + 16 * c), .movz .x .x2 0 0, .str .x .x2 .x0 (TGT7 + 16 * c + 8)]
/-- The first pass, a loop over the groups (x6 the output pointer, x7 the comb count, x5 the group count). -/
def look7 : Prog isa :=
  .call "vg_p384_tree_look7" <|
  .seq (.block ([.adrSym .x19 "VG_P384_TREE_T"] ++ idxs7 0 ++ [.addImm .x .x6 .x0 BUF7, .addImm .x .x8 .x0 TGT7, .movz .x .x7 4 0])) <|
  .loop (.seq (.block [.ldrq .v20 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21), .movz .x .x5 6 0]) <|
    .seq (.loop (.block (grp7 .x6 0 ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5)) (.block [.subImm .x .x7 .x7 1]))
    (.nonzero .x .x7)
/-- The column's entries (jj = j mod 6) into its slots. -/
def moveSigned7 (flip : Bool) : List Instr :=
  colPtr ++ [.movz .x .x3 43 0, .mul .x .x3 .x2 .x3, .lsr .x .x3 .x3 8, .movz .x .x5 6 0, .mul .x .x3 .x3 .x5, .sub .x .x2 .x2 .x3,
    .lsl .x .x3 .x2 8, .lsl .x .x2 .x2 7, .add .x .x3 .x3 .x2, .add .x .x3 .x3 .x0, .addImm .x .x3 .x3 BUF7] ++
  (List.range 4).flatMap fun c =>
    ld2 .x3 tl (96 * c) ++ stS (Ex.getD c 0) ++
    [.ldr .x .x5 .x4 (DW7 + 8 * c), .lsr .x .x5 .x5 7] ++ (if flip then [.eorImm .x5 .x5 1 0 0] else []) ++
    ld2 .x3 tl (96 * c + 48) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x5 tl d6 ++ stS (Ey.getD c 0)
def colMLook7 (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE_T"]) <|
  .seq (stepsMW ss (chunks pass7 ss.length)) (.block [.umov .x .x30 .v29 0])
def digits7 : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14 6 480 c0 4 8 12 DW7 [0, 1, 2, 3]
def mult7 : Prog isa :=
  .seq digits7 <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look7 <|
  .seq (.block (moveSigned7 false)) <|
  .seq (.call "vg_p384_tree_first7" (colM firstSteps7)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned7 true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col7" (colM colSteps7))
              (.seq (.block (idxs7 1)) (.call "vg_p384_tree_col7l" (colMLook7 colSteps7)))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])

/-! ## Version 8: linear steps with their own pointers (`stepIC`), whole TBL groups between steps; 9: no weaving -/
def stepIC8 (s : Step) : List Instr :=
  [.addImm .x PA .x0 (48 * s.a), .addImm .x PB .x0 (48 * s.b)] ++
    (s.k.body ++ if s.k.wide then st2 .x0 (tl ++ th) WIDE else .addImm .x PA .x0 (48 * s.o) :: st2 PA tl 0)
def stepM8 (s : Step) : Prog isa := if isLin s then .block (stepIC8 s) else VG.Impl.P384.AArch64.step s
def stepsM8 : List Step → Prog isa
  | [] => .block []
  | s :: ss => .seq (stepM8 s) (stepsM8 ss)
def groups8 : List (List Instr) :=
  (List.range 4).flatMap fun c => (List.range 6).map fun g => (if g = 0 then combIdx7 c else []) ++ grp7 .x0 (BUF7 + 96 * c + 16 * g)
def place8 (n : Nat) : List (List Instr) :=
  (List.range n).map fun i => ((List.range 24).filter fun g => g * n / 24 = i).flatMap fun g => groups8.getD g []
def stepsMW8 : List Step → List (List Instr) → Prog isa
  | [], _ => .block []
  | s :: ss, c :: cs => .seq (.block c) (.seq (stepM8 s) (stepsMW8 ss cs))
  | s :: ss, [] => .seq (stepM8 s) (stepsMW8 ss [])
def colM8 (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <| .seq (stepsM8 ss) (.block [.umov .x .x30 .v29 0])
def colMLook8 (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE_T"]) <|
  .seq (stepsMW8 ss (place8 ss.length)) (.block [.umov .x .x30 .v29 0])
def look9 : Prog isa :=
  .call "vg_p384_tree_look9" <|
  .seq (.block ([.adrSym .x19 "VG_P384_TREE_T"] ++ idxs7 1 ++ [.addImm .x .x6 .x0 BUF7, .addImm .x .x8 .x0 TGT7, .movz .x .x7 4 0])) <|
  .loop (.seq (.block [.ldrq .v20 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21), .movz .x .x5 6 0]) <|
    .seq (.loop (.block (grp7 .x6 0 ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5)) (.block [.subImm .x .x7 .x7 1]))
    (.nonzero .x .x7)
def mult89 (nine : Bool) : Prog isa :=
  .seq digits7 <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look7 <|
  .seq (.block (moveSigned7 false)) <|
  .seq (.call "vg_p384_tree_first8" (colM8 firstSteps7)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned7 true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col8" (colM8 colSteps7))
              (if nine then .seq look9 (.call "vg_p384_tree_col8" (colM8 colSteps7))
               else .seq (.block (idxs7 1)) (.call "vg_p384_tree_col8l" (colMLook8 colSteps7)))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])

/-! ## Version 10: as 9 with 7's inline linear steps; 11: as 7 with `stepIC` -/
def mult10 : Prog isa :=
  .seq digits7 <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look7 <|
  .seq (.block (moveSigned7 false)) <|
  .seq (.call "vg_p384_tree_first7" (colM firstSteps7)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned7 true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col7" (colM colSteps7))
              (.seq look9 (.call "vg_p384_tree_col7" (colM colSteps7)))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])
def stepsMW11 : List Step → List (List Instr) → Prog isa
  | [], _ => .block []
  | s :: ss, c :: cs => .seq (.block c) (.seq (stepM8 s) (stepsMW11 ss cs))
  | s :: ss, [] => .seq (stepM8 s) (stepsMW11 ss [])
def colMLook11 (ss : List Step) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .adrSym .x19 "VG_P384_TREE_T"]) <|
  .seq (stepsMW11 ss (chunks pass7 ss.length)) (.block [.umov .x .x30 .v29 0])
def mult11 : Prog isa :=
  .seq digits7 <|
  .seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960, .str .x .x19 .x0 3976] ++ setJ 0)) <|
  .seq look7 <|
  .seq (.block (moveSigned7 false)) <|
  .seq (.call "vg_p384_tree_first8" (colM8 firstSteps7)) <|
  .seq (.block (setJ 1)) <|
  .seq (.loop (.seq (.block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ moveSigned7 true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.call "vg_p384_tree_col8" (colM8 colSteps7))
              (.seq (.block (idxs7 1)) (.call "vg_p384_tree_col11l" (colMLook11 colSteps7)))) <|
      .block [.umov .x .x2 .v30 0, .addImm .x .x2 .x2 1, .vop (.ins .d2 .v30 0 .x2), .movz .x .x16 12 0, .sub .x .x16 .x16 .x2])
    (.nonzero .x .x16)) <|
  .block ([.addImm .x .x27 .x0 480, .addImm .x .x26 .x0 960] ++ finalSteps.flatMap stepAt3 ++ ldS 11 ++ stS 1 ++ [.ldr .x .x19 .x0 3976])

def pr (name : String) (c : Prog isa) : IO Unit := do
  IO.println s!"//== {name}"
  for l in VG.Rust.assembly "bl" (printer.function c) do IO.println l
end TreeProto
open TreeProto in
def main : IO Unit := do
  pr "mult" TreeProto.mult
  pr "vg_p384_tree_scan" scanBody
  pr "vg_p384_tree_first" (colBody firstSteps)
  pr "vg_p384_tree_col" (colBody colSteps)
  pr "mult2" TreeProto.mult2
  pr "vg_p384_tree_look" lookBody
  pr "vg_p384_tree_first2" (colB firstSteps)
  pr "vg_p384_tree_col2" (colB colSteps)
  pr "vg_p384_tree_colC" (colC colSteps)
  pr "mult3" TreeProto.mult3
  pr "mult6" TreeProto.mult6
  pr "mult7" TreeProto.mult7
  pr "vg_p384_tree_look7" (match look7 with | .call _ b => b | b => b)
  pr "vg_p384_tree_first7" (colM firstSteps7)
  pr "vg_p384_tree_col7" (colM colSteps7)
  pr "vg_p384_tree_col7l" (colMLook7 colSteps7)
  pr "mult8" (TreeProto.mult89 false)
  pr "mult9" (TreeProto.mult89 true)
  pr "mult10" TreeProto.mult10
  pr "mult11" TreeProto.mult11
  pr "vg_p384_tree_col11l" (colMLook11 colSteps7)
  pr "vg_p384_tree_first8" (colM8 firstSteps7)
  pr "vg_p384_tree_col8" (colM8 colSteps7)
  pr "vg_p384_tree_col8l" (colMLook8 colSteps7)
  pr "vg_p384_tree_look9" (match look9 with | .call _ b => b | b => b)
  pr "vg_p384_tree_first6" (colM firstSteps)
  pr "vg_p384_tree_col6" (colM colSteps)
  pr "vg_p384_tree_col6l" (colMLook colSteps)
  pr "vg_p384_tree_look2r" (lookBodyW lookComb2)
  pr "vg_p384_tree_look1r" (lookBodyW lookComb1)
  pr "mult4" (TreeProto.mult45 false)
  pr "vg_p384_tree_first4" (colScan false firstSteps)
  pr "vg_p384_tree_col4" (colScan false colSteps)
  pr "mult5" (TreeProto.mult45 true)
  pr "vg_p384_tree_first5" (colScan true firstSteps)
  pr "vg_p384_tree_col5" (colScan true colSteps)
  pr "vg_p384_tree_sc8" (.block (Comb.sel .x19 8 ++ [.addImm .x .x19 .x19 768]))
  pr "vg_p384_tree_first3" (colC firstSteps)
  pr "vg_p384_tree_col3" (colC colSteps)
  pr "vg_p384_tree_col3l" (colLook colSteps)
  pr "mult_ns" (TreeProto.mult true)
  pr "vg_p384_tree_first_ns" (colBody firstSteps true)
  pr "vg_p384_tree_col_ns" (colBody colSteps true)
