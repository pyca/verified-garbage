module
public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Spec.MlDsa


@[expose] public section

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.AArch64Schedule (schedule)
namespace VG.Impl.MlDsa.AArch64.Optimized.Inverse
def z (i : Nat) : Nat := (8380417-1753^Spec.MlDsa.bitRev8 i%8380417)%8380417
def bar (x : Nat) : Nat := x*2^31/8380417
def cv (r : VReg) (xs : List Nat) : List Instr :=
 movW .x9 xs[0]! ++ ([.vop (.dup .s4 r .x9)] : List Instr) ++
 (List.range 3).flatMap (fun j => if xs[j+1]! = xs[0]! then [] else movW .x9 xs[j+1]! ++ ([.vop (.ins .s4 r (j+1) .x9)] : List Instr))

/-- The registers of a transform's eight vectors, and the one register left over: a butterfly
writes its difference there, its quotient over the subtrahend, whose register is then left over. -/
structure Alloc where
  regs : Vector VReg 8
  free : VReg

/-- The vectors in `v0` to `v7`. -/
def Alloc.first : Alloc := ⟨#v[.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7],.v16⟩

/-- After a butterfly whose subtrahend was vector `j`. -/
def Alloc.next (A : Alloc) (j : Fin 8) : Alloc := ⟨A.regs.set j.val A.free,A.regs[j.val]⟩

/-- `d` times the root in `zr`, whose reciprocal is in `br`, with the quotient in `t`. -/
def times (d t zr br : VReg) : List Instr :=
  [.vop (.sqdmulh t d br),.vop (.mul d d zr),.vop (.mls d t .v31)]

/-- One butterfly: vectors `p.1` and `p.2` become their sum and their difference times a root. -/
def butterfly (A : Alloc) (p : Fin 8 × Fin 8) (zr br : VReg) : List Instr :=
  [.vop (.sub .s4 A.free A.regs[p.1.val] A.regs[p.2.val]),
   .vop (.add .s4 A.regs[p.1.val] A.regs[p.1.val] A.regs[p.2.val])] ++
  times A.free A.regs[p.2.val] zr br

def butterflies (zr br : VReg) : Alloc → List (Fin 8 × Fin 8) → List Instr
  | _,[] => []
  | A,p::ps => butterfly A p zr br ++ butterflies zr br (A.next p.2) ps

def Alloc.after (A : Alloc) (ps : List (Fin 8 × Fin 8)) : Alloc := ps.foldl (fun A p => A.next p.2) A

/-- The butterflies of three layers over eight vectors, by root. -/
def groups : List (List (Fin 8 × Fin 8)) :=
  [[(0,1)],[(2,3)],[(4,5)],[(6,7)],[(0,2),(1,3)],[(4,6),(5,7)],[(0,4),(1,5),(2,6),(3,7)]]

/-- What loads a group's root, and the registers that hold it and its reciprocal. -/
structure Root where
  load : List Instr := []
  zr : VReg := .v20
  br : VReg := .v21

/-- `groups` from the `i`th on, each with its root. -/
def layers (root : Nat → Root) : Nat → Alloc → List (List (Fin 8 × Fin 8)) → List Instr
  | _,_,[] => []
  | i,A,g::gs => (root i).load ++ butterflies (root i).zr (root i).br A g ++
      layers root (i+1) (A.after g) gs

def Alloc.done (A : Alloc) : Alloc := groups.foldl Alloc.after A

/-- A root and its reciprocal in the table, at `x1 + off`. -/
def tableRoot (off : Nat) : Root := {load := [.ldrq .v20 .x1 off,.ldrq .v21 .x1 (off+16)]}

/-- The first layer, whose butterflies are between neighbours, on the two vectors `2g` and
`2g + 1`. It leaves the second layer's first inputs in one, its second inputs in the other. -/
def packed1 (A : Alloc) (a b : Fin 8) : List Instr :=
  let x := A.regs[a.val]; let y := A.regs[b.val]; let t := A.free
  [.vop (.perm .uzp2 .s4 t x y),.vop (.perm .uzp1 .s4 x x y),
   .vop (.sub .s4 y x t),.vop (.add .s4 x x t)] ++ times y t .v20 .v21 ++
  [.vop (.perm .trn2 .s4 t x y),.vop (.perm .trn1 .s4 x x y)]

/-- The second layer on the same two vectors, which it leaves in the coefficients' order. -/
def packed2 (A : Alloc) (a b : Fin 8) : List Instr :=
  let x := A.regs[a.val]; let y := A.regs[b.val]; let t := A.free
  [.vop (.sub .s4 t x y),.vop (.add .s4 x x y)] ++ times t y .v20 .v21 ++
  [.vop (.perm .trn2 .d2 y x t),.vop (.perm .trn1 .d2 x x t)]

/-- After `packed1` on every pair of vectors. -/
def Alloc.packed : Alloc := (((Alloc.first.next 1).next 3).next 5).next 7

/-- Where the table has the roots of the first pass's last three layers. -/
def localOffset (i : Nat) : Nat := if i<4 then 256+32*i else if i<6 then 384+32*(i-4) else 448

/-- Five layers on eight vectors of neighbouring coefficients. -/
def five : List Instr :=
  let A₀ := Alloc.first; let A₁ := A₀.next 1; let A₂ := A₁.next 3; let A₃ := A₂.next 5
  (tableRoot 0).load ++ packed1 A₀ 0 1 ++ (tableRoot 32).load ++ packed1 A₁ 2 3 ++
  (tableRoot 64).load ++ packed1 A₂ 4 5 ++ (tableRoot 96).load ++ packed1 A₃ 6 7 ++
  (tableRoot 128).load ++ packed2 .packed 0 1 ++ (tableRoot 160).load ++ packed2 .packed 2 3 ++
  (tableRoot 192).load ++ packed2 .packed 4 5 ++ (tableRoot 224).load ++ packed2 .packed 6 7 ++
  layers (fun i => tableRoot (localOffset i)) 0 .packed groups

/-- The five layers, and their stores. -/
def firstArithmetic : List Instr :=
  five ++ (List.finRange 8).map fun j => Instr.strq Alloc.packed.done.regs[j.val] .x0 (16*j.val)

/-- The first pass over eight vectors. -/
def firstSlice : List Instr :=
  (List.finRange 8).map (fun j => Instr.ldrq Alloc.first.regs[j.val] .x0 (16*j.val)) ++ firstArithmetic

/-- The order the instructions of `firstSlice` run in (`schedule`), found by timing many on Neoverse cores. -/
def firstOrder : List Nat :=
  [9, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 4, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 4, 1, 1, 2, 2, 2, 2, 2, 1,
    1, 1, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 0, 2, 0, 0,
    0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 2, 2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    18, 0, 0, 0, 0, 0, 0, 0, 14, 11, 0, 0, 0, 8, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 1]

def firstBlock : List Instr :=
  schedule firstOrder firstSlice ++ [.addImm .x .x0 .x0 128,.addImm .x .x1 .x1 480,.subImm .x .x11 .x11 1]

/-- The last three layers' roots: the first five fill registers of their own, the others are lanes
of `v29` and `v30`. -/
def finalRoot (i : Nat) : Root :=
  match i with
  | 0 => {zr := .v17,br := .v18}
  | 1 => {zr := .v19,br := .v20}
  | 2 => {zr := .v21,br := .v22}
  | 3 => {zr := .v23,br := .v24}
  | 4 => {zr := .v25,br := .v26}
  | 5 => {load := [.vop (.dupE .s4 .v27 .v29 0),.vop (.dupE .s4 .v28 .v29 1)],zr := .v27,br := .v28}
  | _ => {load := [.vop (.dupE .s4 .v27 .v30 2),.vop (.dupE .s4 .v28 .v30 3)],zr := .v27,br := .v28}

/-- Loads the last pass's roots from the end of the table, `x1`. -/
def finalRoots : List Instr :=
  [.ldrq .v27 .x1 0,.ldrq .v28 .x1 32] ++
  (List.range 4).flatMap (fun i => [.vop (.dupE .s4 (finalRoot i).zr .v27 i),
    .vop (.dupE .s4 (finalRoot i).br .v28 i)]) ++
  [.ldrq .v27 .x1 16,.ldrq .v28 .x1 48,
   .vop (.dupE .s4 .v25 .v27 0),.vop (.dupE .s4 .v26 .v28 0),.vop (.perm .trn2 .s4 .v29 .v27 .v28)] ++
  cv .v30 [16382,bar 16382,(z 1*16382)%8380417,bar ((z 1*16382)%8380417)]

/-- Multiplies the first four vectors, which had no root in the last layer, by the scale. -/
def scale (A : Alloc) : List Instr :=
  [.vop (.dupE .s4 .v27 .v30 0),.vop (.dupE .s4 .v28 .v30 1)] ++
  (List.finRange 4).flatMap fun j => times A.regs[j.val] A.free .v27 .v28

/-- The canonical representative of what is above `-q` and below `2q`: where adding `q`, then
where subtracting `q`, gives a smaller unsigned word. -/
def canonical (d t : VReg) : List Instr :=
  [.vop (.add .s4 t d .v31),.vop (.umin d d t),.vop (.sub .s4 t d .v31),.vop (.umin d d t)]

/-- Three layers on eight vectors 32 coefficients apart. -/
def finalSlice : List Instr :=
  let A := Alloc.first.done
  (List.finRange 8).map (fun j => Instr.ldrq Alloc.first.regs[j.val] .x2 (128*j.val)) ++
  layers finalRoot 0 .first groups ++ scale A ++
  (List.finRange 8).flatMap (fun j => canonical A.regs[j.val] A.free ++
    [.strq A.regs[j.val] .x2 (128*j.val)])

/-- The order the instructions of `finalSlice` run in, found likewise. -/
def finalOrder : List Nat :=
  [1, 3, 2, 2, 0, 3, 3, 3, 3, 1, 28, 2, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2,
    2, 3, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1]

def finalBody : List Instr :=
  schedule finalOrder finalSlice ++ [.addImm .x .x2 .x2 16,.subImm .x .x12 .x12 1]

def core : Prog isa :=
 .seq (.block (movW .x9 8380417 ++ ([.vop (.dup .s4 .v31 .x9),.movz .x .x11 8 0] : List Instr))) <|
 .seq (.loop (.block firstBlock) (.nonzero .x .x11)) <|
 .seq (.block (([.subImm .x .x0 .x0 1024,mov .x2 .x0,.movz .x .x12 8 0] : List Instr) ++ finalRoots))
 (.loop (.block finalBody) (.nonzero .x .x12))


def expandedVals : List Nat :=
 let first := (List.range 8).flatMap fun block =>
  [1,2,4,8,16].flatMap fun len =>
   (List.range (if len<4 then 4 else 16/len)).flatMap fun g =>
    let idx := 256/len-1-(32*block)/(2*len)-(if len=1 then 4*g else if len=2 then 2*g else g)
    let zs := if len=1 then (List.range 4).map fun j => z (idx-j)
     else if len=2 then [z idx,z idx,z (idx-1),z (idx-1)]
     else List.replicate 4 (z idx)
    zs ++ zs.map bar
 let last := (List.range 8).map fun j => z (7-j)
 first ++ last ++ last.map bar
def expandedWords : List (BitVec 64) :=
 (List.range (expandedVals.length/2)).map fun j => BitVec.ofNat 64 (expandedVals[2*j]!+2^32*expandedVals[2*j+1]!)
def staticCode : Prog isa := .seq (.block [.adrSym .x1 "VG_MLDSA_INV_FOLDED"]) core

end VG.Impl.MlDsa.AArch64.Optimized.Inverse
