module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.AArch64Weave
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Vec
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Arithmetic

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.Ntt
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.MlDsa.AArch64.Arith (movW)
open VG.Impl.AArch64Schedule (schedule)
open VG.Impl.AArch64Weave (weave)
open VG.Impl.MlDsa.AArch64.Arith

def fastConsts : List Instr := movW .x9 8380417 ++ ([.vop (.dup .s4 .v16 .x9)] : List Instr)

def zetaTab (m : Nat) : Nat := 1753 ^ Spec.MlDsa.bitRev8 m % 8380417

/-- The vector registers of one slice: its eight values, a free register, which
also holds a product's quotient, and a root with its reciprocal. -/
structure Regs where
 data : Vector VReg 8
 free : VReg
 root : VReg
 bar : VReg

/-- The loops run two slices at a time, one over each of these sets. -/
def evenRegs : Regs := ⟨⟨#[.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7],rfl⟩,.v28,.v18,.v19⟩
def oddRegs : Regs := ⟨⟨#[.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27],rfl⟩,.v29,.v30,.v31⟩

/-- The registers once value `j` has moved to the free one. -/
def Regs.move (r : Regs) (j : Fin 8) : Regs := {r with data := r.data.set j.val r.free, free := r.data[j.val]}

/-- Multiply `d` by the root; `t` takes the quotient. -/
def Regs.mul (r : Regs) (d t : VReg) : List Instr := Optimized.fastMul d t r.root r.bar .v16

/-- Values `i` and `j` become their sum and difference, `j` multiplied by the
root first. The difference is left in the free register. -/
def butterfly (r : Regs) (p : Fin 8 × Fin 8) : List Instr :=
 r.mul r.data[p.2.val] r.free ++
 [.vop (.sub .s4 r.free r.data[p.1.val] r.data[p.2.val]),
  .vop (.add .s4 r.data[p.1.val] r.data[p.1.val] r.data[p.2.val])]

def butterflies (r : Regs) : List (Fin 8 × Fin 8) → List Instr
 | [] => []
 | p::ps => butterfly r p ++ butterflies (r.move p.2) ps

def afterPairs (r : Regs) (ps : List (Fin 8 × Fin 8)) : Regs := ps.foldl (fun r p => r.move p.2) r

/-- The butterflies between whole registers: those of group `g` of the layer
that pairs values `gap` apart. -/
def groupPairs : Nat → Nat → List (Fin 8 × Fin 8)
 | 4, 0 => [(0,4),(1,5),(2,6),(3,7)]
 | 2, 0 => [(0,2),(1,3)]
 | 2, 1 => [(4,6),(5,7)]
 | 1, 0 => [(0,1)]
 | 1, 1 => [(2,3)]
 | 1, 2 => [(4,5)]
 | 1, 3 => [(6,7)]
 | _, _ => []

/-- Three layers, as `(gap, g)`. -/
def steps : List (Nat × Nat) := [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)]

def afterSteps (r : Regs) (ps : List (Nat × Nat)) : Regs := ps.foldl (fun r p => afterPairs r (groupPairs p.1 p.2)) r

def loads (r : Regs) (base : Reg) (start stride : Nat) : List Instr :=
 (List.finRange 8).map fun i => .ldrq r.data[i.val] base (start+stride*i.val)
def stores (r : Regs) (base : Reg) (start stride : Nat) : List Instr :=
 (List.finRange 8).map fun i => .strq r.data[i.val] base (start+stride*i.val)

/-! The first three layers: slices of eight registers 128 bytes apart. Two
slices use the same roots. -/

def sharedRoot (i : Nat) : List Instr :=
 [.ldrq .v19 .x1 (3840+16*((i-1)/2)),
  .vop (.dupE .s4 .v18 .v19 (2*((i-1)%2))),
  .vop (.dupE .s4 .v19 .v19 (2*((i-1)%2)+1))]

def outerOdd : Regs := {oddRegs with root := .v18, bar := .v19}

def outerSteps (r r' : Regs) : List (Nat × Nat) → List Instr
 | [] => []
 | (gap,g)::ps => sharedRoot (4/gap+g) ++
   weave (butterflies r (groupPairs gap g)) (butterflies r' (groupPairs gap g)) ++
   outerSteps (afterPairs r (groupPairs gap g)) (afterPairs r' (groupPairs gap g)) ps

def outerPair (src : Reg) : List Instr :=
 weave (loads evenRegs src 0 128) (loads outerOdd src 16 128) ++ outerSteps evenRegs outerOdd steps ++
 weave (stores (afterSteps evenRegs steps) .x2 0 128) (stores (afterSteps outerOdd steps) .x2 16 128)

/-- The order the instructions of `outerPair` run in (`schedule`), found by timing many on Neoverse cores. -/
def outerOrder : List Nat :=
  [12, 9, 12, 9, 3, 11, 5, 7, 6, 2, 3, 0, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 2, 3, 1, 3, 4, 1, 4, 1, 1, 1, 2, 3,
    1, 0, 0, 1, 2, 3, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0, 0, 6, 6, 6, 1, 0, 0, 1, 2, 3, 0, 0, 0, 1, 2, 3, 0, 3, 0,
    3, 4, 0, 0, 0, 6, 0, 5, 5, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0, 7, 0, 1, 5, 5, 0, 0, 1, 2,
    3, 0, 0, 0, 7, 0, 6, 1, 0, 0, 1, 2, 2, 3, 0, 0, 0, 0, 1, 5, 5, 5, 0, 0, 1, 2, 0, 0, 0, 8, 1, 22, 22, 20,
    20, 19, 19, 20, 0, 0, 0, 1, 0, 17, 2, 2, 15, 12, 0, 1, 0, 0, 8, 0, 7, 1, 2, 3, 6, 4]

def outerBody (src : Reg) : List Instr := schedule outerOrder (outerPair src)

def outerRenamed : Prog isa :=
 .seq (.block [mov .x2 .x0,.movz .x .x5 4 0]) <|
 .loop (.block (outerBody .x2 ++ [.addImm .x .x2 .x2 32,.subImm .x .x5 .x5 1])) (.nonzero .x .x5)

def outerOut : Prog isa :=
 .seq (.block [mov .x2 .x0,.movz .x .x5 4 0]) <|
 .loop (.block (outerBody .x11 ++
  [.addImm .x .x2 .x2 32,.addImm .x .x11 .x11 32,.subImm .x .x5 .x5 1])) (.nonzero .x .x5)

/-! The last five layers: slices of 128 contiguous bytes, whose roots are the
480 bytes at offset `o` of the table at `x3`. -/

def loadRoot (r : Regs) (off : Nat) : List Instr := [.ldrq r.root .x3 off,.ldrq r.bar .x3 (off+16)]

def groupOffset (gap g : Nat) : Nat := (if gap=4 then 0 else if gap=2 then 32 else 96)+32*g

def innerSteps (o : Nat) (r : Regs) : List (Nat × Nat) → List Instr
 | [] => []
 | (gap,g)::ps => loadRoot r (o+groupOffset gap g) ++ butterflies r (groupPairs gap g) ++
   innerSteps o (afterPairs r (groupPairs gap g)) ps

def laneOffset (len g : Nat) : Nat := (if len=2 then 224 else 352)+32*g

/-- The butterflies between the lanes of registers `2g` and `2g+1`: `trn1` and
`trn2` gather their operands, `len` lanes apart in the input. -/
def lanes (o : Nat) (r : Regs) (len : Nat) (g : Fin 4) : List Instr :=
 let a := r.data[2*g.val]
 let b := r.data[2*g.val+1]
 let arr : VArr := if len=2 then .d2 else .s4
 loadRoot r (o+laneOffset len g.val) ++
 [.vop (.perm .trn2 arr r.free a b),.vop (.perm .trn1 arr a a b)] ++ r.mul r.free b ++
 [.vop (.sub .s4 b a r.free),.vop (.add .s4 a a r.free)]

/-- Put the lanes of registers `2g` and `2g+1` back in order. -/
def unzip (r : Regs) (g : Fin 4) : List Instr :=
 let a := r.data[2*g.val]
 let b := r.data[2*g.val+1]
 [.vop (.perm .zip1 .s4 r.free a b),.vop (.perm .zip2 .s4 b a b)]

def unzips (r : Regs) : List (Fin 4) → List Instr
 | [] => []
 | g::gs => unzip r g ++ unzips (r.move ⟨2*g.val,by omega⟩) gs

def afterUnzips (r : Regs) (gs : List (Fin 4)) : Regs := gs.foldl (fun r g => r.move ⟨2*g.val,by omega⟩) r

def laneSteps (o : Nat) (r : Regs) : List Instr :=
 (List.finRange 4).flatMap (lanes o r 2) ++ (List.finRange 4).flatMap (lanes o r 1)

def fiveRegs (r : Regs) : Regs := afterUnzips (afterSteps r steps) (List.finRange 4)

def innerSlice (r : Regs) (start o : Nat) : List Instr :=
 loads r .x2 start 16 ++ innerSteps o r steps ++ laneSteps o (afterSteps r steps) ++
 unzips (afterSteps r steps) (List.finRange 4)

def innerPair : List Instr :=
 weave (innerSlice evenRegs 0 0) (innerSlice oddRegs 128 480) ++
 (stores (fiveRegs evenRegs) .x2 0 16 ++ stores (fiveRegs oddRegs) .x2 128 16)

/-- The order the instructions of `innerPair` run in, found likewise. -/
def innerOrder : List Nat :=
  [18, 11, 1, 15, 7, 8, 11, 1, 11, 6, 2, 1, 5, 2, 4, 6, 5, 4, 1, 3, 0, 3, 4, 5, 2, 2, 2, 2, 3, 2, 2, 3, 4, 5,
    2, 1, 1, 1, 1, 1, 2, 3, 1, 1, 2, 3, 4, 5, 1, 1, 12, 1, 9, 1, 1, 1, 1, 1, 0, 1, 4, 2, 2, 3, 0, 0, 0, 0, 0,
    0, 0, 1, 2, 0, 0, 1, 2, 0, 6, 0, 5, 0, 0, 1, 2, 3, 0, 3, 0, 3, 4, 0, 0, 0, 0, 1, 2, 13, 0, 2, 0, 2, 0, 2,
    3, 6, 0, 0, 4, 2, 14, 4, 11, 0, 0, 1, 0, 0, 6, 0, 0, 1, 0, 0, 0, 1, 12, 2, 3, 0, 0, 8, 0, 6, 0, 1, 0, 2, 0,
    1, 0, 1, 0, 1, 0, 0, 0, 5, 3, 0, 1, 2, 0, 1, 2, 1, 0, 0, 9, 7, 0, 1, 2, 5, 0, 0, 0, 3, 1, 3, 1, 13, 1, 1,
    2, 0, 0, 6, 1, 0, 0, 1, 0, 0, 2, 2, 2, 3, 4, 13, 11, 2, 1, 1, 2, 3, 7, 0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0,
    1, 8, 0, 0, 6, 0, 1, 2, 0, 0, 3, 4, 2, 0, 1, 1, 0, 0, 1, 8, 0, 0, 6, 0, 1, 0, 1, 4, 0, 0, 2, 0, 0, 0, 1, 2,
    9, 10, 0, 0, 0, 7, 6, 0, 1, 2, 0, 0, 1, 2, 0, 2, 13, 3, 10, 0, 0, 0, 8, 1, 0, 0, 4, 1, 2, 0, 0, 0, 1, 2, 3,
    0, 0, 0, 10, 1, 6, 0, 5, 1, 0, 1, 3, 4, 2, 4, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 16, 2, 3, 0, 0, 13, 0,
    11, 1, 0, 1, 13, 0, 1, 11, 0, 6, 6, 0, 8, 0, 3, 1, 3, 2, 0, 3, 0, 3, 2, 1]

def innerBody : List Instr := schedule innerOrder innerPair

def renFive : Prog isa :=
 .seq (.block [mov .x2 .x0,mov .x3 .x1,.movz .x .x10 4 0]) <|
 .loop (.block (innerBody ++
  [.addImm .x .x2 .x2 256,.addImm .x .x3 .x3 960,.subImm .x .x10 .x10 1])) (.nonzero .x .x10)

def renamedNtt : Prog isa := .seq (.block fastConsts) (.seq outerRenamed renFive)

def expandedVals : List Nat :=
 let bar := fun z => z*2^31/8380417
 let first := (List.range 8).flatMap fun block =>
  ([16,8,4,2,1] : List Nat).flatMap fun len =>
   (List.range (if len<4 then 4 else 16/len)).flatMap fun g =>
    let idx := 128/len+32*block/(2*len)+(if len=2 then 2*g else if len=1 then 4*g else g)
    let zs := if len=1 then (List.range 4).map (fun j => zetaTab (idx+j))
     else if len=2 then [zetaTab idx,zetaTab idx,zetaTab (idx+1),zetaTab (idx+1)]
     else List.replicate 4 (zetaTab idx)
    zs++zs.map bar
 first ++ (List.range 8).flatMap (fun i => let z := zetaTab (i+1); [z,bar z])
def staticNttWords : List (BitVec 64) := (List.range (expandedVals.length/2)).map
 (fun i => BitVec.ofNat 64 (expandedVals[2*i]!+2^32*expandedVals[2*i+1]!))
def staticNtt : Prog isa := .seq (.block [.adrSym .x1 "VG_MLDSA_NTT_EXPANDED"]) renamedNtt

def outNtt : Prog isa :=
 .seq (.block [.addImm .x .x11 .x1 0,.adrSym .x1 "VG_MLDSA_NTT_EXPANDED"])
 (.seq (.block fastConsts) (.seq outerOut renFive))

end VG.Impl.MlDsa.AArch64.Optimized.Ntt
