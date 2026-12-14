module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt
public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2
public import VerifiedGarbage.Impl.Sha3.AArch64.ZeroPairs

/-! What ML-DSA's samplers of several polynomials share: how they absorb their
seeds, into pairs of interleaved states, and save and restore the registers they keep. -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)

abbrev oBuf : Nat := 840
abbrev oSave : Nat := 7968

def saved : List Reg := [.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

/-- Preserve the scalar registers and the ABI-preserved low vector lanes. -/
def saveG : List Instr :=
  (List.range 9).map (fun i => .str .x (saved[i]!) .x2 (oSave+8*i))

def saveV : List Instr :=
  (List.range 8).flatMap (fun i =>
    [.umov .x .x8 (vreg (8+i)) 0,.str .x .x8 .x2 (oSave+80+8*i)])

def proArgs : List Instr := [mov .x19 .x2,mov .x20 .x0,mov .x21 .x1]

def pro : List Instr := saveG ++ saveV ++ proArgs

def restoreV : List Instr :=
  (List.range 8).flatMap (fun i =>
    [.ldr .x .x8 .x19 (oSave+80+8*i),.vop (.ins .d2 (vreg (8+i)) 0 .x8)])

def restoreG : List Instr :=
  (List.range 8).map (fun i => .ldr .x (saved[i+1]!) .x19 (oSave+8*(i+1)))

def epi : List Instr := [mov .x0 .x27] ++ restoreV ++ restoreG ++ ([.ldr .x .x19 .x19 oSave] : List Instr)

def zeroStates : List Instr := ([.vop (.movi0 .v0)] : List Instr) ++
  VG.Impl.Sha3.AArch64.zeroQ .v0 .x19 0 50

/-- Load corresponding full words of the two 34-byte seeds. -/
def seedWord (j : Nat) : List Instr :=
  [.ldr .x .x6 .x3 (8*j),.ldr .x .x7 .x4 (8*j),.vop (.dup .d2 .v0 .x6),
   .vop (.ins .d2 .v0 1 .x7),.strq .v0 .x2 (16*j)]

/-- The final two bytes of a seed, without reading past its buffer. -/
def seedLast (r n : Reg) : List Instr :=
  [.ldrb r n 32,.ldrb .x8 n 33,.lsl .x .x8 .x8 8,.add .x r r .x8]

def tailAdd : List Instr :=
  [.movz .x .x9 31 1,.add .x .x6 .x6 .x9,.add .x .x7 .x7 .x9]

def tailStore : List Instr :=
  [.vop (.dup .d2 .v0 .x6),.vop (.ins .d2 .v0 1 .x7),.strq .v0 .x2 64,
   .movz .x .x9 0x8000 3,.vop (.dup .d2 .v0 .x9),.strq .v0 .x2 320]

def tailPack : List Instr := tailAdd ++ tailStore

/-- Complete the padded pair of SHAKE128 states. -/
def seedTail : List Instr := seedLast .x6 .x3 ++ seedLast .x7 .x4 ++ tailPack

def absorbArgs (p : Nat) : List Instr :=
  [.addImm .x .x2 .x19 (400*p),.addImm .x .x3 .x20 (68*p),.addImm .x .x4 .x3 34]

def absorbBody : List Instr := (List.range 4).flatMap seedWord ++ seedTail

def absorbPair (p : Nat) : List Instr := absorbArgs p ++ absorbBody

end VG.Impl.MlDsa.AArch64.Sample.Rej4
