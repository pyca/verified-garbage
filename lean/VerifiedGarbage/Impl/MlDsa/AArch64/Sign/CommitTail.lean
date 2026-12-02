module

public import VerifiedGarbage.Impl.Sha3.AArch64.Sha3.Vector
public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Encode

/-! Commitment hashing and the next public-index mask share independent
64-bit Keccak lanes, one permutation per iteration of a loop. -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.CommitTail
open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg rounds rcStore)
open VG.Impl.MlKem.AArch64 (mov)

def save : List Instr := (List.range 8).map (fun i => .strq (vreg (8+i)) .x3 (16*i))
def restore : List Instr := (List.range 8).map (fun i => .ldrq (vreg (8+i)) .x3 (16*i))
def first : List Instr :=
 (List.range 4).flatMap (fun i => [.ldrq (vreg (2*i)) .x0 (16*i),
 .vop (.ext (vreg (2*i+1)) (vreg (2*i)) (vreg (2*i)) 8)]) ++
 (List.range 4).flatMap (fun i => [.ldrq (vreg (8+2*i)) .x1 (16*i),
 .vop (.ext (vreg (9+2*i)) (vreg (8+2*i)) (vreg (8+2*i)) 8)]) ++
 ([.ldr .x .x6 .x1 64,.vop (.dup .d2 .v16 .x6)] : List Instr) ++
 (List.range 8).map (fun i => .vop (.movi0 (vreg (17+i))))
def output (n : Nat) : List Instr := (List.range (n/16)).flatMap (fun i =>
 [.vop (.perm .zip1 .d2 .v25 (vreg (2*i)) (vreg (2*i+1))),.strq .v25 .x2 (16*i)])
def saved : List Reg := [.x19,.x20,.x21,.x30]
def pro : List Instr := save ++
 (List.range 4).map (fun i => .str .x saved[i]! .x3 (128+8*i)) ++
 [mov .x19 .x3,mov .x20 .x6,mov .x21 .x2]
def upperInit : List Instr :=
 (List.range 8).flatMap (fun i => [.ldr .x .x7 .x4 (8*i),.vop (.ins .d2 (vreg i) 1 .x7)]) ++
 ([.movz .x .x7 0 0] : List Instr) ++ (List.range 17).map (fun i => .vop (.ins .d2 (vreg (8+i)) 1 .x7)) ++
 ([.lsl .x .x7 .x5 48,.lsr .x .x7 .x7 48,.movz .x .x8 31 1,.add .x .x7 .x7 .x8,
 .vop (.ins .d2 .v8 1 .x7),.movz .x .x7 0x8000 3,.vop (.ins .d2 .v16 1 .x7)] : List Instr)
def lowWord (r : VReg) (off : Nat) : List Instr :=
 [.ldr .x .x7 .x5 off,.vop (.movi0 .v25),.vop (.ins .d2 .v25 0 .x7),.vop (.logic .eor r r .v25)]
def full : List Instr := (List.range 17).flatMap (fun i => lowWord (vreg i) (8*i)) ++ ([.addImm .x .x5 .x5 136] : List Instr)
def tail : List Instr := lowWord .v0 0 ++ lowWord .v1 8 ++
 ([.movz .x .x7 31 0,.vop (.movi0 .v25),.vop (.ins .d2 .v25 0 .x7),.vop (.logic .eor .v2 .v2 .v25),
 .movz .x .x7 0x8000 3,.vop (.movi0 .v25),.vop (.ins .d2 .v25 0 .x7),.vop (.logic .eor .v16 .v16 .v25)] : List Instr)
/-- The next 136-byte mask block, through `x10`, which advances; `x12` counts
the blocks left. -/
def squeezeNext : List Instr := (List.range 8).flatMap (fun i =>
 [.vop (.perm .trn2 .d2 .v26 (vreg (2*i)) (vreg (2*i+1))),.strq .v26 .x10 (16*i)]) ++
 ([.umov .x .x7 .v16 1,.str .x .x7 .x10 128,.addImm .x .x10 .x10 136,.subImm .x .x12 .x12 1] : List Instr)
/-- The padding alone, for a message that ends at the end of a block. -/
def padOnly : List Instr :=
 [.movz .x .x7 31 0,.vop (.movi0 .v25),.vop (.ins .d2 .v25 0 .x7),.vop (.logic .eor .v0 .v0 .v25),
  .movz .x .x7 0x8000 3,.vop (.movi0 .v25),.vop (.ins .d2 .v25 0 .x7),.vop (.logic .eor .v16 .v16 .v25)]
/-- The number of permutations, `(64+wlen)/136+1`. -/
def permutations (wlen : Nat) : Nat := (64+wlen)/136+1
/-- The number of permutations, from `x7`, to `x11`, and `x14`, zero for ML-DSA-87's nine; and the
table of the round constants, for `rounds`, to `x15`, 1024 bytes into the scratch space. -/
def config : List Instr := ([mov .x11 .x7,.subImm .x .x14 .x7 9,.addImm .x .x15 .x19 1024] : List Instr) ++
 rcStore .x15 0
/-- The commitment block absorbed after a permutation, by the permutations
left (`x11`): a full block while more than two are left, the padded tail
before the last, none after it. ML-DSA-87's tail (`x14` is zero) has no words. -/
def absorbNext : Prog isa :=
 .seq (.block [.subImm .x .x13 .x11 1]) (.ite (.zero .x .x13) (.block [])
  (.seq (.block [.subImm .x .x13 .x11 2]) (.ite (.zero .x .x13)
   (.ite (.zero .x .x14) (.block padOnly) (.block tail)) (.block full))))
def epi : List Instr := [mov .x3 .x19] ++ restore ++
 (List.range 4).map (fun i => .ldr .x saved[i]! .x3 (128+8*i))
/-- The permutations, as many as `x11`, one loop iteration each: the first
five also squeeze a mask block. -/
def core : Prog isa :=
 .seq (.block [.movz .x .x12 5 0,.addImm .x .x10 .x19 256])
 (.loop (.seq (rounds .x15) (.seq (.ite (.zero .x .x12) (.block []) (.block squeezeNext))
  (.seq absorbNext (.block [.subImm .x .x11 .x11 1])))) (.nonzero .x .x11))
/-- The commitment: 48 bytes, or 64 for ML-DSA-87 (`x14` is zero). -/
def outputs : Prog isa :=
 .seq (.block ([mov .x2 .x21]++output 48)) (.seq (.ite (.zero .x .x14)
  (.block [.vop (.perm .zip1 .d2 .v25 (vreg 6) (vreg 7)),.strq .v25 .x2 48]) (.block []))
  (.block [.addImm .x .x0 .x19 256,mov .x4 .x20]))
/-- One function for ML-DSA-65 and 87: `x7` is the number of permutations (`permutations`), 7 or 9. -/
def code : Prog isa :=
 .seq (.block (pro ++ config ++ first ++ upperInit ++ ([.addImm .x .x5 .x1 72] : List Instr)))
 (.seq core (.seq outputs
 (.seq (.seq (.block [.movz .x .x1 640 0]) VG.Impl.MlDsa.AArch64.Pack.bitUnpack) (.block epi))))

end VG.Impl.MlDsa.AArch64.Sign.CommitTail
