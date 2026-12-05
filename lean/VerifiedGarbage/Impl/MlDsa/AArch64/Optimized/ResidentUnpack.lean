module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Stream
import VerifiedGarbage.Impl.MlKem.AArch64.Basic
public import VerifiedGarbage.Impl.MlKem.AArch64.Basic

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.ResidentMask.Unpack
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (movImm mov)
open VG.Impl.MlDsa.AArch64.Pack

def vector (r : VReg) (vals : List Nat) : List Instr :=
 movImm .x9 (BitVec.ofNat 64 vals[0]!) ++ ([.vop (.dup .s4 r .x9)] : List Instr) ++
 ((List.range 3).flatMap fun i => movImm .x9 (BitVec.ofNat 64 vals[i+1]!) ++ ([.vop (.ins .s4 r (i+1) .x9)] : List Instr))
/-- `v` in each lane of `r`. -/
def splat (r : VReg) (v : Nat) : List Instr :=
 movImm .x9 (BitVec.ofNat 64 v) ++ ([.vop (.dup .s4 r .x9)] : List Instr)
def byteIndices (r : VReg) (xs : List Nat) : List Instr :=
 let lo := ((List.range 8).map fun i => xs[i]! * 2^(8*i)).foldl (·+·) 0
 let hi := ((List.range 8).map fun i => xs[i+8]! * 2^(8*i)).foldl (·+·) 0
 movImm .x9 (BitVec.ofNat 64 lo) ++ ([.vop (.dup .d2 r .x9)] : List Instr) ++
 movImm .x9 (BitVec.ofNat 64 hi) ++ ([.vop (.ins .d2 r 1 .x9)] : List Instr)

/-! ### Fields of 13, 18 or 20 bits

An iteration decodes 16 fields, the `2d` bytes at `x0`, four at a time. `tbl` gathers the three bytes
that hold each field of a group, from 16 bytes at `off`; multiplying moves the field to the top of its
word, and a shift to the bottom. The coefficient of the field `x` is `b - x`, plus `q` if that is
negative: the smaller of the two, as unsigned numbers. -/

/-- Where the 16 bytes loaded for group `g` start. -/
def off (d g : Nat) : Nat := if d = 13 then (if g < 2 then 0 else 10) else if g = 3 then 2 * d - 16 else g * d / 2

/-- The table that gathers group `g`. -/
def idx (d g : Nat) : List Nat :=
  (List.range 16).map fun k =>
    let o := d * (4 * g + k / 4) / 8 + k % 4
    if k % 4 < 3 ∧ o < 2 * d then o - off d g else 255

/-- The factors that move the fields of group `g` to the top of their words. -/
def fac (d g : Nat) : List Nat := (List.range 4).map fun e => 2 ^ (32 - d - d * (4 * g + e) % 8)

/-- The register with group `g`'s table: the first three are the same for 18 and 20 bits. -/
def tabReg (d g : Nat) : VReg := if d = 13 then [.v16, .v17, .v18, .v19][g]! else if g = 3 then .v17 else .v16

/-- The register with group `g`'s factors: the same for every group for 18 and 20 bits. -/
def facReg (d g : Nat) : VReg := if d = 13 ∧ g % 2 = 1 then .v23 else .v22

def init (d : Nat) : List Instr :=
  (if d = 13 then byteIndices .v16 (idx d 0) ++ byteIndices .v17 (idx d 1) ++ byteIndices .v18 (idx d 2) ++
      byteIndices .v19 (idx d 3) ++ vector .v22 (fac d 0) ++ vector .v23 (fac d 1)
    else byteIndices .v16 (idx d 0) ++ byteIndices .v17 (idx d 3) ++ vector .v22 (fac d 0)) ++
  splat .v20 qNat ++ splat .v21 (2 ^ (d - 1)) ++ ([.movz .x .x11 16 0] : List Instr)

def group (d g : Nat) : List Instr :=
  [.addImm .x .x9 .x0 (off d g), .ldrq .v0 .x9 0, .vop (.tbl .v4 .v0 (tabReg d g)), .vop (.mul .v4 .v4 (facReg d g)),
    .vop (.shift .ushr .s4 .v4 .v4 (32 - d)), .vop (.sub .s4 .v4 .v21 .v4), .vop (.add .s4 .v5 .v4 .v20),
    .vop (.umin .v4 .v4 .v5), .strq .v4 .x4 (16 * g)]

def body (d : Nat) : List Instr :=
  group d 0 ++ group d 1 ++ group d 2 ++ group d 3 ++
    ([.addImm .x .x0 .x0 (2 * d), .addImm .x .x4 .x4 64, .subImm .x .x11 .x11 1] : List Instr)

end VG.Impl.MlDsa.AArch64.Optimized.ResidentMask.Unpack
