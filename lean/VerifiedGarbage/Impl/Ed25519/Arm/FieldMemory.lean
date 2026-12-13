module

public import VerifiedGarbage.Impl.Ed25519.Arm.Field
public import VerifiedGarbage.Spec.Ed25519

/-! Constants and copies in the field workspace. -/

@[expose] public section

namespace VG.Impl.Ed25519.Arm

open VG.Arm

def constPointOps (p : Spec.Ed25519.Point) : List FieldOp :=
  [.const 0 p.X, .const 1 p.Y, .const 2 p.Z, .const 3 p.T]

def constPoint (p : Spec.Ed25519.Point) : Prog isa := fieldCode false (constPointOps p)

/-- Save the accumulator while a batch of powers is prepared. -/
def savePointOps : List FieldOp := [.copy 17 0, .copy 18 1, .copy 19 2, .copy 20 3]

def restorePointOps : List FieldOp := [.copy 0 17, .copy 1 18, .copy 2 19, .copy 3 20]

def copyPointToQOps : List FieldOp := [.copy 4 0, .copy 5 1, .copy 6 2, .copy 7 3]

def savePoint : Prog isa := fieldCode false savePointOps

def restorePoint : Prog isa := fieldCode false restorePointOps

def copyPointToQ : Prog isa := fieldCode false copyPointToQOps

/-- Initialize every working field limb to zero: the 352 words from byte 64, four a pass from the
pointer in `r2`, 88 passes counted by `r1`. -/
def initFields : Prog isa :=
  .seq (.block [.mov .r3 (.imm 0), .dp .add .r2 .r0 (.imm 64), .mov .r1 (.imm 88)])
    (.loop (.block [.str .r3 .r2 0, .str .r3 .r2 4, .str .r3 .r2 8, .str .r3 .r2 12,
      .dp .add .r2 .r2 (.imm 16), .subs .r1 .r1 (.imm 1)]) .ne)

end VG.Impl.Ed25519.Arm
