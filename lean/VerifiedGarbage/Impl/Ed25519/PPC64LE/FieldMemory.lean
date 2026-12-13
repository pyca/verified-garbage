module

public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Field
public import VerifiedGarbage.Spec.Ed25519

/-! Constants and copies in the field workspace. -/

@[expose] public section

namespace VG.Impl.Ed25519.PPC64LE

open VG.PPC64LE

def constPointOps (p : Spec.Ed25519.Point) : List FieldOp :=
  [.const 0 p.X, .const 1 p.Y, .const 2 p.Z, .const 3 p.T]

def constPoint (p : Spec.Ed25519.Point) : Prog isa := fieldCode (constPointOps p)

/-- Save the accumulator while a batch of powers is prepared. -/
def savePointOps : List FieldOp := [.copy 17 0, .copy 18 1, .copy 19 2, .copy 20 3]

def restorePointOps : List FieldOp := [.copy 0 17, .copy 1 18, .copy 2 19, .copy 3 20]

def copyPointToQOps : List FieldOp := [.copy 4 0, .copy 5 1, .copy 6 2, .copy 7 3]

def savePoint : Prog isa := fieldCode savePointOps

def restorePoint : Prog isa := fieldCode restorePointOps

def copyPointToQ : Prog isa := fieldCode copyPointToQOps

/-- The 704 bytes of the field slots from byte 64 cleared: 22 passes of four stores of the zero
in `r7`, from the top, to `r6 + r8`, the offset `r8` counted down to zero. -/
def initFields : Prog isa :=
  .seq (.block [.li .r7 0, .li .r8 704])
    (.loop (.block [.subi .r8 .r8 32, .add .r9 .r6 .r8, .store .d .r7 .r9 64, .store .d .r7 .r9 72,
      .store .d .r7 .r9 80, .store .d .r7 .r9 88]) (.nonzero .d .r8))

end VG.Impl.Ed25519.PPC64LE
