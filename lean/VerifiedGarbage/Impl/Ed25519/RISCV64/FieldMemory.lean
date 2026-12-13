module

public import VerifiedGarbage.Impl.Ed25519.RISCV64.Field
public import VerifiedGarbage.Spec.Ed25519

/-! Constants and copies in the field workspace, as on PPC64LE
(`Impl/Ed25519/PPC64LE/FieldMemory.lean`). -/

@[expose] public section

namespace VG.Impl.Ed25519.RISCV64

open VG.RISCV64
open VG.Impl.X25519.RISCV64 (storeN)

def constPointOps (p : Spec.Ed25519.Point) : List FieldOp :=
  [.const 0 p.X, .const 1 p.Y, .const 2 p.Z, .const 3 p.T]

def constPoint (p : Spec.Ed25519.Point) : Prog isa := fieldCode (constPointOps p)

/-- Save the accumulator while a batch of powers is prepared. -/
def savePointOps : List FieldOp := [.copy 17 0, .copy 18 1, .copy 19 2, .copy 20 3]

def restorePointOps : List FieldOp := [.copy 0 17, .copy 1 18, .copy 2 19, .copy 3 20]

def restorePoint : Prog isa := fieldCode restorePointOps

/-- The 704 bytes of the field slots from byte 64 cleared: 22 passes of four stores of the zero
in `a4`, from the top, through the pointer in `a5`, which ends at `a3`. -/
def initFields : Prog isa :=
  .seq (.block [.li .a4 0, .addi .a5 .a3 704])
    (.loop (.block [.addi .a5 .a5 (-32), .store .d .a4 .a5 64, .store .d .a4 .a5 72, .store .d .a4 .a5 80,
      .store .d .a4 .a5 88]) (.ne .a5 .a3))

end VG.Impl.Ed25519.RISCV64
