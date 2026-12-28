module

public import VerifiedGarbage.TCB.AArch64.Isa

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64
open VG VG.AArch64

/-- Keep the outer return link in a lane of `v`, which the called body, and what it calls, do not write. -/
def callDigits (name : String) (body : Prog isa) (v : VReg := .v30) : Prog isa :=
  .seq (.block [.vop (.ins .d2 v 1 .x30)])
    (.seq (.call name body) (.block [.umov .x .x30 v 1]))

end VG.Impl.Ecdsa.Verify.AArch64
