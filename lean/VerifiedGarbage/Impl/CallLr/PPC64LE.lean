module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# A call in a frame that keeps the link register (PPC64LE)

`callLr name body` calls the function `name`, whose code is `body`, with the
arguments its caller was given, keeping its own return address (the link
register, which the call replaces) in `r0` and a 48-byte frame saving `r0`:
`mflr r0; stdu r1, -48(r1); std r0, 32(r1); bl name; ld r0, 32(r1);
addi r1, r1, 48; mtlr r0`.
-/

@[expose] public section

namespace VG.Impl.CallLr.PPC64LE

open VG.PPC64LE

/-- A call of `name`, whose code is `body`, in a frame that keeps the link
register. -/
def callLr (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.mflr .r0]) (.seq (.frame (.push .r0) (.call name body) (.pop .r0)) (.block [.mtlr .r0]))

end VG.Impl.CallLr.PPC64LE
