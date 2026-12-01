module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Calls that keep the link in `x11`, on AArch64

A function that saves no link calls an internal function `n`, whose code is
`c`, with its own link kept in `x11`, which `c` does not write.
-/

@[expose] public section

namespace VG.Impl.KeepCall.AArch64

open VG.AArch64

/-- `mov x11, x30; bl n; mov x30, x11`. -/
def keepCall (n : String) (c : Prog isa) : Prog isa :=
  .seq (.block [.addImm .x .x11 .x30 0]) (.seq (.call n c) (.block [.addImm .x .x30 .x11 0]))

end VG.Impl.KeepCall.AArch64
