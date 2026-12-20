module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# A function with a frame record (AArch64)

`framed c` runs `c` in a frame that holds the function's frame record
(AAPCS64 6.4.6): `stp x29, x30, [sp, #-16]!`, `mov x29, sp`, `c`,
`ldp x29, x30, [sp], #16`. So while `c` runs, the frame pointer leads a
profiler to the function's caller.
-/

@[expose] public section

namespace VG.Impl.Frame.AArch64

open VG.AArch64

/-- `c`, in a frame of 16 bytes that holds its frame record. -/
def framed (c : Prog isa) : Prog isa :=
  .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16)

end VG.Impl.Frame.AArch64
