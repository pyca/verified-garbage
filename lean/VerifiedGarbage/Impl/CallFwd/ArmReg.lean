module

public import VerifiedGarbage.Impl.CallWipe.Arm

/-!
# A call with the caller's arguments, all in registers (ARMv7)

`callFwdReg r name body` calls the function `name`, whose code is `body`,
with the arguments its caller was given, all in registers, and returns what
it returned, in `r0` and `r1`: `callFwd` (`Impl.CallFwd.Arm`) for a function
without stack arguments. Its frame is `callWipe`'s (`Impl.CallWipe.Arm`),
`push {r4, r5, r6, lr}`, which keeps the return address that the call
changes; `mov r4, r` (`saveArg`) is `callWipe`'s too, so that the call runs
from the state `callWipe`'s does, and the pop restores `r4`. Every
instruction is the same in A32 and Thumb.
-/

@[expose] public section

namespace VG.Impl.CallFwd.ArmReg

open VG.Arm
open VG.Impl.CallWipe.Arm (saveArg)

/-- A call of `name`, whose code is `body`, with the caller's arguments, all
in registers. -/
def callFwdReg (r : Reg) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push [.r4, .r5, .r6, .lr])
    (.seq (.block (saveArg r)) (.seq (.call name body) (.block [.ldrSp .lr 12])))
    (.pop .r4 16)

end VG.Impl.CallFwd.ArmReg
