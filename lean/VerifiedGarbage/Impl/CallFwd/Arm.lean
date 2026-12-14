module

public import VerifiedGarbage.Impl.CallWipe.ArmStack

/-!
# A call with the caller's arguments (ARMv7)

`callFwd k name body` calls the function `name`, whose code is `body`, with
the arguments its caller was given, which take `r0`–`r3` and `k` words of
stack, and returns what it returned, in `r0` and `r1`. Its frames are
`callWipeStack`'s (`Impl.CallWipe.ArmStack`): `push {r4, r5, r6, lr}`, which
keeps the return address that the call changes, and within it a frame of
`allocSize k` bytes that holds a copy of the caller's stack arguments, where
`name` finds them (`copyArgs k 0`, which also loads the first of them into
`r4`, which the pop restores). Every instruction is the same in A32 and
Thumb.
-/

@[expose] public section

namespace VG.Impl.CallFwd.Arm

open VG.Arm
open VG.Impl.CallWipe.ArmStack (allocSize copyArgs)

/-- A call of `name`, whose code is `body`, with the caller's arguments: `k`
words of them on the stack. -/
def callFwd (k : Nat) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push [.r4, .r5, .r6, .lr])
    (.seq (.frame (.alloc (allocSize k)) (.seq (.block (copyArgs k 0)) (.call name body)) (.free (allocSize k)))
      (.block [.ldrSp .lr 12]))
    (.pop .r4 16)

end VG.Impl.CallFwd.Arm
