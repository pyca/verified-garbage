module

public import VerifiedGarbage.Impl.Modes.Arm.Seq

/-!
# A block cipher's ECB function as a call of its core that takes a working space, on ARMv7

`c.wrapS`: `Core.wrap` (`Wrap.lean`) for a core that takes its working
space as its stack argument (`c.stackScratch ≠ 0`), as CAST5's does. The
public ECB function has that argument at `[sp]` too; the call pushes it
(`ldr r12, [sp]`, then `push {r12, lr}`, as the modes call the core,
`Core.callStep`), so that the core finds it at `[sp]`, and the return
address is reloaded from the frame (`ldr lr, [sp, #4]`) before the pop. The
public ECB function is this, so that the core's code, which the modes call
too, is in the crate once. Every instruction is the same in A32 and Thumb.
-/

@[expose] public section

namespace VG.Impl.Modes.Arm

open VG.Arm

/-- A call of `c`'s code, under its name, with its stack argument pushed. -/
def Core.wrapS (c : Core) : Prog isa :=
  .seq (.block [.ldrSp .r12 0])
    (.frame (.push [.r12, .lr]) (.seq (.call c.name c.code) (.block [.ldrSp .lr 4])) (.pop .r12 8))

end VG.Impl.Modes.Arm
