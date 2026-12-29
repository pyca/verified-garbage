module

public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-!
# Clearing the stack by a call (AArch64)

`scrubAllS` is `scrubAllC` with the stack zeroed by a call too, of a function
that zeroes the `W` bytes below its stack pointer (`scrubTailLoop`): for a
function whose variants, or which with others, would each hold a copy of that.
-/

-- separate module: `Scrub.lean` is imported by every AArch64 function's code, and this by few.

@[expose] public section

namespace VG.Impl.Scrub.AArch64

open VG.AArch64

/-- A call of `vg_zero_stack_<W>`, which zeroes the `W` bytes below the stack
pointer. The call leaves its return address in `x30`, where the function's own
was, which `x11` keeps: the caller left it in `x30`, so it may stay there. -/
def scrubTailC (W : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x11 .x30 0])
    (.seq (.call s!"vg_zero_stack_{W}" (scrubTailLoop W)) (.block [.addImm .x .x30 .x11 0]))

/-- `scrubAllC` for `64 ≤ W`, with the stack zeroed by a call (`scrubTailC`). -/
def scrubAllS (W rb : Nat) (cl : Clear) (c : Prog isa) : Prog isa :=
  .seq (withRet rb (.seq c (clearCode true cl))) (scrubTailC W)

end VG.Impl.Scrub.AArch64
