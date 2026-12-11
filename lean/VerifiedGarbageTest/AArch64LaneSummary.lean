module

import VerifiedGarbage.Proof.Framework.AArch64.LaneTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# Summaries that pass a register through (`taint_summary … passing`)

A function that saves a register its callers keep public, writes it, and
restores it writes it, so a frame (`keeping`) cannot keep it public. With
`passing`, the summary is proven from its `pre` joined with the register
public (`N`) and from its `pre` alone (`N.base`): a call where the register
is public uses `N`, and finds it public after; one where it is not uses
`N.base`.
-/

namespace VG.Test.AArch64LaneSummary

open VG VG.AArch64

/-- Saves `x19` in lane 1 of `v16`, writes `x19`, and restores it from the lane. -/
def leaf : Prog isa := .block [.vop (.ins .d2 .v16 1 .x19), .movz .x .x19 7 0, .umov .x .x19 .v16 1]

taint_summary leafSum : LaneTaint.taint (LaneTaint.ofRegs [.x0]) (.call "leaf" leaf)
  keeping (LaneTaint.ofRegs [.x0]) passing (LaneTaint.ofRegs [.x19])

-- `x19` public before the call is public after it: a load through it is allowed (`leafSum`).
example : ∃ h, (LaneTaint.taint.check (LaneTaint.ofRegs [.x0, .x19])
    (.seq (.call "leaf" leaf) (.block [.ldr .x .x1 .x19 0])) h).isSome = true := by
  taint_decide_sum [leafSum]

-- Without `x19` public, `leafSum.base` applies, and `x0` stays public.
example : ∃ h, (LaneTaint.taint.check (LaneTaint.ofRegs [.x0])
    (.seq (.call "leaf" leaf) (.block [.ldr .x .x1 .x0 0])) h).isSome = true := by
  taint_decide_sum [leafSum]

end VG.Test.AArch64LaneSummary
