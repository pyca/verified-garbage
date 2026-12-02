module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared16.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.AesGcm.X86_64.VerifiedP
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
import VerifiedGarbage.Proof.Framework.X86_64.ScrubFill
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call

/-!
# AES-GCM on x86-64: the state after clearing the scratch registers

Untrusted: everything here is checked by Lean. `clrState v s` is `s` with
`xmm0`–`xmm15` zeroed at the level `v` (`clearedV`) and the caller-saved
general-purpose registers but `rax` zeroed (`clearedG scratchRegs`): its
`mem`, `rd`, `wr`, `mxcsr` and `unknowns` are `s`'s.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.X86_64

open VG.Impl.AesGcm.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub

/-- `s` with `xregs` zeroed at the level `v` and `scratchRegs` zeroed. -/
def clrState (v : VecLevel) (s : State) : State := clearedG scratchRegs (clearedV v xregs s)

@[simp] theorem clrState_mem (v : VecLevel) (s : State) : (clrState v s).mem = s.mem := rfl
@[simp] theorem clrState_rd (v : VecLevel) (s : State) : (clrState v s).rd = s.rd := rfl
@[simp] theorem clrState_wr (v : VecLevel) (s : State) : (clrState v s).wr = s.wr := rfl
@[simp] theorem clrState_mxcsr (v : VecLevel) (s : State) : (clrState v s).mxcsr = s.mxcsr := rfl
@[simp] theorem clrState_unknowns (v : VecLevel) (s : State) : (clrState v s).unknowns = s.unknowns := rfl

end VG.X86_64
