module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared16.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTextSCT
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
# AES-GCM on x86-64: `stream_encrypt` and `stream_decrypt`, clearing by path

Untrusted: everything here is checked by Lean. `streamEncryptS` and
`streamDecryptS` (the additional data padded in the state) verified as
`streamEncrypt` and `streamDecrypt` are, for the whole-blocks functions `B`
of a key context of either kind (`streamEncryptSB_framed`,
`streamEncryptSPrepared16_framed`). Over callees that clear the registers
before they return (`GcmImpl.wrapC`, `BlkFn.wrapC`), and with that clearing
then moved out of each call (`hoist`, which changes no run), that is the
code that clears the registers only on the paths that call
(`streamEncryptClr`): `streamEncryptClrB_framed`, `streamEncryptClr16_framed`.

`clrAfter v` touches neither memory nor the stack pointer
(`execBlock_clrAfter`). So a call whose body ends with it runs as the call
of the rest of the body followed by it (`exec_swap`), with the same trace:
`hoist` changes no run of the code (`exec_hoist`), and so neither its
contract (`Verified.hoist`) nor what it leaves.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.X86_64

open VG.Impl.AesGcm.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub

/-- What `clrAfter v` leaves. -/
def clrState (v : VecLevel) (s : State) : State := clearedG scratchRegs (clearedV v xregs s)

@[simp] theorem clrState_mem (v : VecLevel) (s : State) : (clrState v s).mem = s.mem := rfl
@[simp] theorem clrState_rd (v : VecLevel) (s : State) : (clrState v s).rd = s.rd := rfl
@[simp] theorem clrState_wr (v : VecLevel) (s : State) : (clrState v s).wr = s.wr := rfl
@[simp] theorem clrState_mxcsr (v : VecLevel) (s : State) : (clrState v s).mxcsr = s.mxcsr := rfl
@[simp] theorem clrState_unknowns (v : VecLevel) (s : State) : (clrState v s).unknowns = s.unknowns := rfl

end VG.X86_64
