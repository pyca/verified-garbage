module

public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Sm4.X86.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
public import VerifiedGarbage.Impl.Sm4.X86.AesNiWideFn
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Sm4.X86.Scrub
public import VerifiedGarbage.Proof.Sm4.X86.AesNiWideModes
import VerifiedGarbage.Proof.Sm4.X86.AesNiWideLit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.ScrubSel
meta import VerifiedGarbage.Impl.Sm4.X86.AesNiWideFn
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Sm4.X86.Scrub
meta import VerifiedGarbage.Proof.Sm4.X86.AesNiWideModes
meta import VerifiedGarbage.Proof.Sm4.X86.AesNiWideLit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# SM4's wide modes by the AES S-box on x86 (32-bit), without secret residue

The functions as emitted (`Impl.Sm4.X86.AesNiWide.Fn`): each runs with its
working space in a frame on the stack, which it wipes, then zeroes, of the
760 bytes of stack its contract reserves below `esp`, the seven doublewords
that the residue analysis (`X86.rtaint`) finds it may leave different in two
runs, the header of that frame and its last doubleword, clears the registers a callee may change,
and returns without secret residue (`X86.Scrub.verifiedScrubbedSel`, the
kernel evaluating the analysis of the code with its cleanup:
`taint_decide_ct`). Their postconditions read the memory on return only
within their buffers (`Proof/Sm4/X86/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.Sm4.X86.AesNiWide.Scrub

open VG.X86 VG.X86.Scrub
open VG.Proof.Sm4.X86.Scrub (cbcDecryptOut cfbDecryptOut ctrOut)

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_ct_all`), which analyses the code they share once. -/
theorem residue :
    rtaint.Ends (RTaint.init 760 0) Impl.Sm4.X86.AesNiWide.Fn.cbcDecryptChainedBody (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 760 0) Impl.Sm4.X86.AesNiWide.Fn.cfbDecryptBody (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 760 0) Impl.Sm4.X86.AesNiWide.Fn.ctrBody (RTaint.done 0) := by
  taint_decide_ct_all

/-- `Spec.Sm4.cbcDecryptChainedApi` as emitted (`Impl.Sm4.X86.AesNiWide.Fn.cbcDecryptChained`) meets its contract in constant
time and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed X86.target Impl.Sm4.X86.AesNiWide.Fn.cbcDecryptChained (Spec.Sm4.cbcDecryptChainedContract X86.abi (760 + 32)) 0 :=
  framedWipedOf cbcDecryptChained_local (by x86_frame_sat) <|
    verifiedScrubbedSel (api := Spec.Sm4.cbcDecryptChainedApi) (W := 760)
      { code := Impl.StackScratch.X86.withStackScratchWiped 756 4 182 Impl.Sm4.X86.AesNiWide.cbcDecryptChained
        verified := Proof.Sm4.X86.AesNiWide.Modes.cbcDecryptChained_framed }
      Impl.Sm4.X86.AesNiWide.Fn.modeWords (cbcDecryptOut _) (by decide) residue.1

/-- `Spec.Sm4.cfbDecryptApi` as emitted (`Impl.Sm4.X86.AesNiWide.Fn.cfbDecrypt`) meets its contract in constant
time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed X86.target Impl.Sm4.X86.AesNiWide.Fn.cfbDecrypt (Spec.Sm4.cfbDecryptContract X86.abi (760 + 32)) 0 :=
  framedWipedOf cfbDecrypt_local (by x86_frame_sat) <|
    verifiedScrubbedSel (api := Spec.Sm4.cfbDecryptApi) (W := 760)
      { code := Impl.StackScratch.X86.withStackScratchWiped 756 4 182 Impl.Sm4.X86.AesNiWide.cfbDecrypt
        verified := Proof.Sm4.X86.AesNiWide.Modes.cfbDecrypt_framed }
      Impl.Sm4.X86.AesNiWide.Fn.modeWords (cfbDecryptOut _) (by decide) residue.2.1

/-- `Spec.Sm4.ctrApi` as emitted (`Impl.Sm4.X86.AesNiWide.Fn.ctr`) meets its contract in constant
time and returns without secret residue. -/
theorem ctr_scrubbed :
    VerifiedScrubbed X86.target Impl.Sm4.X86.AesNiWide.Fn.ctr (Spec.Sm4.ctrContract X86.abi (760 + 32)) 0 :=
  framedWipedOf ctr_local (by x86_frame_sat) <|
    verifiedScrubbedSel (api := Spec.Sm4.ctrApi) (W := 760)
      { code := Impl.StackScratch.X86.withStackScratchWiped 756 4 182 Impl.Sm4.X86.AesNiWide.ctr
        verified := Proof.Sm4.X86.AesNiWide.Modes.ctr_framed }
      Impl.Sm4.X86.AesNiWide.Fn.modeWords (ctrOut _) (by decide) residue.2.2

/-- `Spec.Sm4.ctrApi`'s function as emitted, as `vg_sm4_ctr_final` calls it:
on its contract with the 1548 bytes of stack that call leaves it
(`Proof.Sm4.X86.CtrFinal.calleeK`). -/
theorem ctr_fnK :
    Verified X86.target Impl.Sm4.X86.AesNiWide.Fn.ctr (Spec.Sm4.ctrContract X86.abi 1548) :=
  verified_framedWiped ctr_local (W := 1516) (by x86_frame_sat) <| Verified.scrubSel ScrubAbi.plain Proof.Sm4.X86.AesNiWide.Modes.ctr_framedK (by decide) (by decide)
    (by decide) rfl (postOut_of_local ScrubAbi.plain (Proof.Sm4.ctrPostOut_local _))

end VG.Proof.Sm4.X86.AesNiWide.Scrub
