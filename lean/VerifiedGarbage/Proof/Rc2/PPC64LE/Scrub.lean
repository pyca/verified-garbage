module

public import VerifiedGarbage.Impl.Rc2.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Rc2.Contract
public import VerifiedGarbage.Proof.Rc2.PPC64LE.Stream.Frame
public import VerifiedGarbage.Proof.Rc2.PPC64LE.Cbc.Chained
import VerifiedGarbage.Proof.Rc2.Scratch
import VerifiedGarbage.Proof.Rc2.CbcScratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# RC2 on PPC64LE, without secret residue

`vg_rc2_cbc_init` and the two chained CBC functions are proved with a wipe of
their own frame (`withStackScratchWiped`) and emitted without it, since the
shared cleanup after them (`Impl.Scrub.PPC64LE.clearTail`) zeroes at least the
stack their frames use and clears the volatile registers
(`PPC64LE.Scrub.sharedScrubbedUnwiped`). Their postconditions read the memory
on return only within their buffers, by the target-independent lemmas RISC-V's
proofs use (`Proof/Rc2/RISCV64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.Rc2.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

theorem cbcInitOut (stack : Nat) : PostOut (Spec.Rc2.cbcInitContract PPC64LE.abi stack) (Spec.Rc2.cbcInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcInitPostOut_local _)

theorem cbcEncryptChainedOut (stack : Nat) : PostOut (Spec.Rc2.cbcEncryptChainedContract PPC64LE.abi stack) (Spec.Rc2.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcEncChainedPostOut_local (pb := 64))

theorem cbcDecryptChainedOut (stack : Nat) : PostOut (Spec.Rc2.cbcDecryptChainedContract PPC64LE.abi stack) (Spec.Rc2.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcDecChainedPostOut_local (pb := 64))

/-! ## The functions as emitted -/

/-- `vg_rc2_cbc_init` as emitted (`Impl.Rc2.PPC64LE.Fn.cbcInit`) meets its
contract in constant time and returns without secret residue. -/
theorem cbcInit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rc2.PPC64LE.Fn.cbcInit
      (Spec.Rc2.cbcInitContract PPC64LE.abi (672 + 56)) 32 :=
  sharedScrubbedUnwiped (api := Spec.Rc2.cbcInitApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r9 72 Impl.Rc2.PPC64LE.Stream.init
      verified := Proof.Rc2.PPC64LE.Stream.init_framed }
    672 608 .r9 72 Impl.Rc2.PPC64LE.Stream.init rfl
    (cbcInitOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_rc2_cbc_encrypt_chained` as emitted
(`Impl.Rc2.PPC64LE.Fn.cbcEncryptChained`) meets its contract in constant time
and returns without secret residue. -/
theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rc2.PPC64LE.Fn.cbcEncryptChained
      (Spec.Rc2.cbcEncryptChainedContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.Rc2.cbcEncryptChainedApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.encrypt
      verified := Proof.Rc2.PPC64LE.Cbc.encryptChained_framed }
    672 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.encrypt rfl
    (cbcEncryptChainedOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_rc2_cbc_decrypt_chained` as emitted
(`Impl.Rc2.PPC64LE.Fn.cbcDecryptChained`) meets its contract in constant time
and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Rc2.PPC64LE.Fn.cbcDecryptChained
      (Spec.Rc2.cbcDecryptChainedContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.Rc2.cbcDecryptChainedApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.decrypt
      verified := Proof.Rc2.PPC64LE.Cbc.decryptChained_framed }
    672 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.decrypt rfl
    (cbcDecryptChainedOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

end VG.Proof.Rc2.PPC64LE.Scrub
