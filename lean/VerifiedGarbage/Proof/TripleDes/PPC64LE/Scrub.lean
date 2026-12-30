module

public import VerifiedGarbage.Impl.TripleDes.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.TripleDes.Contract
public import VerifiedGarbage.Spec.TripleDes.Cbc
public import VerifiedGarbage.Spec.TripleDes.Cfb
public import VerifiedGarbage.Spec.TripleDes.Cfb8
public import VerifiedGarbage.Spec.TripleDes.CfbFinal
public import VerifiedGarbage.Spec.TripleDes.Ofb
public import VerifiedGarbage.Spec.TripleDes.OfbFinal
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.Bitsliced.Verified
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.FbFinalVerified
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.Frame
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.Key.Verified
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.ModesFrame
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.ModesVerified
import VerifiedGarbage.Proof.TripleDes.Scratch
import VerifiedGarbage.Proof.TripleDes.CbcScratch
import VerifiedGarbage.Proof.TripleDes.FbScratch
import VerifiedGarbage.Proof.Modes.CfbFinalScratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.TripleDes.PPC64LE.FunctionsLit
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# Triple DES on PPC64LE, without secret residue

Key expansion, which has no frames, is followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which
wipes no stack for it. The ECB, CBC, CFB64, CFB8 and OFB functions are proved
with a wipe of their own frame (`withStackScratchWiped`) and emitted without
it, since the shared cleanup after them (`Impl.Scrub.PPC64LE.clearTail`)
zeroes at least the stack their frames use and clears the volatile registers
(`PPC64LE.Scrub.sharedScrubbedUnwiped`). Their postconditions read the memory
on return only within their buffers, by the target-independent lemmas RISC-V's
and x86-64's proofs use (`Proof/TripleDes/RISCV64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.TripleDes.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

theorem expandKeyOut (stack : Nat) : PostOut (Spec.TripleDes.expandKeyContract PPC64LE.abi stack) (Spec.TripleDes.expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.expandKeyPostOut_local _)

theorem cbcEncryptOut (stack : Nat) : PostOut (Spec.TripleDes.cbcEncryptChainedContract PPC64LE.abi stack) (Spec.TripleDes.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cbcEncChainedPostOut_local _)

theorem cfbEncryptOut (stack : Nat) : PostOut (Spec.TripleDes.cfbEncryptContract PPC64LE.abi stack) (Spec.TripleDes.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfbEncPostOut_local _)

theorem cfbEncryptFinalOut (stack : Nat) : PostOut (Spec.TripleDes.cfbEncryptFinalContract PPC64LE.abi stack) (Spec.TripleDes.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _)

theorem cfbDecryptFinalOut (stack : Nat) : PostOut (Spec.TripleDes.cfbDecryptFinalContract PPC64LE.abi stack) (Spec.TripleDes.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _)

theorem cfb8EncryptOut (stack : Nat) : PostOut (Spec.TripleDes.cfb8EncryptContract PPC64LE.abi stack) (Spec.TripleDes.cfb8Sig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfb8EncPostOut_local _)

theorem cfb8DecryptOut (stack : Nat) : PostOut (Spec.TripleDes.cfb8DecryptContract PPC64LE.abi stack) (Spec.TripleDes.cfb8Sig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfb8DecPostOut_local _)

theorem ofbOut (stack : Nat) : PostOut (Spec.TripleDes.ofbContract PPC64LE.abi stack) (Spec.TripleDes.ofbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.ofbPostOut_local _)

theorem ofbFinalOut (stack : Nat) : PostOut (Spec.TripleDes.ofbFinalContract PPC64LE.abi stack) (Spec.TripleDes.ofbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _)

theorem ecbOut (d : Spec.TripleDes.Direction) (stack : Nat) : PostOut (Spec.TripleDes.ecbContract PPC64LE.abi d stack) (Spec.TripleDes.ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.ecbPostOut_local _ d)

theorem cbcDecryptOut (stack : Nat) : PostOut (Spec.TripleDes.cbcDecryptChainedContract PPC64LE.abi stack) (Spec.TripleDes.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cbcDecChainedPostOut_local _)

theorem cfbDecryptOut (stack : Nat) : PostOut (Spec.TripleDes.cfbDecryptContract PPC64LE.abi stack) (Spec.TripleDes.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfbDecPostOut_local _)

/-! ## The functions as emitted -/

/-- `vg_triple_des_expand_key` as emitted (`Impl.TripleDes.PPC64LE.Fn.expandKey`)
meets its contract in constant time and returns without secret residue. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.expandKey
      (Spec.TripleDes.expandKeyContract PPC64LE.abi) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.expandKeyApi) { code := Impl.TripleDes.PPC64LE.Key.expandKey, verified := Proof.TripleDes.PPC64LE.Key.verified }
    0 ⟨true, false, [.r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ (expandKeyOut _)
    (by dsimp only; lit_decide)

/-- `vg_triple_des_ecb_encrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.ecbEncrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem ecbEncrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.ecbEncrypt
      (Spec.TripleDes.ecbContract PPC64LE.abi Spec.TripleDes.Direction.encrypt (1632 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.ecbEncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 1056 .r6 128 Impl.TripleDes.PPC64LE.Bitslice.encrypt
      verified := Proof.TripleDes.PPC64LE.ecb_framed Proof.TripleDes.PPC64LE.Bitsliced.encrypt_verified }
    1632 1056 .r6 128 Impl.TripleDes.PPC64LE.Bitslice.encrypt rfl (ecbOut .encrypt _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_ecb_decrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.ecbDecrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem ecbDecrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.ecbDecrypt
      (Spec.TripleDes.ecbContract PPC64LE.abi Spec.TripleDes.Direction.decrypt (1632 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.ecbDecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 1056 .r6 128 Impl.TripleDes.PPC64LE.Bitslice.decrypt
      verified := Proof.TripleDes.PPC64LE.ecb_framed Proof.TripleDes.PPC64LE.Bitsliced.decrypt_verified }
    1632 1056 .r6 128 Impl.TripleDes.PPC64LE.Bitslice.decrypt rfl (ecbOut .decrypt _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cbc_encrypt_chained` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cbcEncryptChained`) meets its contract in constant
time and returns without secret residue. -/
theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cbcEncryptChained
      (Spec.TripleDes.cbcEncryptChainedContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cbcEncryptChainedApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cbcEncryptChained
      verified := Proof.TripleDes.PPC64LE.cbcEnc_framed Proof.TripleDes.PPC64LE.Modes.cbcEncryptChained_verified }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cbcEncryptChained rfl (cbcEncryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cbc_decrypt_chained` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cbcDecryptChained`) meets its contract in constant
time and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cbcDecryptChained
      (Spec.TripleDes.cbcDecryptChainedContract PPC64LE.abi (1632 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cbcDecryptChainedApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 1632 .r7 200 Impl.TripleDes.PPC64LE.cbcDecryptChained
      verified := Proof.TripleDes.PPC64LE.cbcDec_framed Proof.TripleDes.PPC64LE.Modes.cbcDecryptChained_verified }
    1632 1632 .r7 200 Impl.TripleDes.PPC64LE.cbcDecryptChained rfl (cbcDecryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb64_encrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfbEncrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfbEncrypt
      (Spec.TripleDes.cfbEncryptContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfbEncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cfbEncrypt
      verified := Proof.TripleDes.PPC64LE.cfbEnc_framed Proof.TripleDes.PPC64LE.Modes.cfbEncrypt_verified }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cfbEncrypt rfl (cfbEncryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb64_decrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfbDecrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfbDecrypt
      (Spec.TripleDes.cfbDecryptContract PPC64LE.abi (1632 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfbDecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 1632 .r7 200 Impl.TripleDes.PPC64LE.cfbDecrypt
      verified := Proof.TripleDes.PPC64LE.cfbDec_framed Proof.TripleDes.PPC64LE.Modes.cfbDecrypt_verified }
    1632 1632 .r7 200 Impl.TripleDes.PPC64LE.cfbDecrypt rfl (cfbDecryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb64_encrypt_final` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfbEncryptFinal`) meets its contract in constant
time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfbEncryptFinal
      (Spec.TripleDes.cfbEncryptFinalContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfbEncryptFinalApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cfbEncryptFinal
      verified := Proof.TripleDes.PPC64LE.FbFinal.cfbEncryptFinal_framed }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cfbEncryptFinal rfl (cfbEncryptFinalOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb64_decrypt_final` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfbDecryptFinal`) meets its contract in constant
time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfbDecryptFinal
      (Spec.TripleDes.cfbDecryptFinalContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfbDecryptFinalApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cfbDecryptFinal
      verified := Proof.TripleDes.PPC64LE.FbFinal.cfbDecryptFinal_framed }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cfbDecryptFinal rfl (cfbDecryptFinalOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb8_encrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfb8Encrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem cfb8Encrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfb8Encrypt
      (Spec.TripleDes.cfb8EncryptContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfb8EncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cfb8Encrypt
      verified := Proof.TripleDes.PPC64LE.cfb8Enc_framed Proof.TripleDes.PPC64LE.Modes.cfb8Encrypt_verified }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cfb8Encrypt rfl (cfb8EncryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_cfb8_decrypt` as emitted
(`Impl.TripleDes.PPC64LE.Fn.cfb8Decrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem cfb8Decrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.cfb8Decrypt
      (Spec.TripleDes.cfb8DecryptContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.cfb8DecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.cfb8Decrypt
      verified := Proof.TripleDes.PPC64LE.cfb8Dec_framed Proof.TripleDes.PPC64LE.Modes.cfb8Decrypt_verified }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.cfb8Decrypt rfl (cfb8DecryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_ofb` as emitted (`Impl.TripleDes.PPC64LE.Fn.ofb`) meets its
contract in constant time and returns without secret residue. -/
theorem ofb_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.ofb
      (Spec.TripleDes.ofbContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.ofbApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.ofb
      verified := Proof.TripleDes.PPC64LE.ofb_framed Proof.TripleDes.PPC64LE.Modes.ofb_verified }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.ofb rfl (ofbOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_triple_des_ofb_final` as emitted (`Impl.TripleDes.PPC64LE.Fn.ofbFinal`)
meets its contract in constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.TripleDes.PPC64LE.Fn.ofbFinal
      (Spec.TripleDes.ofbFinalContract PPC64LE.abi (672 + 56)) 0 :=
  sharedScrubbedUnwiped (api := Spec.TripleDes.ofbFinalApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r7 72 Impl.TripleDes.PPC64LE.ofbFinal
      verified := Proof.TripleDes.PPC64LE.FbFinal.ofbFinal_framed }
    672 608 .r7 72 Impl.TripleDes.PPC64LE.ofbFinal rfl (ofbFinalOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

end VG.Proof.TripleDes.PPC64LE.Scrub
