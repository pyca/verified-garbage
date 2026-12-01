module

public import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public meta import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Scrub.AArch64
public meta import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public import VerifiedGarbage.Proof.Sm4.AArch64.CtrFinal
public meta import VerifiedGarbage.Proof.Sm4.AArch64.CtrFinal
public import VerifiedGarbage.Proof.Sm4.AArch64.CtrVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.CtrVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.EcbCall
public meta import VerifiedGarbage.Proof.Sm4.AArch64.EcbCall
public import VerifiedGarbage.Proof.Sm4.AArch64.PreparedVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.PreparedVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Key
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Key
public import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Ecb
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Ecb
public import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Key
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Key
public import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Modes
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Modes
public import VerifiedGarbage.Proof.Variants.Sm4Ctr.AArch64
public meta import VerifiedGarbage.Proof.Variants.Sm4Ctr.AArch64
public import VerifiedGarbage.TCB.AArch64.Residue
public meta import VerifiedGarbage.TCB.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.Clears
meta import VerifiedGarbage.Proof.Framework.AArch64.Clears
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Sm4.AArch64.Lit
meta import VerifiedGarbage.Proof.Sm4.AArch64.Lit
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# SM4-ECB on AArch64 returns without secret residue

`vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt` run in a frame of 3264 bytes
whose scratch words they zero (`withStackScratchWiped`). The analysis of the
window's bytes (`rtaintG`) finds every byte of that frame the same in both
runs on return, so they need no clearing of the stack (`noResidue_of_doneG`),
only of what they leave in their registers.
-/

@[expose] public section

namespace VG.Proof.Sm4.AArch64.EcbResidue

open VG VG.AArch64 VG.Impl.Scrub.AArch64 VG.AArch64.RTaintG

theorem ecbEncrypt_verified :
    Verified AArch64.target Impl.Sm4.AArch64.Fn.ecbEncrypt (Spec.Sm4.ecbContract AArch64.abi .encrypt 3264) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.ecbFew_framed .encrypt) (by decide)

theorem ecbDecrypt_verified :
    Verified AArch64.target Impl.Sm4.AArch64.Fn.ecbDecrypt (Spec.Sm4.ecbContract AArch64.abi .decrypt 3264) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.ecbFew_framed .decrypt) (by decide)

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_ct_all`), which analyses the code they share once. -/
theorem residue :
    (rtaintG 3264).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.ecbEncrypt (doneG 3264 0 []) ∧
    (rtaintG 3264).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.ecbDecrypt (doneG 3264 0 []) := by
  taint_decide_ct_all

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbEncrypt
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.encrypt 3264) 0 :=
  ⟨ecbEncrypt_verified, noResidue_of_doneG ecbEncrypt_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.ecbEncryptApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.1,
    fun ty _ h => by cases ty <;> cases h⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbDecrypt
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.decrypt 3264) 0 :=
  ⟨ecbDecrypt_verified, noResidue_of_doneG ecbDecrypt_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.ecbDecryptApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2,
    fun ty _ h => by cases ty <;> cases h⟩

end VG.Proof.Sm4.AArch64.EcbResidue
