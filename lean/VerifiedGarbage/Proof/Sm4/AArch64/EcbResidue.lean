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
import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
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

`vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt` run in a frame of 3264 bytes.
They clear every register they may write, and zero those bytes by a loop
(`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.Sm4.AArch64.EcbResidue

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbEncrypt
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.encrypt 3264) 0 :=
  verifiedScrubbedOfC (Proof.Sm4.AArch64.ecbFew_framed .encrypt)
    (scrubAllOk_regs (sig := Spec.Sm4.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.ecbPostOut_local _ .encrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ecbEncrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbEncryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbEncrypt.framed
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.encrypt (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.EcbResidue.ecbEncryptCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.ecbEncrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbDecrypt
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.decrypt 3264) 0 :=
  verifiedScrubbedOfC (Proof.Sm4.AArch64.ecbFew_framed .decrypt)
    (scrubAllOk_regs (sig := Spec.Sm4.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.ecbPostOut_local _ .decrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ecbDecrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.EcbResidue.ecbDecryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ecbDecrypt.framed
      (Spec.Sm4.ecbContract AArch64.abi Spec.Sm4.Direction.decrypt (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.EcbResidue.ecbDecryptCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.ecbDecrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Sm4.AArch64.EcbResidue
