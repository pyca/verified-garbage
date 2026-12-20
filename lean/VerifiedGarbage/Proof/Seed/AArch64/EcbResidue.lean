module

public import VerifiedGarbage.Impl.Seed.AArch64.Fn
public meta import VerifiedGarbage.Impl.Seed.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Seed.AArch64.EcbCall
public meta import VerifiedGarbage.Proof.Seed.AArch64.EcbCall
public import VerifiedGarbage.Proof.Seed.AArch64.Frame
public meta import VerifiedGarbage.Proof.Seed.AArch64.Frame
public import VerifiedGarbage.Proof.Seed.AArch64.Verified
public meta import VerifiedGarbage.Proof.Seed.AArch64.Verified
import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Seed.AArch64.ModesLit
meta import VerifiedGarbage.Proof.Seed.AArch64.ModesLit

/-!
# SEED-ECB on AArch64 returns without secret residue

`vg_seed_ecb_encrypt` and `vg_seed_ecb_decrypt` run in a frame of 1456 bytes,
and call a block function whose own frame of 16 lies below it. They clear every
register they may write, and zero the 1472 bytes by a loop (`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.Seed.AArch64.EcbResidue

open VG VG.AArch64 VG.AArch64.Scrub

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.EcbResidue.ecbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ecbEncrypt
      (Spec.Seed.ecbContract AArch64.abi Spec.Seed.Direction.encrypt 1472) 0 :=
  verifiedScrubbedOfC (Proof.Seed.AArch64.ecbFew_framed .encrypt)
    (scrubAllOk_regs (sig := Spec.Seed.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.ecbPostOut_local _ .encrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ecbEncrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Seed.AArch64.EcbResidue.ecbEncryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ecbEncrypt.framed
      (Spec.Seed.ecbContract AArch64.abi Spec.Seed.Direction.encrypt (1472 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.EcbResidue.ecbEncryptCode_scrubbed
    (by
      unfold Impl.Seed.AArch64.Fn.ecbEncrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.EcbResidue.ecbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ecbDecrypt
      (Spec.Seed.ecbContract AArch64.abi Spec.Seed.Direction.decrypt 1472) 0 :=
  verifiedScrubbedOfC (Proof.Seed.AArch64.ecbFew_framed .decrypt)
    (scrubAllOk_regs (sig := Spec.Seed.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.ecbPostOut_local _ .decrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ecbDecrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Seed.AArch64.EcbResidue.ecbDecryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ecbDecrypt.framed
      (Spec.Seed.ecbContract AArch64.abi Spec.Seed.Direction.decrypt (1472 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.EcbResidue.ecbDecryptCode_scrubbed
    (by
      unfold Impl.Seed.AArch64.Fn.ecbDecrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Seed.AArch64.EcbResidue
