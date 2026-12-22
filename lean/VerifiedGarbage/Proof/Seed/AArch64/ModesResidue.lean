module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed -- shake: keep (`calls_framed` of its registrations, whose cleanups the kernel does not evaluate)
public import VerifiedGarbage.Impl.Seed.AArch64.Fn
public meta import VerifiedGarbage.Impl.Seed.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Seed.AArch64.CbcVerified
public meta import VerifiedGarbage.Proof.Seed.AArch64.CbcVerified
public import VerifiedGarbage.Proof.Seed.AArch64.EcbCall
public meta import VerifiedGarbage.Proof.Seed.AArch64.EcbCall
public import VerifiedGarbage.Proof.Seed.AArch64.FbFinalVerified
public meta import VerifiedGarbage.Proof.Seed.AArch64.FbFinalVerified
public import VerifiedGarbage.Proof.Seed.AArch64.FbVerified
public meta import VerifiedGarbage.Proof.Seed.AArch64.FbVerified
public import VerifiedGarbage.Proof.Seed.AArch64.Frame
public meta import VerifiedGarbage.Proof.Seed.AArch64.Frame
public import VerifiedGarbage.Proof.Seed.AArch64.Verified
public meta import VerifiedGarbage.Proof.Seed.AArch64.Verified
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Modes.LocalBlock
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Seed.AArch64.FbFinalLit
meta import VerifiedGarbage.Proof.Seed.AArch64.FbFinalLit
import VerifiedGarbage.Proof.Seed.AArch64.ModesLit
meta import VerifiedGarbage.Proof.Seed.AArch64.ModesLit

/-!
# SEED on AArch64 returns without secret residue

SEED's key expansion and its CBC, CFB128 and OFB functions run in frames of
976 and 1456 bytes. They clear every register they may write, and zero those
bytes by a loop (`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.Seed.AArch64.ModesResidue

open VG VG.AArch64 VG.AArch64.Scrub

/-- `expandKeyCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.expandKeyCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.expandKey.body
      (Spec.Seed.expandKeyContract AArch64.abi 976) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.expandKey_framed
    (scrubAllOk_regs (sig := Spec.Seed.expandKeySig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.expandKeyPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.expandKeyCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.expandKey
      (Spec.Seed.expandKeyContract AArch64.abi (976 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.expandKeyCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.expandKey.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.expandKeyPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cbcEncryptChainedCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cbcEncryptChained.body
      (Spec.Seed.cbcEncryptChainedContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cbcEncryptChained_framed
    (scrubAllOk_regs (sig := Spec.Seed.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.cbcEncChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cbcEncryptChained
      (Spec.Seed.cbcEncryptChainedContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.cbcEncryptChained.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.cbcEncChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cbcDecryptChainedCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cbcDecryptChained.body
      (Spec.Seed.cbcDecryptChainedContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cbcDecryptChained_framed
    (scrubAllOk_regs (sig := Spec.Seed.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.cbcDecChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cbcDecryptChained
      (Spec.Seed.cbcDecryptChainedContract AArch64.abi (1456 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.seedCbcDecrypt_local _)
    Proof.Seed.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed.body
    (AArch64.recordable_scrubOfC (by lit_decide) (by lit_decide)) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbEncryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbEncryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbEncrypt.body
      (Spec.Seed.cfbEncryptContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cfbEncrypt_framed
    (scrubAllOk_regs (sig := Spec.Seed.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.cfbEncPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbEncrypt
      (Spec.Seed.cfbEncryptContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.cfbEncryptCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.cfbEncrypt.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.cfbEncPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbDecryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbDecryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbDecrypt.body
      (Spec.Seed.cfbDecryptContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cfbDecrypt_framed
    (scrubAllOk_regs (sig := Spec.Seed.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.cfbDecPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbDecrypt
      (Spec.Seed.cfbDecryptContract AArch64.abi (1456 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.seedCfbDecrypt_local _)
    Proof.Seed.AArch64.ModesResidue.cfbDecryptCode_scrubbed.body
    (AArch64.recordable_scrubOfC (by lit_decide) (by lit_decide)) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbEncryptFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbEncryptFinal.body
      (Spec.Seed.cfbEncryptFinalContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cfbEncryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Seed.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.encFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbEncryptFinal
      (Spec.Seed.cfbEncryptFinalContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.cfbEncryptFinal.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbDecryptFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbDecryptFinal.body
      (Spec.Seed.cfbDecryptFinalContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.cfbDecryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Seed.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.decFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.cfbDecryptFinal
      (Spec.Seed.cfbDecryptFinalContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.cfbDecryptFinal.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `ofbCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.ofbCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ofb.body
      (Spec.Seed.ofbContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.ofb_framed
    (scrubAllOk_regs (sig := Spec.Seed.ofbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Seed.ofbPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.ofbCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ofb
      (Spec.Seed.ofbContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.ofbCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.ofb.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Seed.ofbPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `ofbFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.ofbFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ofbFinal.body
      (Spec.Seed.ofbFinalContract AArch64.abi 1456) 0 :=
  verifiedScrubbedOfC Proof.Seed.AArch64.ofbFinal_framed
    (scrubAllOk_regs (sig := Spec.Seed.ofbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.ofbFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Seed.AArch64.ModesResidue.ofbFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Seed.AArch64.Fn.ofbFinal
      (Spec.Seed.ofbFinalContract AArch64.abi (1456 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Seed.AArch64.ModesResidue.ofbFinalCode_scrubbed.body
    (by
      unfold Impl.Seed.AArch64.Fn.ofbFinal.body
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Seed.AArch64.ModesResidue
