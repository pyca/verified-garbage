module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed -- shake: keep (`calls_framed` of its registrations, whose cleanups the kernel does not evaluate)
public import VerifiedGarbage.Impl.Camellia.AArch64.Fn
public meta import VerifiedGarbage.Impl.Camellia.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Camellia.AArch64.KeyVerified
public meta import VerifiedGarbage.Proof.Camellia.AArch64.KeyVerified
public import VerifiedGarbage.Proof.Camellia.AArch64.Verified
public meta import VerifiedGarbage.Proof.Camellia.AArch64.Verified
public import VerifiedGarbage.Proof.Camellia.AArch64.CbcVerified
public meta import VerifiedGarbage.Proof.Camellia.AArch64.CbcVerified
public import VerifiedGarbage.Proof.Camellia.AArch64.FbVerified
public meta import VerifiedGarbage.Proof.Camellia.AArch64.FbVerified
public import VerifiedGarbage.Proof.Camellia.AArch64.FbFinalVerified
public meta import VerifiedGarbage.Proof.Camellia.AArch64.FbFinalVerified
public import VerifiedGarbage.Impl.Scrub.AArch64
public meta import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.TCB.AArch64.Residue
public meta import VerifiedGarbage.TCB.AArch64.Residue
public import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Modes.LocalBlock
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.Clears
meta import VerifiedGarbage.Proof.Framework.AArch64.Clears
import VerifiedGarbage.Proof.Camellia.AArch64.Lit
meta import VerifiedGarbage.Proof.Camellia.AArch64.Lit
import VerifiedGarbage.Proof.Camellia.AArch64.FbLit
meta import VerifiedGarbage.Proof.Camellia.AArch64.FbLit
import VerifiedGarbage.Proof.Camellia.AArch64.FbFinalLit
meta import VerifiedGarbage.Proof.Camellia.AArch64.FbFinalLit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# Camellia on AArch64 returns without secret residue

Camellia's key expansion runs in a frame of 160 bytes whose scratch words it
zeroes (`withStackScratchWiped`): the analysis of the window's bytes
(`rtaintG`) finds every byte of it the same in both runs on return, so it
needs no clearing of the stack (`noResidue_of_doneG`), only of what it leaves
in its registers. The ECB, CBC, CFB128 and OFB functions clear every register
they may write, and zero their 3344 bytes of stack by a loop (`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64.Residue

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64 VG.AArch64.RTaintG

/-- `vg_camellia_expand_key`. -/
abbrev expandKeyCode : Prog isa := Impl.Camellia.AArch64.Fn.expandKey.body

theorem expandKeyCode_verified : Verified AArch64.target expandKeyCode (Spec.Camellia.expandKeyContract AArch64.abi 160) :=
  Clears.Verified.withClears expandKey_framed (by decide)

theorem expandKeyCode_noResidue : NoResidue expandKeyCode (Spec.Camellia.expandKeyContract AArch64.abi 160) 0 :=
  noResidue_of_doneG expandKeyCode_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Camellia.expandKeySig) (by decide) (by decide) (Nat.le_refl _)) ⟨_, by taint_decide_ct⟩

/-- `expandKeyCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.Camellia.AArch64.Residue.expandKeyCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.expandKey.body
      (Spec.Camellia.expandKeyContract AArch64.abi 160) 0 :=
  ⟨Proof.Camellia.AArch64.Residue.expandKeyCode_verified,
    Proof.Camellia.AArch64.Residue.expandKeyCode_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Camellia.AArch64.Residue.expandKeyCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.expandKey
      (Spec.Camellia.expandKeyContract AArch64.abi (160 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Camellia.AArch64.Residue.expandKeyCode_scrubbed.body (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Camellia.expandKeyPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 16) (by decide) (by decide) (by decide +kernel) (.inl rfl))

/-! ## The modes

Each returns with every register it may write that the calling convention
does not preserve cleared, and its stack zeroed by a loop (`scrubOfC`). -/

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem ecbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.ecbEncrypt
      (Spec.Camellia.ecbContract AArch64.abi (Proof.Camellia.AArch64.specDir Impl.Camellia.AArch64.Dir.encrypt) (3344 + 16 * 1 + 16)) 0 :=
  have h := recordedOfC (d := 1) .abi .abi (Proof.Modes.camelliaEcb_local _ _) (ecb_framed .encrypt)
    (scrubAllOk_regs (sig := Spec.Camellia.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.ecbPostOut_local _ _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.ecb_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem ecbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.ecbDecrypt
      (Spec.Camellia.ecbContract AArch64.abi (Proof.Camellia.AArch64.specDir Impl.Camellia.AArch64.Dir.decrypt) (3344 + 16 * 1 + 16)) 0 :=
  have h := recordedOfC (d := 1) .abi .abi (Proof.Modes.camelliaEcb_local _ _) (ecb_framed .decrypt)
    (scrubAllOk_regs (sig := Spec.Camellia.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.ecbPostOut_local _ _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.ecb_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cbcEncryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cbcEncryptChained
      (Spec.Camellia.cbcEncryptChainedContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi cbcEncryptChained_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cbcEncChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cbcEncryptChained_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cbcDecryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cbcDecryptChained
      (Spec.Camellia.cbcDecryptChainedContract AArch64.abi (3344 + 16 * 1 + 16)) 0 :=
  have h := recordedOfC (d := 1) .abi .abi (Proof.Modes.camelliaCbcDecrypt_local _) cbcDecryptChained_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cbcDecChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cbcDecryptChained_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cfbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cfbEncrypt
      (Spec.Camellia.cfbEncryptContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi cfbEncrypt_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cfbEncryptPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cfbEncrypt_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cfbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cfbDecrypt
      (Spec.Camellia.cfbDecryptContract AArch64.abi (3344 + 16 * 1 + 16)) 0 :=
  have h := recordedOfC (d := 1) .abi .abi (Proof.Modes.camelliaCfbDecrypt_local _) cfbDecrypt_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cfbDecryptPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cfbDecrypt_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cfbEncryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cfbEncryptFinal
      (Spec.Camellia.cfbEncryptFinalContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi cfbEncryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cfbEncryptFinalPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cfbEncryptFinal_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem cfbDecryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.cfbDecryptFinal
      (Spec.Camellia.cfbDecryptFinalContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi cfbDecryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Camellia.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.cfbDecryptFinalPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.cfbDecryptFinal_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem ofbCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.ofb
      (Spec.Camellia.ofbContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi ofb_framed
    (scrubAllOk_regs (sig := Spec.Camellia.ofbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.ofbPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.ofb_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem ofbFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Camellia.AArch64.Fn.ofbFinal
      (Spec.Camellia.ofbFinalContract AArch64.abi (3344 + 16)) 0 :=
  have h := framedOfC .abi ofbFinal_framed
    (scrubAllOk_regs (sig := Spec.Camellia.ofbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Camellia.ofbFinalPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))
  ⟨Proof.Camellia.ofbFinal_of_sk h.verified, h.noResidue, (fun ty _ h => by cases ty <;> cases h),
    h.fpSafe.of_pre fun _ hs => hs⟩

end VG.Proof.Camellia.AArch64.Residue
