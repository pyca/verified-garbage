module

public import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public meta import VerifiedGarbage.Impl.Sm4.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Scrub.AArch64
public meta import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public import VerifiedGarbage.Proof.Sm4.AArch64.CbcVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.CbcVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.CtrFinal
public meta import VerifiedGarbage.Proof.Sm4.AArch64.CtrFinal
public import VerifiedGarbage.Proof.Sm4.AArch64.CtrVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.CtrVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.EcbCall
public meta import VerifiedGarbage.Proof.Sm4.AArch64.EcbCall
public import VerifiedGarbage.Proof.Sm4.AArch64.FbFinalVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.FbFinalVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.FbVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.FbVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.PreparedVerified
public meta import VerifiedGarbage.Proof.Sm4.AArch64.PreparedVerified
public import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Key
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Key
public import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Chained
public meta import VerifiedGarbage.Proof.Sm4.AArch64.Sm4e.Chained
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
import VerifiedGarbage.Proof.Sm4.AArch64.FbFinalLit
meta import VerifiedGarbage.Proof.Sm4.AArch64.FbFinalLit
import VerifiedGarbage.Proof.Sm4.AArch64.FbLit
meta import VerifiedGarbage.Proof.Sm4.AArch64.FbLit
import VerifiedGarbage.Proof.Sm4.AArch64.Lit
meta import VerifiedGarbage.Proof.Sm4.AArch64.Lit
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# SM4's modes on AArch64 return without secret residue

SM4's CBC, CFB128 and OFB functions built on the `SM4E` instruction (`_sm4`)
run in frames of 112 or 224 bytes whose scratch words they zero
(`withStackScratchWiped`). The analysis of the window's bytes (`rtaintG`)
finds every byte of those frames the same in both runs on return, so they
need no clearing of the stack (`noResidue_of_doneG`), only of what they leave
in their registers. The others clear every register they may write, and zero
their 3264 bytes of stack by a loop (`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.Sm4.AArch64.ModesResidue

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64 VG.AArch64.RTaintG

/-- `vg_sm4_cbc_encrypt_chained_sm4`. -/
abbrev cbcEncryptChainedSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cbcEncryptChainedSm4

theorem cbcEncryptChainedSm4Code_verified : Verified AArch64.target cbcEncryptChainedSm4Code (Spec.Sm4.cbcEncryptChainedContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cbcEncryptChained_framed) (by decide)

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_ct_all`), which analyses the code they share once. -/
theorem residue :
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cbcEncryptChainedSm4 (doneG 112 0 []) ∧
    (rtaintG 224).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cbcDecryptChainedSm4 (doneG 224 0 []) ∧
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cfbEncryptSm4 (doneG 112 0 []) ∧
    (rtaintG 224).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cfbDecryptSm4 (doneG 224 0 []) ∧
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cfbEncryptFinalSm4 (doneG 112 0 []) ∧
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.cfbDecryptFinalSm4 (doneG 112 0 []) ∧
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.ofbSm4 (doneG 112 0 []) ∧
    (rtaintG 112).Ends (RTaintB.init, some (0, 0, [])) Impl.Sm4.AArch64.Fn.ofbFinalSm4 (doneG 112 0 []) := by
  taint_decide_ct_all

theorem cbcEncryptChainedSm4Code_noResidue : NoResidue cbcEncryptChainedSm4Code (Spec.Sm4.cbcEncryptChainedContract AArch64.abi 112) 0 :=
  noResidue_of_doneG cbcEncryptChainedSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cbcEncryptChainedApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.1

/-- `vg_sm4_cbc_decrypt_chained_sm4`. -/
abbrev cbcDecryptChainedSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cbcDecryptChainedSm4

theorem cbcDecryptChainedSm4Code_verified : Verified AArch64.target cbcDecryptChainedSm4Code (Spec.Sm4.cbcDecryptChainedContract AArch64.abi 224) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cbcDecryptChained_framed) (by decide)

theorem cbcDecryptChainedSm4Code_noResidue : NoResidue cbcDecryptChainedSm4Code (Spec.Sm4.cbcDecryptChainedContract AArch64.abi 224) 0 :=
  noResidue_of_doneG cbcDecryptChainedSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cbcDecryptChainedApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.1

/-- `vg_sm4_cfb128_encrypt_sm4`. -/
abbrev cfbEncryptSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cfbEncryptSm4

theorem cfbEncryptSm4Code_verified : Verified AArch64.target cfbEncryptSm4Code (Spec.Sm4.cfbEncryptContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cfbEncrypt_framed) (by decide)

theorem cfbEncryptSm4Code_noResidue : NoResidue cfbEncryptSm4Code (Spec.Sm4.cfbEncryptContract AArch64.abi 112) 0 :=
  noResidue_of_doneG cfbEncryptSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cfbEncryptApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.1

/-- `vg_sm4_cfb128_decrypt_sm4`. -/
abbrev cfbDecryptSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cfbDecryptSm4

theorem cfbDecryptSm4Code_verified : Verified AArch64.target cfbDecryptSm4Code (Spec.Sm4.cfbDecryptContract AArch64.abi 224) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cfbDecrypt_framed) (by decide)

theorem cfbDecryptSm4Code_noResidue : NoResidue cfbDecryptSm4Code (Spec.Sm4.cfbDecryptContract AArch64.abi 224) 0 :=
  noResidue_of_doneG cfbDecryptSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cfbDecryptApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.2.1

/-- `vg_sm4_cfb128_encrypt_final_sm4`. -/
abbrev cfbEncryptFinalSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cfbEncryptFinalSm4

theorem cfbEncryptFinalSm4Code_verified : Verified AArch64.target cfbEncryptFinalSm4Code (Spec.Sm4.cfbEncryptFinalContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cfbEncryptFinal_framed) (by decide)

theorem cfbEncryptFinalSm4Code_noResidue : NoResidue cfbEncryptFinalSm4Code (Spec.Sm4.cfbEncryptFinalContract AArch64.abi 112) 0 :=
  noResidue_of_doneG cfbEncryptFinalSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cfbEncryptFinalApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.2.2.1

/-- `vg_sm4_cfb128_decrypt_final_sm4`. -/
abbrev cfbDecryptFinalSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.cfbDecryptFinalSm4

theorem cfbDecryptFinalSm4Code_verified : Verified AArch64.target cfbDecryptFinalSm4Code (Spec.Sm4.cfbDecryptFinalContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.cfbDecryptFinal_framed) (by decide)

theorem cfbDecryptFinalSm4Code_noResidue : NoResidue cfbDecryptFinalSm4Code (Spec.Sm4.cfbDecryptFinalContract AArch64.abi 112) 0 :=
  noResidue_of_doneG cfbDecryptFinalSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.cfbDecryptFinalApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.2.2.2.1

/-- `vg_sm4_ofb_sm4`. -/
abbrev ofbSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.ofbSm4

theorem ofbSm4Code_verified : Verified AArch64.target ofbSm4Code (Spec.Sm4.ofbContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.ofb_framed) (by decide)

theorem ofbSm4Code_noResidue : NoResidue ofbSm4Code (Spec.Sm4.ofbContract AArch64.abi 112) 0 :=
  noResidue_of_doneG ofbSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.ofbApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.2.2.2.2.1

/-- `vg_sm4_ofb_final_sm4`. -/
abbrev ofbFinalSm4Code : Prog isa := Impl.Sm4.AArch64.Fn.ofbFinalSm4

theorem ofbFinalSm4Code_verified : Verified AArch64.target ofbFinalSm4Code (Spec.Sm4.ofbFinalContract AArch64.abi 112) :=
  Clears.Verified.withClears (Proof.Sm4.AArch64.Sm4e.ofbFinal_framed) (by decide)

theorem ofbFinalSm4Code_noResidue : NoResidue ofbFinalSm4Code (Spec.Sm4.ofbFinalContract AArch64.abi 112) 0 :=
  noResidue_of_doneG ofbFinalSm4Code_verified ⟨by decide, by decide, by decide⟩
    (sp_of_pre (sig := Spec.Sm4.ofbFinalApi.sig) (by decide) (by decide) (Nat.le_refl _)) residue.2.2.2.2.2.2.2

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcEncryptChainedSm4
      (Spec.Sm4.cbcEncryptChainedContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cbcEncryptChainedSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcEncryptChainedSm4.framed
      (Spec.Sm4.cbcEncryptChainedContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cbcEncChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcEncryptChained
      (Spec.Sm4.cbcEncryptChainedContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cbcEncryptChained_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.cbcEncChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cbcEncryptChained` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcEncryptChained.framed
      (Spec.Sm4.cbcEncryptChainedContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cbcEncryptChained
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cbcEncChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcDecryptChainedSm4
      (Spec.Sm4.cbcDecryptChainedContract AArch64.abi 224) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cbcDecryptChainedSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcDecryptChainedSm4.framed
      (Spec.Sm4.cbcDecryptChainedContract AArch64.abi (224 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cbcDecChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcDecryptChained
      (Spec.Sm4.cbcDecryptChainedContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cbcDecryptChained_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.cbcDecChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cbcDecryptChained` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cbcDecryptChained.framed
      (Spec.Sm4.cbcDecryptChainedContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cbcDecryptChained
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cbcDecChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptSm4
      (Spec.Sm4.cfbEncryptContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cfbEncryptSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cfbEncryptSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cfbEncryptSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptSm4.framed
      (Spec.Sm4.cfbEncryptContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbEncryptSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cfbEncPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncrypt
      (Spec.Sm4.cfbEncryptContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cfbEncrypt_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.cfbEncPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cfbEncrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncrypt.framed
      (Spec.Sm4.cfbEncryptContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbEncryptCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cfbEncrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cfbEncPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptSm4
      (Spec.Sm4.cfbDecryptContract AArch64.abi 224) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cfbDecryptSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cfbDecryptSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cfbDecryptSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptSm4.framed
      (Spec.Sm4.cfbDecryptContract AArch64.abi (224 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbDecryptSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cfbDecPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecrypt
      (Spec.Sm4.cfbDecryptContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cfbDecrypt_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.cfbDecPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cfbDecrypt` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecrypt.framed
      (Spec.Sm4.cfbDecryptContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbDecryptCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cfbDecrypt
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.cfbDecPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptFinalSm4
      (Spec.Sm4.cfbEncryptFinalContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cfbEncryptFinalSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptFinalSm4.framed
      (Spec.Sm4.cfbEncryptFinalContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptFinal
      (Spec.Sm4.cfbEncryptFinalContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cfbEncryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.encFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cfbEncryptFinal` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbEncryptFinal.framed
      (Spec.Sm4.cfbEncryptFinalContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cfbEncryptFinal
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptFinalSm4
      (Spec.Sm4.cfbDecryptFinalContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `cfbDecryptFinalSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptFinalSm4.framed
      (Spec.Sm4.cfbDecryptFinalContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptFinal
      (Spec.Sm4.cfbDecryptFinalContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.cfbDecryptFinal_framed
    (scrubAllOk_regs (sig := Spec.Sm4.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.decFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `cfbDecryptFinal` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.cfbDecryptFinal.framed
      (Spec.Sm4.cfbDecryptFinalContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.cfbDecryptFinal
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbSm4
      (Spec.Sm4.ofbContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.ofbSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.ofbSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `ofbSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbSm4.framed
      (Spec.Sm4.ofbContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.ofbSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.ofbPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofb
      (Spec.Sm4.ofbContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.ofb_framed
    (scrubAllOk_regs (sig := Spec.Sm4.ofbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Sm4.ofbPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ofb` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofb.framed
      (Spec.Sm4.ofbContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.ofbCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.ofb
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4.ofbPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbFinalSm4Code_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbFinalSm4
      (Spec.Sm4.ofbFinalContract AArch64.abi 112) 0 :=
  ⟨Proof.Sm4.AArch64.ModesResidue.ofbFinalSm4Code_verified,
    Proof.Sm4.AArch64.ModesResidue.ofbFinalSm4Code_noResidue, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

/-- `ofbFinalSm4` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbFinalSm4Code_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbFinalSm4.framed
      (Spec.Sm4.ofbFinalContract AArch64.abi (112 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.ofbFinalSm4Code_scrubbed (by lit_decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbFinal
      (Spec.Sm4.ofbFinalContract AArch64.abi 3264) 0 :=
  verifiedScrubbedOfC Proof.Sm4.AArch64.ofbFinal_framed
    (scrubAllOk_regs (sig := Spec.Sm4.ofbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.ofbFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- `ofbFinal` in its frame, as emitted: its frame record costs 16 bytes of stack. -/
theorem _root_.VG.Proof.Sm4.AArch64.ModesResidue.ofbFinalCode_scrubbed.framed :
    VerifiedScrubbed AArch64.target Impl.Sm4.AArch64.Fn.ofbFinal.framed
      (Spec.Sm4.ofbFinalContract AArch64.abi (3264 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.Sm4.AArch64.ModesResidue.ofbFinalCode_scrubbed
    (by
      unfold Impl.Sm4.AArch64.Fn.ofbFinal
      exact AArch64.noIcall_scrubAllC (by lit_decide))
    (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Sm4.AArch64.ModesResidue
