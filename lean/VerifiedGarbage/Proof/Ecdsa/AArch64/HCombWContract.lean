module
public import VerifiedGarbage.Proof.EcKey.AArch64.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main

import VerifiedGarbage.Proof.Ecdsa.AArch64.HCombWTiming
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
import VerifiedGarbage.Proof.EcKey.AArch64.Verified
import VerifiedGarbage.Proof.Ecdsa.AArch64.HCombWLit
public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
theorem hcombw_sign_a64 (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hcomb : CombCorrect Impl.P256.HCombW.combCfg Impl.P256.HCombW.comb) (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa Impl.P256.HCombW.sign s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := signWith_ok (combCfg_ok hI) hL Impl.P256.HCombW.comb hcomb (pre_of hs)
  -- Named `sign`, so that `lit_decide` reads its literal.
  have he : Exec isa Impl.P256.HCombW.sign s t s' := he
  exact ⟨t, s', he, abiPreserved_ofK he (by lit_decide) hsv, hpost⟩

end VG.Proof.Ecdsa.AArch64

namespace VG.Proof.EcKey.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64
theorem hcombw_pk_a64 (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hcomb : CombCorrect Impl.P256.HCombW.combCfg Impl.P256.HCombW.comb)
    (s : State)
    (hs : pkAArch64.pre s) :
    ∃ t s', Exec isa Impl.P256.HCombW.publicKey s t s' ∧ abiPreserved s s' ∧ pkAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKeyWith_ok (combCfg_ok hI) hL Impl.P256.HCombW.comb hcomb (pre_of hs)
  -- Named `publicKey`, so that `lit_decide` reads its literal.
  have he : Exec isa Impl.P256.HCombW.publicKey s t s' := he
  exact ⟨t, s', he, abiPreserved_ofK he (by lit_decide) hsv, post_of hpost⟩

theorem hcombw_pk_verified_of_comb (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hcomb : CombCorrect Impl.P256.HCombW.combCfg Impl.P256.HCombW.comb) :
    Verified AArch64.target Impl.P256.HCombW.publicKey
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts Impl.P256.HCombW.combCfg.combConsts)) :=
  Verified.of_correct (hcombw_pk_a64 hL hI hcomb) hcombw_pk_ct implies

end VG.Proof.EcKey.AArch64
