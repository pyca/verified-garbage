module
public import VerifiedGarbage.Impl.EcKey.P256.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.AArch64.Lit
public import VerifiedGarbage.Proof.Ecdsa.AArch64.HCombWLit
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdsa.P256

import VerifiedGarbage.Proof.Ecdsa.AArch64.HCombWContract
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWProduction
import VerifiedGarbage.Proof.Weierstrass.HambTop
import VerifiedGarbage.Proof.P256.HComb6
import VerifiedGarbage.Proof.P256.Order
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase

/-! # P-256's woven comb on AArch64: `[k]G`, and public keys

The comb (`Impl.P256.HCombW.combBody`) is `CombW.comb` of two rounds of 21 full combs of 6 teeth
and a top comb of 2 over `Impl.P256.hcomb6`, checked by `Proof.P256.hcomb6Rows` (`combW_ok`),
its last addition of distinct points for every `k < n` (`safe62_of_checks`); its woven
addition's code is checked here by evaluation (`hcombw_checks`). -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Impl.P256.HCombW (combCfg)

/-- The woven addition's code: its addition scalar code storing within the working space,
writing no vector register nor `x30`, woven with a selection that reads only the table. -/
theorem hcombw_checks : HWChecks Impl.P256.HCombW.K 8192 Impl.P256.HCombW.mixed := by
  refine ⟨by decide, by decide, ?_, by decide +kernel, ?_, ?_⟩
  · rw [Impl.P256.HCombW.mixed_lit]; decide +kernel
  · rw [Impl.P256.HCombW.mixed_lit]; decide +kernel
  · rw [Impl.P256.HCombW.mixed_lit]; decide +kernel

/-- The negations of the entries write no vector register. -/
theorem hcombw_negv : ∀ i < 2, (Impl.P256.HCombW.K.hnegY 2 i).all (fun x => (vdstOf x).isNone) = true := by
  decide

/-- The comb's facts: its table checked by `Proof.P256.hcomb6Rows`, and its last addition of
distinct points for every `k < n` (`safe62_of_checks`). -/
private theorem combZOk (hC : Law Spec.P256.curve) :
    CombZOk combCfg 21 2 (ptN Spec.P256.curve Proof.P256.hcomb6P) where
  len := by decide
  hamb := hambOk_of_gRows (Proof.P256.hcomb6Rows hC) (nf := 21) (w := 6) (by decide) (by decide)
  top := hRows_top hC (Proof.P256.hcomb6Rows hC) (nf := 21) (b := 126) (t := 2) (by decide) (by decide)
  tb := by decide
  nfb := by decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.P256.n_prime
  safe := by
    rw [show Impl.Ecdsa.AArch64.CombZ.c0 combCfg 21 2 =
      13479973330436769029640167161636514720752401848517662473422308797783 by decide +kernel]
    exact safe62_of_checks (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The woven comb satisfies the scalar-multiplication interface. -/
theorem hcombw_body_correct (hL : Law Spec.P256.curve) (hI : InvSounds) :
    CombCorrect combCfg Impl.P256.HCombW.combBody := by
  unfold Impl.P256.HCombW.combBody Impl.P256.HCombW.madd
  exact combW_ok (combCfg_ok hI).toBaseCfgOk hL (combZOk hL) (by decide)
    (Forward.HCombW.compiler_correct (by decide)) Impl.P256.HCombW.program_mixed hcombw_checks hcombw_negv
    ((Forward.HCombW.compiler_correct (by decide)).on _ _) (fun _ h => absurd h List.not_mem_nil)

/-- So does a call of `vg_p256_comb` (`combCorrect_call`). -/
theorem hcombw_comb_correct (hL : Law Spec.P256.curve) (hI : InvSounds) :
    CombCorrect combCfg Impl.P256.HCombW.comb :=
  combCorrect_call (hcombw_body_correct hL hI) (by lit_decide)

end VG.Proof.Ecdsa.AArch64

namespace VG.Proof.EcKey.AArch64
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

theorem hcombw_pk_verified (hL : Law Spec.P256.curve) (hI : InvSounds) :
    Verified AArch64.target Impl.P256.HCombW.publicKey
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts Impl.P256.HCombW.combCfg.combConsts)) :=
  hcombw_pk_verified_of_comb hL hI (Ecdsa.AArch64.hcombw_comb_correct hL hI)

/-- `hcombw_pk_scrubbed`, before the function is put in its frame. -/
theorem hcombw_pk_scrubbed.body (hL : Law Spec.P256.curve) (hI : InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyP256.body
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts Impl.P256.HCombW.combCfg.combConsts)) 32 :=
  AArch64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P256.publicKeyApi)
    { code := Impl.P256.HCombW.publicKey, verified := hcombw_pk_verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.publicKeyOk_consts _ _ _) (by dsimp only; lit_decide)

/-- `vg_ec_p256_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.publicKeyP256`), meets its contract in constant time and
returns without secret residue. -/
theorem hcombw_pk_scrubbed (hL : Law Spec.P256.curve) (hI : InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyP256
      (Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts Impl.P256.HCombW.combCfg.combConsts) (16 * 1 + 16)) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.EcKey.P256.inst.publicKeyContract (AArch64.abi.withConsts Impl.P256.HCombW.combCfg.combConsts) n)
    (.withConsts .abi _) (.withConsts .abi _) (Proof.EcKey.publicKey_local Spec.EcKey.P256.inst _)
    (hcombw_pk_scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (AArch64.tablesOk_one VG.Proof.Ecdsa.AArch64.p256_combWords_length (by decide)) trivial)

end VG.Proof.EcKey.AArch64
