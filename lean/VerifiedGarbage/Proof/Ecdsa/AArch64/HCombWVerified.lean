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
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoopW
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWProduction
import VerifiedGarbage.Proof.P256.HCombS
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.P256.Order
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase

/-! # P-256's woven comb on AArch64: `[k]G`, and public keys

The comb (`Impl.P256.HCombW.combBody`) is `CombLW.comb` of 4 rounds of 11 combs of 6 teeth over
`Impl.P256.hcombS`, checked by `Proof.P256.hcombSOk` (`combLW_ok`), its additions of distinct
points for every `k < n` (`Proof.P256.hcombSSafe`); its woven addition's code is checked here by evaluation (`hcombw_checks`). -/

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

/-- The comb's facts: its table checked by `Proof.P256.hcombSOk`, and every addition by
`Proof.P256.hcombSSafe`. -/
private theorem combLOk (hC : Law Spec.P256.curve) :
    CombLOk combCfg 6 11 4 5 256 (ptN Spec.P256.curve Proof.P256.hcomb2P) where
  hamb := Proof.P256.hcombSOk hC
  w49 := by decide
  nc1 := by decide
  st1 := by decide
  sum := by decide
  ws := by decide
  N := by decide
  fit := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  quiet := by unfold Quiet; decide +kernel
  npr := Proof.P256.n_prime
  safe := Proof.P256.hcombSSafe

/-- The doubling's and the conversion's field programs, whose products are calls. -/
theorem ar_correct : FieldCompilerCorrect Impl.P256.HCombW.ar 8192 :=
  fun _ _ _ _ _ hL hAl hm ops _ _ _ hI hS hLo hR => fprogL_ok (by decide) hL hAl hm ops hI hS hLo hR

/-- The woven comb satisfies the scalar-multiplication interface. -/
theorem hcombw_body_correct (hL : Law Spec.P256.curve) (hI : InvSounds) :
    CombCorrect combCfg Impl.P256.HCombW.combBody := by
  unfold Impl.P256.HCombW.combBody Impl.P256.HCombW.madd
  exact combLW_ok (combCfg_ok hI).toBaseCfgOk hL (combLOk hL) (by decide) (by decide)
    (Forward.HCombW.compiler_correct (by decide)) Impl.P256.HCombW.program_mixed hcombw_checks (by decide)
    (ar_correct.on _ _) (fun _ h => absurd h List.not_mem_nil)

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
