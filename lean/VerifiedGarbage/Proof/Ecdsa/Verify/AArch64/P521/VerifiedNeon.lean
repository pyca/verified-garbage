module

public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointVerified
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedTable
import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lit
meta import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.LitNeon
import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Madd
import VerifiedGarbage.Proof.Framework.AArch64.VecSave
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.LitNeon
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointVerified
meta import VerifiedGarbage.Proof.Framework.AArch64.VecSave
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.EcKey.AArch64.Scrub

/-!
# ECDSA verification over P-521 on AArch64, its doublings in AdvSIMD

As `vg_ecdsa_p521_verify` (`verifyHash_verified_wide_with`), with the doubling `Neon.dblN` (`dblN_dok`) and the mixed
addition `Neon.maddN` (`maddN_mok`). Both save `v8`–`v15` and restore them around the code that uses them, which keeps
them whole (`keepsVS`); the cleanup clears their high halves.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.P521

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64

/-- The doubling in constant time, as the joint loop's analysis states it. -/
theorem dblN_ct : VG.Proof.Fe58.AArch64.Joint.CT [.x0] VG.Impl.Fe58.AArch64.Neon.dblN :=
  VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

/-- The mixed addition in constant time, as the joint loop's analysis states it. -/
theorem maddN_ct : VG.Proof.Fe58.AArch64.Joint.CT [.x0] VG.Impl.Fe58.AArch64.Neon.maddN :=
  VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

/-- The verification keeps the low halves of `v8`–`v15`: its doublings save and restore them. -/
theorem dblN_keepsV {s s' : State} {t : List Leak} (he : Exec isa verifyP521Neon s t s') :
    ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  have hv : keepsVS [(.x0, Impl.Fe58.AArch64.Neon.SV, [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15])]
      verifyP521Neon = true := by lit_decide
  intro r hr
  rw [Exec.preservedV_saved he hv r hr]

theorem verifyHashNeon_verified_wide (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521Neon)
      (Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) 80
        Spec.Ecdsa.P521.scratchWords) :=
  verifyHash_verified_wide_with hL hO hI hT (fun H _ => VG.Proof.Fe58.AArch64.Neon.dblN_dok H) dblN_ct
    (fun H _ => VG.Proof.Fe58.AArch64.Neon.maddN_mok H) maddN_ct dblN_keepsV

/-- `verifyNeon_scrubbed`, before the function is put in its frame. -/
theorem verifyNeon_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521Neon.body
      (Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) 80
        Spec.Ecdsa.P521.scratchWords) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521Neon
      verified := verifyHashNeon_verified_wide hL hO hI hT } _
    (Proof.EcKey.AArch64.Scrub.verifyHashOk_consts _ _ _ Spec.Ecdsa.P521.scratchWords) (by dsimp only; lit_decide)

/-- ECDSA verification over P-521 with its doublings in AdvSIMD as it is emitted, its cleanup included
(`Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521Neon`), meets its contract in constant time and returns without secret
residue. -/
theorem verifyNeon_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521Neon
      (Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) (80 + 16 * 3 + 16)
        Spec.Ecdsa.P521.scratchWords) 32 :=
  AArch64.framed_recorded (d := 3) (K := fun n => Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) n Spec.Ecdsa.P521.scratchWords)
    (.withConsts .abi _) (.withConsts .abi _) (Proof.EcKey.verifyHash_local Spec.Ecdsa.P521.inst Spec.Ecdsa.P521.scratchWords _)
    (verifyNeon_scrubbed.body hL hO hI hT) (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (AArch64.tablesOk_one Proof.Ecdsa.Verify.AArch64.P521.Joint.gwords_length (by decide)) trivial)

end VG.Proof.Ecdsa.Verify.AArch64.P521
