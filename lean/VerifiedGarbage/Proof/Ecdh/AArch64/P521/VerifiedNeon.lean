module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Verified
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Ecdh.AArch64.P521.LitNeon
import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Madd
import VerifiedGarbage.Proof.Framework.AArch64.VecSave
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.VecSave
meta import VerifiedGarbage.Proof.Ecdh.AArch64.P521.LitNeon

/-!
# ECDH over P-521 on AArch64, its doublings in AdvSIMD: `Verified`

As `exchangeP521` (`ecdh_with`), with the doubling `Neon.dblN` (`dblN_dok`) and the mixed addition `Neon.maddN`
(`maddN_mok`). Both save `v8`–`v15` and restore them around the code that uses them, which keeps them whole (`keepsVS`);
the cleanup clears their high halves.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521

attribute [local instance high] instPowNat

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P521

theorem ecdhNeon_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    (s : State) (hs : ecdhAArch64W.pre s) : ∃ t s', Exec isa exchangeP521Neon s t s' ∧ abiPreserved s s' ∧ ecdhAArch64W.post s s' := by
  have hv : keepsVS [(.x0, Impl.Fe58.AArch64.Neon.SV, [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15])]
      exchangeP521Neon = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hnf : exchangeP521Neon.noFrames = true := by lit_decide
  exact ecdh_with hL hI hO hK (fun H _ _ => Fe58.AArch64.Neon.dblN_dok H)
    (fun H _ _ => Fe58.AArch64.Neon.maddN_mok H) hnf hmc hmu
    (fun he r hr => by rw [Exec.preservedV_saved he hv r hr]) s hs

/-- In constant time, by the analysis where a write of a vector register makes only that one secret (`taintLS`): the
loop's count and the output's address stay in lanes of `v30` across the AdvSIMD doublings. -/
theorem ecdhNeon_ct : ConstantTime isa ecdhAArch64W.pre ecdhAArch64W.pub exchangeP521Neon :=
  VG.Taint.constantTime (A := taintLS []) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => LaneSymTaint.agree_ofRegs ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩, fun _ hn => absurd hn List.not_mem_nil⟩) (by taint_decide)

theorem ecdhNeon_verified (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified AArch64.target exchangeP521Neon
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.wideScratchWords) :=
  Verified.of_correct (ecdhNeon_a64 hL hI hO hK) ecdhNeon_ct impliesW

/-- `exchangeNeon_scrubbed`, before the function is put in its frame. -/
theorem exchangeNeon_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521Neon.body
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.wideScratchWords) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdh.P521.exchangeWideApi)
    { code := exchangeP521Neon, verified := ecdhNeon_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _ Spec.Ecdh.P521.wideScratchWords) (by dsimp only; lit_decide)

/-- ECDH over P-521 with its doublings in AdvSIMD as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP521Neon`), meets its contract in constant time and returns without secret residue. -/
theorem exchangeNeon_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521Neon
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (16 * 3 + 16) Spec.Ecdh.P521.wideScratchWords) 32 :=
  AArch64.framed_recorded (d := 3) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi n Spec.Ecdh.P521.wideScratchWords)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P521.inst Spec.Ecdh.P521.wideScratchWords _)
    (exchangeNeon_scrubbed.body hL hI hO hK) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Ecdh.AArch64.P521
