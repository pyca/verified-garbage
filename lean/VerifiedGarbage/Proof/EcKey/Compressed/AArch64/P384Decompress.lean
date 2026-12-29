module

public import VerifiedGarbage.Impl.EcKey.P384.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.DecompressMain
import VerifiedGarbage.Proof.Weierstrass.Sqrt
public import VerifiedGarbage.Spec.EcKey.P384
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.LaneTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneTaint
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
meta import VerifiedGarbage.Impl.Ecdsa.P384.AArch64
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Contract
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.EcKey.Compressed.Root
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local

/-! # Instantiate shared compression with P384's field configuration -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64.P384Decompress

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64.P384

abbrev code : Prog isa := Impl.EcKey.Compressed.AArch64.decompress p384Points

materialize_shared baseline := code

 theorem ct : ConstantTime isa (decompressContract Spec.P384.curve Impl.EcKey.Compressed.rootThreeModFour 4096).pre
    (decompressContract Spec.P384.curve Impl.EcKey.Compressed.rootThreeModFour 4096).pub code := by
  apply VG.Taint.constantTime (A := LaneTaint.taint) (LaneTaint.ofRegs [.x0, .x1, .x2])
  · intro s₁ s₂ _ _ hp
    obtain ⟨hsp, hout, hpk, hws⟩ := hp
    refine ⟨⟨hsp, ?_⟩, by simp [LaneTaint.AgreeV, LaneTaint.ofRegs, LaneTaint.empty, LaneTaint.get]⟩
    intro r hr
    change r ∈ Taint.ofRegs [.x0, .x1, .x2] at hr
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hout
    · exact hpk
    · exact hws
  · taint_decide

 theorem sat : ∃ s, (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 0 Spec.EcKey.P384.pointScratchWords).pre s := by
  have hlen : Spec.P384.curve.len = 48 := rfl
  sig_implies_sat [Spec.EcKey.P384.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, hlen, Spec.EcKey.P384.pointScratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState 48 4096)

 theorem root_ok : RootOk p384Points ((p384Points.C.p + 1) / 4) := by decide +kernel

theorem stepCall : StepCall p384Points := stepCall_none (by decide +kernel)

 theorem verified (hL : Proof.Weierstrass.Law Spec.P384.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    Verified target code (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 0 Spec.EcKey.P384.pointScratchWords) := by
  have hc := p384Points_ok hI
  exact Verified.of_correct (decompress_correct p384Points hc stepCall _
    (candidateThree_correct hc stepCall (by decide +kernel) root_ok)
    (by lit_decide)) ct
    (decompress_implies Spec.EcKey.P384.inst _
      (Proof.Weierstrass.rootFacts_three_mod_four hL (by decide +kernel)) sat)

/-- `scrubbed`, before the function is put in its frame. -/
theorem scrubbed.body (hL : Proof.Weierstrass.Law Spec.P384.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressP384.body
      (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 0 Spec.EcKey.P384.pointScratchWords) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.EcKey.P384.decompressPublicKeyApi Spec.EcKey.P384.pointScratchWords)
    { code := code, verified := verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.decompressOk _ Spec.EcKey.P384.pointScratchWords) (by dsimp only; lit_decide)

/-- `vg_ec_p384_decompress_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.decompressP384`), meets its contract in constant time and
returns without secret residue. -/
theorem scrubbed (hL : Proof.Weierstrass.Law Spec.P384.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressP384
      (Spec.EcKey.P384.inst.decompressPublicKeyContract abi (16) Spec.EcKey.P384.pointScratchWords) 32 :=
  AArch64.framed_recorded (d := 0) (K := fun n => Spec.EcKey.P384.inst.decompressPublicKeyContract abi n Spec.EcKey.P384.pointScratchWords) (skip := []) .abi .abi (Proof.EcKey.decompress_local Spec.EcKey.P384.inst _ Spec.EcKey.P384.pointScratchWords)
    (scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.EcKey.Compressed.AArch64.P384Decompress
