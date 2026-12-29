module

public import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.DecompressMain
public import VerifiedGarbage.Impl.EcKey.P192.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Weierstrass.Sqrt
public import VerifiedGarbage.Spec.EcKey.P192
import VerifiedGarbage.Proof.Ecdsa.AArch64.P192.Config
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Weierstrass.AArch64.P192Literals
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P192Literals
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
meta import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Contract
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.EcKey.Compressed.Root
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local

/-! # Instantiate shared compression with P-192's field configuration -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64.P192Decompress

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64.P192

abbrev code : Prog isa := Impl.EcKey.Compressed.AArch64.decompress p192

materialize_code stepLoop := Impl.EcKey.Compressed.AArch64.Chain.stepLoop p192.MP' (p192.sl ACC)
materialize_code stepFn := Impl.EcKey.Compressed.AArch64.Chain.stepFn p192.MP' (p192.sl ACC)

materialize_shared baseline := code

 theorem ct : ConstantTime isa (decompressContract Spec.P192.curve Impl.EcKey.Compressed.rootThreeModFour).pre
    (decompressContract Spec.P192.curve Impl.EcKey.Compressed.rootThreeModFour).pub code := by
  apply VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2])
  · intro s₁ s₂ _ _ hp
    obtain ⟨hsp, hout, hpk, hws⟩ := hp
    refine ⟨hsp, ?_⟩
    intro r hr
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hout
    · exact hpk
    · exact hws
  · taint_decide

 theorem sat : ∃ s, (Spec.EcKey.P192.inst.decompressPublicKeyContract abi 0).pre s := by
  have hlen : Spec.P192.curve.len = 24 := rfl
  sig_implies_sat [Spec.EcKey.P192.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, hlen, Spec.EcKey.scratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState 24)

 theorem root_ok : RootOk p192 ((p192.C.p + 1) / 4) := by decide +kernel

theorem stepCall : StepCall p192 := fun _ _ =>
  ⟨.inl (by decide), by decide, by lit_decide, by lit_decide, by lit_decide⟩

 theorem verified (hL : Proof.Weierstrass.Law Spec.P192.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    Verified target code (Spec.EcKey.P192.inst.decompressPublicKeyContract abi 0) := by
  have hc := (p192_ok hI)
  exact Verified.of_correct (decompress_correct p192 hc stepCall _
    (candidateThree_correct hc stepCall (by decide +kernel) root_ok)
    (by lit_decide)) ct
    (decompress_implies Spec.EcKey.P192.inst _
      (Proof.Weierstrass.rootFacts_three_mod_four hL (by decide +kernel)) sat)

/-- `scrubbed`, before the function is put in its frame. -/
theorem scrubbed.body (hL : Proof.Weierstrass.Law Spec.P192.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressP192.body
      (Spec.EcKey.P192.inst.decompressPublicKeyContract abi 0) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.EcKey.P192.inst.decompressPublicKeyApi)
    { code := code, verified := verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.decompressOk _) (by dsimp only; lit_decide)

/-- `vg_ec_p192_decompress_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.decompressP192`), meets its contract in constant time and
returns without secret residue. -/
theorem scrubbed (hL : Proof.Weierstrass.Law Spec.P192.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressP192
      (Spec.EcKey.P192.inst.decompressPublicKeyContract abi (16)) 32 :=
  AArch64.framed_recorded (d := 0) (K := fun n => Spec.EcKey.P192.inst.decompressPublicKeyContract abi n) (skip := []) .abi .abi (Proof.EcKey.decompress_local Spec.EcKey.P192.inst _)
    (scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.EcKey.Compressed.AArch64.P192Decompress
