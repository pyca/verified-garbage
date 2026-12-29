module

public import VerifiedGarbage.Impl.EcKey.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.DecompressMain
import VerifiedGarbage.Proof.Weierstrass.Sqrt
public import VerifiedGarbage.Spec.EcKey.BrainpoolP384r1
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP384r1.Config
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Weierstrass.AArch64.BrainpoolP384r1Literals
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.BrainpoolP384r1Literals
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Contract
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.EcKey.Compressed.Root
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local

/-! # Instantiate shared compression with BrainpoolP384r1's field configuration -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64.BrainpoolP384r1Decompress

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64.BrainpoolP384r1

abbrev code : Prog isa := Impl.EcKey.Compressed.AArch64.decompress brainpoolp384r1

/-- The field of the shared product. -/
abbrev prodFld : VG.Impl.Weierstrass.AArch64.ProdField := (VG.Impl.Weierstrass.AArch64.prodField? brainpoolp384r1.MP').get (by decide +kernel)

materialize_code stepLoop := Impl.EcKey.Compressed.AArch64.Chain.stepLoop brainpoolp384r1.MP' (brainpoolp384r1.sl ACC)
materialize_code stepLoopC := Impl.EcKey.Compressed.AArch64.Chain.stepLoopC prodFld (brainpoolp384r1.sl ACC)
materialize_code stepFn := Impl.EcKey.Compressed.AArch64.Chain.stepFn brainpoolp384r1.MP' (brainpoolp384r1.sl ACC)

materialize_shared baseline := code

 theorem ct : ConstantTime isa (decompressContract Spec.BrainpoolP384r1.curve Impl.EcKey.Compressed.rootThreeModFour).pre
    (decompressContract Spec.BrainpoolP384r1.curve Impl.EcKey.Compressed.rootThreeModFour).pub code := by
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

 theorem sat : ∃ s, (Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyContract abi 0).pre s := by
  sig_implies_sat [Spec.EcKey.BrainpoolP384r1.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.BrainpoolP384r1.curve, Spec.EcKey.scratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.BrainpoolP384r1.curve.len)

 theorem root_ok : RootOk brainpoolp384r1 ((brainpoolp384r1.C.p + 1) / 4) := by decide +kernel

theorem stepCall : StepCall brainpoolp384r1 := fun _ _ =>
  ⟨.inr ⟨prodFld, Option.some_get _ |>.symm, by decide +kernel, by lit_decide⟩, by decide, by lit_decide, by lit_decide, by lit_decide⟩

 theorem verified (hL : Proof.Weierstrass.Law Spec.BrainpoolP384r1.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    Verified target code (Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyContract abi 0) := by
  have hc := (brainpoolp384r1_ok hI)
  exact Verified.of_correct (decompress_correct brainpoolp384r1 hc stepCall _
    (candidateThree_correct hc stepCall (by decide +kernel) root_ok)
    (by lit_decide)) ct
    (decompress_implies Spec.EcKey.BrainpoolP384r1.inst _
      (Proof.Weierstrass.rootFacts_three_mod_four hL (by decide +kernel)) sat)

/-- `scrubbed`, before the function is put in its frame. -/
theorem scrubbed.body (hL : Proof.Weierstrass.Law Spec.BrainpoolP384r1.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressBrainpoolP384r1.body
      (Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyContract abi 0) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyApi)
    { code := code, verified := verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.decompressOk _) (by dsimp only; lit_decide)

/-- `vg_ec_brainpoolp384r1_decompress_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.decompressBrainpoolP384r1`), meets its contract in constant time and
returns without secret residue. -/
theorem scrubbed (hL : Proof.Weierstrass.Law Spec.BrainpoolP384r1.curve)
    (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.decompressBrainpoolP384r1
      (Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyContract abi (16 * 1 + 16)) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyContract abi n) .abi .abi (Proof.EcKey.decompress_local Spec.EcKey.BrainpoolP384r1.inst _)
    (scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.EcKey.Compressed.AArch64.BrainpoolP384r1Decompress
