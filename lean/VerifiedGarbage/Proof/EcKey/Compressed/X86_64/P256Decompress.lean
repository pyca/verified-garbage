module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P256.InverseVerified
public import VerifiedGarbage.Spec.EcKey.P256
import VerifiedGarbage.Proof.Ecdsa.X86_64.P256.InverseLit
import VerifiedGarbage.Proof.Weierstrass.Sqrt
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Impl.Ecdsa.P256.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P256.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Impl.EcKey.P256.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.P256.X86_64.Points
import VerifiedGarbage.Proof.P256.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
import VerifiedGarbage.Proof.Framework.Family
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

/-! # P256: instantiate the shared public-point decompression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.P256Decompress

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.P256

abbrev code (adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.decompress (Inverse.cfg adx)

materialize_shared baseline := code false
materialize_shared accelerated := code true

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareP256

materialize_shared baselineS := codeS false
materialize_shared acceleratedS := codeS true

theorem inlineOkS (adx : Bool) : (codeS adx).InlineOkN 2 = true := by
  family_decide (cases adx) => lit_decide

theorem inlineOk (adx : Bool) : (code adx).InlineOk = true := by
  family_decide (cases adx) => lit_decide

theorem hmx (adx : Bool) : (code adx).allInstrs (fun i => !loadsMxcsr i) = true := by
  family_decide (cases adx) => lit_decide

theorem hfp (adx : Bool) : (code adx).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
  family_decide (cases adx) => lit_decide

theorem tailX (adx : Bool) : decompressTailX (code adx).inline = true := by
  family_decide (cases adx) => lit_decide

theorem ct (adx : Bool) : ConstantTime isa (decompressContract Spec.P256.curve Impl.EcKey.Compressed.rootThreeModFour).pre
    (decompressContract Spec.P256.curve Impl.EcKey.Compressed.rootThreeModFour).pub (code adx) := by
  cases adx <;> apply VG.Taint.constantTime (A := X86_64.taint) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp])
  all_goals first
    | (intro s₁ s₂ _ _ hp
       obtain ⟨hsp, hout, hpk, hws⟩ := hp
       apply Taint.agree_ofRegs
       intro r hr
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl | rfl | rfl | rfl
       exact hout
       exact hpk
       exact hws
       exact hsp)
    | taint_decide

theorem sat : ∃ s, (Spec.EcKey.P256.inst.decompressPublicKeyContract abi 16).pre s := by
  sig_implies_sat [Spec.EcKey.P256.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.P256.curve, Spec.EcKey.scratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.P256.curve.len)

theorem verified (hL : Law Spec.P256.curve) (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.P256.inst.decompressPublicKeyContract abi 16) := by
  have hc := (Inverse.cfg_ok hI adx).toBaseCfgOk
  have hp : (Inverse.cfg adx).C.p % 4 = 3 := by cases adx <;> decide +kernel
  have hf := rootFacts_three_mod_four hL (show Spec.P256.curve.p % 4 = 3 by decide +kernel)
  have himp := decompress_implies16 Spec.EcKey.P256.inst _ hf sat
  refine Verified.outlined_inline (inlineOk adx) (inlineOkS adx) (Proof.P256.X86_64.Shared.same (code adx))
    (by
      cases adx
      · exact decompress_correct _ hc _ (candidateThree_correct hc hp) (inlineOk false) (hmx false) (hfp false) (tailX false)
      · exact decompress_correct _ hc _ (candidateThree_correct hc hp) (inlineOk true) (hmx true) (hfp true) (tailX true))
    (ct adx) himp (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
    fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact decompress_post_patch _ _ s b hv u (himp.pre s hs) (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp (adx : Bool) : (codeS adx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases adx <;> sp_safe

/-- `vg_ec_p256_decompress_public_key`, or its `_adx` variant, as emitted (`Impl.EcKey.P256.X86_64.Fn.decompress`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hL : Law Spec.P256.curve) (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P256.X86_64.Fn.decompress.body (Inverse.cfg adx)) (Spec.EcKey.P256.inst.decompressPublicKeyApi.contract abi 16) 32 := by
  cases adx <;>
  exact X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P256.inst.decompressPublicKeyApi)
    { code := codeS _
      verified := verified hL hI _
      stack := 16
      spSafe := codeSp _ } .sse (EcKey.X86_64.Scrub.decompressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hL : Law Spec.P256.curve) (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P256.X86_64.Fn.decompress (Inverse.cfg adx))
      (Spec.EcKey.P256.inst.decompressPublicKeyApi.contract abi (16 + 16)) 32 := by
  cases adx
  · exact X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 16) (scrubbed.body hL hI false)
      ((EcKey.X86_64.Scrub.decompressOut _ _)) (codeSp false) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
  · exact X86_64.Scrub.framed_scrubKs (c := codeS true) (n := 16) (scrubbed.body hL hI true)
      ((EcKey.X86_64.Scrub.decompressOut _ _)) (codeSp true) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe (adx : Bool) :
    (Impl.EcKey.P256.X86_64.Fn.decompress (Inverse.cfg adx)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.P256.X86_64.Fn.decompress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.P256.X86_64.Fn.decompress.body
  exact X86_64.Scrub.scrubKs_spSafe (codeSp adx)

end VG.Proof.EcKey.Compressed.X86_64.P256Decompress
