module

public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.P384.X86_64.Points
public import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.InverseVerified
public import VerifiedGarbage.Spec.EcKey.P384
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.InverseLit
import VerifiedGarbage.Proof.Weierstrass.Sqrt
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec

/-! # P384: instantiate the shared public-point decompression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.P384Decompress

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.P384

abbrev code (adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.decompressChain (Inverse.cfg adx) Impl.EcKey.Compressed.X86_64.chainP384

materialize_shared baseline := code false
materialize_shared accelerated := code true

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareP384 "vg_ec_p384_decompress_public_key"

materialize_shared baselineS := codeS false
materialize_shared acceleratedS := codeS true

theorem inlineOk (adx : Bool) : (code adx).InlineOk = true := by
  family_decide (cases adx) => lit_decide

theorem hmx (adx : Bool) : (code adx).allInstrs (fun i => !loadsMxcsr i) = true := by
  cases adx <;> lit_decide

theorem hfp (adx : Bool) : (code adx).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
  family_decide (cases adx) => lit_decide

theorem tailX (adx : Bool) : decompressTailX (code adx).inline = true := by
  family_decide (cases adx) => lit_decide

theorem ct (adx : Bool) : ConstantTime isa (decompressContract Spec.P384.curve Impl.EcKey.Compressed.rootThreeModFour 4096).pre
    (decompressContract Spec.P384.curve Impl.EcKey.Compressed.rootThreeModFour 4096).pub (code adx) := by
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

theorem inlineOk2 (adx : Bool) : (code adx).InlineOkN 2 = true := by
  family_decide (cases adx) => lit_decide

theorem inlineOkS (adx : Bool) : (codeS adx).InlineOkN 2 = true := by
  family_decide (cases adx) => lit_decide

theorem sat8 : ∃ s, (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 8 Spec.EcKey.P384.pointScratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P384.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.P384.curve, Spec.EcKey.P384.pointScratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.P384.curve.len 4096)

theorem sat : ∃ s, (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 16 Spec.EcKey.P384.pointScratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P384.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.P384.curve, Spec.EcKey.P384.pointScratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.P384.curve.len 4096)

theorem verified (hL : Law Spec.P384.curve) (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 16 Spec.EcKey.P384.pointScratchWords) := by
  have hc := (Inverse.cfg_ok hI adx).toBaseCfgOk
  have hp : chainOk Impl.EcKey.Compressed.X86_64.chainP384 (((Inverse.cfg adx).C.p + 1) / 4) = true := by
    cases adx <;> decide +kernel
  have hf := rootFacts_three_mod_four hL (show Spec.P384.curve.p % 4 = 3 by decide +kernel)
  have h8 := decompress_implies Spec.EcKey.P384.inst _ hf (words := Spec.EcKey.P384.pointScratchWords) sat8
  have h16 := Sig.stack_mono (n := 8) (n' := 16) (by decide) sat
  have himp : (decompressContract Spec.P384.curve Impl.EcKey.Compressed.rootThreeModFour 4096).Implies
      (Spec.EcKey.P384.inst.decompressPublicKeyContract abi 16 Spec.EcKey.P384.pointScratchWords) :=
    ⟨fun s h => h8.pre s (h16.pre s h), fun s s' h hp => h8.post s s' (h16.pre s h) hp,
      fun s₁ s₂ h₁ h₂ hp => h8.pub s₁ s₂ (h16.pre s₁ h₁) (h16.pre s₂ h₂) (h16.pub s₁ s₂ h₁ h₂ hp), sat⟩
  refine Verified.outlined (inlineOk2 adx) (inlineOkS adx) (Proof.P384.X86_64.Shared.same (code adx) "vg_ec_p384_decompress_public_key") (by decide)
    (by
      rw [(Code.inlineOkN_of_inlineOk (inlineOk adx)).2]
      cases adx
      · exact decompress_correct _ hc _ (candidateChain_correct hc hp) (inlineOk false) (hmx false) (hfp false) (tailX false)
      · exact decompress_correct _ hc _ (candidateChain_correct hc hp) (inlineOk true) (hmx true) (hfp true) (tailX true))
    (ct adx) himp (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
    fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact decompress_post_patch _ _ s b hv u (himp.pre s hs) (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp (adx : Bool) : (codeS adx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases adx <;> sp_safe

/-- `vg_ec_p384_decompress_public_key`, or its `_adx` variant, as emitted (`Impl.EcKey.P384.X86_64.Fn.decompress`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hL : Law Spec.P384.curve) (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P384.X86_64.Fn.decompress.body (Inverse.cfg adx)) ((Spec.EcKey.P384.decompressPublicKeyApi Spec.EcKey.P384.pointScratchWords).contract abi 16) 32 := by
  cases adx <;>
  exact X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P384.decompressPublicKeyApi Spec.EcKey.P384.pointScratchWords)
    { code := codeS _
      verified := verified hL hI _
      stack := 16
      spSafe := codeSp _ } .sse (EcKey.X86_64.Scrub.decompressOut _ _ Spec.EcKey.P384.pointScratchWords)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hL : Law Spec.P384.curve) (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P384.X86_64.Fn.decompress (Inverse.cfg adx))
      ((Spec.EcKey.P384.decompressPublicKeyApi Spec.EcKey.P384.pointScratchWords).contract abi (16 + 16)) 32 := by
  cases adx
  · exact X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 16) (scrubbed.body hL hI false)
      ((EcKey.X86_64.Scrub.decompressOut _ _ Spec.EcKey.P384.pointScratchWords)) (codeSp false) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
  · exact X86_64.Scrub.framed_scrubKs (c := codeS true) (n := 16) (scrubbed.body hL hI true)
      ((EcKey.X86_64.Scrub.decompressOut _ _ Spec.EcKey.P384.pointScratchWords)) (codeSp true) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe (adx : Bool) :
    (Impl.EcKey.P384.X86_64.Fn.decompress (Inverse.cfg adx)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.P384.X86_64.Fn.decompress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.P384.X86_64.Fn.decompress.body
  exact X86_64.Scrub.scrubKs_spSafe (codeSp adx)

end VG.Proof.EcKey.Compressed.X86_64.P384Decompress
