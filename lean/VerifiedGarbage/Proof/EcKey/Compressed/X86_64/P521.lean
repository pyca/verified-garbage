module

public import VerifiedGarbage.Impl.EcKey.P521.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.P521.X86_64.Points
public import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.InverseVerified
public import VerifiedGarbage.Spec.EcKey.P521
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.InverseLit
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec

/-! # P521: instantiate the shared public-point compression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.P521

abbrev code (adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx)

materialize_shared baseline := code false
materialize_shared accelerated := code true

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareP521

materialize_shared baselineS := codeS false
materialize_shared acceleratedS := codeS true

/-- Calls two deep: the check of the point, and its products. -/
theorem inlineOk (adx : Bool) : (code adx).InlineOkN 2 = true := by
  family_decide (cases adx) => lit_decide

/-- The code with every call inlined, the products' within the check too, is
the code with the check's products written out, its calls inlined. -/
theorem inlineAll (adx : Bool) :
    (code adx).inlineAll = (Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx) true).inline := by
  cases adx <;> kernel_rfl

theorem inlineOkF (adx : Bool) : (Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx) true).InlineOk = true := by
  family_decide (cases adx) => lit_decide

theorem tailXF (adx : Bool) : compressTailX (Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx) true).inline = true := by
  family_decide (cases adx) => lit_decide

theorem hmx (adx : Bool) : (code adx).allInstrs (fun i => !loadsMxcsr i) = true := by
  cases adx <;> lit_decide

theorem hfp (adx : Bool) : (code adx).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
  family_decide (cases adx) => lit_decide

theorem ct (adx : Bool) : ConstantTime isa (compressContract Spec.P521.curve).pre
    (compressContract Spec.P521.curve).pub (code adx) := by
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

theorem inlineOkS (adx : Bool) : (codeS adx).InlineOkN 2 = true := by
  family_decide (cases adx) => lit_decide

theorem sat : ∃ s, (Spec.EcKey.P521.inst.compressPublicKeyContract abi 16).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.EcKey.Instance.compressPublicKeyContract,
    Spec.EcKey.Instance.compressPublicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords,
    abi, argRegs, satState] [satState] using (satState Spec.P521.curve.len)

theorem verified (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.P521.inst.compressPublicKeyContract abi 16) := by
  obtain hc := Inverse.cfg_ok hI adx
  obtain hmF : (Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx) true).allInstrs (fun i => !loadsMxcsr i) = true := by
    rw [← Code.allInstrs_inline, ← inlineAll]
    exact Code.allInstrs_inlineAll (hmx adx)
  obtain hfF : (Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx) true).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
    rw [← Code.allInstrs_inline, ← inlineAll]
    exact Code.allInstrs_inlineAll (hfp adx)
  refine Verified.outlined (inlineOk adx) (inlineOkS adx) (Proof.P521.X86_64.Shared.same (code adx)) (by decide)
    (by rw [inlineAll]; simpa only [Inverse.cfg_C] using (compress_correct (Inverse.cfg adx) hc.toBaseCfgOk (inlineOkF adx) hmF hfF (tailXF adx)
      (by simp only [Proof.Ecdh.X86_64.CheckInl, Bool.or_true, Bool.true_or])))
    (ct adx) (compress_implies Spec.EcKey.P521.inst sat) (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
    fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact compress_post_patch _ s b hv u (compress_implies _ sat |>.pre s hs)
    (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp (adx : Bool) : (codeS adx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases adx <;> sp_safe

/-- `vg_ec_p521_compress_public_key`, or its `_adx` variant, as emitted (`Impl.EcKey.P521.X86_64.Fn.compress`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P521.X86_64.Fn.compress.body (Inverse.cfg adx)) (Spec.EcKey.P521.inst.compressPublicKeyApi.contract abi 16) 32 := by
  cases adx <;>
  exact X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P521.inst.compressPublicKeyApi)
    { code := codeS _
      verified := verified hI _
      stack := 16
      spSafe := codeSp _ } .sse (EcKey.X86_64.Scrub.compressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hI : InvSounds) (adx : Bool) :
    VerifiedScrubbed target (Impl.EcKey.P521.X86_64.Fn.compress (Inverse.cfg adx))
      (Spec.EcKey.P521.inst.compressPublicKeyApi.contract abi (16 + 16)) 32 := by
  cases adx
  · exact X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 16) (scrubbed.body hI false)
      ((EcKey.X86_64.Scrub.compressOut _ _)) (codeSp false) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
  · exact X86_64.Scrub.framed_scrubKs (c := codeS true) (n := 16) (scrubbed.body hI true)
      ((EcKey.X86_64.Scrub.compressOut _ _)) (codeSp true) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe (adx : Bool) :
    (Impl.EcKey.P521.X86_64.Fn.compress (Inverse.cfg adx)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.P521.X86_64.Fn.compress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.P521.X86_64.Fn.compress.body
  exact X86_64.Scrub.scrubKs_spSafe (codeSp adx)

end VG.Proof.EcKey.Compressed.X86_64.P521
