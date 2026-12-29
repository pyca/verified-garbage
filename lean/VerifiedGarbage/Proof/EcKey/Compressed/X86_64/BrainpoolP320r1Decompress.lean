module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Merge
meta import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseVerified
public import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseLit
import VerifiedGarbage.Proof.Weierstrass.Sqrt
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.X86_64.Points
import VerifiedGarbage.Proof.BrainpoolP320r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! # BrainpoolP320r1: instantiate the shared public-point decompression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.BrainpoolP320r1Decompress

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

/-- The code the shared proof runs, its products inline. -/
abbrev base : Prog isa := Impl.EcKey.Compressed.X86_64.decompress (Inverse.cfg false)

abbrev code (_adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.decompressC brainpoolp320r1F

materialize_shared baseline := base

materialize_shared called := code false

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareBrainpoolP320r1 Impl.BrainpoolP320r1.X86_64.Shared.fns

materialize_shared calledS := codeS false

/-! `code adx` is the same code for both `adx` (`code false`, whose literal
is `called`): each fact is checked once, of that code. -/

theorem base_inlineOk : base.InlineOk = true := by lit_decide

theorem base_hmx : base.allInstrs (fun i => !loadsMxcsr i) = true := by lit_decide

theorem base_hfp : base.allInstrs (fun i => !Taint.clobbers i .rbp) = true := by lit_decide

theorem base_tailX : decompressTailX base.inline = true := by lit_decide

/-- The code is `base` but for its calls, up to how its blocks are cut
(`Code.merge`): its square root's multiply is a call. -/
private theorem code_merge : (code false).inlineAll.merge = base.inline.merge := by kernel_rfl

private theorem sameRuns_of_merge {a b : Prog isa} (h : b.merge = a.merge) : SameRuns a b :=
  fun _ _ _ e => Exec.merge.mp (h ▸ Exec.merge.mpr e)

theorem inlineOk (adx : Bool) : (code adx).InlineOkN 1 = true := by
  show (code false).InlineOkN 1 = true
  lit_decide

theorem inlineOkS (adx : Bool) : (codeS adx).InlineOkN 1 = true := by
  show (codeS false).InlineOkN 1 = true
  lit_decide

theorem ct (adx : Bool) : ConstantTime isa (decompressContract Spec.BrainpoolP320r1.curve Impl.EcKey.Compressed.rootThreeModFour).pre
    (decompressContract Spec.BrainpoolP320r1.curve Impl.EcKey.Compressed.rootThreeModFour).pub (code adx) := by
  show ConstantTime isa _ _ (code false)
  apply VG.Taint.constantTime (A := X86_64.taint) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp])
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

theorem sat : ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract abi 8).pre s := by
  sig_implies_sat [Spec.EcKey.BrainpoolP320r1.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.BrainpoolP320r1.curve.len)

theorem verified (hL : Law Spec.BrainpoolP320r1.curve) (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract abi 8) := by
  have hc := Inverse.cfg_ok hI false
  have hp : (Inverse.cfg false).C.p % 4 = 3 := by decide +kernel
  have hf := rootFacts_three_mod_four hL (show Spec.BrainpoolP320r1.curve.p % 4 = 3 by decide +kernel)
  have himp := decompress_implies Spec.EcKey.BrainpoolP320r1.inst _ hf sat
  refine Verified.outlined (inlineOk adx) (inlineOkS adx) (Proof.BrainpoolP320r1.X86_64.Shared.same (code adx) Proof.BrainpoolP320r1.X86_64.Shared.fns_ok) (by decide)
    (fun s hs =>
      let ⟨t, s', he, h⟩ := decompress_correct _ hc _ (candidateThree_correct hc hp) base_inlineOk base_hmx base_hfp base_tailX s hs
      ⟨t, s', sameRuns_of_merge code_merge _ _ _ he, h⟩)
    (ct adx) himp (fun _ hs => Sig.clearN_of_pre (d := 0) hs) ?_ fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact decompress_post_patch _ _ s b hv u (himp.pre s hs) (Sig.clearN_of_pre (d := 0) hs) hp

/-! ## Without secret residue -/

theorem codeSp : (codeS false).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_brainpoolp320r1_decompress_public_key` as emitted (`Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress`), its cleanup included, meets its
contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hL : Law Spec.BrainpoolP320r1.curve) (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress.body brainpoolp320r1F) (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyApi.contract abi 8) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyApi)
    { code := codeS false
      verified := verified hL hI false
      stack := 8
      spSafe := codeSp } .sse (EcKey.X86_64.Scrub.decompressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hL : Law Spec.BrainpoolP320r1.curve) (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress brainpoolp320r1F)
      (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyApi.contract abi (8 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 8) (scrubbed.body hL hI)
    ((EcKey.X86_64.Scrub.decompressOut _ _)) (codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe : (Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress brainpoolp320r1F).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.BrainpoolP320r1.X86_64.Fn.decompress.body
  exact X86_64.Scrub.scrubKs_spSafe codeSp

end VG.Proof.EcKey.Compressed.X86_64.BrainpoolP320r1Decompress
