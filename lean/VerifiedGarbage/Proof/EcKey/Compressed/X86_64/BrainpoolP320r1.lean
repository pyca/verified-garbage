module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.KernelRfl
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
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseVerified
public import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseLit
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec

/-! # BrainpoolP320r1: instantiate the shared public-point compression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.BrainpoolP320r1

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

/-- The code the shared proof runs, its products inline. -/
abbrev base : Prog isa := Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg false)

abbrev code (_adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.compress brainpoolp320r1F

materialize_shared baseline := base

materialize_shared called := code false

/-! `code adx` is the same code for both `adx` (`code false`, whose literal
is `called`): each fact is checked once, of that code. -/

theorem base_inlineOk : base.InlineOk = true := by lit_decide

theorem base_hmx : base.allInstrs (fun i => !loadsMxcsr i) = true := by lit_decide

theorem base_hfp : base.allInstrs (fun i => !Taint.clobbers i .rbp) = true := by lit_decide

theorem base_tailX : compressTailX base.inline = true := by lit_decide

/-- The code is `base` but for its calls (`Code.joinCalls`). -/
private theorem code_join : (code false).joinCalls.inlineAll = base.inline := by kernel_rfl

theorem inlineOk (adx : Bool) : (code adx).InlineOkN 2 = true := by
  show (code false).InlineOkN 2 = true
  lit_decide

theorem ct (adx : Bool) : ConstantTime isa (compressContract Spec.BrainpoolP320r1.curve).pre
    (compressContract Spec.BrainpoolP320r1.curve).pub (code adx) := by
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

theorem sat : ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract abi 16).pre s := by
  sig_implies_sat [Spec.EcKey.BrainpoolP320r1.inst, Spec.EcKey.Instance.compressPublicKeyContract,
    Spec.EcKey.Instance.compressPublicKeySig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords,
    abi, argRegs, satState] [satState] using (satState Spec.BrainpoolP320r1.curve.len)

theorem verified (hI : InvSounds) (adx : Bool) :
    Verified target (code adx) (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract abi 16) := by
  have hc := Inverse.cfg_ok hI false
  refine Verified.of_same_ct (b := base.inline) (SameRuns.of_joinCalls code_join) (inlineOk adx) (by decide)
    (by simpa only [Inverse.cfg_C] using (compress_correct (Inverse.cfg false) hc base_inlineOk base_hmx base_hfp base_tailX)) (ct adx)
    (compress_implies Spec.EcKey.BrainpoolP320r1.inst sat) (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
  intro s b hv u hs hp
  exact compress_post_patch _ s b hv u (compress_implies _ sat |>.pre s hs)
    (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp : (code false).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_brainpoolp320r1_compress_public_key` as emitted (`Impl.EcKey.Compressed.X86_64.Fn.compressF`), its cleanup included, meets its
contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.Compressed.X86_64.Fn.compressF.body brainpoolp320r1F) (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyApi.contract abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyApi)
    { code := code false
      verified := verified hI false
      stack := 16
      spSafe := codeSp } .sse (EcKey.X86_64.Scrub.compressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.Compressed.X86_64.Fn.compressF brainpoolp320r1F)
      (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyApi.contract abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := code false) (n := 16) (scrubbed.body hI)
    ((EcKey.X86_64.Scrub.compressOut _ _)) (codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe : (Impl.EcKey.Compressed.X86_64.Fn.compressF brainpoolp320r1F).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.Compressed.X86_64.Fn.compressF
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.Compressed.X86_64.Fn.compressF.body
  exact X86_64.Scrub.scrubKs_spSafe codeSp

end VG.Proof.EcKey.Compressed.X86_64.BrainpoolP320r1
