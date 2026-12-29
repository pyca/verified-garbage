module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.EcKey.P224
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.InverseVerified
public import VerifiedGarbage.Spec.EcKey.P224
import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.InverseLit
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Impl.EcKey.P224.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.P224.X86_64.Points
import VerifiedGarbage.Proof.P224.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

/-! # P224: instantiate the shared public-point compression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.P224

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.P224

abbrev code (adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.compress (Inverse.cfg adx)

materialize_shared baseline := code false

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareP224

materialize_shared baselineS := codeS false

theorem inlineOkS (adx : Bool) : (codeS adx).InlineOkN 2 = true := by
  rw [show codeS adx = codeS false from rfl]
  lit_decide

theorem inlineOk (adx : Bool) : (code adx).InlineOk = true := by
  rw [show code adx = code false from rfl]
  lit_decide

theorem hmx (adx : Bool) : (code adx).allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [show code adx = code false from rfl]
  lit_decide

theorem hfp (adx : Bool) : (code adx).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
  rw [show code adx = code false from rfl]
  lit_decide

theorem tailX (adx : Bool) : compressTailX (code adx).inline = true := by
  rw [show code adx = code false from rfl]
  lit_decide

theorem ct (adx : Bool) : ConstantTime isa (compressContract Spec.P224.curve).pre
    (compressContract Spec.P224.curve).pub (code adx) := by
  rw [show code adx = code false from rfl]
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

theorem sat : ∃ s, (Spec.EcKey.P224.inst.compressPublicKeyContract abi 16).pre s := by
  sig_implies_sat [Spec.EcKey.P224.inst, Spec.EcKey.Instance.compressPublicKeyContract,
    Spec.EcKey.Instance.compressPublicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords,
    abi, argRegs, satState] [satState] using (satState Spec.P224.curve.len)

theorem verified (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.P224.inst.compressPublicKeyContract abi 16) := by
  have hc := Inverse.cfg_ok hI adx
  refine Verified.outlined_inline (inlineOk adx) (inlineOkS adx) (Proof.P224.X86_64.Shared.same (code adx) Proof.P224.X86_64.Shared.fns_ok)
    (by simpa only [Inverse.cfg_C] using (compress_correct (Inverse.cfg adx) hc (inlineOk adx) (hmx adx) (hfp adx) (tailX adx))) (ct adx)
    (compress_implies Spec.EcKey.P224.inst sat) (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
    fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact compress_post_patch _ s b hv u (compress_implies _ sat |>.pre s hs)
    (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp : (codeS false).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p224_compress_public_key` as emitted (`Impl.EcKey.P224.X86_64.Fn.compress`), its cleanup included, meets its
contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.P224.X86_64.Fn.compress.body (Inverse.cfg false)) (Spec.EcKey.P224.inst.compressPublicKeyApi.contract abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P224.inst.compressPublicKeyApi)
    { code := codeS false
      verified := verified hI false
      stack := 16
      spSafe := codeSp } .sse (EcKey.X86_64.Scrub.compressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.P224.X86_64.Fn.compress (Inverse.cfg false))
      (Spec.EcKey.P224.inst.compressPublicKeyApi.contract abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 16) (scrubbed.body hI)
    ((EcKey.X86_64.Scrub.compressOut _ _)) (codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe : (Impl.EcKey.P224.X86_64.Fn.compress (Inverse.cfg false)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.P224.X86_64.Fn.compress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.P224.X86_64.Fn.compress.body
  exact X86_64.Scrub.scrubKs_spSafe codeSp

end VG.Proof.EcKey.Compressed.X86_64.P224
