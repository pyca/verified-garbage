module

import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Spec.EcKey.Secp256k1
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.InverseVerified
public import VerifiedGarbage.Spec.EcKey.Secp256k1
import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.InverseLit
import VerifiedGarbage.Proof.Weierstrass.Sqrt
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.InverseVerified
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64.Decompress
meta import VerifiedGarbage.Proof.EcKey.Compressed.X86_64.DecompressMain
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Impl.EcKey.Secp256k1.X86_64.Points
meta import VerifiedGarbage.Impl.EcKey.Secp256k1.X86_64.Points
import VerifiedGarbage.Proof.Secp256k1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

/-! # Secp256k1: instantiate the shared public-point decompression proof -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64.Secp256k1Decompress

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.Secp256k1

abbrev code (adx : Bool) : Prog isa := Impl.EcKey.Compressed.X86_64.decompress (Inverse.cfg adx)

materialize_shared baseline := code false

/-- `code`, its repeated code shared. -/
abbrev codeS (adx : Bool) : Prog isa := (code adx).shareSecp256k1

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

theorem tailX (adx : Bool) : decompressTailX (code adx).inline = true := by
  rw [show code adx = code false from rfl]
  lit_decide

theorem ct (adx : Bool) : ConstantTime isa (decompressContract Spec.Secp256k1.curve Impl.EcKey.Compressed.rootThreeModFour).pre
    (decompressContract Spec.Secp256k1.curve Impl.EcKey.Compressed.rootThreeModFour).pub (code adx) := by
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

theorem sat : ∃ s, (Spec.EcKey.Secp256k1.inst.decompressPublicKeyContract abi 16).pre s := by
  sig_implies_sat [Spec.EcKey.Secp256k1.inst, Spec.EcKey.Instance.decompressPublicKeyContract,
    Spec.EcKey.Instance.decompressPublicKeySig, Spec.Secp256k1.curve, Spec.EcKey.scratchWords,
    abi, argRegs, decompressSatState] [decompressSatState] using (decompressSatState Spec.Secp256k1.curve.len)

theorem verified (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) (adx : Bool) :
    Verified target (codeS adx) (Spec.EcKey.Secp256k1.inst.decompressPublicKeyContract abi 16) := by
  have hc := Inverse.cfg_ok hI adx
  have hp : (Inverse.cfg adx).C.p % 4 = 3 := by cases adx <;> decide +kernel
  have hf := rootFacts_three_mod_four hL (show Spec.Secp256k1.curve.p % 4 = 3 by decide +kernel)
  have himp := decompress_implies16 Spec.EcKey.Secp256k1.inst _ hf sat
  refine Verified.outlined_inline (inlineOk adx) (inlineOkS adx) (Proof.Secp256k1.X86_64.Shared.same (code adx) Proof.Secp256k1.X86_64.Shared.fns_ok)
    (by
      cases adx
      · exact decompress_correct _ hc _ (candidateThree_correct hc hp) (inlineOk false) (hmx false) (hfp false) (tailX false)
      · exact decompress_correct _ hc _ (candidateThree_correct hc hp) (inlineOk true) (hmx true) (hfp true) (tailX true))
    (ct adx) himp (fun _ hs => Sig.clearN_of_pre (d := 1) hs) ?_
    fun _ _ _ _ h => Sig.rsp_of_pub h
  intro s b hv u hs hp
  exact decompress_post_patch _ _ s b hv u (himp.pre s hs) (Sig.clearN_of_pre (d := 1) hs) hp

/-! ## Without secret residue -/

theorem codeSp : (codeS false).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_secp256k1_decompress_public_key` as emitted (`Impl.EcKey.Secp256k1.X86_64.Fn.decompress`), its cleanup included, meets its
contract in constant time and returns without secret residue. -/
theorem scrubbed.body (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.Secp256k1.X86_64.Fn.decompress.body (Inverse.cfg false)) (Spec.EcKey.Secp256k1.inst.decompressPublicKeyApi.contract abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.Secp256k1.inst.decompressPublicKeyApi)
    { code := codeS false
      verified := verified hL hI false
      stack := 16
      spSafe := codeSp } .sse (EcKey.X86_64.Scrub.decompressOut _ _)

/-- `scrubbed.body` in a frame with a record. -/
theorem scrubbed (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) :
    VerifiedScrubbed target (Impl.EcKey.Secp256k1.X86_64.Fn.decompress (Inverse.cfg false))
      (Spec.EcKey.Secp256k1.inst.decompressPublicKeyApi.contract abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := codeS false) (n := 16) (scrubbed.body hL hI)
    ((EcKey.X86_64.Scrub.decompressOut _ _)) (codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem spSafe : (Impl.EcKey.Secp256k1.X86_64.Fn.decompress (Inverse.cfg false)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.Secp256k1.X86_64.Fn.decompress
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.Secp256k1.X86_64.Fn.decompress.body
  exact X86_64.Scrub.scrubKs_spSafe codeSp

end VG.Proof.EcKey.Compressed.X86_64.Secp256k1Decompress
