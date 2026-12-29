module

public import VerifiedGarbage.Impl.EcKey.P521.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Main
public import VerifiedGarbage.Spec.EcKey.P521
import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
meta import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Contract
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-! # Instantiate shared compression with P521's field configuration -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64.P521

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64.P521

abbrev code : Prog isa := Impl.EcKey.Compressed.AArch64.compress p521Points

materialize_shared baseline := code

 theorem ct : ConstantTime isa (compressContract Spec.P521.curve 4096).pre
    (compressContract Spec.P521.curve 4096).pub code := by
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

 theorem sat : ∃ s, (Spec.EcKey.P521.inst.compressPublicKeyContract abi 0 Spec.EcKey.P521.pointScratchWords).pre s := by
  have hlen : Spec.P521.curve.len = 66 := rfl
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.EcKey.Instance.compressPublicKeyContract,
    Spec.EcKey.Instance.compressPublicKeySig, hlen, Spec.EcKey.P521.pointScratchWords,
    abi, argRegs, satState] [satState] using (satState 66 4096)

 private theorem abi : abiK code = true := by lit_decide

 theorem verified (hI : Proof.Weierstrass.AArch64.InvSounds) :
    Verified target code (Spec.EcKey.P521.inst.compressPublicKeyContract abi 0 Spec.EcKey.P521.pointScratchWords) :=
  Verified.of_correct (compress_correct p521Points (p521Points_ok hI)
    abi) ct (compress_implies Spec.EcKey.P521.inst sat)

/-- `scrubbed`, before the function is put in its frame. -/
theorem scrubbed.body (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.compressP521.body
      (Spec.EcKey.P521.inst.compressPublicKeyContract abi 0 Spec.EcKey.P521.pointScratchWords) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.EcKey.P521.compressPublicKeyApi Spec.EcKey.P521.pointScratchWords)
    { code := code, verified := verified hI } _
    (Proof.EcKey.AArch64.Scrub.compressOk _ Spec.EcKey.P521.pointScratchWords) (by dsimp only; lit_decide)

/-- `vg_ec_p521_compress_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.compressP521`), meets its contract in constant time and
returns without secret residue. -/
theorem scrubbed (hI : Proof.Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.compressP521
      (Spec.EcKey.P521.inst.compressPublicKeyContract abi (16 * 1 + 16) Spec.EcKey.P521.pointScratchWords) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.EcKey.P521.inst.compressPublicKeyContract AArch64.abi n Spec.EcKey.P521.pointScratchWords) .abi .abi (Proof.EcKey.compress_local Spec.EcKey.P521.inst _ Spec.EcKey.P521.pointScratchWords)
    (scrubbed.body hI) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.EcKey.Compressed.AArch64.P521
