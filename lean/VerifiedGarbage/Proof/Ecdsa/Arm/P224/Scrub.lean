module

public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.P224.ArmFn
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.P224Comb
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.P224.Comb
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P224
import VerifiedGarbage.Proof.Ecdsa.Arm.P224.CombGenerator
import VerifiedGarbage.Proof.Ecdsa.Arm.P224.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# ECDSA over P224 on 32-bit ARM, without secret residue

`vg_ecdsa_p224_verify` and its `_umaal` variant keep the hash's working
values in a frame of 96 bytes and make no indirect call (the kernel's
evaluation of the code, with the literal of the verification core), and
their postcondition does not read the memory on return
(`Proof/Ecdsa/Verify/Arm/Scrub.lean`): each is emitted followed by a
wipe of that stack (`Impl.Ecdsa.Arm.Fn`), and `Fn` below has its theorem
(`Arm.Scrub.verifiedScrubbedAll`).
`vg_ecdsa_p224_sign` and its `_umaal` variant call indirectly only the HMAC
functions of their table, from frames within the stack their contract
reserves, and their postcondition reads the memory on return only at
`out` (`Proof/Ecdsa/Rfc6979/Arm/Scrub.lean`): each is emitted followed
by a wipe of that stack (`Impl.Ecdsa.Arm.Fn`), and `Fn` below has its theorem
(`Arm.Scrub.verifiedScrubbedAll`). What the cleanup needs of
signing's code follows, for any curve, from `Rfc6979.Arm.Scrub.sign_okT` and
from what the core states of its own code (`signCore_ok`, by `lit_decide`);
`signCode_eq` is that the code `cfgT` builds is that of
`Impl.Ecdsa.Arm.Fn.signCfgP224`, written without the group law that the curve's
`RfcCurve` carries proofs of.
All are then followed by instructions that set the registers a callee may
change, but the result, and the flags to constants.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.P224.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack
open VG.Proof.Ecdsa.Rfc6979.Arm (signCodeT innerCodeT p224CombCurve p224T_verified
  p224CombCurveU p224UT_verified stackT)
open VG.Proof.HmacTable.Arm (tables vars)

/-- Verification's code, with the comb, with `umaal` if `u`. -/
abbrev verifyCode (u : Bool) : Prog isa :=
  Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
    (bif u then Impl.Ecdsa.Arm.verifyP224CombU else Impl.Ecdsa.Arm.verifyP224Comb)

theorem verify_code : armStack (verifyCode false) ≤ 96 ∧ calleeOk (verifyCode false) = true := by
  show armStack (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
      Impl.Ecdsa.Arm.verifyP224Comb) ≤ 96 ∧
    calleeOk (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
      Impl.Ecdsa.Arm.verifyP224Comb) = true
  lit_decide

theorem verifyU_code : armStack (verifyCode true) ≤ 96 ∧ calleeOk (verifyCode true) = true := by
  show armStack (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
      Impl.Ecdsa.Arm.verifyP224CombU) ≤ 96 ∧
    calleeOk (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
      Impl.Ecdsa.Arm.verifyP224CombU) = true
  lit_decide

theorem frameOk_96 : FrameOk 96 := by decide

theorem signCore_ok : CodeOk Impl.Ecdsa.Arm.signP224Comb 16 := by lit_decide

theorem signCoreU_ok : CodeOk Impl.Ecdsa.Arm.signP224CombU 16 := by lit_decide

theorem signCode_eq (hC : Weierstrass.Law Spec.P224.curve) :
    signCodeT (p224CombCurve hC) Spec.Ecdsa.Rfc6979.Curves.p224.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgP224 (Proof.HmacTable.Arm.fnsOf vars) false).sign := rfl

theorem innerCode_eq (hC : Weierstrass.Law Spec.P224.curve) :
    innerCodeT (p224CombCurve hC) Spec.Ecdsa.Rfc6979.Curves.p224.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgP224 (Proof.HmacTable.Arm.fnsOf vars) false).inner := rfl

theorem signCodeU_eq (hC : Weierstrass.Law Spec.P224.curve) :
    signCodeT (p224CombCurveU hC) Spec.Ecdsa.Rfc6979.Curves.p224.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgP224 (Proof.HmacTable.Arm.fnsOf vars) true).sign := rfl

theorem innerCodeU_eq (hC : Weierstrass.Law Spec.P224.curve) :
    innerCodeT (p224CombCurveU hC) Spec.Ecdsa.Rfc6979.Curves.p224.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgP224 (Proof.HmacTable.Arm.fnsOf vars) true).inner := rfl

end VG.Proof.Ecdsa.Arm.P224.Scrub

namespace VG.Proof.Ecdsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_ecdsa_p224_verify`, given the group law. -/
theorem verifyP224 (hC : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target Impl.Ecdsa.Arm.Fn.verifyP224
      (Spec.Ecdsa.P224.inst.verifyHashContract
        (abi.withConsts (Proof.Ecdsa.Verify.Arm.P224.combVerifyK false)) (96 + 16)) 32 :=
  framedAll (K := fun n => Spec.Ecdsa.P224.inst.verifyHashContract (abi.withConsts _) n)
    (api := Spec.Ecdsa.P224.verifyHashApi)
    { code := P224.Scrub.verifyCode false
      verified := Proof.Ecdsa.Verify.Arm.P224.verifyHash_verified hC }
    (Proof.Ecdsa.Verify.Arm.Scrub.verifyHashOut Spec.Ecdsa.P224.inst
      (Proof.Ecdsa.Verify.Arm.P224.combVerifyK false) 96)
    (scrubSideF_of P224.Scrub.verify_code P224.Scrub.frameOk_96 _) (Proof.EcKey.verifyHash_local _ _ _)
    (by arm_frame_sat tables (tablesOk_two (by decide) Proof.P224.Arm.comb_words_length (Proof.Ecdsa.Arm.constTbl_length _) (by decide)))

/-- `vg_ecdsa_p224_verify_umaal`, given the group law. -/
theorem verifyP224U (hC : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target Impl.Ecdsa.Arm.Fn.verifyP224U
      (Spec.Ecdsa.P224.inst.verifyHashContract
        (abi.withConsts (Proof.Ecdsa.Verify.Arm.P224.combVerifyK true)) (96 + 16)) 32 :=
  framedAll (K := fun n => Spec.Ecdsa.P224.inst.verifyHashContract (abi.withConsts _) n)
    (api := Spec.Ecdsa.P224.verifyHashApi)
    { code := P224.Scrub.verifyCode true
      verified := Proof.Ecdsa.Verify.Arm.P224.verifyHashU_verified hC }
    (Proof.Ecdsa.Verify.Arm.Scrub.verifyHashOut Spec.Ecdsa.P224.inst
      (Proof.Ecdsa.Verify.Arm.P224.combVerifyK true) 96)
    (scrubSideF_of P224.Scrub.verifyU_code P224.Scrub.frameOk_96 _) (Proof.EcKey.verifyHash_local _ _ _)
    (by arm_frame_sat tables (tablesOk_two (by decide) Proof.P224.Arm.comb_words_length (Proof.Ecdsa.Arm.constTbl_length _) (by decide)))


/-- `vg_ecdsa_p224_sign`, given the group law. -/
theorem signP224 (hC : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.signP224 (HmacTable.Arm.fnsOf HmacTable.Arm.vars))
      (Ecdsa.Rfc6979.Arm.specK Spec.Ecdsa.Rfc6979.Curves.p224
        (Ecdsa.Rfc6979.Arm.p224CombCurve hC).coreConsts HmacTable.Arm.vars
        (Ecdsa.Rfc6979.Arm.p224CombCurve hC).coreN 576) 32 :=
  have hs := Ecdsa.Rfc6979.Arm.Scrub.sign_fns_of (P224.Scrub.signCode_eq hC) rfl P224.Scrub.signCore_ok
  Ecdsa.Rfc6979.Arm.Scrub.framedSign (P224.Scrub.signCode_eq hC)
    (Ecdsa.Rfc6979.Arm.p224T_verified hC
      (Ecdsa.Rfc6979.Arm.Scrub.inner_stack_of (P224.Scrub.innerCode_eq hC) rfl P224.Scrub.signCore_ok))
    hs

/-- `vg_ecdsa_p224_sign_umaal`, given the group law. -/
theorem signP224U (hC : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.signP224U (HmacTable.Arm.fnsOf HmacTable.Arm.vars))
      (Ecdsa.Rfc6979.Arm.specK Spec.Ecdsa.Rfc6979.Curves.p224
        (Ecdsa.Rfc6979.Arm.p224CombCurveU hC).coreConsts HmacTable.Arm.vars
        (Ecdsa.Rfc6979.Arm.p224CombCurveU hC).coreN 576) 32 :=
  have hs := Ecdsa.Rfc6979.Arm.Scrub.sign_fns_of (P224.Scrub.signCodeU_eq hC) rfl P224.Scrub.signCoreU_ok
  Ecdsa.Rfc6979.Arm.Scrub.framedSign (P224.Scrub.signCodeU_eq hC)
    (Ecdsa.Rfc6979.Arm.p224UT_verified hC
      (Ecdsa.Rfc6979.Arm.Scrub.inner_stack_of (P224.Scrub.innerCodeU_eq hC) rfl P224.Scrub.signCoreU_ok))
    hs

end VG.Proof.Ecdsa.Arm.Fn
