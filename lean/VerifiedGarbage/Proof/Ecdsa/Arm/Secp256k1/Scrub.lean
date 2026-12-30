module

public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.ArmFn
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Secp256k1Comb
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Secp256k1.CombVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Shared
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.Secp256k1
import VerifiedGarbage.Proof.Ecdsa.Arm.Secp256k1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Secp256k1.CombCT
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Secp256k1.Arm.CombSat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# ECDSA over Secp256k1 on 32-bit ARM, without secret residue

Both variants of `vg_ecdsa_secp256k1_verify` share one body, which calls the
field operations by their addresses, from a frame that holds those within the hash's
frame: it has no frame of its own (`verify_flat`), and
`Verify.Arm.Hash.framedVerify` proves the rest for any curve.
Those of `vg_ecdsa_secp256k1_sign` share the body of their core in the same way
(`Rfc6979.Arm.secp256k1Core`), and otherwise call indirectly only the HMAC
functions of their table, from frames within the stack their contract
reserves, and their postcondition reads the memory on return only at
`out`: what the cleanup needs of signing's code follows, for any curve, from
`Rfc6979.Arm.Scrub.sign_okT` and from what the core states of its own code
(`signCore_ok`); `signCode_eq` is that the code `cfgT` builds is that of
`Impl.Ecdsa.Arm.Fn.signCfgSecp256k1`, written without the group law that the curve's
`RfcCurve` carries proofs of.
All are emitted followed by a wipe of the stack their contract reserves and
by instructions that set the registers a callee may
change, but the result, and the flags to constants.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.Secp256k1.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Arm.Rec
open VG.Proof.Ecdsa.Rfc6979.Arm (signCodeT innerCodeT secp256k1CombCurveWith secp256k1Core secp256k1_comb_core_flat)
open VG.Proof.Rsa.Arm.Scrub (CodeOkT)
open VG.Proof.HmacTable.Arm (tables vars)

theorem verifyF_flat : flat (Impl.Ecdsa.Arm.VerifyHash.hashed 32 false Impl.Ecdsa.Arm.verifySecp256k1Comb) = true := by
  lit_decide

theorem verifyU_flat : flat (Impl.Ecdsa.Arm.VerifyHash.hashed 32 false Impl.Ecdsa.Arm.verifySecp256k1CombU) = true := by
  lit_decide

/-- Verification's code after the frame of the hash's buffer has no frames. -/
theorem verify_flat (u : Bool) :
    flat (Impl.Ecdsa.Arm.VerifyHash.hashed 32 false (Impl.Ecdsa.Arm.verifySecp256k1CombWith u)) = true := by
  cases u <;> [exact verifyF_flat; exact verifyU_flat]

/-- What the cleanup needs of the core: the frame of its slots, and indirect calls only of the field operations. -/
theorem signCore_ok (u : Bool) : CodeOkT (secp256k1Core u) 32 (Impl.Ecdsa.Arm.secp256k1With u).signFns := by
  have hb := flat_renameCalls (Impl.Ecdsa.Arm.secp256k1With u).sharedName (secp256k1_comb_core_flat u)
  obtain ⟨-, h2, h3⟩ := flat_facts hb
  refine ⟨Nat.le_of_eq ?_, ?_, fpOk_slotFrame (flat_fpOk hb)⟩
  · rw [secp256k1Core, Impl.Ecdsa.Arm.Cfg.shared, armStack_slotFrame, h2]
  · rw [List.all_eq_true]
    exact fun f hf => decide_eq_true (inames_slotFrame h3 f hf)

theorem signCode_eq (hC : Weierstrass.Law Spec.Secp256k1.curve) (u : Bool) :
    signCodeT (secp256k1CombCurveWith hC u) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgSecp256k1 (Proof.HmacTable.Arm.fnsOf vars) u).sign := rfl

theorem innerCode_eq (hC : Weierstrass.Law Spec.Secp256k1.curve) (u : Bool) :
    innerCodeT (secp256k1CombCurveWith hC u) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgSecp256k1 (Proof.HmacTable.Arm.fnsOf vars) u).inner := rfl

end VG.Proof.Ecdsa.Arm.Secp256k1.Scrub

namespace VG.Proof.Ecdsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- A state that satisfies verification's precondition with `n` bytes of stack. -/
theorem verifySecp256k1_sat (u : Bool) {n : Nat} (hn : n = 128 ∨ n = 144) :
    ∃ s, (Spec.Ecdsa.Secp256k1.inst.verifyHashContract
      (abi.withConsts (Proof.Ecdsa.Verify.Arm.Secp256k1.combVerifyK u)) n).pre s := by
  rcases hn with rfl | rfl <;> cases u <;>
    arm_frame_sat tables (tablesOk_two (by decide) Proof.Secp256k1.Arm.comb_words_length (Proof.Ecdsa.Arm.constTbl_length
        _) (by decide))

/-- `vg_ecdsa_secp256k1_verify`, or with `u` `vg_ecdsa_secp256k1_verify_umaal`, given the group law. -/
theorem verifySecp256k1 (hC : Weierstrass.Law Spec.Secp256k1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.verifySecp256k1 u)
      (Spec.Ecdsa.Secp256k1.inst.verifyHashContract
        ((abi.withConsts (Proof.Ecdsa.Verify.Arm.Secp256k1.combVerifyK u)).withFns (Impl.Ecdsa.Arm.secp256k1With u).verifyFns)
        144) 32 :=
  Proof.Ecdsa.Verify.Arm.Hash.framedVerify (I := Spec.Ecdsa.Secp256k1.inst) (F := 32) (off := 8)
    Proof.Ecdsa.Verify.secp256k1_len (by decide)
    (by cases u; exacts [Proof.Ecdsa.Verify.Arm.Secp256k1.combVerify_verified hC,
      Proof.Ecdsa.Verify.Arm.Secp256k1.combVerifyU_verified hC])
    Proof.Ecdsa.Verify.Arm.Secp256k1.convert_taint (Secp256k1.Scrub.verify_flat u)
    (Proof.Ecdsa.Verify.Arm.Secp256k1.hash_sat u) (verifySecp256k1_sat u (.inl rfl)) (verifySecp256k1_sat u (.inr rfl))
    (by cases u <;> decide)

/-- `vg_ecdsa_secp256k1_sign`, or with `u` `vg_ecdsa_secp256k1_sign_umaal`, given the group law. -/
theorem signSecp256k1 (hC : Weierstrass.Law Spec.Secp256k1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.signSecp256k1 (HmacTable.Arm.fnsOf HmacTable.Arm.vars) u)
      (Ecdsa.Rfc6979.Arm.specK Spec.Ecdsa.Rfc6979.Curves.secp256k1 (Secp256k1.combSignK u) HmacTable.Arm.vars
        (Ecdsa.Rfc6979.Arm.secp256k1CombCurveWith hC u).coreN 584 (Impl.Ecdsa.Arm.secp256k1With u).signFns) 32 := by
  have h₁ := Ecdsa.Rfc6979.Arm.Scrub.inner_stack_ofF (x := 8) (vs := HmacTable.Arm.vars) rfl (.inr rfl)
      (Secp256k1.Scrub.signCore_ok u)
    (Secp256k1.Scrub.innerCode_eq hC u)
  have h₂ := Ecdsa.Rfc6979.Arm.Scrub.sign_fns_ofF (x := 8) (vs := HmacTable.Arm.vars) rfl (.inr rfl)
      (Secp256k1.Scrub.signCore_ok u)
    (Secp256k1.Scrub.signCode_eq hC u)
  have h₃ := Ecdsa.Rfc6979.Arm.secp256k1T_verified hC u h₁
  have h₄ := Ecdsa.Rfc6979.Arm.Scrub.framedSignF (x := 8) (.inr rfl) (Secp256k1.Scrub.signCode_eq hC u) h₃ h₂
  exact h₄

end VG.Proof.Ecdsa.Arm.Fn
