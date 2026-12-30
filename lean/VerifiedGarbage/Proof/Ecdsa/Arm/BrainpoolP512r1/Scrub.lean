module

public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.ArmFn
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.BrainpoolP512r1Comb
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.Comb
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Shared
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP512r1
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.CombGenerator
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# ECDSA over BrainpoolP512r1 on 32-bit ARM, without secret residue

Both variants of `vg_ecdsa_brainpoolp512r1_verify` share one body, which calls the
field operations by their addresses, from a frame that holds those within the hash's
frame: it has no frame of its own (`verify_flat`), and
`Verify.Arm.Hash.framedVerify` proves the rest for any curve.
Those of `vg_ecdsa_brainpoolp512r1_sign` share the body of their core in the same way
(`Rfc6979.Arm.brainpoolp512r1Core`), and otherwise call indirectly only the HMAC
functions of their table, from frames within the stack their contract
reserves, and their postcondition reads the memory on return only at
`out`: what the cleanup needs of signing's code follows, for any curve, from
`Rfc6979.Arm.Scrub.sign_okT` and from what the core states of its own code
(`signCore_ok`); `signCode_eq` is that the code `cfgT` builds is that of
`Impl.Ecdsa.Arm.Fn.signCfgBrainpoolP512r1`, written without the group law that the curve's
`RfcCurve` carries proofs of.
All are emitted followed by a wipe of the stack their contract reserves and
by instructions that set the registers a callee may
change, but the result, and the flags to constants.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.BrainpoolP512r1.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Arm.Rec
open VG.Proof.Ecdsa.Rfc6979.Arm (signCodeT innerCodeT brainpoolp512r1CombCurveWith brainpoolp512r1Core brainpoolp512r1_comb_core_flat)
open VG.Proof.Rsa.Arm.Scrub (CodeOkT)
open VG.Proof.HmacTable.Arm (tables vars)

theorem verifyF_flat : flat (Impl.Ecdsa.Arm.VerifyHash.hashed 64 false Impl.Ecdsa.Arm.verifyBrainpoolP512r1Comb) = true := by
  lit_decide

theorem verifyU_flat : flat (Impl.Ecdsa.Arm.VerifyHash.hashed 64 false Impl.Ecdsa.Arm.verifyBrainpoolP512r1CombU) = true := by
  lit_decide

/-- Verification's code after the frame of the hash's buffer has no frames. -/
theorem verify_flat (u : Bool) :
    flat (Impl.Ecdsa.Arm.VerifyHash.hashed 64 false (Impl.Ecdsa.Arm.verifyBrainpoolP512r1CombWith u)) = true := by
  cases u <;> [exact verifyF_flat; exact verifyU_flat]

/-- What the cleanup needs of the core: the frame of its slots, and indirect calls only of the field operations. -/
theorem signCore_ok (u : Bool) : CodeOkT (brainpoolp512r1Core u) 32 (Impl.Ecdsa.Arm.brainpoolp512r1With u).signFns := by
  have hb := flat_renameCalls (Impl.Ecdsa.Arm.brainpoolp512r1With u).sharedName (brainpoolp512r1_comb_core_flat u)
  obtain ⟨-, h2, h3⟩ := flat_facts hb
  refine ⟨Nat.le_of_eq ?_, ?_, fpOk_slotFrame (flat_fpOk hb)⟩
  · rw [brainpoolp512r1Core, Impl.Ecdsa.Arm.Cfg.shared, armStack_slotFrame, h2]
  · rw [List.all_eq_true]
    exact fun f hf => decide_eq_true (inames_slotFrame h3 f hf)

theorem signCode_eq (hC : Weierstrass.Law Spec.BrainpoolP512r1.curve) (u : Bool) :
    signCodeT (brainpoolp512r1CombCurveWith hC u) Spec.Ecdsa.Rfc6979.Curves.brainpoolp512r1.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgBrainpoolP512r1 (Proof.HmacTable.Arm.fnsOf vars) u).sign := rfl

theorem innerCode_eq (hC : Weierstrass.Law Spec.BrainpoolP512r1.curve) (u : Bool) :
    innerCodeT (brainpoolp512r1CombCurveWith hC u) Spec.Ecdsa.Rfc6979.Curves.brainpoolp512r1.tries vars =
      (Impl.Ecdsa.Arm.Fn.signCfgBrainpoolP512r1 (Proof.HmacTable.Arm.fnsOf vars) u).inner := rfl

end VG.Proof.Ecdsa.Arm.BrainpoolP512r1.Scrub

namespace VG.Proof.Ecdsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- A state that satisfies verification's precondition with `n` bytes of stack. -/
theorem verifyBrainpoolP512r1_sat (u : Bool) {n : Nat} (hn : n = 128 ∨ n = 144) :
    ∃ s, (Spec.Ecdsa.BrainpoolP512r1.inst.verifyHashContract
      (abi.withConsts (Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.combVerifyK u)) n).pre s := by
  rcases hn with rfl | rfl <;> cases u <;>
    arm_frame_sat tables (tablesOk_two (by decide) Proof.BrainpoolP512r1.Arm.comb_words_length (Proof.Ecdsa.Arm.constTbl_length
        _) (by decide))

/-- `vg_ecdsa_brainpoolp512r1_verify`, or with `u` `vg_ecdsa_brainpoolp512r1_verify_umaal`, given the group law. -/
theorem verifyBrainpoolP512r1 (hC : Weierstrass.Law Spec.BrainpoolP512r1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.verifyBrainpoolP512r1 u)
      (Spec.Ecdsa.BrainpoolP512r1.inst.verifyHashContract
        ((abi.withConsts (Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.combVerifyK u)).withFns (Impl.Ecdsa.Arm.brainpoolp512r1With u).verifyFns)
        144) 32 :=
  Proof.Ecdsa.Verify.Arm.Hash.framedVerify (I := Spec.Ecdsa.BrainpoolP512r1.inst) (F := 32) (off := 8)
    Proof.Ecdsa.Verify.brainpoolP512r1_len (by decide)
    (by cases u; exacts [Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.combVerify_verified hC,
      Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.combVerifyU_verified hC])
    Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.convert_taint (BrainpoolP512r1.Scrub.verify_flat u)
    (Proof.Ecdsa.Verify.Arm.BrainpoolP512r1.hash_sat u) (verifyBrainpoolP512r1_sat u (.inl rfl)) (verifyBrainpoolP512r1_sat u (.inr rfl))
    (by cases u <;> decide)

/-- `vg_ecdsa_brainpoolp512r1_sign`, or with `u` `vg_ecdsa_brainpoolp512r1_sign_umaal`, given the group law. -/
theorem signBrainpoolP512r1 (hC : Weierstrass.Law Spec.BrainpoolP512r1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.Ecdsa.Arm.Fn.signBrainpoolP512r1 (HmacTable.Arm.fnsOf HmacTable.Arm.vars) u)
      (Ecdsa.Rfc6979.Arm.specK Spec.Ecdsa.Rfc6979.Curves.brainpoolp512r1 (BrainpoolP512r1.combSignK u) HmacTable.Arm.vars
        (Ecdsa.Rfc6979.Arm.brainpoolp512r1CombCurveWith hC u).coreN 584 (Impl.Ecdsa.Arm.brainpoolp512r1With u).signFns) 32 := by
  have h₁ := Ecdsa.Rfc6979.Arm.Scrub.inner_stack_ofF (x := 8) (vs := HmacTable.Arm.vars) rfl (.inr rfl)
      (BrainpoolP512r1.Scrub.signCore_ok u)
    (BrainpoolP512r1.Scrub.innerCode_eq hC u)
  have h₂ := Ecdsa.Rfc6979.Arm.Scrub.sign_fns_ofF (x := 8) (vs := HmacTable.Arm.vars) rfl (.inr rfl)
      (BrainpoolP512r1.Scrub.signCore_ok u)
    (BrainpoolP512r1.Scrub.signCode_eq hC u)
  have h₃ := Ecdsa.Rfc6979.Arm.brainpoolp512r1T_verified hC u h₁
  have h₄ := Ecdsa.Rfc6979.Arm.Scrub.framedSignF (x := 8) (.inr rfl) (BrainpoolP512r1.Scrub.signCode_eq hC u) h₃ h₂
  exact h₄

end VG.Proof.Ecdsa.Arm.Fn
