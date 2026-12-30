module

import VerifiedGarbage.Proof.Framework.Arm.CodeFp
import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Ecdsa.ArmShared
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.SharedCore
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.TableSat
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.CombGenerator
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Comb
import VerifiedGarbage.Proof.Ecdsa.Arm.SavedAbi
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.CombLit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.CombGenerator
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Comb
meta import VerifiedGarbage.Proof.Ecdsa.Arm.SavedAbi
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.CombLit
meta import VerifiedGarbage.Proof.Framework.PlainSimp
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Blocks
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Verified
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Blocks
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP

/-! ### `Ecdsa.Rfc6979.Arm.BrainpoolP224r1`, which only this module used -/

section

/-!
# Deterministic ECDSA on 32-bit ARM: brainpoolP224r1

brainpoolP224r1 as the proof's curve (`brainpoolp224r1`): scalars of 28 bytes in 4 64-bit words, the order
`n` of exactly 224 bits with `2^224 < 2 n`, and `vg_ecdsa_brainpoolp224r1_sign`, proven
correct (given the group law) and constant time against its contract
(`coreK` at brainpoolP224r1's sizes, which is `Proof.Ecdsa.Arm.BrainpoolP224r1.signArm`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.Arm

open VG VG.Arm

theorem brainpoolp224r1_nBits : Spec.Ecdsa.nBits Spec.BrainpoolP224r1.curve = 224 := by
  show Spec.BrainpoolP224r1.curve.n.log2 + 1 = 224
  have h₁ : 223 ≤ Spec.BrainpoolP224r1.curve.n.log2 := (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h₂ : Spec.BrainpoolP224r1.curve.n.log2 < 224 := (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h₁, h₂]

end VG.Proof.Ecdsa.Rfc6979.Arm

end

end

/-! Deterministic brainpoolP224r1/SHA-224 signing through the generator comb: the comb
signer as RFC 6979's core (`brainpoolp224r1CombCurve`), and the contract with its table. -/

@[expose] public section
namespace VG.Proof.Ecdsa.Rfc6979.Arm
open VG VG.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.BrainpoolP224r1

theorem brainpoolp224r1_comb_core_pre {u : Bool} {s : State}
    (h : (coreK Impl.Ecdsa.Arm.brainpoolp224r1 (combSignK u)).pre s) : combSignPre u s := by
  have hk := constsOk_of_core h
  obtain ⟨rd,wr,os,ds,hs,ks,oa,sa,fo,fd,fh,fk,fs,sp,-⟩ := h
  exact ⟨⟨rd,wr,os,ds,hs,ks,oa,sa,fo,fd,fh,fk,fs,sp,tbl_of_consts hk
    (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [wr]; simp)⟩,hk⟩

theorem brainpoolp224r1_comb_core_ctWith (u : Bool)
    (hct : ConstantTime isa (combSignPre u) (combSignPub u) (Impl.Ecdsa.Arm.signBrainpoolP224r1CombWith u)) : ConstantTime isa
    (coreK Impl.Ecdsa.Arm.brainpoolp224r1 (combSignK u)).pre
    (coreK Impl.Ecdsa.Arm.brainpoolp224r1 (combSignK u)).pub (Impl.Ecdsa.Arm.signBrainpoolP224r1CombWith u) := by
  intro s t ts tt s' t' hs ht pub e1 e2
  obtain ⟨sp,h0,h1,h2,h3,arg,sy⟩ := pub
  exact hct s t ts tt s' t' (brainpoolp224r1_comb_core_pre hs) (brainpoolp224r1_comb_core_pre ht)
    ⟨⟨sp,h0,h1,h2,h3,arg⟩,sy (brainpoolp224r1Comb.tsym, brainpoolp224r1CombWords) List.mem_cons_self,
      sy ((Impl.Ecdsa.Arm.brainpoolp224r1With u).constSym, (Impl.Ecdsa.Arm.brainpoolp224r1With u).constTbl)
        (List.mem_append_right _ (List.mem_singleton_self _))⟩ e1 e2

theorem brainpoolp224r1_comb_core_X (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool) (s : State)
    (hs : (coreK Impl.Ecdsa.Arm.brainpoolp224r1 (combSignK u)).pre s) :
    ∃ t s', Exec isa (Impl.Ecdsa.Arm.signBrainpoolP224r1CombWith u) s t s' ∧ abiPreserved s s' ∧
      (coreK Impl.Ecdsa.Arm.brainpoolp224r1 (combSignK u)).post s s' := by
  obtain ⟨tr,t,exec,keep,post⟩ := combSign_ok hL (u := u) (brainpoolp224r1_comb_core_pre hs)
  refine ⟨tr,t,exec,abi_of_saved keep.saved (Exec.fp (by cases u <;> lit_decide) exec) keep.sp,?_⟩
  simp only [coreK,coreSigOf]
  rw [show (t.gpr .r1++t.gpr .r0).setWidth 32=t.gpr .r0 from BitVec.setWidth_append_eq_right]
  exact post

theorem brainpoolp224r1_comb_core_flat (u : Bool) : Rec.flat (Impl.Ecdsa.Arm.signBrainpoolP224r1CombWith u) = true := by
  cases u <;> lit_decide

/-- `vg_ecdsa_brainpoolp224r1_sign_k`, or with `u` its `_umaal` variant: the call of the body that both share. -/
abbrev brainpoolp224r1Core (u : Bool) : Prog isa :=
  (Impl.Ecdsa.Arm.brainpoolp224r1With u).shared 32 1 (Impl.Ecdsa.Arm.brainpoolp224r1With u).signFns "vg_ecdsa_brainpoolp224r1_sign_k_core"
    (Impl.Ecdsa.Arm.signBrainpoolP224r1CombWith u)

/-- brainpoolP224r1 with the generator comb, with the group law `hL`, calling
`vg_ecdsa_brainpoolp224r1_sign_k`, or with `u` its `_umaal` variant. -/
def brainpoolp224r1CombCurveWith (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool) : RfcCurve where
  E := Impl.Ecdsa.Arm.brainpoolp224r1
  inst := Spec.Ecdsa.BrainpoolP224r1.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inl rfl), .inr ⟨rfl, rfl⟩, brainpoolp224r1_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := by show 8 * 28 - Spec.Ecdsa.nBits Spec.BrainpoolP224r1.curve = 0; rw [brainpoolp224r1_nBits]
  coreN := if u then "vg_ecdsa_brainpoolp224r1_sign_k" ++ "_umaal" else "vg_ecdsa_brainpoolp224r1_sign_k"
  coreConsts := combSignK u
  coreC := brainpoolp224r1Core u
  coreFns := (Impl.Ecdsa.Arm.brainpoolp224r1With u).signFns
  coreExtra := 8
  coreX := slotCore_runs (x := 8) (off := 8) _ (brainpoolp224r1_comb_core_X hL u)
    (brainpoolp224r1_comb_core_ctWith u (by cases u; exacts [combSign_ct hL, combSignU_ct hL])) (brainpoolp224r1_comb_core_flat u)
    (by cases u <;> decide)
  coreCT := slotCore_ct (x := 8) (off := 8) _ (brainpoolp224r1_comb_core_X hL u)
    (brainpoolp224r1_comb_core_ctWith u (by cases u; exacts [combSign_ct hL, combSignU_ct hL])) (brainpoolp224r1_comb_core_flat u)
    (by cases u <;> decide)
  coreStack := by
    show FrameStack.armStack (Impl.Arm.slotFrame ..) ≤ 32
    rw [Rec.armStack_slotFrame, (Rec.flat_facts (Rec.flat_renameCalls _ (brainpoolp224r1_comb_core_flat u))).2.1]
  coreFp := noFp_of_fpOk (Rec.fpOk_slotFrame (Rec.flat_fpOk (Rec.flat_renameCalls _ (brainpoolp224r1_comb_core_flat u))))
  bodyN := "vg_ecdsa_brainpoolp224r1_sign_rfc6979"
  blk := by rfcT_decide
  bodyFp := by decide +kernel

/-! ## With the tables of every hash function with HMAC -/

theorem brainpoolp224r1T_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool)
    (hst : VG.Arm.FrameStack.armStack (innerCodeT (brainpoolp224r1CombCurveWith hL u) Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1.tries
        HmacTable.Arm.vars) ≤ 552) :
    Verified Arm.target (signCodeT (brainpoolp224r1CombCurveWith hL u) Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1.tries HmacTable.Arm.vars)
      (specK Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1 (combSignK u) HmacTable.Arm.vars (brainpoolp224r1CombCurveWith hL u).coreN 568
        (Impl.Ecdsa.Arm.brainpoolp224r1With u).signFns) ∧
      ∃ s, (specK Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1 (combSignK u) HmacTable.Arm.vars (brainpoolp224r1CombCurveWith hL u).coreN 584
        (Impl.Ecdsa.Arm.brainpoolp224r1With u).signFns).pre s :=
  twoT_verified (R := brainpoolp224r1CombCurveWith hL u) ⟨rfl, by decide, by decide⟩ hst rfl (by decide) rfl (by decide)
    (by cases u <;> decide) (by cases u <;> decide)
    (by rw [Proof.BrainpoolP224r1.Arm.comb_words_length]; decide) (by rw [constTbl_length]; cases u <;> decide)

end VG.Proof.Ecdsa.Rfc6979.Arm
