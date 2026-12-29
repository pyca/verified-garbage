module

public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP512r1
public import VerifiedGarbage.Proof.Ecdsa.Arm.Layout
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
public import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.Verified
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.ArmComb
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.Config
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.CombGenerator
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.SavedAbi
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombConsts
import VerifiedGarbage.Proof.Framework.Arm.TaintSym
import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.PlainSimp
meta import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.CombLit
meta import VerifiedGarbage.Proof.Framework.Arm.TaintSym
meta import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.ArmComb
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
public import VerifiedGarbage.Proof.Weierstrass.MulContract
meta import VerifiedGarbage.Proof.Weierstrass.MulContract

/-!
# ECDSA over brainpoolP512r1 on 32-bit ARM with the generator comb

`vg_ecdsa_brainpoolp512r1_sign` with `[k]G` by the shared signed seven-bit comb, whose
table is a read-only constant: the contract with the table, its constant
time, and `Verified`.
-/

@[expose] public section
namespace VG.Proof.Ecdsa.Arm.BrainpoolP512r1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm.TComb
open VG.Proof.Ecdsa.Arm

/-- The tables signing reads: the comb's, and the setup's constants. -/
abbrev combSignK (u : Bool) : List (String × List (BitVec 64)) := brainpoolp512r1CombConsts ++ (brainpoolp512r1With u).constsK

def combSignPre (u : Bool) (s : State) : Prop :=
  Pre (brainpoolp512r1With u) s (constRegs (combSignK u) s) ∧ ConstsOk (combSignK u) 0 s

def combSignPub (u : Bool) (s t : State) : Prop :=
  signArm.pub s t ∧ s.syms brainpoolp512r1Comb.tsym=t.syms brainpoolp512r1Comb.tsym ∧ s.syms (brainpoolp512r1With u).constSym=t.syms (brainpoolp512r1With u).constSym

theorem combSign_agree {u : Bool} {s t : State} (hs : combSignPre u s) (ht : combSignPre u t)
    (pub : combSignPub u s t) :
    VG.Arm.Taint.Agree τ₁ s t ∧ ∀ n ∈ [brainpoolp512r1Comb.tsym,(brainpoolp512r1With u).constSym], s.syms n = t.syms n :=
  ⟨agree₁ (agree₀ hs.1 ht.1 pub.1),fun n hn => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    exacts [pub.2.1,pub.2.2]⟩

/-- Signing up to its result: `out` is in `lr`, and the rest writes the signature. -/
theorem combSignUpTo_ok (hC : Law Spec.BrainpoolP512r1.curve) {u : Bool} {s₀ : State} (hp : combSignPre u s₀) :
    WP isa (piece (signBrainpoolP512r1CombWith u) 0) s₀ fun t => OutPub (scPtr s₀) (s₀.gpr .r0) t ∧
      WP isa (piece (signBrainpoolP512r1CombWith u) 1) t fun t => SignKeep (brainpoolp512r1With u) s₀ t ∧ SignPost (brainpoolp512r1With u) s₀ t := by
  have member : (brainpoolp512r1Comb.tsym,brainpoolp512r1CombWords)∈combSignK u := List.mem_cons_self
  have ht := tableMem_of_consts hp.2 member
  have hd := table_disjoint_of_consts hp.2 member
    (show scR s₀∈s₀.wr by rw [hp.1.wr]; simp)
  exact signUpTo_ok (brainpoolp512r1With_ok u) hC hp.1 fun _ S sy => comb_generator_stage hC S sy ht rfl hd

theorem combSign_ok (hC : Law Spec.BrainpoolP512r1.curve) {u : Bool} {s₀ : State} (hp : combSignPre u s₀) :
    WP isa (signBrainpoolP512r1CombWith u) s₀ fun t => SignKeep (brainpoolp512r1With u) s₀ t ∧ SignPost (brainpoolp512r1With u) s₀ t :=
  WP.seq (WP.mono (combSignUpTo_ok hC hp) fun _ h => h.2)

theorem combSign_ct (hC : Law Spec.BrainpoolP512r1.curve) : ConstantTime isa (combSignPre false) (combSignPub false) signBrainpoolP512r1Comb :=
  constantTime_out (A := taintSym [brainpoolp512r1Comb.tsym,(brainpoolp512r1With false).constSym]) τ₁
    (fun _ _ hs ht pub => combSign_agree hs ht pub)
    (fun _ _ pub => ⟨congrArg State.addr pub.1.2.2.2.2.2, pub.1.2.1⟩) rfl
    (fun _ h => WP.mono (combSignUpTo_ok hC h) fun _ h => h.1) (by native_taint_decide) (by native_taint_decide)

theorem combSignU_ct (hC : Law Spec.BrainpoolP512r1.curve) : ConstantTime isa (combSignPre true) (combSignPub true) signBrainpoolP512r1CombU :=
  constantTime_out (A := taintSymU [brainpoolp512r1Comb.tsym,(brainpoolp512r1With true).constSym]) τ₁
    (fun _ _ hs ht pub => combSign_agree hs ht pub)
    (fun _ _ pub => ⟨congrArg State.addr pub.1.2.2.2.2.2, pub.1.2.1⟩) rfl
    (fun _ h => WP.mono (combSignUpTo_ok hC h) fun _ h => h.1) (by native_taint_decide) (by native_taint_decide)

end VG.Proof.Ecdsa.Arm.BrainpoolP512r1
