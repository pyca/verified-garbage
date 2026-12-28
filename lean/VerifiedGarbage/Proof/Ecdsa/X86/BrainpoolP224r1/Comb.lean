module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Verified
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86Comb
public import VerifiedGarbage.Proof.BrainpoolP224r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP224r1.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.CombLit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Verified
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP224r1 on x86 (32-bit): the comb

brainpoolP224r1 with the comb of one accumulator (`TCombCfg.combS`: 18 combs of six
teeth and a top comb of 4, `brainpoolp224r1Comb`): the comb's shape and tables, the taint
checks of its code and of the stages of the signature around it, and the
stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP224r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp224r1Comb_ok (hI : Inv.InvSounds) : CfgOk brainpoolp224r1Comb :=
  (((brainpoolp224r1_ok hI).withComb brainpoolp224r1d).withShort _).withSelFn _

theorem brainpoolp224r1Comb_shape : CombOk brainpoolp224r1Comb brainpoolp224r1d :=
  ⟨by decide, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun _ _ => by decide, fun _ _ _ => by decide⟩

theorem comb_spec : Proof.BrainpoolP224r1.hcomb2Spec = sSpec 6 18 4 := by decide

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.BrainpoolP224r1.curve.n ((2 ^ (2 * (6 * 18 + 4)) - 1 - Spec.BrainpoolP224r1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.BrainpoolP224r1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

theorem comb_facts (hL : Law brainpoolp224r1Comb.C) : SFacts brainpoolp224r1Comb brainpoolp224r1d 18 4 := by
  have hR : GRows Spec.BrainpoolP224r1.curve (ptN Spec.BrainpoolP224r1.curve Proof.BrainpoolP224r1.hcomb2P) (sSpec 6 18 4)
      Impl.BrainpoolP224r1.hcomb2 := by
    rw [← comb_spec]; exact Proof.BrainpoolP224r1.hcomb2Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.BrainpoolP224r1.n_prime (by decide) (by decide),
    fun _ hk _ => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk,
    (fun _ _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

theorem brainpoolp224r1Comb_tables (hL : Law brainpoolp224r1Comb.C) : CombTbls brainpoolp224r1Comb := by
  intro d hd
  have he : brainpoolp224r1d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (18, 4) = some (J, w') from h))
  exact comb_facts hL

abbrev brainpoolp224r1W : List (BitVec 64) := brainpoolp224r1Comb.combWords brainpoolp224r1d

theorem brainpoolp224r1Comb_consts : brainpoolp224r1Comb.combConsts = [("VG_BRAINPOOLP224R1_COMB", brainpoolp224r1W)] := rfl

theorem brainpoolp224r1W_length : brainpoolp224r1W.length = 4672 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := brainpoolp224r1Comb.sPrep (Cfg.sN 6 18 4)
def scombCode : Prog isa := brainpoolp224r1Comb.scomb brainpoolp224r1d 18 4
def topPtrCode : Prog isa := .block ((brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).topPtr 18 brainpoolp224r1Comb.sPtr)
def top1Code : Prog isa := (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).topS 18 4 1 brainpoolp224r1Comb.sPtr true
def top0Code : Prog isa := (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).topS 18 4 0 brainpoolp224r1Comb.sPtr false
def stepCode : Prog isa := (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).stepS
def dblCode : Prog isa := Impl.Weierstrass.X86.fprog (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).F
  (Impl.Weierstrass.dblZAIP (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).S (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).A
    (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).D.x)
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).F (Impl.Weierstrass.ztohIP (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).A
    (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).D.x)) (.block (brainpoolp224r1Comb.scombCfg brainpoolp224r1d 18 4).outFix)
materialize_code sprepCode
materialize_code scombCode
materialize_code topPtrCode
materialize_code top1Code
materialize_code top0Code
materialize_code stepCode
materialize_code dblCode
materialize_code tailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSCT brainpoolp224r1Comb brainpoolp224r1d 18 4 where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  sprep := by
    change RelCT isa _ sprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  init := fun b => by
    change RelCT isa _ topPtrCode _
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  top1 := fun b => by
    change RelCT isa _ top1Code _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  top0 := fun b => by
    change RelCT isa _ top0Code _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  mov1 := fun b => by
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  mov0 := fun b => by
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  step := fun b => by
    change RelCT isa _ stepCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  dbl := fun b => by
    change RelCT isa _ dblCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := fun b => by
    change RelCT isa _ tailCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  sp := by
    change SpOk scombCode (20 + _)
    exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩
  short := rfl
  fix := fun _ _ _ h => by cases h
  woven := rfl
  looped := rfl
  folded := rfl

/-- The constant time of the comb, as the stages take it. -/
theorem brainpoolp224r1Comb_gMul (hL : Law brainpoolp224r1Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel brainpoolp224r1Comb brainpoolp224r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp224r1d) (brainpoolp224r1Comb_ok hI) rfl
    (gMulS_rel (brainpoolp224r1Comb_ok hI) hL (brainpoolp224r1Comb_tables hL) rfl rfl combCT)

def signPrepCode : Prog isa := brainpoolp224r1Comb.signPrep
def signTailCode : Prog isa := brainpoolp224r1Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT brainpoolp224r1Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signBrainpoolP224r1Comb brainpoolp224r1Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signBrainpoolP224r1Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.BrainpoolP224r1
