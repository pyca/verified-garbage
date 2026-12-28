module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.Verified
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86Comb
public import VerifiedGarbage.Proof.BrainpoolP320r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP320r1.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.CombLit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.Verified
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP320r1 on x86 (32-bit): the comb

brainpoolP320r1 with the comb of one accumulator (`TCombCfg.combS`: 26 combs of six
teeth and a top comb of 4, `brainpoolp320r1Comb`): the comb's shape and tables, the taint
checks of its code and of the stages of the signature around it, and the
stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP320r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp320r1Comb_ok : CfgOk brainpoolp320r1Comb := ((brainpoolp320r1_ok).withComb brainpoolp320r1d).withShort _ |>.withRowR _ |>.withSelFn _

theorem brainpoolp320r1Comb_shape : CombOk brainpoolp320r1Comb brainpoolp320r1d :=
  ⟨by decide, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun _ h => absurd h (by decide), fun _ h _ => absurd h (by decide)⟩

theorem comb_spec : Proof.BrainpoolP320r1.hcomb2Spec = sSpec 6 26 4 := by decide

set_option exponentiation.threshold 512 in
/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.BrainpoolP320r1.curve.n ((2 ^ (2 * (6 * 26 + 4)) - 1 - Spec.BrainpoolP320r1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.BrainpoolP320r1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

set_option exponentiation.threshold 512 in
theorem comb_facts (hL : Law brainpoolp320r1Comb.C) : SFacts brainpoolp320r1Comb brainpoolp320r1d 26 4 := by
  have hR : GRows Spec.BrainpoolP320r1.curve (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcomb2P) (sSpec 6 26 4)
      Impl.BrainpoolP320r1.hcomb2 := by
    rw [← comb_spec]; exact Proof.BrainpoolP320r1.hcomb2Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.BrainpoolP320r1.n_prime (by decide) (by decide),
    fun _ hk _ => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk,
    (fun _ _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

theorem brainpoolp320r1Comb_tables (hL : Law brainpoolp320r1Comb.C) : CombTbls brainpoolp320r1Comb := by
  intro d hd
  have he : brainpoolp320r1d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (26, 4) = some (J, w') from h))
  exact comb_facts hL

abbrev brainpoolp320r1W : List (BitVec 64) := brainpoolp320r1Comb.combWords brainpoolp320r1d

theorem brainpoolp320r1Comb_consts : brainpoolp320r1Comb.combConsts = [("VG_BRAINPOOLP320R1_COMB", brainpoolp320r1W)] := rfl

theorem brainpoolp320r1W_length : brainpoolp320r1W.length = 8400 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := brainpoolp320r1Comb.sPrep (Cfg.sN 6 26 4)
def scombCode : Prog isa := brainpoolp320r1Comb.scomb brainpoolp320r1d 26 4
def topPtrCode : Prog isa := .block ((brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).topPtr 26 brainpoolp320r1Comb.sPtr)
def top1Code : Prog isa := (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).topS 26 4 1 brainpoolp320r1Comb.sPtr true
def top0Code : Prog isa := (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).topS 26 4 0 brainpoolp320r1Comb.sPtr false
def stepCode : Prog isa := (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).stepS
def dblCode : Prog isa := Impl.Weierstrass.X86.fprog (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).F
  (Impl.Weierstrass.dblZAIP (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).S (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).A
    (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).D.x)
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).F (Impl.Weierstrass.ztohIP (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).A
    (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).D.x)) (.block (brainpoolp320r1Comb.scombCfg brainpoolp320r1d 26 4).outFix)
materialize_code sprepCode
materialize_code scombCode
materialize_code topPtrCode
materialize_code top1Code
materialize_code top0Code
materialize_code stepCode
materialize_code dblCode
materialize_code tailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSCT brainpoolp320r1Comb brainpoolp320r1d 26 4 where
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
    change SpOk scombCode 20
    exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩
  short := rfl
  fix := fun _ _ _ h => by cases h
  woven := rfl
  looped := rfl
  folded := rfl

/-- The constant time of the comb, as the stages take it. -/
theorem brainpoolp320r1Comb_gMul (hL : Law brainpoolp320r1Comb.C) {scratchSecond : Bool} :
    GMulRel brainpoolp320r1Comb brainpoolp320r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp320r1d) (brainpoolp320r1Comb_ok) rfl
    (gMulS_rel (brainpoolp320r1Comb_ok) hL (brainpoolp320r1Comb_tables hL) rfl rfl combCT)

def signPrepCode : Prog isa := brainpoolp320r1Comb.signPrep
def signTailCode : Prog isa := brainpoolp320r1Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT brainpoolp320r1Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signBrainpoolP320r1Comb brainpoolp320r1Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signBrainpoolP320r1Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.BrainpoolP320r1
