module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombWCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.Config
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86Comb
public import VerifiedGarbage.Proof.BrainpoolP512r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP512r1.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.CombLit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombWCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.Config
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP512r1 on x86 (32-bit): the comb

brainpoolP512r1 with the comb of one accumulator (`TCombCfg.combSL`: 42 combs of six
teeth and a top comb of 4, its rounds one loop, `brainpoolp512r1Comb`): the comb's shape and tables, the taint
checks of its code and of the stages of the signature around it, and the
stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP512r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp512r1Comb_ok : CfgOk brainpoolp512r1Comb :=
  (((brainpoolp512r1_ok).withComb brainpoolp512r1d).withShort _).withLooped _

theorem brainpoolp512r1Comb_shape : CombOk brainpoolp512r1Comb brainpoolp512r1d :=
  ⟨by decide, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun _ h => absurd h (by decide), fun _ h _ => absurd h (by decide)⟩

theorem comb_spec : Proof.BrainpoolP512r1.hcomb2Spec = sSpec 6 42 4 := by decide

set_option exponentiation.threshold 512 in
/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.BrainpoolP512r1.curve.n ((2 ^ (2 * (6 * 42 + 4)) - 1 - Spec.BrainpoolP512r1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.BrainpoolP512r1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

set_option exponentiation.threshold 512 in
theorem comb_facts (hL : Law brainpoolp512r1Comb.C) : SFacts brainpoolp512r1Comb brainpoolp512r1d 42 4 := by
  have hR : GRows Spec.BrainpoolP512r1.curve (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P) (sSpec 6 42 4)
      Impl.BrainpoolP512r1.hcomb2 := by
    rw [← comb_spec]; exact Proof.BrainpoolP512r1.hcomb2Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.BrainpoolP512r1.n_prime (by decide) (by decide),
    fun _ hk _ => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk,
    (fun _ _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

theorem brainpoolp512r1Comb_tables (hL : Law brainpoolp512r1Comb.C) : CombTbls brainpoolp512r1Comb := by
  intro d hd
  have he : brainpoolp512r1d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (42, 4) = some (J, w') from h))
  exact comb_facts hL

abbrev brainpoolp512r1W : List (BitVec 64) := brainpoolp512r1Comb.combWords brainpoolp512r1d

theorem brainpoolp512r1Comb_consts : brainpoolp512r1Comb.combConsts = [("VG_BRAINPOOLP512R1_COMB", brainpoolp512r1W)] := rfl

theorem brainpoolp512r1W_length : brainpoolp512r1W.length = 21632 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := brainpoolp512r1Comb.sPrep (Cfg.sN 6 42 4)
def scombCode : Prog isa := brainpoolp512r1Comb.scomb brainpoolp512r1d 42 4
def initCode : Prog isa := .block ((brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).topPtr 42 brainpoolp512r1Comb.sPtr ++
  [.mov .esi (.imm (BitVec.ofNat 32 (Impl.Weierstrass.X86.TCombCfg.hctr 42 1)))])
def topCode : Prog isa := (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).lTop 42 4 brainpoolp512r1Comb.sPtr
def stepCode : Prog isa := (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).stepS
def rtailCode : Prog isa :=
  .seq (.block [Impl.Weierstrass.X86.testCounter]) <| .ite .e (.block []) <|
    .seq (Impl.Weierstrass.X86.fprog (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).F (Impl.Weierstrass.dblZAIP (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).S (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).A (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).D.x)) <|
    .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 42)),
      Impl.Weierstrass.X86.testCounter]
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).F (Impl.Weierstrass.ztohIP (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).A
    (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).D.x)) (.block (brainpoolp512r1Comb.scombCfg brainpoolp512r1d 42 4).outFix)
materialize_code sprepCode
materialize_code scombCode
materialize_code initCode
materialize_code topCode
materialize_code stepCode
materialize_code rtailCode
materialize_code tailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSLCT brainpoolp512r1Comb brainpoolp512r1d 42 4 where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  sprep := by
    change RelCT isa _ sprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  init := fun b => by
    change RelCT isa _ initCode _
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  top := fun b => by
    change RelCT isa _ topCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  adv := fun b => by
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  step := fun b => by
    change RelCT isa _ stepCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  rtail := fun b => by
    change RelCT isa _ rtailCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := fun b => by
    change RelCT isa _ tailCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  sp := by
    change SpOk scombCode (20 + _)
    exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩
  short := rfl
  woven := rfl
  looped := rfl
  fix := fun _ _ _ h => by cases h

/-- The constant time of the comb, as the stages take it. -/
theorem brainpoolp512r1Comb_gMul (hL : Law brainpoolp512r1Comb.C) {scratchSecond : Bool} :
    GMulRel brainpoolp512r1Comb brainpoolp512r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp512r1d) (brainpoolp512r1Comb_ok) rfl
    (gMulSL_rel (brainpoolp512r1Comb_ok) hL (brainpoolp512r1Comb_tables hL) rfl rfl combCT)

def signPrepCode : Prog isa := brainpoolp512r1Comb.signPrep
def signTailCode : Prog isa := brainpoolp512r1Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT brainpoolp512r1Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signBrainpoolP512r1Comb brainpoolp512r1Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signBrainpoolP512r1Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.BrainpoolP512r1
