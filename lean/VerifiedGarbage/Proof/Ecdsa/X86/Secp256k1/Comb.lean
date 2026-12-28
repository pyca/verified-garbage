module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.Secp256k1.Verified
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86Comb
public import VerifiedGarbage.Proof.Secp256k1.HComb2
import VerifiedGarbage.Proof.Secp256k1.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.Secp256k1.CombLit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.Secp256k1.Verified
meta import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.Secp256k1.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over secp256k1 on x86 (32-bit): the comb

secp256k1 with the comb of one accumulator (`TCombCfg.combS`: 21 combs of six
teeth and a top comb of 2, `secp256k1Comb`): the comb's shape and tables, the taint
checks of its code and of the stages of the signature around it, and the
stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.Secp256k1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem secp256k1Comb_ok (hI : Inv.InvSounds) : CfgOk secp256k1Comb := (((secp256k1_ok hI).withComb secp256k1d).withShort _).withSelFn _

theorem secp256k1Comb_shape : CombOk secp256k1Comb secp256k1d :=
  ⟨by decide, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun _ h => absurd h (by decide), fun _ h _ => absurd h (by decide)⟩

theorem comb_spec : Proof.Secp256k1.hcomb2Spec = sSpec 6 21 2 := by decide

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.Secp256k1.curve.n ((2 ^ (2 * (6 * 21 + 2)) - 1 - Spec.Secp256k1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.Secp256k1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

theorem comb_facts (hL : Law secp256k1Comb.C) : SFacts secp256k1Comb secp256k1d 21 2 := by
  have hR : GRows Spec.Secp256k1.curve (ptN Spec.Secp256k1.curve Proof.Secp256k1.hcomb2P) (sSpec 6 21 2)
      Impl.Secp256k1.hcomb2 := by
    rw [← comb_spec]; exact Proof.Secp256k1.hcomb2Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.Secp256k1.n_prime (by decide) (by decide),
    fun _ hk _ => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk,
    (fun _ _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

theorem secp256k1Comb_tables (hL : Law secp256k1Comb.C) : CombTbls secp256k1Comb := by
  intro d hd
  have he : secp256k1d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (21, 2) = some (J, w') from h))
  exact comb_facts hL

abbrev secp256k1W : List (BitVec 64) := secp256k1Comb.combWords secp256k1d

theorem secp256k1Comb_consts : secp256k1Comb.combConsts = [("VG_SECP256K1_COMB", secp256k1W)] := rfl

theorem secp256k1W_length : secp256k1W.length = 5392 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := secp256k1Comb.sPrep (Cfg.sN 6 21 2)
def scombCode : Prog isa := secp256k1Comb.scomb secp256k1d 21 2
def topPtrCode : Prog isa := .block ((secp256k1Comb.scombCfg secp256k1d 21 2).topPtr 21 secp256k1Comb.sPtr)
def top1Code : Prog isa := (secp256k1Comb.scombCfg secp256k1d 21 2).topS 21 2 1 secp256k1Comb.sPtr true
def top0Code : Prog isa := (secp256k1Comb.scombCfg secp256k1d 21 2).topS 21 2 0 secp256k1Comb.sPtr false
def stepCode : Prog isa := (secp256k1Comb.scombCfg secp256k1d 21 2).stepS
def dblCode : Prog isa := Impl.Weierstrass.X86.fprog (secp256k1Comb.scombCfg secp256k1d 21 2).F
  (Impl.Weierstrass.dblZAIP (secp256k1Comb.scombCfg secp256k1d 21 2).S (secp256k1Comb.scombCfg secp256k1d 21 2).A
    (secp256k1Comb.scombCfg secp256k1d 21 2).D.x)
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (secp256k1Comb.scombCfg secp256k1d 21 2).F (Impl.Weierstrass.ztohIP (secp256k1Comb.scombCfg secp256k1d 21 2).A
    (secp256k1Comb.scombCfg secp256k1d 21 2).D.x)) (.block (secp256k1Comb.scombCfg secp256k1d 21 2).outFix)
materialize_code sprepCode
materialize_code scombCode
materialize_code topPtrCode
materialize_code top1Code
materialize_code top0Code
materialize_code stepCode
materialize_code dblCode
materialize_code tailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSCT secp256k1Comb secp256k1d 21 2 where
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
theorem secp256k1Comb_gMul (hL : Law secp256k1Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel secp256k1Comb secp256k1d scratchSecond :=
  GMulRel.of_body (d := secp256k1d) (secp256k1Comb_ok hI) rfl
    (gMulS_rel (secp256k1Comb_ok hI) hL (secp256k1Comb_tables hL) rfl rfl combCT)

def signPrepCode : Prog isa := secp256k1Comb.signPrep
def signTailCode : Prog isa := secp256k1Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT secp256k1Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signSecp256k1Comb secp256k1Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signSecp256k1Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.Secp256k1
