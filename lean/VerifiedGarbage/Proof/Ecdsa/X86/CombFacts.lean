module
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.CombLays
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Impl.Ecdsa.P256.X86Comb
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
import VerifiedGarbage.Proof.Ecdsa.X86.Verified
public import VerifiedGarbage.Proof.P256.HComb7
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.CombLit
import VerifiedGarbage.Proof.Ecdsa.X86.CombStagesCT
import VerifiedGarbage.Proof.Ecdsa.X86.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Impl.Ecdsa.P256.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# P-256's comb on x86 (32-bit)

P-256 with the comb of one accumulator (`TCombCfg.combS`: 18 combs of seven
teeth and a top comb of 2, `p256Comb`), whose last addition fails only for
`k = 2731` and `n - 2731` (`comb_last`), which `Cfg.sFix` sets after it
(`FixOk`, from `Proof/P256/HComb7.lean`): the comb's shape and tables, the
taint checks of its code and of the stages of the signature around it, and
the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p256Comb_ok (hI : Weierstrass.X86.Inv.InvSounds) : CfgOk p256Comb :=
  ((((p256_ok hI).withComb p256d).withShort _).withFix _).withSelFn _

/-- No instruction of the comb signature writes `esp`, and its calls use 24
bytes of stack. -/
theorem signComb_sp : X86.SpOk signP256Comb p256Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signP256Comb = true := by lit_decide

theorem signComb_spMul : X86.SpOk (p256Comb.signWithMul p256Comb.gMul) 24 :=
  X86.SpOk.right (a := p256Comb.tableAddr) signComb_sp

theorem signComb_spPrep : X86.SpOk p256Comb.signPrep p256Comb.stk :=
  X86.SpOk.left signComb_spMul

theorem signComb_spG : X86.SpOk p256Comb.gMul 24 :=
  X86.SpOk.left (X86.SpOk.right (a := p256Comb.signPrep) signComb_spMul)

theorem signComb_spTail : X86.SpOk p256Comb.signTail p256Comb.stk :=
  X86.SpOk.right (X86.SpOk.right (a := p256Comb.signPrep) signComb_spMul)

theorem p256Comb_shape : CombOk p256Comb p256d :=
  ⟨by decide, by decide, fun _ => by decide, fun h => Bool.noConfusion h,
    fun _ h => absurd h (by decide), fun _ h _ => absurd h (by decide)⟩

theorem p256Comb_am3 : AM3 p256Comb.C := by unfold AM3; decide +kernel

theorem comb_spec : Proof.P256.hcomb7Spec = sSpec 7 18 2 := by decide

/-- Only `k = 2731` and `k = n - 2731` below `n` make the comb's last addition
exceptional. -/
theorem comb_last :
    evCheckX Spec.P256.curve.n ((2 ^ (2 * (7 * 18 + 2)) - 1 - Spec.P256.curve.n) / 2) 7
      (fun b => 2 * evDig 7 0 b) ((Spec.P256.curve.n + 1) / 2 : Nat) 2731 = true := by
  decide +kernel

theorem comb_facts (hL : Law p256Comb.C) : SFacts p256Comb p256d 18 2 := by
  have hR : GRows Spec.P256.curve (ptN Spec.P256.curve Proof.P256.hcomb7P) (sSpec 7 18 2) Impl.P256.hcomb7 := by
    rw [← comb_spec]; exact Proof.P256.hcomb7Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.P256.n_prime (by decide) (by decide),
    fun _ hk hx => lastSafeX_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk
      (hx _ _ _ rfl).1 (hx _ _ _ rfl).2,
    fun _ _ _ h => by
      cases h
      exact ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, Proof.P256.mul2731 hL,
        Proof.P256.mulN2731 hL⟩,
    (fun h => by cases h), (fun h => by cases h)⟩

theorem p256Comb_tables (hL : Law p256Comb.C) : CombTbls p256Comb := by
  intro d hd
  have he : p256d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (18, 2) = some (J, w') from h))
  exact comb_facts hL

abbrev p256W : List (BitVec 64) := p256Comb.combWords p256d

theorem p256Comb_consts : p256Comb.combConsts = [("VG_P256_COMB", p256W)] := rfl

theorem p256W_length : p256W.length = 9232 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := p256Comb.sPrep (Cfg.sN 7 18 2)
def scombCode : Prog isa := p256Comb.scomb p256d 18 2
def topPtrCode : Prog isa := .block ((p256Comb.scombCfg p256d 18 2).topPtr 18 p256Comb.sPtr)
def top1Code : Prog isa := (p256Comb.scombCfg p256d 18 2).topS 18 2 1 p256Comb.sPtr true
def top0Code : Prog isa := (p256Comb.scombCfg p256d 18 2).topS 18 2 0 p256Comb.sPtr false
def stepCode : Prog isa := (p256Comb.scombCfg p256d 18 2).stepS
def dblCode : Prog isa := Impl.Weierstrass.X86.fprog (p256Comb.scombCfg p256d 18 2).F
  (Impl.Weierstrass.dblZAIP (p256Comb.scombCfg p256d 18 2).S (p256Comb.scombCfg p256d 18 2).A
    (p256Comb.scombCfg p256d 18 2).D.x)
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (p256Comb.scombCfg p256d 18 2).F (Impl.Weierstrass.ztohIP (p256Comb.scombCfg p256d 18 2).A
    (p256Comb.scombCfg p256d 18 2).D.x)) (.block (p256Comb.scombCfg p256d 18 2).outFix)
def fixCode : Prog isa := .block (p256Comb.sFix (Cfg.sN 7 18 2) 2731 Impl.P256.hcomb7G2731.1 Impl.P256.hcomb7G2731.2)
materialize_code sprepCode
materialize_code scombCode
materialize_code topPtrCode
materialize_code top1Code
materialize_code top0Code
materialize_code stepCode
materialize_code dblCode
materialize_code tailCode
materialize_code fixCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSCT p256Comb p256d 18 2 where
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
  woven := rfl
  looped := rfl
  folded := rfl
  fix := fun _ _ _ h => by
    cases h
    change RelCT isa _ fixCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- The constant time of P-256's comb, as the stages take it. -/
theorem p256Comb_gMul (hL : Law p256Comb.C) (hI : Weierstrass.X86.Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel p256Comb p256d scratchSecond :=
  GMulRel.of_body (d := p256d) (p256Comb_ok hI) rfl
    (gMulS_rel (p256Comb_ok hI) hL (p256Comb_tables hL) rfl rfl combCT)

/-- The taint checks of the stages of P-256's signature. -/
theorem p256SignCT : SignStagesCT p256Comb := ⟨signPrep_rel, signTail_rel⟩

end VG.Proof.Ecdsa.X86
