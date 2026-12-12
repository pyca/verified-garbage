module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Verified
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86Comb
import VerifiedGarbage.Proof.BrainpoolP224r1.HComb
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.CombLit
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Verified
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86Comb
meta import VerifiedGarbage.Proof.BrainpoolP224r1.HComb
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP224r1 on x86 (32-bit): the comb

brainpoolP224r1 with Hamburg's signed comb of seven teeth, for `k mod n` (`brainpoolp224r1Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP224r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp224r1Comb_ok (hI : Inv.InvSounds) : CfgOk brainpoolp224r1Comb := (brainpoolp224r1_ok hI).withComb brainpoolp224r1d

theorem brainpoolp224r1Comb_shape : CombOk brainpoolp224r1Comb brainpoolp224r1d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 4 ≤ 7 * 37 ∧ 7 * 37 ≤ 64 * 4 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ => show 7 * (37 - 1) ≤ 64 * 4 ∧ 64 * 4 < 7 * 37 by decide,
    fun _ _ => by decide,
    fun _ _ _ => by decide⟩

theorem brainpoolp224r1Comb_tables (hL : Law brainpoolp224r1Comb.C) : CombTbls brainpoolp224r1Comb := by
  intro d hd
  have he : brainpoolp224r1d = d := Option.some.inj hd
  subst d
  exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨by decide, HFacts.of2 rfl ⟨_, Proof.BrainpoolP224r1.hcombOk hL⟩ (fun h => nomatch h.symm.trans (show _ = VG.Impl.Weierstrass.CombForm.gen from rfl))⟩⟩

abbrev brainpoolp224r1W : List (BitVec 64) := brainpoolp224r1Comb.combWords brainpoolp224r1d

theorem brainpoolp224r1Comb_consts : brainpoolp224r1Comb.combConsts = [("VG_BRAINPOOLP224R1_COMB", brainpoolp224r1W)] := rfl

theorem brainpoolp224r1W_length : brainpoolp224r1W.length = 8192 :=
  (Proof.Weierstrass.tcombWords_length (n := brainpoolp224r1Comb.n) (R := brainpoolp224r1Comb.R) (p := brainpoolp224r1Comb.C.p)
    (H := 64) (tbl := Impl.BrainpoolP224r1.hcomb) (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP224r1.hcombChecks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP224r1.hcombChecks).2).trans rfl

/-- The bits of `B = (k mod n) + c₀`. -/
def hprepCode : Prog isa := brainpoolp224r1Comb.hPrep brainpoolp224r1d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (brainpoolp224r1Comb.hcombCfg brainpoolp224r1d).combH 2 (brainpoolp224r1Comb.hamNc brainpoolp224r1d.w) brainpoolp224r1Comb.combForm
def hstepCode : Prog isa :=
  (brainpoolp224r1Comb.hcombCfg brainpoolp224r1d).stepH 2 (brainpoolp224r1Comb.hamNc brainpoolp224r1d.w) brainpoolp224r1Comb.combForm
def htailCode : Prog isa :=
  hTail (brainpoolp224r1Comb.hcombCfg brainpoolp224r1d) (brainpoolp224r1Comb.hamNc brainpoolp224r1d.w) brainpoolp224r1Comb.combForm
materialize_code hcombCode
materialize_code hstepCode
materialize_code htailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombHamCT brainpoolp224r1Comb brainpoolp224r1d where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  hprep := by
    change RelCT isa _ hprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  comb := HCombRel.ofH rfl (fun h => nomatch h.symm.trans (show _ = VG.Impl.Weierstrass.CombForm.gen from rfl)) {
    init := fun b => by
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    step := fun b => by
      change RelCT isa _ hstepCode _
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
    tail := fun b => by
      change RelCT isa _ htailCode _
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
    sp := by
      change SpOk hcombCode 20
      exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩ }

/-- The constant time of the comb, as the stages take it. -/
theorem brainpoolp224r1Comb_gMul (hL : Law brainpoolp224r1Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel brainpoolp224r1Comb brainpoolp224r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp224r1d) (brainpoolp224r1Comb_ok hI) rfl
    (gMulHam_rel (brainpoolp224r1Comb_ok hI) hL (brainpoolp224r1Comb_tables hL) rfl brainpoolp224r1Comb_shape rfl combCT)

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

end VG.Proof.Ecdsa.X86.BrainpoolP224r1
