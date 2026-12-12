module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.Verified
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86Comb
import VerifiedGarbage.Proof.BrainpoolP320r1.HComb
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.CombLit
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.Verified
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86Comb
meta import VerifiedGarbage.Proof.BrainpoolP320r1.HComb
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP320r1.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP320r1 on x86 (32-bit): the comb

brainpoolP320r1 with Hamburg's signed comb of seven teeth (`brainpoolp320r1Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP320r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp320r1Comb_ok : CfgOk brainpoolp320r1Comb := (brainpoolp320r1_ok).withComb brainpoolp320r1d

theorem brainpoolp320r1Comb_shape : CombOk brainpoolp320r1Comb brainpoolp320r1d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 5 ≤ 7 * 46 ∧ 7 * 46 ≤ 64 * 5 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (46 - 1) ≤ 64 * 5 ∧ 64 * 5 < 7 * 46 by decide,
    fun _ h => absurd h (by decide),
    fun _ h _ => absurd h (by decide)⟩

theorem brainpoolp320r1Comb_tables (hL : Law brainpoolp320r1Comb.C) : CombTbls brainpoolp320r1Comb := by
  intro d hd
  have he : brainpoolp320r1d = d := Option.some.inj hd
  subst d
  exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, HFacts.of2 rfl ⟨_, Proof.BrainpoolP320r1.hcombOk hL⟩ (fun h => nomatch h.symm.trans (show _ = VG.Impl.Weierstrass.CombForm.gen from rfl))⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩

abbrev brainpoolp320r1W : List (BitVec 64) := brainpoolp320r1Comb.combWords brainpoolp320r1d

theorem brainpoolp320r1Comb_consts : brainpoolp320r1Comb.combConsts = [("VG_BRAINPOOLP320R1_COMB", brainpoolp320r1W)] := rfl

theorem brainpoolp320r1W_length : brainpoolp320r1W.length = 14720 :=
  (Proof.Weierstrass.tcombWords_length (n := brainpoolp320r1Comb.n) (R := brainpoolp320r1Comb.R) (p := brainpoolp320r1Comb.C.p)
    (H := 64) (tbl := Impl.BrainpoolP320r1.hcomb) (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP320r1.hcombChecks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP320r1.hcombChecks).2).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := brainpoolp320r1Comb.hPrep brainpoolp320r1d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (brainpoolp320r1Comb.hcombCfg brainpoolp320r1d).combH 2 (brainpoolp320r1Comb.hamNc brainpoolp320r1d.w) brainpoolp320r1Comb.combForm
def hstepCode : Prog isa :=
  (brainpoolp320r1Comb.hcombCfg brainpoolp320r1d).stepH 2 (brainpoolp320r1Comb.hamNc brainpoolp320r1d.w) brainpoolp320r1Comb.combForm
def htailCode : Prog isa :=
  hTail (brainpoolp320r1Comb.hcombCfg brainpoolp320r1d) (brainpoolp320r1Comb.hamNc brainpoolp320r1d.w) brainpoolp320r1Comb.combForm
materialize_code hcombCode
materialize_code hstepCode
materialize_code htailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombHamCT brainpoolp320r1Comb brainpoolp320r1d where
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
theorem brainpoolp320r1Comb_gMul (hL : Law brainpoolp320r1Comb.C) {scratchSecond : Bool} :
    GMulRel brainpoolp320r1Comb brainpoolp320r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp320r1d) (brainpoolp320r1Comb_ok) rfl
    (gMulHam_rel (brainpoolp320r1Comb_ok) hL (brainpoolp320r1Comb_tables hL) rfl brainpoolp320r1Comb_shape rfl combCT)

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

end VG.Proof.Ecdsa.X86.BrainpoolP320r1
