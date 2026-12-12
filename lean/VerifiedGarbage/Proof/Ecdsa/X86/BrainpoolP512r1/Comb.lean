module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.Config
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86Comb
public import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
import VerifiedGarbage.Proof.BrainpoolP512r1.HComb
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.CombLit
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.BrainpoolP512r1
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.Config
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86Comb
meta import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
meta import VerifiedGarbage.Proof.BrainpoolP512r1.HComb
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP512r1.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.BrainpoolP512r1
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over brainpoolP512r1 on x86 (32-bit): the comb

brainpoolP512r1 with Hamburg's signed comb of seven teeth (`brainpoolp512r1Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.BrainpoolP512r1

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp512r1Comb_ok : CfgOk brainpoolp512r1Comb := (brainpoolp512r1_ok).withComb brainpoolp512r1d

theorem brainpoolp512r1Comb_shape : CombOk brainpoolp512r1Comb brainpoolp512r1d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 8 ≤ 7 * 74 ∧ 7 * 74 ≤ 64 * 8 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (74 - 1) ≤ 64 * 8 ∧ 64 * 8 < 7 * 74 by decide,
    fun _ h => absurd h (by decide),
    fun _ h _ => absurd h (by decide)⟩

theorem brainpoolp512r1Comb_tables (hL : Law brainpoolp512r1Comb.C) : CombTbls brainpoolp512r1Comb := by
  intro d hd
  have he : brainpoolp512r1d = d := Option.some.inj hd
  subst d
  exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, HFacts.of2 rfl ⟨_, Proof.BrainpoolP512r1.hcombOk hL⟩ (fun h => nomatch h.symm.trans (show _ = VG.Impl.Weierstrass.CombForm.gen from rfl))⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩

abbrev brainpoolp512r1W : List (BitVec 64) := brainpoolp512r1Comb.combWords brainpoolp512r1d

theorem brainpoolp512r1Comb_consts : brainpoolp512r1Comb.combConsts = [("VG_BRAINPOOLP512R1_COMB", brainpoolp512r1W)] := rfl

theorem brainpoolp512r1W_length : brainpoolp512r1W.length = 37888 :=
  (Proof.Weierstrass.tcombWords_length (n := brainpoolp512r1Comb.n) (R := brainpoolp512r1Comb.R) (p := brainpoolp512r1Comb.C.p)
    (H := 64) (tbl := Impl.BrainpoolP512r1.hcomb) (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP512r1.hcombChecks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.BrainpoolP512r1.hcombChecks).2).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := brainpoolp512r1Comb.hPrep brainpoolp512r1d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (brainpoolp512r1Comb.hcombCfg brainpoolp512r1d).combH 2 (brainpoolp512r1Comb.hamNc brainpoolp512r1d.w) brainpoolp512r1Comb.combForm
def hstepCode : Prog isa :=
  (brainpoolp512r1Comb.hcombCfg brainpoolp512r1d).stepH 2 (brainpoolp512r1Comb.hamNc brainpoolp512r1d.w) brainpoolp512r1Comb.combForm
def htailCode : Prog isa :=
  hTail (brainpoolp512r1Comb.hcombCfg brainpoolp512r1d) (brainpoolp512r1Comb.hamNc brainpoolp512r1d.w) brainpoolp512r1Comb.combForm
materialize_code hcombCode
materialize_code hstepCode
materialize_code htailCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombHamCT brainpoolp512r1Comb brainpoolp512r1d where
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
theorem brainpoolp512r1Comb_gMul (hL : Law brainpoolp512r1Comb.C) {scratchSecond : Bool} :
    GMulRel brainpoolp512r1Comb brainpoolp512r1d scratchSecond :=
  GMulRel.of_body (d := brainpoolp512r1d) (brainpoolp512r1Comb_ok) rfl
    (gMulHam_rel (brainpoolp512r1Comb_ok) hL (brainpoolp512r1Comb_tables hL) rfl brainpoolp512r1Comb_shape rfl combCT)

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

end VG.Proof.Ecdsa.X86.BrainpoolP512r1
