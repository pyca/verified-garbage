module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.P192.Verified
public import VerifiedGarbage.Impl.Ecdsa.P192.X86Comb
import VerifiedGarbage.Proof.P192.HComb
import VerifiedGarbage.Proof.P192.OrderPrime
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Ecdsa.X86.P192.CombLit
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.P192.Verified
meta import VerifiedGarbage.Impl.Ecdsa.P192.X86Comb
meta import VerifiedGarbage.Proof.P192.HComb
meta import VerifiedGarbage.Proof.P192.OrderPrime
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Ecdsa.X86.P192.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over P-192 on x86 (32-bit): the comb

P-192 with Hamburg's signed comb of seven teeth (`p192Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P192

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p192Comb_ok : CfgOk p192Comb := (p192_ok).withComb p192d

theorem p192Comb_shape : CombOk p192Comb p192d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 3 ≤ 7 * 28 ∧ 7 * 28 ≤ 64 * 3 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (28 - 1) ≤ 64 * 3 ∧ 64 * 3 < 7 * 28 by decide,
    fun _ h => absurd h (by decide),
    fun _ h _ => absurd h (by decide)⟩

theorem p192Comb_tables (hL : Law p192Comb.C) : CombTbls p192Comb := by
  intro d hd
  have he : p192d = d := Option.some.inj hd
  subst d
  have hT := Proof.P192.hcombOk hL
  exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, HFacts.of2 rfl ⟨_, hT⟩ (fun _ =>
    ⟨HSafe.of_prime hL hT.onP hT.dbl hT.ord (by unfold AM3; decide) Proof.P192.n_prime (by decide) (by decide),
      by decide⟩)⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩

abbrev p192W : List (BitVec 64) := p192Comb.combWords p192d

theorem p192Comb_consts : p192Comb.combConsts = [("VG_P192_COMB", p192W)] := rfl

theorem p192W_length : p192W.length = 5376 :=
  (Proof.Weierstrass.tcombWords_length (n := p192Comb.n) (R := p192Comb.R) (p := p192Comb.C.p)
    (H := 64) (tbl := Impl.P192.hcomb) (Proof.Weierstrass.hamb_shape_of_check Proof.P192.hcombChecks).1
    (Proof.Weierstrass.hamb_shape_of_check Proof.P192.hcombChecks).2).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := p192Comb.hPrep p192d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (p192Comb.hcombCfg p192d).combB 2 (p192Comb.hamNc p192d.w) p192Comb.combForm
def hheadCode : Prog isa := (p192Comb.hcombCfg p192d).headB 2
def hstepCode : Prog isa := (p192Comb.hcombCfg p192d).stepB 2 (p192Comb.hamNc p192d.w)
def htailCode : Prog isa := Impl.Weierstrass.X86.TCombCfg.tailB (p192Comb.hamNc p192d.w)
def hsumCode : Prog isa := (p192Comb.hcombCfg p192d).sumB p192Comb.combForm
materialize_code hcombCode
materialize_code hheadCode
materialize_code hstepCode
materialize_code htailCode
materialize_code hsumCode

/-- `a = -3`: the comb adds by the incomplete additions. -/
theorem combForm_m3 : p192Comb.combForm = .m3 := by
  unfold Cfg.combForm VG.Impl.Weierstrass.CombForm.ofA
  split
  · rename_i h; exact absurd h (by decide)
  · split
    · rfl
    · rename_i h; exact absurd h (by decide)

/-- The taint checks of the comb's code. -/
theorem combCT : CombHamCT p192Comb p192d where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  hprep := by
    change RelCT isa _ hprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  comb := HCombRel.ofB rfl combForm_m3 {
    init := fun b => by
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    head := fun b => by
      change RelCT isa _ hheadCode _
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
    step := fun b => by
      change RelCT isa _ hstepCode _
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
    tail := fun b => by
      change RelCT isa _ htailCode _
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    sum := fun b => by
      change RelCT isa _ hsumCode _
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
    sp := by
      change SpOk hcombCode (20 + _)
      exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩ }

/-- The constant time of the comb, as the stages take it. -/
theorem p192Comb_gMul (hL : Law p192Comb.C) {scratchSecond : Bool} :
    GMulRel p192Comb p192d scratchSecond :=
  GMulRel.of_body (d := p192d) (p192Comb_ok) rfl
    (gMulHam_rel (p192Comb_ok) hL (p192Comb_tables hL) rfl p192Comb_shape rfl combCT)

def signPrepCode : Prog isa := p192Comb.signPrep
def signTailCode : Prog isa := p192Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT p192Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signP192Comb p192Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signP192Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.P192
