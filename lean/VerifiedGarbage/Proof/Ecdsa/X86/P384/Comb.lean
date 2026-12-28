module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.P384.Verified
public import VerifiedGarbage.Impl.Ecdsa.P384.X86Comb
import VerifiedGarbage.Proof.P384.HComb4
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Ecdsa.X86.P384.CombLit
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.P384.Verified
meta import VerifiedGarbage.Impl.Ecdsa.P384.X86Comb
meta import VerifiedGarbage.Proof.P384.HComb4
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Ecdsa.X86.P384.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over P-384 on x86 (32-bit): the comb

P-384 with Hamburg's signed comb of seven teeth (`p384Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P384

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p384Comb_ok (hI : Inv.InvSounds) : CfgOk p384Comb := ((p384_ok hI).withComb p384d).withHc4 true

theorem p384Comb_shape : CombOk p384Comb p384d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 6 ≤ 7 * 55 ∧ 7 * 55 ≤ 64 * 6 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (55 - 1) ≤ 64 * 6 ∧ 64 * 6 < 7 * 55 by decide,
    fun _ h => absurd h (by decide),
    fun _ h _ => absurd h (by decide)⟩

/-- `a = -3`: the comb adds by the incomplete additions. -/
theorem combForm_m3 : p384Comb.combForm = .m3 := by
  unfold Cfg.combForm VG.Impl.Weierstrass.CombForm.ofA
  split
  · rename_i h; exact absurd h (by decide)
  · split
    · rfl
    · rename_i h; exact absurd h (by decide)

theorem p384Comb_tables (hL : Law p384Comb.C) : CombTbls p384Comb := by
  intro d hd
  have he : p384d = d := Option.some.inj hd
  subst d
  have hT := Proof.P384.hcomb4Ok hL
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, ?_⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩
  rw [HFacts, ite_eq_left (show p384Comb.hc4 = true from rfl)]
  exact ⟨_, _, _, rfl, hT.1, hT.2, combForm_m3,
    HSafe.of_prime hL hT.1.onP hT.1.dbl hT.1.ord (by unfold AM3; decide) Proof.P384.n_prime
      (by decide) (by decide), by decide, by decide⟩

abbrev p384W : List (BitVec 64) := p384Comb.combWords p384d

theorem p384Comb_consts : p384Comb.combConsts = [("VG_P384_COMB", p384W)] := rfl

theorem p384W_length : p384W.length = 13056 :=
  (Proof.Weierstrass.tcombWords_length (n := p384Comb.n) (R := p384Comb.R) (p := p384Comb.C.p)
    (H := 64) (J := 17) (tbl := Impl.P384.hcomb4 ++ Impl.P384.hcomb4S) (by rfl) (by decide)).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := p384Comb.hPrep p384d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (p384Comb.hcombCfg p384d).combC 4 (p384Comb.hamNc p384d.w / 2) p384Comb.combForm
def hheadCode : Prog isa := (p384Comb.hcombCfg p384d).headC 4
def hstepCode : Prog isa := (p384Comb.hcombCfg p384d).stepC 4 (p384Comb.hamNc p384d.w / 2)
def htailCode : Prog isa := Impl.Weierstrass.X86.TCombCfg.tailB (p384Comb.hamNc p384d.w / 2)
def hsumCode : Prog isa := (p384Comb.hcombCfg p384d).sumB p384Comb.combForm
materialize_code hcombCode
materialize_code hheadCode
materialize_code hstepCode
materialize_code htailCode
materialize_code hsumCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombHamCT p384Comb p384d where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  hprep := by
    change RelCT isa _ hprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  comb := HCombRel.ofC rfl {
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
theorem p384Comb_gMul (hL : Law p384Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel p384Comb p384d scratchSecond :=
  GMulRel.of_body (d := p384d) (p384Comb_ok hI) rfl
    (gMulHam_rel (p384Comb_ok hI) hL (p384Comb_tables hL) rfl p384Comb_shape rfl combCT)

def signPrepCode : Prog isa := p384Comb.signPrep
def signTailCode : Prog isa := p384Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT p384Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signP384Comb p384Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signP384Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.P384
