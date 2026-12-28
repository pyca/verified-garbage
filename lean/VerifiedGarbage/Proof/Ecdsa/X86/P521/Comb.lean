module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Impl.Ecdsa.P521.X86Comb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
public import VerifiedGarbage.Proof.Ecdsa.X86.P521.Verified
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombRcb
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.P521.CombLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.P521.HComb4
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P521
meta import VerifiedGarbage.Impl.Ecdsa.P521.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.P521.CombLit
meta import VerifiedGarbage.Proof.Ecdsa.X86.P521.Verified
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
meta import VerifiedGarbage.Proof.P521.HComb4
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P521

/-!
# ECDSA on x86 (32-bit): what is public where the comb calls the field functions

The counter, the working space and the word holding the tables' address are
public in every iteration of the comb.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

/-- What is public on entry to every call of the field functions from an
iteration of the comb, from `combτAt scratchSecond`:
the stack pointer, the call's arguments and the working space's base. A
summary from it applies at each of those calls. -/
def combCallτ (scratchSecond : Bool) : VG.X86.Taint.T :=
  { regs := ⟨215⟩, flags := false, lens := 16 :: (combτAt scratchSecond).lens,
    bases := [(.edi, combRegion scratchSecond + 1, 0), (.esp, 0, 4)], slots := ⟨[65535]⟩,
    wbases := [(0, 0, combRegion scratchSecond + 1)], stk := [none, some 16], room := 20 }

variable {c : Cfg} {d : CombData} {scratchSecond : Bool}

end VG.Proof.Ecdsa.X86

end

/-!
# ECDSA over P-521 on x86 (32-bit): the comb

P-521 with Hamburg's signed comb of seven teeth, over its scalars' 528 bits
(`p521Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P521

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p521Comb_ok (hI : Inv.InvSounds) : CfgOk p521Comb := ((p521_ok hI).withComb p521d).withHc4 true

theorem p521Comb_shape : CombOk p521Comb p521d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 9 ≤ 7 * 83 ∧ 7 * 83 ≤ 64 * 9 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (83 - 1) ≤ 64 * 9 ∧ 64 * 9 < 7 * 83 by decide,
    fun _ _ => ⟨by decide, by decide +kernel⟩,
    fun _ _ h => absurd h (by decide)⟩

/-- `a = -3`: the comb adds by the incomplete additions. -/
theorem combForm_m3 : p521Comb.combForm = .m3 := by
  unfold Cfg.combForm VG.Impl.Weierstrass.CombForm.ofA
  split
  · rename_i h; exact absurd h (by decide +kernel)
  · split
    · rfl
    · rename_i h; exact absurd h (by decide +kernel)

theorem p521Comb_tables (hL : Law p521Comb.C) : CombTbls p521Comb := by
  intro d hd
  have he : p521d = d := Option.some.inj hd
  subst d
  have hT := Proof.P521.hcomb4Ok hL
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, ?_⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩
  rw [HFacts, ite_eq_left (show p521Comb.hc4 = true from rfl)]
  exact ⟨_, _, _, rfl, hT.1, hT.2, combForm_m3,
    HSafe.of_prime hL hT.1.onP hT.1.dbl hT.1.ord (by unfold AM3; decide +kernel) Proof.P521.n_prime
      (by decide +kernel) (by decide +kernel), by decide, by decide⟩

abbrev p521W : List (BitVec 64) := p521Comb.combWords p521d

theorem p521Comb_consts : p521Comb.combConsts = [("VG_P521_COMB", p521W)] := rfl

theorem p521W_length : p521W.length = 25344 :=
  (Proof.Weierstrass.tcombWords_length (n := p521Comb.n) (R := p521Comb.R) (p := p521Comb.C.p)
    (H := 64) (J := 22) (tbl := Impl.P521.hcomb4 ++ Impl.P521.hcomb4S) (by rfl) (by decide)).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := p521Comb.hPrep p521d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (p521Comb.hcombCfg p521d).combC 4 (p521Comb.hamNc p521d.w / 2) p521Comb.combForm
def hheadCode : Prog isa := (p521Comb.hcombCfg p521d).headC 4
def hstepCode : Prog isa := (p521Comb.hcombCfg p521d).stepC 4 (p521Comb.hamNc p521d.w / 2)
def htailCode : Prog isa := Impl.Weierstrass.X86.TCombCfg.tailB (p521Comb.hamNc p521d.w / 2)
def hsumCode : Prog isa := (p521Comb.hcombCfg p521d).sumB p521Comb.combForm
materialize_code hcombCode
materialize_code hheadCode
materialize_code hstepCode
materialize_code htailCode
materialize_code hsumCode

/-! The field functions modulo `p`, analysed once from what is public on
entry to their calls from an iteration (`combCallτ`), for each place of the
working space among the regions, in place of each call. -/

taint_summary mulSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.mulFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary addSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.addFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary subSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.subFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary mulSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.mulFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary addSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.addFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary subSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.subFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)

/-- The taint checks of the comb's code: a comb and the rest of a round with
the field functions' summaries. -/
theorem combCT : CombHamCT p521Comb p521d where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  hprep := by
    change RelCT isa _ hprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  comb := HCombRel.ofC rfl {
    init := fun b => by
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    head := fun b => by
      change RelCT isa _ hheadCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hheadCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hheadCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    step := fun b => by
      change RelCT isa _ hstepCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hstepCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hstepCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    tail := fun b => by
      change RelCT isa _ htailCode _
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    sum := fun b => by
      change RelCT isa _ hsumCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hsumCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hsumCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    sp := by
      change SpOk hcombCode (20 + _)
      exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩ }

/-- The constant time of the comb, as the stages take it. -/
theorem p521Comb_gMul (hL : Law p521Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel p521Comb p521d scratchSecond :=
  GMulRel.of_body (d := p521d) (p521Comb_ok hI) rfl
    (gMulHam_rel (p521Comb_ok hI) hL (p521Comb_tables hL) rfl p521Comb_shape rfl combCT)

def signPrepCode : Prog isa := p521Comb.signPrep
def signTailCode : Prog isa := p521Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT p521Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signP521Comb p521Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signP521Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.P521
