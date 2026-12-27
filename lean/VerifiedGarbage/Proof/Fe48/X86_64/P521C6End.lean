module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Init
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Chain
import all Init.Data.Nat.Bitwise.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Fe48.X86_64.FldWFast

-- separate module: the end of the chain, built in parallel with the window's other phases

/-!
# P-521's six-base comb: the chain's end

From the chain's last state `R` (`chK`) and the table's scale `s` and `s³` (places 293 and 315), two rounds of
products (`finSteps`, blocks `fL` checked by `f_run`) give `R` in projective coordinates `(X, Y, Z)` in ymm0–ymm10
(`fin_pts`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Spec.P521 (p)

/-- What the end's blocks write: the products' scratch and their slots. -/
def zF : List (Nat × Nat) := [(4736, 800), (8000, 352), (10816, 352), (11872, 352), (15744, 352)]

noncomputable def parFn : Par := { parW with zs := zF }

theorem parFn_sub : SubZ zF zK := by decide

theorem prodsFn : ProdsW parFn p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parFn_sub

theorem parL_Fn : ParL parFn := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def fK0 : List EntS := [⟨414, 0, 16777217, 0⟩, ⟨414, 1, 134217728, 0⟩, ⟨414, 2, 16777217, 0⟩, ⟨414, 3, 134217728, 0⟩, ⟨238, 0, 16777217, 0⟩, ⟨238, 1, 134217728, 0⟩, ⟨238, 2, 16777217, 0⟩, ⟨238, 3, 16777217, 0⟩, ⟨326, 0, 16777217, 0⟩, ⟨326, 1, 16777217, 0⟩, ⟨326, 2, 16777217, 0⟩, ⟨326, 3, 16777217, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 1, 0⟩, ⟨293, 0, 16777217, 0⟩, ⟨315, 0, 16777217, 0⟩]

def fL : List BlkW := [
  .loop [⟨524, 0, [⟨5, 1, false⟩]⟩, ⟨524, 1, [⟨10, 2, false⟩, ⟨4, 8, false⟩]⟩, ⟨524, 2, [⟨7, 2, false⟩]⟩, ⟨524, 3, []⟩, ⟨282, 0, [⟨9, 1, false⟩]⟩, ⟨282, 1, [⟨9, 1, false⟩]⟩, ⟨282, 2, [⟨9, 1, false⟩]⟩, ⟨282, 3, []⟩, ⟨238, 0, [⟨4, 1, false⟩]⟩, ⟨238, 1, [⟨5, 1, false⟩]⟩, ⟨238, 2, [⟨6, 1, false⟩]⟩, ⟨238, 3, [⟨7, 1, false⟩]⟩, ⟨326, 0, [⟨8, 1, false⟩]⟩, ⟨326, 1, [⟨9, 1, false⟩]⟩, ⟨326, 2, [⟨10, 1, false⟩]⟩, ⟨326, 3, [⟨11, 1, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩, ⟨293, 0, [⟨16, 1, false⟩]⟩, ⟨315, 0, [⟨17, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [238, 326] [⟨524, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨282, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [238, 326] [⟨524, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨282, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [238, 326] [⟨524, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨282, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩]),
  .lin [⟨282, 0, [⟨4, 1, false⟩]⟩, ⟨282, 1, [⟨5, 1, false⟩]⟩, ⟨282, 2, [⟨6, 1, false⟩]⟩, ⟨282, 3, [⟨7, 1, false⟩]⟩, ⟨524, 0, [⟨0, 1, false⟩]⟩, ⟨524, 1, [⟨1, 1, false⟩]⟩, ⟨524, 2, [⟨2, 1, false⟩]⟩, ⟨524, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨8, 1, false⟩]⟩, ⟨238, 1, [⟨9, 1, false⟩]⟩, ⟨238, 2, [⟨10, 1, false⟩]⟩, ⟨238, 3, [⟨11, 1, false⟩]⟩, ⟨326, 0, [⟨12, 1, false⟩]⟩, ⟨326, 1, [⟨13, 1, false⟩]⟩, ⟨326, 2, [⟨14, 1, false⟩]⟩, ⟨326, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩, ⟨293, 0, [⟨20, 1, false⟩]⟩, ⟨315, 0, [⟨21, 1, false⟩]⟩] 16 16 [],
  .prod (.mul false true) 8000 15744 8000,
  .loop [⟨370, 0, [⟨1, 1, false⟩]⟩, ⟨370, 1, [⟨8, 2, false⟩, ⟨0, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, []⟩, ⟨403, 0, [⟨16, 1, false⟩]⟩, ⟨403, 1, [⟨7, 1, false⟩]⟩, ⟨403, 2, [⟨17, 1, false⟩]⟩, ⟨403, 3, []⟩] (LanesK.loopM6 0 0 0 [282, 326, 147, 293, 238, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩,
    ⟨403, [[⟨3, 0, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [282, 326, 147, 293, 238, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩,
    ⟨403, [[⟨3, 0, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [282, 326, 147, 293, 238, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩,
    ⟨403, [[⟨3, 0, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩]),
  .lin [⟨403, 0, [⟨4, 1, false⟩]⟩, ⟨403, 1, [⟨5, 1, false⟩]⟩, ⟨403, 2, [⟨6, 1, false⟩]⟩, ⟨403, 3, [⟨7, 1, false⟩]⟩, ⟨370, 0, [⟨0, 1, false⟩]⟩, ⟨370, 1, [⟨1, 1, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, [⟨3, 1, false⟩]⟩] 16 16 [],
  .prod (.mul false true) 11872 10816 0]

def fIds : List Nat := [5, 6]

def fK1 : List EntS := [⟨0, 0, 16777217, 0⟩, ⟨0, 1, 16777217, 0⟩, ⟨0, 2, 16777217, 0⟩, ⟨0, 3, 16777217, 0⟩]

def fS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩], [⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩], [⟨16, 1, false⟩], [⟨17, 1, false⟩]]

def fO : List (Nat × List Tm × List Tm) := [(20, [⟨9, 1, false⟩], [⟨5, 1, false⟩]),
  (21, [⟨9, 1, false⟩], [⟨10, 2, false⟩, ⟨4, 8, false⟩]),
  (22, [⟨9, 1, false⟩], [⟨7, 2, false⟩]),
  (23, [], []),
  (24, [⟨16, 1, false⟩], [⟨21, 1, false⟩]),
  (25, [⟨7, 1, false⟩], [⟨8, 2, false⟩, ⟨20, 1, true⟩, ⟨12, 2, false⟩]),
  (26, [⟨17, 1, false⟩], [⟨22, 1, false⟩]),
  (27, [], [])]

def fS1 : List (List Tm) := [[⟨24, 1, false⟩], [⟨25, 1, false⟩], [⟨26, 1, false⟩], [⟨27, 1, false⟩]]


theorem f_eq : (steps finSteps).inlineAll = seqCW (.block carA) mlW fL := by kernel_rfl

theorem f_run : RunW parFn Ya Yb Yc Yo (2 ^ 39 - 1) zK fK0 fL fK1 :=
  .of_fast (by decide) (by decide +kernel)

theorem f_num : numbered (fL.flatMap BlkW.blks) fIds = true := by decide +kernel

theorem f_sym : symRun fS0 (fL.flatMap BlkW.blks) fIds = fS1 := by decide +kernel

theorem f_obl : oblig fS0 (fL.flatMap BlkW.blks) fIds = fO := by decide +kernel

theorem fO_ok : OkO 18 fO = true := by decide

/-- The end's blocks, run from their inputs' values. -/
theorem fin_wp (I : Nat → Fin p) {s : State} (hc : Ctx parFn s) (hk : KOk kFix s)
    (hH : HoldsW UW 0 11 s fK0 I) :
    WP isa (steps finSteps).inlineAll s fun t => VsL parFn s t ∧ Ctx parFn t ∧ KOk kFix t ∧
      HoldsW UW 0 11 t fK1 fun i => evF (envO I fO) (fS1.getD i []) := by
  rw [f_eq]
  refine run_okW parL_Fn hX39 (by decide) prodsFn f_run hc hk (hH.congr (y := fun i =>
      evF (envO I fO) (fS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I fO) (fL.flatMap BlkW.blks) fS0 fIds f_num (by rw [f_obl]; exact envO_ok fO 18 I fO_ok), f_sym]
  have hi' : i < 18 := hi
  rw [show fS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low fO 18 I fO_ok i hi']

/-! ## The end on points -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

theorem fP (E : Nat → Fe C) (hok : ∀ q ∈ fO, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 20 = E 5 * E 9 ∧ E 21 = (2 * E 10 + 8 * E 4) * E 9 ∧ E 22 = (2 * E 7) * E 9 ∧
    E 24 = E 21 * E 16 ∧ E 25 = (2 * E 8 - E 20 + 2 * E 12) * E 7 ∧ E 26 = E 22 * E 17 := by
  simp only [fO, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false,
    Bool.cond_true, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, -, o4, o5, o6, -⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring⟩

/-- The end on points: from the chain's last state, `(X, Y, Z)` with `x = X / Z`, `y = Y / Z` the point's. -/
theorem fin_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {S : Fe C} {P : Point C} {e : Nat → Nat → Int}
    {E : Nat → Fe C × Fe C} {I : Nat → Fe C} (hS : S ≠ 0) (hq : QC S P e E 87 fun i => I i) (hsc : I 16 = S)
    (hc : I 17 = S * S * S) :
    ∃ xR yR, zmul (acc e 87) P = .affine xR yR ∧ envO I fO 26 ≠ 0 ∧ envO I fO 24 = xR * envO I fO 26 ∧
      envO I fO 25 = yR * envO I fO 26 := by
  obtain ⟨-, -, -, h12, -, t, ht, hz, he, xR, yR, hR, hX, hW⟩ := hq
  simp only at hz he hX hW h12
  have L : ∀ i < 18, envO I fO i = I i := envO_low fO 18 I fO_ok
  obtain ⟨e20, e21, e22, e24, e25, e26⟩ := fP (envO I fO) (fun q hq => envO_ok fO 18 I fO_ok q hq)
  rw [L 5 (by decide), L 9 (by decide)] at e20
  rw [L 10 (by decide), L 4 (by decide), L 9 (by decide)] at e21
  rw [L 7 (by decide), L 9 (by decide)] at e22
  rw [L 8 (by decide), L 12 (by decide), L 7 (by decide), e20, h12] at e25
  rw [L 16 (by decide), e21, hsc] at e24
  rw [L 17 (by decide), e22, hc] at e26
  refine ⟨xR, yR, hR, ?_, ?_, ?_⟩
  · rw [e26, hz, he]
    exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero h2 (pow_ne_zero' hC ht)) (pow_ne_zero' hC ht))
      (hC.mul_ne_zero (hC.mul_ne_zero hS hS) hS)
  · rw [e24, e26, he, hz]
    linear_combination (2 * t ^ 3 * S) * hX
  · rw [e25, e26, he, hz]
    linear_combination (t ^ 2) * hW + (I 5 * t ^ 2) * he
where
  pow_ne_zero' (hC : Law C) {t : Fe C} (ht : t ≠ 0) : ∀ {n : Nat}, t ^ n ≠ 0
    | 0 => by rw [pow_zero]; exact hC.one_ne_zero
    | n + 1 => by rw [pow_succ]; exact hC.mul_ne_zero (pow_ne_zero' hC ht) ht

end Pts

end VG.Proof.Fe48.X86_64.P521C6
