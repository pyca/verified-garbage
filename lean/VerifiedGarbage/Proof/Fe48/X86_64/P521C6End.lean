module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

-- separate module: the end of the chain, built in parallel with the window's other phases

/-!
# P-521's six-base comb: the chain's end

From the chain's last state `R` and the table's scale `s` and `s³` (places 293 and 315), two rounds of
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

private instance : DecidableEq Tm := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ =>
  decidable_of_iff (a = a' ∧ b = b' ∧ c = c') (by rw [Tm.mk.injEq])

/-- What the end's blocks write: the products' scratch and their slots. -/
def zF : List (Nat × Nat) := [(4736, 800), (8000, 352), (10816, 352), (11872, 352), (15744, 352)]

noncomputable def parFn : Par := { parW with zs := zF }

theorem parFn_sub : SubZ zF zK := by decide

theorem prodsFn : ProdsW parFn p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parFn_sub

theorem parL_Fn : ParL parFn := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def fK0 : List EntS := [⟨326, 1, 16777219, 0⟩, ⟨326, 2, 16777219, 0⟩, ⟨326, 3, 16777219, 0⟩, ⟨282, 1, 50331654, 0⟩, ⟨282, 3, 33554438, 0⟩, ⟨502, 0, 134217728, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 11883862, 0⟩, ⟨293, 0, 16777217, 0⟩, ⟨315, 0, 16777217, 0⟩]

def fL : List BlkW := [
  .loop [⟨524, 0, [⟨5, 1, false⟩]⟩, ⟨524, 1, [⟨0, 2, false⟩]⟩, ⟨524, 2, [⟨2, 2, false⟩]⟩, ⟨524, 3, [⟨3, 1, false⟩]⟩, ⟨370, 0, [⟨1, 1, false⟩]⟩, ⟨370, 1, [⟨1, 1, false⟩]⟩, ⟨370, 2, [⟨1, 1, false⟩]⟩, ⟨370, 3, [⟨4, 1, false⟩]⟩, ⟨326, 1, [⟨0, 1, false⟩]⟩, ⟨326, 2, [⟨1, 1, false⟩]⟩, ⟨326, 3, [⟨2, 1, false⟩]⟩, ⟨147, 0, [⟨6, 1, false⟩]⟩, ⟨147, 1, [⟨7, 1, false⟩]⟩, ⟨147, 2, [⟨8, 1, false⟩]⟩, ⟨147, 3, [⟨9, 1, false⟩]⟩, ⟨293, 0, [⟨10, 1, false⟩]⟩, ⟨315, 0, [⟨11, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [326, 282, 502] [⟨524, [[⟨2, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 2, false⟩], [⟨1, 1, 1, false⟩]]⟩, ⟨370, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [326, 282, 502] [⟨524, [[⟨2, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 2, false⟩], [⟨1, 1, 1, false⟩]]⟩, ⟨370, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [326, 282, 502] [⟨524, [[⟨2, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 2, false⟩], [⟨1, 1, 1, false⟩]]⟩, ⟨370, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]),
  .lin [⟨524, 0, [⟨0, 1, false⟩]⟩, ⟨524, 1, [⟨1, 1, false⟩]⟩, ⟨524, 2, [⟨2, 1, false⟩]⟩, ⟨524, 3, [⟨3, 1, false⟩]⟩, ⟨370, 0, [⟨4, 1, false⟩]⟩, ⟨370, 1, [⟨5, 1, false⟩]⟩, ⟨370, 2, [⟨6, 1, false⟩]⟩, ⟨370, 3, [⟨7, 1, false⟩]⟩, ⟨326, 1, [⟨8, 1, false⟩]⟩, ⟨326, 2, [⟨9, 1, false⟩]⟩, ⟨326, 3, [⟨10, 1, false⟩]⟩, ⟨147, 0, [⟨11, 1, false⟩]⟩, ⟨147, 1, [⟨12, 1, false⟩]⟩, ⟨147, 2, [⟨13, 1, false⟩]⟩, ⟨147, 3, [⟨14, 1, false⟩]⟩, ⟨293, 0, [⟨15, 1, false⟩]⟩, ⟨315, 0, [⟨16, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 15744 10816 8000,
  .loop [⟨370, 0, [⟨1, 1, false⟩]⟩, ⟨370, 1, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨7, 2, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, []⟩, ⟨403, 0, [⟨11, 1, false⟩]⟩, ⟨403, 1, [⟨6, 1, false⟩]⟩, ⟨403, 2, [⟨12, 1, false⟩]⟩, ⟨403, 3, []⟩] (LanesK.loopM6 0 0 0 [282, 147, 293, 326, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩, ⟨403, [[⟨2, 0, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨4, 0, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [282, 147, 293, 326, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩, ⟨403, [[⟨2, 0, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨4, 0, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [282, 147, 293, 326, 315] [⟨370, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩, ⟨403, [[⟨2, 0, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨4, 0, 1, false⟩], []]⟩]),
  .lin [⟨403, 0, [⟨4, 1, false⟩]⟩, ⟨403, 1, [⟨5, 1, false⟩]⟩, ⟨403, 2, [⟨6, 1, false⟩]⟩, ⟨403, 3, [⟨7, 1, false⟩]⟩, ⟨370, 0, [⟨0, 1, false⟩]⟩, ⟨370, 1, [⟨1, 1, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, [⟨3, 1, false⟩]⟩] 16 16 [],
  .prod (.mul false true) 11872 10816 0]

def fIds : List Nat := [3, 4]

def fK1 : List EntS := [⟨0, 0, 16777217, 0⟩, ⟨0, 1, 16777217, 0⟩, ⟨0, 2, 16777217, 0⟩, ⟨0, 3, 16777217, 0⟩]

def fS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩], [⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩]]

def fO : List (Nat × List Tm × List Tm) := [(12, [⟨5, 1, false⟩], [⟨1, 1, false⟩]), (13, [⟨0, 2, false⟩], [⟨1, 1, false⟩]), (14, [⟨2, 2, false⟩], [⟨1, 1, false⟩]), (15, [⟨3, 1, false⟩], [⟨4, 1, false⟩]), (16, [⟨10, 1, false⟩], [⟨13, 1, false⟩]), (17, [⟨2, 1, false⟩], [⟨15, 1, false⟩, ⟨12, 1, true⟩, ⟨6, 2, false⟩]), (18, [⟨11, 1, false⟩], [⟨14, 1, false⟩]), (19, [], [])]

def fS1 : List (List Tm) := [[⟨16, 1, false⟩], [⟨17, 1, false⟩], [⟨18, 1, false⟩], [⟨19, 1, false⟩]]


theorem f_eq : (steps finSteps).inlineAll = seqCW (.block carA) mlW fL := by kernel_rfl

theorem f_run : RunW parFn Ya Yb Yc Yo (2 ^ 39 - 1) zK fK0 fL fK1 := by decide +kernel

theorem f_num : numbered (fL.flatMap BlkW.blks) fIds = true := by decide +kernel

theorem f_sym : symRun fS0 (fL.flatMap BlkW.blks) fIds = fS1 := by decide +kernel

theorem f_obl : oblig fS0 (fL.flatMap BlkW.blks) fIds = fO := by decide +kernel

theorem fO_ok : OkO 12 fO = true := by decide

/-- The end's blocks, run from their inputs' values. -/
theorem fin_wp (I : Nat → Fin p) {s : State} (hc : Ctx parFn s) (hk : KOk kFix s)
    (hH : HoldsW UW 0 11 s fK0 I) :
    WP isa (steps finSteps).inlineAll s fun t => VsL parFn s t ∧ Ctx parFn t ∧ KOk kFix t ∧
      HoldsW UW 0 11 t fK1 fun i => evF (envO I fO) (fS1.getD i []) := by
  rw [f_eq]
  refine run_okW parL_Fn hX39 (by decide) prodsFn f_run hc hk (hH.congr (y := fun i =>
      evF (envO I fO) (fS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I fO) (fL.flatMap BlkW.blks) fS0 fIds f_num (by rw [f_obl]; exact envO_ok fO 12 I fO_ok), f_sym]
  have hi' : i < 12 := hi
  rw [show fS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low fO 12 I fO_ok i hi']

/-! ## The end on points -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

theorem fP (E : Nat → Fe C) (hok : ∀ q ∈ fO, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 12 = E 5 * E 1 ∧ E 13 = 2 * E 0 * E 1 ∧ E 14 = 2 * E 2 * E 1 ∧ E 15 = E 3 * E 4 ∧
    E 16 = E 13 * E 10 ∧ E 17 = (E 15 - E 12 + 2 * E 6) * E 2 ∧ E 18 = E 14 * E 11 := by
  simp only [fO, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false,
    Bool.cond_true, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, -⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring,
    by rw [o6]; ring⟩

/-- The end on points: from the chain's last state, `(X, Y, Z)` with `x = X / Z`, `y = Y / Z` the point's. -/
theorem fin_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {S U : Fe C} {P : Point C} {e : Nat → Nat → Int}
    {Ex En : Nat → Fe C} {I : Nat → Fe C} (hS : S ≠ 0) (hq : QC S P e Ex En 87 U (I 0) (I 1) (I 2) (I 3) (I 4))
    (hn : I 5 = En 0) (h0 : I 6 = 0) (hsc : I 10 = S) (hc : I 11 = S * S * S) :
    ∃ xR yR, zmul (acc e 87) P = .affine xR yR ∧ envO I fO 18 ≠ 0 ∧ envO I fO 16 = xR * envO I fO 18 ∧
      envO I fO 17 = yR * envO I fO 18 := by
  obtain ⟨-, t, ht, hz, he, xR, yR, hR, hX, hW⟩ := hq
  rw [show 87 - 87 = 0 from rfl, ← hn] at hW
  have L : ∀ i < 12, envO I fO i = I i := envO_low fO 12 I fO_ok
  obtain ⟨e12, e13, e14, e15, e16, e17, e18⟩ := fP (envO I fO) (fun q hq => envO_ok fO 12 I fO_ok q hq)
  rw [L 5 (by decide), L 1 (by decide)] at e12
  rw [L 0 (by decide), L 1 (by decide)] at e13
  rw [L 2 (by decide), L 1 (by decide)] at e14
  rw [L 3 (by decide), L 4 (by decide)] at e15
  rw [L 10 (by decide), e13, hsc] at e16
  rw [L 6 (by decide), L 2 (by decide), e12, e15, h0] at e17
  rw [L 11 (by decide), e14, hc] at e18
  refine ⟨xR, yR, hR, ?_, ?_, ?_⟩
  · rw [e18, hz, he]
    exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero h2 (pow_ne_zero' hC ht)) (pow_ne_zero' hC ht))
      (hC.mul_ne_zero (hC.mul_ne_zero hS hS) hS)
  · rw [e16, e18, he, hz]
    linear_combination (2 * t ^ 3 * S) * hX
  · rw [e17, e18, he, hz]
    linear_combination (t ^ 2) * hW + (I 5 * t ^ 2) * he
where
  pow_ne_zero' (hC : Law C) {t : Fe C} (ht : t ≠ 0) : ∀ {n : Nat}, t ^ n ≠ 0
    | 0 => by rw [pow_zero]; exact hC.one_ne_zero
    | n + 1 => by rw [pow_succ]; exact hC.mul_ne_zero (pow_ne_zero' hC ht) ht

end Pts

end VG.Proof.Fe48.X86_64.P521C6
