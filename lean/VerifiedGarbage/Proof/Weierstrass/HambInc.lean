module

public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: curve-independent lemmas of the signed comb's incomplete additions, for each curve's comb in vectors

/-!
# Hamburg's signed comb with incomplete additions, in Jacobian coordinates

A round's sum of the combs below `c` (`hRound`, `hPre`) is neither the point at infinity nor comb `c`'s entry
(`hamb_safe_acc`, `hamb_safe`, `Proof/Weierstrass/HambSafe.lean`), so the mixed addition of the entry to it in Jacobian
coordinates, which does not hold for those, gives the sum up to comb `c` (`hamb_next`), in a group of prime order.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass OddComb

variable {C : Curve}

theorem hRound_hPre (B t s c i : Nat) : hRound B t s c i = hPre B t s i c := rfl

/-- `n ∣ v` from `[v]P = O`. -/
theorem dvd_of_zmul_inf (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {v : Int} (h : zmul v P = .infinity) : (C.n : Int) ∣ v := by
  have e0 : zmul (0 : Int) P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have := Window5.zmul_dvd hC hO hP hP0 (h.trans e0.symm)
  rwa [Int.sub_zero] at this

/-- A round's sum of the combs below `c ≥ 1` is not the point at infinity. -/
theorem hamb_ne_inf (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {t s c : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hc : 1 ≤ c) (hn : 2 ^ (c * t * s) ≤ C.n) (B i : Nat) :
    zmul (hRound B t s c i) P ≠ .infinity := fun hz =>
  hamb_safe_acc hs ht hc hn B i (dvd_of_zmul_inf hC hO hP hP0 hz)

/-- Comb `c`'s entry `(x, y)` of round `i`, added to the sum of the combs below it (`1 ≤ c`) in Jacobian coordinates `A`
by a mixed addition (`J3.next`), gives the sum up to comb `c`. -/
theorem hamb_next (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {t s c : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 2 ^ ((c + 1) * t * s) ≤ C.n) {B i : Nat} (hc1 : 1 ≤ c)
    {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul (hRound B t s c i) P)) {x y : Fe C} (he : Rep C x y 1 (zmul (hDig B t s c i) P)) :
    InvJ C (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).X (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).Z (zmul (hRound B t s (c + 1) i) P) := by
  have hn' : 2 ^ (c * t * s) ≤ C.n := Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ c)))) hn
  have h0 := hamb_ne_inf hC hO hP hP0 hs ht hc1 hn' B i
  have hE : zmul (hDig B t s c i) P = .affine x y := rep1 hC he
  have hne : zmul (hRound B t s c i) P ≠ .affine x y := fun hq => by
    have := Window5.zmul_dvd hC hO hP hP0 (hq.trans hE.symm)
    refine hamb_safe hs ht hn B i (σ := -1) (Or.inr rfl) ?_
    rw [← hRound_hPre, Int.neg_one_mul, ← Int.sub_eq_add_neg]; exact this
  have hZ : A.Z ≠ 0 := fun hz => h0 (InvJ.eq_infinity (hz ▸ hA))
  have onE : onCurve C (.affine x y) = true := by rw [← hE]; exact hC.onCurve_zmul hP _
  have m := InvJ.madd hC ha (hC.onCurve_zmul hP _) onE hA hZ hne
  have e := J3.next_eq A x y
  dsimp only at e
  have e2 : zmul (hRound B t s (c + 1) i) P = Spec.Weierstrass.add (zmul (hRound B t s c i) P) (.affine x y) := by
    rw [← hE, hC.add_zmul hP]; rfl
  rw [e2, Prod.mk.injEq, Prod.mk.injEq] at *
  rw [e.1, e.2.1, e.2.2]
  exact m

end VG.Proof.Weierstrass
