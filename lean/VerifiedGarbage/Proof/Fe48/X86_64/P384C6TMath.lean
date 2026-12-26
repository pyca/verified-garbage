module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Math
public import VerifiedGarbage.Proof.Weierstrass.Step5r4
import Mathlib.Tactic.Ring

/-!
# P-384's six-base comb: the table's steps on points

The table phase (`P384C6.tblSteps`) takes the plane states of `P_v = 2^(64 v) P` (`v < 6`) and of `2 P` to points at
one scale, then sums them in three levels of chords at a common scale. These are its steps, one lane at a time:

* `exitP`: a plane state `(s, η, t, H)` of `Q` at the scale `k` gives `X₀ = (H + t)² + 4 s t = 12 k² x`, `3 t H s =
  6 k³ y`, `X₀² - 8 (H + t) 3 t H s = 144 k⁴` (with `a = -3`) and `η³ s = k³`;
* `comS`: with a cofactor `c` of `144 k⁴` to a common `F`, the products give `Q` at the scale `F / 24`;
* `lvl`, `lvlM`: a chord `A ± B` at the scale `z Q`, from `A` and `B` at `z` and a cofactor of `B_x - A_x` to `Q`;
* `scl`: a point at `z` rescaled to `z Q`; `tent`: a point at `z` as a table entry (`x`, `2 y`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Fe48.X86_64.P384Chain

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem ex_zq {H t s k l0 x0 y0 : F} (hl : H + t = 2 * k * l0)
    (hX : (H + t) * (H + t) + 4 * (s * t) = x0 * (12 * (k * k)))
    (hY : 12 * t * H * s = y0 * (24 * (k * k * k))) (hA : l0 * (2 * y0) = 3 * x0 * x0 + -3) :
    ((H + t) * (H + t) + 4 * (s * t)) * ((H + t) * (H + t) + 4 * (s * t)) -
      4 * ((2 * H + 2 * t) * (3 * t * H * s)) = 144 * (k * k * (k * k)) := by
  have e1 : 4 * ((2 * H + 2 * t) * (3 * t * H * s)) = 2 * (H + t) * (12 * t * H * s) := by grind
  rw [e1, hX, hl, hY]
  exact eq_of_diff (c := -48 * (k * k * (k * k))) (by grind) hA

theorem ex_e3 {eta s k S : F} (hs : s = k * S) (he : k * k = eta * eta * eta * S) :
    eta * eta * eta * s = k * k * k := by
  rw [hs, show k * k * k = k * (k * k) by grind, he]; grind

theorem ex_y {t H s y0 k : F} (h : 12 * t * H * s = y0 * (24 * (k * k * k))) :
    (3 * t * H * s) * 4 = (y0 * (6 * (k * k * k))) * 4 := by grind

theorem com_x {x0 k c i : F} (hi : 24 * i = 1) :
    3 * (x0 * (12 * (k * k)) * (k * k * k * (k * k * k) * (c * c))) =
      x0 * (144 * (k * k * (k * k)) * c * i * (144 * (k * k * (k * k)) * c * i)) := by
  exact eq_of_diff (c := -36 * x0 * (k * k * (k * k) * (k * k * (k * k))) * (c * c) * (1 + 24 * i)) (by grind) hi

theorem com_y {y0 k c i : F} (hi : 24 * i = 1) :
    6 * (y0 * (6 * (k * k * k)) * (k * k * k * (k * k * k) * (k * k * k) * (c * c * (6 * c)))) =
      y0 * (144 * (k * k * (k * k)) * c * i * (144 * (k * k * (k * k)) * c * i) *
        (144 * (k * k * (k * k)) * c * i)) := by
  exact eq_of_diff (c := -216 * y0 * (k * k * (k * k) * (k * k * (k * k)) * (k * k * (k * k))) * (c * c * c) *
    (1 + 24 * i + 576 * (i * i))) (by grind) hi

end Alg

variable {C : Curve}

theorem thF1 (s t H : Fe C) : (thirdsF s t H 1).1 = (H + t) * (H + t) + 4 * (s * t) := by
  simp only [thirdsF]; grind

theorem thF2 (s t H : Fe C) : (thirdsF s t H 1).2.1 = 12 * t * H * s := by
  simp only [thirdsF]; grind

theorem thL (s t H : Fe C) : thirdsL s t H 1 = H + t := by
  simp only [thirdsL]; grind

/-- What the table takes from a plane state. -/
theorem exitP (hC : Law C) (ha : AM3 C) (h4 : (4 : Fe C) ≠ 0) {c : Chain C} (hc : c.Ok) {s eta t H k : Fe C}
    (h : PlaneSt c s eta t H k) :
    (H + t) * (H + t) + 4 * (s * t) = c.x0 * (12 * (k * k)) ∧
    3 * t * H * s = c.y0 * (6 * (k * k * k)) ∧
    ((H + t) * (H + t) + 4 * (s * t)) * ((H + t) * (H + t) + 4 * (s * t)) -
      4 * ((2 * H + 2 * t) * (3 * t * H * s)) = 144 * (k * k * (k * k)) ∧
    eta * eta * eta * s = k * k * k := by
  obtain ⟨h1, h2, -⟩ := h.thirds hC hc 1
  have hl := h.lval hC hc 1
  rw [thF1, show k * 1 * (k * 1) = k * k by grind] at h1
  rw [thF2, show k * 1 * (k * 1) * (k * 1) = k * k * k by grind] at h2
  rw [thL, show k * 1 = k by grind] at hl
  have hA : slope C c.x0 c.y0 * (2 * c.y0) = 3 * c.x0 * c.x0 + -3 := by
    rw [slope_mul hC hc.y0, ha]
  exact ⟨h1, cancel_right hC h4 (ex_y h2), ex_zq hl h1 h2 hA, ex_e3 h.hs h.heta⟩

theorem ne_of_inv {F i : Fe C} (hF : F ≠ 0) (hi : 24 * i = 1) : i ≠ 0 := by
  rintro rfl
  exact hF (by rw [show F = F * (24 * 0) by rw [hi]; grind]; grind)

/-- A point off its exit, at the common scale `F / 24`. -/
theorem comS (hC : Law C) {x0 y0 k c F i X0 Ts3 E2 E3 c2 c36 E2c A E3c B : Fe C}
    (hX0 : X0 = x0 * (12 * (k * k))) (hT : Ts3 = y0 * (6 * (k * k * k))) (hE2 : E2 = k * k * k * (k * k * k))
    (hE3 : E3 = E2 * (k * k * k)) (hcF : 144 * (k * k * (k * k)) * c = F) (hi : 24 * i = 1) (hF : F ≠ 0)
    (h1 : c2 = c * c) (h2 : c36 = c2 * (6 * c)) (h3 : E2c = E2 * c2) (h4 : A = X0 * E2c) (h5 : E3c = E3 * c36)
    (h6 : B = Ts3 * E3c) :
    Sc (F * i) (3 * A) (6 * B) (.affine x0 y0) := by
  refine ⟨hC.mul_ne_zero hF (ne_of_inv hF hi), x0, y0, rfl, ?_, ?_⟩
  · subst hcF h4 h3 h1 hX0 hE2; exact com_x hi
  · subst hcF h6 h5 h2 h1 hT hE3 hE2; exact com_y hi

theorem sc_ne {z X Y : Fe C} {A : Point C} (h : Sc z X Y A) : z ≠ 0 := h.1

theorem sc_x {z X Y : Fe C} {A : Point C} (h : Sc z X Y A) : X = afx A * (z * z) := by
  obtain ⟨-, x, y, rfl, hX, -⟩ := h; exact hX

theorem sc_xne (hC : Law C) {z Ax Ay Bx By : Fe C} {A B : Point C} (hA : Sc z Ax Ay A) (hB : Sc z Bx By B)
    (hx : afx A ≠ afx B) : Ax ≠ Bx := by
  intro e
  rw [sc_x hA, sc_x hB] at e
  exact hx (cancel_right hC (sq_ne hC (sc_ne hA)) e)

open Fin.CommRing in
/-- A chord: `A + B` at the scale `z Q`. -/
theorem lvl (hC : Law C) {z Ax Ay Bx By cof Q Q2 Q3 xa xb ya uu us tt : Fe C} {A B : Point C}
    (hA : Sc z Ax Ay A) (hB : Sc z Bx By B) (hx : afx A ≠ afx B) (hQ : Q ≠ 0)
    (hc : (Bx - Ax) * cof = Q) (h1 : Q2 = Q * Q) (h2 : Q3 = Q2 * Q) (h3 : xa = Q2 * Ax) (h4 : xb = Q2 * Bx)
    (h5 : ya = Q3 * Ay) (h6 : uu = (By - Ay) * cof) (h7 : us = uu * uu) (h8 : tt = uu * (2 * xa + xb - us)) :
    Sc (z * Q) (us - xa - xb) (tt - ya) (Spec.Weierstrass.add A B) := by
  have hs : uu * (Bx - Ax) = (By - Ay) * Q := by rw [h6, ← hc]; ring
  obtain ⟨hz, x, y, e, hX, hY⟩ := Sc.chord hC hA hB (sc_xne hC hA hB hx) hQ hs
  subst h1 h2 h3 h4 h5 h7 h8
  refine ⟨hz, x, y, e, by rw [← hX]; ring, by rw [← hY]; ring⟩

theorem afx_neg (A : Point C) : afx (negPt A) = afx A := by cases A <;> rfl

/-- A chord: `A - B` at the scale `z Q`. -/
theorem lvlM (hC : Law C) {z Ax Ay Bx By cof Q Q2 Q3 xa xb ya uu us tt : Fe C} {A B : Point C}
    (hA : Sc z Ax Ay A) (hB : Sc z Bx By B) (hx : afx A ≠ afx B) (hQ : Q ≠ 0)
    (hc : (Bx - Ax) * cof = Q) (h1 : Q2 = Q * Q) (h2 : Q3 = Q2 * Q) (h3 : xa = Q2 * Ax) (h4 : xb = Q2 * Bx)
    (h5 : ya = Q3 * Ay) (h6 : uu = (-By - Ay) * cof) (h7 : us = uu * uu) (h8 : tt = uu * (2 * xa + xb - us)) :
    Sc (z * Q) (us - xa - xb) (tt - ya) (Spec.Weierstrass.add A (negPt B)) :=
  lvl hC hA hB.neg (by rw [afx_neg]; exact hx) hQ hc h1 h2 h3 h4 h5 h6 h7 h8

open Fin.CommRing in
/-- A point at `z`, at `z Q`. -/
theorem scl {z X Y Q Q2 Q3 X' Y' : Fe C} {A : Point C} (hC : Law C) (hA : Sc z X Y A) (hQ : Q ≠ 0)
    (h1 : Q2 = Q * Q) (h2 : Q3 = Q2 * Q) (hx : X' = X * Q2) (hy : Y' = Y * Q3) : Sc (z * Q) X' Y' A := by
  obtain ⟨hz, x, y, e, hX, hY⟩ := hA
  refine ⟨hC.mul_ne_zero hz hQ, x, y, e, ?_, ?_⟩
  · subst hx h1 hX; ring
  · subst hy h2 h1 hY; ring

open Fin.CommRing in
/-- A point at `z` as a table entry: `x z²` and `2 y z³`. -/
theorem tent {z X Y N : Fe C} {A : Point C} (h : Sc z X Y A) (hN : N = 2 * Y) : Step5r4.TEnt z X N A := by
  obtain ⟨-, x, y, e, hX, hY⟩ := h
  refine ⟨x, y, e, ?_, ?_⟩
  · rw [hX]; ring
  · rw [hN, hY]; ring

end VG.Proof.Fe48.X86_64.P384C6
