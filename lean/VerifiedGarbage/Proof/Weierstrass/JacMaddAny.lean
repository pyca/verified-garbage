module

public import VerifiedGarbage.Proof.Weierstrass.JacMadd

/-!
# Mixed Jacobian addition on any curve

`InvJ.madd` proves madd-2004-hmv (`maddJF`) through Algorithm 5 of the
complete formulas for `a = -3` (`Law.add3m`), but the formula itself does
not read `a`. `InvJ.maddAny` proves it for any curve, from the affine sum:
for distinct `x`, with `l = (y₂ - y₁) / (x₂ - x₁)`, `H = Z₁²(x₂ - x₁)` and
`r = Z₁³(y₂ - y₁) = l Z₁ H`, the triple is `(x₃ Z₃², y₃ Z₃³, Z₃)` for
`Z₃ = Z₁ H`; for equal `x` and points that differ, `y₂ = -y₁` and `Z₃ = 0`.
So a signed comb's Jacobian accumulator serves curves of any `a`
(secp256k1, brainpool).

Its one doubling, on such curves, is `dblJAF` (dbl-2007-bl's formulas with
`a` read): `M = 3X² + aZ⁴`, `S = 4XY²`, `X₃ = M² - 2S`,
`Y₃ = M(S - X₃) - 8Y⁴`, `Z₃ = 2YZ`, which `InvJ.dblAny` proves from the
affine tangent `l = (3x² + a) / 2y` (and `Z₃ = 0` for `y = 0` or `O`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- `d · d^(p-2) = 1` for `d ≠ 0` (Fermat, as `Law.x_eq` gives it). -/
theorem Law.inv_mul (hC : Law C) {d : Fe C} (hd : d ≠ 0) : d * Spec.Weierstrass.inv d = 1 := by
  have h : Rep C (1 * d) (0 * d) d (.affine 1 0) := ⟨hd, rfl, rfl⟩
  have e := hC.x_eq h
  show d * d ^ (C.p - 2) = 1
  rw [e]; grind

/-- Mixed addition keeps `InvJ`, on any curve, for a Jacobian triple of a
point other than `O` (`Z₁ ≠ 0`) and an affine point of the curve other than
it. -/
theorem InvJ.maddAny (hC : Law C) {X1 Y1 Z1 x2 y2 : Fe C} {Q : Point C}
    (hQ : onCurve C Q = true) (hE : onCurve C (.affine x2 y2) = true)
    (h : InvJ C X1 Y1 Z1 Q) (hZ : Z1 ≠ 0) (hne : Q ≠ .affine x2 y2) :
    InvJ C (maddJF X1 Y1 Z1 x2 y2).1 (maddJF X1 Y1 Z1 x2 y2).2.1 (maddJF X1 Y1 Z1 x2 y2).2.2
      (Spec.Weierstrass.add Q (.affine x2 y2)) := by
  rcases h with ⟨-, hZ0⟩ | h
  · exact absurd hZ0 hZ
  cases Q with
  | infinity => exact absurd h.2.2 (cube_ne_zero hC hZ)
  | affine x1 y1 =>
    obtain ⟨hZ3, hXZ, hY⟩ := h
    have hX : X1 = x1 * (Z1 * Z1) := hC.cancel hZ (by grind)
    subst hX hY
    by_cases hx : x1 = x2
    · -- The same `x`: `y₂ = -y₁` (the points differ), the sum is `O`, and `Z₃ = 0`.
      subst hx
      have e1 : y1 * y1 = x1 * x1 * x1 + Fin.ofNat C.p C.a * x1 + Fin.ofNat C.p C.b := by
        have h1 := hQ; simp only [onCurve, decide_eq_true_eq] at h1; exact h1
      have e2 : y2 * y2 = x1 * x1 * x1 + Fin.ofNat C.p C.a * x1 + Fin.ofNat C.p C.b := by
        have h2 := hE; simp only [onCurve, decide_eq_true_eq] at h2; exact h2
      have hy : y2 = -y1 := by
        have hyy : (y2 - y1) * (y2 + y1) = 0 := by grind
        refine Classical.byContradiction fun hy => ?_
        have h1 : y2 - y1 ≠ 0 := fun h0 => hne (by congr 1; grind)
        exact hC.mul_ne_zero h1 (fun h0 => hy (by grind)) hyy
      refine Or.inl ⟨?_, ?_⟩
      · simp only [Spec.Weierstrass.add, hy, and_self, ↓reduceIte]
      · rw [maddJF_z]; grind
    · -- Distinct `x`: the affine sum, by its slope.
      have hd : x2 - x1 ≠ 0 := fun h0 => hx (by grind)
      have hi := hC.inv_mul hd
      have hH : x2 * (Z1 * Z1) - x1 * (Z1 * Z1) ≠ 0 := by
        intro h0
        have : (x2 - x1) * (Z1 * Z1) = 0 := by grind
        exact hC.mul_ne_zero hd (hC.mul_ne_zero hZ hZ) this
      have hZ3' : (maddJF (x1 * (Z1 * Z1)) (y1 * (Z1 * Z1 * Z1)) Z1 x2 y2).2.2 ≠ 0 := by
        rw [maddJF_z]; exact hC.mul_ne_zero hZ hH
      have hS : Spec.Weierstrass.add (Point.affine x1 y1) (Point.affine x2 y2) =
          .affine ((y2 - y1) * Spec.Weierstrass.inv (x2 - x1) * ((y2 - y1) * Spec.Weierstrass.inv (x2 - x1)) - x1 - x2)
            ((y2 - y1) * Spec.Weierstrass.inv (x2 - x1) * (x1 - ((y2 - y1) * Spec.Weierstrass.inv (x2 - x1) *
              ((y2 - y1) * Spec.Weierstrass.inv (x2 - x1)) - x1 - x2)) - y1) := by
        simp only [Spec.Weierstrass.add, hx, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hS]
      have hl : y2 - y1 = (y2 - y1) * Spec.Weierstrass.inv (x2 - x1) * (x2 - x1) := by grind
      generalize (y2 - y1) * Spec.Weierstrass.inv (x2 - x1) = l at hl
      have hy2 : y2 = y1 + l * (x2 - x1) := by grind
      subst hy2
      refine Or.inr ⟨cube_ne_zero hC hZ3', ?_, ?_⟩
      · simp only [maddJF]; grind
      · simp only [maddJF]; grind

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- Jacobian doubling for any `a`. -/
def dblJAF (a X Y Z : F) : F × F × F :=
  let xx := X * X; let yy := Y * Y; let zz := Z * Z
  let s := 4 * (X * yy); let m := 3 * xx + a * (zz * zz)
  let ox := m * m - 2 * s
  (ox, m * (s - ox) - 8 * (yy * yy), 2 * (Y * Z))

end

/-- Doubling keeps `InvJ`, on any curve, for a point of the curve. -/
theorem InvJ.dblAny (hC : Law C) {X Y Z : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : InvJ C X Y Z Q) :
    InvJ C (dblJAF (Fin.ofNat C.p C.a) X Y Z).1 (dblJAF (Fin.ofNat C.p C.a) X Y Z).2.1
      (dblJAF (Fin.ofNat C.p C.a) X Y Z).2.2 (Spec.Weierstrass.add Q Q) := by
  rcases h with ⟨rfl, hZ0⟩ | h
  · refine Or.inl ⟨rfl, ?_⟩
    simp only [dblJAF, hZ0]; grind
  cases Q with
  | infinity =>
    obtain ⟨-, -, hZ3⟩ := h
    have hZ : Z = 0 := Classical.byContradiction fun h0 => cube_ne_zero hC h0 hZ3
    refine Or.inl ⟨rfl, ?_⟩
    simp only [dblJAF, hZ]; grind
  | affine x y =>
    obtain ⟨hZ3, hXZ, hY⟩ := h
    have hZ : Z ≠ 0 := fun h0 => hZ3 (by rw [h0]; grind)
    have hX : X = x * (Z * Z) := hC.cancel hZ (by grind)
    subst hX hY
    by_cases hy : y = -y
    · -- `2y = 0`: the double is `O`, and `Z₃ = 0`.
      refine Or.inl ⟨?_, ?_⟩
      · have hc : (True ∧ y = -y) := ⟨trivial, hy⟩
        simp only [Spec.Weierstrass.add]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · simp only [dblJAF]
        have : y + y = 0 := by grind
        grind
    · have hd : 2 * y ≠ 0 := fun h0 => hy (by grind)
      have hi := hC.inv_mul hd
      have hS : Spec.Weierstrass.add (Point.affine x y) (Point.affine x y) =
          .affine ((3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y) *
              ((3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y)) - 2 * x)
            ((3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y) *
              (x - ((3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y) *
                ((3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y)) - 2 * x)) - y) := by
        simp only [Spec.Weierstrass.add, true_and, hy, ↓reduceIte, ne_eq, not_true_eq_false]
      rw [hS]
      have hl : 3 * x * x + Fin.ofNat C.p C.a =
          (3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y) * (2 * y) := by grind
      generalize (3 * x * x + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * y) = l at hl
      generalize Fin.ofNat C.p C.a = a at hl ⊢
      have ha : a = l * (2 * y) - 3 * x * x := by grind
      subst ha
      have hZ3' : (dblJAF (l * (2 * y) - 3 * x * x) (x * (Z * Z)) (y * (Z * Z * Z)) Z).2.2 ≠ 0 := by
        simp only [dblJAF]
        have : 2 * (y * (Z * Z * Z) * Z) = (2 * y) * (Z * Z * Z * Z) := by grind
        rw [this]; exact hC.mul_ne_zero hd (hC.mul_ne_zero (cube_ne_zero hC hZ) hZ)
      refine Or.inr ⟨cube_ne_zero hC hZ3', ?_, ?_⟩
      · simp only [dblJAF]; grind
      · simp only [dblJAF]; grind

end VG.Proof.Weierstrass
