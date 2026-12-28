module

public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.Plane
import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.Comb

/-!
# Tangent coordinates, for `a = -3`

A Jacobian point kept with `N = 2Y` and the tangent's numerator split as
`K N + E = 3 X² - 3 Z⁴` doubles in 4 products and 3 squares (`dblT`): its
`L = K N + E` is the tangent's slope times `2YZ`, and after the doubling
`K' = L`, `E' = s²` keep the split. Every step gives the negative of the
point (`TanJ.dbl`): the doubling `-[2]Q`, the mixed addition (`maddT`, of an
affine point of `x` and `2 y`) `-(Q + W)`, which needs no `K` or `E` and leaves
them split again (`TanJ.madd`).

`TanJ C h f X N Z K E Q`: `(X : h N : f Z)` is a Jacobian triple of `Q`
(`InvJ`), `h` being one half, and `N K + E = 3 X² - 3 (f Z)⁴`. The factor `f`
is the common `Z` of a table over which the code adds, whose entries are
`(x f², 2 y f³)` rather than affine (`TanJ.madd`'s `hE`); the code's `Z` is the
point's over `f`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The tangent doubling, of `(X, N, Z, K, E)`: `-[2]` of the point. -/
def dblT (X N Z K E : F) : F × F × F × F × F :=
  let g := N * N; let L := K * N + E; let v := -(X * g); let X' := L * L + 2 * v; let s := X' + v
  (X', 2 * (L * s) + g * g, Z * N, L, s * s)

/-- The mixed addition of `(x, y)`, with `h` one half: `-(Q + W)` for the point `W` of `x` and `y / 2`. -/
def maddT (h X N Z x y : F) : F × F × F × F × F :=
  let a := Z * Z; let u := x * a; let s := y * (Z * a); let e := u - X; let r := s - N; let c := e * e
  let v := -(X * c); let j := e * c; let K := h * r; let X' := K * K + 2 * v - j; let s5 := X' + v
  (X', r * s5 + j * N, Z * e, K, s5 * (s5 - j))

/-- After a mixed addition the tangent split holds again, for points of one curve (`e`). -/
theorem maddJF_tan (x1 y1 Z x2 y2 : F) (e : y1 * y1 - x1 * x1 * x1 + 3 * x1 = y2 * y2 - x2 * x2 * x2 + 3 * x2) :
    (-2 * (maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).2.1) * (y2 * (Z * (Z * Z)) - y1 * (Z * Z * Z)) +
        ((maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).1 - x1 * (Z * Z) * ((x2 * (Z * Z) - x1 * (Z * Z)) * (x2 * (Z * Z) - x1 * (Z * Z)))) *
        ((maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).1 - x1 * (Z * Z) * ((x2 * (Z * Z) - x1 * (Z * Z)) * (x2 * (Z * Z) - x1 * (Z * Z))) -
          (x2 * (Z * Z) - x1 * (Z * Z)) * ((x2 * (Z * Z) - x1 * (Z * Z)) * (x2 * (Z * Z) - x1 * (Z * Z)))) =
      3 * ((maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).1 * (maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).1) -
        3 * ((maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).2.2 * (maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).2.2 *
          ((maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).2.2 * (maddJF (x1 * (Z * Z)) (y1 * (Z * Z * Z)) Z x2 y2).2.2)) :=
  eq_of_diff (c := Z * Z * Z * Z * Z * Z * Z * Z * Z * Z * Z * Z * ((x1 - x2) * (x1 - x2) * (x1 - x2))) (by simp only [maddJF]; grind) e

end

variable {C : Curve}

/-- `-(P + Q) = -P + -Q`. -/
theorem Law.neg_add (hC : Law C) {P Q : Point C} (hP : onCurve C P = true) (hQ : onCurve C Q = true) :
    negPt (Spec.Weierstrass.add P Q) = Spec.Weierstrass.add (negPt P) (negPt Q) := by
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hPQ := hC.onCurve_add hP hQ
  apply hf.inj (onCurve_negPt hPQ) (hC.onCurve_add (onCurve_negPt hP) (onCurve_negPt hQ))
  rw [hf.neg hPQ, hf.add hP hQ, hf.add (onCurve_negPt hP) (onCurve_negPt hQ), hf.neg hP, hf.neg hQ]
  grind

/-- `[k](-P) = -[k]P`. -/
theorem Law.mul_negPt (hC : Law C) {P : Point C} (hP : onCurve C P = true) (k : Nat) : mul k (negPt P) = negPt (mul k P) := by
  obtain ⟨A, _, f, hf⟩ := hC.group
  apply hf.inj (hC.onCurve_mul (onCurve_negPt hP) k) (onCurve_negPt (hC.onCurve_mul hP k))
  rw [hf.mul (onCurve_negPt hP), hf.neg hP, hf.neg (hC.onCurve_mul hP k), hf.mul hP, Lean.Grind.IntModule.zsmul_neg]

/-- `(X : h N : f Z)` stands for `Q`, and `N K + E = 3 X² - 3 (f Z)⁴`. -/
def TanJ (C : Curve) (h f X N Z K E : Fe C) (Q : Point C) : Prop :=
  InvJ C X (h * N) (f * Z) Q ∧ N * K + E = 3 * (X * X) - 3 * (f * Z * (f * Z) * (f * Z * (f * Z)))

/-- `K = 0` and `E = 3 X² - 3 (f Z)⁴` split the tangent. -/
theorem TanJ.start {h f X N Z : Fe C} {Q : Point C} (j : InvJ C X (h * N) (f * Z) Q) :
    TanJ C h f X N Z 0 (3 * (X * X) - 3 * (f * Z * (f * Z) * (f * Z * (f * Z)))) Q :=
  ⟨j, by grind⟩

theorem TanJ.dbl (hC : Law C) (ha : AM3 C) {h f X N Z K E : Fe C} {Q : Point C} (hh : 2 * h = 1) (hQ : onCurve C Q = true)
    (t : TanJ C h f X N Z K E Q) :
    TanJ C h f (dblT X N Z K E).1 (dblT X N Z K E).2.1 (dblT X N Z K E).2.2.1 (dblT X N Z K E).2.2.2.1 (dblT X N Z K E).2.2.2.2
      (negPt (Spec.Weierstrass.add Q Q)) := by
  obtain ⟨j, e⟩ := t
  have jd := (InvJ.dbl hC ha hQ j).negY
  have hN : N = 2 * (h * N) := by grind
  generalize h * N = Y at j jd hN
  subst hN
  have eE : E = 3 * (X * X) - 3 * (f * Z * (f * Z) * (f * Z * (f * Z))) - 2 * Y * K := by grind
  subst eE
  refine ⟨jd.rescale hC (l := 1) (m := 1) hC.one_ne_zero hC.one_ne_zero ?_ ?_ ?_, ?_⟩
  · simp only [dblT, dblJF]; grind
  · simp only [dblT, dblJF]; grind
  · simp only [dblT, dblJF]; grind
  · simp only [dblT]; grind

theorem TanJ.madd (hC : Law C) (ha : AM3 C) {h f X N Z K E x y : Fe C} {T W : Point C} (hh : 2 * h = 1) (hT : onCurve C T = true)
    (hW : onCurve C W = true) (n0 : T ≠ .infinity) (n1 : T ≠ W) (hf : f ≠ 0) (t : TanJ C h f X N Z K E T) (hE : InvJ C x (h * y) f W) :
    TanJ C h f (maddT h X N Z x y).1 (maddT h X N Z x y).2.1 (maddT h X N Z x y).2.2.1 (maddT h X N Z x y).2.2.2.1 (maddT h X N Z x y).2.2.2.2
      (negPt (Spec.Weierstrass.add T W)) := by
  obtain ⟨j, -⟩ := t
  cases W with
  | infinity => exact absurd ((hE.z_zero_iff hC).mpr rfl) hf
  | affine x2 y2 =>
  cases T with
  | infinity => exact absurd rfl n0
  | affine x1 y1 =>
  have jm := (j.madd hC ha hT hW (fun h0 => n0 ((j.z_zero_iff hC).mp h0)) n1).negY
  obtain ⟨ex, ey⟩ := hE.affine_coords hC
  obtain ⟨eX, eY⟩ := j.affine_coords hC
  have hy : y = 2 * (h * y) := by grind
  have hN : N = 2 * (h * N) := by grind
  rw [ey] at hy
  rw [eY] at hN
  subst ex hy hN eX
  rw [eY] at jm
  have e1 : y1 * y1 = x1 * x1 * x1 + -3 * x1 + Fin.ofNat C.p C.b := by
    have h1 := hT; simp only [onCurve, decide_eq_true_eq] at h1; rw [ha] at h1; exact h1
  have e2 : y2 * y2 = x2 * x2 * x2 + -3 * x2 + Fin.ofNat C.p C.b := by
    have h2 := hW; simp only [onCurve, decide_eq_true_eq] at h2; rw [ha] at h2; exact h2
  have tan := maddJF_tan x1 y1 (f * Z) x2 y2 (by grind)
  refine ⟨jm.rescale hC (l := 1) (m := 1) hC.one_ne_zero hC.one_ne_zero ?_ ?_ ?_, ?_⟩
  · simp only [maddT, maddJF]; grind
  · simp only [maddT, maddJF]; grind
  · simp only [maddT, maddJF]; grind
  · simp only [maddJF] at tan
    simp only [maddT]
    grind

end VG.Proof.Weierstrass
