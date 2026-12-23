module

public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny

-- separate module: curve-generic facts about sums of points in a tree, not specific to P-384

/-!
# Sums of affine points over a common denominator

A pair `(x, n)` at the scale `F ≠ 0` stands for the affine point `(x / F², n / (2 F³))` (`Scl`):
the Jacobian `(x, n / 2, F)`, or the affine point `(x, n / 2)` of the curve rescaled by `F`, on
which formulas that read no curve coefficient work as on the curve. A chord (`chordF`) adds two
points of distinct `x` at one scale `F` and gives minus their sum at a new scale `G`, from the
rise of their ordinates times a factor `l` that makes it the slope at `G` (`chordF_scl`): in a
level of a tree, `l` is the product of the other pairs' differences of `x`, so that every sum of
the level comes out at the same scale, which is never inverted. A leaf, an entry of a table, is
the affine point itself with its ordinate in place of `n` (`μ = 1`, `F = 1`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- `(x, n)` at the scale `F`: the affine point `(x / F², n / (2 F³))`. -/
def Scl (C : Curve) (x n F : Fe C) (Q : Point C) : Prop :=
  F ≠ 0 ∧ ∃ a b, Q = .affine a b ∧ x = a * (F * F) ∧ n = 2 * b * (F * F * F)

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- Minus the sum of `(xa, ma)` and `(xb, mb)`, from `l`, which makes the rise `mb - ma` the
slope at the new scale, and the squares `q2` and the cubes `q3` of the new scale over the old. -/
def chordF (xa ma xb mb l q2 q3 : F) : F × F :=
  let w := (xa + xb) * q2
  let s := (mb - ma) * l
  let X := s * s - w
  let t := 2 * X - w
  (X, s * t + (ma + mb) * q3)

end

/-- The chord gives minus the sum at the scale `G`, for points of distinct `x` whose coordinates
are `(x F², μ y F³)`, when `q2` and `q3` take the squares `F²` to `G²` and `μ F³` to `G³` and the
rise times `l` is the slope times `G`. -/
theorem chordF_scl (hC : Law C) {xa ya xb yb F G μ l q2 q3 : Fe C} (hx : xa ≠ xb) (hG : G ≠ 0)
    (h2 : q2 * (F * F) = G * G) (h3 : μ * (F * F * F) * q3 = G * G * G)
    (hl : μ * (yb - ya) * (F * F * F) * l * (xb - xa) = (yb - ya) * G) :
    Scl C (chordF (xa * (F * F)) (μ * ya * (F * F * F)) (xb * (F * F)) (μ * yb * (F * F * F)) l q2 q3).1
      (chordF (xa * (F * F)) (μ * ya * (F * F * F)) (xb * (F * F)) (μ * yb * (F * F * F)) l q2 q3).2 G
      (negPt (Spec.Weierstrass.add (.affine xa ya) (.affine xb yb))) := by
  have hd : xb - xa ≠ 0 := fun h0 => hx (by grind)
  have hi := hC.inv_mul hd
  have hs : (μ * yb * (F * F * F) - μ * ya * (F * F * F)) * l = (yb - ya) * Spec.Weierstrass.inv (xb - xa) * G := by
    have e : (μ * yb * (F * F * F) - μ * ya * (F * F * F)) * l * (xb - xa) = (yb - ya) * G := by
      rw [← hl]; grind
    calc (μ * yb * (F * F * F) - μ * ya * (F * F * F)) * l
        = (μ * yb * (F * F * F) - μ * ya * (F * F * F)) * l * ((xb - xa) * Spec.Weierstrass.inv (xb - xa)) := by
          rw [hi]; grind
      _ = (yb - ya) * Spec.Weierstrass.inv (xb - xa) * G := by rw [← Lean.Grind.Semiring.mul_assoc, e]; grind
  have hadd : Spec.Weierstrass.add (Point.affine xa ya) (Point.affine xb yb) =
      .affine ((yb - ya) * Spec.Weierstrass.inv (xb - xa) * ((yb - ya) * Spec.Weierstrass.inv (xb - xa)) - xa - xb)
        ((yb - ya) * Spec.Weierstrass.inv (xb - xa) * (xa - ((yb - ya) * Spec.Weierstrass.inv (xb - xa) *
          ((yb - ya) * Spec.Weierstrass.inv (xb - xa)) - xa - xb)) - ya) := by
    simp only [Spec.Weierstrass.add, hx, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
  refine ⟨hG, _, _, by rw [hadd]; rfl, ?_, ?_⟩
  · simp only [chordF]
    rw [hs]
    have e2 : (xa * (F * F) + xb * (F * F)) * q2 = (xa + xb) * (G * G) := by rw [← h2]; grind
    rw [e2]; grind
  · simp only [chordF]
    rw [hs]
    have e2 : (xa * (F * F) + xb * (F * F)) * q2 = (xa + xb) * (G * G) := by rw [← h2]; grind
    have e3 : (μ * ya * (F * F * F) + μ * yb * (F * F * F)) * q3 = (ya + yb) * (G * G * G) := by rw [← h3]; grind
    rw [e2, e3]; grind

/-- `Scl` at the scale `F G` from `Scl` at `F`. -/
theorem Scl.lift {x n F G : Fe C} {Q : Point C} (hC : Law C) (h : Scl C x n F Q) (hG : G ≠ 0) :
    Scl C (x * (G * G)) (n * (G * G * G)) (F * G) Q := by
  obtain ⟨hF, a, b, hQ, hx, hn⟩ := h
  exact ⟨hC.mul_ne_zero hF hG, a, b, hQ, by rw [hx]; grind, by rw [hn]; grind⟩

/-- The double of `R`, whose Jacobian coordinates over the scale `F` are `(X, N / 2, Z)`: `M`
and `-H` at the scale `F N Z`, on a curve with `a = -3`, from `C = F² Z²`. -/
theorem dbl_scl (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    {rx ry F Z X N C' : Fe C} (hF : F ≠ 0) (hZ : Z ≠ 0) (hy : ry ≠ 0)
    (hX : X = rx * (F * F) * (Z * Z)) (hN : N = 2 * ry * (F * F * F) * (Z * Z * Z))
    (hC' : C' = F * F * (Z * Z)) :
    Scl C ((3 * ((X - C') * (X + C'))) * (3 * ((X - C') * (X + C'))) - 2 * (N * N * X))
      (-((N * N) * (N * N) + 2 * ((3 * ((X - C') * (X + C'))) *
        ((3 * ((X - C') * (X + C'))) * (3 * ((X - C') * (X + C'))) - 3 * (N * N * X)))))
      (F * (N * Z)) (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)) := by
  have h2y : 2 * ry ≠ 0 := hC.mul_ne_zero h2 hy
  have hny : ¬ ry = -ry := fun h => h2y (by grind)
  have hi := hC.inv_mul h2y
  have hadd : Spec.Weierstrass.add (Point.affine rx ry) (Point.affine rx ry) =
      .affine ((3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry) *
          ((3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry)) - 2 * rx)
        ((3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry) *
          (rx - ((3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry) *
            ((3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry)) - 2 * rx)) - ry) := by
    simp only [Spec.Weierstrass.add, hny, and_false, ↓reduceIte, ne_eq, not_true_eq_false]
  have hFNZ : F * (N * Z) ≠ 0 := by
    rw [hN]
    exact hC.mul_ne_zero hF (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero h2y
      (hC.mul_ne_zero (hC.mul_ne_zero hF hF) hF)) (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) hZ)) hZ)
  -- the slope, times `2 ry`
  generalize hl : (3 * rx * rx + Fin.ofNat C.p C.a) * Spec.Weierstrass.inv (2 * ry) = l at hadd
  have hl2 : l * (2 * ry) = 3 * rx * rx - 3 := by
    rw [← hl, ha, Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _), hi]
    grind
  refine ⟨hFNZ, _, _, hadd, ?_, ?_⟩
  · subst hX hN hC'; grind
  · subst hX hN hC'; grind

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- `(P + T) + P` without the ordinate of `P + T` (Eisenträger, Lauter, Montgomery), for `P` at
`(X1, -H)` and `T` at `(X2, n2)` over one scale: minus the sum, at that scale times `E` (the
third result). -/
def twiceF (X1 H X2 n2 : F) : F × F × F :=
  let h := X1 - X2
  let I := h * h
  let r := H + n2
  let E := r * r - 4 * (I * (X2 + 2 * X1))
  let q := 2 * (h * H)
  let rE := r * E
  let FF := E * E
  let f := q * I
  let k := 2 * rE + 4 * f
  let l := 2 * (H * (rE + 4 * f)) - FF
  (X2 * FF + q * k, k * l + n2 * (E * E * E), E)

/-! The ring identities of `twiceF_scl`, each from only the facts it needs. -/

theorem twice_s1 {l1 a1 a2 b1 b2 G : F} (hl1 : l1 * (a2 - a1) = b2 - b1) :
    l1 * (2 * G * (a1 * (G * G) - a2 * (G * G))) = -(-(2 * b1 * (G * G * G)) + 2 * b2 * (G * G * G)) := by
  grind

theorem twice_k4 {l1 a1 b1 x3 y3 G h E r H : F} (hy3 : l1 * (a1 - x3) - b1 = y3)
    (s1 : l1 * (2 * G * h) = -r) (hEx : E = (x3 - a1) * (4 * (G * G) * (h * h)))
    (hH : H = -(2 * b1 * (G * G * G))) :
    y3 * (8 * (G * G * G) * (h * h * h)) = r * E + 4 * H * (h * h * h) := by
  have e1 : y3 * (8 * (G * G * G) * (h * h * h)) =
      (l1 * (2 * G * h)) * (a1 - x3) * (4 * (G * G) * (h * h)) - 4 * (2 * b1 * (G * G * G)) * (h * h * h) := by
    rw [← hy3]; grind
  rw [e1, s1, hEx, hH]; grind

theorem twice_hm {l2 a1 b1 x3 y3 G h E H K : F} (hl2 : l2 * (a1 - x3) = b1 - y3)
    (hEx : E = (x3 - a1) * (4 * (G * G) * (h * h))) (hH : H = -(2 * b1 * (G * G * G)))
    (k4 : y3 * (8 * (G * G * G) * (h * h * h)) = K) :
    l2 * (2 * G * h * E) = K - 4 * H * (h * h * h) + 8 * H * (h * h * h) := by
  have e1 : l2 * (2 * G * h * E) = -(l2 * (a1 - x3)) * (8 * (G * G * G) * (h * h * h)) := by
    rw [hEx]; grind
  have e2 : b1 * (8 * (G * G * G) * (h * h * h)) = -4 * H * (h * h * h) := by
    rw [hH]; grind
  rw [e1, hl2, ← k4]; grind

theorem twice_kx4 {l2 a1 x3 G h E m X1 : F} (hm : l2 * (2 * G * h * E) = m)
    (k3 : x3 * (4 * (G * G) * (h * h)) = E + 4 * X1 * (h * h)) (ha : a1 * (G * G) = X1) :
    (l2 * l2 - x3 - a1) * (4 * (G * G) * (h * h) * (E * E)) = m * m - (E + 8 * X1 * (h * h)) * (E * E) := by
  rw [← hm, ← ha]; rw [← ha] at k3; grind

theorem twice_ky4 {l2 x3 x4 y3 G h E m P Q R : F} (hm : l2 * (2 * G * h * E) = m)
    (k3 : x3 * (4 * (G * G) * (h * h)) = P) (kx4 : x4 * (4 * (G * G) * (h * h) * (E * E)) = Q)
    (k4 : y3 * (8 * (G * G * G) * (h * h * h)) = R) :
    (l2 * (x3 - x4) - y3) * (8 * (G * G * G) * (h * h * h) * (E * E * E)) = m * (P * (E * E) - Q) - R * (E * E * E) := by
  rw [← hm, ← k3, ← kx4, ← k4]; grind


theorem twice_fx (X1 H X2 n2 : F) :
    2 * (X1 - X2) * (2 * (X1 - X2)) * (twiceF X1 H X2 n2).1 =
      ((H + n2) * (twiceF X1 H X2 n2).2.2 + 4 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2)) -
          4 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2)) + 8 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2))) *
        ((H + n2) * (twiceF X1 H X2 n2).2.2 + 4 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2)) -
          4 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2)) + 8 * H * ((X1 - X2) * (X1 - X2) * (X1 - X2))) -
      ((twiceF X1 H X2 n2).2.2 + 8 * X1 * ((X1 - X2) * (X1 - X2))) *
        ((twiceF X1 H X2 n2).2.2 * (twiceF X1 H X2 n2).2.2) := by
  simp only [twiceF]; grind

theorem twice_fy (X1 H X2 n2 : F) :
    let h := X1 - X2
    let E := (twiceF X1 H X2 n2).2.2
    let m := (H + n2) * E + 4 * H * (h * h * h) - 4 * H * (h * h * h) + 8 * H * (h * h * h)
    2 * h * (2 * h * (2 * h)) * (twiceF X1 H X2 n2).2.1 =
      -2 * (m * ((E + 4 * X1 * (h * h)) * (E * E) - (m * m - (E + 8 * X1 * (h * h)) * (E * E))) -
        ((H + n2) * E + 4 * H * (h * h * h)) * (E * E * E)) := by
  simp only [twiceF]; grind


theorem twice_hEx {l1 a1 a2 b1 b2 G x3 X1 X2 H n2 : F} (hl1 : l1 * (a2 - a1) = b2 - b1)
    (hx3 : l1 * l1 - a1 - a2 = x3) (hX1 : X1 = a1 * (G * G)) (hX2 : X2 = a2 * (G * G))
    (hH : H = -(2 * b1 * (G * G * G))) (hn2 : n2 = 2 * b2 * (G * G * G)) :
    (twiceF X1 H X2 n2).2.2 = (x3 - a1) * (4 * (G * G) * ((X1 - X2) * (X1 - X2))) := by
  subst hx3 hX1 hX2 hH hn2; simp only [twiceF]; grind

theorem twice_k3 {a1 x3 G h E X1 : F} (hEx : E = (x3 - a1) * (4 * (G * G) * (h * h)))
    (hX1 : X1 = a1 * (G * G)) : x3 * (4 * (G * G) * (h * h)) = E + 4 * X1 * (h * h) := by
  subst hEx hX1; grind

theorem twice_e1x (a h G E : F) :
    2 * h * (2 * h) * (a * (G * E * (G * E))) = a * (4 * (G * G) * (h * h) * (E * E)) := by grind

theorem twice_e1y (a h G E : F) :
    2 * h * (2 * h * (2 * h)) * (2 * -a * (G * E * (G * E) * (G * E))) =
      -2 * (a * (8 * (G * G * G) * (h * h * h) * (E * E * E))) := by grind


theorem eq_of_sub_eq_zero' {a b : F} (h : a - b = 0) : a = b := by grind
theorem neg_eq_iff' {a b : F} (h : -a = b) : a = -b := by grind
theorem sub_self_mul' (a b : F) : (a - a) * b = 0 := by grind

end

/-- `twiceF` gives minus `(P + T) + P` at the scale `G E`, unless `P = ±T` (`X1 = X2`) or
`2 P + T = O` (`E = 0`). -/
theorem twiceF_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {X1 H X2 n2 G : Fe C} {P T : Point C}
    (hP : Scl C X1 (-H) G P) (hT : Scl C X2 n2 G T) (hx : X1 ≠ X2) (hE : (twiceF X1 H X2 n2).2.2 ≠ 0) :
    Scl C (twiceF X1 H X2 n2).1 (twiceF X1 H X2 n2).2.1 (G * (twiceF X1 H X2 n2).2.2)
      (negPt (Spec.Weierstrass.add (Spec.Weierstrass.add P T) P)) := by
  obtain ⟨hG, a1, b1, rfl, hX1, hH⟩ := hP
  obtain ⟨-, a2, b2, rfl, hX2, hn2⟩ := hT
  have ha : a1 ≠ a2 := fun e => hx (by rw [hX1, hX2, e])
  have hd : a2 - a1 ≠ 0 := fun e => ha (eq_of_sub_eq_zero' e).symm
  have hadd1 : Spec.Weierstrass.add (Point.affine a1 b1) (Point.affine a2 b2) =
      .affine ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1)) - a1 - a2)
        ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * (a1 - ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) *
          ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1)) - a1 - a2)) - b1) := by
    simp only [Spec.Weierstrass.add, ha, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
  have hl1 : (b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * (a2 - a1) = b2 - b1 := by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _),
      hC.inv_mul hd, Lean.Grind.Semiring.mul_one]
  generalize (b2 - b1) * Spec.Weierstrass.inv (a2 - a1) = l1 at hadd1 hl1
  rw [hadd1]
  generalize hx3 : l1 * l1 - a1 - a2 = x3
  generalize hy3 : l1 * (a1 - x3) - b1 = y3
  generalize hE' : (twiceF X1 H X2 n2).2.2 = E at hE
  have hH' : H = -(2 * b1 * (G * G * G)) := by exact neg_eq_iff' hH
  have hEx : E = (x3 - a1) * (4 * (G * G) * ((X1 - X2) * (X1 - X2))) := by
    rw [← hE']; exact twice_hEx hl1 hx3 hX1 hX2 hH' hn2
  have hx31 : x3 ≠ a1 := fun e => hE (by rw [hEx, e, sub_self_mul'])
  have hd2 : a1 - x3 ≠ 0 := fun e => hx31 (eq_of_sub_eq_zero' e).symm
  have hadd2 : Spec.Weierstrass.add (Point.affine x3 y3) (Point.affine a1 b1) =
      .affine ((b1 - y3) * Spec.Weierstrass.inv (a1 - x3) * ((b1 - y3) * Spec.Weierstrass.inv (a1 - x3)) - x3 - a1)
        ((b1 - y3) * Spec.Weierstrass.inv (a1 - x3) * (x3 - ((b1 - y3) * Spec.Weierstrass.inv (a1 - x3) *
          ((b1 - y3) * Spec.Weierstrass.inv (a1 - x3)) - x3 - a1)) - y3) := by
    simp only [Spec.Weierstrass.add, hx31, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
  have hl2 : (b1 - y3) * Spec.Weierstrass.inv (a1 - x3) * (a1 - x3) = b1 - y3 := by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _),
      hC.inv_mul hd2, Lean.Grind.Semiring.mul_one]
  generalize (b1 - y3) * Spec.Weierstrass.inv (a1 - x3) = l2 at hadd2 hl2
  rw [hadd2]
  generalize hh0 : X1 - X2 = h at hEx
  have hEd : E = (H + n2) * (H + n2) - 4 * (h * h * (X2 + 2 * X1)) := by
    rw [← hE', ← hh0]; simp only [twiceF]
  have s1 : l1 * (2 * G * h) = -(H + n2) := by
    have := twice_s1 (G := G) hl1; rw [← hX1, ← hX2, ← hn2, ← hH', hh0] at this; exact this
  have k3 := twice_k3 hEx hX1
  have k4 := twice_k4 hy3 s1 hEx hH'
  have hm := twice_hm hl2 hEx hH' k4
  generalize hm0 : (H + n2) * E + 4 * H * (h * h * h) - 4 * H * (h * h * h) + 8 * H * (h * h * h) = m at hm
  have kx4 := twice_kx4 hm k3 hX1.symm
  have ky4 := twice_ky4 hm k3 kx4 k4
  have hh : 2 * h ≠ 0 := hC.mul_ne_zero h2 (fun e => hx (eq_of_sub_eq_zero' (hh0.trans e)))
  refine ⟨hC.mul_ne_zero hG hE, _, _, rfl, ?_, ?_⟩
  · apply hC.cancel (hC.mul_ne_zero hh hh)
    rw [twice_e1x, kx4, ← hm0, ← hE', ← hh0]; exact twice_fx X1 H X2 n2
  · apply hC.cancel (hC.mul_ne_zero hh (hC.mul_ne_zero hh hh))
    rw [twice_e1y, ky4, ← hm0, ← hE', ← hh0]; exact twice_fy X1 H X2 n2


/-- The abscissa of an affine point. -/
def afx : Point C → Fe C
  | .affine a _ => a
  | .infinity => 0

/-- The ordinate of an affine point. -/
def afy : Point C → Fe C
  | .affine _ b => b
  | .infinity => 0

/-- `twiceF`'s factor `E` is not zero when `P + T` and `P` have distinct abscissas. -/
theorem twiceF_E_ne (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {X1 H X2 n2 G : Fe C} {P T : Point C}
    (hP : Scl C X1 (-H) G P) (hT : Scl C X2 n2 G T) (hx : X1 ≠ X2)
    (hne : afx (Spec.Weierstrass.add P T) ≠ afx P) : (twiceF X1 H X2 n2).2.2 ≠ 0 := by
  obtain ⟨hG, a1, b1, rfl, hX1, hH⟩ := hP
  obtain ⟨-, a2, b2, rfl, hX2, hn2⟩ := hT
  have ha : a1 ≠ a2 := fun e => hx (by rw [hX1, hX2, e])
  have hd : a2 - a1 ≠ 0 := fun e => ha (eq_of_sub_eq_zero' e).symm
  have hadd1 : Spec.Weierstrass.add (Point.affine a1 b1) (Point.affine a2 b2) =
      .affine ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1)) - a1 - a2)
        ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * (a1 - ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1) *
          ((b2 - b1) * Spec.Weierstrass.inv (a2 - a1)) - a1 - a2)) - b1) := by
    simp only [Spec.Weierstrass.add, ha, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
  have hl1 : (b2 - b1) * Spec.Weierstrass.inv (a2 - a1) * (a2 - a1) = b2 - b1 := by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _),
      hC.inv_mul hd, Lean.Grind.Semiring.mul_one]
  generalize (b2 - b1) * Spec.Weierstrass.inv (a2 - a1) = l1 at hadd1 hl1
  rw [hadd1] at hne
  simp only [afx] at hne
  rw [twice_hEx hl1 rfl hX1 hX2 (neg_eq_iff' hH) hn2]
  have hX : X1 - X2 ≠ 0 := fun e => hx (eq_of_sub_eq_zero' e)
  have h4 : (4 : Fe C) ≠ 0 := by rw [show (4 : Fe C) = 2 * 2 by grind]; exact hC.mul_ne_zero h2 h2
  exact hC.mul_ne_zero (fun e => hne (eq_of_sub_eq_zero' e))
    (hC.mul_ne_zero (hC.mul_ne_zero h4 (hC.mul_ne_zero hG hG)) (hC.mul_ne_zero hX hX))

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- `-(4 R + T)`, the quad-add of crypto-notes' note 000002 (`quad-add-7r4`, 22M + 6S in seven
rounds of four), in its order: `R` is `(X, N, z, e)`, the Jacobian `(X, N / 2, Z)` with `z = Z²`,
`e = Z³`, over a scale whose square is `c`, `C = c z`; `T` is `(x, n)` over that scale. The
results are `(X', N', z', e', C')` of `-(4 R + T)` in the same form. -/
def quadF (X N z e C x n c : F) : F × F × F × F × F :=
  let m1 := (X - C) * (X + C)
  let g := N * N
  let p := N * e
  let xz := x * z
  let L := 3 * m1
  let A := L * L
  let b1 := g * X
  let gp := g * p
  let U := g * xz
  let D := A - 3 * b1
  let M := A - 2 * b1
  let h := M - U
  let LD := L * D
  let G := g * g
  let S := gp * n
  let I := h * h
  let H := G + 2 * LD
  let r := H + S
  let rr := r * r
  let w := g * z
  let J := I * (U + 2 * M)
  let q := 2 * (h * H)
  let E := rr - 4 * J
  let rE := r * E
  let FF := E * E
  let v := gp * E
  let f := q * I
  let m := rE + 4 * f
  let k := 2 * rE + 4 * f
  let Hm := H * m
  let UF := U * FF
  let e' := v * FF
  let z' := w * FF
  let l := 2 * Hm - FF
  let kl := k * l
  let qk := q * k
  let ne := n * e'
  let C' := c * z'
  (UF + qk, kl + ne, z', e', C')

/-- The double's `x` in `quadF`. -/
def quadM (X N C : F) : F := (3 * ((X - C) * (X + C))) * (3 * ((X - C) * (X + C))) - 2 * (N * N * X)

/-- The double's `H` (minus its `n`) in `quadF`. -/
def quadH (X N C : F) : F :=
  (N * N) * (N * N) + 2 * ((3 * ((X - C) * (X + C))) *
    ((3 * ((X - C) * (X + C))) * (3 * ((X - C) * (X + C))) - 3 * (N * N * X)))

theorem quadF_eq (X N Z e C x n c : F) (he : e = Z * Z * Z) :
    let tw := twiceF (quadM X N C) (quadH X N C) (x * ((N * Z) * (N * Z))) (n * ((N * Z) * (N * Z) * (N * Z)))
    quadF X N (Z * Z) e C x n c = (tw.1, tw.2.1, N * N * (Z * Z) * (tw.2.2 * tw.2.2),
      N * N * (N * e) * tw.2.2 * (tw.2.2 * tw.2.2), c * (N * N * (Z * Z) * (tw.2.2 * tw.2.2))) := by
  intro tw
  have hU : N * N * (x * (Z * Z)) = x * ((N * Z) * (N * Z)) := by grind
  have hS : N * N * (N * e) * n = n * ((N * Z) * (N * Z) * (N * Z)) := by rw [he]; grind
  simp only [quadF, tw, twiceF, quadM, quadH, hU, hS, Prod.mk.injEq, true_and, and_true]
  generalize n * ((N * Z) * (N * Z) * (N * Z)) = S at hS ⊢
  have key : ∀ K E : F, K + n * (N * N * (N * e) * E * (E * E)) = K + S * (E * E * E) := by
    intro K E; rw [← hS]; grind
  exact key _ _
end

/-- `quadF` gives `-(4 R + T)`, for `R = (rx, ry)` and `T` over the scale `F`, on a curve with
`a = -3`, unless `2 R = O` (`ry = 0`), `2 R = ±T` (`x` of the double that of `T`) or
`4 R + T = O`: its `X'` and `N'` are the point over `F Z'`, `z' = Z'²`, `e' = Z'³`. -/
theorem quadF_scl (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    {rx ry F Z X N z e C' x n c : Fe C} {T : Point C} (hF : F ≠ 0) (hZ : Z ≠ 0) (hy : ry ≠ 0)
    (hX : X = rx * (F * F) * (Z * Z)) (hN : N = 2 * ry * (F * F * F) * (Z * Z * Z))
    (hz : z = Z * Z) (he : e = Z * Z * Z) (hC' : C' = F * F * z) (hT : Scl C x n F T)
    (hx : quadM X N C' ≠ x * ((N * Z) * (N * Z)))
    (hE : (twiceF (quadM X N C') (quadH X N C') (x * ((N * Z) * (N * Z)))
      (n * ((N * Z) * (N * Z) * (N * Z)))).2.2 ≠ 0) :
    let S := Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)
    let Z' := N * Z * (twiceF (quadM X N C') (quadH X N C') (x * ((N * Z) * (N * Z)))
      (n * ((N * Z) * (N * Z) * (N * Z)))).2.2
    Scl C (quadF X N z e C' x n c).1 (quadF X N z e C' x n c).2.1 (F * Z')
        (negPt (Spec.Weierstrass.add (Spec.Weierstrass.add S T) S)) ∧
      (quadF X N z e C' x n c).2.2.1 = Z' * Z' ∧ (quadF X N z e C' x n c).2.2.2.1 = Z' * Z' * Z' ∧
      (quadF X N z e C' x n c).2.2.2.2 = c * (Z' * Z') := by
  intro S Z'
  have hd := dbl_scl hC ha h2 hF hZ hy hX hN (hC'.trans (by rw [hz]))
  have hNZ : N * Z ≠ 0 := by
    have := hd.1; intro e0; exact this (by rw [e0]; grind)
  have hT' := hT.lift hC hNZ
  have hd' : Scl C (quadM X N C') (-(quadH X N C')) (F * (N * Z)) S := hd
  have tw := twiceF_scl hC h2 hd' hT' hx hE
  subst hz; rw [quadF_eq X N Z e C' x n c he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Z']; rw [← Lean.Grind.Semiring.mul_assoc F (N * Z)]; exact tw
  · simp only [Z']; grind
  · simp only [Z']; rw [he]; grind
  · simp only [Z']; grind

end VG.Proof.Weierstrass
