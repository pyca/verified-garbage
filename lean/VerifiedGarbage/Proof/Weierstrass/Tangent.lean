module

public import VerifiedGarbage.Proof.Weierstrass.Tree
public import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.Comb

-- separate module: curve-generic facts about tangent coordinates, not specific to P-384

/-!
# Tangent coordinates

A point in Jacobian coordinates `(X, Y, Z)` with `N = 2Y` and the numerator `L = 3X² + aZ⁴` of its tangent's slope
(`TInv`; for `a = -3`, `L = 3 (X - Z²)(X + Z²)`). A doubling from `(X, N, L)` needs no curve coefficient
(`tdbl_ok`): with `g = N²`, `v = g X`, `A = L²` and `D = A - 3v`, `X' = A - 2v`, `N' = 2 L D + g²`, `Z' = N Z` and
`L' = D² + L N'`, which stands for minus the double. An addition of a point `(x, y, d)` (`tadd_ok`) is the Jacobian
addition at twice its scale, after which `L` is computed afresh.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- `(X, N / 2, Z)` stands for `Q`. -/
def TJ (C : Curve) (X N Z : Fe C) (Q : Point C) : Prop := ∃ Y, N = 2 * Y ∧ InvJ C X Y Z Q

/-- `TJ`, and `L` the numerator of the tangent's slope, for `a = -3`. -/
def TInv (C : Curve) (X N Z L : Fe C) (Q : Point C) : Prop := TJ C X N Z Q ∧ L = 3 * ((X - Z * Z) * (X + Z * Z))

/-- Minus the double. -/
def dneg (Q : Point C) : Point C := negPt (Spec.Weierstrass.add Q Q)

/-- A Jacobian triple at another scale. -/
theorem InvJ.scale (hC : Law C) {X Y Z t : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (ht : t ≠ 0) :
    InvJ C (t * t * X) (t * t * t * Y) (t * Z) Q := by
  rcases h with ⟨rfl, hZ⟩ | h
  · exact Or.inl ⟨rfl, by rw [hZ]; grind⟩
  · right
    cases Q with
    | infinity =>
      obtain ⟨hX, hY, hZ⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · grind
      · exact hC.mul_ne_zero (cube_ne_zero hC ht) hY
      · grind
    | affine x y =>
      obtain ⟨hZ, hX, hY⟩ := h
      refine ⟨hC.mul_ne_zero (cube_ne_zero hC ht) hZ |> fun h0 e => h0 (by grind), ?_, ?_⟩
      · have : X * Z * (t * t * t) = x * (Z * Z * Z) * (t * t * t) := by rw [hX]
        grind
      · rw [hY]; grind

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The tangent identity, for free `X`, `N`, `L`. -/
theorem tdbl_L (X N L : F) :
    (L * L - 3 * (N * N * X)) * (L * L - 3 * (N * N * X)) + L * (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N)) =
      3 * ((L * L - 2 * (N * N * X)) * (L * L - 2 * (N * N * X))) + (L - 3 * (X * X)) * (N * N * (N * N)) := by
  grind

theorem tdbl_X (X Y Z : F) :
    (dblJF X Y Z).1 = 3 * ((X - Z * Z) * (X + Z * Z)) * (3 * ((X - Z * Z) * (X + Z * Z))) -
      2 * (2 * Y * (2 * Y) * X) := by
  simp only [dblJF]; grind

theorem tdbl_N (X Y Z : F) :
    2 * -(dblJF X Y Z).2.1 = 2 * (3 * ((X - Z * Z) * (X + Z * Z))) * (3 * ((X - Z * Z) * (X + Z * Z)) *
      (3 * ((X - Z * Z) * (X + Z * Z))) - 3 * (2 * Y * (2 * Y) * X)) + 2 * Y * (2 * Y) * (2 * Y * (2 * Y)) := by
  simp only [dblJF]; grind

end

/-- A doubling in tangent coordinates, without `L'`. -/
theorem tdbl_tj (hC : Law C) (ha : AM3 C) {X N Z L : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : TInv C X N Z L Q) :
    TJ C (L * L - 2 * (N * N * X)) (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N)) (Z * N) (dneg Q) := by
  obtain ⟨⟨Y, rfl, hJ⟩, rfl⟩ := h
  have hD := (InvJ.dbl hC ha hQ hJ).negY
  refine ⟨-(dblJF X Y Z).2.1, (tdbl_N X Y Z).symm, ?_⟩
  rw [← tdbl_X X Y Z, show Z * (2 * Y) = (dblJF X Y Z).2.2 by rw [dblJF_z]; grind]
  exact hD

/-- A doubling in tangent coordinates. -/
theorem tdbl_ok (hC : Law C) (ha : AM3 C) {X N Z L : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : TInv C X N Z L Q) :
    TInv C (L * L - 2 * (N * N * X)) (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N)) (Z * N)
      ((L * L - 3 * (N * N * X)) * (L * L - 3 * (N * N * X)) + L * (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N)))
      (dneg Q) := by
  refine ⟨tdbl_tj hC ha hQ h, ?_⟩
  rw [tdbl_L, h.2]
  grind

/-- An addition of `(x, y, d)` to a point in tangent coordinates, at twice the Jacobian addition's scale, and `L`
afresh. -/
theorem tadd_ok (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {X N Z x y d : Fe C} {P B : Point C}
    (hP : onCurve C P = true) (hB : onCurve C B = true) (h : TJ C X N Z P) (hb : InvJ C x y d B) (hZ : Z ≠ 0)
    (hd : d ≠ 0) (hh : x * (Z * Z) - X * (d * d) ≠ 0) :
    let U := x * (Z * Z)
    let U1 := X * (d * d)
    let S := y * Z * (Z * Z)
    let S1 := N * (d * (d * d))
    let I := (U - U1) * (U - U1)
    let r := 2 * S - S1
    let V := U1 * I
    let J := (U - U1) * (4 * I)
    let X' := r * r - J - 8 * V
    let Z' := (U - U1) * (2 * d * Z)
    TInv C X' (-2 * (r * (r * r - J - 12 * V)) - 2 * (S1 * J)) Z' (3 * ((X' - Z' * Z') * (X' + Z' * Z')))
      (Spec.Weierstrass.add P B) := by
  intro U U1 S S1 I r V J X' Z'
  obtain ⟨Y, rfl, hJ⟩ := h
  have hA := InvJ.scale hC (InvJ.add_ne hC ha hP hB hJ hb hZ hd hh) h2
  refine ⟨⟨2 * 2 * 2 * (jacAddF X Y Z x y d).2.1, ?_, ?_⟩, rfl⟩
  · simp only [jacAddF, U, U1, S, S1, I, r, V, J]; grind
  · have e1 : X' = 2 * 2 * (jacAddF X Y Z x y d).1 := by
      simp only [jacAddF, X', U, U1, S, S1, I, r, V, J]; grind
    have e3 : Z' = 2 * (jacAddF X Y Z x y d).2.2 := by
      simp only [jacAddF, Z', U, U1]; grind
    rw [e1, e3]; exact hA

/-! ## A window: four doublings and an addition -/

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- A doubling as the code computes it, with `N' = g (g - 6 L X) + 2 L³`. -/
def tanDblA (X N L : F) : F × F × F :=
  let g := N * N
  let A := L * L
  let b := g * X
  let N' := g * (g - 6 * (L * X)) + 2 * (L * A)
  (A - 2 * b, N', (A - 3 * b) * (A - 3 * b) + L * N')

/-- A doubling as the code computes it, with `L' = L g² + 3 D (A - b)`. -/
def tanDblB (X N L : F) : F × F × F :=
  let g := N * N
  let A := L * L
  let b := g * X
  let G := g * g
  let D := A - 3 * b
  (A - 2 * b, G + 2 * (L * D), L * G + 3 * (D * (A - b)))

theorem dblA_eq (X N L : F) : tanDblA X N L = (L * L - 2 * (N * N * X), 2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N),
    (L * L - 3 * (N * N * X)) * (L * L - 3 * (N * N * X)) + L * (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N))) := by
  simp only [tanDblA, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblB_eq (X N L : F) : tanDblB X N L = (L * L - 2 * (N * N * X), 2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N),
    (L * L - 3 * (N * N * X)) * (L * L - 3 * (N * N * X)) + L * (2 * L * (L * L - 3 * (N * N * X)) + N * N * (N * N))) := by
  simp only [tanDblB, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The addition as `tadd_ok` states it: `X'`, `N'`, the two factors of `Z'` and `L'`. -/
def tanAdd (X N Z x y d : F) : F × F × F × F × F :=
  let U := x * (Z * Z)
  let U1 := X * (d * d)
  let S := y * Z * (Z * Z)
  let S1 := N * (d * (d * d))
  let I := (U - U1) * (U - U1)
  let r := 2 * S - S1
  let V := U1 * I
  let J := (U - U1) * (4 * I)
  let X' := r * r - J - 8 * V
  let Z' := (U - U1) * (2 * d * Z)
  (X', -2 * (r * (r * r - J - 12 * V)) - 2 * (S1 * J), U - U1, 2 * d * Z, 3 * ((X' - Z' * Z') * (X' + Z' * Z')))

/-- A window: `16 R + B` from `R` in tangent coordinates at the scale `Z` and `B = (x, y, d)`; the scale of the result
is the product of the third and fourth values. -/
def tanWin (X N Z L x y d : F) : F × F × F × F × F :=
  let s1 := tanDblA X N L
  let s2 := tanDblB s1.1 s1.2.1 s1.2.2
  let s3 := tanDblA s2.1 s2.2.1 s2.2.2
  let s4 := tanDblB s3.1 s3.2.1 s3.2.2
  tanAdd s4.1 s4.2.1 (Z * N * s1.2.1 * s2.2.1 * s3.2.1) x y d

end

theorem onCurve_dneg (hC : Law C) {Q : Point C} (hQ : onCurve C Q = true) : onCurve C (dneg Q) = true :=
  onCurve_negPt (hC.onCurve_add hQ hQ)

theorem tdbl_okA (hC : Law C) (ha : AM3 C) {X N Z L : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : TInv C X N Z L Q) : TInv C (tanDblA X N L).1 (tanDblA X N L).2.1 (Z * N) (tanDblA X N L).2.2 (dneg Q) := by
  rw [dblA_eq]; exact tdbl_ok hC ha hQ h

theorem tdbl_okB (hC : Law C) (ha : AM3 C) {X N Z L : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : TInv C X N Z L Q) : TInv C (tanDblB X N L).1 (tanDblB X N L).2.1 (Z * N) (tanDblB X N L).2.2 (dneg Q) := by
  rw [dblB_eq]; exact tdbl_ok hC ha hQ h

theorem tdbl_tjB (hC : Law C) (ha : AM3 C) {X N Z L : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : TInv C X N Z L Q) : TJ C (tanDblB X N L).1 (tanDblB X N L).2.1 (Z * N) (dneg Q) := by
  rw [dblB_eq]; exact tdbl_tj hC ha hQ h

/-- The window's addition, where the point is not `O` and its abscissa is not `B`'s. -/
theorem addT_ok (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {X N Z x y d : Fe C} {P B : Point C}
    (hP : onCurve C P = true) (hB : onCurve C B = true) (h : TJ C X N Z P) (hb : InvJ C x y d B) (hd : d ≠ 0)
    (hO : P ≠ .infinity) (hx : afx P ≠ afx B) :
    TInv C (tanAdd X N Z x y d).1 (tanAdd X N Z x y d).2.1 ((tanAdd X N Z x y d).2.2.1 * (tanAdd X N Z x y d).2.2.2.1)
      (tanAdd X N Z x y d).2.2.2.2 (Spec.Weierstrass.add P B) := by
  obtain ⟨Y, eN, hJ⟩ := h
  have hZ : Z ≠ 0 := fun h0 => hO ((hJ.z_zero_iff hC).1 h0)
  have hd' : B ≠ .infinity := fun h0 => hd ((hb.z_zero_iff hC).2 h0)
  obtain ⟨x1, y1, rfl⟩ : ∃ x1 y1, P = .affine x1 y1 := by
    cases P with
    | infinity => exact absurd rfl hO
    | affine x1 y1 => exact ⟨x1, y1, rfl⟩
  obtain ⟨x2, y2, rfl⟩ : ∃ x2 y2, B = .affine x2 y2 := by
    cases B with
    | infinity => exact absurd rfl hd'
    | affine x2 y2 => exact ⟨x2, y2, rfl⟩
  have c1 := hJ.affine_coords hC
  have c2 := hb.affine_coords hC
  have hx' : x1 ≠ x2 := hx
  have hh : x * (Z * Z) - X * (d * d) ≠ 0 := by
    rw [c1.1, c2.1]
    have := hC.mul_ne_zero (hC.mul_ne_zero (show x2 - x1 ≠ 0 from fun h0 => hx' (by grind)) (hC.mul_ne_zero hd hd))
      (hC.mul_ne_zero hZ hZ)
    intro h0; exact this (by grind)
  exact tadd_ok hC ha h2 hP hB ⟨Y, eN, hJ⟩ hb hZ hd hh

/-- A window, where `16 R` is not `O` and its abscissa is not `B`'s. -/
theorem win_ok (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {X N Z L x y d : Fe C} {R B : Point C}
    (hR : onCurve C R = true) (hB : onCurve C B = true) (h : TInv C X N Z L R) (hb : InvJ C x y d B) (hd : d ≠ 0)
    (hP : dneg (dneg (dneg (dneg R))) ≠ .infinity) (hx : afx (dneg (dneg (dneg (dneg R)))) ≠ afx B) :
    TInv C (tanWin X N Z L x y d).1 (tanWin X N Z L x y d).2.1 ((tanWin X N Z L x y d).2.2.1 * (tanWin X N Z L x y d).2.2.2.1)
      (tanWin X N Z L x y d).2.2.2.2 (Spec.Weierstrass.add (dneg (dneg (dneg (dneg R)))) B) := by
  have r1 := onCurve_dneg hC hR
  have r2 := onCurve_dneg hC r1
  have r3 := onCurve_dneg hC r2
  have r4 := onCurve_dneg hC r3
  simp only [tanWin]
  have t1 := tdbl_okA hC ha hR h
  generalize tanDblA X N L = s1 at t1 ⊢
  have t2 := tdbl_okB hC ha r1 t1
  generalize tanDblB s1.1 s1.2.1 s1.2.2 = s2 at t2 ⊢
  have t3 := tdbl_okA hC ha r2 t2
  generalize tanDblA s2.1 s2.2.1 s2.2.2 = s3 at t3 ⊢
  have t4 := tdbl_tjB hC ha r3 t3
  generalize tanDblB s3.1 s3.2.1 s3.2.2 = s4 at t4 ⊢
  exact addT_ok hC ha h2 r4 hB t4 hb hd hP hx

end VG.Proof.Weierstrass
