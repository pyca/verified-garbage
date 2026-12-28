module

-- separate module: the columns' field identities (by `grind`) depend on no code, so a change to the code does not check them again

public import VerifiedGarbage.Proof.Weierstrass.Tree

/-!
# A column of the P-521 tree comb, over the field

A point over the scale `W ≠ 0` is `(X, Y) = (x W², y W³)` (`Scl3`). A chord (`sumF`) adds two affine points of distinct
abscissas from three numbers that bring them to a new scale `V`: `M`, the slope times `V`; `h`, half the sum of the
abscissas times `V²`; and `w`, half the sum of the ordinates times `V³`: `X = M² − 2 h` and `Y = M (h − X) − w`.

Between columns the result is kept as two points `U` and `V` over one scale `W`, whose sum it is, and `L = W (X_V − X_U)`
(`Two3`). The first column (`firstF`) leaves its entries' sums `U = T₀ + T₁` and `V = T₂ + T₃`. Another one (`colF`) adds
`R = U + V`, the entries' sums `A₀` and `A₁` over the same new scale, and then `U = R + A₀` and `V = R + A₁` over a
second one, so that the new result is `2 R + T₀ + ⋯ + T₃`: seven chords in place of four additions and a doubling.
`lastF` adds the two that are left. The tables hold halves of the affine coordinates. No number is ever inverted: each
scale is the last one times differences of abscissas.
-/

@[expose] public section

namespace VG.Proof.P521.TreeCol

open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve}

/-- `(X, Y)` over the scale `W`: the affine point `(X / W², Y / W³)`. -/
def Scl3 (C : Curve) (X Y W : Fe C) (Q : Point C) : Prop :=
  W ≠ 0 ∧ ∃ a b, Q = .affine a b ∧ X = a * (W * W) ∧ Y = b * (W * W * W)

/-- Two points over one scale, and that scale times the difference of their `X`. -/
def Two3 (C : Curve) (S : Fe C × Fe C × Fe C × Fe C × Fe C) (U V : Point C) : Prop :=
  ∃ W, Scl3 C S.1 S.2.1 W U ∧ Scl3 C S.2.2.1 S.2.2.2.1 W V ∧ S.2.2.2.2 = W * (S.2.2.1 - S.1)

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- A chord's result from `M`, `h` and `w`. -/
def sumF (M h w : F) : F × F := (M * M - 2 * h, M * (h - (M * M - 2 * h)) - w)

/-- The sums of the entries of combs 0 and 1 and of combs 2 and 3, over the scale `W₁`, from the slopes' factors. -/
def leavesF (ex ey : Nat → F) (l0 l1 W1 : F) : F × F × F × F :=
  let A := sumF ((ey 1 - ey 0) * l0) (W1 * W1 * (ex 0 + ex 1)) (W1 * (W1 * W1) * (ey 0 + ey 1))
  let B := sumF ((ey 3 - ey 2) * l1) (W1 * W1 * (ex 2 + ex 3)) (W1 * (W1 * W1) * (ey 2 + ey 3))
  (A.1, A.2, B.1, B.2)

/-- The first column. -/
def firstF (ex ey : Nat → F) : F × F × F × F × F :=
  let W1 := (ex 1 - ex 0) * (ex 3 - ex 2)
  let A := leavesF ex ey (ex 3 - ex 2) (ex 1 - ex 0) W1
  (A.1, A.2.1, A.2.2.1, A.2.2.2, W1 * (A.2.2.1 - A.1))

/-- The chord of two points over one scale: from `D`, the difference of their `X` times a factor `e`, and `k`, that of
their `Y` times `e`. -/
def chordF (Xp Yp Xq Yq k D : F) : F × F :=
  sumF (2 * k) (2 * (D * D) * (Xp + Xq)) (2 * (D * D) * (2 * D) * (Yp + Yq))

/-- Another column, from what the one before left. -/
def colF (ex ey : Nat → F) (S : F × F × F × F × F) : F × F × F × F × F :=
  let D := (ex 1 - ex 0) * (ex 3 - ex 2)
  let R := chordF S.1 S.2.1 S.2.2.1 S.2.2.2.1 ((S.2.2.2.1 - S.2.1) * D) ((S.2.2.1 - S.1) * D)
  let l0 := 2 * S.2.2.2.2 * (ex 3 - ex 2)
  let W1 := (ex 1 - ex 0) * l0
  let A := leavesF ex ey l0 (2 * S.2.2.2.2 * (ex 1 - ex 0)) W1
  let Dn := (A.1 - R.1) * (A.2.2.1 - R.1)
  let U := chordF R.1 R.2 A.1 A.2.1 ((A.2.1 - R.2) * (A.2.2.1 - R.1)) Dn
  let V := chordF R.1 R.2 A.2.2.1 A.2.2.2 ((A.2.2.2 - R.2) * (A.1 - R.1)) Dn
  (U.1, U.2, V.1, V.2, W1 * (2 * Dn) * (V.1 - U.1))

/-- The sum of the two points left, in projective coordinates. -/
def lastF (S : F × F × F × F × F) : F × F × F :=
  let d := S.2.2.1 - S.1
  let k := S.2.2.2.1 - S.2.1
  let a := S.1 * (d * d)
  let X := k * k - (a + S.2.2.1 * (d * d))
  (X * S.2.2.2.2, k * (a - X) - S.2.1 * (d * (d * d)), S.2.2.2.2 * (S.2.2.2.2 * S.2.2.2.2))

end

theorem cancel2 (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {a b : Fe C} (h : 2 * a = 2 * b) : a = b := by
  have e : 2 * (a - b) = 0 := by grind
  by_cases hab : a - b = 0
  · grind
  · exact absurd e (hC.mul_ne_zero h2 hab)

/-- The sum of two affine points of distinct abscissas by its slope. -/
theorem add_slope (hC : Law C) {xp yp xq yq : Fe C} (hx : xp ≠ xq) : ∃ l, l * (xq - xp) = yq - yp ∧
    Spec.Weierstrass.add (Point.affine xp yp) (Point.affine xq yq) = .affine (l * l - xp - xq) (l * (xp - (l * l - xp - xq)) - yp) := by
  have hd : xq - xp ≠ 0 := fun h0 => hx (by grind)
  refine ⟨(yq - yp) * Spec.Weierstrass.inv (xq - xp), ?_, ?_⟩
  · rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _), hC.inv_mul hd]; grind
  · simp only [Spec.Weierstrass.add, hx, false_and, ↓reduceIte, ne_eq, not_false_eq_true]

/-- A slope's multiple is `M`. -/
theorem slope_eq (hC : Law C) {xp yp xq yq V M l : Fe C} (hx : xp ≠ xq) (hM : M * (xq - xp) = (yq - yp) * V)
    (hl : l * (xq - xp) = yq - yp) : M = l * V := by
  have hd : xq - xp ≠ 0 := fun h0 => hx (by grind)
  have e : (M - l * V) * (xq - xp) = 0 := by grind
  by_cases h : M - l * V = 0
  · grind
  · exact absurd e (hC.mul_ne_zero h hd)

/-- A chord gives the sum of two affine points of distinct abscissas over the scale `V`. -/
theorem sumF_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {xp yp xq yq V M h w : Fe C} (hx : xp ≠ xq) (hV : V ≠ 0)
    (hM : M * (xq - xp) = (yq - yp) * V) (hh : 2 * h = V * V * (xp + xq)) (hw : 2 * w = V * V * V * (yp + yq)) :
    Scl3 C (sumF M h w).1 (sumF M h w).2 V (Spec.Weierstrass.add (.affine xp yp) (.affine xq yq)) := by
  obtain ⟨l, hl, hadd⟩ := add_slope hC (yp := yp) (yq := yq) hx
  have hMl := slope_eq hC hx hM hl
  rw [hadd]
  refine ⟨hV, _, _, rfl, ?_, ?_⟩
  · simp only [sumF]; rw [hMl, hh]; grind
  · simp only [sumF]
    refine cancel2 hC h2 ?_
    have e : 2 * (M * (h - (M * M - 2 * h)) - w) = 3 * M * (2 * h) - 2 * (M * M * M) - 2 * w := by grind
    rw [e, hh, hw, hMl]; grind

/-- Two points over one scale with distinct abscissas have `X` that differ. -/
theorem Scl3.sub_ne (hC : Law C) {X1 Y1 X2 Y2 W : Fe C} {P1 P2 : Point C} (h1 : Scl3 C X1 Y1 W P1)
    (h2 : Scl3 C X2 Y2 W P2) (hx : afx P1 ≠ afx P2) : X2 - X1 ≠ 0 := by
  obtain ⟨hW, a1, b1, rfl, hX1, -⟩ := h1
  obtain ⟨-, a2, b2, rfl, hX2, -⟩ := h2
  intro h0
  have e : (a2 - a1) * (W * W) = 0 := by rw [← h0, hX1, hX2]; grind
  by_cases ha : a2 - a1 = 0
  · exact hx (by simp only [afx]; grind)
  · exact hC.mul_ne_zero ha (hC.mul_ne_zero hW hW) e

/-- The chord of two points over the scale `W` gives their sum over `2 W D`. -/
theorem chordF_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {Xp Yp Xq Yq W e k D : Fe C} {P Q : Point C}
    (hP : Scl3 C Xp Yp W P) (hQ : Scl3 C Xq Yq W Q) (hx : afx P ≠ afx Q) (he : e ≠ 0)
    (hk : k = (Yq - Yp) * e) (hD : D = (Xq - Xp) * e) :
    Scl3 C (chordF Xp Yp Xq Yq k D).1 (chordF Xp Yp Xq Yq k D).2 (W * (2 * D)) (Spec.Weierstrass.add P Q) := by
  have hd := Scl3.sub_ne hC hP hQ hx
  obtain ⟨hW, xp, yp, rfl, hXp, hYp⟩ := hP
  obtain ⟨-, xq, yq, rfl, hXq, hYq⟩ := hQ
  have hx' : xp ≠ xq := fun h0 => hx (by simp only [afx]; exact h0)
  have hV0 : W * (2 * D) ≠ 0 := hC.mul_ne_zero hW (hC.mul_ne_zero h2 (hD ▸ hC.mul_ne_zero hd he))
  subst hXp hXq hYp hYq hk hD
  refine sumF_scl hC h2 hx' hV0 ?_ ?_ ?_ <;> grind

/-- The entries' sums over `W₁`, for entries stored halved. -/
theorem leaves_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {ex ey u v : Nat → Fe C} {l0 l1 W1 : Fe C} {T : Nat → Point C}
    (hT : ∀ i < 4, T i = .affine (u i) (v i)) (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i)
    (h01 : afx (T 0) ≠ afx (T 1)) (h23 : afx (T 2) ≠ afx (T 3)) (hW : W1 ≠ 0) (h0 : W1 = (ex 1 - ex 0) * l0) (h1 : W1 = (ex 3 - ex 2) * l1) :
    Scl3 C (leavesF ex ey l0 l1 W1).1 (leavesF ex ey l0 l1 W1).2.1 W1 (Spec.Weierstrass.add (T 0) (T 1)) ∧
    Scl3 C (leavesF ex ey l0 l1 W1).2.2.1 (leavesF ex ey l0 l1 W1).2.2.2 W1 (Spec.Weierstrass.add (T 2) (T 3)) := by
  rw [hT 0 (by decide), hT 1 (by decide)] at h01 ⊢
  rw [hT 2 (by decide), hT 3 (by decide)] at h23 ⊢
  have u0 := hu 0 (by decide); have u1 := hu 1 (by decide); have u2 := hu 2 (by decide); have u3 := hu 3 (by decide)
  have v0 := hv 0 (by decide); have v1 := hv 1 (by decide); have v2 := hv 2 (by decide); have v3 := hv 3 (by decide)
  refine ⟨sumF_scl hC h2 h01 hW ?_ ?_ ?_, sumF_scl hC h2 h23 hW ?_ ?_ ?_⟩
  · rw [← u0, ← u1, ← v0, ← v1]; clear u0 u1 u2 u3 v0 v1 v2 v3 hu hv hT; subst h0; grind
  · rw [← u0, ← u1]; grind
  · rw [← v0, ← v1]; grind
  · rw [← u2, ← u3, ← v2, ← v3]; clear u0 u1 u2 u3 v0 v1 v2 v3 hu hv hT h0; subst h1; grind
  · rw [← u2, ← u3]; grind
  · rw [← v2, ← v3]; grind

/-- Entries of distinct abscissas have halves that differ. -/
theorem half_ne {e e' u u' : Fe C} (h : 2 * e = u) (h' : 2 * e' = u') (hx : u ≠ u') : e' - e ≠ 0 :=
  fun h0 => hx (by rw [← h, ← h']; grind)

section
variable {ex ey u v : Nat → Fe C} {T : Nat → Point C}

theorem firstF_ok (hC : Law C) (h2 : (2 : Fe C) ≠ 0)
    (hT : ∀ i < 4, T i = .affine (u i) (v i)) (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i)
    (h01 : afx (T 0) ≠ afx (T 1)) (h23 : afx (T 2) ≠ afx (T 3)) :
    Two3 C (firstF ex ey) (Spec.Weierstrass.add (T 0) (T 1)) (Spec.Weierstrass.add (T 2) (T 3)) := by
  have d0 : ex 1 - ex 0 ≠ 0 := half_ne (hu 0 (by decide)) (hu 1 (by decide)) (by have := h01; rwa [hT 0 (by decide), hT 1 (by decide)] at this)
  have d1 : ex 3 - ex 2 ≠ 0 := half_ne (hu 2 (by decide)) (hu 3 (by decide)) (by have := h23; rwa [hT 2 (by decide), hT 3 (by decide)] at this)
  have L := leaves_scl hC h2 hT hu hv h01 h23 (hC.mul_ne_zero d0 d1) rfl (Lean.Grind.CommSemiring.mul_comm _ _)
  exact ⟨_, L.1, L.2, rfl⟩

theorem colF_ok (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {S : Fe C × Fe C × Fe C × Fe C × Fe C} {U V R A B : Point C}
    (hS : Two3 C S U V) (hR : Spec.Weierstrass.add U V = R) (hA : Spec.Weierstrass.add (T 0) (T 1) = A)
    (hB : Spec.Weierstrass.add (T 2) (T 3) = B)
    (hT : ∀ i < 4, T i = .affine (u i) (v i)) (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i)
    (h01 : afx (T 0) ≠ afx (T 1)) (h23 : afx (T 2) ≠ afx (T 3)) (hUV : afx U ≠ afx V) (hRA : afx R ≠ afx A) (hRB : afx R ≠ afx B) :
    Two3 C (colF ex ey S) (Spec.Weierstrass.add R A) (Spec.Weierstrass.add R B) := by
  have d0 : ex 1 - ex 0 ≠ 0 := half_ne (hu 0 (by decide)) (hu 1 (by decide)) (by have := h01; rwa [hT 0 (by decide), hT 1 (by decide)] at this)
  have d1 : ex 3 - ex 2 ≠ 0 := half_ne (hu 2 (by decide)) (hu 3 (by decide)) (by have := h23; rwa [hT 2 (by decide), hT 3 (by decide)] at this)
  obtain ⟨W, sU, sV, hL⟩ := hS
  have dd := Scl3.sub_ne hC sU sV hUV
  have sR := chordF_scl hC h2 sU sV hUV (hC.mul_ne_zero d0 d1) rfl rfl
  have eW : W * (2 * ((S.2.2.1 - S.1) * ((ex 1 - ex 0) * (ex 3 - ex 2)))) = (ex 1 - ex 0) * (2 * S.2.2.2.2 * (ex 3 - ex 2)) := by
    rw [hL]; grind
  rw [eW, hR] at sR
  have L := leaves_scl hC h2 hT hu hv h01 h23 (l0 := 2 * S.2.2.2.2 * (ex 3 - ex 2)) (l1 := 2 * S.2.2.2.2 * (ex 1 - ex 0)) sR.1 rfl (by grind)
  rw [hA, hB] at L
  have a0 := Scl3.sub_ne hC sR L.1 hRA
  have b0 := Scl3.sub_ne hC sR L.2 hRB
  exact ⟨_, chordF_scl hC h2 sR L.1 hRA b0 rfl rfl, chordF_scl hC h2 sR L.2 hRB a0 rfl (Lean.Grind.CommSemiring.mul_comm _ _), rfl⟩

end

/-- The projective coordinates of the sum of the two points left. -/
theorem lastF_ok (hC : Law C) {S : Fe C × Fe C × Fe C × Fe C × Fe C} {U V : Point C} (hS : Two3 C S U V) (hUV : afx U ≠ afx V) :
    Rep C (lastF S).1 (lastF S).2.1 (lastF S).2.2 (Spec.Weierstrass.add U V) := by
  obtain ⟨W, sU, sV, hL⟩ := hS
  have dd := Scl3.sub_ne hC sU sV hUV
  obtain ⟨hW, xp, yp, rfl, hXp, hYp⟩ := sU
  obtain ⟨-, xq, yq, rfl, hXq, hYq⟩ := sV
  have hx' : xp ≠ xq := fun h0 => hUV (by simp only [afx]; exact h0)
  obtain ⟨l, hl, hadd⟩ := add_slope hC (yp := yp) (yq := yq) hx'
  have L0 : S.2.2.2.2 ≠ 0 := hL ▸ hC.mul_ne_zero hW dd
  have hk : S.2.2.2.1 - S.2.1 = l * S.2.2.2.2 := by rw [hL, hXp, hXq, hYp, hYq]; grind
  have a1 : S.1 * ((S.2.2.1 - S.1) * (S.2.2.1 - S.1)) = xp * (S.2.2.2.2 * S.2.2.2.2) := by rw [hL]; grind
  have a2 : S.2.2.1 * ((S.2.2.1 - S.1) * (S.2.2.1 - S.1)) = xq * (S.2.2.2.2 * S.2.2.2.2) := by rw [hL]; grind
  have a3 : S.2.1 * ((S.2.2.1 - S.1) * ((S.2.2.1 - S.1) * (S.2.2.1 - S.1))) = yp * (S.2.2.2.2 * S.2.2.2.2 * S.2.2.2.2) := by rw [hL]; grind
  rw [hadd]
  refine ⟨hC.mul_ne_zero L0 (hC.mul_ne_zero L0 L0), ?_, ?_⟩
  · simp only [lastF]; rw [hk, a1, a2]; generalize S.2.2.2.2 = L; grind
  · simp only [lastF]; rw [hk, a1, a2, a3]; generalize S.2.2.2.2 = L; grind

end VG.Proof.P521.TreeCol
