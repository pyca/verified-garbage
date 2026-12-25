module

-- separate module: the columns' field identities (by `grind`) depend on no code, so a change to the code does not check them again

public import VerifiedGarbage.Proof.Weierstrass.Tree
public import VerifiedGarbage.Proof.P384.AArch64.TreeTerms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo

/-!
# A column of the AArch64 P-384 tree comb, over the field

A point over the scale `W ≠ 0` is `(X, Y) = (x W², y W³)` (`Scl3`). A chord (`pairF`) adds two affine points of
distinct abscissas from three numbers that bring them to a new scale `V`: `M`, the slope times `V`; `h`, minus half
the sum of the abscissas times `V²`; and `w`, half the sum of the ordinates times `V³`. It gives minus their sum at
`V` (`pair_scl`): `X = M² + 2 h` and `Y = M (X + h) + w`, a square plus a number, and a product plus a number.

A column (`colF`) sums four entries of the tables, stored as halves of their affine coordinates, by two chords to a
common scale `W₁` (`A₀ = −(T₀ + T₁)`, `A₁ = −(T₂ + T₃)`); in the first column a third chord gives `−(A₀ + A₁)`; in the
others, from `R` over `W` brought to `W₁`, two more give `U = −(R + A₀)` and `V = −(R + A₁)` over a scale `W₂`, and a
last one `−(U + V) = 2 R + T₀ + ⋯ + T₃` (`col_scl`). No number is ever inverted: each scale is the last one times
differences of abscissas.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.TreeCol

open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve}

/-- `(X, Y)` over the scale `W`: the affine point `(X / W², Y / W³)`. -/
def Scl3 (C : Curve) (X Y W : Fe C) (Q : Point C) : Prop :=
  W ≠ 0 ∧ ∃ a b, Q = .affine a b ∧ X = a * (W * W) ∧ Y = b * (W * W * W)

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- A chord's result from `M`, `h` and `w`. -/
def pairF (M h w : F) : F × F :=
  let X := M * M + 2 * h
  (X, M * (X + h) + w)

end

theorem two_ne' (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {x : Fe C} (hx : x ≠ 0) : x + x ≠ 0 := by
  rw [show x + x = 2 * x by grind]; exact hC.mul_ne_zero h2 hx

theorem cancel2 (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {a b : Fe C} (h : 2 * a = 2 * b) : a = b := by
  have e : 2 * (a - b) = 0 := by grind
  by_cases hab : a - b = 0
  · grind
  · exact absurd e (hC.mul_ne_zero h2 hab)

/-- A chord gives minus the sum of two affine points of distinct abscissas over the scale `V`. -/
theorem pair_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {xp yp xq yq V M h w : Fe C} (hx : xp ≠ xq) (hV : V ≠ 0)
    (hM : M * (xq - xp) = (yq - yp) * V) (hh : 2 * h = -(V * V * (xp + xq))) (hw : 2 * w = V * V * V * (yp + yq)) :
    Scl3 C (pairF M h w).1 (pairF M h w).2 V (negPt (Spec.Weierstrass.add (.affine xp yp) (.affine xq yq))) := by
  have hd : xq - xp ≠ 0 := fun h0 => hx (by grind)
  have hi := hC.inv_mul hd
  generalize hl : (yq - yp) * Spec.Weierstrass.inv (xq - xp) = l
  have hMl : M = l * V := by
    rw [← hl]
    calc M = M * ((xq - xp) * Spec.Weierstrass.inv (xq - xp)) := by rw [hi]; grind
      _ = (yq - yp) * Spec.Weierstrass.inv (xq - xp) * V := by rw [← Lean.Grind.Semiring.mul_assoc, hM]; grind
  have hadd : Spec.Weierstrass.add (Point.affine xp yp) (Point.affine xq yq) =
      .affine (l * l - xp - xq) (l * (xp - (l * l - xp - xq)) - yp) := by
    rw [← hl]; simp only [Spec.Weierstrass.add, hx, false_and, ↓reduceIte, ne_eq, not_false_eq_true]
  have hlx : l * (xq - xp) = yq - yp := by
    rw [← hl, Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Spec.Weierstrass.inv _), hi]; grind
  rw [hadd]
  refine ⟨hV, _, _, rfl, ?_, ?_⟩
  · simp only [pairF]; rw [hMl]
    refine cancel2 hC h2 ?_
    rw [show 2 * (l * V * (l * V) + 2 * h) = 2 * (l * V * (l * V)) + 2 * (2 * h) by grind, hh]; grind
  · simp only [pairF]; rw [hMl]
    refine cancel2 hC h2 ?_
    have e : 2 * (l * V * (l * V * (l * V) + 2 * h + h) + w) =
        2 * (l * V * (l * V * (l * V))) + 3 * (l * V) * (2 * h) + 2 * w := by grind
    rw [e, hh, hw]; grind

/-- `Scl3` at the scale `W D`. -/
theorem Scl3.lift (hC : Law C) {X Y W D : Fe C} {Q : Point C} (h : Scl3 C X Y W Q) (hD : D ≠ 0) :
    Scl3 C (X * (D * D)) (Y * (D * D * D)) (W * D) Q := by
  obtain ⟨hW, a, b, hQ, hX, hY⟩ := h
  exact ⟨hC.mul_ne_zero hW hD, a, b, hQ, by rw [hX]; grind, by rw [hY]; grind⟩

theorem Scl3.congrW {X Y W W' : Fe C} {Q : Point C} (h : Scl3 C X Y W Q) (e : W = W') : Scl3 C X Y W' Q := e ▸ h

/-- Two points over one scale with distinct abscissas have numbers `X` that differ. -/
theorem Scl3.sub_ne (hC : Law C) {X1 Y1 X2 Y2 W : Fe C} {P1 P2 : Point C} (h1 : Scl3 C X1 Y1 W P1)
    (h2 : Scl3 C X2 Y2 W P2) (hx : afx P1 ≠ afx P2) : X2 - X1 ≠ 0 := by
  obtain ⟨hW, a1, b1, rfl, hX1, -⟩ := h1
  obtain ⟨-, a2, b2, rfl, hX2, -⟩ := h2
  intro h0
  have hW2 := hC.mul_ne_zero hW hW
  have e : (a2 - a1) * (W * W) = 0 := by rw [← h0, hX1, hX2]; grind
  by_cases ha : a2 - a1 = 0
  · exact hx (by simp only [afx]; grind)
  · exact hC.mul_ne_zero ha hW2 e

/-- The chord of two points over the scale `W`, brought to `V = W (2 d e)`, with `d = Xq − Xp` and `e ≠ 0` (the
other chord's difference, or 1), from `M = (Yq − Yp) 2 e`, `h = −(d e)² · 2 (Xp + Xq)` and
`w = (d e)³ · 4 (Yp + Yq)`. -/
theorem pairW_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {Xp Yp Xq Yq W e M h w V : Fe C} {P Q : Point C}
    (hP : Scl3 C Xp Yp W P) (hQ : Scl3 C Xq Yq W Q) (hx : afx P ≠ afx Q) (he : e ≠ 0)
    (hM : M = (Yq - Yp) * (e + e)) (hh : h = -((Xq - Xp) * e * ((Xq - Xp) * e) * ((Xp + Xq) + (Xp + Xq))))
    (hw : w = (Xq - Xp) * e * ((Xq - Xp) * e) * ((Xq - Xp) * e) * ((Yp + Yq) + (Yp + Yq) + ((Yp + Yq) + (Yp + Yq))))
    (hV : V = W * ((Xq - Xp) * e + (Xq - Xp) * e)) :
    Scl3 C (pairF M h w).1 (pairF M h w).2 V (negPt (Spec.Weierstrass.add P Q)) := by
  have hd := Scl3.sub_ne hC hP hQ hx
  obtain ⟨hW, xp, yp, rfl, hXp, hYp⟩ := hP
  obtain ⟨-, xq, yq, rfl, hXq, hYq⟩ := hQ
  have hx' : xp ≠ xq := fun h0 => hx (by simp only [afx]; exact h0)
  have hV0 : V ≠ 0 := hV ▸ hC.mul_ne_zero hW (two_ne' hC h2 (hC.mul_ne_zero hd he))
  subst hXp hXq hYp hYq hM hh hw hV
  refine pair_scl hC h2 hx' hV0 ?_ ?_ ?_ <;> grind

/-- The chord of two entries, stored as halves `(ex, ey)` of their affine coordinates `(u, v)`, at the scale
`V = l (ex₁ − ex₀)`: `M = (ey₁ − ey₀) l`, `h = −V² (ex₀ + ex₁)`, `w = V³ (ey₀ + ey₁)`. -/
theorem pairLeaf_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {u0 v0 u1 v1 ex0 ey0 ex1 ey1 l V M h w : Fe C}
    (hu0 : 2 * ex0 = u0) (hv0 : 2 * ey0 = v0) (hu1 : 2 * ex1 = u1) (hv1 : 2 * ey1 = v1) (hx : u0 ≠ u1)
    (hV : V = l * (ex1 - ex0)) (hV0 : V ≠ 0) (hM : M = (ey1 - ey0) * l) (hh : h = -(V * V * (ex0 + ex1)))
    (hw : w = V * V * V * (ey0 + ey1)) :
    Scl3 C (pairF M h w).1 (pairF M h w).2 V (negPt (Spec.Weierstrass.add (.affine u0 v0) (.affine u1 v1))) := by
  refine pair_scl hC h2 hx hV0 ?_ ?_ ?_
  · subst hu0 hv0 hu1 hv1 hM hV; grind
  · subst hu0 hu1 hh; grind
  · subst hv0 hv1 hw; grind

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The two first chords of a column: `A₀` and `A₁` over the common scale `W₁` (the third result), from the halves of
the entries' coordinates and the scale `W` of the result so far (`first`: none). -/
def leavesF (first : Bool) (ex ey : Nat → F) (W : F) : (F × F) × (F × F) × F :=
  let d0 := ex 1 - ex 0
  let d1 := ex 3 - ex 2
  let e0 := ey 1 - ey 0
  let e1 := ey 3 - ey 2
  let l0 := if first then d1 else W * d1
  let l1 := if first then d0 else W * d0
  let W1 := if first then d0 * d1 else l0 * d0
  let Q2 := W1 * W1
  let Q3 := Q2 * W1
  (pairF (e0 * l0) (-(Q2 * (ex 0 + ex 1))) (Q3 * (ey 0 + ey 1)),
   pairF (e1 * l1) (-(Q2 * (ex 2 + ex 3))) (Q3 * (ey 2 + ey 3)), W1)

/-- The chord of `(Xp, Yp)` and `(Xq, Yq)` over one scale, from `M` and the scale's factor `D` (`pairW_scl`):
`h = −D² · 2 (Xp + Xq)` and `w = D³ · 4 (Yp + Yq)`. -/
def chordF (Xp Yp Xq Yq M D : F) : F × F :=
  let s := Xp + Xq
  let t := Yp + Yq
  pairF M (-(D * D * (s + s))) (D * D * D * (t + t + (t + t)))

/-- A column: the result after it and its scale, from the entries' halves and the result `(X, Y)` over `W` so far,
in the order of its steps. -/
def colF (first : Bool) (ex ey : Nat → F) (X Y W : F) : F × F × F :=
  let L := leavesF first ex ey W
  let A0 := L.1
  let A1 := L.2.1
  let W1 := L.2.2
  if first then
    let d := A1.1 - A0.1
    let e := A1.2 - A0.2
    let Q := chordF A0.1 A0.2 A1.1 A1.2 (e + e) d
    (Q.1, Q.2, W1 * (d + d))
  else
    let D := (ex 1 - ex 0) * (ex 3 - ex 2)
    let XR := X * (D * D)
    let YR := Y * (D * D * D)
    let dA := A0.1 - XR
    let dB := A1.1 - XR
    let Dn := dA * dB
    let U := chordF XR YR A0.1 A0.2 ((A0.2 - YR) * (dB + dB)) Dn
    let V := chordF XR YR A1.1 A1.2 ((A1.2 - YR) * (dA + dA)) Dn
    let W2 := W1 * (Dn + Dn)
    let d := V.1 - U.1
    let e := V.2 - U.2
    let Q := chordF U.1 U.2 V.1 V.2 (e + e) d
    (Q.1, Q.2, W2 * (d + d))

end

/-- The two first chords give `−(T₀ + T₁)` and `−(T₂ + T₃)` over `W₁`, for entries `(u_i, v_i)` stored halved. -/
theorem leaves_scl (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {first : Bool} {ex ey u v : Nat → Fe C} {W : Fe C}
    (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i) (hW : first = false → W ≠ 0)
    (h01 : u 0 ≠ u 1) (h23 : u 2 ≠ u 3) :
    (leavesF first ex ey W).2.2 ≠ 0 ∧
    Scl3 C (leavesF first ex ey W).1.1 (leavesF first ex ey W).1.2 (leavesF first ex ey W).2.2
      (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1)))) ∧
    Scl3 C (leavesF first ex ey W).2.1.1 (leavesF first ex ey W).2.1.2 (leavesF first ex ey W).2.2
      (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3)))) := by
  have hd0 : ex 1 - ex 0 ≠ 0 := fun h0 => h01 (by rw [← hu 0 (by decide), ← hu 1 (by decide)]; grind)
  have hd1 : ex 3 - ex 2 ≠ 0 := fun h0 => h23 (by rw [← hu 2 (by decide), ← hu 3 (by decide)]; grind)
  have hW1 : (leavesF first ex ey W).2.2 ≠ 0 := by
    cases first
    · exact hC.mul_ne_zero (hC.mul_ne_zero (hW rfl) hd1) hd0
    · exact hC.mul_ne_zero hd0 hd1
  refine ⟨hW1, ?_, ?_⟩
  · refine pairLeaf_scl hC h2 (hu 0 (by decide)) (hv 0 (by decide)) (hu 1 (by decide)) (hv 1 (by decide)) h01
      (l := if first then ex 3 - ex 2 else W * (ex 3 - ex 2)) ?_ hW1 rfl rfl rfl
    cases first <;> simp only [leavesF, Bool.false_eq_true, ↓reduceIte] <;> grind
  · refine pairLeaf_scl hC h2 (hu 2 (by decide)) (hv 2 (by decide)) (hu 3 (by decide)) (hv 3 (by decide)) h23
      (l := if first then ex 1 - ex 0 else W * (ex 1 - ex 0)) ?_ hW1 rfl rfl rfl
    cases first <;> simp only [leavesF, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem chordF_scl' (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {Xp Yp Xq Yq W e M D V : Fe C} {P Q : Point C}
    (hP : Scl3 C Xp Yp W P) (hQ : Scl3 C Xq Yq W Q) (hx : afx P ≠ afx Q) (he : e ≠ 0)
    (hM : M = (Yq - Yp) * (e + e)) (hD : D = (Xq - Xp) * e) (hV : V = W * (D + D)) :
    Scl3 C (chordF Xp Yp Xq Yq M D).1 (chordF Xp Yp Xq Yq M D).2 V (negPt (Spec.Weierstrass.add P Q)) ∧ V ≠ 0 := by
  have hd := Scl3.sub_ne hC hP hQ hx
  refine ⟨pairW_scl hC h2 hP hQ hx he hM (by rw [hD]) (by rw [hD]) (by rw [hV, hD]), ?_⟩
  rw [hV, hD]; exact hC.mul_ne_zero hP.1 (two_ne' hC h2 (hC.mul_ne_zero hd he))

theorem mulC (a b : Fe C) : a * b = b * a := by grind

/-- A chord at factor `1`: `M = 2 (Yq − Yp)`, `D = Xq − Xp`. -/
theorem chordF_scl1 (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {Xp Yp Xq Yq W : Fe C} {P Q : Point C}
    (hP : Scl3 C Xp Yp W P) (hQ : Scl3 C Xq Yq W Q) (hx : afx P ≠ afx Q) :
    Scl3 C (chordF Xp Yp Xq Yq ((Yq - Yp) + (Yq - Yp)) (Xq - Xp)).1
      (chordF Xp Yp Xq Yq ((Yq - Yp) + (Yq - Yp)) (Xq - Xp)).2 (W * ((Xq - Xp) + (Xq - Xp)))
      (negPt (Spec.Weierstrass.add P Q)) :=
  (chordF_scl' hC h2 hP hQ hx hC.one_ne_zero (by grind) (by grind) rfl).1

/-- The first column: `−(A₀ + A₁) = T₀ + ⋯ + T₃` over its scale. -/
theorem colF_first (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {ex ey u v : Nat → Fe C} {X Y W : Fe C}
    (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i) (h01 : u 0 ≠ u 1) (h23 : u 2 ≠ u 3)
    (hA : afx (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1)))) ≠
      afx (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3))))) :
    Scl3 C (colF true ex ey X Y W).1 (colF true ex ey X Y W).2.1 (colF true ex ey X Y W).2.2
      (negPt (Spec.Weierstrass.add (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1))))
        (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3)))))) := by
  obtain ⟨-, hA0, hA1⟩ := leaves_scl hC h2 (first := true) (W := W) hu hv (fun h => nomatch h) h01 h23
  simp only [colF, ↓reduceIte]
  exact chordF_scl1 hC h2 hA0 hA1 hA

/-- Another column: from `R` over `W`, `−(U + V) = 2 R − (A₀ + A₁)` over its scale, with `U = −(R + A₀)` and
`V = −(R + A₁)`. -/
theorem colF_next (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {ex ey u v : Nat → Fe C} {X Y W : Fe C} {R : Point C}
    (hu : ∀ i < 4, 2 * ex i = u i) (hv : ∀ i < 4, 2 * ey i = v i) (hR : Scl3 C X Y W R) (h01 : u 0 ≠ u 1)
    (h23 : u 2 ≠ u 3)
    (hRA : afx R ≠ afx (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1)))))
    (hRB : afx R ≠ afx (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3)))))
    (hUV : afx (negPt (Spec.Weierstrass.add R (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1)))))) ≠
      afx (negPt (Spec.Weierstrass.add R (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3))))))) :
    Scl3 C (colF false ex ey X Y W).1 (colF false ex ey X Y W).2.1 (colF false ex ey X Y W).2.2
      (negPt (Spec.Weierstrass.add
        (negPt (Spec.Weierstrass.add R (negPt (Spec.Weierstrass.add (.affine (u 0) (v 0)) (.affine (u 1) (v 1))))))
        (negPt (Spec.Weierstrass.add R (negPt (Spec.Weierstrass.add (.affine (u 2) (v 2)) (.affine (u 3) (v 3)))))))) := by
  obtain ⟨hW1, hA0, hA1⟩ := leaves_scl hC h2 (first := false) (W := W) hu hv (fun _ => hR.1) h01 h23
  have hd0 : ex 1 - ex 0 ≠ 0 := fun h0 => h01 (by rw [← hu 0 (by decide), ← hu 1 (by decide)]; grind)
  have hd1 : ex 3 - ex 2 ≠ 0 := fun h0 => h23 (by rw [← hu 2 (by decide), ← hu 3 (by decide)]; grind)
  have hR1 := hR.lift hC (hC.mul_ne_zero hd0 hd1)
  have eW1 : (leavesF false ex ey W).2.2 = W * ((ex 1 - ex 0) * (ex 3 - ex 2)) := by
    simp only [leavesF, Bool.false_eq_true, ↓reduceIte]; grind
  rw [← eW1] at hR1
  have hdA := Scl3.sub_ne hC hR1 hA0 hRA
  have hdB := Scl3.sub_ne hC hR1 hA1 hRB
  obtain ⟨hU, -⟩ := chordF_scl' hC h2 hR1 hA0 hRA hdB rfl rfl rfl
  obtain ⟨hV, -⟩ := chordF_scl' hC h2 hR1 hA1 hRB hdA rfl (mulC _ _) rfl
  simp only [colF, Bool.false_eq_true, ↓reduceIte]
  exact chordF_scl1 hC h2 hU hV hUV

/-! ## The columns one after the other -/

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The result and its scale after column 11 and the `i` columns after it, from the halves of the entries'
coordinates of each column. -/
def combF (exs eys : Nat → Nat → F) : Nat → F × F × F
  | 0 => colF true (exs 11) (eys 11) 0 0 0
  | i + 1 => colF false (exs (10 - i)) (eys (10 - i)) (combF exs eys i).1 (combF exs eys i).2.1 (combF exs eys i).2.2

end

theorem afx_aff (a b : Fe C) : afx (Point.affine a b) = a := rfl

section Comb
open VG.Proof.Weierstrass.Terms VG.Proof.P384.AArch64.TreeTerms

variable {P : Point C} (h : Half C P) (h2 : (2 : Fe C) ≠ 0) (B : Nat) {exs eys : Nat → Nat → Fe C}
  (hE : ∀ r < 12, ∀ c < 4, Point.affine (2 * exs r c) (2 * eys r c) = zmul (wsum B (leaf c r (colSgn r))) P)
include h h2 hE

omit h2 in
/-- Two entries of column `r` have distinct abscissas. -/
theorem ent_ne {r : Nat} (hr : r < 12) {c c' : Nat} (hc : c < 4) (hc' : c' < 4)
    (hp : pairOkN C.n (leaf c r (colSgn r)) (leaf c' r (colSgn r)) = true) : 2 * exs r c ≠ 2 * exs r c' := by
  have := h.pairWN hp B
  have e1 := hE r hr c hc
  have e2 := hE r hr c' hc'
  rw [← e1, ← e2, afx_aff, afx_aff] at this
  exact this

omit h2 in
theorem A0_pt {r : Nat} (hr : r < 12) :
    negPt (Spec.Weierstrass.add (.affine (2 * exs r 0) (2 * eys r 0)) (.affine (2 * exs r 1) (2 * eys r 1))) =
      zmul (wsum B (A0 r)) P :=
  h.naddW B (hE r hr 0 (by decide)) (hE r hr 1 (by decide))

omit h2 in
theorem A1_pt {r : Nat} (hr : r < 12) :
    negPt (Spec.Weierstrass.add (.affine (2 * exs r 2) (2 * eys r 2)) (.affine (2 * exs r 3) (2 * eys r 3))) =
      zmul (wsum B (A1 r)) P :=
  h.naddW B (hE r hr 2 (by decide)) (hE r hr 3 (by decide))

/-- After column 11 and the `i` after it, the result is the multiple of the terms `res (11 − i)`, unless the last
column's result is a multiple of `n`. -/
theorem comb_scl (hchk : combOk C.n = true) (hlast : ¬ (C.n : Int) ∣ wsum B (res 0)) :
    ∀ i, i ≤ 11 → Scl3 C (combF exs eys i).1 (combF exs eys i).2.1 (combF exs eys i).2.2 (zmul (wsum B (res (11 - i))) P)
  | 0, _ => by
    simp only [combOk, Bool.and_eq_true, firstOk] at hchk
    obtain ⟨⟨⟨p01, p23⟩, pA⟩, -⟩ := hchk
    have hs : colSgn 11 = 1 := rfl
    rw [← hs] at p01 p23
    have hf := colF_first h.law h2 (ex := exs 11) (ey := eys 11) (X := 0) (Y := 0) (W := 0) (fun _ _ => rfl)
      (fun _ _ => rfl) (ent_ne h B hE (by decide) (by decide) (by decide) p01)
      (ent_ne h B hE (by decide) (by decide) (by decide) p23)
      (by rw [A0_pt h B hE (by decide), A1_pt h B hE (by decide)]; exact h.pairWN pA B)
    rw [A0_pt h B hE (by decide), A1_pt h B hE (by decide), h.naddW B rfl rfl,
      show wsum B (Terms.nadd (A0 11) (A1 11)) = wsum B (res 11) from wsum_first B] at hf
    exact hf
  | i + 1, hi => by
    have ih := comb_scl hchk hlast i (by omega_using [hi])
    have hr : 10 - i < 11 := by omega_using [hi]
    have e1 : 11 - i = 10 - i + 1 := by omega_using [hi]
    have e2 : 11 - (i + 1) = 10 - i := by omega_using [hi]
    rw [e1] at ih
    rw [e2]
    have hc := hchk
    simp only [combOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    have hcol := hc.2 (10 - i) hr
    simp only [colOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcol
    obtain ⟨⟨⟨⟨⟨⟨⟨p01, p23⟩, pRA⟩, pRB⟩, wU⟩, wV⟩, wD⟩, wS⟩ := hcol
    have hs : colSgn (10 - i) = -1 := by
      simp only [colSgn, show 10 - i ≠ 11 by omega_using [hi], ↓reduceIte]
    rw [← hs] at p01 p23
    have hR12 : 10 - i < 12 := by omega_using [hi]
    -- the chords' points
    have eU := h.naddW B (X := zmul (wsum B (res (10 - i + 1))) P) (Y := zmul (wsum B (A0 (10 - i))) P) rfl rfl
    have eV := h.naddW B (X := zmul (wsum B (res (10 - i + 1))) P) (Y := zmul (wsum B (A1 (10 - i))) P) rfl rfl
    have hUV : afx (zmul (wsum B (Terms.nadd (res (10 - i + 1)) (A0 (10 - i)))) P) ≠
        afx (zmul (wsum B (Terms.nadd (res (10 - i + 1)) (A1 (10 - i)))) P) := by
      refine h.afx_ne (wchkN_ok h.odd wU B) (wchkN_ok h.odd wV B) ?_ ?_
      · have := wchkN_ok h.odd wD B
        rw [wsum_append, wsum_neg] at this
        simp only [Terms.nadd, wsum_neg, wsum_append]
        intro hd; apply this
        have e : wsum B (A1 (10 - i)) + -wsum B (A0 (10 - i)) =
            (-(wsum B (res (10 - i + 1)) + wsum B (A0 (10 - i)))) -
              (-(wsum B (res (10 - i + 1)) + wsum B (A1 (10 - i)))) := by omega_using []
        rw [e]; exact hd
      · rcases wS with h0 | hS
        · rw [h0]
          have hst := wsum_step B (r := 0) (by decide)
          intro hd; apply hlast
          rw [← hst, Terms.nadd, wsum_neg, wsum_append]
          exact (Int.dvd_neg).mpr hd
        · have := wchkN_ok h.odd hS B; rwa [wsum_append] at this
    have hf := colF_next h.law h2 (ex := exs (10 - i)) (ey := eys (10 - i)) (fun _ _ => rfl) (fun _ _ => rfl) ih
      (ent_ne h B hE hR12 (by decide) (by decide) p01) (ent_ne h B hE hR12 (by decide) (by decide) p23)
      (by rw [A0_pt h B hE hR12]; exact h.pairWN pRA B) (by rw [A1_pt h B hE hR12]; exact h.pairWN pRB B)
      (by rw [A0_pt h B hE hR12, A1_pt h B hE hR12, eU, eV]; exact hUV)
    rw [A0_pt h B hE hR12, A1_pt h B hE hR12, eU, eV, h.naddW B rfl rfl, wsum_step B hr] at hf
    exact hf

/-- The comb's result, for entries that are the signed digits of `B = k + (2^384 − 1 − n) / 2` times `P = G / 2`:
`[k]G` over the last scale, for `0 < k < n`. -/
theorem comb_mul (hordP : mul C.n P = .infinity) (hN : C.n ≤ 2 ^ 384) (hchk : combOk C.n = true) {k : Nat}
    (hk0 : 0 < k) (hk : k < C.n) (hB : B = k + (2 ^ 384 - 1 - C.n) / 2) :
    Scl3 C (combF exs eys 11).1 (combF exs eys 11).2.1 (combF exs eys 11).2.2 (mul k (G C)) := by
  have hv : wsum B (res 0) = 2 * (k : Int) - C.n := by
    rw [wsum_res B (r := 0) (by decide)]
    exact hHi_zero_eq (nc := 4) (t := 8) (s := 12) hk hN h.odd (by decide) hB
  have hfin : zmul (2 * (k : Int) - C.n) P = mul k (G C) := by
    have hf0 := hamb_final (N := 384) h.law h.onP h.dbl hordP hk hN (by decide) h.odd
    have e := hHi_zero (k + (2 ^ 384 - 1 - C.n) / 2) 8 12 4
    rw [hHi_zero_eq (nc := 4) (t := 8) (s := 12) hk hN h.odd (by decide) rfl, show 4 * 8 * 12 = 384 from rfl] at e
    rwa [← e] at hf0
  have hlast : ¬ (C.n : Int) ∣ wsum B (res 0) := by
    rw [hv]; exact not_dvd_of_odd (by omega_using [h.odd]) (by omega_using [hk0]) (by omega_using [hk])
  have := comb_scl h h2 B hE hchk hlast 11 (by decide)
  rwa [show 11 - 11 = 0 from rfl, hv, hfin] at this

end Comb

end VG.Proof.P384.AArch64.TreeCol
