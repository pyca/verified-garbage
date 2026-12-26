module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Defs
public import VerifiedGarbage.Proof.Weierstrass.Plane
public import VerifiedGarbage.Proof.Weierstrass.Tree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The six-base comb's column step, as ring identities

A column of the comb (`P384C6.bodySteps`) turns its state into the state of `2 R + T`: with `R = (x_R, y_R)` and the
table entry `T = (x_t, y_t)` at the table's scale `s` (`x_t s²`, `2 y_t s³`), the state holds `X = X1 + 4 dk =
x_R s² t²`, `2 w - m t³ = 2 y_R s³ t³` and `U = x_t s² t²` for some `t`, and after the step the same with
`t' = t E` for `2 R + T`, computed by two chords: `Q = R + T` (slope `l1`), then `Q + R` (slope `l2`).

The points are written with their slopes: `2 y_R = (l1 + l2) (x_R - x_Q)` and `2 y_t = 2 y_R + 2 l1 (x_t - x_R)`
(what the chords' slopes say), so that every identity is one of polynomials, which `ring` proves. `E` is
`4 s⁶ t⁶ (x_R - x_t)² (x_Q - x_R)`: nonzero exactly when neither chord is vertical.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.Step5r4

variable {F : Type*} [CommRing F]

/-- The step's products, as the column computes them (`2 w` written `W`), from the state `(dk, m, z)`, `(W, e, X1,
U)` and the entry `(x, n)`, next `x'`. -/
structure Prods (dk m z W e X1 U x n x' : F) (I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U' : F) : Prop where
  p16 : I = (U - X1 - 4 * dk) * (U - X1 - 4 * dk)
  p17 : N1 = n * e
  p18 : G = m * e
  p20 : rr = (N1 - W + G) * (N1 - W + G)
  p21 : Sv = I * (U + 2 * X1 + 8 * dk)
  p22 : d = (U - X1 - 4 * dk) * (W - G)
  p24 : u = (N1 - W + G) * (rr - 4 * Sv)
  p25 : EE = (rr - 4 * Sv) * (rr - 4 * Sv)
  p26 : f = d * I
  p28 : dk' = d * (u + 4 * f)
  p29 : Nn = (W - G) * (u + 8 * f)
  p30 : EEE = EE * (rr - 4 * Sv)
  p31 : z2 = z * EE
  p32 : w2 = (u + 4 * f) * (2 * Nn + EE)
  p33 : e2 = e * EEE
  p34 : X1' = x * z2
  p35 : U' = x' * z2

/-- `x_Q`, `2 y_R`, `2 y_t`, `x_3` and `2 y_3` from the slopes. -/
def xQ (xR xt l1 : F) : F := l1 * l1 - xR - xt
def Y (xR xt l1 l2 : F) : F := (l1 + l2) * (xR - xQ xR xt l1)
def Yt (xR xt l1 l2 : F) : F := Y xR xt l1 l2 + 2 * l1 * (xt - xR)
def x3 (xR xt l1 l2 : F) : F := l2 * l2 - xR - xQ xR xt l1
def Y3 (xR xt l1 l2 : F) : F := 2 * l2 * (xR - x3 xR xt l1 l2) - Y xR xt l1 l2

theorem step {xR xt xt' l1 l2 s t : F} {dk m z W e X1 U x n x' : F}
    {I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U' : F}
    (hp : Prods dk m z W e X1 U x n x' I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U')
    (hz : z = t ^ 2) (he : e = t ^ 3) (hX : X1 + 4 * dk = xR * s ^ 2 * t ^ 2)
    (hW : W - m * e = Y xR xt l1 l2 * s ^ 3 * t ^ 3) (hU : U = xt * s ^ 2 * z) (hx : x = xt * s ^ 2)
    (hn : n = Yt xR xt l1 l2 * s ^ 3) (hx' : x' = xt' * s ^ 2) :
    rr - 4 * Sv = 4 * s ^ 6 * t ^ 6 * (xR - xt) ^ 2 * (xQ xR xt l1 - xR) ∧
    z2 = (t * (rr - 4 * Sv)) ^ 2 ∧ e2 = (t * (rr - 4 * Sv)) ^ 3 ∧
    X1' + 4 * dk' = x3 xR xt l1 l2 * s ^ 2 * (t * (rr - 4 * Sv)) ^ 2 ∧
    w2 * 2 - n * e2 = Y3 xR xt l1 l2 * s ^ 3 * (t * (rr - 4 * Sv)) ^ 3 ∧
    U' = xt' * s ^ 2 * z2 := by
  obtain ⟨p16, p17, p18, p20, p21, p22, p24, p25, p26, p28, p29, p30, p31, p32, p33, p34, p35⟩ := hp
  subst hz he hU hx hn hx'
  unfold Yt Y xQ at *
  have hX1 : X1 = xR * s ^ 2 * t ^ 2 - 4 * dk := by rw [← hX]; ring
  have hW' : W = (l1 + l2) * (xR - (l1 * l1 - xR - xt)) * s ^ 3 * t ^ 3 + m * t ^ 3 := by rw [← hW]; ring
  subst hX1 hW'
  have hh : xt * s ^ 2 * t ^ 2 - (xR * s ^ 2 * t ^ 2 - 4 * dk) - 4 * dk = -(s ^ 2 * t ^ 2 * (xR - xt)) := by ring
  have hWG : (l1 + l2) * (xR - (l1 * l1 - xR - xt)) * s ^ 3 * t ^ 3 + m * t ^ 3 - G =
      -(s ^ 3 * t ^ 3 * (l1 + l2) * (l1 * l1 - 2 * xR - xt)) := by rw [p18]; ring
  have hr : N1 - ((l1 + l2) * (xR - (l1 * l1 - xR - xt)) * s ^ 3 * t ^ 3 + m * t ^ 3) + G =
      -(2 * l1 * s ^ 3 * t ^ 3 * (xR - xt)) := by rw [p17, p18]; ring
  have hI : I = s ^ 4 * t ^ 4 * (xR - xt) ^ 2 := by rw [p16, hh]; ring
  have hE : rr - 4 * Sv = 4 * s ^ 6 * t ^ 6 * (xR - xt) ^ 2 * (l1 * l1 - 2 * xR - xt) := by
    rw [p20, p21, hr, hI]; ring
  have hd : d = s ^ 5 * t ^ 5 * (l1 + l2) * (xR - xt) * (l1 * l1 - 2 * xR - xt) := by rw [p22, hh, hWG]; ring
  have hf : f = s ^ 9 * t ^ 9 * (l1 + l2) * (xR - xt) ^ 3 * (l1 * l1 - 2 * xR - xt) := by rw [p26, hd, hI]; ring
  have hu : u = -(8 * l1 * s ^ 9 * t ^ 9 * (xR - xt) ^ 3 * (l1 * l1 - 2 * xR - xt)) := by rw [p24, hr, hE]; ring
  have hk : u + 4 * f = -(4 * s ^ 9 * t ^ 9 * (l1 - l2) * (xR - xt) ^ 3 * (l1 * l1 - 2 * xR - xt)) := by
    rw [hu, hf]; ring
  have hkf : u + 8 * f = 8 * l2 * s ^ 9 * t ^ 9 * (xR - xt) ^ 3 * (l1 * l1 - 2 * xR - xt) := by rw [hu, hf]; ring
  have hNn : Nn = -(8 * l2 * s ^ 12 * t ^ 12 * (l1 + l2) * (xR - xt) ^ 3 * (l1 * l1 - 2 * xR - xt) ^ 2) := by
    rw [p29, hWG, hkf]; ring
  have hEE : EE = (4 * s ^ 6 * t ^ 6 * (xR - xt) ^ 2 * (l1 * l1 - 2 * xR - xt)) ^ 2 := by rw [p25, hE]; ring
  refine ⟨by rw [hE]; ring, by rw [p31, hEE, hE]; ring, by rw [p33, p30, hEE, hE]; ring, ?_, ?_, by rw [p35]⟩
  · rw [p34, p28, p31, hEE, hd, hk, hE]; unfold x3 xQ; ring
  · rw [p32, p33, p30, hEE, hNn, hk, hE]; unfold Y3 x3 Y xQ; ring

/-! ## The step on the curve -/

section Curve

open Spec.Weierstrass Fin.CommRing

variable {C : Curve}

/-- The column's step on the curve: from `R` and the entry `T` of distinct `x`, with `Q = R + T` of another `x` than
`R`, the state of `(R + T) + R` at the scale `t E`. -/
theorem col_step (hC : Law C) {xR yR xt yt xt' s t : Fe C} {dk m z W e X1 U x n x' : Fe C}
    {I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U' : Fe C} (hxt : xR ≠ xt)
    (hp : Prods dk m z W e X1 U x n x' I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U')
    (hz : z = t ^ 2) (he : e = t ^ 3) (hX : X1 + 4 * dk = xR * s ^ 2 * t ^ 2)
    (hW : W - m * e = 2 * yR * s ^ 3 * t ^ 3) (hU : U = xt * s ^ 2 * z) (hx : x = xt * s ^ 2)
    (hn : n = 2 * yt * s ^ 3) (hx' : x' = xt' * s ^ 2) :
    ∃ xQ yQ, add (.affine xR yR) (.affine xt yt) = .affine xQ yQ ∧ (xQ ≠ xR →
      ∃ x3 y3, add (.affine xQ yQ) (.affine xR yR) = .affine x3 y3 ∧
        rr - 4 * Sv = 4 * s ^ 6 * t ^ 6 * (xR - xt) ^ 2 * (xQ - xR) ∧
        z2 = (t * (rr - 4 * Sv)) ^ 2 ∧ e2 = (t * (rr - 4 * Sv)) ^ 3 ∧
        X1' + 4 * dk' = x3 * s ^ 2 * (t * (rr - 4 * Sv)) ^ 2 ∧
        w2 * 2 - n * e2 = 2 * y3 * s ^ 3 * (t * (rr - 4 * Sv)) ^ 3 ∧ U' = xt' * s ^ 2 * z2) := by
  obtain ⟨l1, hl1, hadd1⟩ := chord_affine hC hxt
  refine ⟨_, _, hadd1, fun hQ => ?_⟩
  obtain ⟨l2, hl2, hadd2⟩ := chord_affine hC hQ
  refine ⟨_, _, hadd2, ?_⟩
  have hY : 2 * yR = Y xR xt l1 l2 := by unfold Y xQ; linear_combination (-1 : Fe C) * hl2
  have hYt : 2 * yt = Yt xR xt l1 l2 := by unfold Yt; linear_combination hY - 2 * hl1
  rw [hY] at hW
  rw [hYt] at hn
  obtain ⟨hE, hz2, he2, hX', hW', hU'⟩ := step hp hz he hX hW hU hx hn hx'
  refine ⟨by rw [hE]; unfold xQ; ring, hz2, he2, ?_, ?_, hU'⟩
  · rw [hX']; unfold x3 xQ; ring
  · rw [hW']; unfold Y3 x3 Y xQ; unfold Y xQ at hY; linear_combination (s ^ 3 * (t * (rr - 4 * Sv)) ^ 3) * (2 * hl2 + hY)

/-- The step's scale factor is not zero, away from the exceptions. -/
theorem col_E_ne (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {s t xR xt xQ : Fe C} (hs : s ≠ 0) (ht : t ≠ 0) (hxt : xR ≠ xt)
    (hQ : xQ ≠ xR) : 4 * s ^ 6 * t ^ 6 * (xR - xt) ^ 2 * (xQ - xR) ≠ 0 := by
  have p2 : ∀ {a : Fe C}, a ≠ 0 → a ^ 2 ≠ 0 := fun h => by rw [pow_two]; exact hC.mul_ne_zero h h
  have p3 : ∀ {a : Fe C}, a ≠ 0 → a ^ 6 ≠ 0 := fun h => by
    rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, pow_succ, pow_two]
    exact hC.mul_ne_zero (hC.mul_ne_zero (p2 h) (p2 h)) (p2 h)
  have h4 : (4 : Fe C) ≠ 0 := by rw [show (4 : Fe C) = 2 * 2 by norm_num]; exact hC.mul_ne_zero h2 h2
  exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero h4 (p3 hs)) (p3 ht))
    (p2 (sub_ne hxt))) (sub_ne hQ)

/-- The chain's state holds the affine point `R` at the scale `t` (and the table's `s`): `X1 + 4 dk = x s² t²`,
`W - m e = 2 y s³ t³`, `z = t²`, `e = t³`. -/
def ColSt (s t dk m W e X1 z : Fe C) (R : Point C) : Prop :=
  t ≠ 0 ∧ z = t ^ 2 ∧ e = t ^ 3 ∧
    ∃ xR yR, R = .affine xR yR ∧ X1 + 4 * dk = xR * s ^ 2 * t ^ 2 ∧ W - m * e = 2 * yR * s ^ 3 * t ^ 3

/-- A table entry `(x, n)` is the affine point `T` at the table's scale `s`: `x = x_T s²`, `n = 2 y_T s³`. -/
def TEnt (s x n : Fe C) (T : Point C) : Prop := ∃ xt yt, T = .affine xt yt ∧ x = xt * s ^ 2 ∧ n = 2 * yt * s ^ 3

/-- The column on points: from `R` and the entry `T` (and the next entry's `x'`), away from the exceptions, the
state of `(R + T) + R`, with `U' = x' z'`. -/
theorem col_pt (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {s t dk m W e X1 z U x n x' n' : Fe C} {R T T' : Point C}
    {I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U' : Fe C} (hs : s ≠ 0)
    (hR : ColSt s t dk m W e X1 z R) (hT : TEnt s x n T) (hT' : TEnt s x' n' T') (hU : U = x * z)
    (hRT : afx R ≠ afx T) (hQ : afx (add R T) ≠ afx R)
    (hp : Prods dk m z W e X1 U x n x' I N1 G rr Sv d u EE f dk' Nn EEE z2 w2 e2 X1' U') :
    ColSt s (t * (rr - 4 * Sv)) dk' n (2 * w2) e2 X1' z2 (add (add R T) R) ∧ U' = x' * z2 := by
  obtain ⟨ht, hz, he, xR, yR, rfl, hX, hW⟩ := hR
  obtain ⟨xt, yt, rfl, hx, hn⟩ := hT
  obtain ⟨xt', yt', rfl, hx', -⟩ := hT'
  have hxt : xR ≠ xt := hRT
  obtain ⟨xQ, yQ, hadd1, H⟩ := col_step hC (yR := yR) (yt := yt) (xt' := xt') hxt hp hz he hX hW
    (by rw [hU, hx]) hx hn hx'
  rw [hadd1] at hQ ⊢
  obtain ⟨x3, y3, hadd2, hE, hz2, he2, hX', hW', hU'⟩ := H hQ
  refine ⟨⟨?_, hz2, he2, x3, y3, hadd2, hX', by rw [← hW']; ring⟩, by rw [hU', hx']⟩
  rw [hE] at *
  exact hC.mul_ne_zero ht (col_E_ne hC h2 hs ht hxt hQ)

end Curve

end VG.Proof.Weierstrass.Step5r4
