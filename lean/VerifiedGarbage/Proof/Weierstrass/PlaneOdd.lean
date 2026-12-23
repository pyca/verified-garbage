module

public import VerifiedGarbage.Proof.Weierstrass.Plane
public import VerifiedGarbage.Proof.Weierstrass.Hamburg

/-!
# Odd multiples off the slope plane

From the plane states of `Q` and `4Q` and `e` of `2Q`'s state, one lane of the odd table: `Q, 3Q, 5Q, …, 15Q` at one
scale `z = D K₄ O` (`odd_lane`), where `O` is any nonzero factor. A caller that runs four lanes at once takes for
`O` the product of the other lanes' `D K₄`, so that the scale is the same in every lane (crypto-notes' `odd384`):
`Q, 3Q` and `4Q, 12Q` by `thirdsF` at the scale `K = k₀ e₀ e₁ η₂ = k₂ η₀`, then the six chords
`5Q = 4Q + Q`, `7Q = 4Q + 3Q`, `9Q = 12Q - 3Q`, `11Q = 12Q - Q`, `13Q = 12Q + Q`, `15Q = 12Q + 3Q`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- What one lane computes before the lanes are joined: `(X₁, Y₁, X₃, Y₃, X₄, Y₄, X₁₂, Y₁₂, vv, D, p₀, p₁, d₀…d₃,
K₄)`, as a structure. -/
structure OddPre (C : Curve) where
  X1 : Fe C
  Y1 : Fe C
  X3 : Fe C
  Y3 : Fe C
  X4 : Fe C
  Y4 : Fe C
  X12 : Fe C
  Y12 : Fe C
  vv : Fe C
  K4 : Fe C

/-- The lane's values from the states `(s₀, t₀, H₀)` of `Q`, `e₁` of `2Q` and `(s₂, η₂, t₂, H₂)` of `4Q` (`η₀` of
`Q`'s). -/
def oddPre (s0 t0 H0 eta0 e1 s2 eta2 t2 H2 : Fe C) : OddPre C :=
  let r := (H0 - s0 - t0) * e1 * eta2
  let A := thirdsF s0 t0 H0 r
  let B := thirdsF s2 t2 H2 eta0
  let l4 := thirdsL s2 t2 H2 eta0
  let ee := eta2 * eta0
  ⟨A.1, A.2.1, A.2.2.1, A.2.2.2, B.1, B.2.1, B.2.2.1, B.2.2.2, 4 * s2 * (6 * ee * (ee * ee)),
    B.1 * B.1 - 2 * (l4 * B.2.1)⟩

def OddPre.d0 (a : OddPre C) : Fe C := a.X1 - a.X4
def OddPre.d1 (a : OddPre C) : Fe C := a.X4 - a.X3
def OddPre.d2 (a : OddPre C) : Fe C := a.X1 - a.X12
def OddPre.d3 (a : OddPre C) : Fe C := a.X3 - a.X12
def OddPre.p0 (a : OddPre C) : Fe C := a.d0 * a.d1
def OddPre.p1 (a : OddPre C) : Fe C := a.d2 * a.d3
def OddPre.D (a : OddPre C) : Fe C := a.p0 * a.p1
/-- What the lane gives to the others: `D K₄`. -/
def OddPre.DK (a : OddPre C) : Fe C := a.D * a.K4

/-- A chord's sum at the scale of `A`: `X = s² - X_B - X_A`, `Y = (X - X_A) s - Y_A`. -/
def chordS (s XB XA YA : Fe C) : Fe C × Fe C :=
  (s * s - XB - XA, (s * s - XB - XA - XA) * s - YA)

/-- The lane's eight entries, `(2i + 1)Q` at the scale `D K₄ O`. -/
def OddPre.table (a : OddPre C) (O : Fe C) : List (Fe C × Fe C) :=
  let vo := a.vv * O
  let F := vo * a.D
  let q0 := 3 * vo * a.p1
  let q1 := 3 * vo * a.p0
  let f2 := 3 * F * F
  let f3 := 3 * F * f2
  let x0 := a.X1 * f2
  let y0 := a.Y1 * f3
  let x1 := a.X3 * f2
  let y1 := a.Y3 * f3
  let xf4 := a.X4 * f2
  let xf12 := a.X12 * f2
  [(x0, y0), (x1, y1),
   chordS ((a.Y4 - a.Y1) * (q0 * a.d1)) xf4 x0 y0,
   chordS ((a.Y3 - a.Y4) * (q0 * a.d0)) xf4 x1 y1,
   chordS ((a.Y12 + a.Y3) * (q1 * a.d2)) xf12 x1 (-y1),
   chordS ((a.Y12 + a.Y1) * (q1 * a.d3)) xf12 x0 (-y0),
   chordS ((a.Y12 - a.Y1) * (q1 * a.d3)) xf12 x0 y0,
   chordS ((a.Y12 - a.Y3) * (q1 * a.d2)) xf12 x1 y1]

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem odd_sx {X x K vv O D K4 Fv z : F} (hX : X = x * (12 * (K * K))) (hv : vv = 24 * (K * K * K))
    (hK4 : K4 = 144 * (K * K * K * K)) (hF : Fv = vv * O * D) (hz : z = D * K4 * O) :
    X * (3 * Fv * Fv) = x * (z * z) := by
  subst hX hv hK4 hF hz; grind

theorem odd_sy {Y y K vv O D K4 Fv z : F} (hY : Y = y * (24 * (K * K * K))) (hv : vv = 24 * (K * K * K))
    (hK4 : K4 = 144 * (K * K * K * K)) (hF : Fv = vv * O * D) (hz : z = D * K4 * O) :
    Y * (3 * Fv * (3 * Fv * Fv)) = y * (z * z * z) := by
  subst hY hv hK4 hF hz; grind

theorem odd_sl {Xa Xb Ya Yb xa xb ya yb K vv O D K4 z p po sv : F} (hXa : Xa = xa * (12 * (K * K)))
    (hXb : Xb = xb * (12 * (K * K))) (hYa : Ya = ya * (24 * (K * K * K))) (hYb : Yb = yb * (24 * (K * K * K)))
    (hv : vv = 24 * (K * K * K)) (hK4 : K4 = 144 * (K * K * K * K)) (hD : D = p * po) (hz : z = D * K4 * O)
    (hs : sv * (Xa - Xb) = (Yb - Ya) * (3 * (vv * O) * po) * p) :
    sv * (xb - xa) * (12 * (K * K)) = -(z * (yb - ya)) * (12 * (K * K)) := by
  have e : sv * (xb - xa) * (12 * (K * K)) = -(sv * (Xa - Xb)) := by rw [hXa, hXb]; grind
  rw [e, hs, hYa, hYb, hv, hz, hD, hK4]; grind

theorem odd_k4 {X4 Y4 l4 x y l K a : F} (ha : a = -3) (hl : l * (2 * y) = 3 * x * x + a)
    (hX : X4 = x * (12 * (K * K))) (hY : Y4 = y * (24 * (K * K * K))) (hL : l4 = 2 * K * l) :
    X4 * X4 - 2 * (l4 * Y4) = 144 * (K * K * K * K) := by
  have e : X4 * X4 - 2 * (l4 * Y4) = 48 * (K * K * K * K) * (3 * x * x - l * (2 * y)) := by
    rw [hX, hY, hL]; grind
  rw [e, hl, ha]; grind

theorem odd_vv {s2 k2 sig eta2 eta0 K : F} (hs : s2 = k2 * sig) (heta : k2 * k2 = eta2 * eta2 * eta2 * sig)
    (hK : K = k2 * eta0) :
    4 * s2 * (6 * (eta2 * eta0) * (eta2 * eta0 * (eta2 * eta0))) = 24 * (K * K * K) := by
  have e : 4 * s2 * (6 * (eta2 * eta0) * (eta2 * eta0 * (eta2 * eta0))) =
      24 * k2 * eta0 * eta0 * eta0 * (eta2 * eta2 * eta2 * sig) := by rw [hs]; grind
  rw [e, ← heta, hK]; grind

theorem odd_h5 {sv X1 X4 Y1 Y4 q0 d0 d1 : F} (hsv : sv = (Y4 - Y1) * (q0 * d1)) (hd0 : d0 = X1 - X4) :
    sv * (X1 - X4) = (Y4 - Y1) * q0 * (d0 * d1) := by subst hsv hd0; grind

theorem odd_h7 {sv X3 X4 Y3 Y4 q0 d0 d1 : F} (hsv : sv = (Y3 - Y4) * (q0 * d0)) (hd1 : d1 = X4 - X3) :
    sv * (X3 - X4) = (Y4 - Y3) * q0 * (d0 * d1) := by subst hsv hd1; grind

theorem odd_hA {sv Xa X12 Ya Y12 q1 d d' : F} (hsv : sv = (Y12 - Ya) * (q1 * d')) (hd : d = Xa - X12) :
    sv * (Xa - X12) = (Y12 - Ya) * q1 * (d * d') := by subst hsv hd; grind

theorem odd_hB {sv Xa X12 Ya Y12 q1 d d' : F} (hsv : sv = (Y12 + Ya) * (q1 * d')) (hd : d = Xa - X12) :
    sv * (Xa - X12) = (Y12 - -Ya) * q1 * (d * d') := by subst hsv hd; grind

theorem odd_hA' {sv Xa X12 Ya Y12 q1 d d' : F} (hsv : sv = (Y12 - Ya) * (q1 * d)) (hd : d' = Xa - X12) :
    sv * (Xa - X12) = (Y12 - Ya) * q1 * (d * d') := by subst hsv hd; grind

theorem odd_hB' {sv Xa X12 Ya Y12 q1 d d' : F} (hsv : sv = (Y12 + Ya) * (q1 * d)) (hd : d' = Xa - X12) :
    sv * (Xa - X12) = (Y12 - -Ya) * q1 * (d * d') := by subst hsv hd; grind

theorem odd_neg {Y y c : F} (h : Y = y * c) : -Y = -y * c := by rw [h]; grind

theorem odd_D {p0 p1 : F} : p0 * p1 = p1 * p0 := Lean.Grind.CommRing.mul_comm _ _

end Alg

/-- A chord at the scale `z` (`Sc.chordE` with its inputs named). -/
theorem Sc.chordN (hC : Law C) {xa ya xb yb z sv XA YA XB : Fe C} (hz : z ≠ 0) (hx : xa ≠ xb)
    (hs : sv * (xb - xa) = -(z * (yb - ya))) (hXA : XA = xa * (z * z)) (hYA : YA = ya * (z * z * z))
    (hXB : XB = xb * (z * z)) :
    Sc z (chordS sv XB XA YA).1 (chordS sv XB XA YA).2
      (Spec.Weierstrass.add (.affine xa ya) (.affine xb yb)) := by
  subst hXA hYA hXB; exact Sc.chordE hC hz hx hs

/-- Two points have different `x` (or one is at infinity). -/
def XNe (A B : Point C) : Prop := ∀ x y y', A = .affine x y → B = .affine x y' → False

theorem XNe.ne {A B : Point C} (h : XNe A B) {x y x' y'} (hA : A = .affine x y) (hB : B = .affine x' y') :
    x ≠ x' := fun e => h x y y' hA (e ▸ hB)

theorem mul_neg_add (hC : Law C) {P : Point C} (hP : onCurve C P = true) {a b : Nat} (h : a ≤ b) :
    Spec.Weierstrass.add (negPt (mul a P)) (mul b P) = mul (b - a) P := by
  have e1 : negPt (mul a P) = zmul (-(a : Int)) P := by rw [zmul_neg, zmul_natCast]
  rw [e1, ← zmul_natCast b, hC.add_zmul hP, ← zmul_natCast (b - a)]
  congr 1; omega

theorem negPt_affine (x y : Fe C) : negPt (Point.affine x y) = .affine x (-y) := rfl

theorem odd_dne (hC : Law C) {d X Y xa xb c : Fe C} (hd : d = X - Y) (hX : X = xa * c) (hY : Y = xb * c)
    (hc : c ≠ 0) (hx : xa ≠ xb) : d ≠ 0 := by
  have e : d = (xa - xb) * c := by rw [hd, hX, hY]; grind
  rw [e]; exact hC.mul_ne_zero (sub_ne hx) hc

theorem odd_cancel (hC : Law C) {a b c : Fe C} (hc : c ≠ 0) (h : a * c = b * c) : a = b := cancel_right hC hc h

/-- One lane of the odd table: entry `i` is `(2i + 1)Q` at the scale `D K₄ O`. -/
theorem odd_lane (hC : Law C) (ha : AM3 C) {c : Chain C} (hc : c.Ok) (hy2 : 2 * c.y2 ≠ 0)
    (hy3 : 2 * c.next.y2 ≠ 0) (hQ : onCurve C (.affine c.x0 c.y0) = true)
    {s0 eta0 t0 H0 k0 e1 s2 eta2 t2 H2 k2 O : Fe C}
    (h0 : PlaneSt c s0 eta0 t0 H0 k0) (h2 : PlaneSt c.next.next s2 eta2 t2 H2 k2)
    (hK : k0 * ((H0 - s0 - t0) * e1 * eta2) = k2 * eta0) (h12 : (12 : Fe C) ≠ 0) (hO : O ≠ 0)
    (n14 : XNe (mul 1 (.affine c.x0 c.y0)) (mul 4 (.affine c.x0 c.y0)))
    (n34 : XNe (mul 3 (.affine c.x0 c.y0)) (mul 4 (.affine c.x0 c.y0)))
    (n1c : XNe (mul 1 (.affine c.x0 c.y0)) (mul 12 (.affine c.x0 c.y0)))
    (n3c : XNe (mul 3 (.affine c.x0 c.y0)) (mul 12 (.affine c.x0 c.y0))) (i : Nat) (hi : i < 8) :
    Sc ((oddPre s0 t0 H0 eta0 e1 s2 eta2 t2 H2).DK * O)
      (((oddPre s0 t0 H0 eta0 e1 s2 eta2 t2 H2).table O).getD i (0, 0)).1
      (((oddPre s0 t0 H0 eta0 e1 s2 eta2 t2 H2).table O).getD i (0, 0)).2
      (mul (2 * i + 1) (.affine c.x0 c.y0)) := by
  generalize hQd : (Point.affine c.x0 c.y0 : Point C) = Q at hQ n14 n34 n1c n3c
  generalize ha' : oddPre s0 t0 H0 eta0 e1 s2 eta2 t2 H2 = a
  have hc2 : c.next.next.Ok := (hc.next hy2).next hy3
  -- the points
  have P1 : mul 1 Q = .affine c.x0 c.y0 := by rw [mul_one_pt, hQd]
  have P2 : mul 2 Q = .affine c.x1 c.y1 := by
    rw [← hC.add_mul_mul hQ 1 1, P1, dbl_affine hc.y0, ← hc.x1, ← hc.y1e]
  have P4 : mul 4 Q = .affine c.x2 c.y2 := by
    rw [← hC.add_mul_mul hQ 2 2, P2, dbl_affine hc.y1, ← hc.x2, ← hc.y2e]
  have P8 : mul 8 Q = .affine c.next.x2 c.next.y2 := by
    rw [← hC.add_mul_mul hQ 4 4, P4, dbl_affine hy2]; rfl
  obtain ⟨X1e, Y1e, m3, hm3, X3e, Y3e⟩ := h0.thirds hC hc ((H0 - s0 - t0) * e1 * eta2)
  obtain ⟨X4e, Y4e, m12, hm12, X12e, Y12e⟩ := h2.thirds hC hc2 eta0
  have L4 := h2.lval hC hc2 eta0
  generalize hx3 : m3 * m3 - c.x0 - c.x1 = x3 at hm3 X3e Y3e
  generalize hy3' : m3 * (c.x0 - x3) - c.y0 = y3 at hm3 Y3e
  generalize hx12 : m12 * m12 - c.next.next.x0 - c.next.next.x1 = x12 at hm12 X12e Y12e
  generalize hy12 : m12 * (c.next.next.x0 - x12) - c.next.next.y0 = y12 at hm12 Y12e
  have P3 : mul 3 Q = .affine x3 y3 := by rw [← hC.add_mul_mul hQ 1 2, P1, P2, hm3]
  have P12 : mul 12 Q = .affine x12 y12 := by rw [← hC.add_mul_mul hQ 4 8, P4, P8]; exact hm12
  -- the scale
  generalize hKd : k0 * ((H0 - s0 - t0) * e1 * eta2) = K at X1e Y1e X3e Y3e hK
  rw [← hK] at X4e Y4e X12e Y12e L4
  have A4 := slope_mul hC (x := c.x2) hy2
  have hX1 : a.X1 = c.x0 * (12 * (K * K)) := by rw [← ha']; exact X1e
  have hY1 : a.Y1 = c.y0 * (24 * (K * K * K)) := by rw [← ha']; exact Y1e
  have hX3 : a.X3 = x3 * (12 * (K * K)) := by rw [← ha']; exact X3e
  have hY3 : a.Y3 = y3 * (24 * (K * K * K)) := by rw [← ha']; exact Y3e
  have hX4 : a.X4 = c.x2 * (12 * (K * K)) := by rw [← ha']; exact X4e
  have hY4 : a.Y4 = c.y2 * (24 * (K * K * K)) := by rw [← ha']; exact Y4e
  have hX12 : a.X12 = x12 * (12 * (K * K)) := by rw [← ha']; exact X12e
  have hY12 : a.Y12 = y12 * (24 * (K * K * K)) := by rw [← ha']; exact Y12e
  have hv : a.vv = 24 * (K * K * K) := by rw [← ha']; exact odd_vv h2.hs h2.heta hK
  have hK4 : a.K4 = 144 * (K * K * K * K) := by
    rw [← ha']; exact odd_k4 ha A4 X4e Y4e L4
  -- nonzero
  have heta0 : eta0 ≠ 0 := fun h => hC.mul_ne_zero h0.hk h0.hk (by rw [h0.heta, h]; grind)
  have hKn : K ≠ 0 := by rw [hK]; exact hC.mul_ne_zero h2.hk heta0
  have hKK : 12 * (K * K) ≠ 0 := hC.mul_ne_zero h12 (sq_ne hC hKn)
  have x14 := n14.ne P1 P4
  have x34 := n34.ne P3 P4
  have x1c := n1c.ne P1 P12
  have x3c := n3c.ne P3 P12
  have hd0 : a.d0 ≠ 0 := odd_dne hC rfl hX1 hX4 hKK x14
  have hd1 : a.d1 ≠ 0 := odd_dne hC rfl hX4 hX3 hKK (Ne.symm x34)
  have hd2 : a.d2 ≠ 0 := odd_dne hC rfl hX1 hX12 hKK x1c
  have hd3 : a.d3 ≠ 0 := odd_dne hC rfl hX3 hX12 hKK x3c
  have hDn : a.D ≠ 0 := hC.mul_ne_zero (hC.mul_ne_zero hd0 hd1) (hC.mul_ne_zero hd2 hd3)
  have h144 : (144 : Fe C) * (K * K * K * K) ≠ 0 := by
    have e : (144 : Fe C) * (K * K * K * K) = (12 * (K * K)) * (12 * (K * K)) := by grind
    rw [e]; exact sq_ne hC hKK
  have hz : a.DK * O ≠ 0 := by
    show a.D * a.K4 * O ≠ 0; rw [hK4]; exact hC.mul_ne_zero (hC.mul_ne_zero hDn h144) hO
  -- the scaled coordinates
  have sx := fun {X x : Fe C} (h : X = x * (12 * (K * K))) =>
    odd_sx (O := O) (D := a.D) (Fv := a.vv * O * a.D) (z := a.DK * O) h hv hK4 rfl rfl
  have sy := fun {Y y : Fe C} (h : Y = y * (24 * (K * K * K))) =>
    odd_sy (O := O) (D := a.D) (Fv := a.vv * O * a.D) (z := a.DK * O) h hv hK4 rfl rfl
  have sl := fun {Xa Xb Ya Yb xa xb ya yb p po sv : Fe C} (hXa : Xa = xa * (12 * (K * K)))
      (hXb : Xb = xb * (12 * (K * K))) (hYa : Ya = ya * (24 * (K * K * K)))
      (hYb : Yb = yb * (24 * (K * K * K))) (hD : a.D = p * po)
      (hs : sv * (Xa - Xb) = (Yb - Ya) * (3 * (a.vv * O) * po) * p) =>
    odd_cancel hC hKK (odd_sl (z := a.DK * O) hXa hXb hYa hYb hv hK4 hD rfl hs)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  · exact ⟨hz, c.x0, c.y0, P1, sx hX1, sy hY1⟩
  · exact ⟨hz, x3, y3, P3, sx hX3, sy hY3⟩
  · have h := Sc.chordN hC hz x14 (sl hX1 hX4 hY1 hY4 rfl (odd_h5 rfl rfl)) (sx hX1) (sy hY1) (sx hX4)
    rw [← P1, ← P4, hC.add_mul_mul hQ] at h; exact h
  · have h := Sc.chordN hC hz x34 (sl hX3 hX4 hY3 hY4 rfl (odd_h7 rfl rfl)) (sx hX3) (sy hY3) (sx hX4)
    rw [← P3, ← P4, hC.add_mul_mul hQ] at h; exact h
  · have h := Sc.chordN hC hz x3c (sl hX3 hX12 (odd_neg hY3) hY12 odd_D (odd_hB' rfl rfl)) (sx hX3)
      (odd_neg (sy hY3)) (sx hX12)
    rw [← negPt_affine, ← P3, ← P12, mul_neg_add hC hQ (by decide)] at h; exact h
  · have h := Sc.chordN hC hz x1c (sl hX1 hX12 (odd_neg hY1) hY12 odd_D (odd_hB rfl rfl)) (sx hX1)
      (odd_neg (sy hY1)) (sx hX12)
    rw [← negPt_affine, ← P1, ← P12, mul_neg_add hC hQ (by decide)] at h; exact h
  · have h := Sc.chordN hC hz x1c (sl hX1 hX12 hY1 hY12 odd_D (odd_hA rfl rfl)) (sx hX1) (sy hY1) (sx hX12)
    rw [← P1, ← P12, hC.add_mul_mul hQ] at h; exact h
  · have h := Sc.chordN hC hz x3c (sl hX3 hX12 hY3 hY12 odd_D (odd_hA' rfl rfl)) (sx hX3) (sy hY3) (sx hX12)
    rw [← P3, ← P12, hC.add_mul_mul hQ] at h; exact h

end VG.Proof.Weierstrass
