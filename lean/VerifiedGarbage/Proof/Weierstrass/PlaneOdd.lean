module

public import VerifiedGarbage.Proof.Weierstrass.Plane
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the field identities, curve-generic and not the target's, build in parallel with the plane's blocks (`P384Plane`)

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

open Spec.Weierstrass Window5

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

def OddPre.d0 (a : OddPre C) : Fe C := a.X1 - a.X4
def OddPre.d1 (a : OddPre C) : Fe C := a.X4 - a.X3
def OddPre.d2 (a : OddPre C) : Fe C := a.X1 - a.X12
def OddPre.d3 (a : OddPre C) : Fe C := a.X3 - a.X12
def OddPre.p0 (a : OddPre C) : Fe C := a.d0 * a.d1
def OddPre.p1 (a : OddPre C) : Fe C := a.d2 * a.d3
def OddPre.D (a : OddPre C) : Fe C := a.p0 * a.p1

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

end Alg

/-- Two points have different `x` (or one is at infinity). -/
def XNe (A B : Point C) : Prop := ∀ x y y', A = .affine x y → B = .affine x y' → False

theorem XNe.ne {A B : Point C} (h : XNe A B) {x y x' y'} (hA : A = .affine x y) (hB : B = .affine x' y') :
    x ≠ x' := fun e => h x y y' hA (e ▸ hB)

/-! ## Along the doublings of a point of prime order -/

/-- The coordinates of a point (zero at infinity). -/
def ptX : Point C → Fe C
  | .affine x _ => x
  | .infinity => 0

def ptY : Point C → Fe C
  | .affine _ y => y
  | .infinity => 0

/-- The chain of `2^a R`: `2^a R`, `2^(a+1) R`, `2^(a+2) R`. -/
def chainAt (R : Point C) (a : Nat) : Chain C :=
  ⟨ptX (mul (2 ^ a) R), ptY (mul (2 ^ a) R), ptX (mul (2 ^ a * 2) R), ptY (mul (2 ^ a * 2) R),
    ptX (mul (2 ^ a * 4) R), ptY (mul (2 ^ a * 4) R)⟩

/-- A point of prime order `n` that no small multiple of a power of two kills. -/
structure Gen (R : Point C) : Prop where
  on : onCurve C R = true
  ne : R ≠ .infinity
  ord : PrimeOrder C
  small : ∀ a k : Nat, 0 < k → k ≤ 24 → ¬ C.n ∣ 2 ^ a * k

theorem aff_of_ne {P : Point C} (h : P ≠ .infinity) : P = .affine (ptX P) (ptY P) := by
  cases P with
  | infinity => exact absurd rfl h
  | affine x y => rfl

theorem Gen.mul_ne {R : Point C} (hR : Gen R) (a k : Nat) (h0 : 0 < k) (hk : k ≤ 24) :
    mul (2 ^ a * k) R ≠ .infinity := fun h => hR.small a k h0 hk (hR.ord R hR.on hR.ne _ h)

theorem Gen.aff {R : Point C} (hR : Gen R) (a k : Nat) (h0 : 0 < k) (hk : k ≤ 24) :
    mul (2 ^ a * k) R = .affine (ptX (mul (2 ^ a * k) R)) (ptY (mul (2 ^ a * k) R)) :=
  aff_of_ne (hR.mul_ne a k h0 hk)

theorem Gen.dbl {R : Point C} (hC : Law C) (hR : Gen R) (a k : Nat) :
    Spec.Weierstrass.add (mul (2 ^ a * k) R) (mul (2 ^ a * k) R) = mul (2 ^ a * (2 * k)) R := by
  rw [hC.add_mul_mul hR.on]; congr 1; rw [Nat.two_mul, Nat.mul_add]

theorem two_y_ne_of {x y : Fe C} (h : Spec.Weierstrass.add (.affine x y) (.affine x y) ≠ .infinity) :
    2 * y ≠ 0 := by
  intro h2
  have e : y = -y := by grind
  exact h (by simp only [Spec.Weierstrass.add, eq_true e, and_self, ↓reduceIte])

theorem Gen.y2 {R : Point C} (hC : Law C) (hR : Gen R) (a k : Nat) (h0 : 0 < k) (hk : k ≤ 12) :
    2 * ptY (mul (2 ^ a * k) R) ≠ 0 := by
  apply two_y_ne_of (x := ptX (mul (2 ^ a * k) R))
  rw [← hR.aff a k h0 (by omega), hR.dbl hC]
  exact hR.mul_ne a (2 * k) (by omega) (by omega)

theorem y_sq {x y y' : Fe C} (hC : Law C) (h1 : onCurve C (.affine x y) = true)
    (h2 : onCurve C (.affine x y') = true) : y' = y ∨ y' = -y := by
  simp only [onCurve, decide_eq_true_eq] at h1 h2
  have key : (y' - y) * (y' + y) = 0 := by grind
  by_cases a : y' - y = 0
  · exact .inl (by grind)
  by_cases b : y' + y = 0
  · exact .inr (by grind)
  exact absurd key (hC.mul_ne_zero a b)

theorem ndvd_sub {n M u v : Nat} (h : ¬ n ∣ M * (v - u)) (huv : u ≤ v) :
    ¬ (n : Int) ∣ ((M * u : Nat) : Int) - ((M * v : Nat) : Int) := by
  intro hd
  apply h
  have e : ((M * u : Nat) : Int) - ((M * v : Nat) : Int) = -((M * (v - u) : Nat) : Int) := by
    have := Nat.mul_le_mul_left M huv
    rw [Nat.mul_sub]; omega
  rw [e, Int.dvd_neg] at hd
  exact Int.natCast_dvd_natCast.mp hd

theorem ndvd_add {n M u v : Nat} (h : ¬ n ∣ M * (u + v)) :
    ¬ (n : Int) ∣ ((M * v : Nat) : Int) - -((M * u : Nat) : Int) := by
  intro hd
  apply h
  have e : ((M * v : Nat) : Int) - -((M * u : Nat) : Int) = ((M * (u + v) : Nat) : Int) := by
    rw [Nat.mul_add]; omega
  rw [e] at hd
  exact Int.natCast_dvd_natCast.mp hd

/-- Small multiples of `2^a R` have different `x`. -/
theorem Gen.xne {R : Point C} (hC : Law C) (hR : Gen R) (a u v : Nat) (hu : 0 < u) (huv : u < v)
    (hs : u + v ≤ 24) : XNe (mul (2 ^ a * u) R) (mul (2 ^ a * v) R) := by
  intro x y y' hA hB
  have hA' := hC.onCurve_mul hR.on (2 ^ a * u)
  have hB' := hC.onCurve_mul hR.on (2 ^ a * v)
  rw [hA] at hA'; rw [hB] at hB'
  rcases y_sq hC hA' hB' with e | e
  · have h : zmul ((2 ^ a * u : Nat) : Int) R = zmul ((2 ^ a * v : Nat) : Int) R := by
      rw [zmul_natCast, zmul_natCast, hA, hB, e]
    exact ndvd_sub (hR.small a (v - u) (by omega) (by omega)) (Nat.le_of_lt huv) (zmul_dvd hC hR.ord hR.on hR.ne h)
  · have h : zmul ((2 ^ a * v : Nat) : Int) R = zmul (-((2 ^ a * u : Nat) : Int)) R := by
      rw [zmul_neg, zmul_natCast, zmul_natCast, hA, hB, e]; rfl
    exact ndvd_add (hR.small a (u + v) (by omega) hs) (zmul_dvd hC hR.ord hR.on hR.ne h)

theorem Gen.chainOk {R : Point C} (hC : Law C) (hR : Gen R) (a : Nat) : (chainAt R a).Ok := by
  have A1 := hR.aff a 1 (by decide) (by decide)
  have A2 := hR.aff a 2 (by decide) (by decide)
  have y1 := hR.y2 hC a 1 (by decide) (by decide)
  have y2 := hR.y2 hC a 2 (by decide) (by decide)
  have D1 := hR.dbl hC a 1
  have D2 := hR.dbl hC a 2
  rw [A1, dbl_affine y1, Nat.mul_one] at D1
  rw [A2, dbl_affine y2] at D2
  rw [Nat.mul_one] at A1 y1
  have e1 : mul (2 ^ a * (2 * 1)) R = mul (2 ^ a * 2) R := rfl
  have e2 : mul (2 ^ a * (2 * 2)) R = mul (2 ^ a * 4) R := rfl
  rw [e1] at D1; rw [e2] at D2
  refine ⟨y1, y2, ?_, ?_, ?_, ?_⟩
  · show ptX (mul (2 ^ a * 2) R) = _; rw [← D1]; rfl
  · show ptY (mul (2 ^ a * 2) R) = slope C (ptX (mul (2 ^ a) R)) (ptY (mul (2 ^ a) R)) *
      (ptX (mul (2 ^ a) R) - ptX (mul (2 ^ a * 2) R)) - ptY (mul (2 ^ a) R)
    rw [← D1]; rfl
  · show ptX (mul (2 ^ a * 4) R) = _; rw [← D2]; rfl
  · show ptY (mul (2 ^ a * 4) R) = slope C (ptX (mul (2 ^ a * 2) R)) (ptY (mul (2 ^ a * 2) R)) *
      (ptX (mul (2 ^ a * 2) R) - ptX (mul (2 ^ a * 4) R)) - ptY (mul (2 ^ a * 2) R)
    rw [← D2]; rfl

theorem chainAt_next {R : Point C} (hC : Law C) (hR : Gen R) (a : Nat) :
    (chainAt R a).next = chainAt R (a + 1) := by
  have A4 := hR.aff a 4 (by decide) (by decide)
  have y4 := hR.y2 hC a 4 (by decide) (by decide)
  have D4 := hR.dbl hC a 4
  rw [A4, dbl_affine y4] at D4
  have p1 : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
  have p2 : 2 ^ (a + 1) * 2 = 2 ^ a * 4 := by rw [p1, Nat.mul_assoc]
  have p4 : 2 ^ (a + 1) * 4 = 2 ^ a * (2 * 4) := by rw [p1, Nat.mul_assoc]
  unfold chainAt Chain.next
  rw [p2, p4, p1, ← D4]
  rfl

/-- `n` plane doublings from `S`. -/
def planeIter : Nat → Fe C × Fe C × Fe C × Fe C → Fe C × Fe C × Fe C × Fe C
  | 0, S => S
  | n + 1, S => let T := planeIter n S; planeDbl T.1 T.2.1 T.2.2.1 T.2.2.2

/-- A state of `2^a R` gives, after `n` doublings, a state of `2^(a+n) R`. -/
theorem Gen.iter {R : Point C} (hC : Law C) (hR : Gen R) {a : Nat} {S : Fe C × Fe C × Fe C × Fe C} {k : Fe C}
    (h : PlaneSt (chainAt R a) S.1 S.2.1 S.2.2.1 S.2.2.2 k) (n : Nat) :
    ∃ k', PlaneSt (chainAt R (a + n)) (planeIter n S).1 (planeIter n S).2.1 (planeIter n S).2.2.1
      (planeIter n S).2.2.2 k' := by
  induction n with
  | zero => exact ⟨k, h⟩
  | succ n ih =>
    obtain ⟨k', h'⟩ := ih
    have hx : (chainAt R (a + n)).x1 ≠ (chainAt R (a + n)).x2 :=
      (hR.xne hC (a + n) 2 4 (by decide) (by decide) (by decide)).ne (hR.aff _ 2 (by decide) (by decide))
        (hR.aff _ 4 (by decide) (by decide))
    have hy := hR.y2 hC (a + n) 4 (by decide) (by decide)
    have := h'.dbl hC (hR.chainOk hC _) hx hy
    rw [chainAt_next hC hR] at this
    exact ⟨_, this⟩

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem odd_kk (k e0 F0 e1 F1 eta : F) :
    k * (e0 * e1 * (eta * F0 * F1)) = k * e0 * F0 * e1 * F1 * eta := by grind

end Alg

end VG.Proof.Weierstrass
