module

public import VerifiedGarbage.Proof.Weierstrass.JacAdd
import Batteries.Tactic.Init

/-!
# The slope plane

A run of doublings in four vector lanes keeps a point `Q` as a state `(s, η, t, H)` of the slope plane
(crypto-notes, chapter 2): with `Q = (x₀, y₀)`, `2Q = (x₁, y₁)`, `4Q = (x₂, y₂)` and the tangent slopes
`λ₀`, `λ₁` at `Q` and `2Q`, `σ = λ₀ + λ₁`, and for some scale `k ≠ 0`,

* `s = k σ`, `t s = k² (x₀ - x₁)`, `(H - s - t) s = k² (x₁ - x₂)`, and `k² = η³ σ`.

`PlaneSt` states it of the coordinates of `Q`, `2Q` and `4Q` (`Chain`), and `PlaneSt.dbl` shows that the
doubling `planeDbl` (two rounds of four products) gives the state of `2Q`, at the scale `k e F`. The
algebra needs no curve equation: only the tangent's slope at each point (`slope`, from the specification's
doubling, `dbl_affine`) and its *tangent identity* `(λ₀ + λ₁) 2y₁ = (x₀ - x₁)²` (`tangent_id`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- The inverse by Fermat is an inverse. -/
theorem mul_inv_self (hC : Law C) {w : Fe C} (h : w ≠ 0) : w * inv w = 1 := by
  have h1 := hC.x_eq (X := 1 * w) (Y := 1 * w) (Z := w) (x := 1) (y := 1) ⟨h, rfl, rfl⟩
  unfold inv
  grind

/-- The tangent's slope at `(x, y)`. -/
def slope (C : Curve) (x y : Fe C) : Fe C := (3 * x * x + Fin.ofNat C.p C.a) * inv (2 * y)

theorem slope_mul (hC : Law C) {x y : Fe C} (hy : 2 * y ≠ 0) :
    slope C x y * (2 * y) = 3 * x * x + Fin.ofNat C.p C.a := by
  have := mul_inv_self hC hy
  unfold slope; grind

/-- The specification's doubling of an affine point with `2y ≠ 0`, by its tangent. -/
theorem dbl_affine {x y : Fe C} (hy : 2 * y ≠ 0) :
    Spec.Weierstrass.add (.affine x y) (.affine x y) =
      .affine (slope C x y * slope C x y - 2 * x)
        (slope C x y * (x - (slope C x y * slope C x y - 2 * x)) - y) := by
  have h1 : ¬(y = -y) := fun h => hy (by grind)
  simp only [Spec.Weierstrass.add, h1, true_and, ite_false, ne_eq, not_true_eq_false, slope]

/-- The coordinates of `Q`, `2Q` and `4Q`, and their slopes. -/
structure Chain (C : Curve) where
  x0 : Fe C
  y0 : Fe C
  x1 : Fe C
  y1 : Fe C
  x2 : Fe C
  y2 : Fe C

/-- The coordinates are those of successive doubles (`2y ≠ 0` at the first two). -/
structure Chain.Ok (c : Chain C) : Prop where
  y0 : 2 * c.y0 ≠ 0
  y1 : 2 * c.y1 ≠ 0
  x1 : c.x1 = slope C c.x0 c.y0 * slope C c.x0 c.y0 - 2 * c.x0
  y1e : c.y1 = slope C c.x0 c.y0 * (c.x0 - c.x1) - c.y0
  x2 : c.x2 = slope C c.x1 c.y1 * slope C c.x1 c.y1 - 2 * c.x1
  y2e : c.y2 = slope C c.x1 c.y1 * (c.x1 - c.x2) - c.y1

/-- The sum of the slopes at `Q` and `2Q`. -/
def Chain.sig (c : Chain C) : Fe C := slope C c.x0 c.y0 + slope C c.x1 c.y1

/-- The tangent identity of a doubling: `(λ + λ') 2y' = (x - x')²`. -/
theorem tangent_id {l l' x y x' y' a : Fe C} (h : l * (2 * y) = 3 * x * x + a) (h' : l' * (2 * y') = 3 * x' * x' + a)
    (hx : x' = l * l - 2 * x) (hy : y' = l * (x - x') - y) : (l + l') * (2 * y') = (x - x') * (x - x') := by
  grind

/-- `(s, η, t, H)` is the plane state of the chain at the scale `k`. -/
structure PlaneSt (c : Chain C) (s eta t H k : Fe C) : Prop where
  hk : k ≠ 0
  hx : c.x0 ≠ c.x1
  hs : s = k * c.sig
  ht : t * s = k * k * (c.x0 - c.x1)
  he : (H - s - t) * s = k * k * (c.x1 - c.x2)
  heta : k * k = eta * eta * eta * c.sig

/-- A doubling in the slope plane: two rounds of four products. -/
def planeDbl (s eta t H : Fe C) : Fe C × Fe C × Fe C × Fe C :=
  let w := H - s
  let e := w - t
  let F := s * e - w * w
  (e * e * (s * e), eta * F, F * F, t * t * F)

/-- The chain one doubling on: `2Q`, `4Q`, `8Q`. -/
def Chain.next (c : Chain C) : Chain C :=
  ⟨c.x1, c.y1, c.x2, c.y2, slope C c.x2 c.y2 * slope C c.x2 c.y2 - 2 * c.x2,
    slope C c.x2 c.y2 * (c.x2 - (slope C c.x2 c.y2 * slope C c.x2 c.y2 - 2 * c.x2)) - c.y2⟩

theorem sq_ne (hC : Law C) {a : Fe C} (h : a ≠ 0) : a * a ≠ 0 := hC.mul_ne_zero h h

theorem sub_ne {a b : Fe C} (h : a ≠ b) : a - b ≠ 0 := fun h0 => h (by grind)

theorem Chain.Ok.next {c : Chain C} (hc : c.Ok) (hy : 2 * c.y2 ≠ 0) : c.next.Ok :=
  ⟨hc.y1, hy, hc.x2, hc.y2e, rfl, rfl⟩

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem eq_of_diff {a b c d e : F} (h : a - b = c * (d - e)) (hd : d = e) : a = b := by
  subst hd; grind

theorem plane_cancel_form {t s k S T : F} (hs : s = k * S) (ht : t * s = k * k * T) : t * S * k = k * T * k := by
  subst hs; grind

theorem mul_reassoc_plane {k e Fv E' S1 D : F} (h : D * S1 = k * e * Fv * E') :
    D * (k * e * Fv * S1) = k * e * Fv * (k * e * Fv) * E' := by
  have : D * (k * e * Fv * S1) = k * e * Fv * (D * S1) := by grind
  rw [this, h]; grind

theorem sub_eq_sub_add (a b c : F) : a - b = (a - b - c) + c := by grind

theorem plane_L1 {l0 l1 x0 x1 x2 : F} (hX1 : x1 = l0 * l0 - 2 * x0) (hX2 : x2 = l1 * l1 - 2 * x1) :
    2 * l1 * (l0 + l1) = (l0 + l1) * (l0 + l1) - (x1 - x2) - 2 * (x0 - x1) := by
  subst hX1 hX2; grind

theorem plane_L2 {l1 y1 y2 S T E : F} (hy : y2 = l1 * E - y1) (T1 : S * (2 * y1) = T * T)
    (L1 : 2 * l1 * S = S * S - E - 2 * T) : 2 * y2 * S = S * S * E - (E + T) * (E + T) := by
  subst hy; grind

theorem plane_FS {k S T E u t e s : F} (hs : s = k * S) (tS : t * S = k * T) (eS : e * S = k * E)
    (L2 : u * S = S * S * E - (E + T) * (E + T)) :
    (s * e - (e + t) * (e + t)) * S * S = k * k * u * S := by
  subst hs; grind

theorem plane_key {k S S1 E u e Fv : F} (eS : e * S = k * E) (FS : Fv * S = k * k * u)
    (T2 : S1 * u = E * E) : S * e * e * S * u = Fv * S1 * S * u := by
  grind

theorem plane_E' {l1 l2 x1 x2 x3 S S1 T E u : F} (hX2 : x2 = l1 * l1 - 2 * x1) (hX3 : x3 = l2 * l2 - 2 * x2)
    (hE : x1 - x2 = E) (hS1 : l1 + l2 = S1) (L1 : 2 * l1 * S = S * S - E - 2 * T) (T2 : S1 * u = E * E)
    (L2 : u * S = S * S * E - (E + T) * (E + T)) :
    E * (T * T * u - S * E * E * E - u * u * S) = u * u * (x2 - x3) * S := by
  have h3 : x2 - x3 = -2 * E - S1 * S1 + 2 * S1 * l1 := by subst hX3 hX2 hE hS1; grind
  have h4 : u * u * (x2 - x3) * S = -2 * E * u * u * S - (S1 * u) * (S1 * u) * S + (S1 * u) * u * (2 * l1 * S) := by
    rw [h3]; grind
  rw [h4, T2, L1]
  exact eq_of_diff (c := E * u) (by grind) L2

theorem plane_hs {k S S1 s e Fv : F} (hs : s = k * S) (key : S * e * e = Fv * S1) :
    e * e * (s * e) = k * e * Fv * S1 := by
  subst hs
  have : e * e * (k * S * e) = k * e * (S * e * e) := by grind
  rw [this, key]; grind

theorem plane_ht {k S E s e Fv : F} (hs : s = k * S) (eS : e * S = k * E) :
    Fv * Fv * (e * e * (s * e)) = k * e * Fv * (k * e * Fv) * E := by
  subst hs
  have : Fv * Fv * (e * e * (k * S * e)) = Fv * Fv * e * e * k * (e * S) := by grind
  rw [this, eS]; grind

theorem plane_he {k S S1 T E u s t e Fv E' : F} (hs : s = k * S) (tS : t * S = k * T) (eS : e * S = k * E)
    (FS : Fv * S = k * k * u) (T2 : S1 * u = E * E) (hE' : E * (T * T * u - S * E * E * E - u * u * S) = u * u * E' * S) :
    (t * t * Fv - e * e * (s * e) - Fv * Fv) * S1 * (S * S * S * u) = k * e * Fv * E' * (S * S * S * u) := by
  subst hs
  have h1 : (t * t * Fv - e * e * (k * S * e) - Fv * Fv) * S1 * (S * S * S * u) =
      ((t * S) * (t * S) * (Fv * S) - k * S * (e * S) * (e * S) * (e * S) - (Fv * S) * (Fv * S) * S) * (S1 * u) := by
    grind
  have h2 : k * e * Fv * E' * (S * S * S * u) = k * (e * S) * (Fv * S) * (E' * S * u) := by grind
  rw [h1, h2, tS, eS, FS, T2]
  have h3 : (k * T * (k * T) * (k * k * u) - k * S * (k * E) * (k * E) * (k * E) - k * k * u * (k * k * u) * S) * (E * E)
      = k * k * k * k * E * (E * (T * T * u - S * E * E * E - u * u * S)) := by grind
  rw [h3, hE']; grind

theorem plane_heta {k S S1 eta e Fv : F} (heta : k * k = eta * eta * eta * S) (key : S * e * e = Fv * S1) :
    k * e * Fv * (k * e * Fv) = eta * Fv * (eta * Fv) * (eta * Fv) * S1 := by
  have : k * e * Fv * (k * e * Fv) = (k * k) * e * e * Fv * Fv := by grind
  rw [this, heta]
  have : eta * eta * eta * S * e * e * Fv * Fv = eta * eta * eta * Fv * Fv * (S * e * e) := by grind
  rw [this, key]; grind

end Alg

/-- Doubling keeps the plane state: the state of `2Q`, at the scale `k e F`. -/
theorem PlaneSt.dbl (hC : Law C) {c : Chain C} (hc : c.Ok) {s eta t H k : Fe C} (h : PlaneSt c s eta t H k)
    (hx : c.x1 ≠ c.x2) (hy : 2 * c.y2 ≠ 0) :
    PlaneSt c.next (planeDbl s eta t H).1 (planeDbl s eta t H).2.1 (planeDbl s eta t H).2.2.1
      (planeDbl s eta t H).2.2.2 (k * (H - s - t) * (s * (H - s - t) - (H - s) * (H - s))) := by
  obtain ⟨hk, hx0, hs, ht, he, heta⟩ := h
  simp only [planeDbl]
  obtain ⟨hy0, hy1, hX1, hY1, hX2, hY2⟩ := hc
  -- names
  generalize hl0 : slope C c.x0 c.y0 = l0 at hX1 hY1
  generalize hl1 : slope C c.x1 c.y1 = l1 at hX2 hY2
  have hsig : c.sig = l0 + l1 := by rw [Chain.sig, hl0, hl1]
  have A0 : l0 * (2 * c.y0) = 3 * c.x0 * c.x0 + Fin.ofNat C.p C.a := hl0 ▸ slope_mul hC hy0
  have A1 : l1 * (2 * c.y1) = 3 * c.x1 * c.x1 + Fin.ofNat C.p C.a := hl1 ▸ slope_mul hC hy1
  have A2 := slope_mul hC (x := c.x2) hy
  generalize hl2 : slope C c.x2 c.y2 = l2 at A2
  have T1 := tangent_id A0 A1 hX1 hY1
  have T2 := tangent_id A1 A2 hX2 hY2
  generalize hu : 2 * c.y2 = u at T2 hy
  generalize hT : c.x0 - c.x1 = T at T1 ht
  generalize hE : c.x1 - c.x2 = E at T2 he
  generalize hS : l0 + l1 = S at T1 hsig
  generalize hS1 : l1 + l2 = S1 at T2
  rw [hsig] at hs heta
  have hTn : T ≠ 0 := hT ▸ sub_ne hx0
  have hEn : E ≠ 0 := hE ▸ sub_ne hx
  have hSn : S ≠ 0 := fun h0 => sq_ne hC hTn (by rw [← T1, h0, Lean.Grind.Semiring.zero_mul])
  have L1 : 2 * l1 * S = S * S - E - 2 * T := by rw [← hS, ← hE, ← hT]; exact plane_L1 hX1 hX2
  have L2 : u * S = S * S * E - (E + T) * (E + T) := by
    rw [← hu]; exact plane_L2 (by rw [hE] at hY2; exact hY2) T1 L1
  generalize he' : H - s - t = e at he ⊢
  have hw : H - s = e + t := by rw [← he']; exact sub_eq_sub_add _ _ _
  rw [hw]
  have tS : t * S = k * T := cancel_right hC hk (plane_cancel_form hs ht)
  have eS : e * S = k * E := cancel_right hC hk (plane_cancel_form hs he)
  have FS0 := plane_FS hs tS eS L2
  generalize hF : s * e - (e + t) * (e + t) = Fv at FS0 ⊢
  have FS : Fv * S = k * k * u := cancel_right hC hSn FS0
  have hen : e ≠ 0 := fun h0 => hC.mul_ne_zero hk hEn (by rw [← eS, h0, Lean.Grind.Semiring.zero_mul])
  have hFn : Fv ≠ 0 := fun h0 => hC.mul_ne_zero (sq_ne hC hk) hy (by rw [← FS, h0, Lean.Grind.Semiring.zero_mul])
  have key : S * e * e = Fv * S1 := cancel_right hC hSn (cancel_right hC hy (plane_key eS FS T2))
  have hsig1 : c.next.sig = S1 := by rw [← hS1, ← hl1, ← hl2]; rfl
  have hEx : c.next.x1 - c.next.x2 = c.x2 - (l2 * l2 - 2 * c.x2) := by rw [← hl2]; rfl
  have hE' := plane_E' (x1 := c.x1) (x2 := c.x2) (x3 := l2 * l2 - 2 * c.x2) hX2 rfl hE hS1 L1 T2 L2
  refine ⟨hC.mul_ne_zero (hC.mul_ne_zero hk hen) hFn, hx, ?_, ?_, ?_, ?_⟩
  · rw [hsig1]; exact plane_hs hs key
  · change _ = _ * (c.x1 - c.x2); rw [hE]; exact plane_ht hs eS
  · rw [hEx]
    have h := plane_he hs tS eS FS T2 hE'
    have hSu : S * S * S * u ≠ 0 := hC.mul_ne_zero (hC.mul_ne_zero (sq_ne hC hSn) hSn) hy
    have h' := cancel_right hC hSu h
    generalize t * t * Fv - e * e * (s * e) - Fv * Fv = D at h' ⊢
    rw [plane_hs hs key]; exact mul_reassoc_plane h'
  · rw [hsig1]; exact plane_heta heta key

/-- Entry into the plane from an affine point `(x, y)` (`a = -3`): the state of `(x, y)` (6M + 5S). -/
def planeEntry (x y : Fe C) : Fe C × Fe C × Fe C × Fe C :=
  let q := 2 * y * (2 * y)
  let M := (x - 1) * (3 * x + 3)
  let D := 3 * x * q - M * M
  let m := M * D
  let N := 2 * m - q * q
  (D * D * D, 2 * y * N, N * N, 2 * m * N - N * N)

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem entry_s {y y1 T S : F} (T1 : S * (2 * y1) = T * T) :
    4 * y * y * T * (4 * y * y * T) * (4 * y * y * T) =
      2 * y * (16 * y * y * y * y1) * (4 * y * y * T) * S := by
  exact eq_of_diff (c := 16 * y * y * y * y * (4 * y * y * T)) (by grind) T1.symm

theorem scale_e {X S k E s : F} (h1 : X * S = k * E) (h2 : s = k * S) : X * s = k * k * E := by
  rw [h2]
  have : X * (k * S) = k * (X * S) := by grind
  rw [this, h1]; grind

theorem entry_t (y y1 T : F) :
    16 * y * y * y * y1 * (16 * y * y * y * y1) * (4 * y * y * T * (4 * y * y * T) * (4 * y * y * T)) =
      2 * y * (16 * y * y * y * y1) * (4 * y * y * T) * (2 * y * (16 * y * y * y * y1) * (4 * y * y * T)) * T := by
  grind

theorem entry_e {y y1 l0 T E S : F} (T1 : S * (2 * y1) = T * T) (hE : E + 2 * T = S * (2 * l0 - S)) :
    (2 * (2 * y * l0 * (4 * y * y * T)) * (16 * y * y * y * y1) - 16 * y * y * y * y1 * (16 * y * y * y * y1)
      - 4 * y * y * T * (4 * y * y * T) * (4 * y * y * T) - 16 * y * y * y * y1 * (16 * y * y * y * y1)) * S =
      2 * y * (16 * y * y * y * y1) * (4 * y * y * T) * E := by
  have hE' : E = S * (2 * l0 - S) - 2 * T := by rw [← hE]; grind
  rw [hE']
  exact eq_of_diff (c := 256 * y * y * y * y * y * y * y1 - 64 * y * y * y * y * y * y * T * S) (by grind) T1.symm

theorem entry_eta {y y1 T S : F} (T1 : S * (2 * y1) = T * T) :
    2 * y * (16 * y * y * y * y1) * (4 * y * y * T) * (2 * y * (16 * y * y * y * y1) * (4 * y * y * T)) =
      2 * y * (16 * y * y * y * y1) * (2 * y * (16 * y * y * y * y1)) * (2 * y * (16 * y * y * y * y1)) * S := by
  exact eq_of_diff (c := 2 * y * (16 * y * y * y * y1) * (2 * y * (16 * y * y * y * y1)) * (16 * y * y * y * y))
    (by grind) T1.symm

theorem entry_forms {x y l0 x1 y1 a : F} (ha : a = -3) (A0 : l0 * (2 * y) = 3 * x * x + a)
    (hX1 : x1 = l0 * l0 - 2 * x) (hY1 : y1 = l0 * (x - x1) - y) :
    (x - 1) * (3 * x + 3) = 2 * y * l0 ∧
    3 * x * (2 * y * (2 * y)) - (2 * y * l0) * (2 * y * l0) = 4 * y * y * (x - x1) ∧
    2 * (2 * y * l0 * (4 * y * y * (x - x1))) - 2 * y * (2 * y) * (2 * y * (2 * y)) = 16 * y * y * y * y1 := by
  subst ha hX1 hY1
  refine ⟨by grind, by grind, by grind⟩

end Alg

/-- The entry gives the plane state of the point, at the scale `η D`. -/
theorem PlaneSt.entry (hC : Law C) (ha : AM3 C) {c : Chain C} (hc : c.Ok) (hx : c.x0 ≠ c.x1) :
    let q := 2 * c.y0 * (2 * c.y0)
    let M := (c.x0 - 1) * (3 * c.x0 + 3)
    let D := 3 * c.x0 * q - M * M
    let N := 2 * (M * D) - q * q
    PlaneSt c (planeEntry c.x0 c.y0).1 (planeEntry c.x0 c.y0).2.1 (planeEntry c.x0 c.y0).2.2.1
      (planeEntry c.x0 c.y0).2.2.2 (2 * c.y0 * N * D) := by
  intro q M D N
  obtain ⟨hy0, hy1, hX1, hY1, hX2, _⟩ := hc
  generalize hl0 : slope C c.x0 c.y0 = l0 at hX1 hY1
  generalize hl1 : slope C c.x1 c.y1 = l1 at hX2
  have A0 : l0 * (2 * c.y0) = 3 * c.x0 * c.x0 + Fin.ofNat C.p C.a := hl0 ▸ slope_mul hC hy0
  have A1 : l1 * (2 * c.y1) = 3 * c.x1 * c.x1 + Fin.ofNat C.p C.a := hl1 ▸ slope_mul hC hy1
  have T1 := tangent_id A0 A1 hX1 hY1
  have L1 := plane_L1 hX1 hX2
  have hsig : c.sig = l0 + l1 := by rw [Chain.sig, hl0, hl1]
  obtain ⟨hM, hD, hN⟩ := entry_forms ha A0 hX1 hY1
  have hM' : M = 2 * c.y0 * l0 := hM
  have hD' : D = 4 * c.y0 * c.y0 * (c.x0 - c.x1) := by
    show 3 * c.x0 * q - M * M = _; rw [hM']; exact hD
  have hN' : N = 16 * c.y0 * c.y0 * c.y0 * c.y1 := by
    show 2 * (M * D) - q * q = _; rw [hD', hM']; exact hN
  have hent : planeEntry c.x0 c.y0 = (D * D * D, 2 * c.y0 * N, N * N, 2 * (M * D) * N - N * N) := rfl
  rw [hent, hN', hD', hM']
  have hE2 : c.x1 - c.x2 + 2 * (c.x0 - c.x1) = (l0 + l1) * (2 * l0 - (l0 + l1)) := by
    have : c.x1 - c.x2 = (l0 + l1) * (l0 + l1) - 2 * l1 * (l0 + l1) - 2 * (c.x0 - c.x1) := by rw [L1]; grind
    rw [this]; grind
  have h2 : (2 : Fe C) ≠ 0 := fun h0 => hy0 (by rw [h0, Lean.Grind.Semiring.zero_mul])
  have hy : c.y0 ≠ 0 := fun h0 => hy0 (by rw [h0, Lean.Grind.Semiring.mul_zero])
  have hy1' : c.y1 ≠ 0 := fun h0 => hy1 (by rw [h0, Lean.Grind.Semiring.mul_zero])
  have hTn : c.x0 - c.x1 ≠ 0 := sub_ne hx
  have h4 : (4 : Fe C) ≠ 0 := by
    have : (4 : Fe C) = 2 * 2 := by grind
    rw [this]; exact hC.mul_ne_zero h2 h2
  have h16 : (16 : Fe C) ≠ 0 := by
    have : (16 : Fe C) = 4 * 4 := by grind
    rw [this]; exact hC.mul_ne_zero h4 h4
  have hy3 : c.y0 * c.y0 * c.y0 ≠ 0 := hC.mul_ne_zero (sq_ne hC hy) hy
  have hNn : 16 * c.y0 * c.y0 * c.y0 * c.y1 ≠ 0 := by
    have : 16 * c.y0 * c.y0 * c.y0 * c.y1 = 16 * (c.y0 * c.y0 * c.y0) * c.y1 := by grind
    rw [this]; exact hC.mul_ne_zero (hC.mul_ne_zero h16 hy3) hy1'
  have hDn : 4 * c.y0 * c.y0 * (c.x0 - c.x1) ≠ 0 := by
    have : 4 * c.y0 * c.y0 * (c.x0 - c.x1) = 4 * (c.y0 * c.y0) * (c.x0 - c.x1) := by grind
    rw [this]; exact hC.mul_ne_zero (hC.mul_ne_zero h4 (sq_ne hC hy)) hTn
  refine ⟨hC.mul_ne_zero (hC.mul_ne_zero hy0 hNn) hDn, hx, ?_, entry_t _ _ _, ?_, ?_⟩
  · rw [hsig]; exact entry_s T1
  · exact scale_e (entry_e T1 hE2) (entry_s T1)
  · rw [hsig]; exact entry_eta T1

/-! ## Points at a scale, and the points a plane state gives -/

/-- `(X, Y)` is the affine point `Q` at the scale `z`: `X = x z²`, `Y = y z³`. -/
def Sc (z X Y : Fe C) (Q : Point C) : Prop :=
  z ≠ 0 ∧ ∃ x y, Q = .affine x y ∧ X = x * (z * z) ∧ Y = y * (z * z * z)

theorem Sc.neg {z X Y : Fe C} {Q : Point C} (h : Sc z X Y Q) : Sc z X (-Y) (negPt Q) := by
  obtain ⟨hz, x, y, rfl, hX, hY⟩ := h
  exact ⟨hz, x, -y, rfl, hX, by rw [hY]; grind⟩

/-- The specification's sum of two affine points of distinct `x`, by their chord. -/
theorem chord_affine (hC : Law C) {x0 y0 x1 y1 : Fe C} (hx : x0 ≠ x1) :
    ∃ m, m * (x1 - x0) = y1 - y0 ∧ Spec.Weierstrass.add (.affine x0 y0) (.affine x1 y1) =
      .affine (m * m - x0 - x1) (m * (x0 - (m * m - x0 - x1)) - y0) := by
  refine ⟨(y1 - y0) * inv (x1 - x0), ?_, ?_⟩
  · have h := mul_inv_self hC (sub_ne (Ne.symm hx))
    grind
  · simp only [Spec.Weierstrass.add, hx, false_and, ite_false, ne_eq, not_false_eq_true, ite_true]

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem chord_x {m x0 x1 z f s X0 X1 : F} (hm : s = m * (z * f)) (hX0 : X0 = x0 * (z * z))
    (hX1 : X1 = x1 * (z * z)) :
    s * s - X0 * (f * f) - X1 * (f * f) = (m * m - x0 - x1) * (z * f * (z * f)) := by
  subst hm hX0 hX1; grind

theorem chord_y {m x0 y0 x3 z f s X0 X3 Y0 : F} (hm : s = m * (z * f)) (hX0 : X0 = x0 * (z * z))
    (hX3 : X3 = x3 * (z * f * (z * f))) (hY0 : Y0 = y0 * (z * z * z)) :
    s * (X0 * (f * f) - X3) - Y0 * (f * f * f) = (m * (x0 - x3) - y0) * (z * f * (z * f) * (z * f)) := by
  subst hm hX0 hX3 hY0; grind

theorem chord_m {m x0 y0 x1 y1 z f s : F} (hm : m * (x1 - x0) = y1 - y0)
    (hs : s * (x1 * (z * z) - x0 * (z * z)) = (y1 * (z * z * z) - y0 * (z * z * z)) * f) :
    (s - m * (z * f)) * ((x1 - x0) * (z * z)) = 0 := by
  have : (s - m * (z * f)) * ((x1 - x0) * (z * z)) =
      s * (x1 * (z * z) - x0 * (z * z)) - (m * (x1 - x0)) * (z * z * z) * f := by grind
  rw [this, hs, hm]; grind

end Alg

/-- A chord at a common scale: with `s (X₁ - X₀) = (Y₁ - Y₀) f`, the sum at the scale `z f`. -/
theorem Sc.chord (hC : Law C) {z X0 Y0 X1 Y1 f s : Fe C} {A B : Point C} (hA : Sc z X0 Y0 A) (hB : Sc z X1 Y1 B)
    (hX : X0 ≠ X1) (hf : f ≠ 0) (hs : s * (X1 - X0) = (Y1 - Y0) * f) :
    Sc (z * f) (s * s - X0 * (f * f) - X1 * (f * f))
      (s * (X0 * (f * f) - (s * s - X0 * (f * f) - X1 * (f * f))) - Y0 * (f * f * f))
      (Spec.Weierstrass.add A B) := by
  obtain ⟨hz, x0, y0, rfl, hX0, hY0⟩ := hA
  obtain ⟨-, x1, y1, rfl, hX1, hY1⟩ := hB
  have hx : x0 ≠ x1 := fun h => hX (by rw [hX0, hX1, h])
  obtain ⟨m, hm, hadd⟩ := chord_affine hC (y0 := y0) (y1 := y1) hx
  have hzz : z * z ≠ 0 := sq_ne hC hz
  have hsm : s = m * (z * f) := by
    have h0 := chord_m (z := z) (s := s) (f := f) hm (by rw [← hX0, ← hX1, ← hY0, ← hY1]; exact hs)
    have hd : (x1 - x0) * (z * z) ≠ 0 := hC.mul_ne_zero (sub_ne (Ne.symm hx)) hzz
    have := cancel_right hC hd (h0.trans (Lean.Grind.Semiring.zero_mul _).symm)
    grind
  refine ⟨hC.mul_ne_zero hz hf, _, _, hadd, chord_x hsm hX0 hX1, chord_y hsm hX0 (chord_x hsm hX0 hX1) hY0⟩

/-- The points `Q` and `3Q` off the plane state of `Q`, scaled by `b`: `(X₁, Y₁, X₃, Y₃)`, which are `Q` and `3Q`
as `(x · 12K², y · 24K³)` with `K = k b` (`PlaneSt.thirds`). -/
def thirdsF (s t H b : Fe C) : Fe C × Fe C × Fe C × Fe C :=
  let w := (H - s) * b
  let t := t * b
  let s := s * b
  let B := 4 * t * (w + s)
  let Cc := 4 * t * w
  let l := w + s + t
  let X3 := l * l - 2 * B - Cc
  (X3 + 3 * B, 3 * B * s, X3, 3 * B * (w - t))

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem th_lam {l0 l1 S T E : F} (hS : l0 + l1 = S) (L1 : 2 * l1 * S = S * S - E - 2 * T) :
    2 * l0 * S = S * S + E + 2 * T := by
  have : l1 = S - l0 := by rw [← hS]; grind
  subst this; grind

theorem th_y0 {l0 y0 y1 x0 x1 S T E : F} (hT : x0 - x1 = T) (hY1 : y1 = l0 * (x0 - x1) - y0)
    (T1 : S * (2 * y1) = T * T) (hl : 2 * l0 * S = S * S + E + 2 * T) :
    2 * y0 * S = T * (S * S + E + T) := by
  rw [hT] at hY1; subst hY1
  have : 2 * y0 * S = 2 * l0 * S * T - S * (2 * (l0 * T - y0)) := by grind
  rw [this, T1, hl]; grind

theorem th_X1 {ss tt ww K S T E l0 x0 x1 : F} (hs : ss = K * S) (ht : tt * S = K * T) (hw : ww * S = K * (E + T))
    (hl : 2 * l0 * S = S * S + E + 2 * T) (hX1 : x1 = l0 * l0 - 2 * x0) (hT : x0 - x1 = T) :
    ((ww + ss + tt) * (ww + ss + tt) + 4 * tt * ss) * (S * S) = x0 * (12 * (K * K)) * (S * S) := by
  subst hs
  have h1 : ((ww + K * S + tt) * (ww + K * S + tt) + 4 * tt * (K * S)) * (S * S) =
      (ww * S + K * S * S + tt * S) * (ww * S + K * S * S + tt * S) + 4 * (tt * S) * (K * S) * S := by grind
  rw [h1, ht, hw]
  have h2 : (K * (E + T) + K * S * S + K * T) * (K * (E + T) + K * S * S + K * T) + 4 * (K * T) * (K * S) * S =
      K * K * ((2 * l0 * S) * (2 * l0 * S) + 4 * T * (S * S)) := by grind
  rw [h2, hl, ← hT, hX1]; grind

theorem th_Y1 {ss tt ww K S T E y0 : F} (hs : ss = K * S) (ht : tt * S = K * T) (hw : ww * S = K * (E + T))
    (hy : 2 * y0 * S = T * (S * S + E + T)) :
    12 * tt * (ww + ss) * ss * (S * S) = y0 * (24 * (K * K * K)) * (S * S) := by
  subst hs
  have h1 : 12 * tt * (ww + K * S) * (K * S) * (S * S) = 12 * (tt * S) * (ww * S + K * S * S) * K * S := by grind
  rw [h1, ht, hw]
  have h2 : y0 * (24 * (K * K * K)) * (S * S) = 12 * K * K * K * S * (2 * y0 * S) := by grind
  rw [h2, hy]; grind

theorem th_mu {m y0 y1 x0 x1 S T E : F} (hm : m * (x1 - x0) = y1 - y0) (hT : x0 - x1 = T)
    (T1 : S * (2 * y1) = T * T) (hy : 2 * y0 * S = T * (S * S + E + T)) :
    (2 * S * m) * T = (S * S + E) * T := by
  have h1 : (2 * S * m) * T = -(S * (2 * (m * (x1 - x0)))) := by rw [← hT]; grind
  rw [h1, hm]
  have h2 : -(S * (2 * (y1 - y0))) = 2 * y0 * S - S * (2 * y1) := by grind
  rw [h2, T1, hy]; grind

theorem th_X3 {ss tt ww K S T E l0 x0 x1 m : F} (hs : ss = K * S) (ht : tt * S = K * T) (hw : ww * S = K * (E + T))
    (hl : 2 * l0 * S = S * S + E + 2 * T) (hX1 : x1 = l0 * l0 - 2 * x0) (hT : x0 - x1 = T)
    (hmu : 2 * S * m = S * S + E) :
    ((ww + ss + tt) * (ww + ss + tt) - 8 * tt * (ww + ss) - 4 * tt * ww) * (4 * (S * S)) =
      (m * m - x0 - x1) * (12 * (K * K)) * (4 * (S * S)) := by
  have hX := th_X1 hs ht hw hl hX1 hT
  subst hs
  have h1 : ((ww + K * S + tt) * (ww + K * S + tt) - 8 * tt * (ww + K * S) - 4 * tt * ww) * (4 * (S * S)) =
      4 * (((ww + K * S + tt) * (ww + K * S + tt) + 4 * tt * (K * S)) * (S * S))
        - 48 * (tt * S) * (ww * S + K * S * S) := by grind
  rw [h1, hX, ht, hw]
  have h2 : (m * m - x0 - x1) * (12 * (K * K)) * (4 * (S * S)) =
      12 * (K * K) * ((2 * S * m) * (2 * S * m) - 4 * (S * S) * (x0 + x1)) := by grind
  rw [h2, hmu]
  have key : 4 * (S * S) * (2 * x0 + x1) = (S * S + E + 2 * T) * (S * S + E + 2 * T) := by
    rw [← hl, hX1]; grind
  exact eq_of_diff (c := 12 * (K * K)) (by grind) key

theorem th_Y3 {ss tt ww K S T E y0 m x0 x3 : F} (hs : ss = K * S) (ht : tt * S = K * T) (hw : ww * S = K * (E + T))
    (hy : 2 * y0 * S = T * (S * S + E + T)) (hmu : 2 * S * m = S * S + E)
    (hx3 : (x0 - x3) * (4 * (S * S)) = 4 * T * (S * S + E + T)) :
    12 * tt * (ww + ss) * (ww - tt) * (8 * (S * S * S)) =
      (m * (x0 - x3) - y0) * (24 * (K * K * K)) * (8 * (S * S * S)) := by
  subst hs
  have h1 : 12 * tt * (ww + K * S) * (ww - tt) * (8 * (S * S * S)) =
      96 * (tt * S) * (ww * S + K * S * S) * (ww * S - tt * S) := by grind
  rw [h1, ht, hw]
  have h2 : (m * (x0 - x3) - y0) * (24 * (K * K * K)) * (8 * (S * S * S)) =
      24 * (K * K * K) * ((2 * S * m) * ((x0 - x3) * (4 * (S * S))) - 4 * (S * S) * (2 * y0 * S)) := by grind
  rw [h2, hmu, hx3, hy]; grind

theorem th_x3 {S T E l0 x0 x1 m : F} (hl : 2 * l0 * S = S * S + E + 2 * T) (hX1 : x1 = l0 * l0 - 2 * x0)
    (hmu : 2 * S * m = S * S + E) :
    (x0 - (m * m - x0 - x1)) * (4 * (S * S)) = 4 * T * (S * S + E + T) := by
  have key : 4 * (S * S) * (2 * x0 + x1) = (S * S + E + 2 * T) * (S * S + E + 2 * T) := by
    rw [← hl, hX1]; grind
  have h1 : (x0 - (m * m - x0 - x1)) * (4 * (S * S)) = 4 * (S * S) * (2 * x0 + x1) - (2 * S * m) * (2 * S * m) := by
    grind
  rw [h1, key, hmu]; grind

theorem th_code (ss tt ww : F) :
    let B := 4 * tt * (ww + ss)
    let l := ww + ss + tt
    (l * l - 2 * B - 4 * tt * ww + 3 * B = (ww + ss + tt) * (ww + ss + tt) + 4 * tt * ss) ∧
    (3 * B * ss = 12 * tt * (ww + ss) * ss) ∧
    (l * l - 2 * B - 4 * tt * ww = (ww + ss + tt) * (ww + ss + tt) - 8 * tt * (ww + ss) - 4 * tt * ww) ∧
    (3 * B * (ww - tt) = 12 * tt * (ww + ss) * (ww - tt)) := by
  intro B l
  exact ⟨by grind, by grind, by grind, by grind⟩

end Alg

/-- `Q` and `3Q = Q + 2Q` off the plane state of `Q`: as `(x · 12K², y · 24K³)`, with `K = k b`. -/
theorem PlaneSt.thirds (hC : Law C) {c : Chain C} (hc : c.Ok) {s eta t H k : Fe C} (h : PlaneSt c s eta t H k)
    (b : Fe C) :
    (thirdsF s t H b).1 = c.x0 * (12 * (k * b * (k * b))) ∧
    (thirdsF s t H b).2.1 = c.y0 * (24 * (k * b * (k * b) * (k * b))) ∧
    ∃ m, Spec.Weierstrass.add (.affine c.x0 c.y0) (.affine c.x1 c.y1) =
        .affine (m * m - c.x0 - c.x1) (m * (c.x0 - (m * m - c.x0 - c.x1)) - c.y0) ∧
      (thirdsF s t H b).2.2.1 = (m * m - c.x0 - c.x1) * (12 * (k * b * (k * b))) ∧
      (thirdsF s t H b).2.2.2 = (m * (c.x0 - (m * m - c.x0 - c.x1)) - c.y0) * (24 * (k * b * (k * b) * (k * b))) := by
  obtain ⟨hk, hx0, hs, ht, he, heta⟩ := h
  obtain ⟨hy0, hy1, hX1, hY1, hX2, _⟩ := hc
  obtain ⟨m, hm, hadd⟩ := chord_affine hC (y0 := c.y0) (y1 := c.y1) hx0
  generalize hl0 : slope C c.x0 c.y0 = l0 at hX1 hY1
  generalize hl1 : slope C c.x1 c.y1 = l1 at hX2
  have A0 : l0 * (2 * c.y0) = 3 * c.x0 * c.x0 + Fin.ofNat C.p C.a := hl0 ▸ slope_mul hC hy0
  have A1 : l1 * (2 * c.y1) = 3 * c.x1 * c.x1 + Fin.ofNat C.p C.a := hl1 ▸ slope_mul hC hy1
  have T1 := tangent_id A0 A1 hX1 hY1
  have L1 := plane_L1 hX1 hX2
  have hsig : c.sig = l0 + l1 := by rw [Chain.sig, hl0, hl1]
  rw [hsig] at hs heta
  have hTn : c.x0 - c.x1 ≠ 0 := sub_ne hx0
  have hSn : l0 + l1 ≠ 0 := fun h0 => sq_ne hC hTn (by rw [← T1, h0, Lean.Grind.Semiring.zero_mul])
  have hl := th_lam rfl L1
  have hy := th_y0 rfl hY1 T1 hl
  have hmu : 2 * (l0 + l1) * m = (l0 + l1) * (l0 + l1) + (c.x1 - c.x2) :=
    cancel_right hC hTn (th_mu hm rfl T1 hy)
  have tS : t * (l0 + l1) = k * (c.x0 - c.x1) := cancel_right hC hk (plane_cancel_form hs ht)
  have eS : (H - s - t) * (l0 + l1) = k * (c.x1 - c.x2) := cancel_right hC hk (plane_cancel_form hs he)
  have wS : (H - s) * (l0 + l1) = k * (c.x1 - c.x2 + (c.x0 - c.x1)) := by
    have : (H - s) * (l0 + l1) = (H - s - t) * (l0 + l1) + t * (l0 + l1) := by grind
    rw [this, eS, tS]; grind
  have ss : s * b = k * b * (l0 + l1) := by rw [hs]; grind
  have tt : t * b * (l0 + l1) = k * b * (c.x0 - c.x1) := by
    have : t * b * (l0 + l1) = b * (t * (l0 + l1)) := by grind
    rw [this, tS]; grind
  have ww : (H - s) * b * (l0 + l1) = k * b * (c.x1 - c.x2 + (c.x0 - c.x1)) := by
    have : (H - s) * b * (l0 + l1) = b * ((H - s) * (l0 + l1)) := by grind
    rw [this, wS]; grind
  have hSS : (l0 + l1) * (l0 + l1) ≠ 0 := sq_ne hC hSn
  have hS4 : 4 * ((l0 + l1) * (l0 + l1)) ≠ 0 := by
    intro h0
    have h4 : (4 : Fe C) ≠ 0 := by
      have h2 : (2 : Fe C) ≠ 0 := fun h0 => hy0 (by rw [h0, Lean.Grind.Semiring.zero_mul])
      have : (4 : Fe C) = 2 * 2 := by grind
      rw [this]; exact hC.mul_ne_zero h2 h2
    exact hC.mul_ne_zero h4 hSS h0
  have hS8 : 8 * ((l0 + l1) * (l0 + l1) * (l0 + l1)) ≠ 0 := by
    have h2 : (2 : Fe C) ≠ 0 := fun h0 => hy0 (by rw [h0, Lean.Grind.Semiring.zero_mul])
    have : 8 * ((l0 + l1) * (l0 + l1) * (l0 + l1)) = 2 * (4 * ((l0 + l1) * (l0 + l1))) * (l0 + l1) := by grind
    rw [this]; exact hC.mul_ne_zero (hC.mul_ne_zero h2 hS4) hSn
  obtain ⟨c1, c2, c3, c4⟩ := th_code (s * b) (t * b) ((H - s) * b)
  refine ⟨?_, ?_, m, hadd, ?_, ?_⟩
  · show _ + _ = _; rw [c1]
    exact cancel_right hC hSS (th_X1 ss tt ww hl hX1 rfl)
  · show _ * _ = _; rw [c2]
    exact cancel_right hC hSS (th_Y1 ss tt ww hy)
  · show _ - _ - _ = _; rw [c3]
    exact cancel_right hC hS4 (th_X3 ss tt ww hl hX1 rfl hmu)
  · show _ * _ = _; rw [c4]
    exact cancel_right hC hS8 (th_Y3 ss tt ww hy hmu (th_x3 hl hX1 hmu))

/-! ## The odd tables

From the states of `Q` and `4Q` and `e` of `2Q`'s (crypto-notes' odd384): `Q`, `3Q`, `4Q` and `12Q` at one scale
(`thirdsF`), then `5Q`, `7Q`, `9Q`, …, `15Q` by six chords, all at a scale `z = D K₄ O` that the caller makes common to
four lanes by its choice of `O`.
-/

/-- `l = w + s + t` off a state, at the scale `b`. -/
def thirdsL (s t H b : Fe C) : Fe C := (H - s) * b + s * b + t * b

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem lv_form {H s t k b S T E : F} (tS : t * S = k * T) (eS : (H - s - t) * S = k * E) (hs : s = k * S) :
    ((H - s) * b + s * b + t * b) * S = k * b * (S * S + E + 2 * T) := by
  have : ((H - s) * b + s * b + t * b) * S = b * ((H - s - t) * S + s * S + 2 * (t * S)) := by grind
  rw [this, eS, tS, hs]; grind

theorem lv_end {k b l0 S T E : F} (hl : 2 * l0 * S = S * S + E + 2 * T) :
    k * b * (S * S + E + 2 * T) = 2 * (k * b) * l0 * S := by rw [← hl]; grind

end Alg

/-- `l = 2 K λ₀`, with `K = k b`. -/
theorem PlaneSt.lval (hC : Law C) {c : Chain C} (hc : c.Ok) {s eta t H k : Fe C} (h : PlaneSt c s eta t H k)
    (b : Fe C) : thirdsL s t H b = 2 * (k * b) * slope C c.x0 c.y0 := by
  obtain ⟨hk, hx0, hs, ht, he, _⟩ := h
  obtain ⟨hy0, hy1, hX1, hY1, hX2, _⟩ := hc
  generalize hl0 : slope C c.x0 c.y0 = l0 at hX1 hY1 ⊢
  generalize hl1 : slope C c.x1 c.y1 = l1 at hX2
  have A0 : l0 * (2 * c.y0) = 3 * c.x0 * c.x0 + Fin.ofNat C.p C.a := hl0 ▸ slope_mul hC hy0
  have A1 : l1 * (2 * c.y1) = 3 * c.x1 * c.x1 + Fin.ofNat C.p C.a := hl1 ▸ slope_mul hC hy1
  have T1 := tangent_id A0 A1 hX1 hY1
  have L1 := plane_L1 hX1 hX2
  have hsig : c.sig = l0 + l1 := by rw [Chain.sig, hl0, hl1]
  rw [hsig] at hs
  have hTn : c.x0 - c.x1 ≠ 0 := sub_ne hx0
  have hSn : l0 + l1 ≠ 0 := fun h0 => sq_ne hC hTn (by rw [← T1, h0, Lean.Grind.Semiring.zero_mul])
  have hl := th_lam rfl L1
  have tS : t * (l0 + l1) = k * (c.x0 - c.x1) := cancel_right hC hk (plane_cancel_form hs ht)
  have eS : (H - s - t) * (l0 + l1) = k * (c.x1 - c.x2) := cancel_right hC hk (plane_cancel_form hs he)
  exact cancel_right hC hSn ((lv_form tS eS hs).trans (lv_end hl))

section Alg
variable {F : Type _} [Lean.Grind.CommRing F]

theorem chE_x {m z xa xb sv : F} (hsv : sv = -(z * m)) :
    sv * sv - xb * (z * z) - xa * (z * z) = (m * m - xa - xb) * (z * z) := by subst hsv; grind

theorem chE_y {m z xa ya xb sv : F} (hsv : sv = -(z * m)) :
    ((m * m - xa - xb) * (z * z) - xa * (z * z)) * sv - ya * (z * z * z) =
      (m * (xa - (m * m - xa - xb)) - ya) * (z * z * z) := by subst hsv; grind

theorem chE_m {m z xa xb ya yb sv : F} (hm : m * (xb - xa) = yb - ya) (hs : sv * (xb - xa) = -(z * (yb - ya))) :
    sv * (xb - xa) = -(z * m) * (xb - xa) := by rw [hs, ← hm]; grind

end Alg

/-- A chord at the scale `z`, from `A` at `z` and `B`'s `x` at `z`, with the slope `sv = -m z` given by
`sv (x_B - x_A) = -z (y_B - y_A)`. -/
theorem Sc.chordE (hC : Law C) {xa ya xb yb z sv : Fe C} (hz : z ≠ 0) (hx : xa ≠ xb)
    (hs : sv * (xb - xa) = -(z * (yb - ya))) :
    Sc z (sv * sv - xb * (z * z) - xa * (z * z)) ((sv * sv - xb * (z * z) - xa * (z * z) - xa * (z * z)) * sv - ya * (z * z * z))
      (Spec.Weierstrass.add (.affine xa ya) (.affine xb yb)) := by
  obtain ⟨m, hm, hadd⟩ := chord_affine hC (y0 := ya) (y1 := yb) hx
  have hsv : sv = -(z * m) := cancel_right hC (sub_ne (Ne.symm hx)) (chE_m hm hs)
  refine ⟨hz, _, _, hadd, chE_x hsv, ?_⟩
  rw [chE_x hsv]; exact chE_y hsv

end VG.Proof.Weierstrass
