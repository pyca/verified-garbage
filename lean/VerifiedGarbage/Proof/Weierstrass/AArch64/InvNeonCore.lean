module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonGroup
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The NEON inversion's core: one group to the next

The values a group's pass writes (`next_val`), the multiple of `m` that
makes `d` and `e` divisible by `2^30` (`kd_dvd`), and the invariant from one
group to the next (`next_good`): the rows are those of the period-three
divsteps on `f = m`, `g = x` after `30 j` steps, `d x ≡ f e₀` and
`e x ≡ g e₀` modulo `m`, and the values' bounds. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon

/-- Limb `t` after a pass of `p` over `L` limbs. -/
def nextLimb (p : Nat → Int) (L t : Nat) : Int :=
  if t + 1 < L then acc p (t + 1) % 2 ^ 30 else acc p (L - 1) / 2 ^ 30

theorem lsum_congr {f g : Nat → Int} {n : Nat} (h : ∀ t < n, f t = g t) : lsum f n = lsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum, lsum, ih fun t ht => h t (by omega), h n (by omega)]

theorem lsum_shift (f : Nat → Int) (n : Nat) : lsum f (n + 1) = f 0 + 2 ^ 30 * lsum (fun t => f (t + 1)) n := by
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    rw [lsum, ih, lsum, show 30 * (n + 1) = 30 + 30 * n by ring, pow_add]; ring

theorem lsum_lin3 (a b c : Int) (F G H : Nat → Int) (n : Nat) :
    lsum (fun t => a * F t + b * G t + c * H t) n = a * lsum F n + b * lsum G n + c * lsum H n := by
  induction n with
  | zero => simp [lsum]
  | succ n ih => rw [lsum, lsum, lsum, lsum, ih]; ring

theorem lsum_lin2 (a b : Int) (F G : Nat → Int) (n : Nat) :
    lsum (fun t => a * F t + b * G t) n = a * lsum F n + b * lsum G n := by
  have := lsum_lin3 a b 0 F G F n
  simpa using this

theorem next_val (p : Nat → Int) {L : Nat} (hL : 1 ≤ L) (hd : (2 : Int) ^ 30 ∣ lsum p L) :
    lsum (nextLimb p L) L = lsum p L / 2 ^ 30 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hs := acc_sum p L'
  rw [lsum_shift (fun t => acc p t % 2 ^ 30)] at hs
  have hn : lsum (nextLimb p (L' + 1)) (L' + 1) =
      lsum (fun t => acc p (t + 1) % 2 ^ 30) L' + acc p L' / 2 ^ 30 * 2 ^ (30 * L') := by
    rw [lsum, lsum_congr (g := fun t => acc p (t + 1) % 2 ^ 30) (fun t ht => by simp only [nextLimb, show t + 1 < L' + 1 by omega, ↓reduceIte])]
    simp only [nextLimb, Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
  rw [hn]
  obtain ⟨k, hk⟩ := hd
  have h0 : 0 ≤ acc p 0 % 2 ^ 30 := Int.emod_nonneg _ (by decide)
  have h1 : acc p 0 % 2 ^ 30 < 2 ^ 30 := Int.emod_lt_of_pos _ (by decide)
  rw [show 30 * (L' + 1) = 30 + 30 * L' by ring, pow_add] at hs
  set A := lsum (fun t => acc p (t + 1) % 2 ^ 30) L'
  set C := acc p L' / 2 ^ 30 * 2 ^ (30 * L')
  have e : lsum p (L' + 1) = acc p 0 % 2 ^ 30 + 2 ^ 30 * (A + C) := by rw [hs]; ring
  rw [e] at hk ⊢
  have : acc p 0 % 2 ^ 30 = 0 := by omega
  rw [this, zero_add, Int.mul_ediv_cancel_left _ (by decide)]

theorem lsum_range {f : Nat → Int} {n : Nat} (h : ∀ t < n, 0 ≤ f t ∧ f t < 2 ^ 30) :
    0 ≤ lsum f n ∧ lsum f n < 2 ^ (30 * n) := by
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun t ht => h t (by omega)
    obtain ⟨c, d⟩ := h n (by omega)
    have p : (0 : Int) < 2 ^ (30 * n) := by positivity
    rw [lsum, show 30 * (n + 1) = 30 * n + 30 by ring, pow_add]
    constructor
    · positivity
    · nlinarith

/-- The top limb of a value whose other limbs are digits. -/
theorem top_limb {f : Nat → Int} {n : Nat} (h : ∀ t < n, 0 ≤ f t ∧ f t < 2 ^ 30) {B : Int}
    (hv : |lsum f (n + 1)| ≤ 2 ^ (30 * n) * B) : -B - 1 ≤ f n ∧ f n ≤ B := by
  obtain ⟨a, b⟩ := lsum_range h
  rw [lsum, abs_le] at hv
  have p : (0 : Int) < 2 ^ (30 * n) := by positivity
  constructor
  · by_contra hc
    have : f n * 2 ^ (30 * n) ≤ (-B - 2) * 2 ^ (30 * n) := by
      apply mul_le_mul_of_nonneg_right (by omega) p.le
    nlinarith
  · by_contra hc
    have : (B + 1) * 2 ^ (30 * n) ≤ f n * 2 ^ (30 * n) := by
      apply mul_le_mul_of_nonneg_right (by omega) p.le
    nlinarith

theorem abs_lin_le {u v a b B : Int} (ha : |a| ≤ B) (hb : |b| ≤ B) : |u * a + v * b| ≤ (|u| + |v|) * B := by
  calc |u * a + v * b| ≤ |u * a| + |v * b| := abs_add_le _ _
    _ = |u| * |a| + |v| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * B + |v| * B := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ = (|u| + |v|) * B := by ring

theorem acc_bound {p : Nat → Int} (h : ∀ t, |p t| ≤ 2 ^ 62) (t : Nat) : |acc p t| ≤ 2 ^ 62 + 2 ^ 33 := by
  induction t with
  | zero => have := h 0; simp only [acc]; linarith
  | succ t ih =>
    simp only [acc]
    have h1 := h (t + 1)
    rw [abs_le] at h1 ih ⊢
    constructor <;> omega

open VG.Proof.Divstep.Periodic (run periodThree mat mat_spec mat_rowsLe Mat start)

/-- The values of a group's input: the limbs of `f`, `g`, `d`, `e` and the matrix still to apply. -/
structure Abs where
  F : Nat → Int
  G : Nat → Int
  D : Nat → Int
  E : Nat → Int
  T : Mat
  y : Int

/-- The pass of a group. -/
def passOf (B : Addr) (L : Nat) (mL : Nat → Int) (minv : Nat) (a : Abs) : Pass :=
  ⟨B, L, a.F, a.G, a.D, a.E, mL, a.T.u, a.T.v, a.T.q, a.T.r,
    (a.T.u * a.D 0 + a.T.v * a.E 0) * minv % 2 ^ 30, (a.T.q * a.D 0 + a.T.r * a.E 0) * minv % 2 ^ 30⟩

/-- The input of the next group. -/
def nextAbs (B : Addr) (L : Nat) (mL : Nat → Int) (minv : Nat) (a : Abs) : Abs :=
  let P := passOf B L mL minv a
  ⟨nextLimb P.pF L, nextLimb P.pG L, nextLimb P.pD L, nextLimb P.pE L, gT P a.y, (gS P a.y).y⟩

/-- The modulus and the constants of the core. -/
structure Modulus (L : Nat) (mL : Nat → Int) (minv : Nat) : Prop where
  L4 : 4 ≤ L
  limbs : ∀ t < L, 0 ≤ mL t ∧ mL t < 2 ^ 30
  odd : lsum mL L % 2 = 1
  minv : (minv * lsum mL L + 1) % 2 ^ 30 = 0

/-- The digits and the top limb of a value. -/
def Limbs (L : Nat) (F : Nat → Int) : Prop :=
  (∀ t, t + 1 < L → 0 ≤ F t ∧ F t < 2 ^ 30) ∧ -2 ^ 31 ≤ F (L - 1) ∧ F (L - 1) < 2 ^ 31

/-- Before group `j`. -/
structure Good (L : Nat) (mL : Nat → Int) (x e0 : Int) (j : Nat) (a : Abs) : Prop where
  limbs : Limbs L a.F ∧ Limbs L a.G ∧ Limbs L a.D ∧ Limbs L a.E
  rows : a.T.RowsLe (2 ^ 30)
  dvf : (2 : Int) ^ 30 ∣ a.T.u * lsum a.F L + a.T.v * lsum a.G L
  dvg : (2 : Int) ^ 30 ∣ a.T.q * lsum a.F L + a.T.r * lsum a.G L
  run : run periodThree (start (lsum mL L) x) (30 * j) =
    ⟨a.y, (a.T.u * lsum a.F L + a.T.v * lsum a.G L) / 2 ^ 30, (a.T.q * lsum a.F L + a.T.r * lsum a.G L) / 2 ^ 30⟩
  cd : lsum mL L ∣ (a.T.u * lsum a.D L + a.T.v * lsum a.E L) * x - (a.T.u * lsum a.F L + a.T.v * lsum a.G L) * e0
  ce : lsum mL L ∣ (a.T.q * lsum a.D L + a.T.r * lsum a.E L) * x - (a.T.q * lsum a.F L + a.T.r * lsum a.G L) * e0
  bf : |lsum a.F L| ≤ lsum mL L ∧ |lsum a.G L| ≤ lsum mL L
  bd : |lsum a.D L| ≤ (j + 1) * lsum mL L ∧ |lsum a.E L| ≤ (j + 1) * lsum mL L

theorem drop30 (j : Nat) : periodThree.drop (30 * j) = periodThree := by
  funext k; simp only [VG.Proof.Divstep.Periodic.Rule.drop, periodThree, show (30 * j + k) % 3 = k % 3 by omega]

/-- The low two limbs decide the low limb after the matrix. -/
theorem low2 (u v : Int) {F G : Nat → Int} {L : Nat} (hL : 3 ≤ L) :
    (u * lsum F L + v * lsum G L) / 2 ^ 30 % 2 ^ 30 =
      (u * (F 0 + 2 ^ 30 * F 1) + v * (G 0 + 2 ^ 30 * G 1)) / 2 ^ 30 % 2 ^ 30 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  rw [lsum_shift F, lsum_shift (fun t => F (t + 1)), lsum_shift G, lsum_shift (fun t => G (t + 1))]
  have e : u * (F 0 + 2 ^ 30 * (F (0 + 1) + 2 ^ 30 * lsum (fun t => F (t + 1 + 1)) n)) +
      v * (G 0 + 2 ^ 30 * (G (0 + 1) + 2 ^ 30 * lsum (fun t => G (t + 1 + 1)) n)) =
      (u * (F 0 + 2 ^ 30 * F 1) + v * (G 0 + 2 ^ 30 * G 1)) +
        (u * lsum (fun t => F (t + 1 + 1)) n + v * lsum (fun t => G (t + 1 + 1)) n) * 2 ^ 30 * 2 ^ 30 := by ring
  rw [e, Int.add_mul_ediv_right _ _ (by decide), Int.add_mul_emod_self_right]

theorem f0_eq {P : Pass} (hL : 3 ≤ P.L) : f0Of P = (P.u * lsum P.F P.L + P.v * lsum P.G P.L) / 2 ^ 30 % 2 ^ 30 := by
  rw [low2 _ _ hL]; rfl
theorem g0_eq {P : Pass} (hL : 3 ≤ P.L) : g0Of P = (P.q * lsum P.F P.L + P.r * lsum P.G P.L) / 2 ^ 30 % 2 ^ 30 := by
  rw [low2 _ _ hL]; rfl

/-- The group's low rows agree with the real ones modulo `2^30`. -/
theorem gstart_cong {y fr gr f0 g0 : Int} (hf : f0 = fr % 2 ^ 30) (hg : g0 = gr % 2 ^ 30) :
    VG.Proof.Divstep.Periodic.State.Cong 30 ⟨y, fr, gr⟩ (gstart y f0 g0) := by
  refine ⟨rfl, ?_, ?_⟩
  · show (2 : Int) ^ 30 ∣ fr - f0
    rw [hf]; exact Int.dvd_self_sub_emod
  · show (2 : Int) ^ 30 ∣ gr - (g0 + 2 ^ 61)
    rw [hg, show gr - (gr % 2 ^ 30 + 2 ^ 61) = (gr - gr % 2 ^ 30) - 2 ^ 30 * 2 ^ 31 by ring]
    exact Int.dvd_sub Int.dvd_self_sub_emod (Int.dvd_mul_right _ _)

theorem lsum_digit0 (F : Nat → Int) {L : Nat} (hL : 1 ≤ L) : ∃ R, lsum F L = F 0 + 2 ^ 30 * R := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact ⟨_, lsum_shift F n⟩

/-- An odd `M` that divides `2^n X` divides `X`. -/
theorem odd_dvd {M X : Int} (h : M % 2 = 1) (n : Nat) (hd : M ∣ 2 ^ n * X) : M ∣ X := by
  induction n generalizing X with
  | zero => simpa using hd
  | succ n ih =>
    apply ih
    obtain ⟨k, hk⟩ := hd
    obtain ⟨h2, e⟩ : ∃ h2, M + 1 = 2 * h2 := ⟨(M + 1) / 2, by omega⟩
    refine ⟨h2 * k - 2 ^ n * X, ?_⟩
    linear_combination h2 * hk + (2 : Int) ^ n * X * e

/-- `u d + v e + k m` is a multiple of `2^30` when `k = (u d₀ + v e₀) minv mod 2^30`. -/
theorem kd_dvd {u v dv ev D0 E0 M : Int} {minv : Nat} (hd : ∃ R, dv = D0 + 2 ^ 30 * R) (he : ∃ R, ev = E0 + 2 ^ 30 * R)
    (hm : (minv * M + 1) % 2 ^ 30 = 0) :
    (2 : Int) ^ 30 ∣ u * dv + v * ev + (u * D0 + v * E0) * minv % 2 ^ 30 * M := by
  obtain ⟨R, rfl⟩ := hd
  obtain ⟨S, rfl⟩ := he
  set A := u * D0 + v * E0
  have h1 := Int.emod_add_ediv_mul (A * minv) (2 ^ 30)
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hm
  refine ⟨u * R + v * S + c * A - (A * minv / 2 ^ 30) * M, ?_⟩
  linear_combination M * h1 + A * hc


theorem limbs_next (p : Nat → Int) {L : Nat} (hL : 1 ≤ L)
    (hv : |lsum (nextLimb p L) L| ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29) : Limbs L (nextLimb p L) := by
  have dig : ∀ t, t + 1 < L → 0 ≤ nextLimb p L t ∧ nextLimb p L t < 2 ^ 30 := fun t ht => by
    simp only [nextLimb, ht, ↓reduceIte]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  refine ⟨dig, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have := top_limb (f := nextLimb p (n + 1)) (n := n) (fun t ht => dig t (by omega)) (by simpa using hv)
  simp only [Nat.add_sub_cancel]
  omega

theorem div_bound {X B : Int} (hd : (2 : Int) ^ 30 ∣ X) (hX : |X| ≤ 2 ^ 30 * B) : |X / 2 ^ 30| ≤ B := by
  obtain ⟨k, rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left _ (by decide)]
  rw [abs_mul, abs_of_pos (show (0 : Int) < 2 ^ 30 by decide)] at hX
  exact le_of_mul_le_mul_left hX (by decide)

open VG.Proof.Divstep.Periodic (run_cong run_add run_odd) in
theorem next_good {B : Addr} {L : Nat} {mL : Nat → Int} {minv : Nat} {x e0 : Int} {j : Nat} {a : Abs}
    (hM : Modulus L mL minv) (hg : Good L mL x e0 j a)
    (hcap : (j + 2) * lsum mL L ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29) :
    Good L mL x e0 (j + 1) (nextAbs B L mL minv a) := by
  set P := passOf B L mL minv a with hPdef
  set M := lsum mL L
  set fv := lsum a.F L
  set gv := lsum a.G L
  set dv := lsum a.D L
  set ev := lsum a.E L
  obtain ⟨⟨lF, lG, lD, lE⟩, rows, dvf, dvg, hrun, cd, ce, ⟨bF, bG⟩, ⟨bD, bE⟩⟩ := hg
  have hL : 4 ≤ L := hM.L4
  have hMpos : 0 < M := by have := hM.odd; have := (lsum_range hM.limbs).1; omega
  -- the real rows after `30 j` steps
  set fr := (a.T.u * fv + a.T.v * gv) / 2 ^ 30
  set gr := (a.T.q * fv + a.T.r * gv) / 2 ^ 30
  have hS0 : run periodThree (start M x) (30 * j) = ⟨a.y, fr, gr⟩ := hrun
  have hodd : fr % 2 = 1 := by
    have := run_odd periodThree (start M x) hM.odd (30 * j); rwa [hS0] at this
  -- the group's start agrees with them modulo 2^30
  have hPL : 3 ≤ P.L := show 3 ≤ L by omega
  have hc := gstart_cong (y := a.y) (f0_eq (P := P) hPL) (g0_eq (P := P) hPL)
  obtain ⟨hc30, hmat⟩ := run_cong periodThree 30 0 hc hodd
  set T' := gT P a.y
  have hmat' : mat periodThree ⟨a.y, fr, gr⟩ 30 = T' := hmat
  have hy' : (run periodThree ⟨a.y, fr, gr⟩ 30).y = (gS P a.y).y := hc30.1
  obtain ⟨sf, sg⟩ := mat_spec periodThree ⟨a.y, fr, gr⟩ hodd 30
  rw [hmat'] at sf sg
  -- the values the pass writes
  have pF : lsum P.pF L = a.T.u * fv + a.T.v * gv := lsum_lin2 _ _ _ _ _
  have pG : lsum P.pG L = a.T.q * fv + a.T.r * gv := lsum_lin2 _ _ _ _ _
  have pD : lsum P.pD L = a.T.u * dv + a.T.v * ev + P.kd * M := lsum_lin3 _ _ _ _ _ _ _
  have pE : lsum P.pE L = a.T.q * dv + a.T.r * ev + P.ke * M := lsum_lin3 _ _ _ _ _ _ _
  have dD : (2 : Int) ^ 30 ∣ lsum P.pD L := by
    rw [pD]; exact kd_dvd (lsum_digit0 a.D (by omega)) (lsum_digit0 a.E (by omega)) hM.minv
  have dE : (2 : Int) ^ 30 ∣ lsum P.pE L := by
    rw [pE]; exact kd_dvd (lsum_digit0 a.D (by omega)) (lsum_digit0 a.E (by omega)) hM.minv
  have vF : lsum (nextLimb P.pF L) L = fr := by rw [next_val _ (by omega) (by rw [pF]; exact dvf), pF]
  have vG : lsum (nextLimb P.pG L) L = gr := by rw [next_val _ (by omega) (by rw [pG]; exact dvg), pG]
  have vD : lsum (nextLimb P.pD L) L = lsum P.pD L / 2 ^ 30 := next_val _ (by omega) dD
  have vE : lsum (nextLimb P.pE L) L = lsum P.pE L / 2 ^ 30 := next_val _ (by omega) dE
  -- bounds
  obtain ⟨r1, r2⟩ := rows
  have kd0 : 0 ≤ P.kd ∧ P.kd < 2 ^ 30 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have ke0 : 0 ≤ P.ke ∧ P.ke < 2 ^ 30 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have bfr : |fr| ≤ M := div_bound dvf ((abs_lin_le bF bG).trans (mul_le_mul_of_nonneg_right r1 hMpos.le))
  have bgr : |gr| ≤ M := div_bound dvg ((abs_lin_le bF bG).trans (mul_le_mul_of_nonneg_right r2 hMpos.le))
  have bdr : |lsum P.pD L / 2 ^ 30| ≤ (j + 2) * M := by
    refine div_bound dD ?_
    rw [pD]
    have h1 := abs_lin_le (u := a.T.u) (v := a.T.v) bD bE
    have h2 : |P.kd * M| ≤ 2 ^ 30 * M := by
      rw [abs_mul, abs_of_nonneg kd0.1, abs_of_pos hMpos]; exact mul_le_mul_of_nonneg_right kd0.2.le hMpos.le
    calc |a.T.u * dv + a.T.v * ev + P.kd * M| ≤ |a.T.u * dv + a.T.v * ev| + |P.kd * M| := abs_add_le _ _
      _ ≤ (|a.T.u| + |a.T.v|) * ((j + 1) * M) + 2 ^ 30 * M := add_le_add h1 h2
      _ ≤ 2 ^ 30 * ((j + 1) * M) + 2 ^ 30 * M :=
        add_le_add (mul_le_mul_of_nonneg_right r1 (mul_nonneg (show (0 : Int) ≤ (j : Int) + 1 by omega) hMpos.le)) le_rfl
      _ = 2 ^ 30 * ((j + 2) * M) := by ring
  have ber : |lsum P.pE L / 2 ^ 30| ≤ (j + 2) * M := by
    refine div_bound dE ?_
    rw [pE]
    have h1 := abs_lin_le (u := a.T.q) (v := a.T.r) bD bE
    have h2 : |P.ke * M| ≤ 2 ^ 30 * M := by
      rw [abs_mul, abs_of_nonneg ke0.1, abs_of_pos hMpos]; exact mul_le_mul_of_nonneg_right ke0.2.le hMpos.le
    calc |a.T.q * dv + a.T.r * ev + P.ke * M| ≤ |a.T.q * dv + a.T.r * ev| + |P.ke * M| := abs_add_le _ _
      _ ≤ (|a.T.q| + |a.T.r|) * ((j + 1) * M) + 2 ^ 30 * M := add_le_add h1 h2
      _ ≤ 2 ^ 30 * ((j + 1) * M) + 2 ^ 30 * M :=
        add_le_add (mul_le_mul_of_nonneg_right r2 (mul_nonneg (show (0 : Int) ≤ (j : Int) + 1 by omega) hMpos.le)) le_rfl
      _ = 2 ^ 30 * ((j + 2) * M) := by ring
  have cap : ∀ X : Int, |X| ≤ (j + 2) * M → |X| ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29 := fun X h => h.trans hcap
  have capM : ∀ X : Int, |X| ≤ M → |X| ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29 := fun X h =>
    cap X (h.trans (le_mul_of_one_le_left hMpos.le (by omega)))
  -- the congruences
  have cD : M ∣ lsum P.pD L / 2 ^ 30 * x - fr * e0 := by
    apply odd_dvd hM.odd 30
    obtain ⟨k, hk⟩ := dD
    obtain ⟨c1, hc1⟩ := cd
    obtain ⟨c2, hc2⟩ := dvf
    rw [hk, Int.mul_ediv_cancel_left _ (by decide)]
    show M ∣ 2 ^ 30 * (k * x - (a.T.u * fv + a.T.v * gv) / 2 ^ 30 * e0)
    rw [hc2, Int.mul_ediv_cancel_left _ (by decide)]
    refine ⟨c1 + P.kd * x, ?_⟩
    rw [pD] at hk
    linear_combination x * hk.symm + hc1 - e0 * hc2.symm
  have cE : M ∣ lsum P.pE L / 2 ^ 30 * x - gr * e0 := by
    apply odd_dvd hM.odd 30
    obtain ⟨k, hk⟩ := dE
    obtain ⟨c1, hc1⟩ := ce
    obtain ⟨c2, hc2⟩ := dvg
    rw [hk, Int.mul_ediv_cancel_left _ (by decide)]
    show M ∣ 2 ^ 30 * (k * x - (a.T.q * fv + a.T.r * gv) / 2 ^ 30 * e0)
    rw [hc2, Int.mul_ediv_cancel_left _ (by decide)]
    refine ⟨c1 + P.ke * x, ?_⟩
    rw [pE] at hk
    linear_combination x * hk.symm + hc1 - e0 * hc2.symm
  -- the next group's input
  show Good L mL x e0 (j + 1) ⟨nextLimb P.pF L, nextLimb P.pG L, nextLimb P.pD L, nextLimb P.pE L, T', (gS P a.y).y⟩
  have hrun' : run periodThree (start M x) (30 * (j + 1)) = run periodThree ⟨a.y, fr, gr⟩ 30 := by
    rw [show 30 * (j + 1) = 30 * j + 30 by ring, run_add, drop30, hS0]
  obtain ⟨cs, sf'⟩ : ∃ c, T'.u * fr + T'.v * gr = 2 ^ 30 * c := ⟨_, sf.symm⟩
  obtain ⟨cs', sg'⟩ : ∃ c, T'.q * fr + T'.r * gr = 2 ^ 30 * c := ⟨_, sg.symm⟩
  refine ⟨⟨limbs_next _ (by omega) (by rw [vF]; exact capM _ bfr), limbs_next _ (by omega) (by rw [vG]; exact capM _ bgr),
    limbs_next _ (by omega) (by rw [vD]; exact cap _ bdr), limbs_next _ (by omega) (by rw [vE]; exact cap _ ber)⟩,
    mat_rowsLe _ _ 30, ?_, ?_, ?_, ?_, ?_, ⟨by rw [vF]; exact bfr, by rw [vG]; exact bgr⟩,
    ⟨by rw [vD]; push_cast; exact bdr, by rw [vE]; push_cast; exact ber⟩⟩
  · rw [vF, vG]; exact ⟨cs, sf'⟩
  · rw [vF, vG]; exact ⟨cs', sg'⟩
  · rw [hrun', vF, vG, sf', sg', Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      ← hy']
    have e1 : (run periodThree ⟨a.y, fr, gr⟩ 30).f = cs := by
      have := sf.trans sf'; exact (Int.eq_of_mul_eq_mul_left (by decide) this)
    have e2 : (run periodThree ⟨a.y, fr, gr⟩ 30).g = cs' := by
      have := sg.trans sg'; exact (Int.eq_of_mul_eq_mul_left (by decide) this)
    rw [← e1, ← e2]
  · rw [vD, vE, vF, vG]
    obtain ⟨c1, h1⟩ := cD
    obtain ⟨c2, h2⟩ := cE
    exact ⟨T'.u * c1 + T'.v * c2, by linear_combination T'.u * h1 + T'.v * h2⟩
  · rw [vD, vE, vF, vG]
    obtain ⟨c1, h1⟩ := cD
    obtain ⟨c2, h2⟩ := cE
    exact ⟨T'.q * c1 + T'.r * c2, by linear_combination T'.q * h1 + T'.r * h2⟩

end VG.Proof.Weierstrass.AArch64.Neon
