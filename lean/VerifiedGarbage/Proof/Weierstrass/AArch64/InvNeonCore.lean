module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonGroup
public import VerifiedGarbage.Proof.Mont.AArch64.Words
import VerifiedGarbage.Proof.Framework.AArch64.Straight
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Const64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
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

-- separate module: the core's loop, which a change to the proof of its entry (`InvNeonEntry`) does not rebuild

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

theorem acc_bound {p : Nat → Int} {t : Nat} (h : ∀ i ≤ t, |p i| ≤ 2 ^ 62) : |acc p t| ≤ 2 ^ 62 + 2 ^ 33 := by
  induction t with
  | zero => have := h 0 le_rfl; simp only [acc]; linarith
  | succ t ih =>
    simp only [acc]
    have h1 := h (t + 1) le_rfl
    have ih := ih fun i hi => h i (by omega)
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

/-- Before group `j`: the values in memory are `d, e, f, g` (the rows after
`30 (j - 1)` steps, from `j = 1`), with `d x ≡ f e₀` and `e x ≡ g e₀`
modulo `m`, and the matrix of the last group `T`, which gives the rows after
`30 j` steps; for `x = 0`, `d = 0`. -/
structure Good (L : Nat) (mL : Nat → Int) (x e0 : Int) (j : Nat) (a : Abs) : Prop where
  limbs : Limbs L a.F ∧ Limbs L a.G ∧ Limbs L a.D ∧ Limbs L a.E
  rows : a.T.RowsLe (2 ^ 30)
  dvf : (2 : Int) ^ 30 ∣ a.T.u * lsum a.F L + a.T.v * lsum a.G L
  dvg : (2 : Int) ^ 30 ∣ a.T.q * lsum a.F L + a.T.r * lsum a.G L
  run : run periodThree (start (lsum mL L) x) (30 * j) =
    ⟨a.y, (a.T.u * lsum a.F L + a.T.v * lsum a.G L) / 2 ^ 30, (a.T.q * lsum a.F L + a.T.r * lsum a.G L) / 2 ^ 30⟩
  rawD : lsum mL L ∣ lsum a.D L * x - lsum a.F L * e0
  rawE : lsum mL L ∣ lsum a.E L * x - lsum a.G L * e0
  prev : ∀ i, j = i + 1 → ∃ y', VG.Proof.Divstep.Periodic.run periodThree (start (lsum mL L) x) (30 * i) =
    ⟨y', lsum a.F L, lsum a.G L⟩
  zero : x = 0 → lsum a.D L = 0 ∧ a.T.v = 0
  ybd : |a.y| ≤ 30 * j
  bf : |lsum a.F L| ≤ lsum mL L ∧ |lsum a.G L| ≤ lsum mL L
  bd : |lsum a.D L| ≤ (j + 1) * lsum mL L ∧ |lsum a.E L| ≤ (j + 1) * lsum mL L

open VG.Proof.Divstep.Periodic (step run) in
/-- A step moves `y` by at most one. -/
theorem run_y_le (s : VG.Proof.Divstep.Periodic.State) (n : Nat) : |(run periodThree s n).y| ≤ |s.y| + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    show |(step _ (run periodThree s n)).y| ≤ _
    unfold step
    have hb : ∀ b : Bool, 0 ≤ VG.Proof.Divstep.Periodic.bit b ∧ VG.Proof.Divstep.Periodic.bit b ≤ 1 := by
      intro b; cases b <;> simp [VG.Proof.Divstep.Periodic.bit]
    have h1 := hb (periodThree n).inc
    have h2 := hb (periodThree n).off
    push_cast
    split_ifs with c1 c2 <;> simp only at * <;> rw [abs_le] at * <;> constructor <;> omega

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

open VG.Proof.Divstep.Periodic (run_cong run_add run_odd run_of_g_zero mat_of_g_zero) in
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
  obtain ⟨⟨lF, lG, lD, lE⟩, rows, dvf, dvg, hrun, rawD, rawE, -, zero, ybd, ⟨bF, bG⟩, ⟨bD, bE⟩⟩ := hg
  have cd : M ∣ (a.T.u * dv + a.T.v * ev) * x - (a.T.u * fv + a.T.v * gv) * e0 := by
    obtain ⟨c1, h1⟩ := rawD; obtain ⟨c2, h2⟩ := rawE
    exact ⟨a.T.u * c1 + a.T.v * c2, by linear_combination a.T.u * h1 + a.T.v * h2⟩
  have ce : M ∣ (a.T.q * dv + a.T.r * ev) * x - (a.T.q * fv + a.T.r * gv) * e0 := by
    obtain ⟨c1, h1⟩ := rawD; obtain ⟨c2, h2⟩ := rawE
    exact ⟨a.T.q * c1 + a.T.r * c2, by linear_combination a.T.q * h1 + a.T.r * h2⟩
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
    mat_rowsLe _ _ 30, ?_, ?_, ?_, by rw [vD, vF]; exact cD, by rw [vE, vG]; exact cE, ?_, ?_, ?_, ⟨by rw [vF]; exact bfr, by rw [vG]; exact bgr⟩,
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
  · intro i hi; obtain rfl : i = j := by omega
    exact ⟨a.y, by rw [vF, vG]; exact hS0⟩
  · intro hx
    have hg0 : gr = 0 := by
      have := (run_of_g_zero periodThree (start M x) (Nat.zero_le (30 * j)) (by simp [run, start, hx])).1
      rwa [hS0] at this
    obtain ⟨hd0, hv0⟩ := zero hx
    replace hd0 : dv = 0 := hd0
    have hD0 : a.D 0 = 0 := by
      obtain ⟨R, hR⟩ := lsum_digit0 a.D (L := L) (by omega)
      have := lD.1 0 (by omega); omega
    have hkd : P.kd = 0 := by
      show (a.T.u * a.D 0 + a.T.v * a.E 0) * minv % 2 ^ 30 = 0
      rw [hD0, hv0]; simp
    refine ⟨?_, ?_⟩
    · rw [vD, pD]; show (a.T.u * dv + a.T.v * ev + P.kd * M) / 2 ^ 30 = 0
      rw [hd0, hv0, hkd]; simp
    · have e := mat_of_g_zero periodThree ⟨a.y, fr, gr⟩ hg0 30
      rw [hmat'] at e
      show T'.v = 0
      rw [e]
  · have h1 := run_y_le ⟨a.y, fr, gr⟩ 30
    rw [hy'] at h1
    change |(gS P a.y).y| ≤ |a.y| + 30 at h1
    dsimp only
    push_cast; linarith

/-! ## The core's loop -/

theorem limb_range {L : Nat} {F : Nat → Int} (h : Limbs L F) {t : Nat} (ht : t < L) :
    -2 ^ 31 ≤ F t ∧ F t < 2 ^ 31 := by
  by_cases h1 : t + 1 < L
  · have := h.1 t h1; constructor <;> omega
  · obtain rfl : t = L - 1 := by omega
    exact h.2

theorem limb_abs {L : Nat} {F : Nat → Int} (h : Limbs L F) {t : Nat} (ht : t < L) : |F t| ≤ 2 ^ 31 := by
  have := limb_range h ht; rw [abs_le]; constructor <;> omega

theorem rows_abs {T : Mat} (h : T.RowsLe (2 ^ 30)) :
    |T.u| ≤ 2 ^ 30 ∧ |T.v| ≤ 2 ^ 30 ∧ |T.q| ≤ 2 ^ 30 ∧ |T.r| ≤ 2 ^ 30 := by
  obtain ⟨h1, h2⟩ := h
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem lin_bound {u v a b : Int} (hu : |u| + |v| ≤ 2 ^ 30) (ha : |a| ≤ 2 ^ 31) (hb : |b| ≤ 2 ^ 31) :
    |u * a + v * b| ≤ 2 ^ 61 := by
  have := abs_lin_le (u := u) (v := v) ha hb
  have := mul_le_mul_of_nonneg_right hu (show (0 : Int) ≤ 2 ^ 31 by norm_num)
  linarith

theorem km_bound {k m : Int} (hk : 0 ≤ k ∧ k < 2 ^ 30) (hm : 0 ≤ m ∧ m < 2 ^ 30) : |k * m| ≤ 2 ^ 60 := by
  rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg hm.1]
  have := mul_le_mul hk.2.le hm.2.le hm.1 (by norm_num); linarith

/-- A group's pass is in range. -/
theorem passOk_of_good {B : Addr} {L : Nat} {mL : Nat → Int} {minv : Nat} {x e0 : Int} {j : Nat} {a : Abs}
    (hM : Modulus L mL minv) (hg : Good L mL x e0 j a) (hL : L % 4 = 0) (hL' : L ≤ 2 ^ 20) :
    PassOk (passOf B L mL minv a) := by
  obtain ⟨lF, lG, lD, lE⟩ := hg.limbs
  obtain ⟨r1, r2⟩ := hg.rows
  have kd0 : 0 ≤ (passOf B L mL minv a).kd ∧ (passOf B L mL minv a).kd < 2 ^ 30 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have ke0 : 0 ≤ (passOf B L mL minv a).ke ∧ (passOf B L mL minv a).ke < 2 ^ 30 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  refine ⟨fun t ht x hx => ?_, hM.limbs, fun t ht p hp => ?_, hL, show 16 * (L + 2 + L / 4) ≤ 2 ^ 64 by have : L ≤ 1048576 := hL'; rw [show (2 : Nat) ^ 64 = 18446744073709551616 by norm_num]; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact limb_range lF ht
    · exact limb_range lG ht
    · exact limb_range lD ht
    · exact limb_range lE ht
  · suffices h : |acc p t| ≤ 2 ^ 62 + 2 ^ 33 by rw [abs_le] at h; constructor <;> omega
    refine acc_bound fun i hi => ?_
    have hiL : i < L := by have : t < L := ht; omega
    have aF := limb_abs lF hiL; have aG := limb_abs lG hiL
    have aD := limb_abs lD hiL; have aE := limb_abs lE hiL
    have hm := hM.limbs i hiL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have := lin_bound r1 aF aG; exact this.trans (by norm_num)
    · have := lin_bound r2 aF aG; exact this.trans (by norm_num)
    · have h1 := lin_bound r1 aD aE; have h2 := km_bound kd0 hm
      show |a.T.u * a.D i + a.T.v * a.E i + _ * mL i| ≤ _
      exact (abs_add_le _ _).trans (by linarith)
    · have h1 := lin_bound r2 aD aE; have h2 := km_bound ke0 hm
      show |a.T.q * a.D i + a.T.r * a.E i + _ * mL i| ≤ _
      exact (abs_add_le _ _).trans (by linarith)

theorem nextAbs_y (B : Addr) (L : Nat) (mL : Nat → Int) (minv : Nat) (a : Abs) :
    (nextAbs B L mL minv a).y = (gS (passOf B L mL minv a) a.y).y := by
  unfold nextAbs; dsimp only

theorem nextAbs_T (B : Addr) (L : Nat) (mL : Nat → Int) (minv : Nat) (a : Abs) :
    (nextAbs B L mL minv a).T = gT (passOf B L mL minv a) a.y := by
  unfold nextAbs; dsimp only

/-- Before group `j` of the core, from `s0`. -/
def CoreInv (B : Addr) (L : Nat) (mL : Nat → Int) (minv : Nat) (x e0 : Int) (lo count : Nat) (s0 : State)
    (j : Nat) (t : State) : Prop :=
  ∃ a, Good L mL x e0 j a ∧ GIn (passOf B L mL minv a) lo minv t ∧ t.gpr .x4 = word (-a.y) ∧
    t.gpr .x2 = BitVec.ofNat 64 (count - j) ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧ t.sp = s0.sp ∧
    t.v .v30 = s0.v .v30 ∧ (∀ r, r ∉ groupClob → t.gpr r = s0.gpr r) ∧ SlotFrame B L s0.mem t.mem

open VG.Proof.Divstep.Periodic (run_odd) in
/-- One group of the core. -/
theorem group_step {B : Addr} {L : Nat} {mL : Nat → Int} {minv : Nat} {x e0 : Int} {lo mo count c j : Nat}
    {s0 t : State} (hM : Modulus L mL minv) (hmo : mo = lo + 16 * (L + 1)) (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    (hL : L = 4 * c + 4) (hcount : count ≤ 2 ^ 20) (hj : j + 1 ≤ count)
    (hcap : (count + 1) * lsum mL L ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29)
    (h : CoreInv B L mL minv x e0 lo count s0 j t) :
    WP isa (group lo mo c) t (CoreInv B L mL minv x e0 lo count s0 (j + 1)) := by
  obtain ⟨a, hg, hin, hy, hx2, hrd, hwr, hsp, hv30, hfr, hfm⟩ := h
  set P := passOf B L mL minv a with hPdef
  have hPL : P.L = L := rfl
  have hP := passOk_of_good (B := B) hM hg (by omega) (by omega)
  have hMpos : 0 < lsum mL L := by have := hM.odd; have := (lsum_range hM.limbs).1; omega
  have hodd : f0Of P % 2 = 1 := by
    rw [f0_eq (by rw [hPL]; omega)]
    have := run_odd periodThree (start (lsum mL L) x) hM.odd (30 * j)
    rw [hg.run] at this
    exact (by simp only at this; omega : ((a.T.u * lsum a.F L + a.T.v * lsum a.G L) / 2 ^ 30 % 2 ^ 30) % 2 = 1)
  have hyb : |a.y| + 30 < 2 ^ 62 := by
    have := hg.ybd
    have : (j : Int) < 2 ^ 20 := by exact_mod_cast (show j < 2 ^ 20 by omega)
    linarith
  refine WP.mono (group_ok hP hin (by rw [hPL]; exact hmo) hc1 hc4 (by rw [hPL]; exact hL) hy hyb hodd)
    fun u hu => ?_
  have hg' := next_good (B := B) (minv := minv) hM hg
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 2 ≤ count + 1 by omega)) hMpos.le).trans hcap)
  refine ⟨_, hg', ?_, by rw [nextAbs_y]; exact hu.x4, ?_, hu.rd.trans hrd, hu.wr.trans hwr, hu.sp.trans hsp, hu.v30.trans hv30,
    fun r hr => (hu.frame r hr).trans (hfr r hr), hfm.trans hu.slots⟩
  · obtain ⟨⟨lF, lG, lD, lE⟩, rows, -⟩ := hg'
    obtain ⟨ru, rv, rq, rr⟩ := rows_abs rows
    refine ⟨?_, fun i hi => ?_, hu.mods, by rw [hu.x12]; show _ = word (nextAbs B L mL minv a).T.u; rw [nextAbs_T],
      by rw [hu.x13]; show _ = word (nextAbs B L mL minv a).T.v; rw [nextAbs_T],
      by rw [hu.x14]; show _ = word (nextAbs B L mL minv a).T.q; rw [nextAbs_T],
      by rw [hu.x15]; show _ = word (nextAbs B L mL minv a).T.r; rw [nextAbs_T], ?_, rfl, rfl, hu.v25, hu.v31,
      by rw [hu.v30]; exact hin.v30, ?_, hin.L4, ?_, hin.align⟩
    · rw [hu.x0]; exact hin.base
    · have eF : (passOf B L mL minv (nextAbs B L mL minv a)).F = nextLimb P.pF L := rfl
      have eG : (passOf B L mL minv (nextAbs B L mL minv a)).G = nextLimb P.pG L := rfl
      have eD : (passOf B L mL minv (nextAbs B L mL minv a)).D = nextLimb P.pD L := rfl
      have eE : (passOf B L mL minv (nextAbs B L mL minv a)).E = nextLimb P.pE L := rfl
      rw [eF, eG, eD, eE]
      by_cases h1 : i + 1 < L
      · refine (hu.low (i + 1) h1).trans ?_
        simp only [nextLimb, h1, ↓reduceIte]
        rfl
      · obtain rfl : i = L - 1 := by have : i < L := hi; omega
        have := hu.top
        rw [hPL] at this
        rw [show L - 1 + 1 = L by omega]
        refine this.trans ?_
        simp only [nextLimb, show ¬ (L - 1 + 1 < L) by omega, ↓reduceIte]
        rfl
    · show ∀ z ∈ [(nextAbs B L mL minv a).T.u, (nextAbs B L mL minv a).T.v, (nextAbs B L mL minv a).T.q,
        (nextAbs B L mL minv a).T.r], -2 ^ 31 ≤ z ∧ z < 2 ^ 31
      generalize (nextAbs B L mL minv a).T = T' at ru rv rq rr ⊢
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [abs_le] at ru rv rq rr
      rcases hz with rfl | rfl | rfl | rfl <;> constructor <;> omega
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      have hL4 := hM.L4
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨(lF.1 0 (by omega)).1, (lF.1 0 (by omega)).2⟩
      · exact lF.1 1 (by omega)
      · exact lG.1 0 (by omega)
      · exact lG.1 1 (by omega)
    · rw [hu.wr]; exact hin.regions
  · rw [hu.x2, hx2, show count - j = count - (j + 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The core's groups. -/
theorem core_loop {B : Addr} {L : Nat} {mL : Nat → Int} {minv : Nat} {x e0 : Int} {lo mo count c : Nat}
    {s0 t : State} (hM : Modulus L mL minv) (hmo : mo = lo + 16 * (L + 1)) (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    (hL : L = 4 * c + 4) (hcount : count ≤ 2 ^ 20) (h1 : 1 ≤ count)
    (hcap : (count + 1) * lsum mL L ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29)
    (h : CoreInv B L mL minv x e0 lo count s0 0 t) :
    WP isa (.loop (group lo mo c) (.nonzero .x .x2)) t (CoreInv B L mL minv x e0 lo count s0 count) := by
  have W := WP.chunk_loop (M := isa) (I := CoreInv B L mL minv x e0 lo count s0) (n := count) (N := 1) (k := 0)
    (body := group lo mo c) (cond := Cond.nonzero .x .x2) (by decide) (by omega) h
    (fun k u hk hu => group_step hM hmo hc1 hc4 hL hcount hk hcap hu)
    (fun k u hk hu => by
      obtain ⟨-, -, -, -, hx2, -⟩ := hu
      have e : isa.eval (.nonzero .x .x2) u = some (decide (count - k ≠ 0)) := by
        show some (u.read .x .x2 != 0) = _
        rw [VG.AArch64.Straight.read_x, hx2]
        congr 1
        by_cases h0 : count - k = 0
        · simp [h0]
        · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
          intro h1
          have e1 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at e1
          rw [Nat.mod_eq_of_lt (by omega)] at e1
          omega
      refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> rw [e] <;> simp <;> omega)
  refine WP.mono W fun u ⟨j, hj, hj', hu⟩ => ?_
  obtain rfl : j = count := by omega
  exact hu

/-! ## The setup and the whole core -/

theorem vword_setLane64 (v : BitVec 128) (w : BitVec 64) : vword (setLane v 64 0 w) 0 = w.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h1 : b < 128 := by omega
  have h2 : b < 64 := by omega
  simp only [vword, setLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.mul_zero,
    Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.shiftLeft_zero,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h1, h2, Bool.not_true, Bool.and_false, Bool.false_or]

theorem setup_tail (s : State) :
    WP isa (.block ([.vop (.moviB .v25 0x55),
    .movz .w .x7 0xffff 0, .movk .w .x7 0x3fff 1, .vop (.dup .s4 .v31 .x7),
    .movZr .x4, .movz .x .x12 0x4000 1, .movZr .x13, .movZr .x14, .mov .x15 .x12] : List Instr)) s (fun t =>
      t.gpr .x4 = word 0 ∧ t.gpr .x12 = word (2 ^ 30) ∧ t.gpr .x13 = word 0 ∧ t.gpr .x14 = word 0 ∧
      t.gpr .x15 = word (2 ^ 30) ∧ t.v .v25 = V128 ∧
      t.v .v31 = ofVWords 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 ∧
      (∀ r, r ≠ .x4 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → t.gpr r = s.gpr r) ∧
      (∀ w, w ≠ .v25 → w ≠ .v31 → t.v w = s.v w) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, State.read, ↓reduceIte, Nat.reduceLT,
    reduceCtorEq, Option.some.injEq, exists_eq_left', Option.map_some, Nat.reduceMul,
    RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, RegUpd.v_write, RegUpd.sp_write,
    RegUpd.v_setV, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    Size.bits, BitVec.setWidth_eq, and_true]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun r h4 h7 h12 h13 h14 h15 => ?_, fun w h25 h29 => ?_⟩
  · simp only [h4, h7, h12, h13, h14, h15, ↓reduceIte]
  · simp only [h25, h29, ↓reduceIte]

theorem setup_split (md count : Nat) : setup md count =
    ([.ldr .x .x7 .x0 md] : List Instr) ++ ([.vop (.ins .d2 .v30 0 .x7)] : List Instr) ++
    VG.Impl.Mont.AArch64.const64 .x2 (BitVec.ofNat 64 count) ++ ([.vop (.moviB .v25 0x55),
    .movz .w .x7 0xffff 0, .movk .w .x7 0x3fff 1, .vop (.dup .s4 .v31 .x7),
    .movZr .x4, .movz .x .x12 0x4000 1, .movZr .x13, .movZr .x14, .mov .x15 .x12] : List Instr) := rfl

theorem ins_ok (s : State) :
    WP isa (.block ([.vop (.ins .d2 .v30 0 .x7)] : List Instr)) s (fun t =>
      vword (t.v .v30) 0 = (s.gpr .x7).setWidth 32 ∧ t.gpr = s.gpr ∧
      (∀ w, w ≠ .v30 → t.v w = s.v w) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, ↓reduceIte, Nat.reduceLT,
    Option.some.injEq, exists_eq_left', Option.map_some,
    RegUpd.v_setV, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, and_true,
    true_and]
  refine ⟨vword_setLane64 _ _, fun w h => ?_⟩
  simp only [h, ↓reduceIte]

/-- The setup: the constants, the counter and the matrix `2^30 I`. -/
theorem setup_ok {s : State} {base : Addr} {size : Nat} (hp : VG.Proof.Mont.AArch64.Ptr s .x0 base size)
    {md : Nat} (hmd : md + 8 ≤ size) (hmd8 : md % 8 = 0) (count : Nat) :
    WP isa (.block (setup md count)) s (fun t =>
      t.gpr .x2 = BitVec.ofNat 64 count ∧
      t.gpr .x4 = word 0 ∧ t.gpr .x12 = word (2 ^ 30) ∧ t.gpr .x13 = word 0 ∧ t.gpr .x14 = word 0 ∧
      t.gpr .x15 = word (2 ^ 30) ∧ t.v .v25 = V128 ∧
      t.v .v31 = ofVWords 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 ∧
      vword (t.v .v30) 0 = BitVec.ofNat 32 (VG.Proof.Mont.word s.mem base md).toNat ∧
      (∀ r, r ∉ groupClob → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  rw [setup_split]
  refine WP.block_append (WP.block_append (WP.block_append ?_))
  refine WP.mono (VG.Proof.Mont.AArch64.ldR_ok hp hmd hmd8 .x7) fun t1 ⟨e1, k1, _⟩ => ?_
  refine WP.mono (ins_ok t1) fun t2 ⟨v2, g2, w2, m2, rd2, wr2, sp2⟩ => ?_
  refine WP.mono (VG.Proof.Mont.AArch64.const64_run t2 .x2 _) fun t3 e3 => ?_
  refine WP.mono (setup_tail t3) fun t4 ⟨x4, x12, x13, x14, x15, v25, v31, g4, w4, m4, rd4, wr4, sp4⟩ => ?_
  subst e3
  simp only [RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write,
    RegUpd.v_write] at g4 w4 m4 rd4 wr4 sp4 ⊢
  refine ⟨?_, x4, x12, x13, x14, x15, v25, v31, ?_, fun r hr => ?_, by rw [m4, m2, k1.mem],
    by rw [rd4, rd2, k1.rd], by rw [wr4, wr2, k1.wr], by rw [sp4, sp2, k1.sp]⟩
  · rw [g4 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
  · rw [w4 .v30 (by decide) (by decide), v2, e1, BitVec.ofNat_toNat]
  · have ne : ∀ r', r' ∈ groupClob → r ≠ r' := fun r' h e => hr (e ▸ h)
    rw [g4 r (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)), g2, k1.gpr r (by simpa using ne _ (show Reg.x7 ∈ groupClob by decide))]
    simp only [ne _ (show Reg.x2 ∈ groupClob by decide), ↓reduceIte]

theorem lsum_zero (L : Nat) : lsum (fun _ => 0) L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [lsum, ih]; simp

/-- The core's input: `f = m`, `g = x`, `d = 0`, `e = e₀`, the matrix `2^30 I`. -/
def abs0 (mL G E : Nat → Int) : Abs := ⟨mL, G, fun _ => 0, E, ⟨2 ^ 30, 0, 0, 2 ^ 30⟩, 0⟩

theorem limbs_of_digits {L : Nat} {F : Nat → Int} (h : ∀ t < L, 0 ≤ F t ∧ F t < 2 ^ 30) (hL : 1 ≤ L) :
    Limbs L F := by
  refine ⟨fun t ht => h t (by omega), ?_⟩
  have := h (L - 1) (by omega); constructor <;> omega

open VG.Proof.Divstep.Periodic (run) in
theorem good0 {L : Nat} {mL G E : Nat → Int} {minv : Nat} (hM : Modulus L mL minv)
    (hG : ∀ t < L, 0 ≤ G t ∧ G t < 2 ^ 30) (hE : ∀ t < L, 0 ≤ E t ∧ E t < 2 ^ 30)
    (hx : lsum G L ≤ lsum mL L) (he : lsum E L ≤ lsum mL L) :
    Good L mL (lsum G L) (lsum E L) 0 (abs0 mL G E) := by
  have hL := hM.L4
  have g0 := (lsum_range hG).1
  have e0 := (lsum_range hE).1
  have m0 := (lsum_range hM.limbs).1
  refine ⟨⟨limbs_of_digits hM.limbs (by omega), limbs_of_digits hG (by omega), ⟨fun _ _ => by simp [abs0], by simp [abs0]⟩,
    limbs_of_digits hE (by omega)⟩, ⟨by simp only [abs0]; decide, by simp only [abs0]; decide⟩, ⟨lsum mL L, by simp [abs0]⟩,
    ⟨lsum G L, by simp [abs0]⟩, ?_, ?_, ⟨0, by simp [abs0]; ring⟩, fun i hi => by omega, fun _ => ?_, by simp [abs0], ?_, ?_⟩
  · simp only [abs0, Nat.mul_zero, zero_mul, add_zero, zero_add]
    rw [Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ^ 30 ≠ 0),
      Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ^ 30 ≠ 0)]
    rfl
  · exact ⟨-lsum E L, by simp only [abs0, lsum_zero]; ring⟩
  · simp [abs0, lsum_zero]
  · simp only [abs0]; exact ⟨by rw [abs_of_nonneg m0], by rw [abs_of_nonneg g0]; exact hx⟩
  · simp only [abs0, lsum_zero, Nat.cast_zero, zero_add, one_mul]
    exact ⟨by simpa using m0, by rw [abs_of_nonneg e0]; exact he⟩


/-- The core: from the entries in memory, `f = m`, `g = x`, `d = 0`, `e = e₀`,
`count` groups. -/
theorem core_ok {B : Addr} {L : Nat} {mL G E : Nat → Int} {minv : Nat} {lo mo count c : Nat} {s : State}
    (hM : Modulus L mL minv) (hG : ∀ t < L, 0 ≤ G t ∧ G t < 2 ^ 30) (hE : ∀ t < L, 0 ≤ E t ∧ E t < 2 ^ 30)
    (hx : lsum G L ≤ lsum mL L) (he : lsum E L ≤ lsum mL L)
    (hmo : mo = lo + 16 * (L + 1)) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hL : L = 4 * c + 4)
    (hcount : count ≤ 2 ^ 20) (h1 : 1 ≤ count) (hcap : (count + 1) * lsum mL L ≤ 2 ^ (30 * (L - 1)) * 2 ^ 29)
    (hbase : B = s.gpr .x0 + BitVec.ofNat 64 lo)
    (hslots : ∀ t < L, s.mem.read (slotA B (t + 1)) 16 = ofLimb (mL t) (G t) 0 (E t) ^^^ V128)
    (hmods : ∀ k, 4 * k < L → s.mem.read (slotA B (L + 1 + k)) 16 =
      ofLimb (mL (4 * k)) (mL (4 * k + 1)) (mL (4 * k + 2)) (mL (4 * k + 3)))
    (hreg : ∀ t < L + 1 + L / 4, InRegions s.wr (slotA B t) 16) (halign : lo % 16 = 0 ∧ lo + 32 < 32768)
    {base : Addr} {size md : Nat} (hp : VG.Proof.Mont.AArch64.Ptr s .x0 base size) (hmd : md + 8 ≤ size)
    (hmd8 : md % 8 = 0) (hminv : minv = (VG.Proof.Mont.word s.mem base md).toNat) :
    WP isa (core lo mo md count c) s (fun u => ∃ a, Good L mL (lsum G L) (lsum E L) count a ∧
      GIn (passOf B L mL minv a) lo minv u ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
      (∀ r, r ∉ groupClob → u.gpr r = s.gpr r) ∧ SlotFrame B L s.mem u.mem) := by
  unfold core
  refine WP.seq_iff.mpr (WP.mono (setup_ok hp hmd hmd8 count) fun t ht => ?_)
  obtain ⟨x2, x4, x12, x13, x14, x15, v25, v31, v30, fr, m, rd, wr, sp⟩ := ht
  rw [← hminv] at v30
  have hL4 := hM.L4
  refine WP.mono (core_loop (s0 := t) hM hmo hc1 hc4 hL hcount h1 hcap
    ⟨abs0 mL G E, good0 hM hG hE hx he, ?_, by rw [x4]; rfl, by rw [x2]; rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, SlotFrame.refl _ _ _⟩)
    fun u ⟨a, hg, hin, _, _, rdu, wru, spu, _, fru, fmu⟩ =>
      ⟨a, hg, hin, rdu.trans rd, wru.trans wr, spu.trans sp, fun r hr => (fru r hr).trans (fr r hr),
        by rw [← m]; exact fmu⟩
  refine ⟨by rw [fr .x0 (by decide)]; exact hbase, fun i hi => by rw [m]; exact hslots i hi,
    fun k hk => by rw [m]; exact hmods k hk, x12, x13, x14, x15, ?_, rfl, rfl, v25, v31, v30, ?_, hL4,
    by rw [wr]; exact hreg, halign⟩
  · intro z hz
    simp only [passOf, abs0, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  · intro z hz
    simp only [passOf, abs0, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hM.limbs 0 (by omega)
    · exact hM.limbs 1 (by omega)
    · exact hG 0 (by omega)
    · exact hG 1 (by omega)

end VG.Proof.Weierstrass.AArch64.Neon
