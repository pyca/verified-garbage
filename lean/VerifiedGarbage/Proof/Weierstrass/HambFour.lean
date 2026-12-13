module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeS
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the comb's arithmetic for two sums of four rounds, which every target's proof of that order (IFMA, AVX2) imports, beside the curves' checks

/-!
# The signed comb of four rounds in two sums, comb `0` first

A target with two accumulators side by side (vectors of two halves) gives
half `h` the rounds `2 + h` and `h`: it sums round `2 + h`'s digits from comb
`0` up (`hLoS`), quadruples the sum, and adds round `h`'s digits from comb `0`
up, so that half `h` holds `A_h = 4 R_{2+h} + R_h` for `R_i` round `i`'s
digits. Then `A₀ + 2 A₁` is every bit's term, `hHi 0` (`hamb4_two`).

The mixed additions are safe. Before the quadrupling the sums, and they less
the next comb's digit, are `Σ_{q<M} g_q 16^q` with `g_q ∈ [-1, 1]` and
`g_0 = ±1` (`hamb4_up1`, `psum_ndvd_top`; for combs from the top down, its
lowest nonzero term, `hamb4_up1T`). After it, they are such sums with
`g_q ∈ [-5, 5]` and `g_0 ∈ {±3, ±4, ±5}`: nonzero, as `16 ∤ g_0`, and below
`16^M / 3 < n` (`hamb4_up2`, `psum_ndvd_low`; from the top down, `hamb4_up2T`).

The last addition, of the two sums, fails where `n ∣ A₀ - 2 A₁`. That
difference is `Σ_q (ε_{4q} - 2 ε_{4q+1} + 4 ε_{4q+2} - 8 ε_{4q+3}) 16^q`,
below `16^M ≤ 2 n` and odd, so `±n`; and it is `5 S + 2 W` for
`S = Σ_q 16^q` and the number `W` whose base-`16` digits are
`b₀ - 2 b₁ + 4 b₂ - 8 b₃`, a different residue mod `16` for each of the 16
values of the bits, so that `W` determines the low `4 M` bits of `B`
(`hW4_inj`): there are two such `B` (`hamb4_bad`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## Sums with a low digit that `2^s` does not divide -/

/-- Digits in `[-K, K]` for `3 K < 2^s`, the lowest not a multiple of `2^s`:
for `2^(M s) < 2 n`, `n` does not divide the sum. -/
theorem psum_ndvd_low {s : Nat} {g : Nat → Int} {K : Int} (hK : 1 ≤ K) (h3 : 3 * K ≤ 2 ^ s - 1)
    (hg : ∀ q, -K ≤ g q ∧ g q ≤ K) (h0 : ¬ (2 ^ s : Int) ∣ g 0) {M n : Nat} (hM : 1 ≤ M)
    (hn : 2 ^ (M * s) < 2 * n) : ¬ (n : Int) ∣ psum s g M := by
  obtain ⟨u1, u2⟩ := psum_bound (s := s) (K := K) (by omega_using [hK]) hg M
  have hn' : (2 : Int) ^ (M * s) < 2 * n := by exact_mod_cast hn
  have hnz : psum s g M ≠ 0 := by
    obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega_using [hM]⟩
    rw [psum_succ']
    intro h
    exact h0 ⟨-psum s (fun x => g (1 + x)) b, by rw [Int.mul_neg]; omega_using [h]⟩
  have hn0 : 0 < n := by omega_using [hn]
  generalize psum s g M = S at u1 u2 hnz
  generalize (2 : Int) ^ (M * s) = P at u1 u2 hn'
  generalize (2 : Int) ^ s = Q at h3 u1 u2
  refine ndvd_of_lt hnz ?_ ?_
  · by_cases hS : 0 ≤ S
    · have m := Int.mul_le_mul_of_nonneg_right h3 hS
      have c : K * (3 * S) ≤ K * (P - 1) := by
        rw [← Int.mul_assoc, Int.mul_comm K 3]; exact Int.le_trans m u1
      have := Int.le_of_mul_le_mul_left c (by omega_using [hK])
      omega_using [this, hn']
    · omega_using [hS, hn0]
  · by_cases hS : 0 ≤ S
    · omega_using [hS, hn0]
    · have m := Int.mul_le_mul_of_nonpos_right h3 (Int.le_of_lt (Int.lt_of_not_ge hS))
      have c : K * (-(P - 1)) ≤ K * (3 * S) := by
        rw [← Int.mul_assoc, Int.mul_comm K 3, Int.mul_neg]; exact Int.le_trans u2 m
      have := Int.le_of_mul_le_mul_left c (by omega_using [hK])
      omega_using [this, hn']

/-! ## The sums from comb `0` up -/

/-- The digits of combs `0` to `j - 1` of round `i`. -/
def hLoS (B t s i j : Nat) : Int := isum (fun c => hDig B t s c i) j

theorem hLoS_succ (B t s i j : Nat) : hLoS B t s i (j + 1) = hLoS B t s i j + hDig B t s j i := rfl

theorem hLoS_round (B t s nc i : Nat) : hLoS B t s i nc = hRound B t s nc i := rfl

theorem hLoS_psum (B t s i : Nat) {M : Nat} : ∀ j, j * t ≤ M →
    hLoS B t s i j = psum s (fun q => if q < j * t then hEps B (q * s + i) else 0) M
  | 0, _ => (psum_zero fun q _ => by rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero q)]).symm
  | j + 1, hj => by
    rw [Nat.succ_mul] at hj
    rw [hLoS_succ, hLoS_psum B t s i (M := M) j (by omega_using [hj]), hDig_rsumN B t s j i hj, ← psum_add]
    refine psum_congr fun q _ => ?_
    rw [Nat.succ_mul]
    by_cases h1 : q < j * t
    · rw [ite_eq_left h1, ite_eq_right (by omega_using [h1]), ite_eq_left (by omega_using [h1]), Int.add_zero]
    · by_cases h2 : q < j * t + t
      · rw [ite_eq_right h1, ite_eq_left ⟨by omega_using [h1], h2⟩, ite_eq_left h2, Int.zero_add]
      · rw [ite_eq_right h1, ite_eq_right (by omega_using [h2]), ite_eq_right h2, Int.add_zero]

variable {B t nc n : Nat}

/-- Before the quadrupling: before comb `j` (`1 ≤ j ≤ nc`) of round `i`, the
sum of combs `0` to `j - 1` is no multiple of `n`, nor (`j < nc`) is it less
comb `j`'s digit. -/
theorem hamb4_up1 {s : Nat} (hs : 2 ≤ s) (ht : 1 ≤ t) (hn : 2 ^ (nc * t * s) < 2 * n) (i : Nat) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ nc) :
    ¬ (n : Int) ∣ hLoS B t s i j ∧ (j < nc → ¬ (n : Int) ∣ (hLoS B t s i j - hDig B t s j i)) := by
  have hjt : j * t ≤ nc * t := Nat.mul_le_mul_right t hj
  have h0t : 0 < j * t := Nat.mul_pos hj1 ht
  refine ⟨?_, fun hjn => ?_⟩
  · rw [hLoS_psum B t s i j hjt]
    refine psum_ndvd_top hs (a := 0) (fun q => ?_) (fun q hq => absurd hq (Nat.not_lt_zero q))
      (by rw [ite_eq_left h0t]; exact hEps_pm _ _) (by omega_using [h0t, hjt]) hn
    split
    · rcases hEps_pm B (q * s + i) with h | h <;> rw [h] <;> decide
    · decide
  · have hjt' : j * t + t ≤ nc * t := by
      have := Nat.mul_le_mul_right t hjn; rw [Nat.succ_mul] at this; exact this
    rw [hLoS_psum B t s i j hjt, hDig_rsumN B t s j i hjt', Int.sub_eq_add_neg, ← psum_neg, ← psum_add]
    refine psum_ndvd_top hs (a := 0) (fun q => pm_bound (hEps_pm _ _) (hEps_pm _ _) fun ⟨a, b⟩ => by omega_using [a, b.1])
      (fun q hq => absurd hq (Nat.not_lt_zero q)) ?_ (by omega_using [h0t, hjt]) hn
    rw [ite_eq_left h0t, ite_eq_right (by omega_using [h0t]), Int.neg_zero, Int.add_zero]
    exact hEps_pm _ _

/-- `4 ε + x`, for a sign `ε` and `x ∈ [-1, 1]`, is in `[-5, 5]` and no multiple of `16`. -/
theorem four_eps {e x : Int} (he : e = 1 ∨ e = -1) (hx : -1 ≤ x ∧ x ≤ 1) :
    (-5 ≤ 4 * e + x ∧ 4 * e + x ≤ 5) ∧ ¬ (2 ^ 4 : Int) ∣ 4 * e + x := by
  refine ⟨by omega_using [he, hx], fun ⟨c, hc⟩ => ?_⟩
  rw [show (2 : Int) ^ 4 = 16 from rfl] at hc
  omega_using [he, hx, hc]

/-- After the quadrupling: before comb `j` (`j ≤ nc`) of round `i₀`, four
times round `i₁`'s digits and the sum of combs `0` to `j - 1` of round `i₀` is
no multiple of `n`, nor (`j < nc`) is it less comb `j`'s digit. -/
theorem hamb4_up2 (ht : 1 ≤ t) (hnc : 1 ≤ nc) (hn : 2 ^ (nc * t * 4) < 2 * n) (i₁ i₀ : Nat) {j : Nat} (hj : j ≤ nc) :
    ¬ (n : Int) ∣ (4 * hRound B t 4 nc i₁ + hLoS B t 4 i₀ j) ∧
      (j < nc → ¬ (n : Int) ∣ (4 * hRound B t 4 nc i₁ + hLoS B t 4 i₀ j - hDig B t 4 j i₀)) := by
  have hjt : j * t ≤ nc * t := Nat.mul_le_mul_right t hj
  have hM : 1 ≤ nc * t := Nat.mul_pos hnc ht
  rw [hRound_rsum, hLoS_psum B t 4 i₀ j hjt, ← psum_mul, ← psum_add]
  refine ⟨psum_ndvd_low (K := 5) (by decide) (by decide) (fun q => (four_eps (hEps_pm _ _) ?_).1)
    (four_eps (hEps_pm _ _) ?_).2 hM hn, fun hjn => ?_⟩
  · split
    · rcases hEps_pm B (q * 4 + i₀) with h | h <;> rw [h] <;> decide
    · decide
  · split
    · rcases hEps_pm B (0 * 4 + i₀) with h | h <;> rw [h] <;> decide
    · decide
  · have hjt' : j * t + t ≤ nc * t := by
      have := Nat.mul_le_mul_right t hjn; rw [Nat.succ_mul] at this; exact this
    rw [hDig_rsumN B t 4 j i₀ hjt', Int.sub_eq_add_neg, ← psum_neg, ← psum_add]
    have hx (q : Nat) : -1 ≤ (if q < j * t then hEps B (q * 4 + i₀) else 0) +
        -(if j * t ≤ q ∧ q < j * t + t then hEps B (q * 4 + i₀) else 0) ∧
        (if q < j * t then hEps B (q * 4 + i₀) else 0) +
        -(if j * t ≤ q ∧ q < j * t + t then hEps B (q * 4 + i₀) else 0) ≤ 1 := by
      have := pm_bound (P := q < j * t) (Q := j * t ≤ q ∧ q < j * t + t) (hEps_pm B (q * 4 + i₀)) (hEps_pm B (q * 4 + i₀))
        fun ⟨a, b⟩ => by omega_using [a, b.1]
      rw [← Int.sub_eq_add_neg]; exact this
    refine psum_ndvd_low (K := 5) (by decide) (by decide) (fun q => ?_) ?_ hM hn
    · rw [Int.add_assoc]; exact (four_eps (hEps_pm _ _) (hx q)).1
    · rw [Int.add_assoc]; exact (four_eps (hEps_pm _ _) (hx 0)).2

/-! ## The sums from comb `nc - 1` down -/

/-- Before the quadrupling, combs from the top down: the sum of combs `j` to
`nc - 1` (`j < nc`) of round `i` is no multiple of `n`, nor (`1 ≤ j`) is it
less comb `j - 1`'s digit. -/
theorem hamb4_up1T {s : Nat} (hs : 2 ≤ s) (ht : 1 ≤ t) (hn : 2 ^ (nc * t * s) < 2 * n) (i : Nat) {j : Nat}
    (hj : j < nc) :
    ¬ (n : Int) ∣ hPartT B t s nc i j ∧ (1 ≤ j → ¬ (n : Int) ∣ (hPartT B t s nc i j - hDig B t s (j - 1) i)) := by
  have hjt : j * t + t ≤ nc * t := by
    have := Nat.mul_le_mul_right t hj; rw [Nat.succ_mul] at this; exact this
  refine ⟨?_, fun hj1 => ?_⟩
  · rw [hPartT_rsum B t s nc i j (Nat.le_of_lt hj)]
    refine psum_ndvd_top hs (a := j * t) (fun q => ?_) (fun q hq => ite_eq_right (by omega_using [hq]))
      (by rw [ite_eq_left (Nat.le_refl _)]; exact hEps_pm _ _) (by omega_using [hjt, ht]) hn
    split
    · rcases hEps_pm B (q * s + i) with h | h <;> rw [h] <;> decide
    · decide
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega_using [hj1]⟩
    rw [Nat.add_sub_cancel]
    have hjt' : j' * t + t ≤ nc * t := by
      have := Nat.mul_le_mul_right t (Nat.le_of_lt hj); rw [Nat.succ_mul] at this; omega_using [this]
    rw [hPartT_rsum B t s nc i (j' + 1) (Nat.le_of_lt hj), hDig_rsumN B t s j' i hjt', Int.sub_eq_add_neg, ← psum_neg,
      ← psum_add]
    refine psum_ndvd_top hs (a := j' * t)
      (fun q => pm_bound (hEps_pm _ _) (hEps_pm _ _) fun ⟨a, b⟩ => by rw [Nat.succ_mul] at a; omega_using [a, b.2])
      (fun q hq => by
        rw [ite_eq_right (by rw [Nat.succ_mul]; omega_using [hq]), ite_eq_right (by omega_using [hq]), Int.neg_zero,
          Int.add_zero])
      ?_ (by omega_using [hjt', ht]) hn
    rw [ite_eq_right (by rw [Nat.succ_mul]; omega_using [ht]), ite_eq_left ⟨Nat.le_refl _, by omega_using [ht]⟩,
      Int.zero_add]
    rcases hEps_pm B (j' * t * s + i) with h | h <;> rw [h] <;> decide

/-- After the quadrupling, combs from the top down: four times round `i₁`'s
digits and the sum of combs `j` to `nc - 1` (`j ≤ nc`) of round `i₀` is no
multiple of `n`, nor (`1 ≤ j`) is it less comb `j - 1`'s digit. -/
theorem hamb4_up2T (ht : 1 ≤ t) (hnc : 1 ≤ nc) (hn : 2 ^ (nc * t * 4) < 2 * n) (i₁ i₀ : Nat) {j : Nat} (hj : j ≤ nc) :
    ¬ (n : Int) ∣ (4 * hRound B t 4 nc i₁ + hPartT B t 4 nc i₀ j) ∧
      (1 ≤ j → ¬ (n : Int) ∣ (4 * hRound B t 4 nc i₁ + hPartT B t 4 nc i₀ j - hDig B t 4 (j - 1) i₀)) := by
  have hM : 1 ≤ nc * t := Nat.mul_pos hnc ht
  rw [hRound_rsum, hPartT_rsum B t 4 nc i₀ j hj, ← psum_mul, ← psum_add]
  refine ⟨psum_ndvd_low (K := 5) (by decide) (by decide) (fun q => (four_eps (hEps_pm _ _) ?_).1)
    (four_eps (hEps_pm _ _) ?_).2 hM hn, fun hj1 => ?_⟩
  · split
    · rcases hEps_pm B (q * 4 + i₀) with h | h <;> rw [h] <;> decide
    · decide
  · split
    · rcases hEps_pm B (0 * 4 + i₀) with h | h <;> rw [h] <;> decide
    · decide
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega_using [hj1]⟩
    rw [Nat.add_sub_cancel]
    have hjt' : j' * t + t ≤ nc * t := by
      have := Nat.mul_le_mul_right t hj; rw [Nat.succ_mul] at this; exact this
    rw [hDig_rsumN B t 4 j' i₀ hjt', Int.sub_eq_add_neg, ← psum_neg, ← psum_add]
    have hx (q : Nat) : -1 ≤ (if (j' + 1) * t ≤ q then hEps B (q * 4 + i₀) else 0) +
        -(if j' * t ≤ q ∧ q < j' * t + t then hEps B (q * 4 + i₀) else 0) ∧
        (if (j' + 1) * t ≤ q then hEps B (q * 4 + i₀) else 0) +
        -(if j' * t ≤ q ∧ q < j' * t + t then hEps B (q * 4 + i₀) else 0) ≤ 1 := by
      have := pm_bound (P := (j' + 1) * t ≤ q) (Q := j' * t ≤ q ∧ q < j' * t + t) (hEps_pm B (q * 4 + i₀))
        (hEps_pm B (q * 4 + i₀)) fun ⟨a, b⟩ => by rw [Nat.succ_mul] at a; omega_using [a, b.2]
      rw [← Int.sub_eq_add_neg]; exact this
    refine psum_ndvd_low (K := 5) (by decide) (by decide) (fun q => ?_) ?_ hM hn
    · rw [Int.add_assoc]; exact (four_eps (hEps_pm _ _) (hx q)).1
    · rw [Int.add_assoc]; exact (four_eps (hEps_pm _ _) (hx 0)).2

/-! ## The two sums together -/

/-- Half `h`'s sum, `4 R_{2+h} + R_h`. -/
def hHalf (B t nc h : Nat) : Int := 4 * hRound B t 4 nc (2 + h) + hRound B t 4 nc h

/-- The first sum and twice the second: every bit's term. -/
theorem hamb4_two (B t nc : Nat) : hHalf B t nc 0 + 2 * hHalf B t nc 1 = hHi B t 4 nc 0 := by
  unfold hHi
  unfold hHalf
  simp only [show 2 + 0 = 2 from rfl, show 2 + 1 = 3 from rfl]
  simp only [isum, Nat.sub_zero, Nat.zero_add, Int.pow_zero, Int.pow_succ]
  omega_using []

/-! ## Where the last addition fails -/

/-- The base-`16` digit `b₀ - 2 b₁ + 4 b₂ - 8 b₃` of the residue `r` mod `16`. -/
def wd4 (r : Nat) : Int := (r % 2 : Nat) - 2 * (r / 2 % 2 : Nat) + 4 * (r / 4 % 2 : Nat) - 8 * (r / 8 % 2 : Nat)

/-- `Σ_{q<M} (b_{4q} - 2 b_{4q+1} + 4 b_{4q+2} - 8 b_{4q+3}) 16^q`. -/
def hW4 (B : Nat) : Nat → Int
  | 0 => 0
  | M + 1 => wd4 (B % 16) + 16 * hW4 (B / 16) M

/-- `Σ_{q<M} 16^q`. -/
def hS4 : Nat → Int
  | 0 => 0
  | M + 1 => 1 + 16 * hS4 M

theorem wd4_inj : ∀ r < 16, ∀ r' < 16, (wd4 r - wd4 r') % 16 = 0 → r = r' := by decide

/-- `hW4` determines the low `4 M` bits. -/
theorem hW4_inj : ∀ (M B B' : Nat), hW4 B M = hW4 B' M → B % 2 ^ (M * 4) = B' % 2 ^ (M * 4)
  | 0, B, B', _ => by rw [Nat.zero_mul, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | M + 1, B, B', h => by
    have h16 : 2 ^ ((M + 1) * 4) = 16 * 2 ^ (M * 4) := by
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    have e : wd4 (B % 16) + 16 * hW4 (B / 16) M = wd4 (B' % 16) + 16 * hW4 (B' / 16) M := h
    have hm : B % 16 = B' % 16 :=
      wd4_inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) (by omega_using [e])
    have hx : hW4 (B / 16) M = hW4 (B' / 16) M := by rw [hm] at e; omega_using [e]
    rw [h16, Nat.mod_mul, Nat.mod_mul, hm, hW4_inj M (B / 16) (B' / 16) hx]

/-- The low four signs' digit. -/
theorem hEps_mod16 (B : Nat) :
    hEps B 0 - 2 * hEps B 1 + 4 * hEps B 2 - 8 * hEps B 3 = 5 + 2 * wd4 (B % 16) := by
  have e (i : Nat) (hi : i < 4) : hEps B i = hEps (B % 16) i := by
    unfold hEps
    rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  have : ∀ r < 16, hEps r 0 - 2 * hEps r 1 + 4 * hEps r 2 - 8 * hEps r 3 = 5 + 2 * wd4 r := by decide
  exact this _ (Nat.mod_lt _ (by decide))

theorem hEps_div16 (B p : Nat) : hEps B (p + 4) = hEps (B / 16) p := by
  unfold hEps
  rw [show B / 16 = B / 2 ^ 4 from rfl, Nat.testBit_div_two_pow]

/-- The difference of the halves' sums, `5 S + 2 W`. -/
theorem hHalf_diff (B t nc : Nat) : hHalf B t nc 0 - 2 * hHalf B t nc 1 = 5 * hS4 (nc * t) + 2 * hW4 B (nc * t) := by
  unfold hHalf
  simp only [show 2 + 0 = 2 from rfl, show 2 + 1 = 3 from rfl]
  rw [hRound_rsum, hRound_rsum, hRound_rsum, hRound_rsum]
  generalize nc * t = M
  induction M generalizing B with
  | zero => rfl
  | succ M ih =>
    simp only [psum_succ']
    have e (i : Nat) : (fun x => hEps B ((1 + x) * 4 + i)) = fun x => hEps (B / 16) (x * 4 + i) := by
      funext x
      rw [show (1 + x) * 4 + i = (x * 4 + i) + 4 by omega_using [], hEps_div16]
    simp only [e]
    have h := ih (B / 16)
    have h0 := hEps_mod16 B
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h h0 ⊢
    show _ = 5 * (1 + 16 * hS4 M) + 2 * (wd4 (B % 16) + 16 * hW4 (B / 16) M)
    rw [show (2 : Int) ^ 4 = 16 from rfl]
    omega_using [h, h0]

/-- The last addition fails only for two `B`: where `W` is that of `±n`. -/
theorem hamb4_bad (hM : 1 ≤ nc * t) (hn : 2 ^ (nc * t * 4) ≤ 2 * n) (hodd : n % 2 = 1)
    (h : (n : Int) ∣ hHalf B t nc 0 - 2 * hHalf B t nc 1) :
    2 * hW4 B (nc * t) = n - 5 * hS4 (nc * t) ∨ 2 * hW4 B (nc * t) = -n - 5 * hS4 (nc * t) := by
  have hd := hHalf_diff B t nc
  -- The difference as one sum, with digits in `[-15, 15]`.
  have hq : hHalf B t nc 0 - 2 * hHalf B t nc 1 =
      psum 4 (fun q => hEps B (q * 4 + 0) - 2 * hEps B (q * 4 + 1) + 4 * hEps B (q * 4 + 2) -
        8 * hEps B (q * 4 + 3)) (nc * t) := by
    unfold hHalf
    simp only [show 2 + 0 = 2 from rfl, show 2 + 1 = 3 from rfl]
    rw [hRound_rsum, hRound_rsum, hRound_rsum, hRound_rsum]
    have e : psum 4 (fun q => hEps B (q * 4 + 0) - 2 * hEps B (q * 4 + 1) + 4 * hEps B (q * 4 + 2) -
        8 * hEps B (q * 4 + 3)) (nc * t) = psum 4 (fun q => hEps B (q * 4 + 0)) (nc * t) +
        (-2) * psum 4 (fun q => hEps B (q * 4 + 1)) (nc * t) + 4 * psum 4 (fun q => hEps B (q * 4 + 2)) (nc * t) +
        (-8) * psum 4 (fun q => hEps B (q * 4 + 3)) (nc * t) := by
      rw [← psum_mul, ← psum_mul, ← psum_mul, ← psum_add, ← psum_add, ← psum_add]
      exact psum_congr fun q _ => by omega_using []
    rw [e]
    omega_using []
  obtain ⟨u1, u2⟩ := psum_bound (s := 4) (K := 15) (by decide)
    (g := fun q => hEps B (q * 4 + 0) - 2 * hEps B (q * 4 + 1) + 4 * hEps B (q * 4 + 2) - 8 * hEps B (q * 4 + 3))
    (fun q => by
      rcases hEps_pm B (q * 4 + 0) with a | a <;> rcases hEps_pm B (q * 4 + 1) with b | b <;>
        rcases hEps_pm B (q * 4 + 2) with c | c <;> rcases hEps_pm B (q * 4 + 3) with d | d <;>
        simp only [a, b, c, d] <;> decide)
    (nc * t)
  rw [← hq, hd] at u1 u2
  rw [hd] at h
  obtain ⟨m, hm⟩ := h
  have hn' : ((2 ^ (nc * t * 4) : Nat) : Int) ≤ 2 * n := by exact_mod_cast hn
  rw [Int.natCast_pow] at hn'
  rw [show (2 : Int) ^ 4 = 16 from rfl] at u1 u2
  generalize ((2 : Nat) : Int) ^ (nc * t * 4) = P at u1 u2 hn'
  -- `5 S + 2 W` is odd.
  have hS1 : hS4 (nc * t) % 2 = 1 := by
    obtain ⟨b, hb⟩ : ∃ b, nc * t = b + 1 := ⟨nc * t - 1, by omega_using [hM]⟩
    rw [hb]; show (1 + 16 * hS4 b) % 2 = 1; omega_using []
  generalize hS4 (nc * t) = S at hm u1 u2 hS1
  generalize hW4 B (nc * t) = W at hm u1 u2 ⊢
  rw [hm] at u1 u2
  have hodd' : (n : Int) % 2 = 1 := by exact_mod_cast hodd
  rcases Int.lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : m = -1 := by
      refine Classical.byContradiction fun hne => ?_
      have : (n : Int) * m ≤ -2 * n := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -2 by omega_using [hm0, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) (-2)] at this; exact this
      omega_using [this, u2, hn']
    right; rw [this, Int.mul_neg, Int.mul_one] at hm; omega_using [hm]
  · exfalso
    rw [hm0, Int.mul_zero] at hm
    omega_using [hm, hS1]
  · have : m = 1 := by
      refine Classical.byContradiction fun hne => ?_
      have : 2 * (n : Int) ≤ n * m := by
        have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega_using [hm0, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) 2] at this; exact this
      omega_using [this, u1, hn']
    left; rw [this, Int.mul_one] at hm; omega_using [hm]

end VG.Proof.Weierstrass
