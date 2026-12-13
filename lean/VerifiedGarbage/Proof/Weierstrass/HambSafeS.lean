module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the comb's digit arithmetic for any number of rounds, beside HambSafeTwo, kept out of the x86-64 MulBaseH, which states nothing of it

/-!
# The signed comb's mixed additions, of any number of rounds, never add a point to itself

`Proof/Weierstrass/HambSafeTwo.lean` for `s ≥ 2` rounds. Hamburg's comb
(`Proof/Weierstrass/Hamburg.lean`) adds the digits of round `s - 1`, then for
each round `i` below twice the sum and the digits of round `i`, comb `nc - 1`
first: the sum `z` before comb `c`'s digit `d` must be neither `O` nor `d`'s
point, `n ∤ z` and `n ∤ z - d`, for the order `n` of `P`.

Write `M = nc t`, `N = M s`, and for the bit `p` of `B` its sign `ε_p`. Every
such sum is `Σ_{q<M} g_q 2^(q s)` (`psum`), with a digit `g_q` for each tooth
`q`. In the top round, `g_q ∈ {-1, 0, 1}` is `±1` from some `a` on: the
lowest term makes the sum nonzero, and it is below `2^N / 3 < n` in absolute
value (`psum_ndvd_top`). In round `i < s - 1`, `g_q = 2 E_q + h_q`, where
`E_q = Σ_{x < s-1-i} 2^x ε_{q s + i + 1 + x}` is odd and `h_q ∈ {-1, 0, 1}`
(the round's comb `q` on, less the digit added). Where `h_0 = 0`, `g_0 ≡ 2
(mod 4)`, so the sum is too (the other terms are multiples of `2^s`), and it
is below `2^N < 2 n`: odd `n` does not divide it (`psum_ndvd_even`). Where
`h_0 = ±1` (the digit of comb `0`, in a round `i ≥ 1`), the sum is odd, and
below `2^N / 2 < n` (`psum_ndvd_odd`). The last addition, of comb `0` in
round `0`, is `hHi 0 - 2 d` (`hamb_last`), as for two rounds.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## Sums of digits times powers of `2^s` -/

/-- `Σ_{q<M} g_q 2^(q s)`. -/
def psum (s : Nat) (g : Nat → Int) (M : Nat) : Int := isum (fun q => g q * 2 ^ (q * s)) M

theorem psum_succ (s : Nat) (g : Nat → Int) (M : Nat) :
    psum s g (M + 1) = psum s g M + g M * 2 ^ (M * s) := rfl

theorem one_le_pow2 (x : Nat) : (1 : Int) ≤ 2 ^ x := by
  have : (0 : Int) < 2 ^ x := Int.pow_pos (by decide)
  omega_using [this]

theorem pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega_using [h]⟩
  rw [Int.pow_add]
  have h1 := one_le_pow2 d
  have h2 : (0 : Int) ≤ 2 ^ a := Int.le_of_lt (Int.pow_pos (by decide))
  have := Int.mul_le_mul_of_nonneg_left h1 h2
  rwa [Int.mul_one] at this

/-- One step of `psum_bound`. -/
theorem psum_bound_step {Q P S K g : Int} (hq : 1 ≤ Q) (hp : 0 < P) (a : -K ≤ g) (b : g ≤ K)
    (h1 : (Q - 1) * S ≤ K * (P - 1)) (h2 : -(K * (P - 1)) ≤ (Q - 1) * S) :
    (Q - 1) * (S + g * P) ≤ K * (P * Q - 1) ∧ -(K * (P * Q - 1)) ≤ (Q - 1) * (S + g * P) := by
  have l1 : g * P ≤ K * P := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
  have l2 : -K * P ≤ g * P := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt hp)
  have m1 : (Q - 1) * (g * P) ≤ (Q - 1) * (K * P) :=
    Int.mul_le_mul_of_nonneg_left l1 (by omega_using [hq])
  have m2 : (Q - 1) * (-K * P) ≤ (Q - 1) * (g * P) :=
    Int.mul_le_mul_of_nonneg_left l2 (by omega_using [hq])
  have e1 : (Q - 1) * (S + g * P) = (Q - 1) * S + (Q - 1) * (g * P) := Int.mul_add _ _ _
  have e2 : K * (P * Q - 1) = K * (P - 1) + (Q - 1) * (K * P) := by grind
  have e3 : (Q - 1) * (-K * P) = -((Q - 1) * (K * P)) := by grind
  rw [e1, e2]
  constructor <;> omega_using [h1, h2, m1, m2, e3]

theorem pow_s_succ (s q : Nat) : (2 : Int) ^ ((q + 1) * s) = 2 ^ (q * s) * 2 ^ s := by
  rw [Nat.succ_mul, Int.pow_add]

/-- With digits in `[-K, K]`: `(2^s - 1) |Σ| ≤ K (2^(M s) - 1)`. -/
theorem psum_bound {s : Nat} {g : Nat → Int} {K : Int} (hK : 0 ≤ K) (hg : ∀ q, -K ≤ g q ∧ g q ≤ K) :
    ∀ M, (2 ^ s - 1) * psum s g M ≤ K * (2 ^ (M * s) - 1) ∧
      -(K * (2 ^ (M * s) - 1)) ≤ (2 ^ s - 1) * psum s g M
  | 0 => by simp [psum, isum]
  | M + 1 => by
    obtain ⟨h1, h2⟩ := psum_bound hK hg M
    rw [psum_succ, pow_s_succ]
    obtain ⟨a, b⟩ := hg M
    exact psum_bound_step (one_le_pow2 s) (Int.pow_pos (by decide)) a b h1 h2

/-- The sum from `a` on, as `2^(a s)` times the sum of the digits from `a`. -/
theorem psum_shift (s : Nat) (g : Nat → Int) (a b : Nat) :
    psum s g (a + b) = psum s g a + 2 ^ (a * s) * psum s (fun x => g (a + x)) b := by
  unfold psum
  rw [isum_add_len, ← isum_mul_left]
  congr 1
  refine isum_congr fun x _ => ?_
  rw [Nat.add_mul, Int.pow_add]; grind

/-- The sum of digits all zero. -/
theorem psum_zero {s : Nat} {g : Nat → Int} : ∀ {a : Nat}, (∀ q < a, g q = 0) → psum s g a = 0
  | 0, _ => rfl
  | a + 1, h => by
    rw [psum_succ, psum_zero (fun q hq => h q (by omega_using [hq])), h a (by omega_using [])]; simp

/-- The sum is its first digit plus `2^s` times the rest. -/
theorem psum_succ' (s : Nat) (g : Nat → Int) (b : Nat) :
    psum s g (b + 1) = g 0 + 2 ^ s * psum s (fun x => g (1 + x)) b := by
  rw [Nat.add_comm, psum_shift]
  simp [psum, isum]

theorem psum_add (s : Nat) (f g : Nat → Int) (M : Nat) :
    psum s (fun q => f q + g q) M = psum s f M + psum s g M := by
  unfold psum
  rw [← isum_add_fn]
  exact isum_congr fun q _ => by rw [Int.add_mul]

theorem psum_neg (s : Nat) (f : Nat → Int) (M : Nat) : psum s (fun q => -f q) M = -psum s f M := by
  unfold psum
  rw [← Int.neg_one_mul, ← isum_mul_left]
  exact isum_congr fun q _ => by rw [Int.neg_mul, Int.neg_mul, Int.one_mul]

theorem psum_mul (s : Nat) (c : Int) (f : Nat → Int) (M : Nat) :
    psum s (fun q => c * f q) M = c * psum s f M := by
  unfold psum
  rw [← isum_mul_left]
  exact isum_congr fun q _ => by rw [Int.mul_assoc]

theorem psum_congr {s : Nat} {f g : Nat → Int} {M : Nat} (h : ∀ q < M, f q = g q) :
    psum s f M = psum s g M :=
  isum_congr fun q hq => by rw [h q hq]

/-- A sum of digits zero from `a` on, to `M ≥ a`. -/
theorem psum_ext {s : Nat} {g : Nat → Int} {a M : Nat} (haM : a ≤ M) (h : ∀ q, a ≤ q → g q = 0) :
    psum s g M = psum s g a := by
  obtain ⟨b, rfl⟩ : ∃ b, M = a + b := ⟨M - a, by omega_using [haM]⟩
  rw [psum_shift, psum_zero (g := fun x => g (a + x)) (fun q _ => h _ (by omega_using [])), Int.mul_zero,
    Int.add_zero]

/-! ## When `n` does not divide such a sum -/

/-- `n ∤ S` for `S ≠ 0`, `|S| < n`. -/
theorem ndvd_of_lt {n : Nat} {S : Int} (h0 : S ≠ 0) (h1 : S < n) (h2 : -(n : Int) < S) : ¬ (n : Int) ∣ S := by
  rintro ⟨m, rfl⟩
  rcases Int.lt_trichotomy m 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega_using [h]) (Int.natCast_nonneg n)
    rw [Int.mul_neg, Int.mul_one] at this
    omega_using [this, h2]
  · exact h0 (by rw [h, Int.mul_zero])
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega_using [h]) (Int.natCast_nonneg n)
    rw [Int.mul_one] at this
    omega_using [this, h1]

/-- `n ∤ S` for odd `n`, `S ≡ 2 (mod 4)`, `|S| < 2 n`. -/
theorem ndvd_of_two {n : Nat} {S : Int} (hodd : n % 2 = 1) (h4 : S % 4 = 2) (h1 : S < 2 * n)
    (h2 : -(2 * (n : Int)) < S) : ¬ (n : Int) ∣ S := by
  rintro ⟨m, rfl⟩
  have hodd' : (n : Int) % 2 = 1 := by exact_mod_cast hodd
  rcases Int.lt_trichotomy m 0 with h | h | h
  · have hm1 : m = -1 := by
      refine Classical.byContradiction fun hne => ?_
      have := Int.mul_le_mul_of_nonneg_left (show m ≤ -2 by omega_using [h, hne]) (Int.natCast_nonneg n)
      rw [Int.mul_comm (n : Int) (-2)] at this
      omega_using [this, h2]
    rw [hm1, Int.mul_neg, Int.mul_one] at h4
    omega_using [h4, hodd']
  · rw [h, Int.mul_zero] at h4; omega_using [h4]
  · have hm1 : m = 1 := by
      refine Classical.byContradiction fun hne => ?_
      have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega_using [h, hne]) (Int.natCast_nonneg n)
      rw [Int.mul_comm (n : Int) 2] at this
      omega_using [this, h1]
    rw [hm1, Int.mul_one] at h4
    omega_using [h4, hodd']

theorem four_le_pow {s : Nat} (hs : 2 ≤ s) : (4 : Int) ≤ 2 ^ s := by
  have : (2 : Int) ^ 2 ≤ 2 ^ s := pow2_mono hs
  simpa using this

theorem four_dvd_pow {s : Nat} (hs : 2 ≤ s) : (4 : Int) ∣ 2 ^ s := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega_using [hs]⟩
  rw [Int.pow_add]
  exact Int.dvd_mul_left _ _

/-- The top round's sums: digits in `[-1, 1]`, `±1` at `a < M`, zero below
`a`: with `s ≥ 2` and `2^(M s) < 2 n`, `n` does not divide the sum. -/
theorem psum_ndvd_top {s : Nat} (hs : 2 ≤ s) {g : Nat → Int} (hg : ∀ q, -1 ≤ g q ∧ g q ≤ 1) {a M n : Nat}
    (h0 : ∀ q < a, g q = 0) (ha : g a = 1 ∨ g a = -1) (haM : a < M) (hn : 2 ^ (M * s) < 2 * n) :
    ¬ (n : Int) ∣ psum s g M := by
  obtain ⟨b, rfl⟩ : ∃ b, M = a + (b + 1) := ⟨M - a - 1, by omega_using [haM]⟩
  have hsft := psum_shift s g a (b + 1)
  rw [psum_zero h0, Int.zero_add, psum_succ'] at hsft
  simp only [Nat.add_zero] at hsft
  have hp : (0 : Int) < 2 ^ (a * s) := Int.pow_pos (by decide)
  have h4 := four_dvd_pow hs
  have hnz : psum s g (a + (b + 1)) ≠ 0 := by
    rw [hsft]
    intro h
    rcases Int.mul_eq_zero.mp h with h | h
    · exact absurd h (Int.ne_of_gt hp)
    · obtain ⟨c, hc⟩ := h4
      rw [hc, Int.mul_assoc] at h
      omega_using [ha, h]
  obtain ⟨u1, u2⟩ := psum_bound (s := s) (K := 1) (by decide) hg (a + (b + 1))
  have hq := four_le_pow hs
  have hn' : ((2 ^ ((a + (b + 1)) * s) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  rw [Int.natCast_pow] at hn'
  generalize psum s g (a + (b + 1)) = S at hnz u1 u2
  generalize (2 : Int) ^ s = Q at hq u1 u2
  generalize ((2 : Nat) : Int) ^ ((a + (b + 1)) * s) = P at hn' u1 u2
  rw [Int.one_mul] at u1 u2
  have hn0 : 0 < n := by omega_using [hn]
  refine ndvd_of_lt hnz ?_ ?_
  · by_cases hS : 0 ≤ S
    · have := Int.mul_le_mul_of_nonneg_right (show (3 : Int) ≤ Q - 1 by omega_using [hq]) hS
      omega_using [this, u1, hn']
    · omega_using [hS, hn0]
  · by_cases hS : 0 ≤ S
    · omega_using [hS, hn0]
    · have := Int.mul_le_mul_of_nonpos_right (show (3 : Int) ≤ Q - 1 by omega_using [hq])
        (Int.le_of_lt (Int.lt_of_not_ge hS))
      omega_using [this, u2, hn']

/-- The lower rounds' sums, with `g_0 ≡ 2 (mod 4)` and digits in
`[-(2^s - 1), 2^s - 1]`: for odd `n`, `s ≥ 2` and `2^(M s) < 2 n`, `n` does
not divide the sum. -/
theorem psum_ndvd_even {s : Nat} (hs : 2 ≤ s) {g : Nat → Int} (hg : ∀ q, -(2 ^ s - 1) ≤ g q ∧ g q ≤ 2 ^ s - 1)
    (h0 : g 0 % 4 = 2) {M n : Nat} (hM : 1 ≤ M) (hn : 2 ^ (M * s) < 2 * n) (hodd : n % 2 = 1) :
    ¬ (n : Int) ∣ psum s g M := by
  have hq := four_le_pow hs
  obtain ⟨u1, u2⟩ := psum_bound (s := s) (K := 2 ^ s - 1) (by omega_using [hq]) hg M
  have hn' : ((2 ^ (M * s) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  rw [Int.natCast_pow] at hn'
  have hmod : psum s g M % 4 = 2 := by
    obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega_using [hM]⟩
    rw [psum_succ']
    obtain ⟨c, hc⟩ := four_dvd_pow hs
    rw [hc, Int.mul_assoc]
    omega_using [h0]
  generalize psum s g M = S at u1 u2 hmod
  generalize ((2 : Nat) : Int) ^ (M * s) = P at u1 u2 hn'
  generalize (2 : Int) ^ s = Q at hq u1 u2
  -- Cancel `Q - 1 > 0`.
  have c1 : S ≤ P - 1 := Int.le_of_mul_le_mul_left u1 (by omega_using [hq])
  have c2 : -(P - 1) ≤ S := by
    have : (Q - 1) * (-(P - 1)) ≤ (Q - 1) * S := by rw [Int.mul_neg]; omega_using [u2]
    exact Int.le_of_mul_le_mul_left this (by omega_using [hq])
  exact ndvd_of_two hodd hmod (by omega_using [c1, hn']) (by omega_using [c2, hn'])

/-- The lower rounds' sums, with `g_0` odd and digits in
`[-(2^(s-1) - 1), 2^(s-1) - 1]`: for `s ≥ 2` and `2^(M s) < 2 n`, `n` does not
divide the sum. -/
theorem psum_ndvd_odd {s : Nat} (hs : 2 ≤ s) {g : Nat → Int}
    (hg : ∀ q, -(2 ^ (s - 1) - 1) ≤ g q ∧ g q ≤ 2 ^ (s - 1) - 1)
    (h0 : g 0 % 2 = 1) {M n : Nat} (hM : 1 ≤ M) (hn : 2 ^ (M * s) < 2 * n) :
    ¬ (n : Int) ∣ psum s g M := by
  have hq := four_le_pow hs
  have es : (2 : Int) ^ s = 2 * 2 ^ (s - 1) := by
    rw [show s = (s - 1) + 1 by omega_using [hs], Int.pow_succ, Nat.add_sub_cancel, Int.mul_comm]
  have hq1 : (1 : Int) ≤ 2 ^ (s - 1) := one_le_pow2 _
  obtain ⟨u1, u2⟩ := psum_bound (s := s) (K := 2 ^ (s - 1) - 1) (by omega_using [hq1]) hg M
  have hn' : ((2 ^ (M * s) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  rw [Int.natCast_pow] at hn'
  have hP : (1 : Int) ≤ ((2 : Nat) : Int) ^ (M * s) := one_le_pow2 _
  have hodd : psum s g M % 2 = 1 := by
    obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega_using [hM]⟩
    rw [psum_succ', es, Int.mul_assoc]
    omega_using [h0]
  generalize psum s g M = S at u1 u2 hodd
  generalize ((2 : Nat) : Int) ^ (M * s) = P at u1 u2 hn' hP
  generalize (2 : Int) ^ (s - 1) = H at es hq1 u1 u2
  rw [es] at u1 u2 hq
  generalize (2 : Int) ^ s = Q at es hq
  -- `2 (2H - 1) S ≤ 2 (H - 1)(P - 1)`, so `2 |S| < P`.
  refine ndvd_of_lt (by omega_using [hodd]) ?_ ?_
  · refine Classical.byContradiction fun hc => ?_
    have h2 : P ≤ 2 * S := by omega_using [hc, hn']
    have m := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 2 * H - 1 by omega_using [hq1])
    have e1 : (2 * H - 1) * (2 * S) = 2 * ((2 * H - 1) * S) := by grind
    have e2 : (2 * H - 1) * P = 2 * ((H - 1) * (P - 1)) + P + 2 * H - 2 := by grind
    omega_using [m, e1, e2, u1, hq1, hP]
  · refine Classical.byContradiction fun hc => ?_
    have h2 : 2 * S ≤ -P := by omega_using [hc, hn']
    have m := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 2 * H - 1 by omega_using [hq1])
    have e1 : (2 * H - 1) * (2 * S) = 2 * ((2 * H - 1) * S) := by grind
    have e2 : (2 * H - 1) * -P = -(2 * ((H - 1) * (P - 1)) + P + 2 * H - 2) := by grind
    omega_using [m, e1, e2, u2, hq1, hP]

/-! ## The comb's sums as such sums -/

/-- The digit of comb `c` in round `i`: its teeth `q = c t + j`, signs
`ε_{q s + i}`, times `2^(q s)`. -/
theorem hDig_rsum (B t s c i : Nat) :
    hDig B t s c i =
      psum s (fun q => if c * t ≤ q ∧ q < c * t + t then hEps B (q * s + i) else 0) (c * t + t) := by
  rw [psum_shift, psum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])]), Int.zero_add]
  unfold hDig psum
  rw [← isum_mul_left]
  refine isum_congr fun j hj => ?_
  dsimp only
  rw [ite_eq_left (by omega_using [hj]), Nat.add_mul, Int.pow_add]
  grind

/-- The digit of comb `c`, as a sum to any `M ≥ (c + 1) t`. -/
theorem hDig_rsumN (B t s c i : Nat) {M : Nat} (hM : c * t + t ≤ M) :
    hDig B t s c i = psum s (fun q => if c * t ≤ q ∧ q < c * t + t then hEps B (q * s + i) else 0) M := by
  rw [hDig_rsum]
  refine (psum_ext hM fun q hq => ?_).symm
  exact ite_eq_right (by omega_using [hq])

/-- The digits of combs `j` to `nc - 1` of round `i`. -/
theorem hPartT_rsum (B t s nc i : Nat) : ∀ j, j ≤ nc →
    hPartT B t s nc i j = psum s (fun q => if j * t ≤ q then hEps B (q * s + i) else 0) (nc * t)
  | j, hj => by
    induction h : nc - j generalizing j with
    | zero =>
      have : j = nc := by omega_using [h, hj]
      subst this
      rw [hPartT_top, psum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])])]
    | succ m ih =>
      have hj1 : j + 1 ≤ nc := by omega_using [h]
      have e := hPartT_step (B := B) (t := t) (s := s) (i := i) (show 1 ≤ j + 1 by omega_using []) hj1
      rw [Nat.add_sub_cancel] at e
      have hjt : j * t + t ≤ nc * t := by
        have := Nat.mul_le_mul_right t hj1; rw [Nat.succ_mul] at this; exact this
      rw [e, ih (j + 1) hj1 (by omega_using [h]), hDig_rsumN B t s j i hjt, ← psum_add]
      refine psum_congr fun q _ => ?_
      rw [Nat.succ_mul]
      by_cases h1 : j * t ≤ q <;> by_cases h2 : q < j * t + t <;> simp [h1, h2] <;> omega_using [h1, h2]

/-- Round `i`'s digits, all of them. -/
theorem hRound_rsum (B t s nc i : Nat) :
    hRound B t s nc i = psum s (fun q => hEps B (q * s + i)) (nc * t) := by
  rw [← hPartT_zero, hPartT_rsum B t s nc i 0 (Nat.zero_le _)]
  exact psum_congr fun q _ => by simp

/-- The higher rounds' digits of tooth `q`, from round `r`:
`Σ_{x < s-r} 2^x ε_{q s + r + x}`. -/
def hiDig (B s r q : Nat) : Int := isum (fun x => 2 ^ x * hEps B (q * s + (r + x))) (s - r)

/-- The rounds from `r` on, tooth by tooth. -/
theorem hHi_rsum (B t s nc r : Nat) : hHi B t s nc r = psum s (fun q => hiDig B s r q) (nc * t) := by
  unfold hHi hiDig
  rw [isum_congr (g := fun x => isum (fun q => 2 ^ x * hEps B (q * s + (r + x)) * 2 ^ (q * s)) (nc * t))
    fun x _ => by rw [hRound_rsum, ← psum_mul]; exact psum_congr fun q _ => rfl]
  rw [isum_swap]
  unfold psum
  refine isum_congr fun q _ => ?_
  dsimp only
  rw [Int.mul_comm (isum _ _), ← isum_mul_left]
  exact isum_congr fun x _ => by grind

/-- `Σ_{x<k+1} 2^x ε_{b+x}` is odd and at most `2^(k+1) - 1`. -/
theorem isum_pow_eps (B b : Nat) : ∀ k, (isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1)) % 2 = 1 ∧
    -(2 ^ (k + 1) - 1) ≤ isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1) ∧
    isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1) ≤ 2 ^ (k + 1) - 1
  | 0 => by
    simp only [isum, Int.zero_add, Int.pow_zero, Int.one_mul, Nat.add_zero]
    rcases hEps_pm B b with h | h <;> rw [h] <;> decide
  | k + 1 => by
    obtain ⟨o, l, u⟩ := isum_pow_eps B b k
    have e : isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1 + 1) =
      isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1) + 2 ^ (k + 1) * hEps B (b + (k + 1)) := rfl
    have hY : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ, Int.mul_comm]
    have hY2 : (2 : Int) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have hZ := one_le_pow2 k
    rw [e, hY2, hY]
    rw [hY] at l u
    generalize (2 : Int) ^ k = Z at hZ l u ⊢
    generalize isum (fun x => 2 ^ x * hEps B (b + x)) (k + 1) = S at o l u ⊢
    rcases hEps_pm B (b + (k + 1)) with h | h <;> rw [h] <;>
      refine ⟨?_, ?_, ?_⟩ <;> omega_using [o, l, u, hZ]

/-- A higher-round digit, of `s - r ≥ 1` rounds, is odd and at most `2^(s-r) - 1`. -/
theorem hiDig_odd (B s r q : Nat) (hr : r < s) :
    hiDig B s r q % 2 = 1 ∧ -(2 ^ (s - r) - 1) ≤ hiDig B s r q ∧ hiDig B s r q ≤ 2 ^ (s - r) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, s - r = k + 1 := ⟨s - r - 1, by omega_using [hr]⟩
  have e : hiDig B s r q = isum (fun x => 2 ^ x * hEps B (q * s + r + x)) (k + 1) := by
    unfold hiDig; rw [hk]; exact isum_congr fun x _ => by rw [Nat.add_assoc]
  rw [e, hk]
  exact isum_pow_eps B (q * s + r) k

/-! ## The additions -/

/-- Round `0`, comb `0` (the last addition): `z - d = hHi 0 - 2 d`. -/
theorem hamb_last {B t s nc : Nat} (hs : 1 ≤ s) (hnc : 1 ≤ nc) :
    2 * hHi B t s nc 1 + hPartT B t s nc 0 1 - hDig B t s 0 0 = hHi B t s nc 0 - 2 * hDig B t s 0 0 := by
  have e1 := hHi_step (B := B) (t := t) (s := s) (nc := nc) (r := 0) (by omega_using [hs])
  have e2 := hPartT_step (B := B) (t := t) (s := s) (nc := nc) (i := 0) (j := 1) (by decide) hnc
  rw [hPartT_zero, Nat.sub_self] at e2
  rw [Nat.zero_add] at e1
  rw [e1, e2]
  omega_using []

/-- A digit of comb `j` on less (optionally) one of comb `c`, never both:
in `[-1, 1]`. -/
theorem pm_boundS {P Q : Prop} [Decidable P] [Decidable Q] {x y : Int} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (h : ¬ (P ∧ Q)) :
    -1 ≤ (if P then x else 0) - (if Q then y else 0) ∧ (if P then x else 0) - (if Q then y else 0) ≤ 1 := by
  have := pm_bound hx hy h
  rw [Int.sub_eq_add_neg]; exact this

/-- With `s ≥ 2` rounds, every mixed addition of the comb is safe (`HSafeZ`)
where the last is: where `n ∤ hHi 0 - 2 d` for the last digit `d`. -/
theorem hsafeZ_gen {C : Spec.Weierstrass.Curve} {B t nc st : Nat} (hs : 2 ≤ st) (ht : 1 ≤ t) (hnc : 1 ≤ nc)
    (hn : 2 ^ (nc * t * st) < 2 * C.n) (hodd : C.n % 2 = 1) :
    HSafeZ C B t st nc (¬ (C.n : Int) ∣ (hHi B t st nc 0 - 2 * hDig B t st 0 0)) := by
  intro g i hi j hj1 hjn hor
  have hM : 1 ≤ nc * t := Nat.mul_pos hnc ht
  have hjt : j * t ≤ nc * t := Nat.mul_le_mul_right t hjn
  have ht1 : t ≤ j * t := by have := Nat.mul_le_mul_right t hj1; omega_using [this]
  obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega_using [hj1]⟩
  simp only [Nat.add_sub_cancel]
  have hct : c * t + t = (c + 1) * t := (Nat.succ_mul c t).symm
  -- `z` and `z - d` as sums of digits.
  have ez : 2 * hHi B t st nc (i + 1) + hPartT B t st nc i (c + 1) =
      psum st (fun q => 2 * hiDig B st (i + 1) q + (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0))
        (nc * t) := by
    rw [hHi_rsum, hPartT_rsum B t st nc i (c + 1) hjn, ← psum_mul, ← psum_add]
  have ed : 2 * hHi B t st nc (i + 1) + hPartT B t st nc i (c + 1) - hDig B t st c i =
      psum st (fun q => 2 * hiDig B st (i + 1) q + ((if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) -
        (if c * t ≤ q ∧ q < c * t + t then hEps B (q * st + i) else 0))) (nc * t) := by
    rw [ez, hDig_rsumN B t st c i (by rw [hct]; exact hjt), Int.sub_eq_add_neg, ← psum_neg, ← psum_add]
    exact psum_congr fun q _ => by rw [Int.sub_eq_add_neg, Int.add_assoc]
  have hdig : ∀ q, -1 ≤ (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) -
      (if c * t ≤ q ∧ q < c * t + t then hEps B (q * st + i) else 0) ∧
      (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) -
      (if c * t ≤ q ∧ q < c * t + t then hEps B (q * st + i) else 0) ≤ 1 := fun q =>
    pm_boundS (hEps_pm B _) (hEps_pm B _) fun ⟨a, b⟩ => by rw [hct] at b; omega_using [a, b]
  have hdig1 : ∀ q, -1 ≤ (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) ∧
      (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) ≤ 1 := fun q => by
    split
    · rcases hEps_pm B (q * st + i) with h | h <;> rw [h] <;> decide
    · decide
  have hc0 : (if (c + 1) * t ≤ 0 then hEps B (0 * st + i) else 0) = 0 :=
    ite_eq_right (by omega_using [ht1, ht])
  by_cases htop : i + 1 = st
  · -- The top round: no higher digits.
    have hz : ∀ q, hiDig B st (i + 1) q = 0 := fun q => by
      unfold hiDig; rw [htop, Nat.sub_self]; rfl
    have hc : c + 1 < nc := by omega_using [hor, htop]
    have hct' : (c + 1) * t < nc * t := Nat.mul_lt_mul_of_pos_right hc ht
    refine ⟨?_, ?_⟩
    · rw [ez, psum_congr (g := fun q => if (c + 1) * t ≤ q then hEps B (q * st + i) else 0)
        fun q _ => by rw [hz, Int.mul_zero, Int.zero_add]]
      refine psum_ndvd_top hs hdig1 (a := (c + 1) * t) (fun q hq => ite_eq_right (by omega_using [hq]))
        (by rw [ite_eq_left (Nat.le_refl _)]; exact hEps_pm _ _) hct' hn
    · rw [ed, psum_congr (g := fun q => (if (c + 1) * t ≤ q then hEps B (q * st + i) else 0) -
          (if c * t ≤ q ∧ q < c * t + t then hEps B (q * st + i) else 0))
        fun q _ => by rw [hz, Int.mul_zero, Int.zero_add]]
      have hlt : c * t < nc * t := by omega_using [hct', ht, hct]
      refine psum_ndvd_top hs hdig (a := c * t) (fun q hq => ?_) ?_ hlt hn
      · rw [ite_eq_right (by omega_using [hq, hct, ht]), ite_eq_right (by omega_using [hq])]; decide
      · rw [ite_eq_right (by omega_using [hct, ht]), ite_eq_left ⟨Nat.le_refl _, by omega_using [ht]⟩]
        rcases hEps_pm B (c * t * st + i) with h | h <;> rw [h] <;> decide
  · -- A lower round: twice an odd higher digit, plus one in `[-1, 1]`.
    have hi1 : i + 1 < st := by omega_using [hi, htop]
    have hpow : (2 : Int) ^ (st - (i + 1)) ≤ 2 ^ (st - 1) := pow2_mono (by omega_using [hi1])
    have hpow' : (2 : Int) ^ st = 2 * 2 ^ (st - 1) := by
      rw [show st = (st - 1) + 1 by omega_using [hs], Int.pow_succ, Nat.add_sub_cancel, Int.mul_comm]
    have hn2 : 2 ^ ((nc * t) * st) < 2 * C.n := hn
    refine ⟨?_, ?_⟩
    · rw [ez]
      refine psum_ndvd_even hs (fun q => ?_) ?_ hM hn2 hodd
      · obtain ⟨-, l, u⟩ := hiDig_odd B st (i + 1) q hi1
        obtain ⟨a, b⟩ := hdig1 q
        constructor <;> omega_using [l, u, a, b, hpow, hpow']
      · obtain ⟨o, -, -⟩ := hiDig_odd B st (i + 1) 0 hi1
        rw [hc0, Int.add_zero]
        omega_using [o]
    · intro hd
      rw [ed] at hd
      by_cases hc1 : 1 ≤ c
      · -- Not comb `0`: the digit at tooth `0` is twice the odd higher one.
        refine psum_ndvd_even hs (fun q => ?_) ?_ hM hn2 hodd hd
        · obtain ⟨-, l, u⟩ := hiDig_odd B st (i + 1) q hi1
          obtain ⟨a, b⟩ := hdig q
          constructor <;> omega_using [l, u, a, b, hpow, hpow']
        · obtain ⟨o, -, -⟩ := hiDig_odd B st (i + 1) 0 hi1
          have ht2 : t ≤ c * t := by have := Nat.mul_le_mul_right t hc1; omega_using [this]
          rw [hc0, ite_eq_right (by omega_using [ht2, ht]), Int.sub_zero, Int.add_zero]
          omega_using [o]
      · obtain rfl : c = 0 := by omega_using [hc1]
        by_cases hi0 : i = 0
        · -- Round `0`, comb `0`: the last addition.
          subst hi0
          refine g ?_
          have e := hamb_last (B := B) (t := t) (s := st) (nc := nc) (by omega_using [hs]) hnc
          rw [← e]
          rw [← ed] at hd
          exact hd
        · -- Comb `0` of a round `i ≥ 1`: the digit at tooth `0` is odd.
          have hpow2 : (2 : Int) ^ (st - (i + 1)) ≤ 2 ^ (st - 2) := pow2_mono (by omega_using [hi0])
          have hpow3 : (2 : Int) ^ (st - 1) = 2 * 2 ^ (st - 2) := by
            rw [show st - 1 = (st - 2) + 1 by omega_using [hs], Int.pow_succ, Int.mul_comm]
          refine psum_ndvd_odd hs (fun q => ?_) ?_ hM hn2 hd
          · obtain ⟨-, l, u⟩ := hiDig_odd B st (i + 1) q hi1
            obtain ⟨a, b⟩ := hdig q
            constructor <;> omega_using [l, u, a, b, hpow2, hpow3]
          · obtain ⟨o, -, -⟩ := hiDig_odd B st (i + 1) 0 hi1
            rw [hc0, ite_eq_left ⟨by omega_using [], by omega_using [ht]⟩]
            rcases hEps_pm B (0 * st + i) with h | h <;> rw [h] <;> omega_using [o]

/-- The comb of `s ≥ 2` rounds of `N = nc t s` bits, `n < 2^N < 2 n`, on the
bits of `k + c₀` for `k < n`: every addition is safe where `n ∤ k - d` for
its first digit `d`. -/
theorem hsafeZ_of_boundS {C : Spec.Weierstrass.Curve} {t nc st k : Nat} (hs : 2 ≤ st) (hodd : C.n % 2 = 1)
    (ht : 1 ≤ t) (hnc : 1 ≤ nc) (n2 : 2 ^ (nc * t * st) < 2 * C.n) (nlt : C.n < 2 ^ (nc * t * st))
    (hk : k < C.n) :
    HSafeZ C (k + (2 ^ (nc * t * st) - 1 - C.n) / 2) t st nc
      (¬ (C.n : Int) ∣ ((k : Int) - hDig (k + (2 ^ (nc * t * st) - 1 - C.n) / 2) t st 0 0)) := by
  intro g
  refine hsafeZ_gen hs ht hnc n2 hodd fun hd => g ?_
  obtain hN1 : 1 ≤ nc * t * st := Nat.mul_pos (Nat.mul_pos hnc ht) (by omega_using [hs])
  rw [hHi_zero_eq hk (Nat.le_of_lt nlt) hodd hN1 rfl] at hd
  refine dvd_of_dvd_two hodd ?_
  have : 2 * ((k : Int) - hDig (k + (2 ^ (nc * t * st) - 1 - C.n) / 2) t st 0 0) =
      (2 * (k : Int) - C.n - 2 * hDig (k + (2 ^ (nc * t * st) - 1 - C.n) / 2) t st 0 0) + C.n := by
    omega_using []
  rw [this]
  exact Int.dvd_add hd (Int.dvd_refl _)

end VG.Proof.Weierstrass
