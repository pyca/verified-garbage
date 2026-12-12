module

public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb's mixed additions, of two rounds, never add a point to itself

With a formula that fails for equal points (Jacobian mixed addition) and
for the point at infinity, Hamburg's comb (`Proof/Weierstrass/Hamburg.lean`)
of `s = 2` rounds, adding the digits of round `1`, then twice the sum and
those of round `0`, comb `nc - 1` first, needs the sum `z` before comb `c`'s
digit `d` neither `O` nor `d`'s point: `n ∤ z` and `n ∤ z - d`, for the
order `n` of `P`.

Write `M = nc t`, `N = 2 M`, and for the bit `p` of `B` its sign `ε_p`. In
round `1` both `z` and `z - d` are `Σ_{a ≤ q < M} g_q 4^q` with `g_q = ±1`
from some `a` on (the teeth `q` of the combs added, `d`'s negated): their
lowest term makes them nonzero, and they are below `4^M / 3 < n` (for
`2^N < 2 n`) in absolute value (`hamb2_r1`). In round `0`, `z` is
`Σ_{q<M} (2 ε_{2q+1} + h_q) 4^q` with `h_q ∈ {-1, 0, 1}` and `h_0 = 0`
unless comb `0` has been added: so `z ≡ 2 (mod 4)`, even, nonzero and below
`4^M = 2^N < 2 n`, and `n`, odd, does not divide it; the same holds of
`z - d` but for comb `0` (`hamb2_r0`). For comb `0` of round `0`, the last
addition, `z + d` is every bit's term, `2 B + 1 - 2^N`, so that `n ∣ z - d`
exactly when `2 B + 1 - 2^N ≡ 2 d`, which `hamb2_last` writes as
`z - d = hHi 0 - 2 d`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## Sums of digits times powers of four -/

/-- `Σ_{q<M} g_q 4^q`. -/
def qsum (g : Nat → Int) (M : Nat) : Int := isum (fun q => g q * 2 ^ (q * 2)) M

theorem pow4_succ (q : Nat) : (2 : Int) ^ ((q + 1) * 2) = 4 * 2 ^ (q * 2) := by
  rw [Nat.succ_mul, Int.pow_add]; rw [Int.mul_comm]; rfl

/-- With digits in `[-1, 1]`: `3 |Σ| ≤ 4^M - 1`. -/
theorem qsum_bound1 {g : Nat → Int} (hg : ∀ q, -1 ≤ g q ∧ g q ≤ 1) :
    ∀ M, 3 * qsum g M ≤ 2 ^ (M * 2) - 1 ∧ -(2 ^ (M * 2) - 1) ≤ 3 * qsum g M
  | 0 => by simp [qsum, isum]
  | M + 1 => by
    obtain ⟨h1, h2⟩ := qsum_bound1 hg M
    have e : qsum g (M + 1) = qsum g M + g M * 2 ^ (M * 2) := rfl
    rw [e, pow4_succ]
    obtain ⟨a, b⟩ := hg M
    have hp : (0 : Int) < 2 ^ (M * 2) := Int.pow_pos (by decide)
    generalize (2 : Int) ^ (M * 2) = P at *
    generalize qsum g M = S at *
    have l1 : g M * P ≤ P := by
      have := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp); rwa [Int.one_mul] at this
    have l2 : -P ≤ g M * P := by
      have := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt hp); rwa [Int.neg_mul, Int.one_mul] at this
    constructor <;> omega_using [h1, h2, l1, l2]

/-- With digits in `[-3, 3]`: `|Σ| ≤ 4^M - 1`. -/
theorem qsum_bound3 {g : Nat → Int} (hg : ∀ q, -3 ≤ g q ∧ g q ≤ 3) :
    ∀ M, qsum g M ≤ 2 ^ (M * 2) - 1 ∧ -(2 ^ (M * 2) - 1) ≤ qsum g M
  | 0 => by simp [qsum, isum]
  | M + 1 => by
    obtain ⟨h1, h2⟩ := qsum_bound3 hg M
    have e : qsum g (M + 1) = qsum g M + g M * 2 ^ (M * 2) := rfl
    rw [e, pow4_succ]
    obtain ⟨a, b⟩ := hg M
    have hp : (0 : Int) < 2 ^ (M * 2) := Int.pow_pos (by decide)
    generalize (2 : Int) ^ (M * 2) = P at *
    generalize qsum g M = S at *
    have l1 : g M * P ≤ 3 * P := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
    have l2 : -3 * P ≤ g M * P := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt hp)
    constructor <;> omega_using [h1, h2, l1, l2]

/-- The sum from `a` on, as `4^a` times the sum of the digits from `a`. -/
theorem qsum_shift (g : Nat → Int) (a b : Nat) :
    qsum g (a + b) = qsum g a + 2 ^ (a * 2) * qsum (fun x => g (a + x)) b := by
  unfold qsum
  rw [isum_add_len, ← isum_mul_left]
  congr 1
  refine isum_congr fun x _ => ?_
  rw [Nat.add_mul, Int.pow_add]; grind

/-- The sum of digits all zero. -/
theorem qsum_zero {g : Nat → Int} : ∀ {a : Nat}, (∀ q < a, g q = 0) → qsum g a = 0
  | 0, _ => rfl
  | a + 1, h => by
    show qsum g a + g a * 2 ^ (a * 2) = 0
    rw [qsum_zero (fun q hq => h q (by omega_using [hq])), h a (by omega_using [])]; simp

/-- The sum is its first digit plus four times the rest. -/
theorem qsum_succ' (g : Nat → Int) (b : Nat) : qsum g (b + 1) = g 0 + 4 * qsum (fun x => g (1 + x)) b := by
  rw [Nat.add_comm, qsum_shift]
  simp [qsum, isum]

/-- Round `1`'s sums: digits `±1` from `a < M` on, zero below `a`, in `[-1, 1]`:
`n` (with `4^M < 2 n + 1`... `4^M ≤ 2 n`) does not divide the sum. -/
theorem qsum_ndvd1 {g : Nat → Int} (hg : ∀ q, -1 ≤ g q ∧ g q ≤ 1) {a M n : Nat}
    (h0 : ∀ q < a, g q = 0) (ha : g a = 1 ∨ g a = -1) (haM : a < M) (hn : 2 ^ (M * 2) < 2 * n) :
    ¬ (n : Int) ∣ qsum g M := by
  rintro ⟨m, hm⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = a + (b + 1) := ⟨M - a - 1, by omega_using [haM]⟩
  have hs := qsum_shift g a (b + 1)
  rw [qsum_zero h0, Int.zero_add, qsum_succ'] at hs
  simp only [Nat.add_zero] at hs
  have hp : (0 : Int) < 2 ^ (a * 2) := Int.pow_pos (by decide)
  -- Nonzero: `g a + 4 r ≠ 0`.
  have hnz : qsum g (a + (b + 1)) ≠ 0 := by
    rw [hs]
    intro h
    rcases Int.mul_eq_zero.mp h with h | h
    · exact absurd h (Int.ne_of_gt hp)
    · omega_using [ha, h]
  -- `|Σ| < n`.
  obtain ⟨u1, u2⟩ := qsum_bound1 hg (a + (b + 1))
  have hn' : ((2 ^ ((a + (b + 1)) * 2) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  push_cast at hn'
  rw [hm] at hnz u1 u2
  have hm0 : m ≠ 0 := fun h => hnz (by rw [h, Int.mul_zero])
  rcases Int.lt_or_lt_of_ne hm0 with h | h
  · have : (n : Int) * m ≤ -n := by
      have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega_using [h]) (Int.natCast_nonneg n)
      rwa [Int.mul_neg, Int.mul_one] at this
    omega_using [this, u2, hn']
  · have : (n : Int) ≤ n * m := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega_using [h]) (Int.natCast_nonneg n)
      rwa [Int.mul_one] at this
    omega_using [this, u1, hn']

/-- Round `0`'s sums: digits `2 e_q + h_q`, `e_q = ±1`, `h_q ∈ [-1, 1]`,
`h_0 = 0`: for odd `n` with `4^M < 2 n`, `n` does not divide the sum. -/
theorem qsum_ndvd0 {e h : Nat → Int} (he : ∀ q, e q = 1 ∨ e q = -1) (hh : ∀ q, -1 ≤ h q ∧ h q ≤ 1)
    (h0 : h 0 = 0) {M n : Nat} (hM : 1 ≤ M) (hn : 2 ^ (M * 2) < 2 * n) (hodd : n % 2 = 1) :
    ¬ (n : Int) ∣ qsum (fun q => 2 * e q + h q) M := by
  rintro ⟨m, hm⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega_using [hM]⟩
  have hs := qsum_succ' (fun q => 2 * e q + h q) b
  simp only [h0, Int.add_zero] at hs
  obtain ⟨u1, u2⟩ := qsum_bound3 (g := fun q => 2 * e q + h q)
    (fun q => by rcases he q with h1 | h1 <;> obtain ⟨a1, a2⟩ := hh q <;> rw [h1] <;> omega_using [a1, a2])
    (b + 1)
  have hn' : ((2 ^ ((b + 1) * 2) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  push_cast at hn'
  have he0 := he 0
  rw [hm] at hs u1 u2
  generalize qsum (fun x => 2 * e (1 + x) + h (1 + x)) b = r at hs
  have hodd' : (n : Int) % 2 = 1 := by exact_mod_cast hodd
  -- `n m ≡ 2 (mod 4)`: `m ≠ 0`, and `|n m| < 2 n` makes `m = ±1`, `n m` odd.
  rcases Int.lt_trichotomy m 0 with h | h | h
  · have : (n : Int) * m ≤ -n := by
      have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega_using [h]) (Int.natCast_nonneg n)
      rwa [Int.mul_neg, Int.mul_one] at this
    have hm1 : m = -1 := by
      refine Classical.byContradiction fun hne => ?_
      have : (n : Int) * m ≤ -2 * n := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -2 by omega_using [h, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) (-2)] at this; exact this
      omega_using [this, u2, hn']
    rw [hm1, Int.mul_neg, Int.mul_one] at hs
    rcases he0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs, hodd']
  · rw [h, Int.mul_zero] at hs
    rcases he0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs]
  · have hm1 : m = 1 := by
      refine Classical.byContradiction fun hne => ?_
      have : 2 * (n : Int) ≤ n * m := by
        have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega_using [h, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) 2] at this; exact this
      omega_using [this, u1, hn']
    rw [hm1, Int.mul_one] at hs
    rcases he0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs, hodd']

/-! ## The comb's sums as such sums -/

/-- The digit of comb `c` in round `i` of two: its teeth `q = c t + j`, signs
`ε_{2q+i}`, times `4^q`. -/
theorem hDig_qsum (B t c i : Nat) :
    hDig B t 2 c i = qsum (fun q => if c * t ≤ q ∧ q < c * t + t then hEps B (q * 2 + i) else 0) (c * t + t) := by
  rw [qsum_shift, qsum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])]), Int.zero_add]
  unfold hDig qsum
  rw [← isum_mul_left]
  refine isum_congr fun j hj => ?_
  dsimp only
  rw [ite_eq_left (by omega_using [hj]), Nat.add_mul, Int.pow_add]
  grind

/-- A sum of digits zero from `a` on, to `M ≥ a`. -/
theorem qsum_ext {g : Nat → Int} {a M : Nat} (haM : a ≤ M) (h : ∀ q, a ≤ q → g q = 0) :
    qsum g M = qsum g a := by
  obtain ⟨b, rfl⟩ : ∃ b, M = a + b := ⟨M - a, by omega_using [haM]⟩
  rw [qsum_shift, qsum_zero (g := fun x => g (a + x)) (fun q _ => h _ (by omega_using [])), Int.mul_zero,
    Int.add_zero]

theorem qsum_add (f g : Nat → Int) (M : Nat) : qsum (fun q => f q + g q) M = qsum f M + qsum g M := by
  unfold qsum
  rw [← isum_add_fn]
  exact isum_congr fun q _ => by rw [Int.add_mul]

theorem qsum_neg (f : Nat → Int) (M : Nat) : qsum (fun q => -f q) M = -qsum f M := by
  unfold qsum
  rw [← Int.neg_one_mul, ← isum_mul_left]
  exact isum_congr fun q _ => by rw [Int.neg_mul, Int.neg_mul, Int.one_mul]

theorem qsum_congr {f g : Nat → Int} {M : Nat} (h : ∀ q < M, f q = g q) : qsum f M = qsum g M :=
  isum_congr fun q hq => by rw [h q hq]

/-- The digit of comb `c`, as a sum to any `M ≥ (c + 1) t`. -/
theorem hDig_qsumN (B t c i : Nat) {M : Nat} (hM : c * t + t ≤ M) :
    hDig B t 2 c i = qsum (fun q => if c * t ≤ q ∧ q < c * t + t then hEps B (q * 2 + i) else 0) M := by
  rw [hDig_qsum]
  refine (qsum_ext hM fun q hq => ?_).symm
  exact ite_eq_right (by omega_using [hq])

/-- The digits of combs `j` to `nc - 1` of round `i`. -/
theorem hPartT_qsum (B t nc i : Nat) : ∀ j, j ≤ nc →
    hPartT B t 2 nc i j = qsum (fun q => if j * t ≤ q then hEps B (q * 2 + i) else 0) (nc * t)
  | j, hj => by
    induction h : nc - j generalizing j with
    | zero =>
      have : j = nc := by omega_using [h, hj]
      subst this
      rw [hPartT_top, qsum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])])]
    | succ m ih =>
      have hj1 : j + 1 ≤ nc := by omega_using [h]
      have e := hPartT_step (B := B) (t := t) (s := 2) (i := i) (show 1 ≤ j + 1 by omega_using []) hj1
      rw [Nat.add_sub_cancel] at e
      have hjt : j * t + t ≤ nc * t := by
        have := Nat.mul_le_mul_right t hj1; rw [Nat.succ_mul] at this; exact this
      rw [e, ih (j + 1) hj1 (by omega_using [h]), hDig_qsumN B t j i hjt, ← qsum_add]
      refine qsum_congr fun q _ => ?_
      rw [Nat.succ_mul]
      by_cases h1 : j * t ≤ q <;> by_cases h2 : q < j * t + t <;> simp [h1, h2] <;> omega_using [h1, h2]

/-- Round `i`'s digits, all of them. -/
theorem hRound_qsum (B t nc i : Nat) :
    hRound B t 2 nc i = qsum (fun q => hEps B (q * 2 + i)) (nc * t) := by
  rw [← hPartT_zero, hPartT_qsum B t nc i 0 (Nat.zero_le _)]
  exact qsum_congr fun q _ => by simp

/-- The rounds from `1` on, of two: round `1`'s digits. -/
theorem hHi_one (B t nc : Nat) : hHi B t 2 nc 1 = hRound B t 2 nc 1 := by
  unfold hHi; simp [isum]

theorem hEps_pm (B p : Nat) : hEps B p = 1 ∨ hEps B p = -1 := by
  unfold hEps; split <;> simp

/-- A sign where `P` holds, less one where `Q` does, never both. -/
theorem pm_bound {P Q : Prop} [Decidable P] [Decidable Q] {x y : Int} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (h : ¬ (P ∧ Q)) :
    -1 ≤ (if P then x else 0) + -(if Q then y else 0) ∧ (if P then x else 0) + -(if Q then y else 0) ≤ 1 := by
  by_cases hp : P <;> by_cases hq : Q
  · exact absurd ⟨hp, hq⟩ h
  · rw [ite_eq_left hp, ite_eq_right hq]; omega_using [hx]
  · rw [ite_eq_right hp, ite_eq_left hq]; omega_using [hy]
  · rw [ite_eq_right hp, ite_eq_right hq]; decide

/-! ## The additions -/

variable {B t nc n : Nat}

/-- Round `1`: before comb `j - 1` (`1 ≤ j < nc`), the sum `hPartT … 1 j` of
combs `j` up, and that less comb `j - 1`'s digit, are not multiples of `n`. -/
theorem hamb2_r1 (ht : 1 ≤ t) (hn : 2 ^ (nc * t * 2) < 2 * n) {j : Nat} (hj1 : 1 ≤ j) (hj : j < nc) :
    ¬ (n : Int) ∣ hPartT B t 2 nc 1 j ∧ ¬ (n : Int) ∣ (hPartT B t 2 nc 1 j - hDig B t 2 (j - 1) 1) := by
  have hjt : j * t < nc * t := Nat.mul_lt_mul_of_pos_right hj ht
  refine ⟨?_, ?_⟩
  · rw [hPartT_qsum B t nc 1 j (Nat.le_of_lt hj)]
    refine qsum_ndvd1 (a := j * t) (fun q => ?_) (fun q hq => by rw [ite_eq_right (by omega_using [hq])])
      (by rw [ite_eq_left (Nat.le_refl _)]; exact hEps_pm _ _) hjt hn
    split
    · rcases hEps_pm B (q * 2 + 1) with h | h <;> rw [h] <;> decide
    · decide
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega_using [hj1]⟩
    rw [Nat.add_sub_cancel, hPartT_qsum B t nc 1 (c + 1) (Nat.le_of_lt hj), hDig_qsumN B t c 1 (by rw [← Nat.succ_mul]; exact Nat.le_of_lt hjt),
      Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add]
    have hct : c * t < nc * t := by
      have := Nat.mul_le_mul_right t (show c ≤ c + 1 by omega_using []); omega_using [this, hjt]
    refine qsum_ndvd1 (a := c * t) (fun q => ?_) (fun q hq => ?_) ?_ hct hn
    · rw [Nat.succ_mul]
      by_cases h1 : c * t + t ≤ q <;> by_cases h2 : c * t ≤ q <;> simp only [h1, h2, ite_true, ite_false,
        true_and, false_and] <;> (try rw [ite_eq_left (by omega_using [h1])]) <;>
        (try rw [ite_eq_right (by omega_using [h1, h2])]) <;>
        rcases hEps_pm B (q * 2 + 1) with h | h <;> simp [h]
    · rw [Nat.succ_mul, ite_eq_right (by omega_using [hq]), ite_eq_right (by omega_using [hq])]; simp
    · rw [Nat.succ_mul, ite_eq_right (by omega_using [ht]), ite_eq_left ⟨Nat.le_refl _, by omega_using [ht]⟩]
      rcases hEps_pm B (c * t * 2 + 1) with h | h <;> simp [h]

/-- Round `0`: before comb `j - 1` (`1 ≤ j ≤ nc`), `z = 2 hHi 1 + hPartT … 0 j`
is not a multiple of odd `n`, nor (but for `j = 1`, comb `0`, the last) is
`z` less comb `j - 1`'s digit. -/
theorem hamb2_r0 (ht : 1 ≤ t) (hn : 2 ^ (nc * t * 2) < 2 * n) (hodd : n % 2 = 1) {j : Nat} (hj1 : 1 ≤ j)
    (hj : j ≤ nc) :
    ¬ (n : Int) ∣ (2 * hHi B t 2 nc 1 + hPartT B t 2 nc 0 j) ∧
      (2 ≤ j → ¬ (n : Int) ∣ (2 * hHi B t 2 nc 1 + hPartT B t 2 nc 0 j - hDig B t 2 (j - 1) 0)) := by
  have hM : 1 ≤ nc * t := by
    have := Nat.mul_le_mul hj ht; omega_using [this, hj1]
  have r1 : 2 * hHi B t 2 nc 1 = qsum (fun q => 2 * hEps B (q * 2 + 1)) (nc * t) := by
    rw [hHi_one, hRound_qsum]
    unfold qsum
    rw [← isum_mul_left]
    exact isum_congr fun q _ => by rw [Int.mul_assoc]
  refine ⟨?_, fun hj2 => ?_⟩
  · rw [r1, hPartT_qsum B t nc 0 j hj, ← qsum_add]
    refine qsum_ndvd0 (fun q => hEps_pm B _) (fun q => ?_) ?_ hM hn hodd
    · split
      · rcases hEps_pm B (q * 2 + 0) with h | h <;> rw [h] <;> decide
      · decide
    · rw [ite_eq_right (by have := Nat.mul_le_mul_right t hj1; omega_using [this, ht])]
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega_using [hj1]⟩
    have hjt : (c + 1) * t ≤ nc * t := Nat.mul_le_mul_right t hj
    rw [Nat.add_sub_cancel, r1, hPartT_qsum B t nc 0 (c + 1) hj, hDig_qsumN B t c 0 (by rw [← Nat.succ_mul]; exact hjt),
      Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add, ← qsum_add]
    have ht1 : t ≤ c * t := by have := Nat.mul_le_mul_right t (show 1 ≤ c by omega_using [hj2]); omega_using [this]
    rw [qsum_congr (g := fun q => 2 * hEps B (q * 2 + 1) + ((if (c + 1) * t ≤ q then hEps B (q * 2 + 0) else 0) +
      -if c * t ≤ q ∧ q < c * t + t then hEps B (q * 2 + 0) else 0)) (fun q _ => by rw [Int.add_assoc])]
    refine qsum_ndvd0 (e := fun q => hEps B (q * 2 + 1)) (fun q => hEps_pm B _) (fun q => ?_) ?_ hM hn hodd
    · exact pm_bound (hEps_pm B _) (hEps_pm B _) fun ⟨a, b⟩ => by rw [Nat.succ_mul] at a; omega_using [a, b]
    · rw [ite_eq_right (by rw [Nat.succ_mul]; omega_using [ht, ht1]), ite_eq_right (by omega_using [ht, ht1])]; decide

/-- Round `0`, comb `0` (the last addition): `z - d = hHi 0 - 2 d`. -/
theorem hamb2_last (hnc : 1 ≤ nc) :
    2 * hHi B t 2 nc 1 + hPartT B t 2 nc 0 1 - hDig B t 2 0 0 = hHi B t 2 nc 0 - 2 * hDig B t 2 0 0 := by
  have e1 := hHi_step (B := B) (t := t) (s := 2) (nc := nc) (r := 0) (by decide)
  have e2 := hPartT_step (B := B) (t := t) (s := 2) (nc := nc) (i := 0) (j := 1) (by decide) hnc
  rw [hPartT_zero, Nat.sub_self] at e2
  rw [Nat.zero_add] at e1
  rw [e1, e2]
  omega_using []

/-! ## Every addition of the comb -/

/-- The sums of the comb never meet a multiple of `n` where `g` holds: before
the addition of comb `j - 1` of round `i` (`j < nc` in the first round, whose
last comb's entry starts the sum), the sum is not `O`, and not the entry. -/
def HSafeZ (C : Spec.Weierstrass.Curve) (B w st nc : Nat) (g : Prop) : Prop :=
  g → ∀ i < st, ∀ j, 1 ≤ j → j ≤ nc → (j < nc ∨ i + 1 < st) →
    ¬ (C.n : Int) ∣ (2 * hHi B w st nc (i + 1) + hPartT B w st nc i j) ∧
    ¬ (C.n : Int) ∣ (2 * hHi B w st nc (i + 1) + hPartT B w st nc i j - hDig B w st (j - 1) i)

/-- With two rounds, every mixed addition of the comb is safe (`HSafeZ`)
where the last is: where `n ∤ hHi 0 - 2 d` for the last digit `d`. -/
theorem hsafeZ_two {C : Spec.Weierstrass.Curve} {B t nc st : Nat} (h2 : st = 2) (ht : 1 ≤ t) (hnc : 1 ≤ nc)
    (hn : 2 ^ (nc * t * st) < 2 * C.n) (hodd : C.n % 2 = 1) :
    HSafeZ C B t st nc (¬ (C.n : Int) ∣ (hHi B t st nc 0 - 2 * hDig B t st 0 0)) := by
  subst h2
  intro g i hi j hj1 hjn hor
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega_using [hi]
  · obtain ⟨a, b⟩ := hamb2_r0 (B := B) ht hn hodd hj1 hjn
    refine ⟨a, fun hd => ?_⟩
    by_cases h2 : 2 ≤ j
    · exact b h2 hd
    · obtain rfl : j = 1 := by omega_using [h2, hj1]
      rw [hamb2_last hnc] at hd
      exact g hd
  · have hj : j < nc := by omega_using [hor]
    obtain ⟨a, b⟩ := hamb2_r1 (B := B) ht hn hj1 hj
    rw [show (1 : Nat) + 1 = 2 from rfl, hHi_top, Int.mul_zero, Int.zero_add]
    exact ⟨a, b⟩

/-- `n ∣ 2 x` gives `n ∣ x` for odd `n`. -/
theorem dvd_of_dvd_two {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) : (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega_using [hodd]
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega_using []
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

/-- `hHi 0 = 2 k - n` for the bits of `B = k + c₀`, `k < n ≤ 2^N`, `n` odd. -/
theorem hHi_zero_eq {B t s nc n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ (nc * t * s)) (hodd : n % 2 = 1)
    (hN1 : 1 ≤ nc * t * s) (hB : B = k + (2 ^ (nc * t * s) - 1 - n) / 2) :
    hHi B t s nc 0 = 2 * (k : Int) - n := by
  rw [hHi_zero, show (2 : Int) ^ (nc * t * s) = ((2 ^ (nc * t * s) : Nat) : Int) from
    (Int.natCast_pow 2 _).symm]
  have hev : 2 ^ (nc * t * s) = 2 ^ (nc * t * s - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega_using [hN1]
  generalize 2 ^ (nc * t * s - 1) = X at hev
  generalize 2 ^ (nc * t * s) = M at hN hB hev ⊢
  have hM : B < M := by omega_using [hk, hN, hodd, hB]
  rw [Nat.mod_eq_of_lt hM, hB]
  have e0 : 2 * (k + (M - 1 - n) / 2) + 1 + n = 2 * k + M := by omega_using [hk, hN, hodd, hev]
  omega_using [e0]

/-- The comb of two rounds of `N = 2 nc t` bits, `n < 2^N < 2 n`, on the bits
of `k + c₀` for `k < n`: every addition is safe where `n ∤ k - d` for its
first digit `d`. -/
theorem hsafeZ_of_bound {C : Spec.Weierstrass.Curve} {t nc k : Nat} (hodd : C.n % 2 = 1) (ht : 1 ≤ t)
    (hnc : 1 ≤ nc) (n2 : 2 ^ (nc * t * 2) < 2 * C.n) (nlt : C.n < 2 ^ (nc * t * 2)) (hk : k < C.n) :
    HSafeZ C (k + (2 ^ (nc * t * 2) - 1 - C.n) / 2) t 2 nc
      (¬ (C.n : Int) ∣ ((k : Int) - hDig (k + (2 ^ (nc * t * 2) - 1 - C.n) / 2) t 2 0 0)) := by
  intro g
  refine hsafeZ_two rfl ht hnc n2 hodd fun hd => g ?_
  obtain hN1 : 1 ≤ nc * t * 2 := Nat.mul_pos (Nat.mul_pos hnc ht) (by decide)
  rw [hHi_zero_eq hk (Nat.le_of_lt nlt) hodd hN1 rfl] at hd
  refine dvd_of_dvd_two hodd ?_
  have : 2 * ((k : Int) - hDig (k + (2 ^ (nc * t * 2) - 1 - C.n) / 2) t 2 0 0) =
      (2 * (k : Int) - C.n - 2 * hDig (k + (2 ^ (nc * t * 2) - 1 - C.n) / 2) t 2 0 0) + C.n := by omega_using []
  rw [this]
  exact Int.dvd_add hd (Int.dvd_refl _)

/-- The first digit of a comb of six teeth two bits apart is at most `1365`. -/
theorem hDig62_le (B : Nat) : -1365 ≤ hDig B 6 2 0 0 ∧ hDig B 6 2 0 0 ≤ 1365 := by
  have e0 := hEps_pm B ((0 * 6 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 6 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 6 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 6 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 6 + 4) * 2 + 0)
  have e5 := hEps_pm B ((0 * 6 + 5) * 2 + 0)
  simp only [hDig, isum]
  omega

/-- The comb of six teeth and two rounds gives `[k]G`, for `k < 2^L ≤ 2 n`,
but for `k mod n` one of `k₁` and `n - k₁`, where its first digit `d`
is `k` only for `k₁` (`lo`), and `k - n` only for `n - k₁` (`hi`): `n ∤ k mod n - d`. -/
theorem safe62 {n c0 k1 L : Nat} (hn : 1366 ≤ n) (hL : 2 ^ L ≤ 2 * n) (hk1 : 1 ≤ k1) (hk1' : k1 < 1366)
    (h2 : 2 ^ L ≤ 2 * n - k1)
    (lo : ∀ k < 1366, k ≠ k1 → hDig (k + c0) 6 2 0 0 ≠ (k : Int))
    (hi : ∀ j < 1366, j ≠ k1 - 1 → hDig (n - 1 - j + c0) 6 2 0 0 ≠ ((n - 1 - j : Nat) : Int) - n) :
    ∀ k < 2 ^ L, k ≠ k1 → k ≠ n + k1 → k ≠ n - k1 →
      ¬ (n : Int) ∣ (((k % n : Nat) : Int) - hDig (k % n + c0) 6 2 0 0) := by
  intro k hk a1 a4 a2
  have hk2 : k < 2 * n := Nat.lt_of_lt_of_le hk hL
  have hm : k % n = k ∨ (n ≤ k ∧ k % n = k - n) := by
    by_cases h : k < n
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr ⟨Nat.le_of_not_lt h,
        by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (show k - n < n by omega)]⟩
  have hkn : k % n < n := Nat.mod_lt _ (by omega)
  generalize k % n = r at hm hkn ⊢
  intro ⟨m, hmm⟩
  obtain ⟨b1, b2⟩ := hDig62_le (r + c0)
  generalize hdd : hDig (r + c0) 6 2 0 0 = d at b1 b2 hmm
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 1 with h | h
    · have : 0 ≤ m := by
        refine Classical.byContradiction fun hneg => ?_
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show (0 : Int) ≤ n by omega)
        omega
      omega
    · rcases Int.lt_or_le m 2 with h' | h'
      · omega
      · have := Int.mul_le_mul_of_nonneg_left h' (show (0 : Int) ≤ n by omega)
        omega
  rcases hm01 with rfl | rfl
  · have e : (r : Int) = d := by omega
    refine lo r (by omega) (fun e' => ?_) (by rw [hdd]; exact e.symm)
    rcases hm with e1 | e1 <;> omega
  · have e : (r : Int) = n + d := by omega
    refine hi (n - 1 - r) (by omega) (fun e' => ?_) ?_
    · rcases hm with e1 | e1 <;> omega
    · rw [show n - 1 - (n - 1 - r) = r by omega, hdd]; omega

end VG.Proof.Weierstrass
