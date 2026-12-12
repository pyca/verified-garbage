module

public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Incomplete additions in Hamburg's comb

Hamburg's comb (`Proof/Weierstrass/Hamburg.lean`) adds round `i`'s digits
`hDig B t s c i` of the combs `c` in ascending order, in an accumulator of
the round's own. Before comb `c`, the accumulator is `hPre B t s i c`, the
digits of the combs below `c`: as the digits of `P`, signs `±1` at every
position `q s` with `q < c t` (`hPre_eq`). So `hPre ± hDig` are signs at
every position `q s` with `q < (c + 1) t`, which is odd, and less than
`2^((c + 1) t s)` in magnitude (`sgnSum_bound`, `sgnSum_odd`).

For `2^((c + 1) t s) ≤ n`, then, `n` divides neither (`hamb_safe`), nor the
accumulator for `c ≥ 1` (`hamb_safe_acc`). `P` has order `n` (`2 P = G`,
`G` of prime order `n`), so the accumulator is neither the point at infinity
nor `±` the comb's entry (`hamb_ne`): the incomplete mixed addition (e.g.
Jacobian) adds it exactly, for every comb but those few at the top that
break the bound.
-/

-- separate module: the lemma every target's comb with incomplete additions shares.

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-! ## Sums of signs -/

/-- `Σ_{q<k} e_q 2^(q s)`. -/
def sgnSum (e : Nat → Int) (s : Nat) (k : Nat) : Int := isum (fun q => e q * 2 ^ (q * s)) k

/-- Signs at every position `q s`, `q < k`, are less than `2^(k s)` in
magnitude, for `s ≥ 1`. -/
theorem sgnSum_bound {e : Nat → Int} (he : ∀ q, e q = 1 ∨ e q = -1) {s : Nat} (hs : 1 ≤ s) :
    ∀ k, -(2 ^ (k * s) : Int) < sgnSum e s k ∧ sgnSum e s k < 2 ^ (k * s)
  | 0 => by simp [sgnSum, isum]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := sgnSum_bound he hs k
    have hp : (2 : Int) ^ ((k + 1) * s) = 2 ^ (k * s) * 2 ^ s := by rw [Nat.succ_mul, Int.pow_add]
    have h2s : (2 : Int) ≤ 2 ^ s := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hs
      rw [Nat.pow_one] at h
      exact_mod_cast h
    have hpos : (0 : Int) < 2 ^ (k * s) := Int.pow_pos (by decide)
    have hm : (2 : Int) ^ (k * s) * 2 ≤ 2 ^ (k * s) * 2 ^ s := Int.mul_le_mul_of_nonneg_left h2s (by omega_using [hpos])
    unfold sgnSum at *
    rw [isum, hp]
    rcases he k with h | h <;> rw [h] <;> omega_using [h1, h2, hm]

/-- Signs at every position `q s`, `q < k`, `k ≥ 1`, sum to an odd number,
for `s ≥ 1`. -/
theorem sgnSum_odd {e : Nat → Int} (he : ∀ q, e q = 1 ∨ e q = -1) {s : Nat} (hs : 1 ≤ s) :
    ∀ k, 1 ≤ k → sgnSum e s k % 2 = 1
  | 0, h => absurd h (by decide)
  | 1, _ => by
    unfold sgnSum
    simp only [isum, Nat.zero_mul, Int.pow_zero, Int.mul_one, Int.zero_add]
    rcases he 0 with h | h <;> rw [h] <;> decide
  | k + 2, _ => by
    have ih := sgnSum_odd he hs (k + 1) (by omega_using [])
    unfold sgnSum at *
    rw [isum]
    have hev : (2 : Int) ^ ((k + 1) * s) = 2 * 2 ^ ((k + 1) * s - 1) := by
      rw [← Int.pow_succ']; congr 1; have := Nat.mul_le_mul (Nat.le_add_left 1 k) hs; omega_using [this]
    rw [hev, Int.mul_left_comm, Int.add_mul_emod_self_left]
    exact ih

/-- An odd number of magnitude below `n` is not a multiple of `n`. -/
theorem not_dvd_of_odd {n : Nat} {v : Int} (hodd : v % 2 = 1) (h1 : -(n : Int) < v) (h2 : v < n) :
    ¬ (n : Int) ∣ v := by
  rintro ⟨x, rfl⟩
  rcases Int.lt_trichotomy x 0 with hx | hx | hx
  · have : (n : Int) * x ≤ -n := by
      have := Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega_using [hx]) (Int.natCast_nonneg n)
      omega_using [this]
    omega_using [this, h1]
  · subst hx; simp at hodd
  · have : (n : Int) ≤ n * x := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega_using [hx]) (Int.natCast_nonneg n)
      omega_using [this]
    omega_using [this, h2]

/-! ## The accumulator -/

/-- Round `i`'s digits of the combs below `c`: the accumulator before comb
`c`, the combs added in ascending order. -/
def hPre (B t s i c : Nat) : Int := isum (fun x => hDig B t s x i) c

/-- The sign of position `q s` of round `i`. -/
def hSgn (B s i q : Nat) : Int := hEps B (q * s + i)

theorem hSgn_pm (B s i q : Nat) : hSgn B s i q = 1 ∨ hSgn B s i q = -1 := by
  unfold hSgn hEps; split <;> simp

/-- The accumulator and comb `c`'s digit, `σ = ±1` times, are the signs of
round `i` at every position below `(c + 1) t`, those of comb `c` times `σ`. -/
theorem hPre_add (B t s i c : Nat) (σ : Int) :
    hPre B t s i c + σ * hDig B t s c i =
      sgnSum (fun q => if q < c * t then hSgn B s i q else σ * hSgn B s i q) s ((c + 1) * t) := by
  unfold hPre sgnSum
  rw [Nat.succ_mul, isum_add_len, isum_block _ t c]
  congr 1
  · refine isum_congr fun x hx => ?_
    unfold hDig
    refine isum_congr fun j hj => ?_
    have : x * t + j < c * t := by
      have := Nat.mul_le_mul_right t (show x + 1 ≤ c by omega_using [hx])
      rw [Nat.succ_mul] at this; omega_using [this, hj]
    dsimp only
    simp only [this, ↓reduceIte]
    rw [hSgn]
  · unfold hDig
    rw [← isum_mul_left]
    refine isum_congr fun j _ => ?_
    have hn : ¬ c * t + j < c * t := by omega_using []
    dsimp only
    simp only [hn, ↓reduceIte]
    rw [hSgn, Int.mul_assoc]

theorem hPre_zero_add (B t s i c : Nat) :
    hPre B t s i c = sgnSum (hSgn B s i) s (c * t) := by
  unfold hPre sgnSum
  rw [isum_block _ t c]
  refine isum_congr fun x _ => ?_
  unfold hDig
  refine isum_congr fun j _ => ?_
  rw [hSgn]

/-- For `2^((c + 1) t s) ≤ n`, `n` divides neither `hPre ± hDig`. -/
theorem hamb_safe {n t s : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) {c : Nat}
    (hn : 2 ^ ((c + 1) * t * s) ≤ n) (B i : Nat) {σ : Int} (hσ : σ = 1 ∨ σ = -1) :
    ¬ (n : Int) ∣ hPre B t s i c + σ * hDig B t s c i := by
  rw [hPre_add]
  have he : ∀ q, (if q < c * t then hSgn B s i q else σ * hSgn B s i q) = 1 ∨
      (if q < c * t then hSgn B s i q else σ * hSgn B s i q) = -1 := fun q => by
    split
    · exact hSgn_pm B s i q
    · rcases hσ with rfl | rfl <;> rcases hSgn_pm B s i q with h | h <;> rw [h] <;> decide
  obtain ⟨h1, h2⟩ := sgnSum_bound he hs ((c + 1) * t)
  have hk : 1 ≤ (c + 1) * t := Nat.mul_le_mul (Nat.le_add_left 1 c) ht
  have hn' : (2 : Int) ^ ((c + 1) * t * s) ≤ n := by exact_mod_cast hn
  exact not_dvd_of_odd (sgnSum_odd he hs _ hk) (by omega_using [h1, hn']) (by omega_using [h2, hn'])

/-- For `c ≥ 1` and `2^(c t s) ≤ n`, `n` does not divide the accumulator. -/
theorem hamb_safe_acc {n t s : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) {c : Nat} (hc : 1 ≤ c)
    (hn : 2 ^ (c * t * s) ≤ n) (B i : Nat) : ¬ (n : Int) ∣ hPre B t s i c := by
  rw [hPre_zero_add]
  obtain ⟨h1, h2⟩ := sgnSum_bound (hSgn_pm B s i) hs (c * t)
  have hk : 1 ≤ c * t := Nat.mul_le_mul hc ht
  have hn' : (2 : Int) ^ (c * t * s) ≤ n := by exact_mod_cast hn
  exact not_dvd_of_odd (sgnSum_odd (hSgn_pm B s i) hs _ hk) (by omega_using [h1, hn'])
    (by omega_using [h2, hn'])


/-! ## One accumulator over the rounds

The comb may also add every round into one Jacobian accumulator `A`, by
Horner's rule (`A = 2 A` between two rounds), with each round's top comb left
out, and add the top combs into an accumulator `T` of their own, by Horner's
rule too: only `A + T`, at the end, then needs the complete addition. Before
comb `c` (below the top) of round `i`, `A` is `2 hAccJ (i + 1) + hPre i c`,
which, `± hDig c i`, is odd and below `2^(s (nc - 1) t)` in magnitude
(`hamb_acc_safe`); before round `i`'s top comb, `T` is `2 hAccT (i + 1)`,
which, `± hDig (nc - 1) i`, is `2^((nc - 1) t s)` times an odd number below
`2^(t s)` in magnitude (`hamb_top_safe`). An odd `n` divides neither when
those bounds are at most `n`. -/

/-- `Σ_{q<k} 2^(q s)`. -/
def gsum (s k : Nat) : Int := isum (fun q => (2 : Int) ^ (q * s)) k

/-- Sums of `±1` at the positions `q s`, `q < k`, are bounded by the sum of
the positive ones. -/
theorem sgnSum_le {e : Nat → Int} (he : ∀ q, e q = 1 ∨ e q = -1) (s : Nat) :
    ∀ k, -gsum s k ≤ sgnSum e s k ∧ sgnSum e s k ≤ gsum s k
  | 0 => by simp [sgnSum, gsum, isum]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := sgnSum_le he s k
    have hp : (0 : Int) ≤ 2 ^ (k * s) := Int.le_of_lt (Int.pow_pos (by decide))
    unfold sgnSum gsum at *
    rw [isum, isum]
    rcases he k with h | h <;> rw [h] <;> omega_using [h1, h2, hp]

theorem gsum_nonneg (s : Nat) : ∀ k, 0 ≤ gsum s k
  | 0 => by simp [gsum, isum]
  | k + 1 => by
    have := gsum_nonneg s k
    have hp : (0 : Int) ≤ 2 ^ (k * s) := Int.le_of_lt (Int.pow_pos (by decide))
    unfold gsum at *
    rw [isum]
    omega_using [this, hp]

theorem gsum_mono (s : Nat) {a b : Nat} (h : a ≤ b) :
    gsum s a ≤ gsum s b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    have hp : (0 : Int) ≤ 2 ^ ((a + d) * s) := Int.le_of_lt (Int.pow_pos (by decide))
    have := ih (Nat.le_add_right a d)
    unfold gsum at *
    rw [← Nat.add_assoc, isum]
    omega_using [this, hp]

/-- `(2^s - 1) Σ_{q<k} 2^(q s) = 2^(k s) - 1`. -/
theorem gsum_geom (s : Nat) : ∀ k, (2 ^ s - 1) * gsum s k = 2 ^ (k * s) - 1
  | 0 => by simp [gsum, isum]
  | k + 1 => by
    have ih := gsum_geom s k
    unfold gsum at *
    rw [isum, Int.mul_add, ih, Nat.succ_mul, Int.pow_add]
    grind

/-- `Σ_{x<m} 2^x X_x` for `|X_x| ≤ G` is at most `(2^m - 1) G` in magnitude. -/
theorem isum_pow_bound {X : Nat → Int} {G : Int} (hG : 0 ≤ G) (h : ∀ x, -G ≤ X x ∧ X x ≤ G) :
    ∀ m, -((2 ^ m - 1) * G) ≤ isum (fun x => 2 ^ x * X x) m ∧ isum (fun x => 2 ^ x * X x) m ≤ (2 ^ m - 1) * G
  | 0 => by simp [isum]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := isum_pow_bound hG h m
    obtain ⟨x1, x2⟩ := h m
    have hp : (0 : Int) ≤ 2 ^ m := Int.le_of_lt (Int.pow_pos (by decide))
    have a1 : 2 ^ m * X m ≤ 2 ^ m * G := Int.mul_le_mul_of_nonneg_left x2 hp
    have a2 : 2 ^ m * -G ≤ 2 ^ m * X m := Int.mul_le_mul_of_nonneg_left x1 hp
    have e : ((2 : Int) ^ (m + 1) - 1) * G = ((2 : Int) ^ m - 1) * G + 2 ^ m * G := by
      rw [Int.pow_succ]; grind
    rw [Int.mul_neg] at a2
    rw [isum, e]
    omega_using [h1, h2, a1, a2]

/-- An odd `n` dividing `2^a v` divides `v`. -/
theorem dvd_of_dvd_two_pow {n : Nat} (hodd : n % 2 = 1) {v : Int} : ∀ a, (n : Int) ∣ 2 ^ a * v → (n : Int) ∣ v
  | 0, h => by simpa using h
  | a + 1, h => by
    refine dvd_of_dvd_two_pow hodd a ?_
    obtain ⟨x, hx⟩ := h
    refine ⟨(n + 1) / 2 * x - 2 ^ a * v, ?_⟩
    have hn : ((n : Int) + 1) / 2 * 2 = n + 1 := by omega_using [hodd]
    have e : (2 : Int) ^ (a + 1) * v = 2 * (2 ^ a * v) := by rw [Int.pow_succ]; grind
    rw [e] at hx
    -- `2 (2^a v) = n x`, so `2^a v = ((n + 1) / 2) n x - n 2^a v`.
    have : (2 : Int) ^ a * v = ((n : Int) + 1) / 2 * (2 * (2 ^ a * v)) - n * (2 ^ a * v) := by
      rw [← Int.mul_assoc, Int.mul_comm (((n : Int) + 1) / 2) 2, Int.mul_comm 2, hn]; grind
    rw [this, hx]; grind

/-- Round `r` and those above it, but their top combs, by Horner's rule:
`Σ_{r≤k<s} 2^(k-r) hPre k (nc - 1)`. -/
def hAccJ (B t s nc r : Nat) : Int := isum (fun x => 2 ^ x * hPre B t s (r + x) (nc - 1)) (s - r)

/-- The top combs of round `r` and those above it, by Horner's rule. -/
def hAccT (B t s nc r : Nat) : Int := isum (fun x => 2 ^ x * hDig B t s (nc - 1) (r + x)) (s - r)

theorem hAccJ_top (B t s nc : Nat) : hAccJ B t s nc s = 0 := by simp [hAccJ, isum]

theorem hAccT_top (B t s nc : Nat) : hAccT B t s nc s = 0 := by simp [hAccT, isum]

theorem hAccJ_step {B t s nc r : Nat} (hr : r < s) :
    hAccJ B t s nc r = hPre B t s r (nc - 1) + 2 * hAccJ B t s nc (r + 1) := by
  unfold hAccJ
  rw [show s - r = s - (r + 1) + 1 by omega_using [hr], isum_succ', ← isum_mul_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]
  exact congrArg _ (isum_congr fun x _ => by
    rw [Int.pow_succ, show r + (x + 1) = r + 1 + x by omega_using []]
    rw [Int.mul_comm (2 ^ x : Int) 2, Int.mul_assoc])

theorem hAccT_step {B t s nc r : Nat} (hr : r < s) :
    hAccT B t s nc r = hDig B t s (nc - 1) r + 2 * hAccT B t s nc (r + 1) := by
  unfold hAccT
  rw [show s - r = s - (r + 1) + 1 by omega_using [hr], isum_succ', ← isum_mul_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]
  exact congrArg _ (isum_congr fun x _ => by
    rw [Int.pow_succ, show r + (x + 1) = r + 1 + x by omega_using []]
    rw [Int.mul_comm (2 ^ x : Int) 2, Int.mul_assoc])

theorem hPre_succ (B t s i c : Nat) : hPre B t s i (c + 1) = hPre B t s i c + hDig B t s c i := rfl

/-- The two accumulators add up to the rounds' sum. -/
theorem hHi_split {B t s nc : Nat} (hnc : 1 ≤ nc) (r : Nat) :
    hHi B t s nc r = hAccJ B t s nc r + hAccT B t s nc r := by
  unfold hHi hAccJ hAccT
  rw [← isum_add_fn]
  refine isum_congr fun x _ => ?_
  rw [← Int.mul_add, hRound, show nc = nc - 1 + 1 by omega_using [hnc], isum]
  rfl

theorem hPre_odd {B t s i c : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hc : 1 ≤ c) : hPre B t s i c % 2 = 1 := by
  rw [hPre_zero_add]
  exact sgnSum_odd (hSgn_pm B s i) hs _ (Nat.mul_le_mul hc ht)

theorem hPre_bound (B t s i c : Nat) :
    -gsum s (c * t) ≤ hPre B t s i c ∧ hPre B t s i c ≤ gsum s (c * t) := by
  rw [hPre_zero_add]
  exact sgnSum_le (hSgn_pm B s i) s _

theorem hAccJ_bound {B t s nc : Nat} (r : Nat) :
    -((2 ^ (s - r) - 1) * gsum s ((nc - 1) * t)) ≤ hAccJ B t s nc r ∧
      hAccJ B t s nc r ≤ (2 ^ (s - r) - 1) * gsum s ((nc - 1) * t) :=
  isum_pow_bound (gsum_nonneg s _) (fun x => hPre_bound B t s (r + x) (nc - 1)) (s - r)

theorem hAccJ_odd {B t s nc r : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hnc : 2 ≤ nc) (hr : r < s) :
    hAccJ B t s nc r % 2 = 1 := by
  rw [hAccJ_step hr]
  have := hPre_odd (B := B) (i := r) hs ht (show 1 ≤ nc - 1 by omega_using [hnc])
  omega_using [this]

/-- Before comb `c` (below the top) of round `i`, the accumulator `±` the
comb's digit, and for `c ≥ 1` or a round below the first, the accumulator
itself, are not multiples of an odd `n ≥ 2^(s (nc - 1) t)`. -/
theorem hamb_acc_safe {n t s nc : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hnc : 2 ≤ nc) (hodd : n % 2 = 1)
    (hn : 2 ^ ((nc - 1) * t * s) ≤ n) {i c : Nat} (hi : i < s) (hc : c + 1 < nc) (B : Nat)
    {σ : Int} (hσ : σ = 1 ∨ σ = -1) :
    ¬ (n : Int) ∣ 2 * hAccJ B t s nc (i + 1) + (hPre B t s i c + σ * hDig B t s c i) ∧
      ((1 ≤ c ∨ i + 1 < s) → ¬ (n : Int) ∣ 2 * hAccJ B t s nc (i + 1) + hPre B t s i c) := by
  have hG := gsum_geom s ((nc - 1) * t)
  generalize hGv : gsum s ((nc - 1) * t) = G at hG
  have hG0 : 0 ≤ G := hGv ▸ gsum_nonneg s _
  have hns : (2 : Int) ^ ((nc - 1) * t * s) ≤ n := by exact_mod_cast hn
  have hpow : (2 : Int) ^ (s - (i + 1)) * 2 ≤ 2 ^ s := by
    rw [← Int.pow_succ]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show s - (i + 1) + 1 ≤ s by omega_using [hi])
    exact_mod_cast this
  have hpos : (0 : Int) < 2 ^ (s - (i + 1)) := Int.pow_pos (by decide)
  -- `2 |hAccJ| + G ≤ (2^s - 1) G = 2^(s (nc - 1) t) - 1 < n`.
  have hJ := hAccJ_bound (B := B) (t := t) (s := s) (nc := nc) (i + 1)
  rw [hGv] at hJ
  have hmul : ((2 : Int) ^ (s - (i + 1)) * 2) * G ≤ 2 ^ s * G := Int.mul_le_mul_of_nonneg_right hpow hG0
  have hjb : 2 * ((2 ^ (s - (i + 1)) - 1) * G) + G ≤ (2 ^ s - 1) * G := by grind
  rw [Int.mul_comm (2 ^ (s - (i + 1)) : Int) 2] at hmul
  have hcap : (2 ^ s - 1) * G < n := by rw [hG, show (nc - 1) * t * s = (nc - 1) * t * s from rfl] at *; omega_using [hG, hns]
  have hJo := hAccJ_bound (B := B) (t := t) (s := s) (nc := nc) (i + 1)
  rw [hGv] at hJo
  obtain ⟨j1, j2⟩ := hJo
  have hevenJ : (2 * hAccJ B t s nc (i + 1)) % 2 = 0 := by omega_using []
  constructor
  · -- `hPre ± hDig` is odd and at most `G` in magnitude.
    have heq := hPre_add B t s i c σ
    have he : ∀ q, (if q < c * t then hSgn B s i q else σ * hSgn B s i q) = 1 ∨
        (if q < c * t then hSgn B s i q else σ * hSgn B s i q) = -1 := fun q => by
      split
      · exact hSgn_pm B s i q
      · rcases hσ with rfl | rfl <;> rcases hSgn_pm B s i q with h | h <;> rw [h] <;> decide
    obtain ⟨b1, b2⟩ := sgnSum_le he s ((c + 1) * t)
    have hmono := gsum_mono s (Nat.mul_le_mul_right t (show c + 1 ≤ nc - 1 by omega_using [hc]))
    rw [hGv] at hmono
    have hodd' := sgnSum_odd he hs ((c + 1) * t) (Nat.mul_le_mul (Nat.le_add_left 1 c) ht)
    rw [← heq] at b1 b2 hodd'
    generalize hPre B t s i c + σ * hDig B t s c i = X at b1 b2 hodd'
    generalize hAccJ B t s nc (i + 1) = Jv at j1 j2 hevenJ
    exact not_dvd_of_odd (by omega_using [hodd', hevenJ]) (by omega_using [b1, j1, hmono, hjb, hcap])
      (by omega_using [b2, j2, hmono, hjb, hcap])
  · intro hci
    have hb := hPre_bound B t s i c
    have hmono := gsum_mono s (Nat.mul_le_mul_right t (show c ≤ nc - 1 by omega_using [hc]))
    rw [hGv] at hmono
    obtain ⟨b1, b2⟩ := hb
    rcases hci with hc1 | hi1
    · have hodd' := hPre_odd (B := B) (i := i) hs ht hc1
      generalize hPre B t s i c = X at b1 b2 hodd'
      generalize hAccJ B t s nc (i + 1) = Jv at j1 j2 hevenJ
      exact not_dvd_of_odd (by omega_using [hodd', hevenJ]) (by omega_using [b1, j1, hmono, hjb, hcap])
        (by omega_using [b2, j2, hmono, hjb, hcap])
    · -- `c = 0` or not: `hPre` is `0` or odd; for `c = 0`, `2 hAccJ` with `hAccJ` odd.
      rcases Nat.eq_zero_or_pos c with rfl | hc1
      · have h0 : hPre B t s i 0 = 0 := rfl
        rw [h0, Int.add_zero]
        have hjo := hAccJ_odd (B := B) hs ht hnc hi1
        intro hd
        refine not_dvd_of_odd hjo (by omega_using [j1, hjb, hcap, hG0]) (by omega_using [j2, hjb, hcap, hG0])
          (dvd_of_dvd_two_pow hodd 1 (by simpa using hd))
      · have hodd' := hPre_odd (B := B) (i := i) hs ht hc1
        generalize hPre B t s i c = X at b1 b2 hodd'
        generalize hAccJ B t s nc (i + 1) = Jv at j1 j2 hevenJ
        exact not_dvd_of_odd (by omega_using [hodd', hevenJ]) (by omega_using [b1, j1, hmono, hjb, hcap])
          (by omega_using [b2, j2, hmono, hjb, hcap])

/-- Comb `c`'s digit is `2^(c t s)` times the signs of its teeth. -/
theorem hDig_scale (B t s c i : Nat) :
    hDig B t s c i = 2 ^ (c * t * s) * sgnSum (fun j => hEps B ((c * t + j) * s + i)) s t := by
  unfold hDig sgnSum
  rw [← isum_mul_left]
  refine isum_congr fun j _ => ?_
  rw [Nat.add_mul, Int.pow_add]; grind

/-- Before round `i`'s top comb, the tops' accumulator `±` its digit, and for
a round below the first, the accumulator itself, are not multiples of an odd
`n ≥ 2^(t s)`. -/
theorem hamb_top_safe {n t s nc : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hodd : n % 2 = 1)
    (hn : 2 ^ (t * s) ≤ n) {i : Nat} (hi : i < s) (B : Nat) {σ : Int} (hσ : σ = 1 ∨ σ = -1) :
    ¬ (n : Int) ∣ 2 * hAccT B t s nc (i + 1) + σ * hDig B t s (nc - 1) i ∧
      (i + 1 < s → ¬ (n : Int) ∣ 2 * hAccT B t s nc (i + 1)) := by
  -- Every top digit is `2^((nc - 1) t s)` times the signs of its teeth.
  let u : Nat → Int := fun k => sgnSum (fun j => hEps B (((nc - 1) * t + j) * s + k)) s t
  have hu : ∀ k, hDig B t s (nc - 1) k = 2 ^ ((nc - 1) * t * s) * u k := fun k => hDig_scale B t s (nc - 1) k
  have hepm : ∀ k j, hEps B (((nc - 1) * t + j) * s + k) = 1 ∨ hEps B (((nc - 1) * t + j) * s + k) = -1 :=
    fun k j => by unfold hEps; split <;> simp
  have hW : ∀ r, hAccT B t s nc r = 2 ^ ((nc - 1) * t * s) * isum (fun x => 2 ^ x * u (r + x)) (s - r) := by
    intro r
    unfold hAccT
    rw [← isum_mul_left]
    exact isum_congr fun x _ => by rw [hu]; grind
  have hG := gsum_geom s t
  generalize hGv : gsum s t = G at hG
  have hG0 : 0 ≤ G := hGv ▸ gsum_nonneg s _
  have hub : ∀ k, -G ≤ u k ∧ u k ≤ G := fun k => hGv ▸ sgnSum_le (hepm k) s t
  have huo : ∀ k, u k % 2 = 1 := fun k => sgnSum_odd (hepm k) hs t ht
  have hWb := isum_pow_bound hG0 (fun x => hub (i + 1 + x)) (s - (i + 1))
  have hns : (2 : Int) ^ (t * s) ≤ n := by exact_mod_cast hn
  have hpow : (2 : Int) ^ (s - (i + 1)) * 2 ≤ 2 ^ s := by
    rw [← Int.pow_succ]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show s - (i + 1) + 1 ≤ s by omega_using [hi])
    exact_mod_cast this
  have hmul : ((2 : Int) ^ (s - (i + 1)) * 2) * G ≤ 2 ^ s * G := Int.mul_le_mul_of_nonneg_right hpow hG0
  have hjb : 2 * ((2 ^ (s - (i + 1)) - 1) * G) + G ≤ (2 ^ s - 1) * G := by grind
  have hcap : (2 ^ s - 1) * G < n := by omega_using [hG, hns]
  obtain ⟨w1, w2⟩ := hWb
  constructor
  · intro hd
    rw [hW, hu, ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc, Int.mul_left_comm σ, ← Int.mul_add] at hd
    have hd' := dvd_of_dvd_two_pow hodd _ hd
    obtain ⟨b1, b2⟩ := hub i
    have hσb : -G ≤ σ * u i ∧ σ * u i ≤ G := by rcases hσ with rfl | rfl <;> omega_using [b1, b2]
    have hσo : (σ * u i) % 2 = 1 := by rcases hσ with rfl | rfl <;> have := huo i <;> omega_using [this]
    generalize σ * u i = X at hσb hσo hd'
    generalize isum (fun x => 2 ^ x * u (i + 1 + x)) (s - (i + 1)) = Wv at w1 w2 hd'
    exact not_dvd_of_odd (by omega_using [hσo]) (by omega_using [hσb, w1, hjb, hcap])
      (by omega_using [hσb, w2, hjb, hcap]) hd'
  · intro hi1 hd
    rw [hW, ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc] at hd
    have hd' := dvd_of_dvd_two_pow hodd 1 (by simpa using dvd_of_dvd_two_pow hodd _ hd)
    -- `W = u (i + 1) + 2 (…)`: odd.
    have hWo : isum (fun x => 2 ^ x * u (i + 1 + x)) (s - (i + 1)) % 2 = 1 := by
      rw [show s - (i + 1) = s - (i + 2) + 1 by omega_using [hi1], isum_succ']
      simp only [Int.pow_zero, Int.one_mul, Nat.add_zero]
      have hrest : isum (fun x => 2 ^ (x + 1) * u (i + 1 + (x + 1))) (s - (i + 2)) =
          2 * isum (fun x => 2 ^ x * u (i + 1 + (x + 1))) (s - (i + 2)) := by
        rw [← isum_mul_left]; exact isum_congr fun x _ => by rw [Int.pow_succ]; grind
      rw [hrest]; have := huo (i + 1); omega_using [this]
    generalize isum (fun x => 2 ^ x * u (i + 1 + x)) (s - (i + 1)) = Wv at w1 w2 hd' hWo
    exact not_dvd_of_odd hWo (by omega_using [w1, hjb, hcap, hG0]) (by omega_using [w2, hjb, hcap, hG0]) hd'

/-! ## As points -/

variable {C : Curve}

/-- Multiples of `P` with `2 P = G` agree only for integers congruent modulo
`n`, for `G` of prime order `n`. -/
theorem Law.zmul_dvd_half (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) {a b : Int}
    (h : zmul a P = zmul b P) : (C.n : Int) ∣ a - b := by
  have hG : onCurve C (G C) = true := by rw [← h2]; exact hC.onCurve_add hP hP
  refine hC.zmul_dvd hG hn hn0 hcop ?_
  obtain ⟨A, _, f, hf⟩ := hC.group
  refine hf.inj (hC.onCurve_zmul hG a) (hC.onCurve_zmul hG b) ?_
  have fG : f (G C) = f P + f P := by rw [← h2, hf.add hP hP]
  have hfa := congrArg f h
  rw [hC.group_zmul hf hP, hC.group_zmul hf hP] at hfa
  rw [hC.group_zmul hf hG, hC.group_zmul hf hG, fG, Lean.Grind.IntModule.zsmul_add,
    Lean.Grind.IntModule.zsmul_add, hfa]

/-- For `2^((c + 1) t s) ≤ n`, the accumulator before comb `c` of round `i`
is not `±` its point, and for `c ≥ 1`, not the point at infinity: the
incomplete addition of the point is exact. -/
theorem hamb_ne (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) {t s : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {c : Nat} (hcn : 2 ^ ((c + 1) * t * s) ≤ C.n) (B i : Nat) :
    zmul (hPre B t s i c) P ≠ zmul (hDig B t s c i) P ∧
      zmul (hPre B t s i c) P ≠ negPt (zmul (hDig B t s c i) P) ∧
      (1 ≤ c → zmul (hPre B t s i c) P ≠ .infinity) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hc h => ?_⟩
  · refine hamb_safe hs ht hcn B i (σ := -1) (Or.inr rfl) ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rwa [Int.neg_one_mul, ← Int.sub_eq_add_neg]
  · refine hamb_safe hs ht hcn B i (σ := 1) (Or.inl rfl) ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [Int.one_mul]
    rwa [Int.sub_neg] at this
  · refine hamb_safe_acc (n := C.n) hs ht hc ?_ B i ?_
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right s (Nat.mul_le_mul_right t (Nat.le_succ c)))) hcn
    · have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
      have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
      rwa [Int.sub_zero] at this

/-- `hamb_acc_safe` as points: before comb `c` (below the top) of round `i`,
the one accumulator `[2 hAccJ (i + 1) + hPre i c]P` is not `±` the comb's point,
and, for `c ≥ 1` or a round below the first, not the point at infinity. -/
theorem hamb_acc_ne (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) (hodd : C.n % 2 = 1) {t s nc : Nat}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hnc : 2 ≤ nc) (hcn : 2 ^ ((nc - 1) * t * s) ≤ C.n) {i c : Nat}
    (hi : i < s) (hc : c + 1 < nc) (B : Nat) :
    zmul (2 * hAccJ B t s nc (i + 1) + hPre B t s i c) P ≠ zmul (hDig B t s c i) P ∧
      zmul (2 * hAccJ B t s nc (i + 1) + hPre B t s i c) P ≠ negPt (zmul (hDig B t s c i) P) ∧
      ((1 ≤ c ∨ i + 1 < s) → zmul (2 * hAccJ B t s nc (i + 1) + hPre B t s i c) P ≠ .infinity) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hci h => ?_⟩
  · refine (hamb_acc_safe hs ht hnc hodd hcn hi hc B (σ := -1) (Or.inr rfl)).1 ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rwa [Int.neg_one_mul, ← Int.add_assoc, ← Int.sub_eq_add_neg]
  · refine (hamb_acc_safe hs ht hnc hodd hcn hi hc B (σ := 1) (Or.inl rfl)).1 ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [Int.one_mul, ← Int.add_assoc]
    rwa [Int.sub_neg] at this
  · refine (hamb_acc_safe hs ht hnc hodd hcn hi hc B (σ := 1) (Or.inl rfl)).2 hci ?_
    have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
    rwa [Int.sub_zero] at this

/-- `hamb_top_safe` as points: before round `i`'s top comb, the tops'
accumulator `[2 hAccT (i + 1)]P` is not `±` its point, and, below the first
round, not the point at infinity. -/
theorem hamb_top_ne (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) (hodd : C.n % 2 = 1) {t s nc : Nat}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hcn : 2 ^ (t * s) ≤ C.n) {i : Nat} (hi : i < s) (B : Nat) :
    zmul (2 * hAccT B t s nc (i + 1)) P ≠ zmul (hDig B t s (nc - 1) i) P ∧
      zmul (2 * hAccT B t s nc (i + 1)) P ≠ negPt (zmul (hDig B t s (nc - 1) i) P) ∧
      (i + 1 < s → zmul (2 * hAccT B t s nc (i + 1)) P ≠ .infinity) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hi1 h => ?_⟩
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := -1) (Or.inr rfl)).1 ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rwa [Int.neg_one_mul, ← Int.sub_eq_add_neg]
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).1 ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [Int.one_mul]
    rwa [Int.sub_neg] at this
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).2 hi1 ?_
    have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
    rwa [Int.sub_zero] at this

/-- `hamb_top_ne` times `2^i`: before round `i`'s top comb, `T` is not `±` its
entry, and below the first round, not the point at infinity. -/
theorem hamb_topC_ne (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) (hodd : C.n % 2 = 1) {t s nc : Nat}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hcn : 2 ^ (t * s) ≤ C.n) {i : Nat} (hi : i < s) (B : Nat) :
    zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ zmul (2 ^ i * hDig B t s (nc - 1) i) P ∧
      zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ negPt (zmul (2 ^ i * hDig B t s (nc - 1) i) P) ∧
      (i + 1 < s → zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ .infinity) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hi1 h => ?_⟩
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := -1) (Or.inr rfl)).1 ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [← Int.mul_sub] at this
    have := dvd_of_dvd_two_pow hodd i this
    rwa [Int.neg_one_mul, ← Int.sub_eq_add_neg]
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).1 ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [show ∀ a b : Int, 2 ^ i * a - -(2 ^ i * b) = 2 ^ i * (a + 1 * b) from fun a b => by grind] at this
    exact dvd_of_dvd_two_pow hodd i this
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).2 hi1 ?_
    have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
    rw [Int.sub_zero] at this
    exact dvd_of_dvd_two_pow hodd i this

end VG.Proof.Weierstrass
