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

end VG.Proof.Weierstrass
