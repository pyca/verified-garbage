module

public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Proof.Weierstrass.HambStride
public import VerifiedGarbage.Proof.P521.HComb6Safe
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.Framework.Omega

/-! # p521: the sums of the signed comb in 4 rounds are multiples of `n` for two scalars

The (22, 6, 4) comb reads `N = 528` bits, so `2^N` is not below `2 n` and the
bound of `Proof/Weierstrass/HambSafe.lean` does not apply. As
`HComb6Safe.lean` does for two rounds, the kernel checks that no multiple of
`n` in reach has digits of the shape of the comb's sums (`decCheck`): a
tooth's digit to the base `16`, of up to four signs, is two to the base `4`
(`psum4_qsum`). But for the additions of combs `1` and `0` of round `0`, the
sum is `2 k - n` less the low combs' digits: there `k` would have to be in
reach of `n / 2`, whose bits are not those digits' (`low_ne64`), or, for the
last addition, be the first digit modulo `n`, which it is for `k = 986863` and
`k = n - 986863` only (`first_ne64`): the code sets their results.
-/

-- separate module: the kernel's checks of the comb's sums, the curve's and not the target's, which no change
-- to a proof that uses them should repeat.

@[expose] public section

namespace VG.Proof.P521

open VG.Proof.Weierstrass

/-- A digit `a + 4 b` to the base `16` is the digits `a` and `b` to the base `4`. -/
theorem psum4_qsum (a b : Nat → Int) : ∀ M,
    psum 4 (fun q => a q + 4 * b q) M = qsum (fun q => if q % 2 = 0 then a (q / 2) else b (q / 2)) (2 * M)
  | 0 => rfl
  | M + 1 => by
    have e : qsum (fun q => if q % 2 = 0 then a (q / 2) else b (q / 2)) (2 * (M + 1)) =
        qsum (fun q => if q % 2 = 0 then a (q / 2) else b (q / 2)) (2 * M) + a M * 2 ^ (2 * M * 2) +
          b M * 2 ^ ((2 * M + 1) * 2) := by
      show isum _ (2 * M + 1 + 1) = _
      simp only [isum, qsum]
      rw [show 2 * M % 2 = 0 by omega, show 2 * M / 2 = M by omega, show (2 * M + 1) % 2 = 1 by omega,
        show (2 * M + 1) / 2 = M by omega]
      simp only [↓reduceIte, Nat.one_ne_zero]
    rw [e, psum_succ, psum4_qsum a b M, show 2 * M * 2 = M * 4 by omega, show (2 * M + 1) * 2 = M * 4 + 2 by omega,
      Int.pow_add, show (2 : Int) ^ 2 = 4 from rfl]
    grind

/-- The digits of round `i`'s sums to the base `4`: twice the rounds above and `x`, `0` or `±1`, at a tooth's lower
place, and its rounds above at the upper. -/
def dg (i : Nat) (x : List Int) (up : Bool) : List Int :=
  match i, up with
  | 3, false => x
  | 3, true => [0]
  | 2, false => x.flatMap fun d => [2 + d, -2 + d]
  | 2, true => [0]
  | 1, false => x.flatMap fun d => [2 + d, -2 + d]
  | 1, true => [1, -1]
  | _, false => x.flatMap fun d => [2 + d, -2 + d]
  | _, true => [1, -1, 3, -3]

/-- What a sum of round `i` has of round `i` at tooth `q`: for the rounds above `0`, anything (but in the topmost
round, whose first comb is all there is at first, at the teeth that every later sum has); for round `0`, from comb `2` on,
nothing at the lowest `12`. -/
private def xs (i q : Nat) : List Int :=
  if i = 3 then (if q < 6 then [0] else if q < 126 then [0, 1, -1] else [1, -1])
  else if i = 0 then (if q < 12 then [0] else [0, 1, -1]) else [0, 1, -1]

private theorem chk3 : decCheck (fun q => dg 3 (xs 3 (q / 2)) (q % 2 != 0)) 264 Spec.P521.curve.n 42 (fun _ => false) = true ∧
    decCheck (fun q => dg 3 [1, -1] (q % 2 != 0)) 264 Spec.P521.curve.n 42 (fun _ => false) = true := by
  decide +kernel

private theorem chk2 : decCheck (fun q => dg 2 (xs 2 (q / 2)) (q % 2 != 0)) 264 Spec.P521.curve.n 128 (fun _ => false) = true := by
  decide +kernel

private theorem chk1 : decCheck (fun q => dg 1 (xs 1 (q / 2)) (q % 2 != 0)) 264 Spec.P521.curve.n 128 (fun _ => false) = true := by
  decide +kernel

private theorem chk0 : decCheck (fun q => dg 0 (xs 0 (q / 2)) (q % 2 != 0)) 264 Spec.P521.curve.n 128 (fun _ => false) = true := by
  decide +kernel

private theorem len3 : (3 : Int) * (2 ^ (264 * 2) - 1) < 3 * ((128 + 1) * Spec.P521.curve.n) := by decide +kernel
private theorem len1 : (1 : Int) * (2 ^ (264 * 2) - 1) < 3 * ((42 + 1) * Spec.P521.curve.n) := by decide +kernel

/-- The lower digit of a tooth. -/
private def lo (B i q : Nat) (x : Int) : Int := if i < 3 then 2 * hEps B (q * 4 + (i + 1)) + x else x

/-- The upper digit of a tooth. -/
private def hi (B i q : Nat) : Int :=
  if i = 0 then hEps B (q * 4 + 2) + 2 * hEps B (q * 4 + 3) else if i = 1 then hEps B (q * 4 + 3) else 0

private theorem hiDig_lohi (B q : Nat) (x : Int) : ∀ i < 4, 2 * hiDig B 4 (i + 1) q + x = lo B i q x + 4 * hi B i q := by
  intro i hi'
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [hiDig, lo, hi, isum, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      Int.pow_zero, Int.pow_succ, Nat.reduceEqDiff, Nat.one_ne_zero, reduceIte] <;> omega

private theorem lo_mem (B i q : Nat) (hi : i < 4) {x : Int} {l : List Int} (hx : x ∈ l) : lo B i q x ∈ dg i l false := by
  have h : 2 * hEps B (q * 4 + (i + 1)) + x ∈ l.flatMap fun d => [2 + d, -2 + d] := by
    refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
    rcases hEps_pm B (q * 4 + (i + 1)) with h | h <;> rw [h]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact h
  · exact h
  · exact h
  · exact hx

private theorem hi_mem (B i q : Nat) (hi' : i < 4) (l : List Int) : hi B i q ∈ dg i l true := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · show hEps B (q * 4 + 2) + 2 * hEps B (q * 4 + 3) ∈ ([1, -1, 3, -3] : List Int)
    rcases hEps_pm B (q * 4 + 2) with a | a <;> rcases hEps_pm B (q * 4 + 3) with b | b <;> rw [a, b] <;> decide
  · show hEps B (q * 4 + 3) ∈ ([1, -1] : List Int)
    rcases hEps_pm B (q * 4 + 3) with a | a <;> rw [a] <;> decide
  · exact List.mem_cons_self
  · exact List.mem_cons_self

private theorem lo_bd (B i q : Nat) {x : Int} (hx : -1 ≤ x ∧ x ≤ 1) : -3 ≤ lo B i q x ∧ lo B i q x ≤ 3 := by
  unfold lo
  split
  · rcases hEps_pm B (q * 4 + (i + 1)) with h | h <;> rw [h] <;> omega
  · omega

private theorem hi_bd (B i q : Nat) : -3 ≤ hi B i q ∧ hi B i q ≤ 3 := by
  unfold hi
  split
  · rcases hEps_pm B (q * 4 + 2) with a | a <;> rcases hEps_pm B (q * 4 + 3) with b | b <;> rw [a, b] <;> decide
  · split
    · rcases hEps_pm B (q * 4 + 3) with a | a <;> rw [a] <;> decide
    · decide

/-- What a sum has of its own round: nothing below tooth `6 c` and a sign from it on. -/
def Own (c : Nat) (x : Nat → Int) : Prop := ∀ q, if q < c * 6 then x q = 0 else x q = 1 ∨ x q = -1

/-- No sum of round `i` is a multiple of `n`, but round `0`'s with one of the two lowest combs. -/
theorem ndvd64 (B : Nat) {i c : Nat} (hi' : i < 4) (h3 : i = 3 → c < 22) (h0 : i = 0 → 2 ≤ c) {x : Nat → Int} (hx : Own c x) :
    ¬ (Spec.P521.curve.n : Int) ∣ psum 4 (fun q => 2 * hiDig B 4 (i + 1) q + x q) 132 := by
  rw [psum_congr fun q _ => hiDig_lohi B q (x q) i hi', psum4_qsum, qsum_dsum]
  have hx1 : ∀ q, x q ∈ ([0, 1, -1] : List Int) := fun q => by
    have := hx q; split at this
    · rw [this]; decide
    · rcases this with h | h <;> rw [h] <;> decide
  have hxb : ∀ q, -1 ≤ x q ∧ x q ≤ 1 := fun q => by
    have := hx1 q; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have mem : ∀ l : Nat → List Int, (∀ q < 132, x q ∈ l q) → ∀ q < 264,
      (if q % 2 = 0 then lo B i (q / 2) (x (q / 2)) else hi B i (q / 2)) ∈ dg i (l (q / 2)) (q % 2 != 0) := by
    intro l hl q hq
    by_cases h : q % 2 = 0
    · simp only [h, ↓reduceIte, bne_self_eq_false]
      exact lo_mem B i _ hi' (hl _ (by omega))
    · simp only [h, ↓reduceIte, show (q % 2 != 0) = true from bne_iff_ne.mpr h]
      exact hi_mem B i _ hi' _
  have bd : ∀ q < 264, -3 ≤ (if q % 2 = 0 then lo B i (q / 2) (x (q / 2)) else hi B i (q / 2)) ∧
      (if q % 2 = 0 then lo B i (q / 2) (x (q / 2)) else hi B i (q / 2)) ≤ 3 := by
    intro q _
    split
    · exact lo_bd B i _ (hxb _)
    · exact hi_bd B i _
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · refine ndvd_of_decCheck chk0 (mem (xs 0) fun q _ => ?_) (c := 3) bd len3
    show x q ∈ if q < 12 then [0] else [0, 1, -1]
    split
    · have := hx q
      have := h0 rfl
      rw [ite_eq_left (by omega)] at *
      rw [‹x q = 0›]; exact List.mem_cons_self
    · exact hx1 q
  · exact ndvd_of_decCheck chk1 (mem (xs 1) fun q _ => hx1 q) (c := 3) bd len3
  · exact ndvd_of_decCheck chk2 (mem (xs 2) fun q _ => hx1 q) (c := 3) bd len3
  · have bd1 : ∀ q < 264, -1 ≤ (if q % 2 = 0 then lo B 3 (q / 2) (x (q / 2)) else hi B 3 (q / 2)) ∧
        (if q % 2 = 0 then lo B 3 (q / 2) (x (q / 2)) else hi B 3 (q / 2)) ≤ 1 := by
      intro q _
      split
      · exact hxb _
      · show (-1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1; decide
    by_cases hc : c = 0
    · subst hc
      refine ndvd_of_decCheck chk3.2 (mem (fun _ => [1, -1]) fun q _ => ?_) (c := 1) bd1 len1
      have := hx q
      rw [ite_eq_right (by omega)] at this
      rcases this with h | h <;> rw [h] <;> decide
    · refine ndvd_of_decCheck chk3.1 (mem (xs 3) fun q _ => ?_) (c := 1) bd1 len1
      show x q ∈ if q < 6 then [0] else if q < 126 then [0, 1, -1] else [1, -1]
      have h := hx q
      have := h3 rfl
      split
      · rw [ite_eq_left (by omega)] at h
        rw [h]; exact List.mem_cons_self
      · split
        · exact hx1 q
        · rw [ite_eq_right (by omega)] at h
          rcases h with h | h <;> rw [h] <;> decide

/-! ## The first two combs of round `0` -/

/-- For each of the 64 possible first digits `d`, the solution of `2 x = n + d` is too far from either end to wrap when
we add the next digit, and does not have the bits that produced `d`. -/
private theorem lowSolutions64 : ∀ e < 64,
    let d := strideDig 6 4 0 e
    let x := (Spec.P521.curve.n + d : Int).toNat / 2
    2 * (x : Int) = Spec.P521.curve.n + d ∧ 2 ^ 48 ≤ x ∧
      x + 2 ^ 48 < Spec.P521.curve.n ∧ strideBits 4 6 (x + hc0) ≠ e := by
  decide +kernel

/-- `2 k` is not, modulo `n`, the first digit and twice the second (or nothing). -/
private theorem low_ne64 {k : Nat} (hk : k < Spec.P521.curve.n) {B : Nat} (hB : B = k + hc0)
    {y : Int} (hy : y.natAbs ≤ 2 ^ 48 ∧ y % 2 ^ 24 = 0)
    (hd : (Spec.P521.curve.n : Int) ∣ 2 * k - (hDig B 6 4 0 0 + 2 * y)) :
    False := by
  let e := strideBits 4 6 B
  let x := (Spec.P521.curve.n + strideDig 6 4 0 e : Int).toNat / 2
  obtain ⟨hx, hl, hu, he⟩ := lowSolutions64 e (strideBits_lt 4 6 B)
  change 2 * (x : Int) = Spec.P521.curve.n + strideDig 6 4 0 e at hx
  change 2 ^ 48 ≤ x at hl
  change x + 2 ^ 48 < Spec.P521.curve.n at hu
  have hd0 : hDig B 6 4 0 0 = strideDig 6 4 0 e := hDig_strideBits B (by decide)
  have hv : (Spec.P521.curve.n : Int) ∣ (k : Int) - x - y := by
    apply hdvd_two (by decide +kernel)
    rw [show 2 * ((k : Int) - x - y) =
        2 * k - (hDig B 6 4 0 0 + 2 * y) - Spec.P521.curve.n by omega_using [hx, hd0]]
    exact Int.dvd_sub hd (Int.dvd_refl _)
  obtain ⟨hb, hm⟩ := hy
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega_using [hk, hl, hu, hb])
  apply he
  change strideBits 4 6 (x + hc0) = strideBits 4 6 B
  rw [← strideBits_mod (s := 4) (by decide) 6 (x + hc0), ← strideBits_mod (s := 4) (by decide) 6 B]
  refine congrArg (strideBits 4 6) ?_
  rw [show 2 ^ (6 * 4) = 16777216 from rfl]
  rw [show (2 : Int) ^ 24 = 16777216 from rfl] at hm
  omega_using [hm, hz, hB]

/-- The second digit is a multiple of `2^24`, and below `2^48`. -/
private theorem secondDigit64 (B : Nat) : (hDig B 6 4 1 0).natAbs ≤ 2 ^ 48 ∧ hDig B 6 4 1 0 % 2 ^ 24 = 0 := by
  rw [hDig_scale]
  have h := sgnSum_bound (e := fun j => hEps B ((1 * 6 + j) * 4 + 0))
    (fun _ => hEps_pm _ _) (s := 4) (by decide) 6
  rw [show (2 : Int) ^ (1 * 6 * 4) = 16777216 from rfl, show 2 ^ 48 = 281474976710656 from rfl]
  omega_using [h]

/-- The first digit is `k` for `k = 986863` only, ... -/
private theorem first_lo : ∀ k, k ≠ 986863 → hDig (k + hc0) 6 4 0 0 ≠ (k : Int) := by
  intro k hk
  rw [← Int.sub_zero (k : Int)]
  exact firstDigit_neS 0 (fun d => d = 986863) (by decide +kernel) (by omega)

/-- ... and `k - n` for `k = n - 986863` only. -/
private theorem first_hi : ∀ k : Nat, (k : Int) ≠ Spec.P521.curve.n - 986863 →
    hDig (k + hc0) 6 4 0 0 ≠ (k : Int) - Spec.P521.curve.n := by
  intro k hk
  exact firstDigit_neS Spec.P521.curve.n (fun d => d = -986863) (by decide +kernel) (by omega)

/-- The first digit is `k mod n` for `k = 986863` and `n - 986863` only. -/
theorem first_ne64 {k : Nat} (hk : k < Spec.P521.curve.n) (h1 : k ≠ 986863) (h2 : k ≠ Spec.P521.curve.n - 986863) :
    ¬ (Spec.P521.curve.n : Int) ∣ ((k : Int) - hDig (k + hc0) 6 4 0 0) := by
  intro ⟨m, hm⟩
  obtain ⟨b1, b2⟩ := hDig64_le (k + hc0)
  have hn : 2 ^ 48 < Spec.P521.curve.n := by decide +kernel
  have h3 := first_lo k h1
  have h4 := first_hi k (by omega)
  generalize Spec.P521.curve.n = n at *
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_trichotomy m 0 with h | h | h
    · have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · exact .inl h
    · refine .inr (Classical.byContradiction fun hne => ?_)
      have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) (Int.natCast_nonneg n)
      omega
  rcases hm01 with rfl | rfl <;> omega

/-! ## The additions -/

private theorem hHiS (B j i : Nat) (hj : j ≤ 22) (x : Nat → Int)
    (hx : ∀ q < 132, x q = if j * 6 ≤ q then hEps B (q * 4 + i) else 0) :
    2 * hHi B 6 4 22 (i + 1) + hPartT B 6 4 22 i j = psum 4 (fun q => 2 * hiDig B 4 (i + 1) q + x q) 132 := by
  rw [hHi_rsum, hPartT_rsum B 6 4 22 i j hj, ← psum_mul, ← psum_add]
  exact psum_congr fun q hq => by rw [hx q hq]

/-- With one sum, no addition of the (22, 6, 4) comb fails for `B = k + c₀`,
`k < n`, but for `k = 986863` and `n - 986863`: before comb `j - 1` of round
`i`, the sum is no multiple of `n`, nor is it less the comb's digit. -/
theorem hcomb64Safe {k : Nat} (hk : k < Spec.P521.curve.n) (h1 : k ≠ 986863) (h2 : k ≠ Spec.P521.curve.n - 986863) :
    ∀ i < 4, ∀ j, 1 ≤ j → j ≤ 22 → (j < 22 ∨ i + 1 < 4) →
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi ((k + hc0) % 2 ^ 528) 6 4 22 (i + 1) + hPartT ((k + hc0) % 2 ^ 528) 6 4 22 i j) ∧
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi ((k + hc0) % 2 ^ 528) 6 4 22 (i + 1) + hPartT ((k + hc0) % 2 ^ 528) 6 4 22 i j -
        hDig ((k + hc0) % 2 ^ 528) 6 4 (j - 1) i) := by
  intro i hi j hj1 hj hor
  rw [hB_eq hk]
  generalize hB : k + hc0 = B
  -- All the rounds: `2 k - n`.
  have hz : 2 * hHi B 6 4 22 1 + hPartT B 6 4 22 0 0 = 2 * (k : Int) - Spec.P521.curve.n := by
    have h := hHi_step (B := B) (t := 6) (s := 4) (nc := 22) (r := 0) (by decide)
    rw [hPartT_zero, Nat.zero_add] at *
    rw [Int.add_comm, ← h, hHi_zero, show 22 * 6 * 4 = 528 from rfl, ← hB, hB_eq hk]
    have h2 := hc0_two
    have h3 : (((2 ^ 528 : Nat)) : Int) = (2 : Int) ^ 528 := Int.natCast_pow 2 528
    rw [← h3]
    generalize 2 ^ 528 = T at *
    omega_using [h2]
  have s1 := hPartT_step (B := B) (t := 6) (s := 4) (nc := 22) (i := 0) (j := 1) (by decide) (by decide)
  have s2 := hPartT_step (B := B) (t := 6) (s := 4) (nc := 22) (i := 0) (j := 2) (by decide) (by decide)
  rw [show 1 - 1 = 0 from rfl] at s1
  rw [show 2 - 1 = 1 from rfl] at s2
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · by_cases hlow : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hlow
      refine low_ne64 hk hB.symm (y := 0) (by decide) ?_
      have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
      rw [show 2 * hHi B 6 4 22 (0 + 1) + hPartT B 6 4 22 0 1 + Spec.P521.curve.n =
        2 * k - (hDig B 6 4 0 0 + 2 * 0) by rw [Nat.zero_add]; omega_using [hz, s1]] at this
      exact this
    · rw [hHiS B j i hj (fun q => if j * 6 ≤ q then hEps B (q * 4 + i) else 0) fun _ _ => rfl] at hd
      refine ndvd64 B hi (c := j) (by omega) (by omega) (fun q => ?_) hd
      by_cases hq : q < j * 6
      · rw [ite_eq_left hq, ite_eq_right (by omega)]
      · rw [ite_eq_right hq, ite_eq_left (by omega)]; exact hEps_pm _ _
  · by_cases hlow : i = 0 ∧ j ≤ 2
    · obtain ⟨rfl, hj2⟩ := hlow
      rw [Nat.zero_add] at hd
      have hd := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · refine first_ne64 hk h1 h2 (hdvd_two (by decide +kernel) ?_)
        rw [hB]
        rw [show 1 - 1 = 0 from rfl, show 2 * hHi B 6 4 22 1 + hPartT B 6 4 22 0 1 - hDig B 6 4 0 0 + Spec.P521.curve.n =
          2 * (k - hDig B 6 4 0 0) by omega_using [hz, s1]] at hd
        exact hd
      · refine low_ne64 hk hB.symm (secondDigit64 B) ?_
        rw [show 2 - 1 = 1 from rfl, show 2 * hHi B 6 4 22 1 + hPartT B 6 4 22 0 2 - hDig B 6 4 1 0 + Spec.P521.curve.n =
          2 * k - (hDig B 6 4 0 0 + 2 * hDig B 6 4 1 0) by omega_using [hz, s1, s2]] at hd
        exact hd
    · rw [hHiS B j i hj (fun q => if j * 6 ≤ q then hEps B (q * 4 + i) else 0) fun _ _ => rfl,
        hDig_rsumN B 6 4 (j - 1) i (M := 132) (by omega), Int.sub_eq_add_neg, ← psum_neg, ← psum_add,
        psum_congr fun q _ => Int.add_assoc _ _ _] at hd
      refine ndvd64 B hi (c := j - 1) (by omega) (by omega) (fun q => ?_) hd
      by_cases hq : q < (j - 1) * 6
      · rw [ite_eq_left hq, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right hq]
        by_cases hq' : j * 6 ≤ q
        · rw [ite_eq_left hq', ite_eq_right (by omega), Int.neg_zero, Int.add_zero]; exact hEps_pm _ _
        · rw [ite_eq_right hq', ite_eq_left (by omega), Int.zero_add]
          rcases hEps_pm B (q * 4 + i) with h | h <;> rw [h] <;> decide

end VG.Proof.P521
