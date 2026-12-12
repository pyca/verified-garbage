module

public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Spec.P521
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Framework.Omega

/-! # p521: the six-tooth signed comb's sums are never multiples of `n`

The (44, 6, 2) comb reads `N = 528` bits, so `2^N` is not below `2 n` and
the bound of `Proof/Weierstrass/HambSafe.lean` does not apply. Its sums of
digits are still at most `(4^264 - 1) / 3` (round `1`, digits `±1`) or
`4^264 - 1` (round `0`, digits `2 ε + h`) in size, so they could only be
`j n` for `|j| ≤ 42` or `|j| ≤ 128`: the kernel checks that none of these
has digits of the comb's shape (`decCheck`), but for the additions of combs
`1` and `0` of round `0`, where the sum is `2 k - n` less the low combs'
digits: there it checks that no `k < n` gives a multiple of `n`
(`low_ne`, `evCheck`). So with one sum (round `1`'s combs, a doubling, round `0`'s),
no addition of the comb fails for any `k < n` (`hcomb6Safe`). With two
sums, one per round, each from comb `0` up (`hLo`), neither sum's additions
fail (`hcomb6Up`), nor does their last, `A₀ + 2 A₁` (`hcomb6Diff`): `A₀ - 2 A₁`
is `S + 2 W` for `W` the base-`4` digits of `B` (`hRound_diff`), which `W`
determines (`decW`).
-/

-- separate module: the kernel's checks of the comb's sums, the curve's and not the target's, which no change
-- to a proof that uses them should repeat.

@[expose] public section

namespace VG.Proof.P521

open VG.Proof.Weierstrass

/-- Round `1`'s digits from tooth `a` on: `0` below `a`, `±1` from `a`. -/
def hd1 (a : Nat) (q : Nat) : List Int := if q < a then [0] else [1, -1]

/-- Round `0`'s digits `2 ε + h` from tooth `a` on: `h = 0` below `a`, `±1` from `a`. -/
def hd0 (a : Nat) (q : Nat) : List Int := if q < a then [2, -2] else [1, -1, 3, -3]

/-- After the first comb, the low six digits are zero and the high six
are nonzero. Allow all three values in between to check every start at once. -/
private def laterDigits (q : Nat) : List Int :=
  if q < 6 then [0] else if q < 258 then [0, 1, -1] else [1, -1]

/-- The first twelve digits already rule out every possible multiple.
Allow both digit sets above them, independently of the start. -/
private def lowDigits (q : Nat) : List Int :=
  if q < 12 then [2, -2] else [2, -2, 1, -1, 3, -3]

private theorem hcomb6R1 :
    decCheck (hd1 0) 264 Spec.P521.curve.n 42 (fun _ => false) = true ∧
    decCheck laterDigits 264 Spec.P521.curve.n 42 (fun _ => false) = true := by
  decide +kernel

private theorem hcomb6R0 : decCheck lowDigits 264 Spec.P521.curve.n 128 (fun _ => false) = true := by
  decide +kernel

/-- `c₀ = (2^528 - 1 - n) / 2`: the comb reads `B = k + c₀`. -/
def hc0 : Nat := (2 ^ 528 - 1 - Spec.P521.curve.n) / 2

/-- The next digit only changes bits above the six even bits of the
first digit. Its magnitude is less than 2^24. -/
private theorem secondDigit (B : Nat) :
    (hDig B 6 2 1 0).natAbs ≤ 16777216 ∧ hDig B 6 2 1 0 % 4096 = 0 := by
  rw [hDig_scale]
  have h := sgnSum_bound (e := fun j => hEps B ((1 * 6 + j) * 2 + 0))
    (fun _ => hEps_pm _ _) (s := 2) (by decide) 6
  omega_using [h]

private theorem evBits_mod (L B : Nat) : evBits L (B % 4 ^ L) = evBits L B := by
  induction L generalizing B with
  | zero => rfl
  | succ L ih =>
    rw [Nat.pow_succ, evBits, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left_of_dvd (by decide) _),
      Nat.mod_mul_left_div_self, ih, evBits]

/-- For each of the 64 possible low digits, the solution of
`2 x = n + d` is too far from either end to wrap when we add the next
digit, and does not have the bits that produced `d`. -/
private theorem lowSolutions : ∀ e < 64,
    let d := evDig 6 0 e
    let x := (Spec.P521.curve.n + d : Int).toNat / 2
    2 * (x : Int) = Spec.P521.curve.n + d ∧ 16777216 ≤ x ∧
      x + 16777216 < Spec.P521.curve.n ∧ evBits 6 (x + hc0) ≠ e := by
  decide +kernel

/-- Shifting a solution by the next digit (or zero) preserves the low
bits. Cancellation modulo the odd order therefore rules out both sums. -/
private theorem low_ne {k : Nat} (hk : k < Spec.P521.curve.n) {B : Nat} (hB : B = k + hc0)
    {y : Int} (hy : y.natAbs ≤ 16777216 ∧ y % 4096 = 0)
    (hd : (Spec.P521.curve.n : Int) ∣ 2 * k - (hDig B 6 2 0 0 + 2 * y)) :
    False := by
  let e := evBits 6 B
  let x := (Spec.P521.curve.n + evDig 6 0 e : Int).toNat / 2
  obtain ⟨hx, hl, hu, he⟩ := lowSolutions e (evBits_lt 6 B)
  change 2 * (x : Int) = Spec.P521.curve.n + evDig 6 0 e at hx
  change 16777216 ≤ x at hl
  change x + 16777216 < Spec.P521.curve.n at hu
  have hd0 : hDig B 6 2 0 0 = evDig 6 0 e := hDig_evBits B (by decide)
  have hv : (Spec.P521.curve.n : Int) ∣ (k : Int) - x - y := by
    apply hdvd_two (by decide +kernel)
    rw [show 2 * ((k : Int) - x - y) =
        2 * k - (hDig B 6 2 0 0 + 2 * y) - Spec.P521.curve.n by omega_using [hx, hd0]]
    exact Int.dvd_sub hd (Int.dvd_refl _)
  obtain ⟨hb, hm⟩ := hy
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega_using [hk, hl, hu, hb])
  apply he
  change evBits 6 (x + hc0) = evBits 6 B
  rw [← evBits_mod 6 (x + hc0), ← evBits_mod 6 B]
  refine congrArg (evBits 6) ?_
  omega_using [hm, hz, hB]

theorem hcomb6Low :
    evCheck Spec.P521.curve.n hc0 6 (fun e => evDig 6 0 e) 1 = true := by
  decide +kernel

theorem qsum_dsum (g : Nat → Int) (M : Nat) : qsum g M = dsum g 0 M :=
  isum_congr fun q _ => by rw [Nat.zero_add]

theorem qsum_two (f : Nat → Int) (M : Nat) : 2 * qsum f M = qsum (fun q => 2 * f q) M := by
  unfold qsum
  rw [← isum_mul_left]
  exact isum_congr fun q _ => by rw [Int.mul_assoc]

private theorem pm_cases {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    2 * x + y ∈ [1, -1, 3, -3] ∧ 2 * x + -y ∈ [1, -1, 3, -3] ∧ 2 * x ∈ [2, -2] ∧ y ∈ [1, -1] ∧ -y ∈ [1, -1] := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem mem_bd1 {x : Int} {a q : Nat} (h : x ∈ hd1 a q) : -1 ≤ x ∧ x ≤ 1 := by
  unfold hd1 at h; split at h <;> simp at h <;> omega_using [h]

private theorem mem_bd0 {x : Int} {a q : Nat} (h : x ∈ hd0 a q) : -3 ≤ x ∧ x ≤ 3 := by
  unfold hd0 at h; split at h <;> simp at h <;> omega_using [h]

/-- Round `1`'s sum of combs from `a / 6` on: digits in `hd1 a`. -/
private theorem mem1z {y : Int} (hy : y = 1 ∨ y = -1) (a q : Nat) : (if a ≤ q then y else 0) ∈ hd1 a q := by
  unfold hd1
  by_cases hq : q < a
  · simp only [hq, show ¬ a ≤ q by omega_using [hq], ↓reduceIte]; decide
  · simp only [hq, show a ≤ q by omega_using [hq], ↓reduceIte]; exact (pm_cases hy hy).2.2.2.1

/-- That sum less comb `a / 6`'s digit: digits in `hd1 a`. -/
private theorem mem1zd {y z : Int} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) (a q : Nat) :
    (if a + 6 ≤ q then y else 0) + -(if a ≤ q ∧ q < a + 6 then z else 0) ∈ hd1 a q := by
  unfold hd1
  by_cases hq : q < a
  · simp only [hq, show ¬ a + 6 ≤ q by omega_using [hq], show ¬ (a ≤ q ∧ q < a + 6) by omega_using [hq], ↓reduceIte]
    decide
  · by_cases hq' : q < a + 6
    · simp only [hq, show ¬ a + 6 ≤ q by omega_using [hq'], show (a ≤ q ∧ q < a + 6) by omega_using [hq, hq'],
        ↓reduceIte, Int.zero_add]
      exact (pm_cases hz hz).2.2.2.2
    · simp only [hq, show a + 6 ≤ q by omega_using [hq'], show ¬ (a ≤ q ∧ q < a + 6) by omega_using [hq'],
        ↓reduceIte, Int.neg_zero, Int.add_zero]
      exact (pm_cases hy hy).2.2.2.1

/-- Round `0`'s sum `2 hHi 1` and the combs from `a / 6` on: digits in `hd0 a`. -/
private theorem mem0z {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (a q : Nat) :
    2 * x + (if a ≤ q then y else 0) ∈ hd0 a q := by
  unfold hd0
  by_cases hq : q < a
  · simp only [hq, show ¬ a ≤ q by omega_using [hq], ↓reduceIte, Int.add_zero]; exact (pm_cases hx hy).2.2.1
  · simp only [hq, show a ≤ q by omega_using [hq], ↓reduceIte]; exact (pm_cases hx hy).1

/-- That sum less comb `a / 6`'s digit: digits in `hd0 a`. -/
private theorem mem0zd {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (a q : Nat) :
    2 * x + (if a + 6 ≤ q then y else 0) + -(if a ≤ q ∧ q < a + 6 then y else 0) ∈ hd0 a q := by
  unfold hd0
  by_cases hq : q < a
  · simp only [hq, show ¬ a + 6 ≤ q by omega_using [hq], show ¬ (a ≤ q ∧ q < a + 6) by omega_using [hq], ↓reduceIte,
      Int.add_zero, Int.neg_zero]
    exact (pm_cases hx hy).2.2.1
  · by_cases hq' : q < a + 6
    · simp only [hq, show ¬ a + 6 ≤ q by omega_using [hq'], show (a ≤ q ∧ q < a + 6) by omega_using [hq, hq'],
        ↓reduceIte, Int.add_zero]
      exact (pm_cases hx hy).2.1
    · simp only [hq, show a + 6 ≤ q by omega_using [hq'], show ¬ (a ≤ q ∧ q < a + 6) by omega_using [hq'],
        ↓reduceIte, Int.neg_zero, Int.add_zero]
      exact (pm_cases hx hy).1

/-- No sum of digits in `hd1 (c 6)` is a multiple of `n`. -/
theorem ndvd1 {c : Nat} (hc : c < 44) {g : Nat → Int} (hg : ∀ q < 264, g q ∈ hd1 (c * 6) q) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 264 := by
  rw [qsum_dsum]
  have bd := fun q hq => mem_bd1 (hg q hq)
  by_cases h : c = 0
  · subst c
    exact ndvd_of_decCheck hcomb6R1.1 hg (c := 1) bd (by decide +kernel)
  refine ndvd_of_decCheck hcomb6R1.2 (fun q hq => ?_) (c := 1) bd (by decide +kernel)
  have hm := hg q hq
  unfold hd1 at hm
  unfold laterDigits
  split
  · rw [ite_eq_left (by omega)] at hm
    exact hm
  · split
    · split at hm
      · simp only [List.mem_singleton] at hm; exact List.mem_cons.mpr (.inl hm)
      · exact List.mem_cons_of_mem _ hm
    · rw [ite_eq_right (by omega)] at hm
      exact hm

/-- No sum of digits in `hd0 (c 6 + 12)` is a multiple of `n`. -/
theorem ndvd0 {c : Nat} {g : Nat → Int} (hg : ∀ q < 264, g q ∈ hd0 (c * 6 + 12) q) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 264 := by
  rw [qsum_dsum]
  refine ndvd_of_decCheck hcomb6R0 (fun q hq => ?_) (c := 3) (fun q hq => mem_bd0 (hg q hq))
    (by decide +kernel)
  have hm := hg q hq
  unfold hd0 at hm
  unfold lowDigits
  split
  · rw [ite_eq_left (by omega)] at hm
    exact hm
  · split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem hc0_two : 2 * hc0 + Spec.P521.curve.n + 1 = 2 ^ 528 := by decide +kernel

theorem n_lt_528 : Spec.P521.curve.n < 2 ^ 528 := by decide +kernel

/-- `B = k + c₀` for `k < n`. -/
theorem hB_eq {k : Nat} (hk : k < Spec.P521.curve.n) : (k + hc0) % 2 ^ 528 = k + hc0 := by
  refine Nat.mod_eq_of_lt ?_
  have := hc0_two
  generalize 2 ^ 528 = T at *
  omega_using [hk, this]

/-- All the rounds: `2 k - n` for `B = k + c₀`. -/
theorem hHi_zero_k {k : Nat} (hk : k < Spec.P521.curve.n) :
    hHi ((k + hc0) % 2 ^ 528) 6 2 44 0 = 2 * (k : Int) - Spec.P521.curve.n := by
  rw [hHi_zero, show 44 * 6 * 2 = 528 from rfl, Nat.mod_mod, hB_eq hk]
  have h2 := hc0_two
  have h3 : (((2 ^ 528 : Nat)) : Int) = (2 : Int) ^ 528 := Int.natCast_pow 2 528
  rw [← h3]
  generalize 2 ^ 528 = T at *
  omega_using [h2]

/-- The first sums of round `0`: `2 hHi 1 + hPartT 0 1 = 2 k - n - d₀`. -/
theorem hsum01 {k : Nat} (hk : k < Spec.P521.curve.n) :
    2 * hHi ((k + hc0) % 2 ^ 528) 6 2 44 1 + hPartT ((k + hc0) % 2 ^ 528) 6 2 44 0 1 =
      2 * (k : Int) - Spec.P521.curve.n - hDig ((k + hc0) % 2 ^ 528) 6 2 0 0 := by
  have h1 := hamb2_two ((k + hc0) % 2 ^ 528) 6 44
  have h2 := hPartT_step (B := (k + hc0) % 2 ^ 528) (t := 6) (s := 2) (nc := 44) (i := 0) (j := 1) (by decide) (by decide)
  rw [show 1 - 1 = 0 from rfl, hPartT_zero] at h2
  rw [hHi_one, ← hHi_zero_k hk, ← h1, h2]
  omega_using []

/-- With one sum, no addition of the (44, 6, 2) comb fails for `B = k + c₀`,
`k < n`: before comb `j - 1` of round `i`, the sum is no multiple of `n`, nor
is it less the comb's digit. -/
theorem hcomb6Safe {k : Nat} (hk : k < Spec.P521.curve.n) :
    ∀ i < 2, ∀ j, 1 ≤ j → j ≤ 44 → (j < 44 ∨ i + 1 < 2) →
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi ((k + hc0) % 2 ^ 528) 6 2 44 (i + 1) + hPartT ((k + hc0) % 2 ^ 528) 6 2 44 i j) ∧
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi ((k + hc0) % 2 ^ 528) 6 2 44 (i + 1) + hPartT ((k + hc0) % 2 ^ 528) 6 2 44 i j -
        hDig ((k + hc0) % 2 ^ 528) 6 2 (j - 1) i) := by
  intro i hi j hj1 hj hor
  have hsum := hsum01 hk
  have hBk := hB_eq hk
  generalize hB : (k + hc0) % 2 ^ 528 = B at hsum hBk ⊢
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega_using [hi]
  · -- Round `0`.
    have hz : 2 * hHi B 6 2 44 1 + hPartT B 6 2 44 0 j =
        qsum (fun q => 2 * hEps B (q * 2 + 1) + (if j * 6 ≤ q then hEps B (q * 2 + 0) else 0)) 264 := by
      rw [hHi_one, hRound_qsum, hPartT_qsum B 6 44 0 j hj, qsum_two, ← qsum_add]
    have d0 := hDig_evBits (t := 6) (c := 0) (L := 6) B (by decide)
    have hodd : Spec.P521.curve.n % 2 = 1 := by decide +kernel
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · by_cases h2 : 2 ≤ j
      · rw [hz] at hd
        refine ndvd0 (c := j - 2) (fun q _ => ?_) hd
        rw [show (j - 2) * 6 + 12 = j * 6 by omega_using [h2]]
        exact mem0z (hEps_pm _ _) (hEps_pm _ _) _ _
      · obtain rfl : j = 1 := by omega_using [h2, hj1]
        rw [hsum] at hd
        refine low_ne hk hBk (y := 0) (by decide) ?_
        rw [Int.mul_zero, Int.add_zero]
        have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
        rw [show 2 * (k : Int) - Spec.P521.curve.n - hDig B 6 2 0 0 + Spec.P521.curve.n =
          2 * k - hDig B 6 2 0 0 by omega_using []] at this
        exact this
    · by_cases h3 : 3 ≤ j
      · rw [hz, hDig_qsumN B 6 (j - 1) 0 (M := 264) (by omega_using [hj, h3]), Int.sub_eq_add_neg, ← qsum_neg,
          ← qsum_add] at hd
        refine ndvd0 (c := j - 3) (fun q _ => ?_) hd
        rw [show (j - 3) * 6 + 12 = (j - 1) * 6 by omega_using [h3], show j * 6 = (j - 1) * 6 + 6 by omega_using [h3]]
        exact mem0zd (hEps_pm _ _) (hEps_pm _ _) _ _
      · by_cases h2 : 2 ≤ j
        · obtain rfl : j = 2 := by omega_using [h2, h3]
          have hs := hPartT_step (B := B) (t := 6) (s := 2) (nc := 44) (i := 0) (j := 2) (by decide) (by decide)
          rw [show 2 - 1 = 1 from rfl] at hs hd
          rw [hs] at hsum
          refine low_ne hk hBk (secondDigit B) ?_
          have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
          rw [show 2 * hHi B 6 2 44 1 + hPartT B 6 2 44 0 2 - hDig B 6 2 1 0 + Spec.P521.curve.n =
            2 * k - (hDig B 6 2 0 0 + 2 * hDig B 6 2 1 0) by omega_using [hsum]] at this
          exact this
        · obtain rfl : j = 1 := by omega_using [h2, hj1]
          rw [show 1 - 1 = 0 from rfl, hsum] at hd
          have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
          rw [show 2 * (k : Int) - Spec.P521.curve.n - hDig B 6 2 0 0 - hDig B 6 2 0 0 + Spec.P521.curve.n =
            2 * (k - hDig B 6 2 0 0) by omega_using []] at this
          refine of_evCheck (a := 1) hcomb6Low ⟨0, by decide⟩ hk ?_
          rw [← hBk, ← d0, Int.one_mul]
          exact hdvd_two hodd this
  · -- Round `1`.
    have hj' : j < 44 := by omega_using [hor]
    rw [hHi_top, Int.mul_zero, Int.zero_add]
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [hPartT_qsum B 6 44 1 j hj] at hd
      exact ndvd1 (c := j) hj' (fun q _ => mem1z (hEps_pm _ _) _ _) hd
    · rw [hPartT_qsum B 6 44 1 j hj, hDig_qsumN B 6 (j - 1) 1 (M := 264) (by omega_using [hj, hj1]),
        Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add] at hd
      refine ndvd1 (c := j - 1) (by omega_using [hj']) (fun q _ => ?_) hd
      rw [show j * 6 = (j - 1) * 6 + 6 by omega_using [hj1]]
      exact mem1zd (hEps_pm _ _) (hEps_pm _ _) _ _

/-! ## Two sums, one per round -/

/-- A sum of the low combs: `±1` below tooth `b`, `0` from it. -/
def hu (b : Nat) (q : Nat) : List Int := if q < b then [1, -1] else [0]

/-- The sums of all `264` teeth: the only ones not below `n` in size. -/
theorem hcomb6U : decCheck (hu 264) 264 Spec.P521.curve.n 42 (fun _ => false) = true := by
  decide +kernel

private theorem mem_bdu {x : Int} {b q : Nat} (h : x ∈ hu b q) : -1 ≤ x ∧ x ≤ 1 := by
  unfold hu at h; split at h <;> simp at h <;> omega_using [h]

/-- No sum of digits in `hu (c 6 + 6)` is a multiple of `n`: below `n` in size
but for `c = 43`, which the kernel checks. -/
theorem ndvdU {c : Nat} (hc : c < 44) {g : Nat → Int} (hg : ∀ q, g q ∈ hu (c * 6 + 6) q) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 264 := by
  by_cases h43 : c = 43
  · subst h43
    rw [qsum_dsum]
    exact ndvd_of_decCheck hcomb6U (fun q _ => hg q) (c := 1) (fun q _ => mem_bdu (hg q)) (by decide +kernel)
  · have hz : ∀ q, c * 6 + 6 ≤ q → g q = 0 := fun q hq => by
      have := hg q; unfold hu at this; rw [ite_eq_right (by omega_using [hq])] at this; simpa using this
    rw [qsum_ext (a := c * 6 + 6) (by omega_using [hc]) hz]
    have h0 : g 0 = 1 ∨ g 0 = -1 := by
      have := hg 0; unfold hu at this; rw [ite_eq_left (by omega_using [])] at this; simpa using this
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show (c * 6 + 6) * 2 ≤ 516 by omega_using [hc, h43])
    have h516 : 2 ^ 516 < 2 * Spec.P521.curve.n := by decide +kernel
    generalize 2 ^ 516 = T at hp h516
    exact qsum_ndvd1 (fun q => mem_bdu (hg q)) (a := 0) (fun q hq => absurd hq (Nat.not_lt_zero q)) h0
      (by omega_using []) (Nat.lt_of_le_of_lt hp h516)

private theorem memUz {y : Int} (hy : y = 1 ∨ y = -1) (b q : Nat) : (if q < b then y else 0) ∈ hu b q := by
  unfold hu
  by_cases hq : q < b
  · simp only [hq, ↓reduceIte]; exact (pm_cases hy hy).2.2.2.1
  · simp only [hq, ↓reduceIte]; decide

private theorem memUzd {y z : Int} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) (b q : Nat) :
    (if q < b then y else 0) + -(if b ≤ q ∧ q < b + 6 then z else 0) ∈ hu (b + 6) q := by
  unfold hu
  by_cases hq : q < b
  · rw [ite_eq_left hq, ite_eq_right (show ¬ (b ≤ q ∧ q < b + 6) by omega_using [hq]),
      ite_eq_left (show q < b + 6 by omega_using [hq]), Int.neg_zero, Int.add_zero]
    exact (pm_cases hy hy).2.2.2.1
  · by_cases hq' : q < b + 6
    · rw [ite_eq_right hq, ite_eq_left (show b ≤ q ∧ q < b + 6 by omega_using [hq, hq']), ite_eq_left hq',
        Int.zero_add]
      exact (pm_cases hz hz).2.2.2.2
    · rw [ite_eq_right hq, ite_eq_right (show ¬ (b ≤ q ∧ q < b + 6) by omega_using [hq']), ite_eq_right hq']
      decide

/-- Before comb `j` of round `i` (`1 ≤ j ≤ 44`), the sum of combs `0` to `j - 1`
is no multiple of `n`, nor (`j < 44`) is it less comb `j`'s digit. -/
theorem hcomb6Up (B i : Nat) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 44) :
    ¬ (Spec.P521.curve.n : Int) ∣ hLo B 6 i j ∧
      (j < 44 → ¬ (Spec.P521.curve.n : Int) ∣ (hLo B 6 i j - hDig B 6 2 j i)) := by
  refine ⟨fun hd => ?_, fun hjn hd => ?_⟩
  · rw [hLo_qsum B 6 i (M := 264) j (by omega_using [hj])] at hd
    refine ndvdU (c := j - 1) (by omega_using [hj]) (fun q => ?_) hd
    rw [show (j - 1) * 6 + 6 = j * 6 by omega_using [hj1]]
    exact memUz (hEps_pm _ _) _ _
  · rw [hLo_qsum B 6 i (M := 264) j (by omega_using [hj]), hDig_qsumN B 6 j i (M := 264) (by omega_using [hjn]),
      Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add] at hd
    exact ndvdU (c := j) hjn (fun q => memUzd (hEps_pm _ _) (hEps_pm _ _) _ _) hd

/-- The base-`4` digits `r` of `U` as `r + 2 mod 4`: `hW B M + 2 S` is
`flip4 M B` (`wd r + 2 = r + 2 mod 4`), and `flip4` undoes itself, so `hW`
gives `B`. -/
def flip4 : Nat → Nat → Nat
  | 0, _ => 0
  | M + 1, U => (U % 4 + 2) % 4 + 4 * flip4 M (U / 4)

theorem wd_add_two : ∀ r < 4, wd r + 2 = (((r + 2) % 4 : Nat) : Int) := by decide

theorem hW_flip4 : ∀ M B, hW B M + 2 * hS M = flip4 M B
  | 0, _ => rfl
  | M + 1, B => by
    have e : hW B (M + 1) = wd (B % 4) + 4 * hW (B / 4) M := rfl
    have e2 : hS (M + 1) = 1 + 4 * hS M := rfl
    have h := hW_flip4 M (B / 4)
    have hw := wd_add_two (B % 4) (Nat.mod_lt _ (by decide))
    rw [e, e2, flip4, Int.natCast_add, Int.natCast_mul, ← h]
    omega_using [hw]

theorem flip4_lt : ∀ M U, flip4 M U < 2 ^ (M * 2)
  | 0, _ => Nat.one_pos
  | M + 1, U => by
    have := flip4_lt M (U / 4)
    have h4 : 2 ^ ((M + 1) * 2) = 4 * 2 ^ (M * 2) := by rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    rw [flip4, h4]
    omega_using [this]

/-- Adding two modulo four toggles the high bit of each base-four digit.
Undo all toggles at once with the mask obtained from zero. -/
theorem flip4_xor : ∀ M U, flip4 M U ^^^ flip4 M 0 = U % 2 ^ (M * 2)
  | 0, _ => by rw [Nat.zero_mul, Nat.pow_zero, Nat.mod_one]; simp only [flip4, Nat.xor_self]
  | M + 1, U => by
    have h4 : 2 ^ ((M + 1) * 2) = 4 * 2 ^ (M * 2) := by rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    have lo (u : Nat) : flip4 (M + 1) u % 4 = (u % 4 + 2) % 4 := by rw [flip4]; omega_using []
    have hi (u : Nat) : flip4 (M + 1) u / 4 = flip4 M (u / 4) := by rw [flip4]; omega_using []
    have digit : ∀ r < 4, ((r + 2) % 4) ^^^ 2 = r := by decide
    have xlo (a b : Nat) : (a ^^^ b) % 4 = a % 4 ^^^ b % 4 := Nat.xor_mod_two_pow (n := 2)
    have xhi (a b : Nat) : (a ^^^ b) / 4 = a / 4 ^^^ b / 4 := Nat.xor_div_two_pow (n := 2)
    rw [← Nat.mod_add_div (flip4 (M + 1) U ^^^ flip4 (M + 1) 0) 4, xlo, xhi,
      lo, lo, hi, hi, Nat.zero_div, flip4_xor M (U / 4), show (0 % 4 + 2) % 4 = 2 from rfl,
      digit _ (Nat.mod_lt _ (by decide)), h4, Nat.mod_mul]

/-- `4^264`, as an integer. -/
def t528 : Int := 2 ^ 528

theorem t528_eq : t528 = ((2 ^ (264 * 2) : Nat) : Int) := by decide +kernel

/-- For each `j` with `|j| ≤ 128`, `j n = S + 2 W` gives a `B` outside `[c₀, c₀ + n)`. -/
def diffCheck : Bool :=
  (List.range 257).all fun i =>
    let num : Int := ((i : Int) - 128) * Spec.P521.curve.n - hS 264
    let U : Int := num / 2 + 2 * hS 264
    num % 2 != 0 || decide (U < 0) || decide (t528 ≤ U) ||
      let B := U.toNat ^^^ flip4 264 0; !(decide (hc0 ≤ B) && decide (B < hc0 + Spec.P521.curve.n))

theorem hcomb6DiffChk : diffCheck = true := by decide +kernel

/-- The last addition of two sums, `A₀ + 2 A₁`, adds no point to itself. -/
theorem hcomb6Diff {k : Nat} (hk : k < Spec.P521.curve.n) :
    ¬ (Spec.P521.curve.n : Int) ∣ (hLo (k + hc0) 6 0 44 - 2 * hLo (k + hc0) 6 1 44) := by
  intro hd
  rw [hLo_round, hLo_round] at hd
  have hD := hRound_diff (k + hc0) 6 44
  rw [show (44 * 6 : Nat) = 264 from rfl] at hD
  -- The size: digits `ε₀ - 2 ε₁`, at most `3`.
  have hq : hRound (k + hc0) 6 2 44 0 - 2 * hRound (k + hc0) 6 2 44 1 =
      qsum (fun q => hEps (k + hc0) (q * 2 + 0) - 2 * hEps (k + hc0) (q * 2 + 1)) 264 := by
    rw [hRound_qsum, hRound_qsum, qsum_two, Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add]
    exact qsum_congr fun q _ => by rw [Int.sub_eq_add_neg]
  obtain ⟨b1, b2⟩ := dsum_bound (g := fun q => hEps (k + hc0) (q * 2 + 0) - 2 * hEps (k + hc0) (q * 2 + 1)) (c := 3)
    264 0 fun q _ => by
      rcases hEps_pm (k + hc0) ((0 + q) * 2 + 0) with a | a <;> rcases hEps_pm (k + hc0) ((0 + q) * 2 + 1) with b | b <;>
        simp only [a, b] <;> decide
  rw [← qsum_dsum, ← hq] at b1 b2
  obtain ⟨m, hm⟩ := hd
  rw [hm] at b1 b2
  have hJ : (3 : Int) * (2 ^ (264 * 2) - 1) < 3 * ((128 + 1) * Spec.P521.curve.n) := by decide +kernel
  generalize (3 : Int) * (2 ^ (264 * 2) - 1) = X at b1 b2 hJ
  obtain ⟨l1, l2⟩ := abs_le_of_mul (n := Spec.P521.curve.n) (m := m) (J := 128)
    (by omega_using [b1, hJ]) (by omega_using [b2, hJ])
  have hchk := hcomb6DiffChk
  unfold diffCheck at hchk
  rw [List.all_eq_true] at hchk
  have hi := hchk (m + 128).toNat (List.mem_range.mpr (by omega_using [l1, l2]))
  rw [show (((m + 128).toNat : Nat) : Int) - 128 = m by omega_using [l1]] at hi
  dsimp only at hi
  -- `m n - S = 2 W`, and `W + 2 S` is `flip4` of `B`.
  have hW2 : m * Spec.P521.curve.n - hS 264 = 2 * hW (k + hc0) 264 := by
    rw [Int.mul_comm]; omega_using [hD, hm]
  have hF := hW_flip4 264 (k + hc0)
  have hFl := flip4_lt 264 (k + hc0)
  rw [hW2, Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by decide), hF, Int.toNat_natCast,
    flip4_xor] at hi
  have hlt : k + hc0 < 2 ^ (264 * 2) := by
    have := hc0_two
    rw [show 264 * 2 = 528 from rfl]
    generalize 2 ^ 528 = T at this ⊢
    omega_using [hk, this]
  rw [Nat.mod_eq_of_lt hlt] at hi
  have a1 : decide (((flip4 264 (k + hc0) : Nat) : Int) < 0) = false :=
    decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
  have hF' : ((flip4 264 (k + hc0) : Nat) : Int) < t528 := by
    rw [t528_eq]; exact Int.ofNat_lt.mpr hFl
  have a2 : decide (t528 ≤ ((flip4 264 (k + hc0) : Nat) : Int)) = false :=
    decide_eq_false (Int.not_le.mpr hF')
  have a3 : decide (hc0 ≤ k + hc0) = true := decide_eq_true (Nat.le_add_left _ _)
  have a4 : decide (k + hc0 < hc0 + Spec.P521.curve.n) = true := decide_eq_true (by omega_using [hk])
  rw [bne_self_eq_false, a1, a2, a3, a4] at hi
  exact absurd hi (by decide)

/-! ## Chains over half of the combs

With four accumulators, each round's combs are added in two chains, combs
`0` to `21` and `22` to `43`, and the two chains' sums are then added. The
low chain's sums are `hcomb6Up`'s; the high chain's are `4^132` times sums
below `n` in size (`hcomb6Hi`); and the low chain's sum less the high
chain's has every digit `±1` (`hcomb6LoHi`). -/

theorem ndvd_two_pow {n : Nat} (hodd : n % 2 = 1) {x : Int} : ∀ a, (n : Int) ∣ 2 ^ a * x → (n : Int) ∣ x
  | 0, h => by rwa [Int.pow_zero, Int.one_mul] at h
  | a + 1, h => ndvd_two_pow hodd a (hdvd_two hodd (by rwa [Int.pow_succ, Int.mul_comm (2 ^ a) 2, Int.mul_assoc] at h))

theorem n_odd' : Spec.P521.curve.n % 2 = 1 := by decide +kernel

/-- A sum of digits that are zero below `132` is no multiple of `n` if the
digits from `132` on give none. -/
theorem ndvd_shift {g : Nat → Int} (hg : ∀ q < 132, g q = 0)
    (h : ¬ (Spec.P521.curve.n : Int) ∣ qsum (fun x => g (132 + x)) 132) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 264 := fun d => by
  rw [show (264 : Nat) = 132 + 132 from rfl, qsum_shift, qsum_zero hg, Int.zero_add] at d
  exact h (ndvd_two_pow n_odd' _ d)

private theorem memHi {y : Int} (hy : y = 1 ∨ y = -1) (j x : Nat) :
    (if 132 + x < (22 + j) * 6 then y else 0) + -(if 132 + x < 22 * 6 then y else 0) ∈ hu (j * 6) x := by
  rw [ite_eq_right (show ¬ 132 + x < 22 * 6 by omega_using []), Int.neg_zero, Int.add_zero]
  unfold hu
  by_cases hx : x < j * 6
  · rw [ite_eq_left (show 132 + x < (22 + j) * 6 by omega_using [hx]), ite_eq_left hx]; exact (pm_cases hy hy).2.2.2.1
  · rw [ite_eq_right (show ¬ 132 + x < (22 + j) * 6 by omega_using [hx]), ite_eq_right hx]; decide

private theorem memHiD {y z : Int} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) (j x : Nat) :
    (if 132 + x < (22 + j) * 6 then y else 0) + -(if 132 + x < 22 * 6 then y else 0) +
      -(if (22 + j) * 6 ≤ 132 + x ∧ 132 + x < (22 + j) * 6 + 6 then z else 0) ∈ hu (j * 6 + 6) x := by
  rw [ite_eq_right (show ¬ 132 + x < 22 * 6 by omega_using []), Int.neg_zero, Int.add_zero]
  unfold hu
  by_cases hx : x < j * 6
  · rw [ite_eq_left (show 132 + x < (22 + j) * 6 by omega_using [hx]),
      ite_eq_right (show ¬ ((22 + j) * 6 ≤ 132 + x ∧ 132 + x < (22 + j) * 6 + 6) by omega_using [hx]),
      ite_eq_left (show x < j * 6 + 6 by omega_using [hx]), Int.neg_zero, Int.add_zero]
    exact (pm_cases hy hy).2.2.2.1
  · rw [ite_eq_right (show ¬ 132 + x < (22 + j) * 6 by omega_using [hx]), Int.zero_add]
    by_cases hx' : x < j * 6 + 6
    · rw [ite_eq_left (show (22 + j) * 6 ≤ 132 + x ∧ 132 + x < (22 + j) * 6 + 6 by omega_using [hx, hx']), ite_eq_left hx']
      exact (pm_cases hz hz).2.2.2.2
    · rw [ite_eq_right (show ¬ ((22 + j) * 6 ≤ 132 + x ∧ 132 + x < (22 + j) * 6 + 6) by omega_using [hx']), ite_eq_right hx']
      decide

/-- The high chain of round `i` (combs `22` on): before comb `22 + j`
(`1 ≤ j ≤ 22`), its sum is no multiple of `n`, nor (`j < 22`) is it less
comb `22 + j`'s digit. -/
theorem hcomb6Hi (B i : Nat) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 22) :
    ¬ (Spec.P521.curve.n : Int) ∣ (hLo B 6 i (22 + j) - hLo B 6 i 22) ∧
      (j < 22 → ¬ (Spec.P521.curve.n : Int) ∣ (hLo B 6 i (22 + j) - hLo B 6 i 22 - hDig B 6 2 (22 + j) i)) := by
  have e1 := hLo_qsum B 6 i (M := 264) (22 + j) (by omega_using [hj])
  have e0 := hLo_qsum B 6 i (M := 264) 22 (by decide)
  refine ⟨fun hd => ?_, fun hjn hd => ?_⟩
  · rw [e1, e0, Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add] at hd
    refine ndvd_shift (fun q hq => ?_) ?_ hd
    · rw [ite_eq_left (show q < (22 + j) * 6 by omega_using [hq]), ite_eq_left (show q < 22 * 6 by omega_using [hq])]
      exact Int.add_right_neg _
    · rw [← qsum_ext (M := 264) (by decide) fun q hq => by
        rw [ite_eq_right (show ¬ 132 + q < (22 + j) * 6 by omega_using [hq, hj]),
          ite_eq_right (show ¬ 132 + q < 22 * 6 by omega_using [hq]), Int.neg_zero, Int.add_zero]]
      refine ndvdU (c := j - 1) (by omega_using [hj]) (fun q => ?_)
      rw [show (j - 1) * 6 + 6 = j * 6 by omega_using [hj1]]
      exact memHi (hEps_pm _ _) _ _
  · rw [e1, e0, hDig_qsumN B 6 (22 + j) i (M := 264) (by omega_using [hjn]), Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ← qsum_neg, ← qsum_add, ← qsum_neg, ← qsum_add] at hd
    refine ndvd_shift (fun q hq => ?_) ?_ hd
    · rw [ite_eq_left (show q < (22 + j) * 6 by omega_using [hq]), ite_eq_left (show q < 22 * 6 by omega_using [hq]),
        ite_eq_right (show ¬ ((22 + j) * 6 ≤ q ∧ q < (22 + j) * 6 + 6) by omega_using [hq]), Int.add_right_neg,
        Int.neg_zero, Int.add_zero]
    · rw [← qsum_ext (M := 264) (by decide) fun q hq => by
        rw [ite_eq_right (show ¬ 132 + q < (22 + j) * 6 by omega_using [hq, hjn]),
          ite_eq_right (show ¬ 132 + q < 22 * 6 by omega_using [hq]),
          ite_eq_right (show ¬ ((22 + j) * 6 ≤ 132 + q ∧ 132 + q < (22 + j) * 6 + 6) by omega_using [hq, hjn]),
          Int.neg_zero, Int.add_zero, Int.add_zero]]
      exact ndvdU (c := j) (by omega_using [hjn]) (fun q => memHiD (hEps_pm _ _) (hEps_pm _ _) _ _)

/-- Round `i`'s low chain's sum less its high chain's is no multiple of `n`:
the two chains' sums are not the same point, so adding them is safe. -/
theorem hcomb6LoHi (B i : Nat) :
    ¬ (Spec.P521.curve.n : Int) ∣ (hLo B 6 i 22 - (hLo B 6 i 44 - hLo B 6 i 22)) := fun hd => by
  rw [hLo_qsum B 6 i (M := 264) 44 (by decide), hLo_qsum B 6 i (M := 264) 22 (by decide), Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add, ← qsum_neg, ← qsum_add] at hd
  refine ndvdU (c := 43) (by decide) (fun q => ?_) hd
  have hy := hEps_pm B (q * 2 + i)
  unfold hu
  by_cases hq : q < 264
  · rw [ite_eq_left (show q < 43 * 6 + 6 by omega_using [hq]), ite_eq_left (show q < 44 * 6 by omega_using [hq])]
    by_cases h2 : q < 22 * 6
    · rw [ite_eq_left h2]
      rcases hy with h | h <;> rw [h] <;> decide
    · rw [ite_eq_right h2]
      rcases hy with h | h <;> rw [h] <;> decide
  · rw [ite_eq_right (show ¬ q < 43 * 6 + 6 by omega_using [hq]), ite_eq_right (show ¬ q < 44 * 6 by omega_using [hq]),
      ite_eq_right (show ¬ q < 22 * 6 by omega_using [hq])]
    decide

end VG.Proof.P521
