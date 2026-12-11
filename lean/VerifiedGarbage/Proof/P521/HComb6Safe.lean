module

public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Spec.P521
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
import VerifiedGarbage.Proof.Weierstrass.HambTwo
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
(`evCheck`). So with one sum (round `1`'s combs, a doubling, round `0`'s),
no addition of the comb fails for any `k < n` (`hcomb6Safe`).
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

theorem hcomb6R1 : (List.range 44).all (fun c => decCheck (hd1 (c * 6)) 264 Spec.P521.curve.n 42 (fun _ => false)) = true := by
  decide +kernel

theorem hcomb6R0 : (List.range 43).all (fun c => decCheck (hd0 (c * 6 + 12)) 264 Spec.P521.curve.n 128 (fun _ => false)) = true := by
  decide +kernel

/-- `c₀ = (2^528 - 1 - n) / 2`: the comb reads `B = k + c₀`. -/
def hc0 : Nat := (2 ^ 528 - 1 - Spec.P521.curve.n) / 2

theorem hcomb6Low :
    evCheck Spec.P521.curve.n hc0 12 (fun e => evDig 6 0 e) ((Spec.P521.curve.n + 1) / 2 : Nat) = true ∧
    evCheck Spec.P521.curve.n hc0 12 (fun e => evDig 6 0 e + 2 * evDig 6 1 e) ((Spec.P521.curve.n + 1) / 2 : Nat) = true ∧
    evCheck Spec.P521.curve.n hc0 12 (fun e => evDig 6 0 e) 1 = true := by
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
  have h := hcomb6R1
  rw [List.all_eq_true] at h
  exact ndvd_of_decCheck (h c (List.mem_range.mpr hc)) hg (c := 1) (fun q hq => mem_bd1 (hg q hq))
    (by decide +kernel)

/-- No sum of digits in `hd0 (c 6 + 12)` is a multiple of `n`. -/
theorem ndvd0 {c : Nat} (hc : c < 43) {g : Nat → Int} (hg : ∀ q < 264, g q ∈ hd0 (c * 6 + 12) q) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 264 := by
  rw [qsum_dsum]
  have h := hcomb6R0
  rw [List.all_eq_true] at h
  exact ndvd_of_decCheck (h c (List.mem_range.mpr hc)) hg (c := 3) (fun q hq => mem_bd0 (hg q hq))
    (by decide +kernel)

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
    have d0 := hDig_evBits (t := 6) (c := 0) (L := 12) B (by decide)
    have d1 := hDig_evBits (t := 6) (c := 1) (L := 12) B (by decide)
    obtain ⟨c1, c2, c3⟩ := hcomb6Low
    have hinv : (Spec.P521.curve.n : Int) ∣ 2 * (((Spec.P521.curve.n + 1) / 2 : Nat) : Int) - 1 :=
      ⟨1, by decide +kernel⟩
    have hodd : Spec.P521.curve.n % 2 = 1 := by decide +kernel
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · by_cases h2 : 2 ≤ j
      · rw [hz] at hd
        refine ndvd0 (c := j - 2) (by omega_using [hj, h2]) (fun q _ => ?_) hd
        rw [show (j - 2) * 6 + 12 = j * 6 by omega_using [h2]]
        exact mem0z (hEps_pm _ _) (hEps_pm _ _) _ _
      · obtain rfl : j = 1 := by omega_using [h2, hj1]
        rw [hsum] at hd
        refine of_evCheck c1 hinv hk ?_
        rw [← hBk, ← d0]
        have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
        rw [show 2 * (k : Int) - Spec.P521.curve.n - hDig B 6 2 0 0 + Spec.P521.curve.n =
          2 * k - hDig B 6 2 0 0 by omega_using []] at this
        exact this
    · by_cases h3 : 3 ≤ j
      · rw [hz, hDig_qsumN B 6 (j - 1) 0 (M := 264) (by omega_using [hj, h3]), Int.sub_eq_add_neg, ← qsum_neg,
          ← qsum_add] at hd
        refine ndvd0 (c := j - 3) (by omega_using [hj, h3]) (fun q _ => ?_) hd
        rw [show (j - 3) * 6 + 12 = (j - 1) * 6 by omega_using [h3], show j * 6 = (j - 1) * 6 + 6 by omega_using [h3]]
        exact mem0zd (hEps_pm _ _) (hEps_pm _ _) _ _
      · by_cases h2 : 2 ≤ j
        · obtain rfl : j = 2 := by omega_using [h2, h3]
          have hs := hPartT_step (B := B) (t := 6) (s := 2) (nc := 44) (i := 0) (j := 2) (by decide) (by decide)
          rw [show 2 - 1 = 1 from rfl] at hs hd
          rw [hs] at hsum
          refine of_evCheck c2 hinv hk ?_
          rw [← hBk, ← d0, ← d1]
          have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
          rw [show 2 * hHi B 6 2 44 1 + hPartT B 6 2 44 0 2 - hDig B 6 2 1 0 + Spec.P521.curve.n =
            2 * k - (hDig B 6 2 0 0 + 2 * hDig B 6 2 1 0) by omega_using [hsum]] at this
          exact this
        · obtain rfl : j = 1 := by omega_using [h2, hj1]
          rw [show 1 - 1 = 0 from rfl, hsum] at hd
          have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
          rw [show 2 * (k : Int) - Spec.P521.curve.n - hDig B 6 2 0 0 - hDig B 6 2 0 0 + Spec.P521.curve.n =
            2 * (k - hDig B 6 2 0 0) by omega_using []] at this
          refine of_evCheck (a := 1) c3 ⟨0, by decide⟩ hk ?_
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

end VG.Proof.P521
