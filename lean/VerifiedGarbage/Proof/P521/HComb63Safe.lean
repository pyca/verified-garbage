module

public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Proof.Weierstrass.HambStride
public import VerifiedGarbage.Proof.P521.HComb6Safe
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.Framework.Omega

/-! # p521: no sum of the signed comb in 3 rounds is a multiple of `n`

The (29, 6, 3) comb reads `N = 522` bits, so `2^N` is just above `2 n` and
the bounds of `Proof/Weierstrass/HambSafeS.lean` do not apply. As
`HComb6Safe.lean` does for two rounds, the kernel checks that no multiple of
`n` in reach has digits of the shape of the comb's sums (`decCheck`): written
out, such a sum is a sign, or nothing, at each bit's place (`sg`), and two
places are a digit to the base `4` (`psum3_dsum`). But for the additions of
combs `1` and `0` of round `0`, the sum is `2 k - n` less the low combs'
digits: there `k` would have to be in reach of `n / 2`, whose bits are not
those digits' (`low_ne63`), or, for the last addition, be the first digit
modulo `n`, which it never is (`first_ne63`), so no scalar needs a fix-up.
-/

-- separate module: the kernel's checks of the comb's sums, the curve's and not the target's, which no change
-- to a proof that uses them should repeat.

@[expose] public section

namespace VG.Proof.P521

open VG.Proof.Weierstrass

/-- The offset of the comb's scalar: `B = k + c₀` for `[k]G`. -/
def hc063 : Nat := (2 ^ 522 - 1 - Spec.P521.curve.n) / 2

theorem hc063_two : 2 * hc063 + Spec.P521.curve.n + 1 = 2 ^ 522 := by decide +kernel

/-- `B = k + c₀` for `k < n`. -/
theorem hB63_eq {k : Nat} (hk : k < Spec.P521.curve.n) : (k + hc063) % 2 ^ 522 = k + hc063 := by
  refine Nat.mod_eq_of_lt ?_
  have := hc063_two
  generalize 2 ^ 522 = T at *
  omega_using [hk, this]

/-- Digits `s (3 q) + 2 s (3 q + 1) + 4 s (3 q + 2)` to the base `8`: `s p` at the bits' places. -/
private theorem psum3_bits (s : Nat → Int) : ∀ M,
    psum 3 (fun q => s (3 * q) + 2 * s (3 * q + 1) + 4 * s (3 * q + 2)) M = psum 1 s (3 * M)
  | 0 => rfl
  | M + 1 => by
    rw [psum_succ, psum3_bits s M, show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by omega, psum_succ, psum_succ, psum_succ,
      show (3 * M + 1 + 1) * 1 = M * 3 + 2 by omega, show (3 * M + 1) * 1 = M * 3 + 1 by omega,
      show 3 * M * 1 = M * 3 by omega, Int.pow_add, Int.pow_add, show (2 : Int) ^ 2 = 4 from rfl,
      show (2 : Int) ^ 1 = 2 from rfl]
    grind

/-- Two bits' places are a digit to the base `4`. -/
private theorem psum1_qsum (s : Nat → Int) : ∀ M,
    psum 1 s (2 * M) = qsum (fun m => s (2 * m) + 2 * s (2 * m + 1)) M
  | 0 => rfl
  | M + 1 => by
    have e : qsum (fun m => s (2 * m) + 2 * s (2 * m + 1)) (M + 1) =
      qsum (fun m => s (2 * m) + 2 * s (2 * m + 1)) M + (s (2 * M) + 2 * s (2 * M + 1)) * 2 ^ (M * 2) := rfl
    rw [e, ← psum1_qsum s M, show 2 * (M + 1) = 2 * M + 1 + 1 by omega, psum_succ, psum_succ,
      show (2 * M + 1) * 1 = M * 2 + 1 by omega, show 2 * M * 1 = M * 2 by omega, Int.pow_add,
      show (2 : Int) ^ 1 = 2 from rfl]
    grind

/-- What round `i`'s sums have at the bit's place `p`: `x`, their own round's, at the lowest of a tooth's three, then
the rounds above. -/
private def sg (B i : Nat) (x : Nat → Int) (p : Nat) : Int :=
  if p % 3 = 0 then x (p / 3) else if p % 3 ≤ 2 - i then hEps B (p / 3 * 3 + (i + p % 3)) else 0

/-- The values of `sg`, for those of `x` at the tooth `q` in `l q`. -/
private def sgs (i : Nat) (l : Nat → List Int) (p : Nat) : List Int :=
  if p % 3 = 0 then l (p / 3) else if p % 3 ≤ 2 - i then [1, -1] else [0]

/-- The digits to the base `4`, of two places each. -/
private def dg63 (i : Nat) (l : Nat → List Int) (m : Nat) : List Int :=
  (sgs i l (2 * m)).flatMap fun a => (sgs i l (2 * m + 1)).map fun b => a + 2 * b

private theorem sg_tooth (B i : Nat) (x : Nat → Int) (q : Nat) (hi : i < 3) :
    2 * hiDig B 3 (i + 1) q + x q =
      sg B i x (3 * q) + 2 * sg B i x (3 * q + 1) + 4 * sg B i x (3 * q + 2) := by
  unfold sg
  rw [show 3 * q % 3 = 0 by omega, show 3 * q / 3 = q by omega, show (3 * q + 1) % 3 = 1 by omega,
    show (3 * q + 1) / 3 = q by omega, show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [hiDig, isum, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte,
      Int.pow_zero, Int.pow_succ, Nat.succ_ne_zero] <;> omega

private theorem sg_mem {B i : Nat} {x : Nat → Int} {l : Nat → List Int} {p : Nat} (h : x (p / 3) ∈ l (p / 3)) :
    sg B i x p ∈ sgs i l p := by
  unfold sg sgs
  split
  · exact h
  · split
    · rcases hEps_pm B (p / 3 * 3 + (i + p % 3)) with h | h <;> rw [h] <;> decide
    · exact List.mem_cons_self

private theorem sg_bd (B i : Nat) {x : Nat → Int} (hx : ∀ q, -1 ≤ x q ∧ x q ≤ 1) (p : Nat) :
    -1 ≤ sg B i x p ∧ sg B i x p ≤ 1 := by
  unfold sg
  split
  · exact hx _
  · split
    · rcases hEps_pm B (p / 3 * 3 + (i + p % 3)) with h | h <;> rw [h] <;> decide
    · decide

/-- What a sum of round `i` has of round `i` at tooth `q`: anything (but in the topmost round, whose first comb is all
there is at first, at the teeth that every later sum has); for round `0`, from comb `2` on, nothing at the lowest `12`. -/
private def xs63 (i q : Nat) : List Int :=
  if i = 2 then (if q < 6 then [0] else if q < 168 then [0, 1, -1] else [1, -1])
  else if i = 0 then (if q < 12 then [0] else [0, 1, -1]) else [0, 1, -1]

private theorem chk2 : decCheck (dg63 2 (xs63 2)) 261 Spec.P521.curve.n 2 (fun _ => false) = true ∧
    decCheck (dg63 2 fun _ => [1, -1]) 261 Spec.P521.curve.n 2 (fun _ => false) = true := by
  decide +kernel

private theorem chk1 : decCheck (dg63 1 (xs63 1)) 261 Spec.P521.curve.n 2 (fun _ => false) = true := by
  decide +kernel

private theorem chk0 : decCheck (dg63 0 (xs63 0)) 261 Spec.P521.curve.n 2 (fun _ => false) = true := by
  decide +kernel

private theorem len63 : (3 : Int) * (2 ^ (261 * 2) - 1) < 3 * (((2 : Nat) + 1) * Spec.P521.curve.n) := by
  decide +kernel

/-- What a sum has of its own round: nothing below tooth `6 c` and a sign from it on. -/
private def Own63 (c : Nat) (x : Nat → Int) : Prop := ∀ q, if q < c * 6 then x q = 0 else x q = 1 ∨ x q = -1

/-- No sum of round `i` is a multiple of `n`, but round `0`'s with one of the two lowest combs. -/
private theorem ndvd63 (B : Nat) {i c : Nat} (hi : i < 3) (h2 : i = 2 → c < 29) (h0 : i = 0 → 2 ≤ c) {x : Nat → Int}
    (hx : Own63 c x) :
    ¬ (Spec.P521.curve.n : Int) ∣ psum 3 (fun q => 2 * hiDig B 3 (i + 1) q + x q) 174 := by
  rw [psum_congr fun q _ => sg_tooth B i x q hi, psum3_bits, show 3 * 174 = 2 * 261 from rfl, psum1_qsum, qsum_dsum]
  have hx1 : ∀ q, x q ∈ ([0, 1, -1] : List Int) := fun q => by
    have := hx q; split at this
    · rw [this]; decide
    · rcases this with h | h <;> rw [h] <;> decide
  have hxb : ∀ q, -1 ≤ x q ∧ x q ≤ 1 := fun q => by
    have := hx1 q; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have mem : ∀ l : Nat → List Int, (∀ q, x q ∈ l q) → ∀ m < 261,
      sg B i x (2 * m) + 2 * sg B i x (2 * m + 1) ∈ dg63 i l m := fun l hl m _ =>
    List.mem_flatMap.mpr ⟨_, sg_mem (hl _), List.mem_map.mpr ⟨_, sg_mem (hl _), rfl⟩⟩
  have bd : ∀ m < 261, -3 ≤ sg B i x (2 * m) + 2 * sg B i x (2 * m + 1) ∧
      sg B i x (2 * m) + 2 * sg B i x (2 * m + 1) ≤ 3 := fun m _ => by
    have a := sg_bd B i hxb (2 * m)
    have b := sg_bd B i hxb (2 * m + 1)
    omega
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · refine ndvd_of_decCheck chk0 (mem (xs63 0) fun q => ?_) (c := 3) bd len63
    show x q ∈ if q < 12 then [0] else [0, 1, -1]
    split
    · have := hx q
      have := h0 rfl
      rw [ite_eq_left (by omega)] at *
      rw [‹x q = 0›]; exact List.mem_cons_self
    · exact hx1 q
  · exact ndvd_of_decCheck chk1 (mem (xs63 1) hx1) (c := 3) bd len63
  · by_cases hc : c = 0
    · subst hc
      refine ndvd_of_decCheck chk2.2 (mem (fun _ => [1, -1]) fun q => ?_) (c := 3) bd len63
      have := hx q
      rw [ite_eq_right (by omega)] at this
      rcases this with h | h <;> rw [h] <;> decide
    · refine ndvd_of_decCheck chk2.1 (mem (xs63 2) fun q => ?_) (c := 3) bd len63
      show x q ∈ if q < 6 then [0] else if q < 168 then [0, 1, -1] else [1, -1]
      have h := hx q
      have := h2 rfl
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
private theorem lowSolutions63 : ∀ e < 64,
    let d := strideDig 6 3 0 e
    let x := (Spec.P521.curve.n + d : Int).toNat / 2
    2 * (x : Int) = Spec.P521.curve.n + d ∧ 2 ^ 36 ≤ x ∧
      x + 2 ^ 36 < Spec.P521.curve.n ∧ strideBits 3 6 (x + hc063) ≠ e := by
  decide +kernel

/-- `2 k` is not, modulo `n`, the first digit and twice the second (or nothing). -/
private theorem low_ne63 {k : Nat} (hk : k < Spec.P521.curve.n) {B : Nat} (hB : B = k + hc063)
    {y : Int} (hy : y.natAbs ≤ 2 ^ 36 ∧ y % 2 ^ 18 = 0)
    (hd : (Spec.P521.curve.n : Int) ∣ 2 * k - (hDig B 6 3 0 0 + 2 * y)) :
    False := by
  let e := strideBits 3 6 B
  let x := (Spec.P521.curve.n + strideDig 6 3 0 e : Int).toNat / 2
  obtain ⟨hx, hl, hu, he⟩ := lowSolutions63 e (strideBits_lt 3 6 B)
  change 2 * (x : Int) = Spec.P521.curve.n + strideDig 6 3 0 e at hx
  change 2 ^ 36 ≤ x at hl
  change x + 2 ^ 36 < Spec.P521.curve.n at hu
  have hd0 : hDig B 6 3 0 0 = strideDig 6 3 0 e := hDig_strideBits B (by decide)
  have hv : (Spec.P521.curve.n : Int) ∣ (k : Int) - x - y := by
    apply hdvd_two (by decide +kernel)
    rw [show 2 * ((k : Int) - x - y) =
        2 * k - (hDig B 6 3 0 0 + 2 * y) - Spec.P521.curve.n by omega_using [hx, hd0]]
    exact Int.dvd_sub hd (Int.dvd_refl _)
  obtain ⟨hb, hm⟩ := hy
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega_using [hk, hl, hu, hb])
  apply he
  change strideBits 3 6 (x + hc063) = strideBits 3 6 B
  rw [← strideBits_mod (s := 3) (by decide) 6 (x + hc063), ← strideBits_mod (s := 3) (by decide) 6 B]
  refine congrArg (strideBits 3 6) ?_
  rw [show 2 ^ (6 * 3) = 262144 from rfl]
  rw [show (2 : Int) ^ 18 = 262144 from rfl] at hm
  omega_using [hm, hz, hB]

/-- The second digit is a multiple of `2^18`, and below `2^36`. -/
private theorem secondDigit63 (B : Nat) : (hDig B 6 3 1 0).natAbs ≤ 2 ^ 36 ∧ hDig B 6 3 1 0 % 2 ^ 18 = 0 := by
  rw [hDig_scale]
  have h := sgnSum_bound (e := fun j => hEps B ((1 * 6 + j) * 3 + 0))
    (fun _ => hEps_pm _ _) (s := 3) (by decide) 6
  rw [show (2 : Int) ^ (1 * 6 * 3) = 262144 from rfl, show 2 ^ 36 = 68719476736 from rfl]
  rw [show (2 : Int) ^ (6 * 3) = 262144 from rfl] at h
  omega_using [h]

/-- The first digit is not `k`, ... -/
private theorem first_lo63 (k : Nat) : hDig (k + hc063) 6 3 0 0 ≠ (k : Int) := by
  rw [← Int.sub_zero (k : Int)]
  exact firstDigit_neS 0 (fun _ => False) (by decide +kernel) id

/-- ... and not `k - n` for `k < n`. -/
private theorem first_hi63 {k : Nat} (hk : k < Spec.P521.curve.n) :
    hDig (k + hc063) 6 3 0 0 ≠ (k : Int) - Spec.P521.curve.n :=
  firstDigit_neS Spec.P521.curve.n (fun d => 0 ≤ d) (by decide +kernel) (by omega)

/-- The first digit is never `k mod n`. -/
private theorem first_ne63 {k : Nat} (hk : k < Spec.P521.curve.n) :
    ¬ (Spec.P521.curve.n : Int) ∣ ((k : Int) - hDig (k + hc063) 6 3 0 0) := by
  intro ⟨m, hm⟩
  have b : -(2 ^ (6 * 3) : Int) < hDig (k + hc063) 6 3 0 0 ∧ hDig (k + hc063) 6 3 0 0 < 2 ^ (6 * 3) := by
    have h := sgnSum_bound (e := fun j => hEps (k + hc063) ((0 * 6 + j) * 3 + 0))
      (fun _ => hEps_pm _ _) (s := 3) (by decide) 6
    rw [hDig_scale, show (2 : Int) ^ (0 * 6 * 3) = 1 from rfl, Int.one_mul]
    exact h
  rw [show (2 : Int) ^ (6 * 3) = 262144 from rfl] at b
  have hn : 262144 < Spec.P521.curve.n := by decide +kernel
  have h3 := first_lo63 k
  have h4 := first_hi63 hk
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

private theorem hHiS63 (B j i : Nat) (hj : j ≤ 29) (x : Nat → Int)
    (hx : ∀ q < 174, x q = if j * 6 ≤ q then hEps B (q * 3 + i) else 0) :
    2 * hHi B 6 3 29 (i + 1) + hPartT B 6 3 29 i j = psum 3 (fun q => 2 * hiDig B 3 (i + 1) q + x q) 174 := by
  rw [hHi_rsum, hPartT_rsum B 6 3 29 i j hj, ← psum_mul, ← psum_add]
  exact psum_congr fun q hq => by rw [hx q hq]

/-- With one sum, no addition of the (29, 6, 3) comb fails for `B = k + c₀`,
`k < n`: before comb `j - 1` of round `i`, the sum is no multiple of `n`, nor
is it less the comb's digit. -/
theorem hcomb63Safe {k : Nat} (hk : k < Spec.P521.curve.n) :
    ∀ i < 3, ∀ j, 1 ≤ j → j ≤ 29 → (j < 29 ∨ i + 1 < 3) →
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi (k + hc063) 6 3 29 (i + 1) + hPartT (k + hc063) 6 3 29 i j) ∧
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * hHi (k + hc063) 6 3 29 (i + 1) + hPartT (k + hc063) 6 3 29 i j -
        hDig (k + hc063) 6 3 (j - 1) i) := by
  intro i hi j hj1 hj hor
  have hBk := hB63_eq hk
  generalize hB : k + hc063 = B at hBk ⊢
  -- All the rounds: `2 k - n`.
  have hz : 2 * hHi B 6 3 29 1 + hPartT B 6 3 29 0 0 = 2 * (k : Int) - Spec.P521.curve.n := by
    have h := hHi_step (B := B) (t := 6) (s := 3) (nc := 29) (r := 0) (by decide)
    rw [hPartT_zero, Nat.zero_add] at *
    rw [Int.add_comm, ← h, hHi_zero, show 29 * 6 * 3 = 522 from rfl, hBk, ← hB]
    have h2 := hc063_two
    have h3 : (((2 ^ 522 : Nat)) : Int) = (2 : Int) ^ 522 := Int.natCast_pow 2 522
    rw [← h3]
    generalize 2 ^ 522 = T at *
    omega_using [h2]
  have s1 := hPartT_step (B := B) (t := 6) (s := 3) (nc := 29) (i := 0) (j := 1) (by decide) (by decide)
  have s2 := hPartT_step (B := B) (t := 6) (s := 3) (nc := 29) (i := 0) (j := 2) (by decide) (by decide)
  rw [show 1 - 1 = 0 from rfl] at s1
  rw [show 2 - 1 = 1 from rfl] at s2
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · by_cases hlow : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hlow
      refine low_ne63 hk hB.symm (y := 0) (by decide) ?_
      have := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
      rw [show 2 * hHi B 6 3 29 (0 + 1) + hPartT B 6 3 29 0 1 + Spec.P521.curve.n =
        2 * k - (hDig B 6 3 0 0 + 2 * 0) by rw [Nat.zero_add]; omega_using [hz, s1]] at this
      exact this
    · rw [hHiS63 B j i hj (fun q => if j * 6 ≤ q then hEps B (q * 3 + i) else 0) fun _ _ => rfl] at hd
      refine ndvd63 B hi (c := j) (by omega) (by omega) (fun q => ?_) hd
      by_cases hq : q < j * 6
      · rw [ite_eq_left hq, ite_eq_right (by omega)]
      · rw [ite_eq_right hq, ite_eq_left (by omega)]; exact hEps_pm _ _
  · by_cases hlow : i = 0 ∧ j ≤ 2
    · obtain ⟨rfl, hj2⟩ := hlow
      rw [Nat.zero_add] at hd
      have hd := Int.dvd_add hd (Int.dvd_refl (Spec.P521.curve.n : Int))
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · refine first_ne63 hk (hdvd_two (by decide +kernel) ?_)
        rw [hB]
        rw [show 1 - 1 = 0 from rfl, show 2 * hHi B 6 3 29 1 + hPartT B 6 3 29 0 1 - hDig B 6 3 0 0 + Spec.P521.curve.n =
          2 * (k - hDig B 6 3 0 0) by omega_using [hz, s1]] at hd
        exact hd
      · refine low_ne63 hk hB.symm (secondDigit63 B) ?_
        rw [show 2 - 1 = 1 from rfl, show 2 * hHi B 6 3 29 1 + hPartT B 6 3 29 0 2 - hDig B 6 3 1 0 + Spec.P521.curve.n =
          2 * k - (hDig B 6 3 0 0 + 2 * hDig B 6 3 1 0) by omega_using [hz, s1, s2]] at hd
        exact hd
    · rw [hHiS63 B j i hj (fun q => if j * 6 ≤ q then hEps B (q * 3 + i) else 0) fun _ _ => rfl,
        hDig_rsumN B 6 3 (j - 1) i (M := 174) (by omega), Int.sub_eq_add_neg, ← psum_neg, ← psum_add,
        psum_congr fun q _ => Int.add_assoc _ _ _] at hd
      refine ndvd63 B hi (c := j - 1) (by omega) (by omega) (fun q => ?_) hd
      by_cases hq : q < (j - 1) * 6
      · rw [ite_eq_left hq, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right hq]
        by_cases hq' : j * 6 ≤ q
        · rw [ite_eq_left hq', ite_eq_right (by omega), Int.neg_zero, Int.add_zero]; exact hEps_pm _ _
        · rw [ite_eq_right hq', ite_eq_left (by omega), Int.zero_add]
          rcases hEps_pm B (q * 3 + i) with h | h <;> rw [h] <;> decide

end VG.Proof.P521
