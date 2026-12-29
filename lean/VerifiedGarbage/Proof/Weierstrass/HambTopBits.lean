module

public import VerifiedGarbage.Proof.Weierstrass.HambDown
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# Hamburg's comb from the top down, for more bits than the order's

A comb of `J` combs of `w` teeth in `s` rounds reads `N = J w s` bits, a few more than the order
`n` has. `oneOk` (`HambOne.lean`) lets every one of them be either sign, and so finds multiples
of `n` among sums that no scalar gives. But `B = k + c₀` for `k < n` has at most two values of
its bits from `q` up, for `2^q` near `n`: `downRows` takes those as fixed, their signed sum `topS`,
and only the signs below `q` as free, and `noHitV` tries the few multiples of `n` as near to the
fixed sum as the free signs reach. `topDownOk` is every addition's check for each value of the
top bits, and the last addition's (`lastOk`, and `last0Ok` for `k = 0`), which the kernel evaluates
for the comb's shape; `safeDown_of_topDownOk` gives `SafeDown` from it.

`c₀` is `(2^N - 1 - n) / 2 + r n`: every `r` whose bits fit gives the same multiple of `G`
(`hamb_final_mod`), and moves the scalars for which the last addition would not be exact.
-/

-- separate module: only the combs that read more bits than the order's use it, and the others'
-- certificates do not depend on it.

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-! ## Sums of signs, those from `q` up fixed -/

/-- `Σ_{p ∈ L, p ≥ q} ± 2^p`, the sign of `p` from bit `p - q` of `h`. -/
def topS (q h : Nat) : List Nat → Int
  | [] => 0
  | p :: L => if p < q then topS q h L else
    (if h.testBit (p - q) then ((2 ^ p : Nat) : Int) else -((2 ^ p : Nat) : Int)) + topS q h L

theorem lsum_split (B q : Nat) : ∀ L : List Nat,
    lsum (hEps B) L = lsum (hEps B) (L.filter (· < q)) + topS q (B / 2 ^ q) L
  | [] => rfl
  | p :: L => by
    rw [lsum, topS, List.filter_cons, lsum_split B q L]
    by_cases hp : p < q
    · simp only [hp, decide_true, ↓reduceIte, lsum]; omega_using []
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, hEps, Nat.testBit_div_two_pow]
      rw [show p - q + q = p by omega_using [hp]]
      push_cast
      split <;> omega_using []

/-- No sum of signs over the bits of `M`, plus `V`, is a multiple of `n`: `2 u - M + V = a n` for
no submask `u` of `M`, for each `a` from `(V - M) / n` on that `M` reaches. -/
def noHitV (n M : Nat) (V : Int) : Bool :=
  let lo := (V - M) / (n : Int)
  (List.range (2 * M / n + 2)).all fun a =>
    match (lo + a) * n - V + M with
    | .ofNat x => !(x % 2 == 0 && (x / 2 &&& M) == x / 2)
    | .negSucc _ => true

theorem noHitV_ok {n M u : Nat} {V : Int} (hn : 0 < n) (h : noHitV n M V = true) (hu : Sub u M) :
    ¬ (n : Int) ∣ 2 * (u : Int) - M + V := by
  rintro ⟨j, hj⟩
  have hle := hu.le
  have hn' : (0 : Int) < n := by exact_mod_cast hn
  have h1 := Int.ediv_mul_le (V - M) (Int.ne_of_gt hn')
  have h2 := Int.lt_ediv_add_one_mul_self (V - M) hn'
  unfold noHitV at h
  dsimp only at h
  generalize (V - M) / (n : Int) = lo at h h1 h2
  rw [Int.mul_comm (n : Int) j] at hj
  have hlo : lo ≤ j := by
    refine Int.not_lt.1 fun hlt => ?_
    have := Int.mul_le_mul_of_nonneg_right (show j + 1 ≤ lo by omega_using [hlt]) (Int.le_of_lt hn')
    rw [Int.add_mul, Int.one_mul] at this
    omega_using [this, h1, hj, hn', hle]
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg_of_le hlo)
  obtain rfl : j = lo + a := by omega_using [ha]
  have ha' : a < 2 * M / n + 2 := by
    have : (a - 1) * n ≤ 2 * M := by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · simp
      · have e : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega_using [h0]
        have : (((a - 1) * n : Nat) : Int) ≤ 2 * M := by
          rw [Int.natCast_mul, e, Int.sub_mul, Int.one_mul]
          rw [Int.add_mul, Int.one_mul] at h2
          rw [Int.add_mul] at hj
          omega_using [h2, hj, hle]
        exact_mod_cast this
    have := (Nat.le_div_iff_mul_le hn).2 this
    omega_using [this]
  have := List.all_eq_true.1 h a (List.mem_range.2 ha')
  rw [show (lo + (a : Int)) * n - V + M = Int.ofNat (2 * u) by
    rw [← hj, Int.ofNat_eq_natCast]; push_cast; omega_using []] at this
  dsimp only at this
  rw [show 2 * u / 2 = u by omega_using [], hu.and_eq] at this
  simp at this

/-! ## The checks -/

/-- Round `i`'s combs `x - 1` down to `0`, for the bits `h` of `B` from `q` up: from the mask `M`
of the free signs so far and the sum `V` of the fixed ones, neither the accumulator nor it less the
digit is a multiple of `n`, but for the first comb of all, whose entry is loaded, and the last. -/
def downRow (n J t s q h i : Nat) : Nat → Nat → Int → Option (Nat × Int)
  | 0, M, V => some (M, V)
  | x + 1, M, V =>
    match dmask M ((teeth t s x i).filter (· < q)) with
    | none => none
    | some M' =>
      let v := topS q h (teeth t s x i)
      if (i == s - 1 && x == J - 1) || (i == 0 && x == 0) || (noHitV n M V && noHitV n M' (V - v)) then
        downRow n J t s q h i x M' (V + v)
      else none

/-- The rounds `i - 1` down to `0` (`downRow`). -/
def downRows (n J t s q h : Nat) : Nat → Nat → Int → Bool
  | 0, _, _ => true
  | i + 1, M, V =>
    match downRow n J t s q h i J M V with
    | none => false
    | some (M', V') => downRows n J t s q h i M' V'

/-- `z` is a sum of free signs over the bits of `M` and `V`. -/
def FreeSum (M : Nat) (V z : Int) : Prop := ∃ u, Sub u M ∧ z = 2 * (u : Int) - M + V

theorem downRow_ok {n J t s q h i B : Nat} (hn : 0 < n) (hB : B / 2 ^ q = h) {b : Int} :
    ∀ x, x ≤ J → ∀ {M M' : Nat} {V V' : Int}, FreeSum M V (2 ^ i * (b + hPartT B t s J i x)) →
      downRow n J t s q h i x M V = some (M', V') →
      FreeSum M' V' (2 ^ i * (b + hPartT B t s J i 0)) ∧
      ∀ j, 1 ≤ j → j ≤ x → ¬ (i = s - 1 ∧ j = J) → ¬ (i = 0 ∧ j = 1) →
        ¬ (n : Int) ∣ b + hPartT B t s J i j ∧ ¬ (n : Int) ∣ b + hPartT B t s J i j - hDig B t s (j - 1) i
  | 0, _, M, M', V, V', hF, h => by
    simp only [downRow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hF, fun j h1 h2 => by omega_using [h1, h2]⟩
  | x + 1, hx, M, M', V, V', hF, h => by
    subst hB
    have hT := lsum_teeth B t s x i
    have hstep := hPartT_step (B := B) (t := t) (s := s) (i := i) (j := x + 1) (by omega_using []) hx
    rw [Nat.add_sub_cancel] at hstep
    rw [downRow] at h
    dsimp only at h
    generalize teeth t s x i = T at h hT
    rw [lsum_split B q] at hT
    split at h
    · cases h
    rename_i M₁ hM₁
    split at h
    rotate_left
    · cases h
    rename_i hc
    obtain ⟨u, hu, e⟩ := hF
    obtain ⟨u₁, hu₁, e₁⟩ := lsum_rep (T.filter (· < q)) (fun p _ => hEps_pm B p) hM₁ hu rfl
    obtain ⟨hF', hall⟩ := downRow_ok hn rfl x (Nat.le_of_succ_le hx) (M := M₁) ⟨u₁, hu₁, by
      rw [hstep, show ∀ a b c : Int, a + (b + c) = a + c + b from fun a b c => by omega_using [], Int.mul_add, e, ← hT]
      omega_using [e₁]⟩ h
    refine ⟨hF', fun j h1 h2 hf hl => ?_⟩
    rcases Nat.lt_or_ge j (x + 1) with hj | hj
    · exact hall j h1 (Nat.le_of_lt_succ hj) hf hl
    · obtain rfl : j = x + 1 := by omega_using [h2, hj]
      have hc' : noHitV n M V = true ∧ noHitV n M₁ (V - topS q (B / 2 ^ q) T) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with (hc | hc) | hc
        · exact absurd ⟨hc.1, by omega_using [hc.2, hx]⟩ hf
        · exact absurd ⟨hc.1, by omega_using [hc.2]⟩ hl
        · exact hc
      obtain ⟨c1, c2⟩ := hc'
      refine ⟨not_dvd_of_two_pow i ?_, not_dvd_of_two_pow i ?_⟩
      · rw [e]; exact noHitV_ok hn c1 hu
      · obtain ⟨u', hu', e'⟩ := lsum_rep (T.filter (· < q)) (σ := fun p => -1 * hEps B p)
          (fun p _ => by rcases hEps_pm B p with h | h <;> rw [h] <;> simp) hM₁ hu rfl
        rw [lsum_mul] at e'
        have := noHitV_ok hn c2 hu'
        rw [Nat.add_sub_cancel, Int.mul_sub, e, ← hT]
        rwa [← e', show ∀ a b c d : Int, a + -1 * b + (c - d) = a + c - (b + d) from
          fun a b c d => by omega_using []] at this

theorem downRows_ok {n J t s q h B : Nat} (hn : 0 < n) (hB : B / 2 ^ q = h) :
    ∀ r, r ≤ s → ∀ {M : Nat} {V : Int}, FreeSum M V (2 ^ r * hHi B t s J r) →
      downRows n J t s q h r M V = true →
      ∀ i < r, ∀ j, 1 ≤ j → j ≤ J → ¬ (i = s - 1 ∧ j = J) → ¬ (i = 0 ∧ j = 1) →
        ¬ (n : Int) ∣ 2 * hHi B t s J (i + 1) + hPartT B t s J i j ∧
        ¬ (n : Int) ∣ 2 * hHi B t s J (i + 1) + hPartT B t s J i j - hDig B t s (j - 1) i
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, hr, M, V, hF, h, i, hi => by
    rw [downRows] at h
    split at h
    · cases h
    rename_i M' V' hrow
    obtain ⟨hF', hall⟩ := downRow_ok hn hB (b := 2 * hHi B t s J (r + 1)) J (Nat.le_refl _) (by
      rwa [hPartT_top, Int.add_zero, ← Int.mul_assoc, ← Int.pow_succ]) hrow
    rcases Nat.lt_or_ge i r with hi' | hi'
    · refine downRows_ok hn hB r (Nat.le_of_succ_le hr) ?_ h i hi'
      rwa [hPartT_zero, Int.add_comm, ← hHi_step (Nat.lt_of_succ_le hr)] at hF'
    · obtain rfl : i = r := by omega_using [hi, hi']
      exact hall

/-- `c₀` of a comb of `N` bits, moved by `r n`. -/
def topC0 (n N r : Nat) : Nat := (2 ^ N - 1 - n) / 2 + r * n

/-- The comb of `J` combs of `t` teeth in `s` rounds, from the top down: every addition but the
first, a load, and the last checked by `downRows` for each value that the bits from `q` up of
`k + c₀` take for `k < n`, and the last by `lastOk` and `last0Ok`. -/
def topDownOk (n J t s r q : Nat) : Bool :=
  let c0 := topC0 n (J * t * s) r
  let h0 := c0 / 2 ^ q
  (List.range ((c0 + n - 1) / 2 ^ q - h0 + 1)).all (fun d => downRows n J t s q (h0 + d) s 0 0) &&
  lastOk n t s c0 0 && last0Ok n t s

/-! ## Every addition -/

/-- The whole sum, for `B = k + c₀` with its `r n`: `2 (k + r n) - n`. -/
theorem hHi_topC0 {n J t s r k : Nat} (hodd : n % 2 = 1) (h1 : 1 ≤ J * t * s)
    (hN : topC0 n (J * t * s) r + n ≤ 2 ^ (J * t * s)) (hn : n ≤ 2 ^ (J * t * s)) (hk : k < n) :
    hHi (k + topC0 n (J * t * s) r) t s J 0 = 2 * ((k + r * n : Nat) : Int) - n := by
  have hpow : 2 ^ (J * t * s) = 2 * 2 ^ (J * t * s - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega_using [h1]
  rw [hHi_zero, Nat.mod_eq_of_lt (by omega_using [hN, hk])]
  unfold topC0 at hN ⊢
  have e0 : 2 * (k + ((2 ^ (J * t * s) - 1 - n) / 2 + r * n)) + 1 + n =
      2 * (k + r * n) + 2 ^ (J * t * s) := by omega_using [hodd, hpow, hn]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1 ⊢
  omega_using [e1]

/-- The last addition, of comb `0`'s digit in round `0`. -/
theorem topLast_not_dvd {n J t s r : Nat} (hodd : n % 2 = 1) (hJ : 1 ≤ J) (ht : 1 ≤ t)
    (hs : 1 ≤ s) (h : lastOk n t s (topC0 n (J * t * s) r) 0 = true) (h0 : last0Ok n t s = true)
    {k : Nat} (hk : k < n)
    (hN : topC0 n (J * t * s) r + n ≤ 2 ^ (J * t * s)) (hnN : n ≤ 2 ^ (J * t * s)) :
    ¬ (n : Int) ∣ hAcc1 ((List.range J).reverse) (k + topC0 n (J * t * s) r) t s J 0 (J - 1) ∧
      ¬ (n : Int) ∣ hAcc1 ((List.range J).reverse) (k + topC0 n (J * t * s) r) t s J 0 (J - 1) -
        hDig (k + topC0 n (J * t * s) r) t s 0 0 := by
  have h1 : 1 ≤ J * t * s := Nat.mul_pos (Nat.mul_pos hJ ht) hs
  have hc : ((List.range J).reverse).getD (J - 1) 0 = 0 := by
    rw [getD_range_reverse (by omega_using [hJ])]; omega_using []
  have hall : hAcc1 ((List.range J).reverse) (k + topC0 n (J * t * s) r) t s J 0 (J - 1) +
      hDig (k + topC0 n (J * t * s) r) t s 0 0 = 2 * ((k + r * n : Nat) : Int) - n := by
    have e := hAcc1_succ ((List.range J).reverse) (k + topC0 n (J * t * s) r) t s J 0 (J - 1)
    rw [hc, show J - 1 + 1 = J by omega_using [hJ], hAcc1_top (List.reverse_perm _) hs,
      hHi_topC0 hodd h1 hN hnN hk] at e
    exact e.symm
  generalize topC0 n (J * t * s) r = c0 at h hall ⊢
  generalize hB : k + c0 = B at hall ⊢
  obtain ⟨m, hm, hmb⟩ := exists_bits (fun j => B.testBit ((0 * t + j) * s)) t
  have hd : hDig B t s 0 0 = pdig t s 0 m := by
    rw [hDig, pdig]
    refine isum_congr fun j hj => ?_
    rw [Nat.add_zero, hEps, hmb j hj]
  have h0' := List.all_eq_true.1 h0 m (List.mem_range.2 hm)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h0'
  have hm' := List.all_eq_true.1 h m (List.mem_range.2 hm)
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hm'
  obtain ⟨b1, b2⟩ := hm'
  have hteeth : (List.range t).all (fun j => (k + c0).testBit ((0 * t + j) * s) == m.testBit j) = true :=
    List.all_eq_true.2 fun j hj => by rw [hB, hmb j (List.mem_range.1 hj)]; simp
  generalize pdig t s 0 m = d at hd b1 b2 h0'
  rw [hd] at hall ⊢
  have hbad : 1 ≤ k → ∀ k' : Nat, k' = k → (decide (1 ≤ k') &&
      (List.range t).all fun j => (k' + c0).testBit ((0 * t + j) * s) == m.testBit j) = true := by
    rintro hk1 k' rfl; rw [hteeth]; simp [hk1]
  push_cast at hall
  refine ⟨fun hdv => ?_, fun hdv => ?_⟩
  · have h1 : (n : Int) ∣ 2 * (k : Int) - d := by
      obtain ⟨q, hq⟩ := hdv
      exact ⟨q + 1 - 2 * r, by grind⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · refine h0'.1 (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 ?_))
      simpa using h1
    have := hbad hk1 _ (k_of_two hodd hk h1)
    rw [b2] at this; exact absurd this (by simp)
  · have h1 : (n : Int) ∣ 2 ^ 1 * ((k : Int) - d) := by
      obtain ⟨q, hq⟩ := hdv
      exact ⟨q + 1 - 2 * r, by grind⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · refine h0'.2 (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 ?_))
      simpa [Int.mul_neg] using h1
    have := hbad hk1 _ (int_emod_of_dvd hk (dvd_of_dvd_two_pow hodd 1 h1))
    rw [b1] at this; exact absurd this (by simp)

/-- `SafeDown` for `k < n`, from `topDownOk`. -/
theorem safeDown_of_topDownOk {C : Curve} {w J st r q : Nat} (hn : 0 < C.n) (hodd : C.n % 2 = 1)
    (hJ : 1 ≤ J) (hw : 1 ≤ w) (hst : 1 ≤ st) (hok : topDownOk C.n J w st r q = true)
    (hN : topC0 C.n (J * w * st) r + C.n ≤ 2 ^ (J * w * st)) (hnN : C.n ≤ 2 ^ (J * w * st))
    {k : Nat} (hk : k < C.n) : SafeDown C (k + topC0 C.n (J * w * st) r) w J st := by
  intro i hi j j1 j2 hf
  unfold topDownOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hall, hlast⟩, hlast0⟩ := hok
  by_cases hl : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hl
    have e : 2 * hHi (k + topC0 C.n (J * w * st) r) w st J (0 + 1) + hPartT (k + topC0 C.n (J * w * st) r) w st J 0 1 =
        hAcc1 ((List.range J).reverse) (k + topC0 C.n (J * w * st) r) w st J 0 (J - 1) := by
      rw [hAcc1, hPreS_rev _ _ _ _ _ _ (Nat.sub_le _ _), show J - (J - 1) = 1 by omega_using [hJ]]
    rw [e]
    exact topLast_not_dvd hodd hJ hw hst hlast hlast0 hk hN hnN
  · generalize topC0 C.n (J * w * st) r = c0 at hall ⊢
    have g1 : c0 / 2 ^ q ≤ (k + c0) / 2 ^ q := Nat.div_le_div_right (by omega_using [])
    have g2 : (k + c0) / 2 ^ q ≤ (c0 + C.n - 1) / 2 ^ q := Nat.div_le_div_right (by omega_using [hk])
    have h := List.all_eq_true.1 hall ((k + c0) / 2 ^ q - c0 / 2 ^ q) (List.mem_range.2 (by omega_using [g1, g2]))
    refine downRows_ok hn (B := k + c0) (by omega_using [g1]) st (Nat.le_refl _)
      ⟨0, fun i hi => by simp at hi, ?_⟩ h i hi j j1 j2 ?_ hl
    · rw [hHi_top]; simp
    · rintro ⟨h₁, h₂⟩
      rcases hf with h | h <;> omega_using [h, h₁, h₂, hst]

end VG.Proof.Weierstrass
