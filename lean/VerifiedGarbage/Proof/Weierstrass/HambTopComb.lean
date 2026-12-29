module

public import VerifiedGarbage.Proof.Weierstrass.HambTop
public import VerifiedGarbage.Proof.Weierstrass.HambTopBits
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Hamburg's comb of any number of rounds, with a top comb of its own width

`HambTop.lean`'s comb of `nf` full combs of `w` teeth and a top comb of `t`, for any number `s`
of rounds and any number `N = s (nf w + t)` of bits that holds the scalar's: `hHiT` is the sum of
the signs of all `N` bits (`hHiT_zero`), and `topCombOk`, which the kernel evaluates for the comb's
shape, checks each addition as `HambTopBits.lean` does, for the bits of `k + c₀`, `k < n`
(`hsafeT_of_topCombOk`). `hambTopChecks` checks the tables: the full combs' by `hambChecks`, and the
top comb's row from its own powers, which go on from the full combs' (`hambTop_of_check`).
-/

-- separate module: `HambTop.lean`'s users have two rounds and none of these checks.

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-! ## All the rounds -/

theorem hHiT_split (B B' w t st nf q r : Nat) :
    hHiT B B' w t st nf q r = hHi B w st nf r + 2 ^ q * hHi B' t st 1 r := by
  unfold hHiT hHi
  generalize st - r = k
  induction k with
  | zero => simp [isum]
  | succ k ih =>
    have : hRound B' t st 1 (r + k) = hDig B' t st 0 (r + k) := by simp [hRound, isum]
    rw [isum, isum, isum, ih, this, hTopD]
    grind

/-- All rounds: `2 (B mod 2^N) + 1 - 2^N` for `N = q + t s`, the bits the comb reads. -/
theorem hHiT_zero {B w t st nf q : Nat} (hq : q = nf * w * st) :
    hHiT B (B / 2 ^ q) w t st nf q 0 =
      2 * ((B % 2 ^ (q + t * st) : Nat) : Int) + 1 - 2 ^ (q + t * st) := by
  rw [hHiT_split, hHi_zero, hHi_zero, ← hq, Nat.one_mul, Nat.pow_add, Nat.mod_mul, Int.pow_add]
  push_cast
  grind

/-! ## The checks -/

/-- One digit, of the positions `T`, from the mask `M` of the free signs so far and the sum `V` of the
fixed ones: its own, and, for `chk`, that neither the sum nor it less the digit is a multiple of `n`. -/
def digStep (n q h : Nat) (chk : Bool) (T : List Nat) (M : Nat) (V : Int) : Option (Nat × Int) :=
  match dmask M (T.filter (· < q)) with
  | none => none
  | some M' =>
    let v := topS q h T
    if !chk || (noHitV n M V && noHitV n M' (V - v)) then some (M', V + v) else none

/-- Round `i`'s full combs `x - 1` down to `0`: all but the last addition checked. -/
def fullRow (n w s q h i : Nat) : Nat → Nat → Int → Option (Nat × Int)
  | 0, M, V => some (M, V)
  | x + 1, M, V =>
    match digStep n q h (!(i == 0 && x == 0)) (teeth w s x i) M V with
    | none => none
    | some (M', V') => fullRow n w s q h i x M' V'

/-- The top comb's positions in round `i`, from the bit `b` on. -/
def topTeethAt (t s b i : Nat) : List Nat := (teeth t s 0 i).map (· + b)

/-- The rounds `i - 1` down to `0`: the top comb's digit, checked but in the first round, where its
entry is loaded, then the full combs'. -/
def roundsT (n nf w t s q h : Nat) : Nat → Nat → Int → Bool
  | 0, _, _ => true
  | i + 1, M, V =>
    match digStep n q h (!(i + 1 == s)) (topTeethAt t s (nf * w * s) i) M V with
    | none => false
    | some (M', V') =>
      match fullRow n w s q h i nf M' V' with
      | none => false
      | some (M'', V'') => roundsT n nf w t s q h i M'' V''

/-- The comb of `nf` combs of `w` teeth and one of `t`, in `s` rounds, on `k + c₀` with
`c₀ = topC0 n N r`: every addition but the first, a load, for each value that the bits from `q` up take
for `k < n`, and the last by `lastOk` and `last0Ok`. -/
def topCombOk (n nf w t s r q : Nat) : Bool :=
  let c0 := topC0 n (nf * w * s + t * s) r
  let h0 := c0 / 2 ^ q
  (List.range ((c0 + n - 1) / 2 ^ q - h0 + 1)).all (fun d => roundsT n nf w t s q (h0 + d) s 0 0) &&
  lastOk n w s c0 0 && last0Ok n w s

/-! ## Soundness -/

theorem digStep_ok {n q h B i : Nat} {chk : Bool} {T : List Nat} {a d : Int} (hn : 0 < n)
    (hB : B / 2 ^ q = h) (hT : lsum (hEps B) T = 2 ^ i * d) {M M' : Nat} {V V' : Int}
    (hF : FreeSum M V (2 ^ i * a)) (h : digStep n q h chk T M V = some (M', V')) :
    FreeSum M' V' (2 ^ i * (a + d)) ∧
      (chk = true → ¬ (n : Int) ∣ a ∧ ¬ (n : Int) ∣ a - d) := by
  subst hB
  rw [lsum_split B q] at hT
  unfold digStep at h
  split at h
  · cases h
  rename_i M₁ hM₁
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨u, hu, e⟩ := hF
  obtain ⟨u₁, hu₁, e₁⟩ := lsum_rep (T.filter (· < q)) (fun p _ => hEps_pm B p) hM₁ hu rfl
  refine ⟨⟨u₁, hu₁, ?_⟩, fun hk => ?_⟩
  · rw [Int.mul_add, e, ← hT]; omega_using [e₁]
  · rw [hk] at hc
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
    obtain ⟨c1, c2⟩ := hc
    refine ⟨not_dvd_of_two_pow i ?_, not_dvd_of_two_pow i ?_⟩
    · rw [e]; exact noHitV_ok hn c1 hu
    · obtain ⟨u', hu', e'⟩ := lsum_rep (T.filter (· < q)) (σ := fun p => -1 * hEps B p)
        (fun p _ => by rcases hEps_pm B p with h | h <;> rw [h] <;> simp) hM₁ hu rfl
      rw [lsum_mul] at e'
      have := noHitV_ok hn c2 hu'
      rw [Int.mul_sub, e, ← hT]
      rwa [← e', show ∀ a b c d : Int, a + -1 * b + (c - d) = a + c - (b + d) from
        fun a b c d => by omega_using []] at this

theorem fullRow_ok {n w s q h i B nf : Nat} (hn : 0 < n) (hB : B / 2 ^ q = h) {b : Int} :
    ∀ x, x ≤ nf → ∀ {M M' : Nat} {V V' : Int}, FreeSum M V (2 ^ i * (b + hPartT B w s nf i x)) →
      fullRow n w s q h i x M V = some (M', V') →
      FreeSum M' V' (2 ^ i * (b + hPartT B w s nf i 0)) ∧
      ∀ j, 1 ≤ j → j ≤ x → ¬ (i = 0 ∧ j = 1) →
        ¬ (n : Int) ∣ b + hPartT B w s nf i j ∧ ¬ (n : Int) ∣ b + hPartT B w s nf i j - hDig B w s (j - 1) i
  | 0, _, M, M', V, V', hF, h => by
    simp only [fullRow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hF, fun j h1 h2 => by omega_using [h1, h2]⟩
  | x + 1, hx, M, M', V, V', hF, h => by
    have hstep := hPartT_step (B := B) (t := w) (s := s) (i := i) (j := x + 1) (by omega_using []) hx
    rw [Nat.add_sub_cancel] at hstep
    rw [fullRow] at h
    split at h
    · cases h
    rename_i M₁ V₁ h₁
    obtain ⟨hF₁, hc⟩ := digStep_ok hn hB (lsum_teeth B w s x i) hF h₁
    obtain ⟨hF', hall⟩ := fullRow_ok hn hB x (Nat.le_of_succ_le hx) (M := M₁) (V := V₁) (by
      rwa [hstep, show ∀ a b c : Int, a + (b + c) = a + c + b from fun a b c => by omega_using []]) h
    refine ⟨hF', fun j h1 h2 hl => ?_⟩
    rcases Nat.lt_or_ge j (x + 1) with hj | hj
    · exact hall j h1 (Nat.le_of_lt_succ hj) hl
    · obtain rfl : j = x + 1 := by omega_using [h2, hj]
      rw [Nat.add_sub_cancel]
      refine hc ?_
      by_cases h0 : i = 0 <;> by_cases h3 : x = 0 <;> simp_all

theorem lsum_topTeethAt (B t s b i : Nat) :
    lsum (hEps B) (topTeethAt t s b i) = 2 ^ i * hTopD (B / 2 ^ b) t s b i := by
  have e : ∀ L : List Nat, lsum (hEps B) (L.map (· + b)) = lsum (hEps (B / 2 ^ b)) L * 2 ^ b := by
    intro L
    induction L with
    | nil => simp [lsum]
    | cons p L ih =>
      rw [List.map_cons, lsum, lsum, ih, Int.add_mul, Int.pow_add]
      simp only [hEps, Nat.testBit_div_two_pow]
      grind
  rw [topTeethAt, e, lsum_teeth, hTopD, Int.mul_assoc]

theorem roundsT_ok {n nf w t s q h B : Nat} (hn : 0 < n) (hB : B / 2 ^ q = h) {b : Nat} (hb : b = nf * w * s) :
    ∀ r, r ≤ s → ∀ {M : Nat} {V : Int}, FreeSum M V (2 ^ r * hHiT B (B / 2 ^ b) w t s nf b r) →
      roundsT n nf w t s q h r M V = true →
      ∀ i < r, (i + 1 < s → ¬ (n : Int) ∣ 2 * hHiT B (B / 2 ^ b) w t s nf b (i + 1) ∧
          ¬ (n : Int) ∣ 2 * hHiT B (B / 2 ^ b) w t s nf b (i + 1) - hTopD (B / 2 ^ b) t s b i) ∧
        ∀ j, 1 ≤ j → j ≤ nf → ¬ (i = 0 ∧ j = 1) →
        ¬ (n : Int) ∣ 2 * hHiT B (B / 2 ^ b) w t s nf b (i + 1) + hTopD (B / 2 ^ b) t s b i + hPartT B w s nf i j ∧
        ¬ (n : Int) ∣ 2 * hHiT B (B / 2 ^ b) w t s nf b (i + 1) + hTopD (B / 2 ^ b) t s b i + hPartT B w s nf i j -
          hDig B w s (j - 1) i
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, hr, M, V, hF, h, i, hi => by
    rw [roundsT, ← hb] at h
    split at h
    · cases h
    rename_i M₁ V₁ h₁
    split at h
    · cases h
    rename_i M₂ V₂ h₂
    obtain ⟨hF₁, hc₁⟩ := digStep_ok (i := r) hn hB (lsum_topTeethAt B t s b r)
      (a := 2 * hHiT B (B / 2 ^ b) w t s nf b (r + 1)) (by rwa [← Int.mul_assoc, ← Int.pow_succ]) h₁
    obtain ⟨hF₂, hc₂⟩ := fullRow_ok hn hB nf (Nat.le_refl _) (by rwa [hPartT_top, Int.add_zero]) h₂
    rcases Nat.lt_or_ge i r with hi' | hi'
    · refine roundsT_ok hn hB hb r (Nat.le_of_succ_le hr) ?_ h i hi'
      rwa [hPartT_zero, show ∀ a b c : Int, a + b + c = c + b + a from fun a b c => by omega_using [],
        ← hHiT_step (Nat.lt_of_succ_le hr)] at hF₂
    · obtain rfl : i = r := by omega_using [hi, hi']
      refine ⟨fun h' => hc₁ ?_, hc₂⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      omega_using [h']

/-- The last addition, of the digit `hDig B t s 0 0` that completes `2 (k + r n) - n`. -/
theorem last_not_dvd {n t s r c0 : Nat} (hodd : n % 2 = 1) (h : lastOk n t s c0 0 = true)
    (h0 : last0Ok n t s = true) {k : Nat} (hk : k < n) {A : Int}
    (hall : A + hDig (k + c0) t s 0 0 = 2 * ((k + r * n : Nat) : Int) - n) :
    ¬ (n : Int) ∣ A ∧ ¬ (n : Int) ∣ A - hDig (k + c0) t s 0 0 := by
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

/-- The whole sum, for `B = k + c₀` with its `r n`: `2 (k + r n) - n`. -/
theorem hHiT_topC0 {n nf w t s r k b : Nat} (hodd : n % 2 = 1) (h1 : 1 ≤ b + t * s) (hb : b = nf * w * s)
    (hN : topC0 n (b + t * s) r + n ≤ 2 ^ (b + t * s)) (hn : n ≤ 2 ^ (b + t * s)) (hk : k < n) :
    hHiT (k + topC0 n (b + t * s) r) ((k + topC0 n (b + t * s) r) / 2 ^ b) w t s nf b 0 =
      2 * ((k + r * n : Nat) : Int) - n := by
  rw [hHiT_zero hb]
  have hpow : 2 ^ (b + t * s) = 2 * 2 ^ (b + t * s - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega_using [h1]
  rw [Nat.mod_eq_of_lt (by omega_using [hN, hk])]
  unfold topC0 at hN ⊢
  have e0 : 2 * (k + ((2 ^ (b + t * s) - 1 - n) / 2 + r * n)) + 1 + n =
      2 * (k + r * n) + 2 ^ (b + t * s) := by omega_using [hodd, hpow, hn]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1 ⊢
  omega_using [e1]

/-- `HSafeT` for every `k < n`, from `topCombOk`. -/
theorem hsafeT_of_topCombOk {C : Curve} {nf w t s r q b : Nat} (hn : 0 < C.n) (hodd : C.n % 2 = 1)
    (hnf : 1 ≤ nf) (ht : 1 ≤ t) (hs : 1 ≤ s) (hb : b = nf * w * s)
    (hok : topCombOk C.n nf w t s r q = true)
    (hN : topC0 C.n (b + t * s) r + C.n ≤ 2 ^ (b + t * s)) (hnN : C.n ≤ 2 ^ (b + t * s))
    {k : Nat} (hk : k < C.n) (g : Prop) :
    HSafeT C (k + topC0 C.n (b + t * s) r) ((k + topC0 C.n (b + t * s) r) / 2 ^ b) w t s nf b g := by
  intro _
  have h1 : 1 ≤ b + t * s := by have := Nat.mul_pos ht hs; omega_using [this]
  have hsum := hHiT_topC0 hodd h1 hb hN hnN hk
  unfold topCombOk at hok
  simp only [Bool.and_eq_true, ← hb] at hok
  obtain ⟨⟨hall, hlast⟩, hlast0⟩ := hok
  generalize topC0 C.n (b + t * s) r = c0 at hall hlast hsum ⊢
  have g1 : c0 / 2 ^ q ≤ (k + c0) / 2 ^ q := Nat.div_le_div_right (by omega_using [])
  have g2 : (k + c0) / 2 ^ q ≤ (c0 + C.n - 1) / 2 ^ q := Nat.div_le_div_right (by omega_using [hk])
  have h := List.all_eq_true.1 hall ((k + c0) / 2 ^ q - c0 / 2 ^ q) (List.mem_range.2 (by omega_using [g1, g2]))
  have H := roundsT_ok hn (B := k + c0) (by omega_using [g1]) hb s (Nat.le_refl _)
    ⟨0, fun i hi => by simp at hi, by rw [hHiT_top]; simp⟩ h
  refine ⟨fun i hi => (H i (by omega_using [hi])).1 hi, fun i hi j j1 j2 => ?_⟩
  by_cases hl : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hl
    refine last_not_dvd (r := r) hodd hlast hlast0 hk ?_
    rw [← hsum, hHiT_step hi, ← hPartT_zero]
    have hstep := hPartT_step (B := k + c0) (t := w) (s := s) (i := 0) (Nat.le_refl 1) hnf
    rw [Nat.sub_self] at hstep
    rw [hstep]
    omega_using []
  · exact (H i hi).2 j j1 j2 hl

/-- `[2 (k + r n) - n]P = [k]G`. -/
theorem zmul_topC0 {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) {nf w t s r k b : Nat}
    (hodd : C.n % 2 = 1) (h1 : 1 ≤ b + t * s) (hb : b = nf * w * s)
    (hN : topC0 C.n (b + t * s) r + C.n ≤ 2 ^ (b + t * s)) (hnN : C.n ≤ 2 ^ (b + t * s)) (hk : k < C.n) :
    zmul (hHiT (k + topC0 C.n (b + t * s) r) ((k + topC0 C.n (b + t * s) r) / 2 ^ b) w t s nf b 0) P =
      mul k (G C) := by
  rw [hHiT_zero hb, topC0, Nat.add_comm (_ / 2) (r * C.n), ← Nat.add_assoc]
  refine hamb_final_mod hC hP h2 hn ?_ hnN h1 hodd (Nat.add_mul_mod_self_right ..)
  unfold topC0 at hN
  omega_using [hN, hk]

/-! ## The tables' checks -/

/-- `hambChecks` of the full combs' rows `tbl`, and the top comb's row `rowT` from its own powers
`pwT`, `t s` of them from twice the full combs' last on, and its partial sums `zT`. -/
def hambTopChecks (C : Curve) (nf w t s nb : Nat) (gh : Nat × Nat) (pw zs tbl : List (List (Nat × Nat)))
    (pwT zT rowT : List (Nat × Nat)) : Bool :=
  let lt := fun (q : Nat × Nat) => decide (q.1 < C.p) && decide (q.2 < C.p)
  let last := hPw pw (w * s) (nf * (w * s) - 1)
  hambChecks C nf w s nb gh pw zs tbl &&
  decide (2 ≤ t) && pwT.length == t * s && pwT.all lt &&
  tangentOk C.p C.a last.1 last.2 (pwT.getD 0 (0, 0)).1 (pwT.getD 0 (0, 0)).2 &&
  (List.range (t * s - 1)).all (fun q => tangentOk C.p C.a (pwT.getD q (0, 0)).1 (pwT.getD q (0, 0)).2
    (pwT.getD (q + 1) (0, 0)).1 (pwT.getD (q + 1) (0, 0)).2) &&
  hambRowChecks C t s (t * s) [pwT] 0 rowT zT

theorem hambTop_of_check {C : Curve} (hC : Law C) {nf w t s nb : Nat} {gh : Nat × Nat}
    {pw zs tbl : List (List (Nat × Nat))} {pwT zT rowT : List (Nat × Nat)}
    (h : hambTopChecks C nf w t s nb gh pw zs tbl pwT zT rowT = true) :
    HambOk C (ptN C gh) nf w s tbl ∧ HRows C (zmul (2 ^ (nf * w * s)) (ptN C gh)) 1 t s [rowT] := by
  simp only [hambTopChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, ht⟩, hlT⟩, hltT⟩, htan0⟩, htanT⟩, hrow⟩ := h
  have hok := hambOk_of_check hC hm
  refine ⟨hok, ?_⟩
  simp only [hambChecks, combLookup_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at hm
  obtain ⟨-, -, hon, -, -, hw, hs, hnf, hp0, -, hplt, htan, -⟩ := hm
  have hpow : ∀ q < nf * (w * s), zmul ((2 : Int) ^ q) (ptN C gh) = ptN C (hPw pw (w * s) q) := by
    intro q
    induction q with
    | zero => intro _; rw [Int.pow_zero, zmul_one, hp0]
    | succ q ih =>
      intro hq
      have := ih (by omega_using [hq])
      rw [Int.pow_succ, Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, this]
      exact hC.tangent (hplt _ hq).1 (htan q (by omega_using [hq]))
  have hts : 1 ≤ t * s := Nat.mul_pos (by omega_using [ht]) hs
  have hN : 1 ≤ nf * (w * s) := Nat.mul_pos hnf (Nat.mul_pos (by omega_using [hw]) hs)
  have hltT' : ∀ q < t * s, (pwT.getD q (0, 0)).1 < C.p ∧ (pwT.getD q (0, 0)).2 < C.p :=
    fun q hq => hltT _ (getD_mem' (by rw [hlT]; exact hq))
  have hPwT : ∀ q < t * s, hPw [pwT] (t * s) q = pwT.getD q (0, 0) := fun q hq => by
    rw [hPw, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]; rfl
  have hpowT : ∀ q < t * s, zmul ((2 : Int) ^ (nf * (w * s) + q)) (ptN C gh) = ptN C (pwT.getD q (0, 0)) := by
    intro q
    induction q with
    | zero =>
      intro hq
      rw [Nat.add_zero, show nf * (w * s) = nf * (w * s) - 1 + 1 by omega_using [hN], Int.pow_succ,
        Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, hpow _ (by omega_using [hN])]
      exact hC.tangent (hltT' _ hq).1 htan0
    | succ q ih =>
      intro hq
      have := ih (by omega_using [hq])
      rw [← Nat.add_assoc, Int.pow_succ, Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, this]
      exact hC.tangent (hltT' _ hq).1 (htanT q (by omega_using [hq]))
  have hR := hamb_row_of_check hC (P := zmul (2 ^ (nf * w * s)) (ptN C gh)) (hC.onCurve_zmul hon _) ht hs
    (fun q hq => by
      rw [hC.zmul_mul hon, ← Int.pow_add, hPwT q hq, ← hpowT q hq, Nat.mul_assoc, Nat.add_comm])
    (fun q hq => by rw [hPwT q hq]; exact hltT' q hq) hrow
  refine ⟨rfl, fun c hc => ?_, fun c hc m hm => ?_⟩
  · obtain rfl : c = 0 := by omega_using [hc]
    exact hR.1
  · obtain rfl : c = 0 := by omega_using [hc]
    have := hR.2.2 m hm
    rw [hValQ] at this
    rw [hVal, Nat.zero_mul, Nat.zero_mul]
    exact this

end VG.Proof.Weierstrass
