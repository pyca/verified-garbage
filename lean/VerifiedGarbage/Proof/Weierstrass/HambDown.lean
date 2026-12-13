module

public import VerifiedGarbage.Proof.Weierstrass.HambOne
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Hamburg's comb in one accumulator, its combs from the top down

`oneOk` (`HambOne.lean`) of the order from comb `J - 1` down to `0` gives
`SafeDown`, every incomplete addition of the comb exact, for `1 ≤ k < n`; for
`k = 0`, the last addition, of comb `0`'s digit `d` in round `0` to `-n - d`,
is exact where neither `d` nor `2 d` is a multiple of `n` (`last0Ok`). The
32-bit Arm combs add their combs in this order.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-- Which additions of the comb of `st` rounds of `J` combs of `w` teeth on
`B`, from the top down, are exact: every one but the first entry's load. -/
def SafeDown (C : Curve) (B w J st : Nat) : Prop :=
  ∀ i < st, ∀ j, 1 ≤ j → j ≤ J → (j < J ∨ i + 1 < st) →
    ¬ (C.n : Int) ∣ (2 * hHi B w st J (i + 1) + hPartT B w st J i j) ∧
    ¬ (C.n : Int) ∣ (2 * hHi B w st J (i + 1) + hPartT B w st J i j - hDig B w st (j - 1) i)

/-- For every teeth `m` of comb `0` in round `0`, neither its digit nor twice it is a multiple of `n`. -/
def last0Ok (n t s : Nat) : Bool :=
  (List.range (2 ^ t)).all fun m =>
    pdig t s 0 m % (n : Int) != 0 && 2 * pdig t s 0 m % (n : Int) != 0

theorem getD_range_reverse {nc x : Nat} (hx : x < nc) : ((List.range nc).reverse).getD x 0 = nc - 1 - x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hx), List.length_range,
    List.getElem?_range (by omega_using [hx]), Option.getD_some]

/-- `hPreS` of the combs from the top down: the top `x` combs. -/
theorem hPreS_rev (B t s nc i : Nat) : ∀ x, x ≤ nc →
    hPreS ((List.range nc).reverse) B t s i x = hPartT B t s nc i (nc - x)
  | 0, _ => by rw [Nat.sub_zero, hPartT_top]; rfl
  | x + 1, hx => by
    rw [hPreS_succ, hPreS_rev B t s nc i x (by omega_using [hx]), getD_range_reverse (by omega_using [hx]),
      show nc - (x + 1) = nc - x - 1 by omega_using [], hPartT_step (j := nc - x) (by omega_using [hx]) (by omega_using []),
      show nc - x - 1 = nc - 1 - x by omega_using []]
    omega_using []

/-- `k = 0`'s last addition: the whole sum is `-n`. -/
theorem last0_not_dvd {n nc t s c0 : Nat} (hodd : n % 2 = 1) (hnc : 1 ≤ nc) (hs : 1 ≤ s)
    (ht : 1 ≤ t) (h0 : last0Ok n t s = true)
    (hN : n ≤ 2 ^ (nc * t * s)) (hc0 : c0 = (2 ^ (nc * t * s) - 1 - n) / 2) :
    ¬ (n : Int) ∣ hAcc1 ((List.range nc).reverse) c0 t s nc 0 (nc - 1) ∧
      ¬ (n : Int) ∣ hAcc1 ((List.range nc).reverse) c0 t s nc 0 (nc - 1) - hDig c0 t s 0 0 := by
  have hp : ((List.range nc).reverse).Perm (List.range nc) := List.reverse_perm _
  have hc : ((List.range nc).reverse).getD (nc - 1) 0 = 0 := by
    rw [getD_range_reverse (by omega_using [hnc])]; omega_using []
  have hpow : 2 ^ (nc * t * s) = 2 * 2 ^ (nc * t * s - 1) := by
    rw [← Nat.pow_succ']; congr 1
    have : 1 ≤ nc * t * s := Nat.mul_pos (Nat.mul_pos hnc ht) hs
    omega_using [this]
  have hBlt : c0 < 2 ^ (nc * t * s) := by omega_using [hc0, hN, hodd, hpow]
  have hall : hAcc1 ((List.range nc).reverse) c0 t s nc 0 (nc - 1) + hDig c0 t s 0 0 = -(n : Int) := by
    have e := hAcc1_succ ((List.range nc).reverse) c0 t s nc 0 (nc - 1)
    rw [hc, show nc - 1 + 1 = nc by omega_using [hnc], hAcc1_top hp hs, hHi_zero, Nat.mod_eq_of_lt hBlt] at e
    have e0 : 2 * c0 + 1 + n = 2 ^ (nc * t * s) := by omega_using [hc0, hN, hodd, hpow]
    have e1 := congrArg (fun x : Nat => (x : Int)) e0
    push_cast at e1
    omega_using [e, e1]
  obtain ⟨m, hm, hmb⟩ := exists_bits (fun j => c0.testBit ((0 * t + j) * s)) t
  have hd : hDig c0 t s 0 0 = pdig t s 0 m := by
    rw [hDig, pdig]
    refine isum_congr fun j hj => ?_
    rw [Nat.add_zero, hEps, hmb j hj]
  have hm' := List.all_eq_true.1 h0 m (List.mem_range.2 hm)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm'
  obtain ⟨b1, b2⟩ := hm'
  rw [hd] at hall ⊢
  refine ⟨fun ⟨q, hq⟩ => b1 (Int.emod_eq_zero_of_dvd ⟨-q - 1, ?_⟩), fun ⟨q, hq⟩ => b2 (Int.emod_eq_zero_of_dvd ⟨-q - 1, ?_⟩)⟩
  · rw [Int.mul_sub, Int.mul_neg, ← hq]; omega_using [hall]
  · rw [Int.mul_sub, Int.mul_neg, ← hq]; omega_using [hall]

/-- `SafeDown` for every `k < n`, from `oneOk` of the combs from the top down and `last0Ok`. -/
theorem safeDown_of_oneOk {C : Curve} {w J st c0 : Nat} (hn : 0 < C.n) (hodd : C.n % 2 = 1)
    (hJ : 1 ≤ J) (hw : 1 ≤ w) (hst : 1 ≤ st)
    (hok : oneOk C.n J w st c0 ((List.range J).reverse) = true) (h0 : last0Ok C.n w st = true)
    (hN : C.n ≤ 2 ^ (J * w * st)) (hc0 : c0 = (2 ^ (J * w * st) - 1 - C.n) / 2)
    {k : Nat} (hk : k < C.n) : SafeDown C (k + c0) w J st := by
  intro i hi j j1 j2 hf
  have hx : J - j < J := by omega_using [j1, hJ]
  have e1 : 2 * hHi (k + c0) w st J (i + 1) + hPartT (k + c0) w st J i j =
      hAcc1 ((List.range J).reverse) (k + c0) w st J i (J - j) := by
    rw [hAcc1, hPreS_rev _ _ _ _ _ _ (by omega_using [j2]), show J - (J - j) = j by omega_using [j2]]
  have e2 : ((List.range J).reverse).getD (J - j) 0 = j - 1 := by
    rw [getD_range_reverse hx]; omega_using [j1, j2]
  have hfirst : ¬ (i = st - 1 ∧ J - j = 0) := fun ⟨h₁, h₂⟩ => by
    rcases hf with h | h <;> omega_using [h, h₁, h₂, j2, hst]
  rw [e1]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [Nat.zero_add]
    by_cases hl : i = 0 ∧ J - j = J - 1
    · obtain ⟨rfl, hj⟩ := hl
      have hj1 : j = 1 := by omega_using [hj, j1, j2]
      subst hj1
      rw [show J - 1 = J - 1 from rfl]
      exact last0_not_dvd hodd hJ hst hw h0 hN hc0
    · have hok' := hok
      simp only [oneOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hall⟩, _⟩ := hok'
      have h := List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) (J - j) (List.mem_range.2 hx)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact absurd h hfirst
      · exact absurd h hl
      · obtain ⟨a, b⟩ := addOk_not_dvd hn h c0
        refine ⟨a, ?_⟩
        have := b (-1) (.inr rfl)
        rwa [e2, show ∀ x y : Int, x + -1 * y = x - y from fun x y => by omega_using []] at this
  · obtain ⟨a, b⟩ := one_safe hn hodd hok hN hc0 hk1 hk hi hx hfirst
    refine ⟨a, ?_⟩
    have := b (-1) (.inr rfl)
    rwa [e2, show ∀ x y : Int, x + -1 * y = x - y from fun x y => by omega_using []] at this

/-! ## A comb whose last addition fails for a few scalars -/

/-- `lastOk` but for the scalars of `ex`, which the code sets after the comb. -/
def lastOkX (n t s c0 c : Nat) (ex : List Nat) : Bool :=
  (List.range (2 ^ t)).all fun m =>
    let bad := fun k : Nat => decide (1 ≤ k) && !(ex.contains k) &&
      (List.range t).all fun j => (k + c0).testBit ((c * t + j) * s) == m.testBit j
    !(bad (pdig t s c m % n).toNat || bad (pdig t s c m * ((n + 1) / 2 : Nat) % n).toNat)

/-- `oneOk` with `lastOkX`: every addition exact but the last one's for the scalars of `ex`. -/
def oneOkX (n nc t s c0 : Nat) (ord : List Nat) (ex : List Nat) : Bool :=
  decide (ord.Perm (List.range nc)) && decide (1 ≤ nc) && decide (1 ≤ s) &&
  (List.range s).all (fun i => (List.range nc).all fun x =>
    (i == s - 1 && x == 0) || (i == 0 && x == nc - 1) || addOk n nc t s ord i x) &&
  lastOkX n t s c0 (ord.getD (nc - 1) 0) ex

/-- `lastOk_not_dvd` for `lastOkX`: for `k` not in `ex`. -/
theorem lastOkX_not_dvd {n nc t s c0 : Nat} {ord : List Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (hp : ord.Perm (List.range nc)) (hnc : 1 ≤ nc) (hs : 1 ≤ s)
    {ex : List Nat} (h : lastOkX n t s c0 (ord.getD (nc - 1) 0) ex = true) {k : Nat} (hk1 : 1 ≤ k) (hk : k < n)
    (hex : k ∉ ex)
    (hN : n ≤ 2 ^ (nc * t * s)) (hc0 : c0 = (2 ^ (nc * t * s) - 1 - n) / 2) :
    ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc 0 (nc - 1) ∧
      ∀ τ : Int, (τ = 1 ∨ τ = -1) →
        ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc 0 (nc - 1) + τ * hDig (k + c0) t s (ord.getD (nc - 1) 0) 0 := by
  generalize hc : ord.getD (nc - 1) 0 = c at h ⊢
  generalize hB : k + c0 = B
  -- The whole sum: `2 k - n`.
  have hpow : 2 ^ (nc * t * s) = 2 * 2 ^ (nc * t * s - 1) := by
    rw [← Nat.pow_succ']; congr 1
    have : 1 ≤ nc * t * s := Nat.mul_pos (Nat.mul_pos hnc (by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at hN; omega_using [hN, hn, hk, hk1]
      · exact h0)) hs
    omega_using [this]
  have hBlt : B < 2 ^ (nc * t * s) := by omega_using [hB, hc0, hk, hN, hodd, hpow]
  have hall : hAcc1 ord B t s nc 0 (nc - 1) + hDig B t s c 0 = 2 * (k : Int) - n := by
    rw [← hc, ← hAcc1_succ, show nc - 1 + 1 = nc by omega_using [hnc], hAcc1_top hp hs, hHi_zero,
      Nat.mod_eq_of_lt hBlt, ← hB]
    have e0 : 2 * (k + c0) + 1 + n = 2 * k + 2 ^ (nc * t * s) := by omega_using [hc0, hk, hN, hodd, hpow]
    have e1 := congrArg (fun x : Nat => (x : Int)) e0
    push_cast at e1 ⊢
    omega_using [e1]
  -- The last comb's teeth, as a number `m < 2^t`.
  obtain ⟨m, hm, hmb⟩ := exists_bits (fun j => B.testBit ((c * t + j) * s)) t
  have hd : hDig B t s c 0 = pdig t s c m := by
    rw [hDig, pdig]
    refine isum_congr fun j hj => ?_
    rw [Nat.add_zero, hEps, hmb j hj]
  have hm' := List.all_eq_true.1 h m (List.mem_range.2 hm)
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hm'
  obtain ⟨b1, b2⟩ := hm'
  have hteeth : (List.range t).all (fun j => (k + c0).testBit ((c * t + j) * s) == m.testBit j) = true :=
    List.all_eq_true.2 fun j hj => by rw [hB, hmb j (List.mem_range.1 hj)]; simp
  generalize pdig t s c m = d at hd b1 b2
  rw [hd] at hall
  -- `n` does not divide `2 k`.
  have h2k : ¬ (n : Int) ∣ 2 * (k : Int) := fun h2 => by
    have := dvd_of_dvd_two_pow hodd 1 (by simpa using h2)
    obtain ⟨q, hq⟩ := this
    have : q = 0 := by
      rcases Int.lt_trichotomy q 0 with h | h | h
      · have : (n : Int) * q < 0 := Int.mul_neg_of_pos_of_neg (by omega_using [hn]) h; omega_using [this, hq]
      · exact h
      · have : (n : Int) * 1 ≤ n * q := Int.mul_le_mul_of_nonneg_left (by omega_using [h]) (by omega_using []); omega_using [this, hq, hk]
    subst this; omega_using [hq, hk1]
  have hbad : ∀ k' : Nat, k' = k → (decide (1 ≤ k') && !(ex.contains k') &&
      (List.range t).all fun j => (k' + c0).testBit ((c * t + j) * s) == m.testBit j) = true := by
    rintro k' rfl; rw [hteeth]; simp [hk1, hex]
  rw [hd]
  refine ⟨fun hdv => ?_, fun τ hτ hdv => ?_⟩
  · -- `2 k = δ` modulo `n`: `k = δ (n + 1) / 2`.
    have e : hAcc1 ord B t s nc 0 (nc - 1) = 2 * (k : Int) - n - d := by omega_using [hall]
    rw [e] at hdv
    have h1 : (n : Int) ∣ 2 * (k : Int) - d := by
      obtain ⟨q, hq⟩ := hdv; exact ⟨q + 1, by rw [Int.mul_add, ← hq]; omega_using []⟩
    have := hbad _ (k_of_two hodd hk h1)
    rw [b2] at this; exact absurd this (by simp)
  · rcases hτ with rfl | rfl
    · exact h2k (by obtain ⟨q, hq⟩ := hdv; exact ⟨q + 1, by rw [Int.mul_add, ← hq]; omega_using [hall]⟩)
    · -- `k = δ` modulo `n`.
      have h1 : (n : Int) ∣ 2 ^ 1 * ((k : Int) - d) := by
        obtain ⟨q, hq⟩ := hdv; exact ⟨q + 1, by rw [Int.mul_add, ← hq]; omega_using [hall]⟩
      have := hbad _ (int_emod_of_dvd hk (dvd_of_dvd_two_pow hodd 1 h1))
      rw [b1] at this; exact absurd this (by simp)

/-- `one_safe` for `oneOkX`: for `k` not in `ex`. -/
theorem one_safeX {n nc t s c0 : Nat} {ord : List Nat} {ex : List Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (hok : oneOkX n nc t s c0 ord ex = true) (hN : n ≤ 2 ^ (nc * t * s)) (hc0 : c0 = (2 ^ (nc * t * s) - 1 - n) / 2)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < n) (hex : k ∉ ex) {i x : Nat} (hi : i < s) (hx : x < nc) (hfirst : ¬ (i = s - 1 ∧ x = 0)) :
    ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc i x ∧
      ∀ τ : Int, (τ = 1 ∨ τ = -1) →
        ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc i x + τ * hDig (k + c0) t s (ord.getD x 0) i := by
  simp only [oneOkX, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hp, hnc⟩, hs⟩, hall⟩, hlast⟩ := hok
  by_cases hl : i = 0 ∧ x = nc - 1
  · obtain ⟨rfl, rfl⟩ := hl
    exact lastOkX_not_dvd hn hodd hp hnc hs hlast hk1 hk hex hN hc0
  · have h := List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) x (List.mem_range.2 hx)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact absurd h hfirst
    · exact absurd h hl
    · exact addOk_not_dvd hn h _

/-- `SafeDown` for every `k < n` not in `ex`, from `oneOkX` of the combs from the top down and `last0Ok`. -/
theorem safeDown_of_oneOkX {C : Curve} {w J st c0 : Nat} {ex : List Nat} (hn : 0 < C.n) (hodd : C.n % 2 = 1)
    (hJ : 1 ≤ J) (hw : 1 ≤ w) (hst : 1 ≤ st)
    (hok : oneOkX C.n J w st c0 ((List.range J).reverse) ex = true) (h0 : last0Ok C.n w st = true)
    (hN : C.n ≤ 2 ^ (J * w * st)) (hc0 : c0 = (2 ^ (J * w * st) - 1 - C.n) / 2)
    {k : Nat} (hk : k < C.n) (hex : k ∉ ex) : SafeDown C (k + c0) w J st := by
  intro i hi j j1 j2 hf
  have hx : J - j < J := by omega_using [j1, hJ]
  have e1 : 2 * hHi (k + c0) w st J (i + 1) + hPartT (k + c0) w st J i j =
      hAcc1 ((List.range J).reverse) (k + c0) w st J i (J - j) := by
    rw [hAcc1, hPreS_rev _ _ _ _ _ _ (by omega_using [j2]), show J - (J - j) = j by omega_using [j2]]
  have e2 : ((List.range J).reverse).getD (J - j) 0 = j - 1 := by
    rw [getD_range_reverse hx]; omega_using [j1, j2]
  have hfirst : ¬ (i = st - 1 ∧ J - j = 0) := fun ⟨h₁, h₂⟩ => by
    rcases hf with h | h <;> omega_using [h, h₁, h₂, j2, hst]
  rw [e1]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [Nat.zero_add]
    by_cases hl : i = 0 ∧ J - j = J - 1
    · obtain ⟨rfl, hj⟩ := hl
      have hj1 : j = 1 := by omega_using [hj, j1, j2]
      subst hj1
      rw [show J - 1 = J - 1 from rfl]
      exact last0_not_dvd hodd hJ hst hw h0 hN hc0
    · have hok' := hok
      simp only [oneOkX, Bool.and_eq_true, decide_eq_true_eq] at hok'
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hall⟩, _⟩ := hok'
      have h := List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) (J - j) (List.mem_range.2 hx)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact absurd h hfirst
      · exact absurd h hl
      · obtain ⟨a, b⟩ := addOk_not_dvd hn h c0
        refine ⟨a, ?_⟩
        have := b (-1) (.inr rfl)
        rwa [e2, show ∀ x y : Int, x + -1 * y = x - y from fun x y => by omega_using []] at this
  · obtain ⟨a, b⟩ := one_safeX hn hodd hok hN hc0 hk1 hk hex hi hx hfirst
    refine ⟨a, ?_⟩
    have := b (-1) (.inr rfl)
    rwa [e2, show ∀ x y : Int, x + -1 * y = x - y from fun x y => by omega_using []] at this

end VG.Proof.Weierstrass
