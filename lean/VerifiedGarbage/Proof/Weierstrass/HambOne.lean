module

public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# Hamburg's comb in one accumulator

Hamburg's comb (`Proof/Weierstrass/Hamburg.lean`) may add every digit into
one accumulator: the rounds from `s - 1` down to `0`, by Horner's rule (the
accumulator doubled before each round but the first), and in each round the
combs in the order `ord`, a permutation of the combs. Before position `x` of
round `i`, the accumulator is `hAcc1 = 2 hHi (i + 1) + hPreS i x`, the rounds
above and the combs `ord y` for `y < x` (`hAcc1_succ`, `hAcc1_top`).

Its incomplete additions are exact when `n` divides neither `hAcc1` nor
`hAcc1 ± hDig (ord x) i`. No bound on their size says so (the top combs'
digits are larger than `n`), but each, times `2^i`, is a sum of signs
`± 2^p` over a list of distinct positions (`lsum`), the bits of a mask `M`
(`dmask`); such a sum is `2 u - M` for a submask `u` of `M` (`lsum_rep`).
A multiple `j n` of `n` is then such a sum only for `|j| ≤ M / n`, and
`noHit n M` tries each `j`: `addOk` is that check for an addition, which the
kernel evaluates for the comb's shape (`oneOk`).

The last addition sums every position, and is exact unless the scalar is one
of two values for each of the `2^t` digits the last comb may have
(`lastOk`): `B = k + c₀`, the result `[2 k - n]P` and the last digit `δ`,
the accumulator `2 k - n - δ` is `0` or `δ` modulo `n` only for `2 k = δ` or
`k = δ`. `lastOk` checks that the bits of `k + c₀` at the last comb's teeth
are not those of `δ` for either. Then every addition is exact
(`one_ne`), for every scalar `1 ≤ k < n`.
-/

-- separate module: the comb's safety, which every target with this comb shares and the kernel checks once.

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-! ## Signed sums over distinct positions -/

/-- `Σ_{p ∈ L} σ_p 2^p`. -/
def lsum (σ : Nat → Int) : List Nat → Int
  | [] => 0
  | p :: L => σ p * 2 ^ p + lsum σ L

theorem lsum_append (σ : Nat → Int) : ∀ L₁ L₂ : List Nat, lsum σ (L₁ ++ L₂) = lsum σ L₁ + lsum σ L₂
  | [], _ => by simp [lsum]
  | p :: L₁, L₂ => by
    rw [List.cons_append, lsum, lsum, lsum_append σ L₁ L₂]
    omega_using []

theorem lsum_map_range (σ : Nat → Int) (f : Nat → Nat) : ∀ k,
    lsum σ ((List.range k).map f) = isum (fun j => σ (f j) * 2 ^ f j) k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, lsum_append, lsum_map_range σ f k, isum]
    simp [lsum]

theorem lsum_flatMap_range (σ : Nat → Int) (f : Nat → List Nat) : ∀ k,
    lsum σ ((List.range k).flatMap f) = isum (fun j => lsum σ (f j)) k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, lsum_append, lsum_flatMap_range σ f k, isum]
    simp [List.flatMap]

theorem lsum_mul (σ : Nat → Int) (τ : Int) : ∀ L : List Nat, lsum (fun p => τ * σ p) L = τ * lsum σ L
  | [] => by simp [lsum]
  | p :: L => by
    rw [lsum, lsum, lsum_mul σ τ L, Int.mul_add, Int.mul_assoc]

/-- `M` with the positions of `L` added, if none of them is in `M` already, nor twice in `L`. -/
def dmask (M : Nat) : List Nat → Option Nat
  | [] => some M
  | p :: L => if M.testBit p then none else dmask (M + 2 ^ p) L

theorem dmask_append : ∀ (M : Nat) (L₁ L₂ : List Nat), dmask M (L₁ ++ L₂) = (dmask M L₁).bind (dmask · L₂)
  | M, [], L₂ => by simp [dmask]
  | M, p :: L₁, L₂ => by
    rw [List.cons_append, dmask, dmask]
    split
    · rfl
    · exact dmask_append _ L₁ L₂

/-- Setting bit `p`, clear in `x`, by adding `2^p`. -/
theorem testBit_add_two_pow {x p : Nat} (h : x.testBit p = false) (i : Nat) :
    (x + 2 ^ p).testBit i = (x.testBit i || decide (i = p)) := by
  have hr : x % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
  have hq : x / 2 ^ p % 2 = 0 := by
    have h0 := Nat.testBit_div_two_pow x 0 (n := p)
    rw [Nat.zero_add, h, Nat.testBit_zero] at h0
    simpa using h0
  have ex : x = 2 ^ p * (x / 2 ^ p) + x % 2 ^ p := (Nat.div_add_mod x _).symm
  have ex' : x + 2 ^ p = 2 ^ p * (x / 2 ^ p + 1) + x % 2 ^ p := by
    rw [Nat.mul_add, Nat.mul_one]; omega_using [ex]
  generalize x / 2 ^ p = q at hq ex ex'
  generalize x % 2 ^ p = r at hr ex ex'
  rw [ex', ex, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr]
  by_cases hi : i < p
  · rw [ite_eq_left hi, ite_eq_left hi, decide_eq_false (Nat.ne_of_lt hi), Bool.or_false]
  · rw [ite_eq_right hi, ite_eq_right hi]
    obtain ⟨d, rfl⟩ : ∃ d, i = p + d := ⟨i - p, by omega_using [hi]⟩
    rw [Nat.add_sub_cancel_left]
    cases d with
    | zero =>
      have h1 : (q + 1) % 2 = 1 := by omega_using [hq]
      simp [h1]
    | succ d =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one, show (q + 1) / 2 = q / 2 by omega_using [hq],
        decide_eq_false (by omega_using []), Bool.or_false]

/-- `u`'s bits are among `M`'s. -/
def Sub (u M : Nat) : Prop := ∀ i, u.testBit i = true → M.testBit i = true

theorem Sub.and_eq {u M : Nat} (h : Sub u M) : u &&& M = u :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and]
    cases hu : u.testBit i
    · rfl
    · rw [h i hu]; rfl

theorem Sub.le {u M : Nat} (h : Sub u M) : u ≤ M := by
  rw [← h.and_eq]; exact Nat.and_le_right

/-- A sum of signs over distinct positions, added to `2 u - M` for a submask `u` of `M`, is
`2 u' - M'` for a submask `u'` of the mask `M'` of all the positions. -/
theorem lsum_rep {σ : Nat → Int} : ∀ (L : List Nat) {M M' u : Nat} {v : Int},
    (∀ p ∈ L, σ p = 1 ∨ σ p = -1) → dmask M L = some M' → Sub u M → v = 2 * (u : Int) - M →
    ∃ u', Sub u' M' ∧ v + lsum σ L = 2 * (u' : Int) - M'
  | [], M, M', u, v, _, hd, hu, hv => by
    simp only [dmask, Option.some.injEq] at hd
    subst hd
    exact ⟨u, hu, by rw [hv]; simp [lsum]⟩
  | p :: L, M, M', u, v, hσ, hd, hu, hv => by
    rw [dmask] at hd
    split at hd
    · exact absurd hd (by simp)
    rename_i hMp
    have hMp' : M.testBit p = false := by simpa using hMp
    have hup : u.testBit p = false := by
      cases h : u.testBit p
      · rfl
      · exact absurd (hu p h) (by rw [hMp']; simp)
    have hpos : (0 : Int) < 2 ^ p := Int.pow_pos (by decide)
    rcases hσ p (List.mem_cons_self) with h1 | h1
    · obtain ⟨u', hu', e⟩ := lsum_rep L (u := u + 2 ^ p) (v := v + 2 ^ p) (fun q hq => hσ q (List.mem_cons_of_mem _ hq)) hd
        (fun i hi => by
          rw [testBit_add_two_pow hup] at hi
          rw [testBit_add_two_pow hMp']
          cases hb : u.testBit i
          · rw [hb, Bool.false_or] at hi; rw [hi, Bool.or_true]
          · rw [hu i hb, Bool.true_or])
        (by rw [hv]; push_cast; omega_using [])
      refine ⟨u', hu', ?_⟩
      rw [lsum, h1, ← e]; omega_using []
    · obtain ⟨u', hu', e⟩ := lsum_rep L (u := u) (v := v - 2 ^ p) (fun q hq => hσ q (List.mem_cons_of_mem _ hq)) hd
        (fun i hi => by rw [testBit_add_two_pow hMp', hu i hi, Bool.true_or])
        (by rw [hv]; push_cast; omega_using [])
      refine ⟨u', hu', ?_⟩
      rw [lsum, h1, ← e]; omega_using []

/-- No sum of signs over the bits of `M` is a multiple of `n`: for each `j ≤ M / n`, neither
`M + j n` nor `M - j n` is twice a submask of `M`. -/
def noHit (n M : Nat) : Bool :=
  (List.range (M / n + 1)).all fun j =>
    !(((M + j * n) % 2 == 0 && ((M + j * n) / 2 &&& M) == (M + j * n) / 2) ||
      (decide (j * n ≤ M) && (M - j * n) % 2 == 0 && ((M - j * n) / 2 &&& M) == (M - j * n) / 2))

theorem noHit_ok {n M u : Nat} (hn : 0 < n) (h : noHit n M = true) (hu : Sub u M) :
    ¬ (n : Int) ∣ 2 * (u : Int) - M := by
  rintro ⟨j, hj⟩
  have hle := hu.le
  have hand := hu.and_eq
  have hall := List.all_eq_true.1 h
  rcases Int.le_total 0 j with h0 | h0
  · obtain ⟨J, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have e : M + J * n = 2 * u := by
      have : (2 * u : Int) = M + n * J := by omega_using [hj]
      have := congrArg Int.toNat this
      rw [Nat.mul_comm J n]
      omega_using [this]
    have hJ : J ≤ M / n := (Nat.le_div_iff_mul_le hn).2 (by omega_using [e, hle])
    have := hall J (List.mem_range.2 (Nat.lt_succ_of_le hJ))
    rw [e, show 2 * u / 2 = u by omega_using [], hand] at this
    simp at this
  · obtain ⟨J, hJe⟩ : ∃ J : Nat, j = -(J : Int) := ⟨j.natAbs, by omega_using [h0]⟩
    subst hJe
    have e : M - J * n = 2 * u ∧ J * n ≤ M := by
      have h1 : (2 * u : Int) + n * J = M := by rw [Int.mul_neg] at hj; omega_using [hj]
      have h2 : 2 * u + n * J = M := by exact_mod_cast h1
      constructor <;> · rw [Nat.mul_comm J n]; omega_using [h2]
    have hJ : J ≤ M / n := (Nat.le_div_iff_mul_le hn).2 e.2
    have := hall J (List.mem_range.2 (Nat.lt_succ_of_le hJ))
    rw [e.1, show 2 * u / 2 = u by omega_using [], hand] at this
    simp [e.2] at this

/-- A sum of signs over distinct positions whose mask passes `noHit` is no multiple of `n`. -/
theorem lsum_not_dvd {n : Nat} (hn : 0 < n) {σ : Nat → Int} {L : List Nat} {M : Nat}
    (hσ : ∀ p ∈ L, σ p = 1 ∨ σ p = -1) (hd : dmask 0 L = some M) (h : noHit n M = true) :
    ¬ (n : Int) ∣ lsum σ L := by
  obtain ⟨u, hu, e⟩ := lsum_rep L (u := 0) (v := 0) hσ hd (fun i hi => by simp at hi) (by simp)
  rw [Int.zero_add] at e
  rw [e]
  exact noHit_ok hn h hu

/-- Two lists of distinct positions, with signs of their own. -/
theorem lsum2_not_dvd {n : Nat} (hn : 0 < n) {σ τ : Nat → Int} {L₁ L₂ : List Nat} {M₁ M : Nat}
    (hσ : ∀ p ∈ L₁, σ p = 1 ∨ σ p = -1) (hτ : ∀ p ∈ L₂, τ p = 1 ∨ τ p = -1)
    (h₁ : dmask 0 L₁ = some M₁) (h₂ : dmask M₁ L₂ = some M) (h : noHit n M = true) :
    ¬ (n : Int) ∣ lsum σ L₁ + lsum τ L₂ := by
  obtain ⟨u, hu, e⟩ := lsum_rep L₁ (u := 0) (v := 0) hσ h₁ (fun i hi => by simp at hi) (by simp)
  rw [Int.zero_add] at e
  obtain ⟨u', hu', e'⟩ := lsum_rep L₂ hτ h₂ hu e
  rw [e']
  exact noHit_ok hn h hu'

/-! ## The comb's positions -/

/-- Comb `c`'s teeth in round `i`: the positions `(c t + j) s + i`. -/
def teeth (t s c i : Nat) : List Nat := (List.range t).map fun j => (c * t + j) * s + i

/-- The positions of the rounds above round `i`, every comb's. -/
def above (nc t s i : Nat) : List Nat :=
  (List.range (s - (i + 1))).flatMap fun x => (List.range nc).flatMap fun c => teeth t s c (i + 1 + x)

/-- The positions of round `i` before position `x`, in the order `ord`. -/
def before (ord : List Nat) (t s i x : Nat) : List Nat :=
  (List.range x).flatMap fun y => teeth t s (ord.getD y 0) i

/-- Round `i`'s digits of the combs before position `x`, in the order `ord`. -/
def hPreS (ord : List Nat) (B t s i x : Nat) : Int := isum (fun y => hDig B t s (ord.getD y 0) i) x

/-- The accumulator before position `x` of round `i`. -/
def hAcc1 (ord : List Nat) (B t s nc i x : Nat) : Int := 2 * hHi B t s nc (i + 1) + hPreS ord B t s i x

theorem hEps_pm (B p : Nat) : hEps B p = 1 ∨ hEps B p = -1 := by
  unfold hEps; split <;> simp

theorem lsum_teeth (B t s c i : Nat) : lsum (hEps B) (teeth t s c i) = 2 ^ i * hDig B t s c i := by
  rw [teeth, lsum_map_range, hDig, ← isum_mul_left]
  refine isum_congr fun j _ => ?_
  rw [Int.pow_add]; grind

theorem lsum_before (ord : List Nat) (B t s i x : Nat) :
    lsum (hEps B) (before ord t s i x) = 2 ^ i * hPreS ord B t s i x := by
  rw [before, lsum_flatMap_range, hPreS, ← isum_mul_left]
  exact isum_congr fun y _ => lsum_teeth B t s _ i

theorem lsum_above (nc t s i B : Nat) : lsum (hEps B) (above nc t s i) = 2 ^ i * (2 * hHi B t s nc (i + 1)) := by
  rw [above, lsum_flatMap_range, hHi, ← isum_mul_left, ← isum_mul_left]
  refine isum_congr fun x _ => ?_
  rw [lsum_flatMap_range, hRound, ← isum_mul_left, ← isum_mul_left, ← isum_mul_left]
  refine isum_congr fun c _ => ?_
  rw [lsum_teeth, show i + 1 + x = i + (1 + x) by omega_using [], Int.pow_add, Int.pow_add]
  grind

theorem lsum_acc (ord : List Nat) (B t s nc i x : Nat) :
    lsum (hEps B) (above nc t s i ++ before ord t s i x) = 2 ^ i * hAcc1 ord B t s nc i x := by
  rw [lsum_append, lsum_above, lsum_before, hAcc1, Int.mul_add]

/-! ## The checks -/

/-- The addition at position `x` of round `i`: neither the accumulator nor it `±` the digit is a
multiple of `n`, for any scalar. -/
def addOk (n nc t s : Nat) (ord : List Nat) (i x : Nat) : Bool :=
  match dmask 0 (above nc t s i ++ before ord t s i x) with
  | none => false
  | some M => noHit n M &&
    match dmask M (teeth t s (ord.getD x 0) i) with
    | none => false
    | some M' => noHit n M'

/-- `Σ_{j<t} (2 m_j - 1) 2^((c t + j) s)`: comb `c`'s digit in round `0`, of teeth `m`. -/
def pdig (t s c m : Nat) : Int := isum (fun j => (if m.testBit j then 1 else -1) * 2 ^ ((c * t + j) * s)) t

/-- The last addition, of comb `c` in round `0`: for each digit `δ` (teeth `m`), the scalars
`k = δ` and `2 k = δ` modulo `n` do not have the teeth `m`, for `B = k + c₀`. -/
def lastOk (n t s c0 c : Nat) : Bool :=
  (List.range (2 ^ t)).all fun m =>
    let bad := fun k : Nat => decide (1 ≤ k) &&
      (List.range t).all fun j => (k + c0).testBit ((c * t + j) * s) == m.testBit j
    !(bad (pdig t s c m % n).toNat || bad (pdig t s c m * ((n + 1) / 2 : Nat) % n).toNat)

/-- The comb in one accumulator, in the order `ord`: every addition but the first, a load, and
the last checked by `addOk`, the last by `lastOk`. -/
def oneOk (n nc t s c0 : Nat) (ord : List Nat) : Bool :=
  decide (ord.Perm (List.range nc)) && decide (1 ≤ nc) && decide (1 ≤ s) &&
  (List.range s).all (fun i => (List.range nc).all fun x =>
    (i == s - 1 && x == 0) || (i == 0 && x == nc - 1) || addOk n nc t s ord i x) &&
  lastOk n t s c0 (ord.getD (nc - 1) 0)

/-! ## The accumulator -/

theorem hPreS_succ (ord : List Nat) (B t s i x : Nat) :
    hPreS ord B t s i (x + 1) = hPreS ord B t s i x + hDig B t s (ord.getD x 0) i := rfl

theorem hAcc1_succ (ord : List Nat) (B t s nc i x : Nat) :
    hAcc1 ord B t s nc i (x + 1) = hAcc1 ord B t s nc i x + hDig B t s (ord.getD x 0) i := by
  rw [hAcc1, hAcc1, hPreS_succ]; omega_using []

theorem isum_eq_sum (f : Nat → Int) : ∀ k, isum f k = ((List.range k).map f).sum
  | 0 => rfl
  | k + 1 => by rw [isum, List.range_succ, List.map_append, List.sum_append, isum_eq_sum f k]; simp

theorem perm_sum {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap x y l => rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]; omega_using []
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- A permutation of the combs adds every comb's digit. -/
theorem hPreS_perm {ord : List Nat} {nc : Nat} (hp : ord.Perm (List.range nc)) (B t s i : Nat) :
    hPreS ord B t s i nc = hRound B t s nc i := by
  have hl : ord.length = nc := by rw [hp.length_eq, List.length_range]
  rw [hPreS, hRound, isum_eq_sum, isum_eq_sum]
  have e : (List.range nc).map (fun y => hDig B t s (ord.getD y 0) i) = ord.map (fun c => hDig B t s c i) := by
    refine List.ext_getElem (by simp [hl]) fun y h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hl] using h₁), Option.getD_some]
  rw [e]
  exact perm_sum (hp.map _)

/-- After the last comb of round `i`, the rounds from `i` on. -/
theorem hAcc1_top {ord : List Nat} {nc : Nat} (hp : ord.Perm (List.range nc)) {B t s i : Nat} (hi : i < s) :
    hAcc1 ord B t s nc i nc = hHi B t s nc i := by
  rw [hAcc1, hPreS_perm hp, hHi_step hi]; omega_using []

/-- Before round `i`, twice the accumulator after round `i + 1`. -/
theorem hAcc1_zero (ord : List Nat) (B t s nc i : Nat) : hAcc1 ord B t s nc i 0 = 2 * hHi B t s nc (i + 1) := by
  rw [hAcc1, hPreS, isum]; omega_using []

/-! ## Exact additions -/

theorem not_dvd_of_two_pow {n : Nat} {v : Int} (i : Nat) (h : ¬ (n : Int) ∣ 2 ^ i * v) :
    ¬ (n : Int) ∣ v := fun ⟨c, hc⟩ => h ⟨2 ^ i * c, by rw [hc]; grind⟩

theorem teeth_pm (B : Nat) (τ : Int) (hτ : τ = 1 ∨ τ = -1) (t s c i : Nat) :
    ∀ p ∈ teeth t s c i, τ * hEps B p = 1 ∨ τ * hEps B p = -1 := fun p _ => by
  rcases hτ with rfl | rfl <;> rcases hEps_pm B p with h | h <;> rw [h] <;> simp

/-- An addition that `addOk` checks: `n` divides neither the accumulator nor it `±` the digit. -/
theorem addOk_not_dvd {n nc t s : Nat} {ord : List Nat} {i x : Nat} (hn : 0 < n)
    (h : addOk n nc t s ord i x = true) (B : Nat) :
    ¬ (n : Int) ∣ hAcc1 ord B t s nc i x ∧
      ∀ τ : Int, (τ = 1 ∨ τ = -1) → ¬ (n : Int) ∣ hAcc1 ord B t s nc i x + τ * hDig B t s (ord.getD x 0) i := by
  unfold addOk at h
  split at h
  · exact absurd h (by simp)
  rename_i M hM
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · exact absurd h2 (by simp)
  rename_i M' hM'
  have hall : ∀ p ∈ above nc t s i ++ before ord t s i x, hEps B p = 1 ∨ hEps B p = -1 := fun p _ => hEps_pm B p
  refine ⟨not_dvd_of_two_pow i ?_, fun τ hτ => not_dvd_of_two_pow i ?_⟩
  · rw [← lsum_acc]; exact lsum_not_dvd hn hall hM h1
  · rw [Int.mul_add, ← lsum_acc, show 2 ^ i * (τ * hDig B t s (ord.getD x 0) i) =
      lsum (fun p => τ * hEps B p) (teeth t s (ord.getD x 0) i) by rw [lsum_mul, lsum_teeth]; grind]
    exact lsum2_not_dvd hn hall (teeth_pm B τ hτ t s _ i) hM hM' h2

/-- Any bits below `t`, as a number less than `2^t`. -/
theorem exists_bits (f : Nat → Bool) : ∀ t, ∃ m < 2 ^ t, ∀ j < t, m.testBit j = f j
  | 0 => ⟨0, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1 => by
    obtain ⟨m, hm, hb⟩ := exists_bits f t
    have hmt : m.testBit t = false := Nat.testBit_lt_two_pow hm
    have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    cases hf : f t
    · refine ⟨m, by omega_using [hm, hp], fun j hj => ?_⟩
      rcases Nat.lt_or_ge j t with hj' | hj'
      · exact hb j hj'
      · rw [show j = t by omega_using [hj, hj'], hmt, hf]
    · refine ⟨m + 2 ^ t, by omega_using [hm, hp], fun j hj => ?_⟩
      rw [testBit_add_two_pow hmt]
      rcases Nat.lt_or_ge j t with hj' | hj'
      · rw [hb j hj', decide_eq_false (Nat.ne_of_lt hj'), Bool.or_false]
      · rw [show j = t by omega_using [hj, hj'], hmt, hf]; simp

theorem int_emod_of_dvd {n : Nat} {k : Nat} (hk : k < n) {d : Int} (h : (n : Int) ∣ (k : Int) - d) :
    (d % n).toNat = k := by
  obtain ⟨q, hq⟩ := h
  have e : d = k + n * (-q) := by rw [Int.mul_neg, ← hq]; omega_using []
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega_using []) (by omega_using [hk])]
  rfl

/-- `2 k = d` modulo an odd `n`: `k` is `d (n + 1) / 2` modulo `n`. -/
theorem k_of_two {n : Nat} (hodd : n % 2 = 1) {k : Nat} (hk : k < n) {d : Int}
    (h : (n : Int) ∣ 2 * (k : Int) - d) : (d * ((n + 1) / 2 : Nat) % n).toNat = k := by
  refine int_emod_of_dvd hk ?_
  obtain ⟨q, hq⟩ := h
  have hh : (((n + 1) / 2 : Nat) : Int) * 2 = n + 1 := by
    have : (n + 1) / 2 * 2 = n + 1 := by omega_using [hodd]
    exact_mod_cast this
  generalize (((n + 1) / 2 : Nat) : Int) = h at hh
  exact ⟨q * h - k, by grind⟩

/-- The last addition, which `lastOk` checks: for `B = k + c₀`, `1 ≤ k < n`, `n` divides neither
the accumulator nor it `±` the last digit. -/
theorem lastOk_not_dvd {n nc t s c0 : Nat} {ord : List Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (hp : ord.Perm (List.range nc)) (hnc : 1 ≤ nc) (hs : 1 ≤ s)
    (h : lastOk n t s c0 (ord.getD (nc - 1) 0) = true) {k : Nat} (hk1 : 1 ≤ k) (hk : k < n)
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
  have hbad : ∀ k' : Nat, k' = k → (decide (1 ≤ k') &&
      (List.range t).all fun j => (k' + c0).testBit ((c * t + j) * s) == m.testBit j) = true := by
    rintro k' rfl; rw [hteeth]; simp [hk1]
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

/-! ## Every addition -/

/-- What `oneOk` checks: every addition but the first, for `B = k + c₀` and `1 ≤ k < n`. -/
theorem one_safe {n nc t s c0 : Nat} {ord : List Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (hok : oneOk n nc t s c0 ord = true) (hN : n ≤ 2 ^ (nc * t * s)) (hc0 : c0 = (2 ^ (nc * t * s) - 1 - n) / 2)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < n) {i x : Nat} (hi : i < s) (hx : x < nc) (hfirst : ¬ (i = s - 1 ∧ x = 0)) :
    ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc i x ∧
      ∀ τ : Int, (τ = 1 ∨ τ = -1) →
        ¬ (n : Int) ∣ hAcc1 ord (k + c0) t s nc i x + τ * hDig (k + c0) t s (ord.getD x 0) i := by
  simp only [oneOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hp, hnc⟩, hs⟩, hall⟩, hlast⟩ := hok
  by_cases hl : i = 0 ∧ x = nc - 1
  · obtain ⟨rfl, rfl⟩ := hl
    exact lastOk_not_dvd hn hodd hp hnc hs hlast hk1 hk hN hc0
  · have h := List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) x (List.mem_range.2 hx)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact absurd h hfirst
    · exact absurd h hl
    · exact addOk_not_dvd hn h _

/-- `one_safe` as points: before every addition but the first, the accumulator is neither the
point at infinity nor `±` the digit's point, so that an incomplete addition adds them exactly. -/
theorem one_ne (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) (hodd : C.n % 2 = 1) {nc t s c0 : Nat}
    {ord : List Nat} (hok : oneOk C.n nc t s c0 ord = true) (hN : C.n ≤ 2 ^ (nc * t * s))
    (hc0 : c0 = (2 ^ (nc * t * s) - 1 - C.n) / 2) {k : Nat} (hk1 : 1 ≤ k) (hk : k < C.n) {i x : Nat}
    (hi : i < s) (hx : x < nc) (hfirst : ¬ (i = s - 1 ∧ x = 0)) :
    zmul (hAcc1 ord (k + c0) t s nc i x) P ≠ zmul (hDig (k + c0) t s (ord.getD x 0) i) P ∧
      zmul (hAcc1 ord (k + c0) t s nc i x) P ≠ negPt (zmul (hDig (k + c0) t s (ord.getD x 0) i) P) ∧
      zmul (hAcc1 ord (k + c0) t s nc i x) P ≠ .infinity := by
  have hs := one_safe hn0 hodd hok hN hc0 hk1 hk hi hx hfirst
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine hs.2 (-1) (Or.inr rfl) ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rwa [Int.neg_one_mul, ← Int.sub_eq_add_neg]
  · refine hs.2 1 (Or.inl rfl) ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [Int.one_mul]
    rwa [Int.sub_neg] at this
  · refine hs.1 ?_
    have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
    rwa [Int.sub_zero] at this

/-! ## Digit by digit -/

/-- The accumulator after the first `j ≥ 1` digits, digit `d` comb `ord (d % nc)` of round `s - 1 - d / nc`. -/
def hAccN (ord : List Nat) (B t s nc j : Nat) : Int := hAcc1 ord B t s nc (s - 1 - (j - 1) / nc) ((j - 1) % nc + 1)

theorem hAccN_one (ord : List Nat) (B t s nc : Nat) (hs : 1 ≤ s) :
    hAccN ord B t s nc 1 = hDig B t s (ord.getD 0 0) (s - 1) := by
  unfold hAccN
  rw [show (1 - 1) / nc = 0 by simp, show (1 - 1) % nc + 1 = 0 + 1 by simp, hAcc1_succ, hAcc1_zero, Nat.sub_zero,
    show s - 1 + 1 = s by omega, hHi_top]
  omega

/-- After every digit, the rounds from `0` on. -/
theorem hAccN_last {ord : List Nat} {nc : Nat} (hp : ord.Perm (List.range nc)) (B t s : Nat) (hs : 1 ≤ s) (hnc : 1 ≤ nc) :
    hAccN ord B t s nc (nc * s) = hHi B t s nc 0 := by
  unfold hAccN
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have e : nc * (s' + 1) - 1 = nc * s' + (nc - 1) := by rw [Nat.mul_succ]; omega
  rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    show s' + 1 - 1 - (s' + 0) = 0 by omega, Nat.sub_add_cancel hnc]
  exact hAcc1_top hp (by omega)

/-- Digit `j` added. -/
theorem hAccN_succ (ord : List Nat) (B t s nc j : Nat) :
    hAccN ord B t s nc (j + 1) = hAcc1 ord B t s nc (s - 1 - j / nc) (j % nc) + hDig B t s (ord.getD (j % nc) 0) (s - 1 - j / nc) := by
  unfold hAccN
  rw [Nat.add_sub_cancel, hAcc1_succ]

/-- Before digit `j`, but the first of a round: the accumulator. -/
theorem hAccN_mid (ord : List Nat) (B t s : Nat) {nc j : Nat} (hnc : 0 < nc) (hj : j % nc ≠ 0) :
    hAcc1 ord B t s nc (s - 1 - j / nc) (j % nc) = hAccN ord B t s nc j := by
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < nc ∧ j = nc * a + r := ⟨_, _, Nat.mod_lt _ hnc, (Nat.div_add_mod j nc).symm⟩
  have hr0 : r ≠ 0 := fun h => hj (by rw [h, Nat.add_zero, Nat.mul_mod_right])
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  unfold hAccN
  rw [show nc * a + (r' + 1) - 1 = nc * a + r' by omega, Nat.mul_add_div hnc, Nat.mul_add_div hnc, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)]

/-- Before the first digit of a round but the first: twice the accumulator. -/
theorem hAccN_dbl {ord : List Nat} {nc : Nat} (hp : ord.Perm (List.range nc)) (B t s : Nat) {j : Nat} (hj : j % nc = 0) (hj1 : 1 ≤ j)
    (hjs : j < nc * s) : hAcc1 ord B t s nc (s - 1 - j / nc) 0 = 2 * hAccN ord B t s nc j := by
  have hnc : 0 < nc := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hjs; omega
  obtain ⟨q, rfl⟩ : ∃ q, j = nc * q := ⟨j / nc, by have := Nat.div_add_mod j nc; omega⟩
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hj1; omega
  have hqs : q < s := (Nat.mul_lt_mul_left hnc).1 hjs
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  unfold hAccN
  have e : nc * (q' + 1) - 1 = nc * q' + (nc - 1) := by rw [Nat.mul_succ]; omega
  have d1 : (nc * q' + (nc - 1)) / nc = q' := by rw [Nat.mul_add_div hnc, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have m1 : (nc * q' + (nc - 1)) % nc = nc - 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [e, d1, m1, Nat.mul_div_cancel_left _ hnc, Nat.sub_add_cancel hnc, hAcc1_zero, hAcc1_top hp (by omega),
    show s - 1 - q' = s - 1 - (q' + 1) + 1 by omega]

/-! ## As points -/

theorem rep_one (hC : Law C) {x y : Fe C} {Q : Point C} (h : Rep C x y 1 Q) : Q = .affine x y := by
  cases Q with
  | infinity => exact absurd h.2.2 hC.one_ne_zero
  | affine a b => obtain ⟨_, h1, h2⟩ := h
                  rw [h1, h2, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one]

/-- What the comb in one accumulator needs of the curve, `P` and the comb's shape. -/
structure OneHyp (C : Curve) (P : Point C) (nc t s c0 : Nat) (ord : List Nat) : Prop where
  law : Law C
  am3 : AM3 C
  onP : onCurve C P = true
  dbl : Spec.Weierstrass.add P P = G C
  ordP : mul C.n P = .infinity
  ordG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  ok : oneOk C.n nc t s c0 ord = true
  N : C.n ≤ 2 ^ (nc * t * s)
  c0 : c0 = (2 ^ (nc * t * s) - 1 - C.n) / 2

/-- Digit `j ≥ 1` added by an incomplete mixed addition, to the accumulator doubled where it is the first of a round. -/
theorem OneHyp.add {P : Point C} {nc t s c0 : Nat} {ord : List Nat} (H : OneHyp C P nc t s c0 ord) {k : Nat} (hk1 : 1 ≤ k) (hk : k < C.n)
    {j : Nat} (hj : 1 ≤ j) (hjs : j < nc * s) {X Y Z x y : Fe C}
    (hA : InvJ C X Y Z (zmul (hAcc1 ord (k + c0) t s nc (s - 1 - j / nc) (j % nc)) P))
    (hR : Rep C x y 1 (zmul (hDig (k + c0) t s (ord.getD (j % nc) 0) (s - 1 - j / nc)) P)) :
    InvJ C (maddJF X Y Z x y).1 (maddJF X Y Z x y).2.1 (maddJF X Y Z x y).2.2 (zmul (hAccN ord (k + c0) t s nc (j + 1)) P) := by
  have hnc : 0 < nc := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hjs; omega
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hjs; omega
  have hd : j / nc < s := Nat.div_lt_of_lt_mul hjs
  have hf : ¬ (s - 1 - j / nc = s - 1 ∧ j % nc = 0) := fun ⟨h1, h2⟩ => by
    have := Nat.div_add_mod j nc
    have h3 : j / nc = 0 := by omega
    rw [h3, h2, Nat.mul_zero] at this; omega
  obtain ⟨n1, -, n3⟩ := one_ne H.law H.onP H.dbl H.ordG H.n0 H.cop H.odd H.ok H.N H.c0 hk1 hk (i := s - 1 - j / nc) (x := j % nc)
    (by omega) (Nat.mod_lt _ hnc) hf
  have e := rep_one H.law hR
  have hZ : Z ≠ 0 := fun h0 => n3 (InvJ.eq_infinity (h0 ▸ hA))
  have on : onCurve C (.affine x y) = true := e ▸ H.law.onCurve_zmul H.onP _
  have := InvJ.madd H.law H.am3 (H.law.onCurve_zmul H.onP _) on hA hZ (e ▸ n1)
  rw [← e, H.law.add_zmul H.onP, ← hAccN_succ] at this
  exact this

/-- The accumulator doubled. -/
theorem OneHyp.dbl2 {P : Point C} {nc t s c0 : Nat} {ord : List Nat} (H : OneHyp C P nc t s c0 ord) {X Y Z : Fe C} {a : Int}
    (hA : InvJ C X Y Z (zmul a P)) : InvJ C (dblJF X Y Z).1 (dblJF X Y Z).2.1 (dblJF X Y Z).2.2 (zmul (2 * a) P) := by
  have := InvJ.dbl H.law H.am3 (H.law.onCurve_zmul H.onP _) hA
  rwa [H.law.add_zmul H.onP, ← Int.two_mul] at this

/-- After every digit, for `B = k + c₀`: `[k]G`. -/
theorem OneHyp.last {P : Point C} {nc t s c0 : Nat} {ord : List Nat} (H : OneHyp C P nc t s c0 ord) {k : Nat} (hk : k < C.n) (hN1 : 1 ≤ nc * t * s) :
    zmul (hAccN ord (k + c0) t s nc (nc * s)) P = mul k (G C) := by
  have ok := H.ok
  simp only [oneOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp, hnc⟩, hs⟩, -⟩, -⟩ := ok
  rw [hAccN_last hp _ _ _ hs hnc, hHi_zero, H.c0]
  exact hamb_final H.law H.onP H.dbl H.ordP hk H.N hN1 H.odd

/-- `[k]G` is not the point at infinity, for `1 ≤ k < n`. -/
theorem OneHyp.mul_ne {P : Point C} {nc t s c0 : Nat} {ord : List Nat} (H : OneHyp C P nc t s c0 ord) {k : Nat} (hk1 : 1 ≤ k) (hk : k < C.n) :
    mul k (G C) ≠ .infinity := fun hi => by
  have hG : onCurve C (G C) = true := by rw [← H.dbl]; exact H.law.onCurve_add H.onP H.onP
  have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have hd := H.law.zmul_dvd hG H.ordG H.n0 H.cop (((zmul_natCast k _).trans hi).trans e.symm)
  rw [Int.sub_zero] at hd
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hd)
  omega

end VG.Proof.Weierstrass
