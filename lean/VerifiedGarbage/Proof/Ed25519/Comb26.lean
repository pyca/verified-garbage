module

public import VerifiedGarbage.Impl.Ed25519.Comb26Table
public import VerifiedGarbage.Proof.Ed25519.WindowConstants
public import VerifiedGarbage.Proof.Ed25519.CombDigits
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The comb of 26 tables of sixteen entries: its tables and its digits

Each entry is turned back into affine `(x, y)` (`uncache`, which the kernel
checks inverts the caching) and `checkTables` walks the tables once: within
table `j`, each entry is the previous one plus the first, with the
specification's addition, compared projectively; the first entry of table `j +
1` is `[1024]` of table `j`'s, with the specification's `pointMul`. `combG` and
`combStart b` are compared with `pointMul` of the base point, and `[32]` of the
start with `[W b]B` (`combStart_32`), `W b = 33 G + 32^51 (b - 16)`: the start is
`W b / 32` modulo the group's order.

The scalar's radix-32 digits `n_i` (`nib`), from its bits (`digit_bits`), offset by 16, sum to
the scalar from the start (`combValS_sum`): `G' + Σ_{j < 25} d_{2j+1} 1024^j`, doubled five
times, plus `Σ_{j < 26} d_{2j} 1024^j`. x86-64's and AArch64's combs share these facts.
-/

@[expose] public section

namespace VG.Proof.Ed25519.Comb26

open VG.Spec.Ed25519 VG.Impl.Ed25519.Comb26 VG.Proof.Ed25519 Edwards
open Spec.X25519 (Fe)

/-- `1/2`. -/
def half : Fe := ⟨(Spec.X25519.P + 1) / 2, by decide⟩

/-- The affine `(x, y)` of a cached entry `[y - x, y + x, 2dxy]` with `Z = 1`. -/
def uncache (e : Fe × Fe × Fe) : Fe × Fe := ((e.2.1 - e.1) * half, (e.2.1 + e.1) * half)

/-- The entries `p`, `p + b`, `p + 2b`, …, each compared with `p`'s representative. -/
private def checkRow (b p : Point) : List (Fe × Fe) → Bool
  | [] => true
  | q :: qs => (q.1 * p.Z == p.X && q.2 * p.Z == p.Y && p.Z != 0) &&
      checkRow b (pointAdd (affPt q) b) qs

private theorem checkRow_ok (b p : Point) (c a : EPoint dZ) (hb : Rep b c) (h : Rep p a)
    (qs : List (Fe × Fe)) (hc : checkRow b p qs = true) (i : Nat) (hi : i < qs.length) :
    Rep (affPt (qs.getD i (0, 1))) (i • c + a) := by
  induction qs generalizing p a i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons q qs ih =>
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hrest⟩ := hc
    have hq : Rep (affPt q) a := by
      refine h.of_proj (show toZ 1 ≠ 0 by decide) ?_ ?_
        (by show toZ (q.1 * q.2) * toZ 1 = toZ q.1 * toZ q.2; rw [toZ_mul, toZ_one, mul_one])
      · show toZ q.1 * toZ p.Z = toZ p.X * toZ 1
        rw [toZ_one, mul_one, ← toZ_mul, hx]
      · show toZ q.2 * toZ p.Z = toZ p.Y * toZ 1
        rw [toZ_one, mul_one, ← toZ_mul, hy]
    cases i with
    | zero => simpa using hq
    | succ i =>
      have := ih _ _ (pointAdd_rep hq hb) hrest i (by simp only [List.length_cons] at hi; omega_using [hi])
      rw [List.getD_cons_succ]
      convert this using 1
      rw [succ_nsmul, add_assoc, add_comm c a]

/-- Each table checked from the representative `b` of its first entry. -/
private def checkTables (b : Point) : List (List (Fe × Fe)) → Bool
  | [] => true
  | row :: rows => checkRow b b row && checkTables (pointMul 1024 b) rows

private theorem checkTables_ok (b : Point) (c : EPoint dZ) (hb : Rep b c)
    (rows : List (List (Fe × Fe))) (hc : checkTables b rows = true) (j : Nat) (hj : j < rows.length)
    (k : Nat) (hk : k < (rows.getD j []).length) :
    Rep (affPt ((rows.getD j []).getD k (0, 1))) ((k + 1) • ((1024 ^ j) • c)) := by
  induction rows generalizing b c j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons row rows ih =>
    simp only [checkTables, Bool.and_eq_true] at hc
    cases j with
    | zero =>
      rw [List.getD_cons_zero] at hk ⊢
      have := checkRow_ok b b c c hb hb row hc.1 k hk
      rw [pow_zero, one_nsmul, succ_nsmul]
      exact this
    | succ j =>
      rw [List.getD_cons_succ] at hk ⊢
      have := ih (pointMul 1024 b) ((1024 : Nat) • c) (pointMul_rep 1024 hb) hc.2 j
        (by simp only [List.length_cons] at hj; omega_using [hj]) hk
      rw [smul_smul, smul_smul] at this
      rw [smul_smul, pow_succ, ← Nat.mul_assoc]
      exact this

private theorem tables_length :
    combTable.length = 26 ∧ combTable.all (fun row => row.length == 16) = true := by decide +kernel

private theorem tables_check :
    checkTables basePoint (combTable.map (·.map uncache)) = true := by decide +kernel

/-- The caching of `affPt (uncache e)`. -/
private def recache (e : Fe × Fe × Fe) : Fe × Fe × Fe :=
  ((uncache e).2 - (uncache e).1, (uncache e).2 + (uncache e).1,
    (uncache e).1 * (uncache e).2 * 2 * d)

private theorem tables_cached :
    combTable.all (fun row => row.all fun e => decide (recache e = e)) = true := by decide +kernel

private theorem getD_map' {α β : Type} (l : List α) (f : α → β) (n : Nat) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]

private theorem uncache_default : uncache (1, 1, 0) = (0, 1) := by decide

theorem combCached_ok (j k : Nat) (hj : j < 26) (hk : k < 17) :
    ∃ q, combCached j k = cache q ∧ q.Z = 1 ∧ Rep q ((k * 1024 ^ j) • baseAff) := by
  cases k with
  | zero =>
    refine ⟨identity, ?_, rfl, ?_⟩
    · simp only [combCached, ↓reduceIte]; decide +kernel
    · rw [Nat.zero_mul, zero_smul]; exact identity_rep
  | succ k =>
    have hrow : (combTable.getD j []) ∈ combTable := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [tables_length.1]; exact hj)]
      exact List.getElem_mem _
    have hlen : (combTable.getD j []).length = 16 :=
      beq_iff_eq.mp (List.all_eq_true.mp tables_length.2 _ hrow)
    have hmem : (combTable.getD j []).getD k (1, 1, 0) ∈ combTable.getD j [] := by
      have hk' : k < (combTable.getD j []).length := by rw [hlen]; omega_using [hk]
      rw [List.getD_eq_getElem?_getD (l := combTable.getD j []), List.getElem?_eq_getElem hk']
      exact List.getElem_mem _
    have hre := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tables_cached _ hrow) _ hmem)
    refine ⟨affPt (uncache ((combTable.getD j []).getD k (1, 1, 0))), ?_, rfl, ?_⟩
    · simp only [combCached, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      generalize (combTable.getD j []).getD k (1, 1, 0) = e at hre
      obtain ⟨a, b, c⟩ := e
      simp only [recache, Prod.mk.injEq] at hre
      simp only [cache, affPt, Point.mk.injEq]
      exact ⟨hre.1.symm, hre.2.1.symm, hre.2.2.symm, rfl⟩
    · have hgj : (combTable.map (·.map uncache)).getD j [] = (combTable.getD j []).map uncache := by
        rw [show ([] : List (Fe × Fe)) = ([] : List (Fe × Fe × Fe)).map uncache from rfl, getD_map']
      have hr := checkTables_ok basePoint baseAff basePoint_rep _ tables_check j
        (by rw [List.length_map, tables_length.1]; exact hj) k
        (by rw [hgj, List.length_map, hlen]; omega_using [hk])
      rw [hgj, ← uncache_default, getD_map', smul_smul] at hr
      exact hr

/-- The constant the comb's digits are offset by: `16 Σ_{j < 26} 1024^j`. -/
def combGVal : Nat := 16 * ((1024 ^ 26 - 1) / 1023)

private def combGCheck (p : Point) : Bool := combG.X * p.Z == p.X && combG.Y * p.Z == p.Y && p.Z != 0

private theorem combG_check : combGCheck (pointMul combGVal basePoint) = true := by decide +kernel

theorem combG_ok : Rep combG (combGVal • baseAff) := by
  have hp := pointMul_rep combGVal basePoint_rep
  have hc := combG_check
  simp only [combGCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hx, hy⟩, _⟩ := hc
  refine hp.of_proj (show toZ 1 ≠ 0 by decide) ?_ ?_ ?_
  · show toZ combG.X * toZ _ = toZ _ * toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hx]
  · show toZ combG.Y * toZ _ = toZ _ * toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hy]
  · show toZ (combGAff.1 * combGAff.2) * toZ 1 = toZ combGAff.1 * toZ combGAff.2
    rw [toZ_mul, toZ_one, mul_one]

/-- The multiple of `B` the comb starts at, for bit 255 `b`: `(W b) / 32` modulo the group's order
(`combStartW`), so that its five doublings give `[W b]B`. -/
def combStartVal (b : Bool) : Nat :=
  if b then 6361561354267875655831268833642632034291304792232850229338932348362443402247
  else 4552309959934810102337972192881883474083961281832216416222407598238800751623

/-- `33 G + 32 (b - 16) 1024^25`: the offset `33 G` of the digits, and `32^51` times the top
chunk's digit, `b - 16`. -/
def combStartW (b : Bool) : Nat := 33 * combGVal + 32 * (if b then 1 else 0) * 1024 ^ 25 - 512 * 1024 ^ 25

private def combStartCheck (b : Bool) (p : Point) : Bool :=
  (combStart b).X * p.Z == p.X && (combStart b).Y * p.Z == p.Y && p.Z != 0

private theorem combStart_check : ∀ b, combStartCheck b (pointMul (combStartVal b) basePoint) = true := by
  decide +kernel

theorem combStart_ok (b : Bool) : Rep (combStart b) (combStartVal b • baseAff) := by
  have hp := pointMul_rep (combStartVal b) basePoint_rep
  have hc := combStart_check b
  simp only [combStartCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hx, hy⟩, _⟩ := hc
  refine hp.of_proj (show toZ 1 ≠ 0 by decide) ?_ ?_ ?_
  · show toZ (combStart b).X * toZ _ = toZ _ * toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hx]
  · show toZ (combStart b).Y * toZ _ = toZ _ * toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hy]
  · show toZ ((combStartAff b).1 * (combStartAff b).2) * toZ 1 = toZ (combStartAff b).1 * toZ (combStartAff b).2
    rw [toZ_mul, toZ_one, mul_one]

private theorem combStart_32_check : ∀ b,
    pointEqual (pointMul (32 * combStartVal b) basePoint) (pointMul (combStartW b) basePoint) = true := by
  decide +kernel

/-- Five doublings of the start give `[W b]B`: `32 (combStartVal b) ≡ W b` modulo the group's
order. -/
theorem combStart_32 (b : Bool) : (32 * combStartVal b) • baseAff = (combStartW b) • baseAff := by
  have hp := pointMul_rep (32 * combStartVal b) basePoint_rep
  have hq := pointMul_rep (combStartW b) basePoint_rep
  have h := combStart_32_check b
  simp only [pointEqual, Bool.and_eq_true, beq_iff_eq] at h
  have e1 := congrArg toZ h.1
  have e2 := congrArg toZ h.2
  rw [toZ_mul, toZ_mul, hp.x, hq.x] at e1
  rw [toZ_mul, toZ_mul, hp.y, hq.y] at e2
  have hz := mul_ne_zero hp.z hq.z
  ext
  · exact mul_right_cancel₀ hz (by rw [← mul_assoc, e1, mul_assoc]; exact congrArg _ (mul_comm _ _))
  · exact mul_right_cancel₀ hz (by rw [← mul_assoc, e2, mul_assoc]; exact congrArg _ (mul_comm _ _))

/-! ## The digits -/

/-- The five low bits of `x`. -/
theorem bits5 (x : Nat) :
    x % 32 = ((((x / 16) % 2 * 2 + (x / 8) % 2) * 2 + (x / 4) % 2) * 2 + (x / 2) % 2) * 2 + x % 2 := by
  rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.mod_pow_succ,
    Nat.mod_pow_succ, Nat.mod_pow_succ]
  simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.reducePow]
  generalize x / 16 % 2 = a; generalize x / 8 % 2 = b; generalize x / 4 % 2 = c
  generalize x / 2 % 2 = d; generalize x % 2 = e
  omega_arith

theorem digit_bits (S i : Nat) :
    (S / 32 ^ i) % 32 = (((((S / 2 ^ (5 * i + 4)) % 2 * 2 + (S / 2 ^ (5 * i + 3)) % 2) * 2 +
      (S / 2 ^ (5 * i + 2)) % 2) * 2 + (S / 2 ^ (5 * i + 1)) % 2) * 2 + (S / 2 ^ (5 * i)) % 2) := by
  obtain h32 : 32 ^ i = 2 ^ (5 * i) := by rw [pow_mul]; rfl
  obtain e : ∀ t, S / 2 ^ (5 * i + t) = S / 32 ^ i / 2 ^ t := fun t => by
    rw [h32, Nat.div_div_eq_div_mul, ← pow_add]
  rw [e 4, e 3, e 2, e 1, ← Nat.add_zero (5 * i), e 0]
  simp only [pow_zero, Nat.div_one, Nat.reducePow]
  exact bits5 _

/-- The magnitude of the digit `n - 16`. -/
def mag (n : Nat) : Nat := if n < 16 then 16 - n else n - 16

/-- Digit `i` of `S` in radix 32. -/
def nib (S i : Nat) : Nat := (S / 32 ^ i) % 32

/-- `Σ_{j < c} n_{2j+1} 1024^j`. -/
def oddSum (S : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => oddSum S c + nib S (2 * c + 1) * 1024 ^ c

/-- `Σ_{j < c} n_{2j} 1024^j`. -/
def evenSum (S : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => evenSum S c + nib S (2 * c) * 1024 ^ c

theorem comb_partial (S : Nat) : ∀ n, 32 * oddSum S n + evenSum S n = S % 1024 ^ n
  | 0 => by simp [oddSum, evenSum, Nat.mod_one]
  | n + 1 => by
    obtain ih := comb_partial S n
    obtain h32 : 1024 ^ n = 32 ^ (2 * n) := by rw [pow_mul]; rfl
    obtain hd : S / 32 ^ (2 * n + 1) = S / 32 ^ (2 * n) / 32 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    obtain hm : S % 1024 ^ (n + 1) = S % 1024 ^ n + 1024 ^ n * (S / 1024 ^ n % 1024) := by
      rw [pow_succ, Nat.mod_mul]
    simp only [oddSum, evenSum, nib]
    rw [hm, ← ih, hd, h32]
    generalize S / 32 ^ (2 * n) = x
    generalize 32 ^ (2 * n) = y
    have : x % 1024 = x % 32 + 32 * (x / 32 % 32) := by omega_arith
    rw [this]; grind

/-- `Σ_{j < c} 1024^j`. -/
def geom : Nat → Nat
  | 0 => 0
  | c + 1 => geom c + 1024 ^ c

theorem combGVal_eq : combGVal = 16 * geom 26 := by decide

/-- The comb's digit `i`: `n_i - 16`, from `-16` to `15`. -/
def sdig (S i : Nat) : ℤ := (nib S i : ℤ) - 16

/-- `Σ_{j < c} d_{2j+1} 1024^j`. -/
def oddSumZ (S : Nat) : Nat → ℤ
  | 0 => 0
  | c + 1 => oddSumZ S c + sdig S (2 * c + 1) * 1024 ^ c

/-- `Σ_{j < c} d_{2j} 1024^j`. -/
def evenSumZ (S : Nat) : Nat → ℤ
  | 0 => 0
  | c + 1 => evenSumZ S c + sdig S (2 * c) * 1024 ^ c

theorem oddSumZ_eq (S : Nat) : ∀ c, oddSumZ S c = oddSum S c - 16 * geom c
  | 0 => rfl
  | c + 1 => by
    simp only [oddSumZ, oddSum, geom, oddSumZ_eq S c, sdig]
    push_cast; grind

theorem evenSumZ_eq (S : Nat) : ∀ c, evenSumZ S c = evenSum S c - 16 * geom c
  | 0 => rfl
  | c + 1 => by
    simp only [evenSumZ, evenSum, geom, evenSumZ_eq S c, sdig]
    push_cast; grind

/-- The accumulator's multiple of `B` after `c` steps. -/
def combVal (S c : Nat) : ℤ :=
  if c ≤ 26 then combGVal + oddSumZ S c else 32 * (combGVal + oddSumZ S 26) + combGVal + evenSumZ S (c - 26)

theorem comb_sum {S : Nat} (hS : S < 2 ^ 256) : combVal S 52 = S := by
  simp only [combVal, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl, oddSumZ_eq,
    evenSumZ_eq, combGVal_eq]
  obtain h := comb_partial S 26
  rw [Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 256 < 1024 ^ 26 := by decide
                           omega_arith)] at h
  obtain h' : (32 * oddSum S 26 + evenSum S 26 : ℤ) = S := by exact_mod_cast h
  push_cast
  omega_arith

/-- Bit 255 of `S`, which the comb's start holds (`combStart`). -/
def topBit (S : Nat) : Bool := decide ((S / 2 ^ 255) % 2 = 1)

/-- The top chunk is the top bit. -/
theorem nib_51 {S : Nat} (hS : S < 2 ^ 256) : (nib S 51 : ℤ) = if topBit S then 1 else 0 := by
  obtain h : S / 32 ^ 51 = S / 2 ^ 255 := by rw [show (32 : Nat) ^ 51 = 2 ^ 255 from rfl]
  obtain hlt : S / 2 ^ 255 < 2 := by omega_arith
  obtain hmod : S / 2 ^ 255 % 32 = S / 2 ^ 255 := Nat.mod_eq_of_lt (by omega_arith)
  by_cases hb : S / 2 ^ 255 % 2 = 1
  · simp only [nib, topBit, h, hmod, hb, decide_true, ↓reduceIte]
    rw [show S / 2 ^ 255 = 1 by omega_arith]; rfl
  · simp only [nib, topBit, h, hmod, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show S / 2 ^ 255 = 0 by omega_arith]; rfl

/-- The accumulator's multiple of `B` after `c` steps, from the start for the top chunk
(`combStart`), for which five doublings make up for the digits' offset (`combStart_32`); step
25, the top chunk's, adds nothing. -/
def combValS (S c : Nat) : ℤ :=
  if c ≤ 26 then combStartVal (topBit S) + oddSumZ S (min c 25)
  else 32 * (combStartVal (topBit S) + oddSumZ S 25) + evenSumZ S (c - 26)

theorem combValS_sum {S : Nat} (hS : S < 2 ^ 256) : combValS S 52 • baseAff = (S : ℤ) • baseAff := by
  obtain hW : ∀ b : Bool, combStartW b + 512 * 1024 ^ 25 = 33 * combGVal + 32 * (if b then 1 else 0) * 1024 ^ 25 := by
    decide +kernel
  obtain hW' : ((combStartW (topBit S) : Nat) : ℤ) + 512 * 1024 ^ 25 =
      33 * combGVal + 32 * (if topBit S then 1 else 0) * 1024 ^ 25 := by
    have := congrArg (fun n : Nat => (n : ℤ)) (hW (topBit S))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [this]; split <;> simp
  obtain e : combValS S 52 = (S : ℤ) + ((32 * combStartVal (topBit S) : Nat) : ℤ) -
      ((combStartW (topBit S) : Nat) : ℤ) := by
    obtain h := comb_sum hS
    obtain h51 := nib_51 hS
    have ho : oddSumZ S 26 = oddSumZ S 25 + sdig S 51 * 1024 ^ 25 := rfl
    simp only [combVal, combValS, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl,
      ho, sdig] at h ⊢
    rw [h51] at h
    revert h hW'
    generalize (if topBit S then (1 : ℤ) else 0) = t
    intro h hW'
    push_cast at h hW' ⊢
    omega_arith
  rw [e, sub_smul, add_smul]
  simp only [natCast_zsmul]
  rw [combStart_32, add_sub_cancel_right]

/-- Step 25, the top chunk's, keeps the value. -/
theorem combValS_25 (S : Nat) : combValS S 25 = combValS S 26 := by
  simp only [combValS, show (25 : Nat) ≤ 26 by decide, le_refl, ↓reduceIte, show min 25 25 = 25 from rfl,
    show min 26 25 = 25 from rfl]

/-- Entry `mag n` of table `j`, negated for a digit `n - 16 < 0`, represents `[(n - 16) 1024^j]B`,
with `Z = 1`. -/
theorem combEntry_ok (j n : Nat) (hj : j < 26) (hn : n < 32) :
    ∃ q, (if n < 16 then negCached (combCached j (mag n)) else combCached j (mag n)) = cache q ∧
      q.Z = 1 ∧ Rep q ((((n : ℤ) - 16) * 1024 ^ j) • baseAff) := by
  obtain ⟨q₀, hq₀, hz, hr⟩ := combCached_ok j (mag n) hj (by unfold mag; split <;> omega_arith)
  by_cases hlt : n < 16
  · refine ⟨negPoint q₀, by simp only [hlt, ↓reduceIte]; rw [hq₀, negCached_cache], hz, ?_⟩
    have e : ((n : ℤ) - 16) * 1024 ^ j = -(((mag n * 1024 ^ j : Nat) : ℤ)) := by
      simp only [mag, hlt, ↓reduceIte]; push_cast [Nat.cast_sub (by omega_arith : n ≤ 16)]; rw [← Int.neg_mul, Int.neg_sub]
    rw [e, neg_smul, natCast_zsmul]
    exact hr.neg
  · refine ⟨q₀, by simp only [hlt, ↓reduceIte]; exact hq₀, hz, ?_⟩
    have e : ((n : ℤ) - 16) * 1024 ^ j = (((mag n * 1024 ^ j : Nat) : ℤ)) := by
      simp only [mag, hlt, ↓reduceIte]; push_cast [Nat.cast_sub (by omega_arith : 16 ≤ n)]; rfl
    rw [e, natCast_zsmul]
    exact hr

end VG.Proof.Ed25519.Comb26
