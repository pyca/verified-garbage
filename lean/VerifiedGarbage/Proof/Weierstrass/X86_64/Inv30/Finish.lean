module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import VerifiedGarbage.Proof.Framework.PowLit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

-- separate module: the start's and the end's arithmetic of limbs and words, apart from the machine's steps.

/-!
# The P-384 AVX2 inversion on x86-64: the end, as integers

The end of the inversion (`Impl.Weierstrass.X86_64.Inv30.finish`): `d`,
negated if `f = -1`, plus `32 m`, is reduced by `2^64` and then by `2^11`
(`redc`: `w + q m` for `q = w (-1/m) mod 2^k` is divisible by `2^k`, and its
quotient is `w 2^-k` modulo `m`, below `w / 2^k + m`), and the result less `m`
if it is at least `m`. For `|d| < 19 m` the value is positive and below
`51 m`, so after the reductions it is below `2 m`, and the end leaves the
residue of `±d 2^-75` in `[0, m)` (`finish_val`).

Before that, `d`'s thirteen limbs are added into seven words
(`Impl.Weierstrass.X86_64.Inv30.limbToWord`, here `wpiece` and `wordUpTo`):
each limb's pieces, at their words' places, are the limb at its own
(`limb_words`, and `top_words` for the signed top limb modulo `2^448`), and
words `0 … 5` do not overflow, so the words hold the limbs' value modulo
`2^448` (`words_val`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

/-- One Montgomery reduction by `2^k`: `q = w mi mod 2^k`, for `mi m = -1 mod 2^k`. -/
def redcQ (k : Nat) (mi w : Int) : Int := w * mi % 2 ^ k

theorem redc_dvd {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) :
    (w + redcQ k mi w * m) % 2 ^ k = 0 := by
  have h : w + redcQ k mi w * m ≡ w + w * mi * m [ZMOD 2 ^ k] :=
    ((Int.mod_modEq (w * mi) _).mul_right m).add_left w
  rw [mul_assoc] at h
  have h2 : w + w * (mi * m) ≡ w + w * -1 [ZMOD 2 ^ k] := (hmi.mul_left w).add_left w
  have := h.trans h2
  rw [show w + w * -1 = 0 by ring] at this
  exact this

/-- The quotient is `w 2^-k` modulo `m`: `r 2^k = w + q m`. -/
theorem redc_mul {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) :
    (w + redcQ k mi w * m) / 2 ^ k * 2 ^ k = w + redcQ k mi w * m :=
  Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (redc_dvd hmi))

/-- And it is below `w / 2^k + m`, for `0 ≤ w` and `0 < m`. -/
theorem redc_lt {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) (hm : 0 < m) (hw : 0 ≤ w) :
    0 ≤ (w + redcQ k mi w * m) / 2 ^ k ∧ (w + redcQ k mi w * m) / 2 ^ k * 2 ^ k < w + 2 ^ k * m := by
  have hq0 : 0 ≤ redcQ k mi w := Int.emod_nonneg _ (by positivity)
  have hq1 : redcQ k mi w < 2 ^ k := Int.emod_lt_of_pos _ (by positivity)
  rw [redc_mul hmi]
  refine ⟨Int.ediv_nonneg (by nlinarith) (by positivity), ?_⟩
  nlinarith

/-- The end's value: for `|d| < 19 m`, `v = d + 32 m` is positive and below `51 m`; its reductions by `2^64`
and `2^11` are below `2 m`, and their product by `2^75` is `v` modulo `m`. -/
theorem finish_val {m mi d v r₁ r₂ : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ 64]) (hm : 0 < m)
    (hd : -(19 * m) < d ∧ d < 19 * m) (hv : v = d + 32 * m)
    (h₁ : r₁ = (v + redcQ 64 mi v * m) / 2 ^ 64) (h₂ : r₂ = (r₁ + redcQ 11 mi r₁ * m) / 2 ^ 11) :
    0 ≤ r₂ ∧ r₂ < 2 * m ∧ r₂ * 2 ^ 75 ≡ v [ZMOD m] := by
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hv2 : v < 51 * m := by rw [hv]; linarith
  have hmi11 : mi * m ≡ -1 [ZMOD 2 ^ 11] :=
    hmi.of_dvd (show (2 : Int) ^ 11 ∣ 2 ^ 64 from pow_dvd_pow 2 (by norm_num))
  obtain ⟨h1a, h1b⟩ := redc_lt hmi hm hv0
  rw [← h₁] at h1a h1b
  obtain ⟨h2a, h2b⟩ := redc_lt hmi11 hm h1a
  rw [← h₂] at h2a h2b
  have r1lt : r₁ < 2 * m := by nlinarith
  refine ⟨h2a, by nlinarith, ?_⟩
  have e1 := redc_mul (w := v) hmi
  have e2 := redc_mul (w := r₁) hmi11
  rw [← h₁] at e1
  rw [← h₂] at e2
  have : r₂ * 2 ^ 75 = v + (redcQ 64 mi v + redcQ 11 mi r₁ * 2 ^ 64) * m := by
    have : r₂ * 2 ^ 75 = (r₂ * 2 ^ 11) * 2 ^ 64 := by ring
    rw [this, e2, add_mul, e1]; ring
  rw [this]
  exact (Int.modEq_iff_dvd.mpr ⟨redcQ 64 mi v + redcQ 11 mi r₁ * 2 ^ 64, by ring⟩).symm

/-! ## The limbs into words -/

open Finset

/-- What limb `j` (a word holding it, the top one by its low 32 bits) adds
into word `i`, as `Impl.Weierstrass.X86_64.Inv30.limbToWord` computes it. -/
def wpiece (a : BitVec 64) (j i : Nat) : BitVec 64 :=
  let sh : Int := 30 * j - 64 * i
  let top := j = 12
  if 64 ≤ sh ∨ (if top then sh ≤ -64 else sh ≤ -30) then 0
  else
    let a' := if top then (a <<< 32).sshiftRight 32 else a
    if 0 < sh then a' <<< sh.toNat
    else if sh < 0 then (if top then a'.sshiftRight (-sh).toNat else a' >>> (-sh).toNat) else a'

private theorem tn_shl {n : Nat} (hn : n < 2 ^ 30) (s : Nat) (hs : s ≤ 34) :
    (BitVec.ofNat 64 n <<< s).toNat = n * 2 ^ s := by
  have h1 : n * 2 ^ s < 2 ^ 64 :=
    calc n * 2 ^ s < 2 ^ 30 * 2 ^ 34 :=
          Nat.mul_lt_mul_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hs) (by positivity)
      _ = 2 ^ 64 := by norm_num
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1]

private theorem tn_str {n : Nat} (hn : n < 2 ^ 64) (s r : Nat) (hsr : s + r = 64) :
    (BitVec.ofNat 64 n <<< s).toNat + (BitVec.ofNat 64 n >>> r).toNat * 2 ^ 64 = n * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have h : n * 2 ^ s / 2 ^ 64 = n / 2 ^ r := by
    rw [← hsr, Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_div_mul_right n (2 ^ r) (Nat.two_pow_pos s)
  rw [← h]
  exact Nat.mod_add_div' (n * 2 ^ s) (2 ^ 64)

/-- Limb `j < 12`, of 30 bits, into the words: its pieces at their words' places are the limb at its. -/
theorem limb_words {n : Nat} (hn : n < 2 ^ 30) (j : Nat) (hj : j < 12) :
    ∑ i ∈ range 7, (wpiece (BitVec.ofNat 64 n) j i).toNat * 2 ^ (64 * i) = n * 2 ^ (30 * j) := by
  have h64 : n < 2 ^ 64 := by omega
  have s2 := tn_str h64 60 4 rfl
  have s4 := tn_str h64 56 8 rfl
  have s6 := tn_str h64 52 12 rfl
  have s8 := tn_str h64 48 16 rfl
  have s10 := tn_str h64 44 20 rfl
  have tn0 : (0 : BitVec 64).toNat = 0 := rfl
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp only [sum_range_succ, sum_range_zero, wpiece, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.reduceMul,
      Int.reduceSub, Int.reduceLE, Int.reduceLT, Int.reduceNeg, Int.reduceToNat, Nat.reduceMul, Nat.reduceEqDiff,
      ↓reduceIte, or_false, or_true, tn0, tn_shl hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.reduceLeDiff,
      zero_mul, zero_add, add_zero, pow_zero, mul_one, -Nat.reducePow]
    all_goals
      generalize (2 : Nat) = t at *
      first
        | ring1
        | linear_combination (s2)
        | linear_combination (t ^ 64 * s4)
        | linear_combination (t ^ 128 * s6)
        | linear_combination (t ^ 192 * s8)
        | linear_combination (t ^ 256 * s10)

private theorem tn_toInt (b : BitVec 64) : (b.toNat : Int) ≡ b.toInt [ZMOD 2 ^ 64] := by
  show _ % _ = _ % _
  rw [BitVec.toInt_eq_toNat_bmod, show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by norm_num, Int.bmod_emod]

/-- The top limb as the code sign-extends it: the low 32 bits of `a`, signed. -/
private theorem sext_toInt {a : BitVec 64} {X : Int} (hX : (a.toNat : Int) % 2 ^ 32 = X % 2 ^ 32)
    (hS : -2 ^ 31 ≤ X ∧ X < 2 ^ 31) : ((a <<< 32).sshiftRight 32).toInt = X := by
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_shiftLeft, Int.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e1 : (((a.toNat * 2 ^ 32 : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) = X * 2 ^ 32 % ((2 ^ 64 : Nat) : Int) := by
    have h64 : ((2 ^ 64 : Nat) : Int) = 2 ^ 32 * 2 ^ 32 := by norm_num
    rw [h64, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm _ ((2 : Int) ^ 32), mul_comm X,
      Int.mul_emod_mul_of_pos _ _ (by norm_num), Int.mul_emod_mul_of_pos _ _ (by norm_num), hX]
  rw [← Int.emod_bmod, e1, Int.emod_bmod, Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega),
    Nat.cast_pow, Nat.cast_ofNat, Int.mul_ediv_cancel _ (by norm_num)]

/-- The top limb, the low 32 bits of `a` signed, into the words: its pieces at their places are it at its, modulo `2^448`. -/
theorem top_words {a : BitVec 64} {X : Int} (hX : (a.toNat : Int) % 2 ^ 32 = X % 2 ^ 32)
    (hS : -2 ^ 31 ≤ X ∧ X < 2 ^ 31) :
    ∑ i ∈ range 7, ((wpiece a 12 i).toNat : Int) * 2 ^ (64 * i) ≡ X * 2 ^ 360 [ZMOD 2 ^ 448] := by
  have tn0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [sum_range_succ, sum_range_zero, wpiece, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.reduceMul,
    Int.reduceSub, Int.reduceLE, Int.reduceLT, Int.reduceNeg, Int.reduceToNat, Nat.reduceMul, ↓reduceIte, or_false,
    tn0, Nat.cast_zero, zero_mul, zero_add, -Nat.reducePow, -Int.reducePow]
  generalize hs : (a <<< 32).sshiftRight 32 = sx
  have hx : sx.toInt = X := hs ▸ sext_toInt hX hS
  have p5 : ((sx <<< 40).toNat : Int) = 2 ^ 40 * (X % 2 ^ 24) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Int.natCast_emod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
    have e := ((tn_toInt sx).trans (by rw [hx])).mul_right ((2 : Int) ^ 40)
    rw [e, show (2 : Int) ^ 64 = 2 ^ 40 * 2 ^ 24 by norm_num, mul_comm X, Int.mul_emod_mul_of_pos _ _ (by norm_num)]
  have p6 : ((sx.sshiftRight 24).toNat : Int) ≡ X / 2 ^ 24 [ZMOD 2 ^ 64] := by
    refine (tn_toInt _).trans ?_
    rw [BitVec.toInt_sshiftRight, hx, Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat]
  have p6' := p6.mul_right' (c := (2 : Int) ^ 384)
  rw [← pow_add, show 64 + 384 = 448 from rfl] at p6'
  rw [p5]
  have hd := Int.mul_ediv_add_emod X (2 ^ 24)
  refine (Int.ModEq.add_left _ p6').trans ?_
  show _ % _ = _ % _
  congr 1
  generalize X / 2 ^ 24 = q at hd
  generalize X % 2 ^ 24 = r at hd
  rw [← hd]
  generalize (2 : Int) = t
  ring

/-- Word `i` as the code makes it: the pieces of limbs `0 … k - 1` added into it, from zero. -/
def wordUpTo (a : Nat → BitVec 64) (i : Nat) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => wordUpTo a i k + wpiece (a k) k i

private theorem toNat_word (a : Nat → BitVec 64) (i k : Nat)
    (h : ∑ j ∈ range k, (wpiece (a j) j i).toNat < 2 ^ 64) :
    (wordUpTo a i k).toNat = ∑ j ∈ range k, (wpiece (a j) j i).toNat := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ] at h ⊢
    rw [wordUpTo, BitVec.toNat_add, ih (by omega), Nat.mod_eq_of_lt h]

private theorem toNat_word_mod (a : Nat → BitVec 64) (i k : Nat) :
    ((wordUpTo a i k).toNat : Int) ≡ ∑ j ∈ range k, ((wpiece (a j) j i).toNat : Int) [ZMOD 2 ^ 64] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordUpTo, sum_range_succ, BitVec.toNat_add, Int.natCast_emod, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat]
    exact (Int.mod_modEq _ _).trans (ih.add_right _)

/-- Words `0 … 5` do not overflow: the pieces added into each are below `2^64`. -/
private theorem word_lt {a : Nat → BitVec 64} {n : Nat → Nat}
    (hn : ∀ j < 12, a j = BitVec.ofNat 64 (n j) ∧ n j < 2 ^ 30) (i : Nat) (hi : i < 6) :
    ∑ j ∈ range 13, (wpiece (a j) j i).toNat < 2 ^ 64 := by
  obtain ⟨e0, b0⟩ := hn 0 (by omega); obtain ⟨e1, b1⟩ := hn 1 (by omega); obtain ⟨e2, b2⟩ := hn 2 (by omega)
  obtain ⟨e3, b3⟩ := hn 3 (by omega); obtain ⟨e4, b4⟩ := hn 4 (by omega); obtain ⟨e5, b5⟩ := hn 5 (by omega)
  obtain ⟨e6, b6⟩ := hn 6 (by omega); obtain ⟨e7, b7⟩ := hn 7 (by omega); obtain ⟨e8, b8⟩ := hn 8 (by omega)
  obtain ⟨e9, b9⟩ := hn 9 (by omega); obtain ⟨e10, b10⟩ := hn 10 (by omega)
  obtain ⟨e11, b11⟩ := hn 11 (by omega)
  have tn0 : (0 : BitVec 64).toNat = 0 := rfl
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp only [sum_range_succ, sum_range_zero, wpiece, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.reduceMul,
      Int.reduceSub, Int.reduceLE, Int.reduceLT, Int.reduceNeg, Int.reduceToNat, Nat.reduceEqDiff,
      ↓reduceIte, or_false, or_true, tn0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, BitVec.toNat_ofNat,
      BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, zero_add,
      add_zero]
    omega

/-- The limbs into the words: limbs `0 … 11` of 30 bits and the top one, the low 32 bits of `a 12`
signed, make words whose value is the limbs' modulo `2^448`. -/
theorem words_val {a : Nat → BitVec 64} {n : Nat → Nat} {X : Int}
    (hn : ∀ j < 12, a j = BitVec.ofNat 64 (n j) ∧ n j < 2 ^ 30)
    (hX : ((a 12).toNat : Int) % 2 ^ 32 = X % 2 ^ 32) (hS : -2 ^ 31 ≤ X ∧ X < 2 ^ 31) :
    ∑ i ∈ range 7, ((wordUpTo a i 13).toNat : Int) * 2 ^ (64 * i) ≡
      ∑ j ∈ range 12, (n j : Int) * 2 ^ (30 * j) + X * 2 ^ 360 [ZMOD 2 ^ 448] := by
  have hw : ∀ i ∈ range 7, ((wordUpTo a i 13).toNat : Int) * 2 ^ (64 * i) ≡
      (∑ j ∈ range 13, ((wpiece (a j) j i).toNat : Int)) * 2 ^ (64 * i) [ZMOD 2 ^ 448] := by
    intro i hi
    rcases Nat.lt_or_ge i 6 with h6 | h6
    · rw [toNat_word a i 13 (word_lt hn i h6), Nat.cast_sum]
    · rw [show i = 6 by simp only [mem_range] at hi; omega]
      have e := (toNat_word_mod a 6 13).mul_right' (c := (2 : Int) ^ (64 * 6))
      rwa [← pow_add] at e
  have hs : (∑ i ∈ range 7, ((wordUpTo a i 13).toNat : Int) * 2 ^ (64 * i)) % 2 ^ 448 =
      (∑ i ∈ range 7, (∑ j ∈ range 13, ((wpiece (a j) j i).toNat : Int)) * 2 ^ (64 * i)) % 2 ^ 448 := by
    rw [sum_int_mod, sum_int_mod (range 7) (2 ^ 448) (fun i => (∑ j ∈ range 13, _) * _)]
    exact congrArg (· % _) (sum_congr rfl hw)
  refine hs.trans ?_
  simp only [sum_mul]
  rw [sum_comm, sum_range_succ]
  refine Int.ModEq.add ?_ ?_
  · show _ % _ = _ % _
    refine congrArg (· % _) (sum_congr rfl fun j hj => ?_)
    have hj' : j < 12 := mem_range.mp hj
    rw [(hn j hj').1]
    exact_mod_cast limb_words (hn j hj').2 j hj'
  · exact top_words hX hS

/-! ## Words into limbs -/

/-- Limb `j` of the six words `w` as the start computes it in each lane
(`Impl.Weierstrass.X86_64.Inv30.limbLanes`): bits `30 j …` of word `i` and,
if the limb reaches it, of word `i + 1`; its low 30 bits. -/
def limbOf (w : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  let i := 30 * j / 64
  let sh := 30 * j % 64
  if sh = 0 then w i &&& 0x3fffffff
  else ((if i + 1 < 6 ∧ 34 < sh then w i >>> sh ||| w (i + 1) <<< (64 - sh) else w i >>> sh) &&& 0x3fffffff)

/-- Bits `64 i + sh …` of `L + 2^(64 i) (w₀ + 2^64 (w₁ + 2^64 R))`, `L < 2^(64 i)`, modulo `2^30`. -/
theorem digit (i sh : Nat) (hsh : sh < 64) {L : Nat} (hL : L < 2 ^ (64 * i)) (w₀ w₁ R : Nat) :
    (L + 2 ^ (64 * i) * (w₀ + 2 ^ 64 * (w₁ + 2 ^ 64 * R))) / 2 ^ (64 * i + sh) % 2 ^ 30 =
      (w₀ / 2 ^ sh + w₁ * 2 ^ (64 - sh)) % 2 ^ 30 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hL, Nat.zero_add]
  have e : w₀ + 2 ^ 64 * (w₁ + 2 ^ 64 * R) = w₀ + 2 ^ sh * (w₁ * 2 ^ (64 - sh) + 2 ^ 30 * (2 ^ (98 - sh) * R)) := by
    have h1 : (2 : Nat) ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ sh * (2 ^ 30 * 2 ^ (98 - sh)) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_add, ← Nat.mul_assoc, h2, h1]
    ring
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem tn_mask (a : BitVec 64) : (a &&& 0x3fffffff).toNat = a.toNat % 2 ^ 30 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 30

private theorem tn_or (a b : BitVec 64) {sh : Nat} (h0 : 0 < sh) (h64 : sh < 64) :
    (a >>> sh ||| b <<< (64 - sh)).toNat = a.toNat / 2 ^ sh + b.toNat % 2 ^ sh * 2 ^ (64 - sh) := by
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hp : (2 : Nat) ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp, Nat.mul_mod_mul_right, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.div_lt_of_lt_mul (by rw [← hp]; exact a.isLt)), Nat.shiftLeft_eq,
    Nat.add_comm]

private theorem mod_or (x : Nat) {sh : Nat} (h64 : sh + (64 - sh) = 64) (y : Nat) :
    (y + x % 2 ^ sh * 2 ^ (64 - sh)) % 2 ^ 30 = (y + x * 2 ^ (64 - sh)) % 2 ^ 30 := by
  have e : x * 2 ^ (64 - sh) = x % 2 ^ sh * 2 ^ (64 - sh) + 2 ^ 30 * (2 ^ 34 * (x / 2 ^ sh)) := by
    have : (2 : Nat) ^ 30 * 2 ^ 34 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add, ← Nat.pow_add, h64]
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ sh)]
    rw [Nat.add_mul, ← Nat.mul_assoc, this]; ring
  rw [e, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem mod_hi (y x : Nat) {n : Nat} (hn : 30 ≤ n) : y % 2 ^ 30 = (y + x * 2 ^ n) % 2 ^ 30 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 30 := ⟨n - 30, by omega⟩
  rw [show x * 2 ^ (m + 30) = 2 ^ 30 * (x * 2 ^ m) by rw [Nat.pow_add]; ring, Nat.add_mul_mod_self_left]

private theorem sum_lt (x : Nat → Nat) (hx : ∀ k, x k < 2 ^ 64) :
    ∀ n, ∑ k ∈ range n, x k * (2 ^ 64) ^ k < (2 ^ 64) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, Nat.pow_succ]
    have h := sum_lt x hx n
    have := hx n
    calc ∑ k ∈ range n, x k * (2 ^ 64) ^ k + x n * (2 ^ 64) ^ n < (2 ^ 64) ^ n + x n * (2 ^ 64) ^ n :=
          Nat.add_lt_add_right h _
      _ = (x n + 1) * (2 ^ 64) ^ n := by ring
      _ ≤ 2 ^ 64 * (2 ^ 64) ^ n := Nat.mul_le_mul_right _ this
      _ = (2 ^ 64) ^ n * 2 ^ 64 := Nat.mul_comm _ _

/-- The six words' value, split at word `i`: the words below, word `i`, word `i + 1`, the rest. -/
private theorem digit' (x : Nat → Nat) (hx : ∀ k, x k < 2 ^ 64) (i sh : Nat) (hsh : sh < 64) (y R : Nat)
    (hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k =
      ∑ k ∈ range i, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ i * (x i + 2 ^ 64 * (y + 2 ^ 64 * R))) :
    (∑ k ∈ range 6, x k * (2 ^ 64) ^ k) / 2 ^ (64 * i + sh) % 2 ^ 30 =
      (x i / 2 ^ sh + y * 2 ^ (64 - sh)) % 2 ^ 30 := by
  rw [hV, ← Nat.pow_mul]
  exact digit i sh hsh (by rw [Nat.pow_mul]; exact sum_lt x hx i) _ _ _

set_option linter.unusedSimpArgs false in
/-- Limb `j` of the start, of the six words: digit `j` of their value in base `2^30`. -/
theorem limb_val (w : Nat → BitVec 64) {j : Nat} (hj : j < 13) :
    (limbOf w j).toNat = (∑ k ∈ range 6, (w k).toNat * (2 ^ 64) ^ k) / 2 ^ (30 * j) % 2 ^ 30 := by
  generalize hxd : (fun k => (w k).toNat) = x
  have hx : ∀ k, x k < 2 ^ 64 := fun k => by rw [← hxd]; exact (w k).isLt
  have ex : ∀ k, (w k).toNat = x k := fun k => by rw [← hxd]
  simp only [ex]
  match j, hj with
  | 0, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 0, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 0 * (x 0 + 2 ^ 64 * (x (0 + 1) + 2 ^ 64 * (x 2 + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5))))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 0 = 64 * 0 + 0 from rfl, digit' x hx 0 0 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, ex, Nat.pow_zero, Nat.div_one]; exact mod_hi _ _ (n := 64 - 0) (by decide)
  | 1, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 0, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 0 * (x 0 + 2 ^ 64 * (x (0 + 1) + 2 ^ 64 * (x 2 + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5))))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 1 = 64 * 0 + 30 from rfl, digit' x hx 0 30 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]; exact mod_hi _ _ (n := 64 - 30) (by decide)
  | 2, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 0, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 0 * (x 0 + 2 ^ 64 * (x (0 + 1) + 2 ^ 64 * (x 2 + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5))))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 2 = 64 * 0 + 60 from rfl, digit' x hx 0 60 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, tn_or _ _ (by decide) (by decide), ex, ex]; exact mod_or _ (sh := 60) (by decide) _
  | 3, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 1, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 1 * (x 1 + 2 ^ 64 * (x (1 + 1) + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5)))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 3 = 64 * 1 + 26 from rfl, digit' x hx 1 26 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]; exact mod_hi _ _ (n := 64 - 26) (by decide)
  | 4, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 1, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 1 * (x 1 + 2 ^ 64 * (x (1 + 1) + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5)))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 4 = 64 * 1 + 56 from rfl, digit' x hx 1 56 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, tn_or _ _ (by decide) (by decide), ex, ex]; exact mod_or _ (sh := 56) (by decide) _
  | 5, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 2, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 2 * (x 2 + 2 ^ 64 * (x (2 + 1) + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 5 = 64 * 2 + 22 from rfl, digit' x hx 2 22 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]; exact mod_hi _ _ (n := 64 - 22) (by decide)
  | 6, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 2, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 2 * (x 2 + 2 ^ 64 * (x (2 + 1) + 2 ^ 64 * (x 4 + 2 ^ 64 * x 5))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 6 = 64 * 2 + 52 from rfl, digit' x hx 2 52 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, tn_or _ _ (by decide) (by decide), ex, ex]; exact mod_or _ (sh := 52) (by decide) _
  | 7, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 3, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 3 * (x 3 + 2 ^ 64 * (x (3 + 1) + 2 ^ 64 * (x 5))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 7 = 64 * 3 + 18 from rfl, digit' x hx 3 18 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]; exact mod_hi _ _ (n := 64 - 18) (by decide)
  | 8, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 3, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 3 * (x 3 + 2 ^ 64 * (x (3 + 1) + 2 ^ 64 * (x 5))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 8 = 64 * 3 + 48 from rfl, digit' x hx 3 48 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, tn_or _ _ (by decide) (by decide), ex, ex]; exact mod_or _ (sh := 48) (by decide) _
  | 9, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 4, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 4 * (x 4 + 2 ^ 64 * (x (4 + 1) + 2 ^ 64 * (0))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 9 = 64 * 4 + 14 from rfl, digit' x hx 4 14 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]; exact mod_hi _ _ (n := 64 - 14) (by decide)
  | 10, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 4, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 4 * (x 4 + 2 ^ 64 * (x (4 + 1) + 2 ^ 64 * (0))) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 10 = 64 * 4 + 44 from rfl, digit' x hx 4 44 (by decide) _ _ hV]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, tn_or _ _ (by decide) (by decide), ex, ex]; exact mod_or _ (sh := 44) (by decide) _
  | 11, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 5, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 5 * (x 5 + 2 ^ 64 * (0 + 2 ^ 64 * 0)) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 11 = 64 * 5 + 10 from rfl, digit' x hx 5 10 (by decide) 0 0 hV, Nat.zero_mul, Nat.add_zero]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]
  | 12, _ =>
    have hV : ∑ k ∈ range 6, x k * (2 ^ 64) ^ k = ∑ k ∈ range 5, x k * (2 ^ 64) ^ k + (2 ^ 64) ^ 5 * (x 5 + 2 ^ 64 * (0 + 2 ^ 64 * 0)) := by
      simp only [sum_range_succ, sum_range_zero]; generalize (2 : Nat) ^ 64 = B; ring
    rw [show 30 * 12 = 64 * 5 + 40 from rfl, digit' x hx 5 40 (by decide) 0 0 hV, Nat.zero_mul, Nat.add_zero]
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and]
    rw [tn_mask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ex]

/-! ## `f_h` and `g_h` from the limbs -/

/-- Bits `26 … 89` of four limbs of 30 bits, as the side work computes them
(`Impl.Weierstrass.X86_64.Inv30.side1b`). -/
def fhW (l0 l1 l2 l3 : BitVec 64) : BitVec 64 :=
  let lo := (l1 <<< 30 ||| l0) ||| l2 <<< 60
  let hi := l2 >>> 4 ||| l3 <<< 26
  hi <<< 38 ||| lo >>> (64 - 38)

private theorem or_add (a b n : Nat) (ha : a < 2 ^ n) : b * 2 ^ n ||| a = b * 2 ^ n + a := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt ha]

private theorem or_add' (a b n : Nat) (ha : a < 2 ^ n) : a ||| b * 2 ^ n = b * 2 ^ n + a := by
  rw [Nat.or_comm, or_add a b n ha]

theorem fh_val {l0 l1 l2 l3 : BitVec 64} (h0 : l0.toNat < 2 ^ 30) (h1 : l1.toNat < 2 ^ 30)
    (h2 : l2.toNat < 2 ^ 30) (h3 : l3.toNat < 2 ^ 30) :
    (fhW l0 l1 l2 l3).toNat =
      (l0.toNat + l1.toNat * 2 ^ 30 + l2.toNat * 2 ^ 60 + l3.toNat * 2 ^ 90) / 2 ^ 26 % 2 ^ 64 := by
  unfold fhW
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.reduceSub]
  rw [Nat.mod_eq_of_lt (show l1.toNat * 2 ^ 30 < 2 ^ 64 by omega), or_add _ _ 30 h0,
    show (2 : Nat) ^ 64 = 2 ^ 4 * 2 ^ 60 by norm_num, Nat.mul_mod_mul_right,
    or_add' _ _ 60 (by omega), show (2 : Nat) ^ 4 * 2 ^ 60 = 2 ^ 64 by norm_num,
    Nat.mod_eq_of_lt (show l3.toNat * 2 ^ 26 < 2 ^ 64 by omega), or_add' _ _ 26 (by omega),
    show (2 : Nat) ^ 64 = 2 ^ 26 * 2 ^ 38 by norm_num, Nat.mul_mod_mul_right,
    or_add _ _ 38 (by apply Nat.div_lt_of_lt_mul; omega)]
  omega

end VG.Proof.Weierstrass.X86_64.Inv30
