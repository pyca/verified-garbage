module

public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb's bits as planes

Hamburg's comb (`Proof/Weierstrass/Hamburg.lean`) of `nc` combs of `t` teeth `s` bits
apart reads, for comb `c` of round `r`, the bits `c t s + r + j s` (`j < t`) of `B`.
Laid out as `s` planes of `M = t nc` bits each (`planes B s M`: bit `m` of plane `r`, bit
`M r + m` of the result, is bit `s m + r` of `B`, `planes_bit`), those bits are `t`
consecutive ones of plane `r`, from bit `t c`, so bits `t g … t g + t - 1` of the planes for
`g = c + nc r`: the comb's entry and sign are those of comb `g` of a comb of one round over
the planes (`hIdx_planes`, `hTop_planes`). Code that counts `g` down then reads every
round's bits with one stride and one formula for where they start.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-- The number whose bits `0 … n - 1` are `f 0 … f (n - 1)`. -/
def bitsOf (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsOf f n ||| (if f n then 2 ^ n else 0)

theorem testBit_bitsOf (f : Nat → Bool) (n q : Nat) :
    (bitsOf f n).testBit q = (decide (q < n) && f q) := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    simp only [bitsOf, Nat.testBit_or, ih]
    split
    · rename_i hf
      rw [Nat.testBit_two_pow]
      by_cases h : q = n
      · subst h; simp [hf]
      · have : n ≠ q := Ne.symm h
        simp only [this, decide_false, Bool.or_false]
        by_cases h' : q < n
        · simp [h', show q < n + 1 by omega_using [h']]
        · simp [h', show ¬ q < n + 1 by omega_using [h, h']]
    · rename_i hf
      simp only [Nat.zero_testBit, Bool.or_false]
      by_cases h : q = n
      · subst h; simp [hf]
      · by_cases h' : q < n
        · simp [h', show q < n + 1 by omega_using [h']]
        · simp [h', show ¬ q < n + 1 by omega_using [h, h']]

/-- `B`'s first `s M` bits as `s` planes of `M`: bit `M r + m` is bit `s m + r` of `B`. -/
def planes (B s M : Nat) : Nat := bitsOf (fun q => B.testBit (s * (q % M) + q / M)) (s * M)

/-- Bit `m` of plane `r`. -/
theorem planes_bit {B s M r m : Nat} (hr : r < s) (hm : m < M) :
    (planes B s M).testBit (M * r + m) = B.testBit (s * m + r) := by
  have hM : 0 < M := by omega_arith
  have e1 : (M * r + m) % M = m := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  have e2 : (M * r + m) / M = r := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hm, Nat.zero_add]
  have hlt : M * r + m < s * M := by
    have := Nat.mul_le_mul_left M (show r + 1 ≤ s by omega_arith)
    rw [Nat.mul_succ, Nat.mul_comm M s] at this; omega_arith
  simp only [planes, testBit_bitsOf, decide_eq_true hlt, Bool.true_and, e1, e2]

/-- Bit `q < s M` of the planes is bit `s (q mod M) + q / M`, below `s M`, of the number. -/
theorem planes_idx_lt {s M q : Nat} (hq : q < s * M) : s * (q % M) + q / M < s * M := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun e => by subst e; simp at hq
  have h1 : q / M < s := (Nat.div_lt_iff_lt_mul hM).mpr (by omega_arith)
  have h2 := Nat.mul_le_mul_left s (show q % M + 1 ≤ M from Nat.mod_lt q hM)
  rw [Nat.mul_succ] at h2; omega_arith

/-- The planes read only the number's first `s M` bits. -/
theorem planes_mod {B s M n : Nat} (hn : s * M ≤ n) (q : Nat) :
    (planes (B % 2 ^ n) s M).testBit q = (planes B s M).testBit q := by
  simp only [planes, testBit_bitsOf]
  by_cases hq : q < s * M
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_of_lt_of_le (planes_idx_lt hq) hn), Bool.true_and]
  · simp [hq]

/-- `hornerS` over bits with strides `st` and `st'` agrees where the bits do. -/
theorem hornerS_congr' {v v' : Nat → Nat} {st st' : Nat} : ∀ {d d' k : Nat},
    (∀ j < k, v (d + j * st) = v' (d' + j * st')) → hornerS v st d k = hornerS v' st' d' k
  | _, _, 0, _ => rfl
  | d, d', k + 1, h => by
    simp only [hornerS]
    rw [hornerS_congr' (d := d + st) (d' := d' + st') (k := k) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith,
        show d' + st' + j * st' = d' + (j + 1) * st' by rw [Nat.succ_mul]; omega_arith]
      exact h (j + 1) (by omega_arith)]
    have := h 0 (by omega_arith)
    simp only [Nat.zero_mul, Nat.add_zero] at this
    rw [this]

/-- Tooth `j` of comb `c` in round `r` is bit `t g + j` of the planes, `g = c + nc r`. -/
theorem planes_tooth {B s t nc c r j : Nat} (hc : c < nc) (hr : r < s) (hj : j < t) :
    (planes B s (t * nc)).testBit ((c + nc * r) * t + j) = B.testBit (c * t * s + r + j * s) := by
  have hm : t * c + j < t * nc := by
    have := Nat.mul_le_mul_left t (show c + 1 ≤ nc by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  have e : (c + nc * r) * t + j = t * nc * r + (t * c + j) := by
    rw [Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm]; omega_arith
  rw [e, planes_bit hr hm]
  congr 1
  rw [Nat.mul_add]; simp only [Nat.mul_comm]; omega_arith

/-- The low teeth of comb `c` in round `r` are those of comb `c + nc r` of one round over
the planes. -/
theorem hLow_planes {B s t nc c r : Nat} (hc : c < nc) (hr : r < s) :
    hLow (planes B s (t * nc)) t 1 (c + nc * r) 0 = hLow B t s c r := by
  unfold hLow
  refine hornerS_congr' fun j hj => ?_
  simp only [hBitN]
  rw [Nat.mul_one, Nat.add_zero, Nat.mul_one, planes_tooth hc hr (by omega_arith)]

/-- The top tooth of comb `c` in round `r` is that of comb `c + nc r` of one round over the
planes. -/
theorem hTop_planes {B s t nc c r : Nat} (ht : 1 ≤ t) (hc : c < nc) (hr : r < s) :
    hTop (planes B s (t * nc)) t 1 (c + nc * r) 0 = hTop B t s c r := by
  unfold hTop
  rw [Nat.mul_one, Nat.add_zero, Nat.mul_one, planes_tooth hc hr (by omega_arith)]

/-- The entry of comb `c` in round `r` is that of comb `c + nc r` of one round over the
planes. -/
theorem hIdx_planes {B s t nc c r : Nat} (ht : 1 ≤ t) (hc : c < nc) (hr : r < s) :
    hIdx (planes B s (t * nc)) t 1 (c + nc * r) 0 = hIdx B t s c r := by
  unfold hIdx
  rw [hTop_planes ht hc hr, hLow_planes hc hr]

end VG.Proof.Weierstrass
