module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeS
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: any curve's signed comb of four rounds, apart from the curves' checks

/-!
# The first digit of a signed comb, for any stride

The first digit of `B` is that of its bits `0, s, …, (t - 1) s` (`strideBits`):
`Proof/Weierstrass/HambDec.lean`'s `evBits`, `evDig` and `firstDigit_ne` for any
stride `s`, not only `2`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-- The bits `0, s, 2 s, …` of `B`, `L` of them. -/
def strideBits (s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, B => B % 2 + 2 * strideBits s L (B / 2 ^ s)

theorem strideBits_lt (s : Nat) : ∀ L B, strideBits s L B < 2 ^ L
  | 0, _ => Nat.one_pos
  | L + 1, B => by
    have := strideBits_lt s L (B / 2 ^ s)
    rw [strideBits, Nat.pow_succ]
    omega_using [this]

theorem testBit_strideBits (s : Nat) : ∀ L B m, m < L → (strideBits s L B).testBit m = B.testBit (m * s)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, B, 0, _ => by
    rw [strideBits, Nat.zero_mul, Nat.testBit_zero, Nat.testBit_zero,
      show (B % 2 + 2 * strideBits s L (B / 2 ^ s)) % 2 = B % 2 by omega_using []]
  | L + 1, B, m + 1, h => by
    rw [strideBits, Nat.testBit_add_one,
      show (B % 2 + 2 * strideBits s L (B / 2 ^ s)) / 2 = strideBits s L (B / 2 ^ s) by omega_using [],
      testBit_strideBits s L (B / 2 ^ s) m (by omega_using [h]), Nat.testBit_div_two_pow,
      show m * s + s = (m + 1) * s from (Nat.succ_mul m s).symm]

/-- Comb `c`'s digit in round `0`, with `t` teeth `s` apart, from the bits
`c t, …, c t + t - 1` of `e` (those `strideBits` gives). -/
def strideDig (t s c e : Nat) : Int :=
  isum (fun j => (if e.testBit (c * t + j) then 1 else -1) * 2 ^ ((c * t + j) * s)) t

theorem hDig_strideBits {t s c L : Nat} (B : Nat) (h : c * t + t ≤ L) :
    hDig B t s c 0 = strideDig t s c (strideBits s L B) := by
  unfold hDig strideDig
  refine isum_congr fun j hj => ?_
  rw [testBit_strideBits s L B (c * t + j) (by omega_using [h, hj]), Nat.add_zero]
  rfl

/-- If the first digit of `k + c₀` is `k - base`, its value `d` determines
`k = d + base`: check the possible digits by their `t` bits instead of
enumerating the whole interval of scalars. -/
theorem firstDigit_neS {t s c0 k : Nat} (base : Nat) (allowed : Int → Prop)
    (check : ∀ e < 2 ^ t, let d := strideDig t s 0 e
      0 ≤ d + base → strideBits s t ((d + base).toNat + c0) = e → allowed d)
    (exclude : ¬ allowed ((k : Int) - base)) :
    hDig (k + c0) t s 0 0 ≠ (k : Int) - base := by
  rw [hDig_strideBits (L := t) _ (by omega_using [])]
  intro he
  have h := check _ (strideBits_lt s t (k + c0))
  dsimp only at h
  rw [he, Int.sub_add_cancel, Int.toNat_natCast] at h
  exact exclude (h (Int.natCast_nonneg _) rfl)

/-- The first digit of a comb of 6 teeth 4 bits apart is at most `1118481`. -/
theorem hDig64_le (B : Nat) : -1118481 ≤ hDig B 6 4 0 0 ∧ hDig B 6 4 0 0 ≤ 1118481 := by
  have e0 := hEps_pm B ((0 * 6 + 0) * 4 + 0)
  have e1 := hEps_pm B ((0 * 6 + 1) * 4 + 0)
  have e2 := hEps_pm B ((0 * 6 + 2) * 4 + 0)
  have e3 := hEps_pm B ((0 * 6 + 3) * 4 + 0)
  have e4 := hEps_pm B ((0 * 6 + 4) * 4 + 0)
  have e5 := hEps_pm B ((0 * 6 + 5) * 4 + 0)
  simp only [hDig, isum]
  omega

/-- The bits are those of `B`'s lowest `(L - 1) s + 1` bits, and so of its lowest `L s`. -/
theorem strideBits_mod {s : Nat} (hs : 1 ≤ s) : ∀ L B, strideBits s L (B % 2 ^ (L * s)) = strideBits s L B
  | 0, _ => rfl
  | L + 1, B => by
    have h2 : 2 ∣ 2 ^ s := ⟨2 ^ (s - 1), by rw [← Nat.pow_succ']; congr 1; omega_using [hs]⟩
    show B % 2 ^ ((L + 1) * s) % 2 + 2 * strideBits s L (B % 2 ^ ((L + 1) * s) / 2 ^ s) = B % 2 + 2 * strideBits s L (B / 2 ^ s)
    rw [Nat.succ_mul, Nat.add_comm (L * s), Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.dvd_trans h2 (Nat.dvd_mul_right _ _)),
      Nat.mod_mul_right_div_self, strideBits_mod hs L]

end VG.Proof.Weierstrass
