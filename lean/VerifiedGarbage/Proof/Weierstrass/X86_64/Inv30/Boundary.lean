module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The P-384 AVX2 inversion on x86-64: the next pass's low words

At the end of a pass (`Impl.Weierstrass.X86_64.Inv30.boundary`), the next
pass's low word of `f` is `f₂ + u₂ f_h + v₂ g_h`, where `f₂` and the row
`(u₂, v₂)` are the second group's (`2^25 f₂ = u₂ f₀ + v₂ g₀` for its low words
`f₀`, `g₀`), and `f_h`, `g_h` the high parts of `f` and `g` after the first
group. Modulo `2^26`, which is all the next pass's steps read, it is
`F L + v₂ J` (`next_low`): `F` the register's `f`, which differs from `f₂` by a
multiple of `2^28`, and `L = 1 + 2^25 K`, `J = g_h - g₀ K` for
`K = f₀⁻¹ f_h`, which the second group's side work makes before its last
step. So only `F`, `v₂` and two products are left after the last step. The
same `L` and `J` give `g`'s (with `G`, `r₂` and `q₂`).
-/

-- separate module: the boundary's arithmetic modulo powers of two, with Mathlib's algebra, apart from the machine's steps.

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

/-- The next low word modulo `2^26` from the constants `L = 1 + 2^25 K` and
`J = g_h - g₀ K`, `K = f₀⁻¹ f_h`: for `f₀⁻¹ f₀ = 1 mod 2^26` and the row
`u₂ f₀ + v₂ g₀ = 2^25 (F - 2^28 v₂)`. -/
theorem next_low {F v₂ u₂ f₀ g₀ fi fh gh : Int} (hi : fi * f₀ ≡ 1 [ZMOD 2 ^ 26])
    (hrow : u₂ * f₀ + v₂ * g₀ = 2 ^ 25 * (F - 2 ^ 28 * v₂)) :
    F * (1 + 2 ^ 25 * (fi * fh)) + v₂ * (gh - g₀ * (fi * fh)) ≡
      (F - 2 ^ 28 * v₂) + u₂ * fh + v₂ * gh [ZMOD 2 ^ 26] := by
  -- u₂ = fi (2^25 F - v₂ g₀) modulo 2^26
  have hu : u₂ ≡ fi * (2 ^ 25 * F - v₂ * g₀) [ZMOD 2 ^ 26] := by
    have e : fi * (2 ^ 25 * F - v₂ * g₀) = u₂ * (fi * f₀) + 2 ^ 26 * (2 ^ 27 * fi * v₂) := by
      linear_combination (-fi) * hrow
    rw [e]
    calc u₂ = u₂ * 1 := (mul_one _).symm
      _ ≡ u₂ * (fi * f₀) [ZMOD 2 ^ 26] := (hi.symm.mul_left _)
      _ ≡ u₂ * (fi * f₀) + 2 ^ 26 * (2 ^ 27 * fi * v₂) [ZMOD 2 ^ 26] := by
        apply Int.ModEq.symm
        rw [Int.ModEq, Int.add_mul_emod_self_left]
  have h28 : (2 : Int) ^ 28 * v₂ ≡ 0 [ZMOD 2 ^ 26] := by
    rw [Int.ModEq, show (2 : Int) ^ 28 * v₂ = 2 ^ 26 * (4 * v₂) by ring, Int.mul_emod_right]; rfl
  calc F * (1 + 2 ^ 25 * (fi * fh)) + v₂ * (gh - g₀ * (fi * fh))
      = F + fi * (2 ^ 25 * F - v₂ * g₀) * fh + v₂ * gh := by ring
    _ ≡ F + u₂ * fh + v₂ * gh [ZMOD 2 ^ 26] := ((hu.symm.mul_right _).add_left _).add_right _
    _ = (F - 0) + u₂ * fh + v₂ * gh := by ring
    _ ≡ (F - 2 ^ 28 * v₂) + u₂ * fh + v₂ * gh [ZMOD 2 ^ 26] :=
      ((h28.symm.sub_left F).add_right _).add_right _

/-- The register `A = 64 F'` of the next pass: `64 (x mod 2^26) = 64 x mod 2^32`. -/
theorem low_mul64 (x : Int) : 64 * (x % 2 ^ 26) = 64 * x % 2 ^ 32 := by
  rw [show (2 : Int) ^ 32 = 64 * 2 ^ 26 by norm_num, Int.mul_emod_mul_of_pos _ _ (by norm_num)]

/-- And `B = 128 G'`: `128 (x mod 2^26) = 128 x mod 2^33`. -/
theorem low_mul128 (x : Int) : 128 * (x % 2 ^ 26) = 128 * x % 2 ^ 33 := by
  rw [show (2 : Int) ^ 33 = 128 * 2 ^ 26 by norm_num, Int.mul_emod_mul_of_pos _ _ (by norm_num)]

end VG.Proof.Weierstrass.X86_64.Inv30
