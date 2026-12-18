module

public import VerifiedGarbage.Proof.Ed25519.Group.Extended
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Framework.Pratt
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The curve group has order `8L`, and half-size scalar decomposition

Verification checks `[S]B = R + [k]A` (`Spec/Ed25519.lean`), where `A` and `R`
are whatever points the encodings decode to, not only points of the
prime-order subgroup. Pornin's half-size scalar decomposition (ePrint
2020/454) replaces that equation with `[m S mod L]B = [m]R + [c]A` for a
short vector `(c, m)` of the lattice `c ≡ m k`, which halves the width of the
scalars the double-scalar multiplication runs on (`m` is the paper's `d`,
renamed: `d` is the curve parameter).

Reducing that lattice modulo `8L` rather than modulo `L`, and taking a vector
with `m` odd, is what makes the two equations equivalent on the whole group,
8-torsion included (`split_iff`): `[m k]A = [c]A` needs `(8L) • A = 0`, and
cancelling `m` needs `m` coprime to the group's order. Both are facts about
that order, so the equivalence rests on it.

The order is `8L` without any point counting, as in
`Proof/Weierstrass/GroupOrder.lean` for a curve of prime order. `EPoint dZ`
has at most `2 P` points (`card_le`: each `y` admits at most two `x`, since
`1 + d y²` never vanishes, and `code` tells them apart by which of `x` and
`-x` is the smaller integer). The base point has order `L` and `torsAff` has
order 8, so `8L` divides the order. The cofactor makes `8L` larger than `P`,
so `8L` is the only multiple of `8L` up to `2 P`, and the order is exactly
`8L` (`card_eq`): no element of order 2 has to be ruled out, as it does
there.

Suggested in #7804.
-/

@[expose] public section

namespace VG.Proof.Ed25519

open Spec.X25519 (Fe P)
open Spec.Ed25519 (Point L)
open Edwards

/-! ## `L` is prime

A Pratt certificate (`Proof/Framework/Pratt.lean`), one theorem per prime of
the tree, bottom up; `L - 1 = 2² · 3 · 11 · q · q'` for a 108-bit and a
138-bit prime. Factors below `2^16` are prime by trial division
(`prime_small`), as for `P` in `Group/Extended.lean`.
-/

section
open VG.Proof.Pratt

theorem prime_409477 : IsPrime 409477 := by
  refine prime_of_cert 409477 2 19 [2, 2, 3, 34123]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_14741173 : IsPrime 14741173 := by
  refine prime_of_cert 14741173 2 24 [2, 2, 3, 3, 409477]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_409477

theorem prime_58964693 : IsPrime 58964693 := by
  refine prime_of_cert 58964693 2 26 [2, 2, 14741173]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_14741173

theorem prime_82163 : IsPrime 82163 := by
  refine prime_of_cert 82163 2 17 [2, 41081]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_132667 : IsPrime 132667 := by
  refine prime_of_cert 132667 5 18 [2, 3, 22111]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_137849 : IsPrime 137849 := by
  refine prime_of_cert 137849 3 18 [2, 2, 2, 17231]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_3044861653679985063343 : IsPrime 3044861653679985063343 := by
  refine prime_of_cert 3044861653679985063343 5 72 [2, 3, 11, 30703, 82163, 132667, 137849]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_82163
  · exact prime_132667
  · exact prime_137849

theorem prime_198211423230930754013084525763697 : IsPrime 198211423230930754013084525763697 := by
  refine prime_of_cert 198211423230930754013084525763697 5 108 [2, 2, 2, 2, 3, 23, 58964693, 3044861653679985063343]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_58964693
  · exact prime_3044861653679985063343

theorem prime_292386187 : IsPrime 292386187 := by
  refine prime_of_cert 292386187 2 29 [2, 3, 3, 3, 3, 307, 5879]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_213441916511 : IsPrime 213441916511 := by
  refine prime_of_cert 213441916511 13 38 [2, 5, 73, 292386187]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_292386187

theorem prime_531581 : IsPrime 531581 := by
  refine prime_of_cert 531581 2 20 [2, 2, 5, 7, 3797]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_1224481 : IsPrime 1224481 := by
  refine prime_of_cert 1224481 13 21 [2, 2, 2, 2, 2, 3, 5, 2551]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)

theorem prime_1257559732178653 : IsPrime 1257559732178653 := by
  refine prime_of_cert 1257559732178653 2 51 [2, 2, 3, 7, 23, 531581, 1224481]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_531581
  · exact prime_1224481

theorem prime_4434155615661930479 : IsPrime 4434155615661930479 := by
  refine prime_of_cert 4434155615661930479 17 62 [2, 41, 43, 1257559732178653]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_1257559732178653

theorem prime_172054593956031949258510691 : IsPrime 172054593956031949258510691 := by
  refine prime_of_cert 172054593956031949258510691 2 88 [2, 5, 1361, 2851, 4434155615661930479]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_4434155615661930479

theorem prime_19757330305831588566944191468367130476339 : IsPrime 19757330305831588566944191468367130476339 := by
  refine prime_of_cert 19757330305831588566944191468367130476339 2 134 [2, 269, 213441916511, 172054593956031949258510691]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_213441916511
  · exact prime_172054593956031949258510691

theorem prime_276602624281642239937218680557139826668747 : IsPrime 276602624281642239937218680557139826668747 := by
  refine prime_of_cert 276602624281642239937218680557139826668747 2 138 [2, 7, 19757330305831588566944191468367130476339]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_19757330305831588566944191468367130476339

theorem prime_L : IsPrime 7237005577332262213973186563042994240857116359379907606001950938285454250989 := by
  refine prime_of_cert 7237005577332262213973186563042994240857116359379907606001950938285454250989 2 253 [2, 2, 3, 11, 198211423230930754013084525763697, 276602624281642239937218680557139826668747]
    (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_small _ (by decide +kernel)
  · exact prime_198211423230930754013084525763697
  · exact prime_276602624281642239937218680557139826668747

/-- The prime-order subgroup's order is prime. -/
theorem prime_order : Nat.Prime L := by
  rw [show L = 7237005577332262213973186563042994240857116359379907606001950938285454250989
    from rfl]
  exact Nat.prime_def.mpr prime_L

instance fact_prime_order : Fact (Nat.Prime L) := ⟨prime_order⟩

end

/-! ## The group is finite, with at most `2 P` points -/

/-- `1 + d y²` never vanishes: otherwise `d` would be the square of `s / y`
for the square root `s` of `-1`. This is what makes `x² = (y² - 1)/(1 + d y²)`
well defined, so that each `y` has at most two points above it. -/
theorem den_ne_zero (y : ZMod P) : 1 + dZ * y ^ 2 ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ := params.sqrtm1
  have hy : y ≠ 0 := by
    rintro rfl
    rw [show (0 : ZMod P) ^ 2 = 0 by ring, mul_zero, add_zero] at h
    exact one_ne_zero h
  refine params.nonsq (s / y) ?_
  field_simp
  linear_combination hs - h

/-- A point as its `y` and whether `x` is the smaller of `x` and `-x`. -/
private def code (a : EPoint dZ) : ZMod P × Bool := (a.y, decide (a.x.val < (-a.x).val))

private theorem code_injective : Function.Injective code := by
  rintro a b h
  have hy : a.y = b.y := congrArg Prod.fst h
  have hb : decide (a.x.val < (-a.x).val) = decide (b.x.val < (-b.x).val) := congrArg Prod.snd h
  have hsq : a.x ^ 2 = b.x ^ 2 := by
    have ha := a.on
    have hbb := b.on
    unfold OnCurve at ha hbb
    rw [hy] at ha
    exact mul_right_cancel₀ (den_ne_zero b.y) (by linear_combination hbb - ha)
  have hor : a.x = b.x ∨ a.x = -b.x := by
    rcases mul_eq_zero.mp (show (a.x - b.x) * (a.x + b.x) = 0 by linear_combination hsq) with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  refine EPoint.ext ?_ hy
  rcases hor with h | h
  · exact h
  by_cases h0 : b.x = 0
  · rw [h, h0, neg_zero]
  exfalso
  rw [h, neg_neg] at hb
  have hval : (-b.x).val = b.x.val := by
    rcases Nat.lt_trichotomy (-b.x).val b.x.val with hlt | he | hgt
    · rw [decide_eq_true hlt, eq_comm, decide_eq_true_iff] at hb; omega
    · exact he
    · rw [decide_eq_false (by omega : ¬ (-b.x).val < b.x.val), eq_comm,
        decide_eq_false_iff_not] at hb
      omega
  have he : -b.x = b.x := ZMod.val_injective _ hval
  rcases mul_eq_zero.mp (show (2 : ZMod P) * b.x = 0 by linear_combination -he) with h' | h'
  · exact params.two h'
  · exact h0 h'

instance finite_point : Finite (EPoint dZ) := Finite.of_injective _ code_injective

/-- `#E ≤ 2 P`. -/
theorem card_le : Nat.card (EPoint dZ) ≤ 2 * P := by
  have h := Nat.card_le_card_of_injective _ code_injective
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  omega_using [h]

/-! ## The base point has order `L` -/

theorem base_nsmul : L • baseAff = (0 : EPoint dZ) :=
  (pointEqual_rep (pointMul_rep L basePoint_rep) identity_rep).mp (by decide +kernel)

theorem base_ne_zero : baseAff ≠ (0 : EPoint dZ) := by
  intro h
  exact absurd (congrArg EPoint.x h) (by decide +kernel)

theorem base_addOrderOf : addOrderOf baseAff = L :=
  addOrderOf_eq_prime base_nsmul base_ne_zero

/-! ## An 8-torsion point -/

/-- A point of order 8. Its double is `(√-1, 0)`, of order 4. -/
def torsPoint : Point :=
  let x : Fe := 14399317868200118260347934320527232580618823971194345261214217575416788799818
  let y : Fe := 55188659117513257062467267217118295137698188065244968500265048394206261417927
  ⟨x, y, 1, x * y⟩

theorem tors_on : OnCurve dZ (toZ torsPoint.X) (toZ torsPoint.Y) := by
  unfold OnCurve dZ torsPoint
  decide +kernel

/-- The 8-torsion point as an affine point. -/
def torsAff : EPoint dZ := ⟨toZ torsPoint.X, toZ torsPoint.Y, tors_on⟩

private theorem torsPoint_rep : Rep torsPoint torsAff := by
  unfold torsPoint torsAff
  exact rep_affine _ _ tors_on

theorem tors_addOrderOf : addOrderOf torsAff = 8 := by
  have h8 : (2 ^ 3) • torsAff = (0 : EPoint dZ) :=
    (pointEqual_rep (pointMul_rep 8 torsPoint_rep) identity_rep).mp (by decide +kernel)
  have h4 : ¬ (2 ^ 2) • torsAff = (0 : EPoint dZ) := by
    intro h
    exact absurd ((pointEqual_rep (pointMul_rep 4 torsPoint_rep) identity_rep).mpr h)
      (by decide +kernel)
  simpa using addOrderOf_eq_prime_pow h4 h8

/-! ## The order of the group -/

theorem card_eq : Nat.card (EPoint dZ) = 8 * L := by
  have hL : L ∣ Nat.card (EPoint dZ) := base_addOrderOf ▸ addOrderOf_dvd_natCard baseAff
  have h8 : 8 ∣ Nat.card (EPoint dZ) := tors_addOrderOf ▸ addOrderOf_dvd_natCard torsAff
  have hcop : Nat.Coprime 8 L := by
    have h2 : Nat.Coprime 2 L := (Nat.coprime_primes Nat.prime_two prime_order).mpr (by decide)
    simpa using Nat.Coprime.pow_left 3 h2
  obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h8 hL
  have hpos : 0 < Nat.card (EPoint dZ) := Nat.card_pos
  have h2P : 2 * P =
      115792089237316195423570985008687907853269984665640564039457584007913129639898 := by
    decide
  have hle : Nat.card (EPoint dZ) ≤
      115792089237316195423570985008687907853269984665640564039457584007913129639898 :=
    h2P ▸ card_le
  have h8L : 8 * L =
      57896044618658097711785492504343953926856930875039260848015607506283634007912 := by
    decide
  rw [h8L] at ht ⊢
  omega_using [ht, hle, hpos]

theorem nsmul_card_eq_zero (a : EPoint dZ) : (8 * L) • a = 0 := by
  rw [← card_eq]
  exact card_nsmul_eq_zero'

/-! ## Half-size scalar decomposition -/

/-- Multiplication by `m` is injective when `m` is odd and not a multiple of
`L`: those are exactly the integers coprime to the group's order `8L`. -/
theorem zsmul_injective {m : ℤ} (hodd : Odd m) (hL : ¬ ((L : ℤ) ∣ m)) :
    Function.Injective fun a : EPoint dZ => m • a := by
  have hnd2 : ¬ (2 ∣ m.natAbs) := by
    have := Nat.odd_iff.mp (Int.natAbs_odd.mpr hodd)
    omega
  have hndL : ¬ (L ∣ m.natAbs) := fun h =>
    hL (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have hcop : Nat.Coprime m.natAbs (8 * L) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · have h2 : Nat.Coprime m.natAbs 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2).symm
      simpa using Nat.Coprime.pow_right 3 h2
    · exact ((Nat.Prime.coprime_iff_not_dvd prime_order).mpr hndL).symm
  intro a b hab
  have hz : m • (a - b) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hab
  have hdvd : addOrderOf (a - b) ∣ m.natAbs := by
    have h := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
    simpa using Int.natAbs_dvd_natAbs.mpr h
  have hdvd' : addOrderOf (a - b) ∣ 8 * L := card_eq ▸ addOrderOf_dvd_natCard (a - b)
  have h1 : addOrderOf (a - b) = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd hdvd'
  have h0 : a - b = 0 := AddMonoid.addOrderOf_eq_one_iff.mp h1
  rwa [sub_eq_zero] at h0

/-- `L` annihilates the base point, as an integer scalar. -/
theorem base_zsmul : ((L : ℤ)) • baseAff = (0 : EPoint dZ) := by
  rw [natCast_zsmul]; exact base_nsmul

/-- Reducing a scalar of the base point modulo `L`. -/
theorem base_zsmul_mod (n : ℤ) : (n % (L : ℤ)) • baseAff = n • baseAff := by
  rw [Int.emod_def, sub_zsmul, mul_comm, mul_zsmul, base_zsmul, smul_zero, neg_zero,
    add_zero]

/-- **Pornin's half-size scalar decomposition.** With `c ≡ m k (mod 8L)` and
`m` odd and not a multiple of `L`, checking `[m s]B = [m]R + [c]A` is the same
as checking `[s]B = R + [k]A`, on the whole group: the 8-torsion of `A` and
`r` is carried along, because the lattice was reduced modulo `8L` and not
modulo `L`. A short `(c, m)` halves the scalars' width; nothing here needs
them short, so an implementation may test the bound it wants and fall back. -/
theorem split_iff (a r : EPoint dZ) (s k : ℤ) {c m : ℤ}
    (hodd : Odd m) (hL : ¬ ((L : ℤ) ∣ m)) (hc : (8 * L : ℤ) ∣ m * k - c) :
    (s • baseAff = r + k • a) ↔ ((m * s) • baseAff = m • r + c • a) := by
  have h8La : ((8 * L : ℕ) : ℤ) • a = (0 : EPoint dZ) := by
    rw [natCast_zsmul]; exact nsmul_card_eq_zero a
  have hca : c • a = (m * k) • a := by
    obtain ⟨j, hj⟩ := hc
    have hd : (m * k) • a - c • a = ((8 * (L : ℤ)) * j) • a := by
      rw [← hj, sub_zsmul, sub_eq_add_neg]
    rw [eq_comm, ← sub_eq_zero, hd, mul_comm, mul_zsmul,
      show (8 * (L : ℤ)) = ((8 * L : ℕ) : ℤ) by push_cast; ring, h8La, smul_zero]
  constructor
  · intro h
    rw [mul_zsmul, h, smul_add, ← mul_zsmul, hca]
  · intro h
    refine zsmul_injective hodd hL ?_
    show m • (s • baseAff) = m • (r + k • a)
    rw [← mul_zsmul, h, smul_add, ← mul_zsmul, hca]

/-! ## The split on the specification's points

What an implementation checks: the two `pointEqual` tests agree, so the
half-width one may replace `[S]B = R + [k]A`. A reduced lattice vector has one
negative entry in general; negating the whole vector normalizes `m` positive,
which leaves the two cases of `c`'s sign. Both are the same instance of
`split_iff`, with `[c](-A)` for a negative `c`.
-/

section
variable {A R : Point} {a r : EPoint dZ}
open Spec.Ed25519 (pointEqual pointMul pointAdd basePoint)

private theorem int_dvd_sub_of_mod_eq {x y n : ℕ} (h : x % n = y % n) :
    ((n : ℤ)) ∣ (x : ℤ) - (y : ℤ) := by
  have hz : ((x : ℤ)) ≡ ((y : ℤ)) [ZMOD ((n : ℤ))] := by
    show ((x : ℤ)) % (n : ℤ) = ((y : ℤ)) % (n : ℤ)
    rw [← Int.natCast_mod, ← Int.natCast_mod, h]
  exact (Int.ModEq.symm hz).dvd

private theorem split_bool (hA : Rep A a) (hR : Rep R r) (s k m : ℕ) (c : ℤ)
    (hodd : m % 2 = 1) (hm : 0 < m) (hmL : m < L) (hc : (8 * (L : ℤ)) ∣ (m : ℤ) * k - c)
    (C : Point) (hC : Rep C (c • a)) :
    pointEqual (pointMul s basePoint) (pointAdd R (pointMul k A))
      = pointEqual (pointMul (m * s % L) basePoint) (pointAdd (pointMul m R) C) := by
  have hoddZ : Odd ((m : ℤ)) := by
    refine Int.odd_iff.mpr ?_
    omega_using [hodd]
  have hLm : ¬ ((L : ℤ) ∣ (m : ℤ)) := by
    intro h
    have := Int.le_of_dvd (by omega_using [hm]) h
    omega_using [hmL, this]
  rw [Bool.eq_iff_iff,
    pointEqual_rep (pointMul_rep s basePoint_rep) (pointAdd_rep hR (pointMul_rep k hA)),
    pointEqual_rep (pointMul_rep (m * s % L) basePoint_rep) (pointAdd_rep (pointMul_rep m hR) hC)]
  have hbase : ((m * s % L : ℕ)) • baseAff = ((m : ℤ) * s) • baseAff := by
    rw [← natCast_zsmul, ← base_zsmul_mod ((m : ℤ) * s)]
    -- `((m * s % L : ℕ) : ℤ)` and `(m : ℤ) * s % (L : ℤ)` are the same term.
    congr 1
  have hr : (m : ℕ) • r = ((m : ℤ)) • r := (natCast_zsmul _ _).symm
  have hs : (s : ℕ) • baseAff = ((s : ℤ)) • baseAff := (natCast_zsmul _ _).symm
  have hk : (k : ℕ) • a = ((k : ℤ)) • a := (natCast_zsmul _ _).symm
  rw [hbase, hr, hs, hk]
  exact split_iff a r (s : ℤ) (k : ℤ) hoddZ hLm hc

/-- The half-size check with `c ≥ 0`: `[d S mod L]B = [d]R + [c]A`. -/
theorem pointEqual_split (hA : Rep A a) (hR : Rep R r) (s k m c : ℕ)
    (hodd : m % 2 = 1) (hm : 0 < m) (hmL : m < L) (hc : (m * k) % (8 * L) = c % (8 * L)) :
    pointEqual (pointMul s basePoint) (pointAdd R (pointMul k A))
      = pointEqual (pointMul (m * s % L) basePoint)
        (pointAdd (pointMul m R) (pointMul c A)) := by
  refine split_bool hA hR s k m (c : ℤ) hodd hm hmL ?_ _ ?_
  · have h := int_dvd_sub_of_mod_eq hc
    push_cast at h
    exact h
  · rw [natCast_zsmul]
    exact pointMul_rep c hA

/-- The half-size check with `c < 0`, as `[d S mod L]B = [d]R + [|c|](-A)`. -/
theorem pointEqual_split_neg (hA : Rep A a) (hR : Rep R r) (s k m c : ℕ)
    (hodd : m % 2 = 1) (hm : 0 < m) (hmL : m < L) (hc : (m * k + c) % (8 * L) = 0) :
    pointEqual (pointMul s basePoint) (pointAdd R (pointMul k A))
      = pointEqual (pointMul (m * s % L) basePoint)
        (pointAdd (pointMul m R) (pointMul c (negPoint A))) := by
  refine split_bool hA hR s k m (-(c : ℤ)) hodd hm hmL ?_ _ ?_
  · have h : ((8 * L : ℕ) : ℤ) ∣ ((m * k + c : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hc)
    push_cast at h
    rw [sub_neg_eq_add]
    exact h
  · rw [neg_zsmul, natCast_zsmul, ← smul_neg]
    exact pointMul_rep c hA.neg

end

/-! ## What an implementation checks

A reduction that finds `(c, m)` needs no correctness proof of its own if the
code checks the relation it relies on, which is cheap: `c ≡ m k` modulo 8 (the
low bits) and modulo `L` (the scalar arithmetic that is already there), which
by `Nat.Coprime` is the congruence modulo `8L`; `m` odd, positive and below
`L`; and whatever width bound the half-width path needs. Then the reduction
itself may be any heuristic, and a failed check falls back to the full-width
equation.

The base-point side splits at `2^128` (`base_split`) so that it, too, runs on
half-width scalars, against `B` and `[2^128]B`.
-/

/-- The congruence modulo `8L` from the two the code checks. -/
theorem dvd_of_mod_eight_of_mod_L {x y : ℕ} (h8 : x % 8 = y % 8) (hL : x % L = y % L) :
    (8 * (L : ℤ)) ∣ (x : ℤ) - (y : ℤ) := by
  have hcop : Nat.Coprime 8 L := by
    have h2 : Nat.Coprime 2 L := (Nat.coprime_primes Nat.prime_two prime_order).mpr (by decide)
    simpa using Nat.Coprime.pow_left 3 h2
  obtain ⟨q, hq⟩ := int_dvd_sub_of_mod_eq hL
  have d8 := int_dvd_sub_of_mod_eq h8
  rw [hq] at d8
  have hnat : (8 : ℕ) ∣ q.natAbs * L := by
    have h := Int.natAbs_dvd_natAbs.mpr d8
    simpa [Int.natAbs_mul, Nat.mul_comm] using h
  have h8q : ((8 : ℤ)) ∣ q :=
    Int.natAbs_dvd_natAbs.mp (by simpa using Nat.Coprime.dvd_of_dvd_mul_right hcop hnat)
  obtain ⟨r, hr⟩ := h8q
  exact ⟨r, by rw [hq, hr]; ring⟩

/-- `[u0 + 2^128 u1]B` as the two half-width multiplications an implementation
runs in one window loop, against `B` and `[2^128]B`. -/
theorem base_split (u0 u1 : ℕ) :
    ((u0 + 2 ^ 128 * u1 : ℕ)) • baseAff
      = u0 • baseAff + u1 • (((2 : ℕ) ^ 128) • baseAff : EPoint dZ) := by
  rw [add_nsmul, mul_nsmul]

end VG.Proof.Ed25519
