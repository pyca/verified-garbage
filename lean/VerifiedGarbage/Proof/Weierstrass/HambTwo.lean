module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.OddComb2
public import VerifiedGarbage.Proof.Weierstrass.WinJacMath
public import VerifiedGarbage.Proof.Weierstrass.Jac
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb of two rounds in two sums, comb `0` first

A target with two accumulators side by side (vectors of two halves) sums each
round's digits on its own, from comb `0` up (`hLo`), and adds the first sum to
twice the second: `hRound 0 + 2 hRound 1` is every bit's term, `hHi 0`
(`hamb2_two`).

The mixed additions are safe: the sum of combs `0` to `j - 1` of a round, and
it less comb `j`'s digit, are `Σ_{q<M} g_q 4^q` with `g_q ∈ [-1, 1]` and
`g_0 = ±1`, which no `n > 4^M / 2` divides (`hamb2_up`). The last addition,
of the two sums, fails where `n ∣ hRound 0 - 2 hRound 1`. That difference is
`Σ_q (ε_{2q} - 2 ε_{2q+1}) 4^q`, below `4^M ≤ 2 n` and odd, so `±n`; and it is
`S + 2 W` for `S = Σ_q 4^q` and the number `W` whose base-`4` digits are
`b_{2q} - 2 b_{2q+1} ∈ {0, 1, -2, -1}`, one for each residue mod `4`, so
that `W` determines the low `2 M` bits of `B` (`hW_inj`): there are two
such `B` (`hamb2_bad`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## The sums from comb `0` up -/

/-- The digits of combs `0` to `j - 1` of round `i`. -/
def hLo (B t i j : Nat) : Int := isum (fun c => hDig B t 2 c i) j

theorem hLo_succ (B t i j : Nat) : hLo B t i (j + 1) = hLo B t i j + hDig B t 2 j i := rfl

theorem hLo_round (B t nc i : Nat) : hLo B t i nc = hRound B t 2 nc i := rfl

theorem hLo_qsum (B t i : Nat) {M : Nat} : ∀ j, j * t ≤ M →
    hLo B t i j = qsum (fun q => if q < j * t then hEps B (q * 2 + i) else 0) M
  | 0, _ => (qsum_zero fun q _ => by rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero q)]).symm
  | j + 1, hj => by
    rw [Nat.succ_mul] at hj
    rw [hLo_succ, hLo_qsum B t i (M := M) j (by omega_using [hj]), hDig_qsumN B t j i hj, ← qsum_add]
    refine qsum_congr fun q _ => ?_
    rw [Nat.succ_mul]
    by_cases h1 : q < j * t
    · rw [ite_eq_left h1, ite_eq_right (by omega_using [h1]), ite_eq_left (by omega_using [h1]), Int.add_zero]
    · by_cases h2 : q < j * t + t
      · rw [ite_eq_right h1, ite_eq_left ⟨by omega_using [h1], h2⟩, ite_eq_left h2, Int.zero_add]
      · rw [ite_eq_right h1, ite_eq_right (by omega_using [h2]), ite_eq_right h2, Int.add_zero]

variable {B t nc n : Nat}

/-- Before comb `j` (`1 ≤ j ≤ nc`) of round `i`, the sum of combs `0` to
`j - 1` is no multiple of `n`, nor (`j < nc`) is it less comb `j`'s digit. -/
theorem hamb2_up (ht : 1 ≤ t) (hn : 2 ^ (nc * t * 2) < 2 * n) (i : Nat) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ nc) :
    ¬ (n : Int) ∣ hLo B t i j ∧ (j < nc → ¬ (n : Int) ∣ (hLo B t i j - hDig B t 2 j i)) := by
  have hjt : j * t ≤ nc * t := Nat.mul_le_mul_right t hj
  have h0t : 0 < j * t := Nat.mul_pos hj1 ht
  refine ⟨?_, fun hjn => ?_⟩
  · rw [hLo_qsum B t i j hjt]
    refine qsum_ndvd1 (a := 0) (fun q => ?_) (fun q hq => absurd hq (Nat.not_lt_zero q))
      (by rw [ite_eq_left h0t]; exact hEps_pm _ _) (by omega_using [h0t, hjt]) hn
    split
    · rcases hEps_pm B (q * 2 + i) with h | h <;> rw [h] <;> decide
    · decide
  · have hjt' : j * t + t ≤ nc * t := by
      have := Nat.mul_le_mul_right t hjn; rw [Nat.succ_mul] at this; exact this
    rw [hLo_qsum B t i j hjt, hDig_qsumN B t j i hjt', Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add]
    refine qsum_ndvd1 (a := 0) (fun q => pm_bound (hEps_pm _ _) (hEps_pm _ _) fun ⟨a, b⟩ => by omega_using [a, b.1])
      (fun q hq => absurd hq (Nat.not_lt_zero q)) ?_ (by omega_using [h0t, hjt]) hn
    rw [ite_eq_left h0t, ite_eq_right (by omega_using [h0t]), Int.neg_zero, Int.add_zero]
    exact hEps_pm _ _

/-- The first sum and twice the second: every bit's term. -/
theorem hamb2_two (B t nc : Nat) : hRound B t 2 nc 0 + 2 * hRound B t 2 nc 1 = hHi B t 2 nc 0 := by
  rw [hHi_step (r := 0) (by decide), Nat.zero_add, hHi_one]

/-! ## Where the last addition fails -/

/-- The base-`4` digit `b₀ - 2 b₁` of the residue `r` mod `4`. -/
def wd (r : Nat) : Int := if r = 0 then 0 else if r = 1 then 1 else if r = 2 then -2 else -1

/-- `Σ_{q<M} (b_{2q} - 2 b_{2q+1}) 4^q`. -/
def hW (B : Nat) : Nat → Int
  | 0 => 0
  | M + 1 => wd (B % 4) + 4 * hW (B / 4) M

theorem wd_inj : ∀ r < 4, ∀ r' < 4, (wd r - wd r') % 4 = 0 → r = r' := by decide

/-- `hW` determines the low `2 M` bits. -/
theorem hW_inj : ∀ (M B B' : Nat), hW B M = hW B' M → B % 2 ^ (M * 2) = B' % 2 ^ (M * 2)
  | 0, B, B', _ => by rw [Nat.zero_mul, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | M + 1, B, B', h => by
    have h4 : 2 ^ ((M + 1) * 2) = 4 * 2 ^ (M * 2) := by
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    have e : wd (B % 4) + 4 * hW (B / 4) M = wd (B' % 4) + 4 * hW (B' / 4) M := h
    have hm : B % 4 = B' % 4 := wd_inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) (by omega_using [e])
    have hx : hW (B / 4) M = hW (B' / 4) M := by rw [hm] at e; omega_using [e]
    rw [h4, Nat.mod_mul, Nat.mod_mul, hm, hW_inj M (B / 4) (B' / 4) hx]

/-- `Σ_{q<M} 4^q`. -/
def hS : Nat → Int
  | 0 => 0
  | M + 1 => 1 + 4 * hS M

theorem hEps_mod4 (B : Nat) : hEps B 0 - 2 * hEps B 1 = 1 + 2 * wd (B % 4) := by
  have t1 : B.testBit 1 = decide (B / 2 % 2 = 1) := by rw [Nat.testBit_succ, Nat.testBit_zero]
  have e4 : B % 4 = B % 2 + 2 * (B / 2 % 2) := by omega_using []
  unfold hEps
  rw [Nat.testBit_zero, t1, e4]
  rcases (by omega_using [] : B % 2 = 0 ∨ B % 2 = 1) with a | a <;>
    rcases (by omega_using [] : B / 2 % 2 = 0 ∨ B / 2 % 2 = 1) with b | b <;> rw [a, b] <;> decide

/-- The difference of the rounds' sums, `S + 2 W`. -/
theorem hRound_diff (B t nc : Nat) : hRound B t 2 nc 0 - 2 * hRound B t 2 nc 1 = hS (nc * t) + 2 * hW B (nc * t) := by
  rw [hRound_qsum, hRound_qsum]
  generalize nc * t = M
  induction M generalizing B with
  | zero => rfl
  | succ M ih =>
    rw [qsum_succ', qsum_succ']
    have e (i : Nat) : (fun x => hEps B ((1 + x) * 2 + i)) = fun x => hEps (B / 4) (x * 2 + i) := by
      funext x; unfold hEps
      rw [show B / 4 = B / 2 ^ 2 from rfl, Nat.testBit_div_two_pow, show (1 + x) * 2 + i = x * 2 + i + 2 by omega_using []]
    rw [e 0, e 1]
    have h := ih (B / 4)
    simp only [Nat.add_zero] at h ⊢
    have h0 := hEps_mod4 B
    show _ = (1 + 4 * hS M) + 2 * (wd (B % 4) + 4 * hW (B / 4) M)
    simp only [Nat.zero_mul, Nat.zero_add] at h0 ⊢
    omega_using [h, h0]

/-- The last addition fails only for two `B`: where `W` is that of `±n`. -/
theorem hamb2_bad (hM : 1 ≤ nc * t) (hn : 2 ^ (nc * t * 2) ≤ 2 * n) (hodd : n % 2 = 1)
    (h : (n : Int) ∣ hRound B t 2 nc 0 - 2 * hRound B t 2 nc 1) :
    2 * hW B (nc * t) = n - hS (nc * t) ∨ 2 * hW B (nc * t) = -n - hS (nc * t) := by
  have hd := hRound_diff B t nc
  rw [hRound_qsum, hRound_qsum] at hd h
  have hq : qsum (fun q => hEps B (q * 2 + 0)) (nc * t) - 2 * qsum (fun q => hEps B (q * 2 + 1)) (nc * t) =
      qsum (fun q => hEps B (q * 2 + 0) - 2 * hEps B (q * 2 + 1)) (nc * t) := by
    unfold qsum
    rw [← isum_mul_left, Int.sub_eq_add_neg, ← Int.neg_one_mul, ← isum_mul_left, ← isum_add_fn]
    exact isum_congr fun q _ => by dsimp only; rw [Int.sub_mul, Int.mul_assoc]; omega_using []
  obtain ⟨u1, u2⟩ := qsum_bound3 (g := fun q => hEps B (q * 2 + 0) - 2 * hEps B (q * 2 + 1))
    (fun q => by rcases hEps_pm B (q * 2 + 0) with a | a <;> rcases hEps_pm B (q * 2 + 1) with b | b <;> rw [a, b] <;> decide)
    (nc * t)
  rw [← hq] at u1 u2
  rw [hd] at h u1 u2
  obtain ⟨m, hm⟩ := h
  have hn' : ((2 ^ (nc * t * 2) : Nat) : Int) ≤ 2 * n := by exact_mod_cast hn
  push_cast at hn'
  -- `S + 2 W` is odd.
  have hS1 : ∀ M, hS M % 2 = 1 ∨ M = 0 := fun M => by
    cases M with
    | zero => exact Or.inr rfl
    | succ M => left; show (1 + 4 * hS M) % 2 = 1; omega_using []
  rw [hm] at u1 u2
  have hodd' : (n : Int) % 2 = 1 := by exact_mod_cast hodd
  rcases Int.lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : m = -1 := by
      refine Classical.byContradiction fun hne => ?_
      have : (n : Int) * m ≤ -2 * n := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -2 by omega_using [hm0, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) (-2)] at this; exact this
      omega_using [this, u2, hn']
    right; rw [this, Int.mul_neg, Int.mul_one] at hm; omega_using [hm]
  · exfalso
    rw [hm0, Int.mul_zero] at hm
    rcases hS1 (nc * t) with h1 | h1
    · omega_using [hm, h1]
    · omega_using [h1, hM]
  · have : m = 1 := by
      refine Classical.byContradiction fun hne => ?_
      have : 2 * (n : Int) ≤ n * m := by
        have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega_using [hm0, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) 2] at this; exact this
      omega_using [this, u1, hn']
    left; rw [this, Int.mul_one] at hm; omega_using [hm]

/-! ## The points -/

/-- `2 A`. -/
def OddComb.J3.dbl {m : Nat} [NeZero m] (A : OddComb.J3 m) : OddComb.J3 m := let d := dblJF A.X A.Y A.Z; ⟨d.1, d.2.1, d.2.2⟩

/-- `n ∣ 2 x` gives `n ∣ x` for odd `n`. -/
theorem hdvd_two {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) : (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega_using [hodd]
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega_using []
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

section
open Spec.Weierstrass OddComb
variable {C : Curve}

theorem zmul_zero' (P : Point C) : zmul (0 : Int) P = .infinity := by simp [zmul, Spec.Weierstrass.mul]

/-- A point of a multiple of no multiple of `n` has `Z ≠ 0`. -/
theorem hz_ne (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {u : Int} (hu : ¬ (C.n : Int) ∣ u) {X Y Z : Fe C} (h : InvJ C X Y Z (zmul u P)) : Z ≠ 0 := fun hz => hu (by
  have := Window5.zmul_dvd hC hO hP hP0 ((InvJ.eq_infinity (hz ▸ h)).trans (zmul_zero' P).symm)
  rwa [Int.sub_zero] at this)

/-- Comb `0`'s entry is the first sum. -/
theorem hamb2_first (hC : Law C) {x y : Fe C} {B t i : Nat} {P : Point C}
    (h : Rep C x y 1 (zmul (hDig B t 2 0 i) P)) : InvJ C x y 1 (zmul (hLo B t i 1) P) := by
  have e : hLo B t i 1 = hDig B t 2 0 i := by rw [hLo_succ]; exact Int.zero_add _
  rw [e, rep1 hC h]
  exact InvJ.affine hC _ _

/-- The mixed addition of comb `j`'s entry (`1 ≤ j < nc`). -/
theorem hamb2_next (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    (ht : 1 ≤ t) (hn : 2 ^ (nc * t * 2) < 2 * C.n) (i : Nat) {j : Nat} (hj1 : 1 ≤ j) (hj : j < nc)
    {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul (hLo B t i j) P)) {x y : Fe C} (he : Rep C x y 1 (zmul (hDig B t 2 j i) P)) :
    let A' := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X); InvJ C A'.X A'.Y A'.Z (zmul (hLo B t i (j + 1)) P) := by
  intro A'
  obtain ⟨u0, u1⟩ := hamb2_up (B := B) ht hn i hj1 (Nat.le_of_lt hj)
  have r := rep1 hC he
  have ne : zmul (hLo B t i j) P ≠ .affine x y := fun e => by
    rw [← r] at e
    exact u1 hj (Window5.zmul_dvd hC hO hP hP0 e)
  have on : onCurve C (Point.affine x y) = true := by rw [← r]; exact hC.onCurve_zmul hP _
  have := InvJ.madd hC ha (hC.onCurve_zmul hP _) on hA (hz_ne hC hO hP hP0 u0 hA) ne
  have e' := J3.next_eq A x y
  rw [← e', ← r, hC.add_zmul hP, ← hLo_succ] at this
  exact this

/-- `[a]P + 2 [b]P`, where neither, nor their sum or difference, is a multiple of `n`. -/
theorem hamb2_sum (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    (hodd : C.n % 2 = 1) {a b : Int} (h1 : ¬ (C.n : Int) ∣ a) (h2 : ¬ (C.n : Int) ∣ b) (h3 : ¬ (C.n : Int) ∣ a - 2 * b)
    (h4 : ¬ (C.n : Int) ∣ a + 2 * b) {A B : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul a P)) (hB : InvJ C B.X B.Y B.Z (zmul b P)) :
    InvJ C (A.add B.dbl).X (A.add B.dbl).Y (A.add B.dbl).Z (zmul (a + 2 * b) P) := by
  have hD : InvJ C B.dbl.X B.dbl.Y B.dbl.Z (zmul (2 * b) P) := by
    have := InvJ.dbl hC ha (hC.onCurve_zmul hP b) hB
    rw [hC.add_zmul hP, ← Int.two_mul] at this
    exact this
  have hz1 := hz_ne hC hO hP hP0 h1 hA
  have hz2 := hz_ne hC hO hP hP0 (fun d => h2 (hdvd_two hodd d)) hD
  have on1 := hC.onCurve_zmul hP a
  have on2 := hC.onCurve_zmul hP (2 * b)
  have hh : B.dbl.X * (A.Z * A.Z) - A.X * (B.dbl.Z * B.dbl.Z) ≠ 0 := fun hx => by
    by_cases hy : B.dbl.Y * A.Z * (A.Z * A.Z) - A.Y * B.dbl.Z * (B.dbl.Z * B.dbl.Z) = 0
    · exact h3 (Window5.zmul_dvd hC hO hP hP0 (InvJ.same hC hA hD hz1 hz2 hx hy))
    · have := InvJ.opposite hC on1 on2 hA hD hz1 hz2 hx hy
      rw [hC.add_zmul hP, ← zmul_zero' P] at this
      have := Window5.zmul_dvd hC hO hP hP0 this
      rw [Int.sub_zero] at this
      exact h4 this
  rw [← hC.add_zmul hP]
  exact InvJ.add_ne hC ha on1 on2 hA hD hz1 hz2 hh

end

end VG.Proof.Weierstrass
