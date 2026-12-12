module

public import VerifiedGarbage.Impl.P521.HComb6STable
public import VerifiedGarbage.Proof.P521.HComb6
public import VerifiedGarbage.Proof.Weierstrass.HambShortS
public import VerifiedGarbage.Proof.Weierstrass.HambDec
import VerifiedGarbage.Proof.Framework.Omega

/-! # p521: the six-tooth signed comb's tables with a top comb of three teeth, checked

`Impl.P521.hcomb6s` is `Impl.P521.hcomb6`'s first `43` rows, which `hcomb6Ok` checks
(`Proof/P521/HComb6.lean`), and the top comb's row `Impl.P521.hcomb6Top3`, which `top3Checks`
checks by `gChecks` (`Proof/Weierstrass/HambShort.lean`), from the same powers of `P`
(`hcomb6Pw`) and the partial sums of its entry `0` (`top3Zs`): `hcomb6sRows`, the rows of the
starts and widths `sSpec 6 43 3`.

The comb reads `N = 522` bits, so `2^N` is not below `2 n` and the bounds of
`gamb_r1` and `gamb_r0` do not apply. Its sums are still below `3 n` in size: round
`1`'s, of digits `0` and `±1`, are not `0` (`s1Chk`), and round `0`'s, of digits
`2 ε₁ + ε₀`, `2 ε₁` or `2 ε₁ - ε₀`, with `2 ε₁` at the six lowest, are not `j n`
for `|j| ≤ 2` (`s0Chk`): `s6Round1`, `s6Top0` and `s6Round0`, every addition but
round `0`'s last.
-/

-- separate module: the tables' certificate, the curve's and not the target's, which the kernel
-- checks once, not with every change to a proof that uses it.

@[expose] public section

namespace VG.Proof.P521

open Spec.Weierstrass Weierstrass

/-- The partial sums of the top comb's entry `0`. -/
def top3Zs : List (Nat × Nat) := nat_pairs% [
  (1960486082194652095625663946376632916789896748723239109120523297960200085796293382783448697799837746337989752882105706096077268318474512232994644204407826303, 4065117756761662990845739697989560405284525107247709639324774284239857547964013509797658892324998945884379713325655730321218414604904870575636923736433811218),
  (512641604402575098048930025917787553553750377270846818609439893855381654940650643196639150720816559103305244395520718798878695954675525943709974692758615317, 1724880233876971284082454411243625330454982036722712711931943788222553174639102617709596006879575758513817707568220256045926940795642567339596198752422578298),
  (2061075845309768403096220685655948819071879653134924702257688639764490855690292376935324211081543129696145238471359918484997240142511131818719941050078571935, 1809843679796943108524293443981879220422132928754191218586852024978398707042422587653432444232183564659895620109673288804860542648795077616544016529119437816)]

theorem top3Checks : gChecks Spec.P521.curve 521 521 hcomb6P hcomb6Pw.flatten [(258, 3)] [top3Zs]
    [Impl.P521.hcomb6Top3] = true := by
  decide +kernel

/-- The rows of `Impl.P521.hcomb6s`: the starts and widths `sSpec 6 43 3`. -/
theorem hcomb6sRows (hL : Law Spec.P521.curve) :
    GRows Spec.P521.curve (ptN Spec.P521.curve hcomb6P) (sSpec 6 43 3) Impl.P521.hcomb6s := by
  obtain h := hcomb6Ok hL
  obtain t := gRows_of_check hL top3Checks
  have tk : ∀ r < 43, Impl.P521.hcomb6s.getD r [] = Impl.P521.hcomb6.getD r [] := fun r hr => by
    simp only [Impl.P521.hcomb6s, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp only [List.length_take, h.len]; omega_using [hr])]
    simp only [List.getElem?_take, hr, ↓reduceIte]
  have tt : Impl.P521.hcomb6s.getD 43 [] = Impl.P521.hcomb6Top3 := by
    simp only [Impl.P521.hcomb6s, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp only [List.length_take, h.len]; omega_using [])]
    simp [h.len]
  have ca : ∀ r < 43, ∀ m, combAt Impl.P521.hcomb6s r m = combAt Impl.P521.hcomb6 r m := fun r hr m => by
    simp only [combAt, tk r hr]
  have cat : ∀ m, combAt Impl.P521.hcomb6s 43 m = combAt [Impl.P521.hcomb6Top3] 0 m := fun m => by
    simp only [combAt, tt]; rfl
  refine ⟨by simp [Impl.P521.hcomb6s, h.len, sSpec_length], fun r hr => ?_, fun r hr => ?_,
    fun r hr m hm => ?_, fun r hr m hm => ?_, h.onP, h.dbl, h.ord⟩
  · rw [sSpec_length] at hr
    rcases Nat.lt_or_ge r 43 with h1 | h1
    · rw [sSpec_lo h1]; show 1 ≤ 6; decide
    · rw [show r = 43 by omega_using [hr, h1], sSpec_top]; show 1 ≤ 3; decide
  · rw [sSpec_length] at hr
    rcases Nat.lt_or_ge r 43 with h1 | h1
    · rw [sSpec_lo h1, tk r h1]; exact h.lenH r (by omega_using [h1])
    · obtain rfl : r = 43 := by omega_using [hr, h1]
      rw [sSpec_top, tt]; exact t.lenR 0 (by decide)
  · rw [sSpec_length] at hr
    rcases Nat.lt_or_ge r 43 with h1 | h1
    · rw [sSpec_lo h1] at hm; rw [ca r h1]; exact h.lt r (by omega_using [h1]) m hm
    · obtain rfl : r = 43 := by omega_using [hr, h1]
      rw [sSpec_top] at hm; rw [cat]; exact t.lt 0 (by decide) m hm
  · rw [sSpec_length] at hr
    rcases Nat.lt_or_ge r 43 with h1 | h1
    · rw [sSpec_lo h1] at hm ⊢; rw [ca r h1, ← h.entry r (by omega_using [h1]) m hm, hVal, hValQ, Nat.mul_assoc]
    · obtain rfl : r = 43 := by omega_using [hr, h1]
      rw [sSpec_top] at hm ⊢; rw [cat]; exact t.entry 0 (by decide) m hm

/-! ## The sums of the comb's additions -/

/-- Round `1`'s digits: `0` or `±1`, and `±1` in the top comb's. -/
def s1D (q : Nat) : List Int := if q < 258 then [0, 1, -1] else [1, -1]

/-- Round `0`'s digits: `±2` at the six lowest, else `±2`, `±1` or `±3`. -/
def s0D (q : Nat) : List Int := if q < 6 then [2, -2] else [2, -2, 1, -1, 3, -3]

theorem s1Chk : decCheck s1D 261 Spec.P521.curve.n 0 (fun _ => false) = true := by
  decide +kernel

theorem s0Chk : decCheck s0D 261 Spec.P521.curve.n 2 (fun _ => false) = true := by
  decide +kernel

private theorem qsum_dsumS (g : Nat → Int) (M : Nat) : qsum g M = dsum g 0 M :=
  isum_congr fun q _ => by rw [Nat.zero_add]

/-- No sum of round `1`'s digits is a multiple of `n`. -/
theorem s1_ndvd {g : Nat → Int} (hg : ∀ q < 261, (g q = 0 ∨ g q = 1 ∨ g q = -1) ∧ (258 ≤ q → g q ≠ 0)) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 261 := by
  rw [qsum_dsumS]
  refine ndvd_of_decCheck s1Chk (fun q hq => ?_) (c := 1) (fun q hq => ?_) (by decide +kernel)
  · obtain ⟨h1, h2⟩ := hg q hq
    unfold s1D
    split
    · rcases h1 with h | h | h <;> rw [h] <;> decide
    · rcases h1 with h | h | h
      · exact absurd h (h2 (by omega))
      · rw [h]; decide
      · rw [h]; decide
  · obtain ⟨h1, -⟩ := hg q hq
    omega_using [h1]

/-- No sum of round `0`'s digits is a multiple of `n`. -/
theorem s0_ndvd {g : Nat → Int}
    (hg : ∀ q < 261, (g q = 2 ∨ g q = -2 ∨ g q = 1 ∨ g q = -1 ∨ g q = 3 ∨ g q = -3) ∧ (q < 6 → g q = 2 ∨ g q = -2)) :
    ¬ (Spec.P521.curve.n : Int) ∣ qsum g 261 := by
  rw [qsum_dsumS]
  refine ndvd_of_decCheck s0Chk (fun q hq => ?_) (c := 3) (fun q hq => ?_) (by decide +kernel)
  · obtain ⟨h1, h2⟩ := hg q hq
    unfold s0D
    split
    · rcases h2 (by omega) with h | h <;> rw [h] <;> decide
    · rcases h1 with h | h | h | h | h | h <;> rw [h] <;> decide
  · obtain ⟨h1, -⟩ := hg q hq
    omega_using [h1]

theorem sTs63_sum : (sTs 6 43 3).sum = 261 := by rw [sTs_sum]

theorem sTs63_len : (sTs 6 43 3).length = 44 := by rw [sTs_length]

/-- Round `1`, before comb `j - 1`: the sum of combs `j` on, and that less comb
`j - 1`'s digit, are no multiples of `n`. -/
theorem s6Round1 (B : Nat) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ 43) :
    ¬ (Spec.P521.curve.n : Int) ∣ gPart B (sTs 6 43 3) 1 j ∧
      ¬ (Spec.P521.curve.n : Int) ∣ (gPart B (sTs 6 43 3) 1 j - hDig B 6 2 (j - 1) 1) := by
  rw [gPart_qsum B _ 1 j (by rw [sTs63_len]; omega_using [hj]), sTs_start hj, sTs63_sum]
  refine ⟨s1_ndvd fun q hq => ?_, ?_⟩
  · rcases hEps_pm B (q * 2 + 1) with a | a <;> rw [a] <;> (constructor <;> (repeat' split) <;> omega)
  · rw [hDig_qsumN B 6 (j - 1) 1 (M := 261) (by omega_using [hj, h1]), Int.sub_eq_add_neg, ← qsum_neg,
      ← qsum_add]
    refine s1_ndvd fun q hq => ?_
    rcases hEps_pm B (q * 2 + 1) with a | a <;> simp only [a] <;>
      (constructor <;> (repeat' split) <;> omega)

/-- Round `0`'s top comb, after the doubling: twice round `1`'s sum, and that
less the top comb's digit, are no multiples of `n`. -/
theorem s6Top0 (B : Nat) :
    ¬ (Spec.P521.curve.n : Int) ∣ 2 * gPart B (sTs 6 43 3) 1 0 ∧
      ¬ (Spec.P521.curve.n : Int) ∣ (2 * gPart B (sTs 6 43 3) 1 0 - gDig B (43 * 6) 3 0) := by
  rw [gPart1_qsum B _ (M0 := 261) (Nat.le_of_eq sTs63_sum), sTs63_sum]
  refine ⟨s0_ndvd fun q hq => ?_, ?_⟩
  · rcases hEps_pm B (q * 2 + 1) with a | a <;> simp only [a] <;>
      (constructor <;> (repeat' split) <;> omega)
  · rw [gDig_qsum B (43 * 6) 3 0 (M := 261) (by omega_using []), Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add]
    refine s0_ndvd fun q hq => ?_
    rcases hEps_pm B (q * 2 + 1) with a | a <;> rcases hEps_pm B (q * 2 + 0) with b | b <;> simp only [a, b] <;>
      (constructor <;> (repeat' split) <;> omega)

/-- Round `0`, before comb `j - 1`: twice round `1`'s sum and round `0`'s combs
`j` on are no multiple of `n`, nor (`j ≥ 2`) is that less comb `j - 1`'s digit. -/
theorem s6Round0 (B : Nat) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ 43) :
    ¬ (Spec.P521.curve.n : Int) ∣ (2 * gPart B (sTs 6 43 3) 1 0 + gPart B (sTs 6 43 3) 0 j) ∧
      (2 ≤ j → ¬ (Spec.P521.curve.n : Int) ∣
        (2 * gPart B (sTs 6 43 3) 1 0 + gPart B (sTs 6 43 3) 0 j - hDig B 6 2 (j - 1) 0)) := by
  rw [gPart1_qsum B _ (M0 := 261) (Nat.le_of_eq sTs63_sum), gPart_qsum B _ 0 j (by rw [sTs63_len]; omega_using [hj]),
    sTs_start hj, sTs63_sum, ← qsum_add]
  refine ⟨s0_ndvd fun q hq => ?_, fun h2 => ?_⟩
  · rcases hEps_pm B (q * 2 + 1) with a | a <;> rcases hEps_pm B (q * 2 + 0) with b | b <;> simp only [a, b] <;>
      (constructor <;> (repeat' split) <;> omega)
  · rw [hDig_qsumN B 6 (j - 1) 0 (M := 261) (by omega_using [hj, h1]), Int.sub_eq_add_neg, ← qsum_neg,
      ← qsum_add]
    refine s0_ndvd fun q hq => ?_
    rcases hEps_pm B (q * 2 + 1) with a | a <;> rcases hEps_pm B (q * 2 + 0) with b | b <;> simp only [a, b] <;>
      (constructor <;> (repeat' split) <;> omega)

end VG.Proof.P521
