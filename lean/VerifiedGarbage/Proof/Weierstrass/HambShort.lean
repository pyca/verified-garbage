module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb of two rounds with combs of any widths

`HambSafeTwo.lean`'s comb reads `N = 2 nc t` bits, so that its bound
`2^N < 2 n` holds only where the order `n` has `N` bits for some `nc` and
`t`. Here each round is a list of combs' widths `ts` (bottom comb first), so
that round `i` reads `ts.sum` bits `2 q + i`: comb `c` starts at position
`gStart ts c` and reads its `ts[c]` teeth, its digit `gDig` the signs of its
bits times `4^q`. With round `1`'s widths `ts1` and round `0`'s `ts0`,
`ts0.sum` being `ts1.sum` or `ts1.sum + 1`, the comb reads all
`N = ts0.sum + ts1.sum` bits (`gTotal`), any `N`: a top comb narrower than
the rest, and for odd `N` round `0` one bit longer.

A comb's digit is a row's entry, negated for a clear top tooth (`gDig_eq`):
the row of `[hValQ t 2 (2 b) m]P` for its start `b` and width `t`, which
`hamb_row_of_check` checks; combs of the same start and width share one.

One accumulator adds round `1`'s digits, comb `ts1.length - 1` first, doubles,
then adds round `0`'s: with `2^N < 2 n`, every mixed addition adds neither `O`
nor a point to itself (`gamb_r1`, `gamb_r0`) but the last, which does exactly
when `n` divides `z - d = 2 B + 1 - 2^N - 2 d` (`gamb_last`, `gTotal`): for
two scalars. The argument is `HambSafeTwo`'s, on positions rather than combs;
round `0`'s top position, when it has one more, has no round `1` digit, so
that `|z| ≤ (4^M - 1) + 4^M = 2^N - 1` still.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## Combs of any widths -/

/-- The first position of comb `c` of the widths `ts`. -/
def gStart (ts : List Nat) (c : Nat) : Nat := (ts.take c).sum

/-- The digit of the comb of `t` teeth from position `b`, in round `i` of two:
`Σ_{j<t} ε_{2(b+j)+i} 4^(b+j)`. -/
def gDig (B b t i : Nat) : Int := isum (fun j => hEps B ((b + j) * 2 + i) * 2 ^ ((b + j) * 2)) t

/-- The digits of combs `j` on, of the widths `ts`, in round `i`. -/
def gPart (B : Nat) (ts : List Nat) (i j : Nat) : Int :=
  isum (fun x => gDig B (gStart ts (j + x)) (ts.getD (j + x) 0) i) (ts.length - j)

/-- Every comb has a tooth. -/
def TeethOk (ts : List Nat) : Prop := ∀ c < ts.length, 1 ≤ ts.getD c 0

theorem gStart_zero (ts : List Nat) : gStart ts 0 = 0 := by simp [gStart]

theorem gStart_succ {ts : List Nat} {c : Nat} (hc : c < ts.length) :
    gStart ts (c + 1) = gStart ts c + ts.getD c 0 := by
  unfold gStart
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hc, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hc]
  simp only [Option.toList, List.sum_cons, List.sum_nil, Nat.add_zero, Option.getD_some]

theorem gStart_len (ts : List Nat) : gStart ts ts.length = ts.sum := by simp [gStart]

theorem gStart_mono {ts : List Nat} : ∀ {c d : Nat}, c ≤ d → d ≤ ts.length → gStart ts c ≤ gStart ts d
  | c, d, h, hd => by
    induction d with
    | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
    | succ d ih =>
      rcases Nat.eq_or_lt_of_le h with e | e
      · rw [e]; exact Nat.le_refl _
      · rw [gStart_succ (by omega_using [hd])]
        have := ih (by omega_using [e]) (by omega_using [hd]); omega_using [this]

/-- A comb with a tooth starts below the end. -/
theorem gStart_lt {ts : List Nat} (h : TeethOk ts) {c : Nat} (hc : c < ts.length) :
    gStart ts c < ts.sum := by
  have h1 := gStart_succ hc
  have h2 := gStart_mono (ts := ts) (show c + 1 ≤ ts.length by omega_using [hc]) (Nat.le_refl _)
  rw [gStart_len] at h2
  have := h c hc; omega_using [h1, h2, this]

/-- The digit as a sum over positions, to any `M ≥ b + t`. -/
theorem gDig_qsum (B b t i : Nat) {M : Nat} (hM : b + t ≤ M) :
    gDig B b t i = qsum (fun q => if b ≤ q ∧ q < b + t then hEps B (q * 2 + i) else 0) M := by
  have e : qsum (fun q => if b ≤ q ∧ q < b + t then hEps B (q * 2 + i) else 0) (b + t) =
      gDig B b t i := by
    rw [qsum_shift, qsum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])]), Int.zero_add]
    unfold gDig qsum
    rw [← isum_mul_left]
    refine isum_congr fun j hj => ?_
    dsimp only
    rw [ite_eq_left (by omega_using [hj]), Nat.add_mul, Int.pow_add]
    grind
  rw [← e]
  exact (qsum_ext hM fun q hq => ite_eq_right (by omega_using [hq])).symm

theorem gPart_top (B : Nat) (ts : List Nat) (i : Nat) : gPart B ts i ts.length = 0 := by
  simp [gPart, isum]

theorem gPart_step {B : Nat} {ts : List Nat} {i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ ts.length) :
    gPart B ts i (j - 1) = gDig B (gStart ts (j - 1)) (ts.getD (j - 1) 0) i + gPart B ts i j := by
  unfold gPart
  rw [show ts.length - (j - 1) = ts.length - j + 1 by omega_using [h1, hj], isum_succ', Nat.add_zero]
  exact congrArg _ (isum_congr fun x _ => by rw [show j - 1 + (x + 1) = j + x by omega_using [h1]])

/-- The digits of combs `j` on, as a sum over the positions from comb `j`'s. -/
theorem gPart_qsum (B : Nat) (ts : List Nat) (i : Nat) : ∀ j, j ≤ ts.length →
    gPart B ts i j = qsum (fun q => if gStart ts j ≤ q then hEps B (q * 2 + i) else 0) ts.sum
  | j, hj => by
    induction h : ts.length - j generalizing j with
    | zero =>
      have : j = ts.length := by omega_using [h, hj]
      subst this
      rw [gPart_top, gStart_len, qsum_zero (fun q hq => by rw [ite_eq_right (by omega_using [hq])])]
    | succ m ih =>
      have hj1 : j < ts.length := by omega_using [h]
      have e := gPart_step (B := B) (ts := ts) (i := i) (show 1 ≤ j + 1 by omega_using []) hj1
      rw [Nat.add_sub_cancel] at e
      have hs := gStart_succ hj1
      have hle := gStart_mono (ts := ts) (show j + 1 ≤ ts.length by omega_using [hj1]) (Nat.le_refl _)
      rw [gStart_len] at hle
      rw [e, ih (j + 1) hj1 (by omega_using [h]), gDig_qsum B (gStart ts j) (ts.getD j 0) i
        (show gStart ts j + ts.getD j 0 ≤ ts.sum by omega_using [hs, hle]), ← qsum_add]
      refine qsum_congr fun q _ => ?_
      rw [hs]
      repeat' split
      all_goals omega

/-- A round's digits, all of them. -/
theorem gPart_zero_qsum (B : Nat) (ts : List Nat) (i : Nat) :
    gPart B ts i 0 = qsum (fun q => hEps B (q * 2 + i)) ts.sum := by
  rw [gPart_qsum B ts i 0 (Nat.zero_le _), gStart_zero]
  exact qsum_congr fun q _ => by simp

/-! ## All the bits -/

/-- `Σ_{p<2M} f_p 2^p` is the even positions' sum plus twice the odd ones'. -/
theorem isum_interleave (f : Nat → Int) (M : Nat) :
    isum (fun p => f p * 2 ^ p) (M * 2) = qsum (fun q => f (q * 2)) M + 2 * qsum (fun q => f (q * 2 + 1)) M := by
  rw [isum_block]
  unfold qsum
  rw [← isum_mul_left, ← isum_add_fn]
  refine isum_congr fun q _ => ?_
  simp only [isum, Int.zero_add, Nat.add_zero, Int.pow_succ]
  grind

/-- The two rounds read the `N = ts0.sum + ts1.sum` bits: round `0` the even
ones, round `1` the odd. -/
theorem gTotal (B : Nat) {ts0 ts1 : List Nat} (h : ts0.sum = ts1.sum ∨ ts0.sum = ts1.sum + 1) :
    2 * gPart B ts1 1 0 + gPart B ts0 0 0 =
      2 * ((B % 2 ^ (ts0.sum + ts1.sum) : Nat) : Int) + 1 - 2 ^ (ts0.sum + ts1.sum) := by
  rw [← isum_eps, gPart_zero_qsum, gPart_zero_qsum]
  rcases h with h | h
  · rw [h, show ts1.sum + ts1.sum = ts1.sum * 2 by omega_using [], isum_interleave]
    simp only [Nat.add_zero]; omega_using []
  · rw [h, show ts1.sum + 1 + ts1.sum = ts1.sum * 2 + 1 by omega_using [], isum, isum_interleave]
    have e : qsum (fun q => hEps B (q * 2 + 0)) (ts1.sum + 1) =
        qsum (fun q => hEps B (q * 2 + 0)) ts1.sum + hEps B (ts1.sum * 2) * 2 ^ (ts1.sum * 2) := rfl
    rw [e]; simp only [Nat.add_zero]; omega_using []

/-! ## The digits as entries -/

/-- The low teeth of the comb of `t` teeth from `b` in round `i`. -/
def gLow (B b t i : Nat) : Nat := hornerS (hBitN B) 2 (b * 2 + i) (t - 1)

/-- Its top tooth. -/
def gTop (B b t i : Nat) : Bool := B.testBit (b * 2 + i + (t - 1) * 2)

/-- Its entry: the low teeth, or their complement for a clear top tooth. -/
def gEnt (B b t i : Nat) : Nat := if gTop B b t i then gLow B b t i else 2 ^ (t - 1) - 1 - gLow B b t i

theorem gLow_lt (B b t i : Nat) : gLow B b t i < 2 ^ (t - 1) := hornerS_lt (hBitN_le B) 2 _ _

theorem gEnt_lt (B b t i : Nat) : gEnt B b t i < 2 ^ (t - 1) := by
  have := gLow_lt B b t i
  have := Nat.two_pow_pos (t - 1)
  unfold gEnt; split <;> omega_arith

/-- The digit is entry `gEnt` of the row from `4^b`, negated for a clear top tooth. -/
theorem gDig_eq {t : Nat} (ht : 1 ≤ t) (B b i : Nat) :
    gDig B b t i = (if gTop B b t i then 1 else -1) * hValQ t 2 (b * 2) (gEnt B b t i) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega_using [ht]⟩
  have e : ∀ j, hEps B ((b + j) * 2 + i) * 2 ^ ((b + j) * 2) =
      2 ^ (b * 2) * (hEps B (b * 2 + i + j * 2) * 2 ^ (j * 2)) := fun j => by
    rw [Nat.add_mul, Int.pow_add, show b * 2 + j * 2 + i = b * 2 + i + j * 2 by omega_using []]
    grind
  unfold gDig
  rw [isum, isum_congr (fun j _ => e j), isum_mul_left, isum_teeth, e]
  have htop : hEps B (b * 2 + i + t * 2) = if gTop B b (t + 1) i then 1 else -1 := rfl
  have hl : hornerS (hBitN B) 2 (b * 2 + i) t = gLow B b (t + 1) i := rfl
  have hv : ∀ m, hValQ (t + 1) 2 (b * 2) m = 2 ^ (b * 2) * (2 ^ (t * 2) + hSv 2 m t) := fun _ => rfl
  have hlt : gLow B b (t + 1) i < 2 ^ t := gLow_lt B b (t + 1) i
  rw [htop, hl, hv]
  unfold gEnt
  cases gTop B b (t + 1) i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (t + 1 - 1) = t from rfl, hSv_compl 2 t _ hlt]
    grind
  · simp only [↓reduceIte]
    grind

/-! ## The additions -/

/-- `n` odd divides no sum of digits whose first is `±2`, below `2 n`. -/
theorem qsum_ndvd2 {g : Nat → Int} (h0 : g 0 = 2 ∨ g 0 = -2) {M n : Nat} (hM : 1 ≤ M)
    (hb : qsum g M < 2 * n ∧ -(2 * (n : Int)) < qsum g M) (hodd : n % 2 = 1) : ¬ (n : Int) ∣ qsum g M := by
  rintro ⟨m, hm⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega_using [hM]⟩
  have hs := qsum_succ' g b
  obtain ⟨u1, u2⟩ := hb
  rw [hm] at hs u1 u2
  generalize qsum (fun x => g (1 + x)) b = r at hs
  have hodd' : (n : Int) % 2 = 1 := by exact_mod_cast hodd
  rcases Int.lt_trichotomy m 0 with h | h | h
  · have hm1 : m = -1 := by
      refine Classical.byContradiction fun hne => ?_
      have : (n : Int) * m ≤ -2 * n := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -2 by omega_using [h, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) (-2)] at this; exact this
      omega_using [this, u2]
    rw [hm1, Int.mul_neg, Int.mul_one] at hs
    rcases h0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs, hodd']
  · rw [h, Int.mul_zero] at hs
    rcases h0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs]
  · have hm1 : m = 1 := by
      refine Classical.byContradiction fun hne => ?_
      have : 2 * (n : Int) ≤ n * m := by
        have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega_using [h, hne]) (Int.natCast_nonneg n)
        rw [Int.mul_comm (n : Int) 2] at this; exact this
      omega_using [this, u1]
    rw [hm1, Int.mul_one] at hs
    rcases h0 with h1 | h1 <;> rw [h1] at hs <;> omega_using [hs, hodd']

/-- Digits in `[-3, 3]` below `M`, and one in `[-1, 1]` at `M`: the sum to
`M + 1` is at most `2^(2M + 1) - 1` in absolute value. -/
theorem qsum_bound31 {g : Nat → Int} {M : Nat} (hg : ∀ q < M, -3 ≤ g q ∧ g q ≤ 3) (hgM : -1 ≤ g M ∧ g M ≤ 1) :
    qsum g (M + 1) ≤ 2 ^ (M * 2 + 1) - 1 ∧ -(2 ^ (M * 2 + 1) - 1) ≤ qsum g (M + 1) := by
  have hb := qsum_bound3 (g := fun q => if q < M then g q else 0)
    (fun q => by
      by_cases h : q < M
      · rw [ite_eq_left h]; exact hg q h
      · rw [ite_eq_right h]; decide) M
  rw [qsum_congr (g := g) (fun q hq => by rw [ite_eq_left hq])] at hb
  have e : qsum g (M + 1) = qsum g M + g M * 2 ^ (M * 2) := rfl
  have hp : (0 : Int) < 2 ^ (M * 2) := Int.pow_pos (by decide)
  have l1 : g M * 2 ^ (M * 2) ≤ 2 ^ (M * 2) := by
    have := Int.mul_le_mul_of_nonneg_right hgM.2 (Int.le_of_lt hp); rwa [Int.one_mul] at this
  have l2 : -2 ^ (M * 2) ≤ g M * 2 ^ (M * 2) := by
    have := Int.mul_le_mul_of_nonneg_right hgM.1 (Int.le_of_lt hp); rwa [Int.neg_mul, Int.one_mul] at this
  rw [e, Int.pow_succ]
  obtain ⟨b1, b2⟩ := hb
  generalize (2 : Int) ^ (M * 2) = P at *
  generalize qsum g M = S at *
  constructor <;> omega_using [b1, b2, l1, l2]

/-- `x` where `a ≤ q`, less `x` where `c ≤ q < a`: in `[-1, 1]` for `x = ±1`. -/
theorem pm_bound' {x : Int} (hx : x = 1 ∨ x = -1) {a c q : Nat} (_ : True) :
    -1 ≤ (if a ≤ q then x else 0) + -(if c ≤ q ∧ q < a then x else 0) ∧
      (if a ≤ q then x else 0) + -(if c ≤ q ∧ q < a then x else 0) ≤ 1 := by
  repeat' split
  all_goals omega_using [hx]

variable {B n : Nat} {ts0 ts1 : List Nat}

/-- Round `1`: before comb `j - 1` (`1 ≤ j < ts1.length`), the sum of combs `j`
on, and that less comb `j - 1`'s digit, are not multiples of `n`. -/
theorem gamb_r1 (h1 : TeethOk ts1) (hM : ts1.sum ≤ ts0.sum) (hn : 2 ^ (ts0.sum + ts1.sum) < 2 * n)
    {j : Nat} (hj1 : 1 ≤ j) (hj : j < ts1.length) :
    ¬ (n : Int) ∣ gPart B ts1 1 j ∧
      ¬ (n : Int) ∣ (gPart B ts1 1 j - gDig B (gStart ts1 (j - 1)) (ts1.getD (j - 1) 0) 1) := by
  have hn1 : 2 ^ (ts1.sum * 2) < 2 * n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show ts1.sum * 2 ≤ ts0.sum + ts1.sum by omega_using [hM])
    omega_using [this, hn]
  have hjs := gStart_lt h1 hj
  refine ⟨?_, ?_⟩
  · rw [gPart_qsum B ts1 1 j (Nat.le_of_lt hj)]
    refine qsum_ndvd1 (a := gStart ts1 j) (fun q => ?_) (fun q hq => by rw [ite_eq_right (by omega_using [hq])])
      (by rw [ite_eq_left (Nat.le_refl _)]; exact hEps_pm _ _) hjs hn1
    split
    · rcases hEps_pm B (q * 2 + 1) with h | h <;> rw [h] <;> decide
    · decide
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega_using [hj1]⟩
    have hc : c < ts1.length := by omega_using [hj]
    have hs := gStart_succ hc
    have hc1 := h1 c hc
    rw [Nat.add_sub_cancel, gPart_qsum B ts1 1 (c + 1) (Nat.le_of_lt hj),
      gDig_qsum B (gStart ts1 c) (ts1.getD c 0) 1 (M := ts1.sum) (by omega_using [hs, hjs]),
      Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add]
    refine qsum_ndvd1 (a := gStart ts1 c) (fun q => ?_) (fun q hq => ?_) ?_ (by omega_using [hs, hjs, hc1]) hn1
    · rw [hs]
      exact pm_bound' (hEps_pm B _) (by omega_using [])
    · rw [hs, ite_eq_right (by omega_using [hq, hc1]), ite_eq_right (by omega_using [hq])]; decide
    · rw [hs, ite_eq_right (by omega_using [hc1]), ite_eq_left ⟨Nat.le_refl _, by omega_using [hc1]⟩]
      rcases hEps_pm B (gStart ts1 c * 2 + 1) with h | h <;> rw [h] <;> decide

/-- Round `0`'s sums: digits in `[-3, 3]` below `M1`, in `[-1, 1]` from `M1`,
over `M0 ∈ {M1, M1 + 1}` positions, are below `2^(M0 + M1)`. -/
theorem qsum_bound0 {g : Nat → Int} {M0 M1 n : Nat} (hg : ∀ q < M1, -3 ≤ g q ∧ g q ≤ 3)
    (hg1 : ∀ q, M1 ≤ q → -1 ≤ g q ∧ g q ≤ 1) (hM : M0 = M1 ∨ M0 = M1 + 1) (hn : 2 ^ (M0 + M1) < 2 * n) :
    qsum g M0 < 2 * n ∧ -(2 * (n : Int)) < qsum g M0 := by
  have hn' : ((2 ^ (M0 + M1) : Nat) : Int) < 2 * n := by exact_mod_cast hn
  push_cast at hn'
  rcases hM with rfl | rfl
  · have hb := qsum_bound3 (g := fun q => if q < M0 then g q else 0)
      (fun q => by
        by_cases h : q < M0
        · rw [ite_eq_left h]; exact hg q h
        · rw [ite_eq_right h]; decide) M0
    rw [qsum_congr (g := g) (fun q hq => by rw [ite_eq_left hq])] at hb
    rw [show M0 + M0 = M0 * 2 by omega_using []] at hn'
    constructor <;> omega_using [hb.1, hb.2, hn']
  · have hb := qsum_bound31 hg (hg1 M1 (Nat.le_refl _))
    rw [show M1 + 1 + M1 = M1 * 2 + 1 by omega_using []] at hn'
    constructor <;> omega_using [hb.1, hb.2, hn']

/-- Twice round `1`'s digits, as a sum over round `0`'s `M0 ≥ ts1.sum` positions. -/
theorem gPart1_qsum (B : Nat) (ts1 : List Nat) {M0 : Nat} (hM : ts1.sum ≤ M0) :
    2 * gPart B ts1 1 0 = qsum (fun q => 2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) M0 := by
  rw [gPart_zero_qsum, qsum_ext (g := fun q => 2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) hM
    (fun q hq => by rw [ite_eq_right (by omega_using [hq]), Int.mul_zero])]
  unfold qsum
  rw [← isum_mul_left]
  exact isum_congr fun q hq => by dsimp only; rw [ite_eq_left hq, Int.mul_assoc]

/-- Comb `j ≥ 1` starts after position `0`. -/
theorem gStart_pos {ts : List Nat} (h : TeethOk ts) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ ts.length) :
    1 ≤ gStart ts j := by
  have h0 : 0 < ts.length := by omega_using [hj1, hj]
  have e := gStart_succ h0
  rw [gStart_zero, Nat.zero_add] at e
  have hm := gStart_mono (ts := ts) hj1 hj
  have h1 := h 0 h0
  omega_using [e, hm, h1]

/-- Round `0`, after the doubling: before comb `j - 1` (`1 ≤ j ≤ ts0.length`),
`z = 2 (round 1) + combs j on` is not a multiple of odd `n`, nor (but for
`j = 1`, comb `0`, the last addition) is `z` less comb `j - 1`'s digit. -/
theorem gamb_r0 (h0 : TeethOk ts0) (h1 : TeethOk ts1) (h1n : 1 ≤ ts1.length)
    (hM : ts0.sum = ts1.sum ∨ ts0.sum = ts1.sum + 1) (hn : 2 ^ (ts0.sum + ts1.sum) < 2 * n)
    (hodd : n % 2 = 1) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ ts0.length) :
    ¬ (n : Int) ∣ (2 * gPart B ts1 1 0 + gPart B ts0 0 j) ∧
      (2 ≤ j → ¬ (n : Int) ∣ (2 * gPart B ts1 1 0 + gPart B ts0 0 j -
        gDig B (gStart ts0 (j - 1)) (ts0.getD (j - 1) 0) 0)) := by
  have hM1 : ts1.sum ≤ ts0.sum := by omega_using [hM]
  have hs1 : 1 ≤ ts1.sum := by have := gStart_lt h1 (show 0 < ts1.length by omega_using [h1n]); omega_using [this]
  have hsj := gStart_pos h0 hj1 hj
  have hM0 : 1 ≤ ts0.sum := by
    have := gStart_mono (ts := ts0) hj (Nat.le_refl _); rw [gStart_len] at this; omega_using [this, hsj]
  have hpm : ∀ q, (2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) = 2 * hEps B (q * 2 + 1) ∨
      (2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) = 0 := fun q => by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he : ∀ q, (2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) = 2 * hEps B (q * 2 + 1) ∧ q < ts1.sum ∨
      (2 * if q < ts1.sum then hEps B (q * 2 + 1) else 0) = 0 ∧ ts1.sum ≤ q := fun q => by
    by_cases h : q < ts1.sum
    · exact Or.inl ⟨by rw [ite_eq_left h], h⟩
    · exact Or.inr ⟨by rw [ite_eq_right h]; rfl, by omega_using [h]⟩
  refine ⟨?_, fun hj2 => ?_⟩
  · rw [gPart1_qsum B ts1 hM1, gPart_qsum B ts0 0 j hj, ← qsum_add]
    refine qsum_ndvd2 ?_ hM0 (qsum_bound0 (M1 := ts1.sum) (fun q hq => ?_) (fun q hq => ?_) hM hn) hodd
    · rw [ite_eq_left (show (0 : Nat) < ts1.sum by omega_using [hs1]), ite_eq_right (by omega_using [hsj])]
      rcases hEps_pm B (0 * 2 + 1) with h | h <;> rw [h] <;> decide
    · rw [ite_eq_left hq]
      rcases hEps_pm B (q * 2 + 1) with h | h <;> rw [h] <;> split <;>
        (try rcases hEps_pm B (q * 2 + 0) with h' | h' <;> rw [h']) <;> decide
    · rw [ite_eq_right (by omega_using [hq])]
      split
      · rcases hEps_pm B (q * 2 + 0) with h' | h' <;> rw [h'] <;> decide
      · decide
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega_using [hj1]⟩
    have hc : c < ts0.length := by omega_using [hj]
    have hs := gStart_succ hc
    have hcs := gStart_pos h0 (show 1 ≤ c by omega_using [hj2]) (Nat.le_of_lt hc)
    have hle := gStart_mono (ts := ts0) hj (Nat.le_refl _)
    rw [gStart_len] at hle
    rw [Nat.add_sub_cancel, gPart1_qsum B ts1 hM1, gPart_qsum B ts0 0 (c + 1) hj,
      gDig_qsum B (gStart ts0 c) (ts0.getD c 0) 0 (M := ts0.sum) (by omega_using [hs, hle]),
      Int.sub_eq_add_neg, ← qsum_neg, ← qsum_add, ← qsum_add]
    refine qsum_ndvd2 ?_ hM0 (qsum_bound0 (M1 := ts1.sum) (fun q hq => ?_) (fun q hq => ?_) hM hn) hodd
    · rw [ite_eq_left (show (0 : Nat) < ts1.sum by omega_using [hs1]), hs, ite_eq_right (by omega_using [hcs]),
        ite_eq_right (by omega_using [hcs])]
      rcases hEps_pm B (0 * 2 + 1) with h | h <;> rw [h] <;> decide
    · rw [ite_eq_left hq, hs]
      have hb := pm_bound' (a := gStart ts0 c + ts0.getD c 0) (c := gStart ts0 c) (q := q)
        (hEps_pm B (q * 2 + 0)) trivial
      rcases hEps_pm B (q * 2 + 1) with h | h <;> rw [h] <;> omega_using [hb.1, hb.2]
    · rw [ite_eq_right (by omega_using [hq]), hs]
      have hb := pm_bound' (a := gStart ts0 c + ts0.getD c 0) (c := gStart ts0 c) (q := q)
        (hEps_pm B (q * 2 + 0)) trivial
      omega_using [hb.1, hb.2]

/-- Round `0`, comb `0`, the last addition: `z - d` is all the digits less
twice `d`, so that it is a multiple of `n` exactly when
`2 B + 1 - 2^N ≡ 2 d (mod n)` (`gTotal`). -/
theorem gamb_last (h : 1 ≤ ts0.length) :
    2 * gPart B ts1 1 0 + gPart B ts0 0 1 - gDig B 0 (ts0.getD 0 0) 0 =
      (2 * gPart B ts1 1 0 + gPart B ts0 0 0) - 2 * gDig B 0 (ts0.getD 0 0) 0 := by
  have e := gPart_step (B := B) (ts := ts0) (i := 0) (j := 1) (by decide) h
  rw [Nat.sub_self, gStart_zero] at e
  rw [e]; omega_using []

/-! ## The rows, checked -/

open Spec.Weierstrass

/-- Suffixes of the powers table in blocks of sixteen. The kernel shares
the reduction of each suffix across the lookups in the certificate. -/
def powerSuffix (pw : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => pw
  | k + 1 => (powerSuffix pw k).drop 16

def powerAt (pw : List (Nat × Nat)) (q : Nat) : Nat × Nat :=
  (powerSuffix pw (q / 16)).getD (q % 16) (0, 0)

private theorem powerAt_eq (pw : List (Nat × Nat)) (q : Nat) :
    powerAt pw q = pw.getD q (0, 0) := by
  have h (k : Nat) : powerSuffix pw k = pw.drop (16 * k) := by
    induction k with
    | zero => simp [powerSuffix]
    | succ k ih => rw [powerSuffix, ih, List.drop_drop, Nat.mul_succ]
  rw [powerAt, h, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.div_add_mod,
    List.getD_eq_getElem?_getD]

/-- The checks of a row of `t` teeth whose lowest is `[2^q0]P`, through the
partial sums `z` of its entry `0`, with the powers `pw` (power `q` at index
`q`) below `N`; a row of one tooth is the power itself. -/
def gRowChecks (C : Curve) (t N : Nat) (pw : List (Nat × Nat)) (q0 : Nat) (row z : List (Nat × Nat)) : Bool :=
  let P := powerAt pw
  let lt := fun (q : Nat × Nat) => decide (q.1 < C.p) && decide (q.2 < C.p)
  decide (1 ≤ t) && decide (q0 + (t - 1) * 2 < N) &&
  row.length == 2 ^ (t - 1) && row.all lt && z.length == t && z.all lt &&
  z.getD 0 (0, 0) == P (q0 + (t - 1) * 2) &&
  (List.range (t - 1)).all (fun j => chordOk C.p (z.getD j (0, 0)).1 (z.getD j (0, 0)).2
    (negN C.p (P (q0 + j * 2))).1 (negN C.p (P (q0 + j * 2))).2
    (z.getD (j + 1) (0, 0)).1 (z.getD (j + 1) (0, 0)).2) &&
  z.getD (t - 1) (0, 0) == row.getD 0 (0, 0) &&
  (List.range (2 ^ (t - 1) - 1)).all fun m' =>
    chordOk C.p (row.getD (m' + 1 - 2 ^ (m' + 1).log2) (0, 0)).1 (row.getD (m' + 1 - 2 ^ (m' + 1).log2) (0, 0)).2
      (P (q0 + (m' + 1).log2 * 2 + 1)).1 (P (q0 + (m' + 1).log2 * 2 + 1)).2
      (row.getD (m' + 1) (0, 0)).1 (row.getD (m' + 1) (0, 0)).2

/-- The checks of `P = gh`, of its powers `pw` below `N`, and of the rows
`rows` of the starts and widths `spec`, through their partial sums `zs`, for
`n < 2^nb`. -/
def gChecks (C : Curve) (N nb : Nat) (gh : Nat × Nat) (pw : List (Nat × Nat)) (spec : List (Nat × Nat))
    (zs rows : List (List (Nat × Nat))) : Bool :=
  let P := powerAt pw
  let lt := fun (q : Nat × Nat) => decide (q.1 < C.p) && decide (q.2 < C.p)
  lt gh && onCurve C (ptN C gh) && decide (C.n < 2 ^ nb) &&
  ladZero C (Fin.ofNat C.p gh.1) (Fin.ofNat C.p gh.2) 1 C.n nb &&
  decide (2 ≤ N) && P 0 == gh && P 1 == (C.gx, C.gy) &&
  (List.range N).all (fun q => lt (P q)) &&
  (List.range (N - 1)).all (fun q => tangentOk C.p C.a (P q).1 (P q).2 (P (q + 1)).1 (P (q + 1)).2) &&
  rows.length == spec.length &&
  (List.range spec.length).all fun r =>
    gRowChecks C (spec.getD r (0, 0)).2 N pw ((spec.getD r (0, 0)).1 * 2) (rows.getD r []) (zs.getD r [])

/-- What the comb needs of its rows `rows` and of `P`: row `r`, of start `b`
and width `t` (`spec[r]`), holds the `2^(t-1)` points `[hValQ t 2 (2 b) m]P`;
`P` is on the curve, `2 P = G` and `[n]P = O`. -/
structure GRows (C : Curve) (P : Point C) (spec : List (Nat × Nat)) (rows : List (List (Nat × Nat))) : Prop where
  len : rows.length = spec.length
  wid : ∀ r < spec.length, 1 ≤ (spec.getD r (0, 0)).2
  lenR : ∀ r < spec.length, (rows.getD r []).length = 2 ^ ((spec.getD r (0, 0)).2 - 1)
  lt : ∀ r < spec.length, ∀ m < 2 ^ ((spec.getD r (0, 0)).2 - 1),
    (combAt rows r m).1 < C.p ∧ (combAt rows r m).2 < C.p
  entry : ∀ r < spec.length, ∀ m < 2 ^ ((spec.getD r (0, 0)).2 - 1),
    zmul (hValQ (spec.getD r (0, 0)).2 2 ((spec.getD r (0, 0)).1 * 2) m) P = ptN C (combAt rows r m)
  onP : onCurve C P = true
  dbl : Spec.Weierstrass.add P P = G C
  ord : mul C.n P = .infinity

variable {C : Curve}

/-- A row's checks give its entries, from the powers. -/
theorem g_row_of_check (hC : Law C) {P : Point C} (hon : onCurve C P = true) {t N q0 : Nat}
    {pw : List (Nat × Nat)} {row z : List (Nat × Nat)}
    (hpow : ∀ q < N, zmul ((2 : Int) ^ q) P = ptN C (pw.getD q (0, 0)))
    (hplt : ∀ q < N, (pw.getD q (0, 0)).1 < C.p ∧ (pw.getD q (0, 0)).2 < C.p)
    (h : gRowChecks C t N pw q0 row z = true) :
    1 ≤ t ∧ row.length = 2 ^ (t - 1) ∧
    (∀ m < 2 ^ (t - 1), (row.getD m (0, 0)).1 < C.p ∧ (row.getD m (0, 0)).2 < C.p) ∧
    ∀ m < 2 ^ (t - 1), zmul (hValQ t 2 q0 m) P = ptN C (row.getD m (0, 0)) := by
  simp only [gRowChecks, powerAt_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨ht, hN, hrl, hrlt, hzl, hzlt, hz0, hzc, hzt, hent⟩ := h
  have hq : ∀ j < t, q0 + j * 2 < N := fun j hj => by
    have : j * 2 ≤ (t - 1) * 2 := Nat.mul_le_mul_right 2 (by omega_using [hj])
    omega_using [this, hN]
  have hzlt' : ∀ j < t, (z.getD j (0, 0)).1 < C.p ∧ (z.getD j (0, 0)).2 < C.p :=
    fun j hj => hzlt _ (getD_mem' (by rw [hzl]; exact hj))
  have hrlt' : ∀ m < 2 ^ (t - 1), (row.getD m (0, 0)).1 < C.p ∧ (row.getD m (0, 0)).2 < C.p :=
    fun m hm => hrlt _ (getD_mem' (by rw [hrl]; exact hm))
  refine ⟨ht, hrl, hrlt', ?_⟩
  have hz : ∀ j < t, zmul (2 ^ (q0 + (t - 1) * 2) - isum (fun j => 2 ^ (q0 + j * 2)) j) P =
      ptN C (z.getD j (0, 0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [isum, Int.sub_zero, hpow _ (hq _ (by omega_using [ht])), hz0]
    | succ j ih =>
      intro hj
      rw [isum, show ∀ a b c : Int, a - (b + c) = a - b + -c from fun a b c => by omega_using [],
        ← hC.add_zmul hon, ih (by omega_using [hj]), zmul_neg, hpow _ (hq _ (by omega_using [hj])),
        negPt_ptN (hplt _ (hq _ (by omega_using [hj]))).2]
      have hpl := hplt _ (hq j (by omega_using [hj]))
      exact hC.chord (hzlt' j (by omega_using [hj])).1 hpl.1 (hzlt' j (by omega_using [hj])).2
        (hzlt' (j + 1) hj).1 (hzc j (by omega_using [hj]))
  have h0 : zmul (hValQ t 2 q0 0) P = ptN C (row.getD 0 (0, 0)) := by
    rw [hValQ_zero, hz (t - 1) (by omega_using [ht])]
    exact congrArg (ptN C) hzt
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact h0
    · have hb1 := Nat.log2_self_le (Nat.ne_of_gt h)
      have hb2 := Nat.lt_log2_self (n := m)
      have hbt : m.log2 < t - 1 := by
        have := Nat.lt_of_le_of_lt hb1 hm
        exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
      have hx : m - 2 ^ m.log2 < 2 ^ m.log2 := by rw [Nat.pow_succ] at hb2; omega_using [hb1, hb2]
      have em : m = m - 2 ^ m.log2 + 2 ^ m.log2 := by omega_using [hb1]
      have hm' : m - 2 ^ m.log2 < m := by have := Nat.two_pow_pos m.log2; omega_using [this, hb1]
      have hqb : q0 + m.log2 * 2 + 1 < N := by
        have := hq (m.log2 + 1) (by omega_using [hbt])
        rw [Nat.succ_mul] at this; omega_using [this]
      rw [em, hValQ_add_pow hbt hx, ← hC.add_zmul hon, ih _ hm' (by omega_using [hm', hm]), hpow _ hqb]
      have hc := hent (m - 1) (by omega_using [h, hm])
      rw [Nat.sub_add_cancel h] at hc
      rw [← em]
      have hpl := hplt _ hqb
      exact hC.chord (hrlt' _ (by omega_using [hm', hm])).1 hpl.1 (hrlt' _ (by omega_using [hm', hm])).2
        (hrlt' m hm).1 hc

/-- The checks give the facts the comb needs of its rows. -/
theorem gRows_of_check (hC : Law C) {N nb : Nat} {gh : Nat × Nat} {pw : List (Nat × Nat)}
    {spec : List (Nat × Nat)} {zs rows : List (List (Nat × Nat))}
    (h : gChecks C N nb gh pw spec zs rows = true) : GRows C (ptN C gh) spec rows := by
  simp only [gChecks, powerAt_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hg1, hg2, hon, hnb, hlad, hN, hp0, hp1, hplt, htan, hlen, hrows⟩ := h
  have hpow : ∀ q < N, zmul ((2 : Int) ^ q) (ptN C gh) = ptN C (pw.getD q (0, 0)) := by
    intro q
    induction q with
    | zero => intro _; rw [Int.pow_zero, zmul_one, hp0]
    | succ q ih =>
      intro hq
      have := ih (by omega_using [hq])
      rw [Int.pow_succ, Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, this]
      exact hC.tangent (hplt _ hq).1 (htan q (by omega_using [hq]))
  have hrow := fun r hr => g_row_of_check hC hon hpow hplt (hrows r hr)
  refine ⟨hlen, fun r hr => (hrow r hr).1, fun r hr => (hrow r hr).2.1, fun r hr m hm => (hrow r hr).2.2.1 m hm,
    fun r hr m hm => (hrow r hr).2.2.2 m hm, hon, ?_, ?_⟩
  · have := hpow 1 (by omega_using [hN])
    rw [Int.pow_one, show (2 : Int) = 1 + 1 from rfl, ← hC.add_zmul hon, zmul_one, hp1] at this
    exact this
  · exact mul_of_ladRep hC hon (rep_affine' hC _ _) hnb (beq_iff_eq.mp (by rw [← ladZero_eq]; exact hlad))

/-- A comb's point: its row's entry, negated for a clear top tooth. -/
theorem gDig_pt {P : Point C} {spec : List (Nat × Nat)} {rows : List (List (Nat × Nat))} (hR : GRows C P spec rows)
    {r : Nat} (hr : r < spec.length) (B i : Nat) :
    zmul (gDig B (spec.getD r (0, 0)).1 (spec.getD r (0, 0)).2 i) P =
      if gTop B (spec.getD r (0, 0)).1 (spec.getD r (0, 0)).2 i then
        ptN C (combAt rows r (gEnt B (spec.getD r (0, 0)).1 (spec.getD r (0, 0)).2 i))
      else negPt (ptN C (combAt rows r (gEnt B (spec.getD r (0, 0)).1 (spec.getD r (0, 0)).2 i))) := by
  rw [gDig_eq (hR.wid r hr), ← hR.entry r hr _ (gEnt_lt _ _ _ _)]
  cases gTop B (spec.getD r (0, 0)).1 (spec.getD r (0, 0)).2 i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]; exact zmul_neg P _
  · simp only [↓reduceIte, Int.one_mul]

end VG.Proof.Weierstrass
