module

public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: the kernel's checks of the tree comb's exceptional cases, built in parallel with the code's proofs

/-!
# The P-521 tree comb's points as signed digits

The comb of 4 combs of 7 teeth in 19 columns sums, in column `r` (from 18 down to 0), the entries of the four combs,
each the signed digit `hDig B 7 19 c r` of the scalar's bits (`leaf`), by a tree of chords: `A₀ = L₀ + L₁`,
`A₁ = L₂ + L₃`, and from the result `R` of the columns before, `U = R + A₀` and `V = R + A₁`, whose sum
`2 R + L₀ + ⋯ + L₃` is the result of the column. It is taken in the next column, so what a column leaves is `U` and `V`;
the first column's are `A₀` and `A₁`. Every chord's points are multiples of `P` whose distinct abscissas
the merged checks (`pairOkN`) show whatever the scalar, but for the last column's `U + V`, which is `[k]G` for
`0 < k < n`.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P521.TreeTerms

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms

/-- The entry of comb `c` in column `r`: the digit `hDig B 7 19 c r`. -/
def leaf (c r : Nat) : List (Nat × Nat × Int) :=
  (List.range 7).map fun j => ((c * 7 + j) * 19 + r, (c * 7 + j) * 19, 1)

def a0 (r : Nat) := leaf 0 r ++ leaf 1 r
def a1 (r : Nat) := leaf 2 r ++ leaf 3 r

/-- The result after the columns from 18 down to `r`: each comb's digit of column `r'` times `2^(r' − r)`. -/
def res (r : Nat) : List (Nat × Nat × Int) :=
  (List.range (19 - r)).flatMap fun x => (List.range 28).map fun q => (q * 19 + (r + x), q * 19, (2 ^ x : Int))

/-- The comb has 532 signs and the scalar `|K| < 2^521`: signs 520 to 530 are the opposite of sign 531, the top one
(`hEps_top`), and so are their terms. -/
def fix (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  l.map fun x => bif Nat.ble 520 x.1 && Nat.ble x.1 530 then (531, x.2.1, -x.2.2) else x

/-- `res r` with its top tooth's terms so written and merged: that tooth's signs below 520, sign 531, and the other
teeth. The checks run on this form, which has no two terms of a sign. -/
def resF (r : Nat) : List (Nat × Nat × Int) :=
  ((List.range (7 - r)).map (fun x => (513 + (r + x), 513, (2 ^ x : Int))) ++
    (bif Nat.ble 19 r then [] else [(531, 513, 2 ^ (7 - r))])) ++
  (List.range (19 - r)).flatMap fun x => (List.range 27).map fun q => (q * 19 + (r + x), q * 19, (2 ^ x : Int))

/-- Column `r`'s chords of the entries. -/
noncomputable def leafOk (n r : Nat) : Bool := pairOkN n (leaf 0 r) (leaf 1 r) && pairOkN n (leaf 2 r) (leaf 3 r)

/-- The chord of `A₀` or `A₁`, `a`, and the result before the column. In the first column, which has none, this is about
`a` alone. -/
noncomputable def addOk (n r : Nat) (a : List (Nat × Nat × Int)) : Bool :=
  wchkN n (fix a) && wchkN n (fix (wneg a) ++ resF (r + 1)) && wchkN n (fix a ++ resF (r + 1))

/-- Column `r`'s checks: besides those chords, that of what it leaves, `U` and `V`, where `V − U = A₁ − A₀` and
`U + V` is the result, left out in the last column (`r = 0`). -/
noncomputable def colOk (n r : Nat) : Bool :=
  leafOk n r && (r == 18 || wchkN n (resF (r + 1))) && (addOk n r (a0 r) && addOk n r (a1 r)) &&
    wchkN n (fix (a1 r ++ wneg (a0 r))) && (r == 0 || wchkN n (resF r))

kernel_fn colOk

theorem colOk_0 : colOk Spec.P521.n 0 = true := by lit_decide
theorem colOk_1 : colOk Spec.P521.n 1 = true := by lit_decide
theorem colOk_2 : colOk Spec.P521.n 2 = true := by lit_decide
theorem colOk_3 : colOk Spec.P521.n 3 = true := by lit_decide
theorem colOk_4 : colOk Spec.P521.n 4 = true := by lit_decide
theorem colOk_5 : colOk Spec.P521.n 5 = true := by lit_decide
theorem colOk_6 : colOk Spec.P521.n 6 = true := by lit_decide
theorem colOk_7 : colOk Spec.P521.n 7 = true := by lit_decide
theorem colOk_8 : colOk Spec.P521.n 8 = true := by lit_decide
theorem colOk_9 : colOk Spec.P521.n 9 = true := by lit_decide
theorem colOk_10 : colOk Spec.P521.n 10 = true := by lit_decide
theorem colOk_11 : colOk Spec.P521.n 11 = true := by lit_decide
theorem colOk_12 : colOk Spec.P521.n 12 = true := by lit_decide
theorem colOk_13 : colOk Spec.P521.n 13 = true := by lit_decide
theorem colOk_14 : colOk Spec.P521.n 14 = true := by lit_decide
theorem colOk_15 : colOk Spec.P521.n 15 = true := by lit_decide
theorem colOk_16 : colOk Spec.P521.n 16 = true := by lit_decide
theorem colOk_17 : colOk Spec.P521.n 17 = true := by lit_decide
theorem colOk_18 : colOk Spec.P521.n 18 = true := by lit_decide

theorem colOk_p521 : ∀ r < 19, colOk Spec.P521.n r = true := by
  intro r hr
  match r, hr with
  | 0, _ => exact colOk_0
  | 1, _ => exact colOk_1
  | 2, _ => exact colOk_2
  | 3, _ => exact colOk_3
  | 4, _ => exact colOk_4
  | 5, _ => exact colOk_5
  | 6, _ => exact colOk_6
  | 7, _ => exact colOk_7
  | 8, _ => exact colOk_8
  | 9, _ => exact colOk_9
  | 10, _ => exact colOk_10
  | 11, _ => exact colOk_11
  | 12, _ => exact colOk_12
  | 13, _ => exact colOk_13
  | 14, _ => exact colOk_14
  | 15, _ => exact colOk_15
  | 16, _ => exact colOk_16
  | 17, _ => exact colOk_17
  | 18, _ => exact colOk_18
  | r + 19, h => exact absurd h (by omega_using [])

/-! ## The terms' sums -/

theorem wsum_fix {B : Nat} (h : ∀ b, 520 ≤ b → b ≤ 530 → hEps B b = -hEps B 531) :
    ∀ l, wsum B (fix l) = wsum B l
  | [] => rfl
  | (b, e, c) :: l => by
    have ih := wsum_fix h l
    simp only [fix, List.map_cons] at ih ⊢
    by_cases hb : 520 ≤ b ∧ b ≤ 530
    · rw [show (Nat.ble 520 b && Nat.ble b 530) = true by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hb, Bool.cond_true]
      simp only [wsum, ih, h b hb.1 hb.2]
      grind
    · rw [show (Nat.ble 520 b && Nat.ble b 530) = false by
        rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hb, Bool.cond_false]
      simp only [wsum, ih]

/-- The comb's constant. -/
def c0 : Nat := (2 ^ 532 - 1 - Spec.P521.n) / 2

/-- Signs 520 to 530 of `k + c₀` are the opposite of sign 531: `2 (k + c₀) + 1 - 2^532 = 2 k - n` is below `2^521`. -/
theorem hEps_top {k : Nat} (hk : k < Spec.P521.n) (b : Nat) (h1 : 520 ≤ b) (h2 : b ≤ 530) :
    hEps (k + c0) b = -hEps (k + c0) 531 := by
  have hq : (k + c0) / 2 ^ 520 = 2047 ∨ (k + c0) / 2 ^ 520 = 2048 := by
    have hn : Spec.P521.n < 2 ^ 521 := by decide +kernel
    have hc : c0 + (Spec.P521.n + 1) / 2 = 2 ^ 531 := by decide +kernel
    generalize Spec.P521.n = n at *
    generalize c0 = c at *
    omega
  obtain ⟨i, rfl⟩ : ∃ i, b = 520 + i := ⟨b - 520, by omega_using [h1]⟩
  have e (j : Nat) : (k + c0).testBit (520 + j) = ((k + c0) / 2 ^ 520).testBit j := by
    rw [Nat.testBit_div_two_pow, Nat.add_comm 520 j]
  unfold hEps
  rw [e i, show 531 = 520 + 11 from rfl, e 11]
  have hi : i < 11 := by omega_using [h2]
  rcases hq with h | h <;> rw [h]
  · exact (by decide : ∀ i < 11, (if Nat.testBit 2047 i then (1 : Int) else -1) = -(if Nat.testBit 2047 11 then 1 else -1)) i hi
  · exact (by decide : ∀ i < 11, (if Nat.testBit 2048 i then (1 : Int) else -1) = -(if Nat.testBit 2048 11 then 1 else -1)) i hi

/-- The coefficients doubled. -/
def cdbl (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.map fun t => (t.1, t.2.1, 2 * t.2.2)

theorem wsum_cdbl (B : Nat) : ∀ l, wsum B (cdbl l) = 2 * wsum B l
  | [] => rfl
  | (b, e, c) :: l => by
    have ih := wsum_cdbl B l
    simp only [cdbl, List.map_cons, wsum] at ih ⊢
    rw [ih]; grind

/-- Column `i`'s digits of every comb: `Σ_q ε_(19 q + i) 2^(19 q)`. -/
def dsum (B i : Nat) : Int := isum (fun q => hEps B (q * 19 + i) * 2 ^ (q * 19)) 28

theorem hRound_eq (B i : Nat) : hRound B 7 19 4 i = dsum B i := by
  simp only [hRound, hDig, dsum, isum, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add, Nat.zero_mul, Nat.one_mul,
    Int.reducePow]
  omega

theorem wsum_leaf (B c r : Nat) : wsum B (leaf c r) = hDig B 7 19 c r := by
  rw [leaf, wsum_range, Int.one_mul]; rfl

theorem wsum_res_aux (B : Nat) : ∀ d r, r + d = 19 → wsum B (res r) = hHi B 7 19 4 r
  | 0, r, hd => by
    obtain rfl : r = 19 := by omega_using [hd]
    rw [hHi_top]; rfl
  | d + 1, r, hd => by
    have hlt : r < 19 := by omega_using [hd]
    have ih := wsum_res_aux B d (r + 1) (by omega_using [hd])
    have e : 19 - r = 19 - (r + 1) + 1 := by omega_using [hlt]
    rw [hHi_step hlt, hRound_eq, ← ih, res, res, e, List.range_succ_eq_map (n := 19 - (r + 1)), List.flatMap_cons,
      wsum_append, List.flatMap_map]
    have e2 : (List.range (19 - (r + 1))).flatMap (fun x => (List.range 28).map fun q =>
        (q * 19 + (r + Nat.succ x), q * 19, (2 ^ Nat.succ x : Int))) =
        cdbl ((List.range (19 - (r + 1))).flatMap fun x => (List.range 28).map fun q =>
          (q * 19 + (r + 1 + x), q * 19, (2 ^ x : Int))) := by
      rw [cdbl, List.map_flatMap]
      refine congrArg (List.flatMap · _) (funext fun x => ?_)
      rw [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, Int.pow_succ, Prod.mk.injEq, true_and]
      exact ⟨by omega_using [], by grind⟩
    rw [e2, wsum_cdbl, wsum_range, dsum]
    simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]

/-- The result's terms are the columns' rounds by Horner's rule. -/
theorem wsum_res (B : Nat) {r : Nat} (hr : r ≤ 19) : wsum B (res r) = hHi B 7 19 4 r :=
  wsum_res_aux B (19 - r) r (by omega_using [hr])

theorem wsum_split_top (B : Nat) (g : Nat → List (Nat × Nat × Int)) (h : Nat → Nat × Nat × Int) : ∀ t,
    wsum B ((List.range t).flatMap fun x => g x ++ [h x]) = wsum B ((List.range t).map h) + wsum B ((List.range t).flatMap g)
  | 0 => rfl
  | t + 1 => by
    simp only [List.range_succ, List.flatMap_append, List.map_append, wsum_append, wsum_split_top B g h t, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    omega_using []

theorem wsum_resF {B : Nat} (hB : ∀ b, 520 ≤ b → b ≤ 530 → hEps B b = -hEps B 531) {r : Nat} (hr : r ≤ 19) :
    wsum B (resF r) = hHi B 7 19 4 r := by
  have e : res r = (List.range (19 - r)).flatMap fun x =>
      ((List.range 27).map fun q => (q * 19 + (r + x), q * 19, (2 ^ x : Int))) ++ [(513 + (r + x), 513, (2 ^ x : Int))] :=
    congrArg (List.flatMap · _) (funext fun x => by rw [List.range_succ (n := 27), List.map_append]; rfl)
  rw [← wsum_res B hr, e, wsum_split_top, resF, wsum_append, ← wsum_fix hB ((List.range (19 - r)).map _), ← wsum_wnorm B (fix _),
    ← wsum_wnorm B ((List.range (7 - r)).map _ ++ _)]
  exact congrArg (wsum B · + _) ((by decide +kernel : ∀ r < 20,
    wnorm ((List.range (7 - r)).map (fun x => (513 + (r + x), 513, (2 ^ x : Int))) ++
      (bif Nat.ble 19 r then [] else [(531, 513, 2 ^ (7 - r))])) =
    wnorm (fix ((List.range (19 - r)).map fun x => (513 + (r + x), 513, (2 ^ x : Int))))) r (Nat.lt_succ_of_le hr))

/-! ## The columns' chords -/

/-- What column `r` adds to the result before it: `A₀` and `A₁`. -/
def s0 (B r : Nat) : Int := hDig B 7 19 0 r + hDig B 7 19 1 r
def s1 (B r : Nat) : Int := hDig B 7 19 2 r + hDig B 7 19 3 r

/-- The two halves that column `r` leaves. -/
def uV (B r : Nat) : Int := hHi B 7 19 4 (r + 1) + s0 B r
def vV (B r : Nat) : Int := hHi B 7 19 4 (r + 1) + s1 B r

theorem uv_sum (B : Nat) {r : Nat} (hr : r < 19) : uV B r + vV B r = hHi B 7 19 4 r := by
  rw [hHi_step hr, uV, vV, s0, s1]
  simp only [hRound, isum]
  omega_using []

theorem uv_first (B : Nat) : uV B 18 = s0 B 18 ∧ vV B 18 = s1 B 18 := by
  rw [uV, vV, hHi_top]; exact ⟨Int.zero_add _, Int.zero_add _⟩

section
open Spec.Weierstrass

/-- The abscissas that column `r`'s chords need distinct. -/
structure Col {C : Curve} (P : Point C) (B r : Nat) : Prop where
  l01 : afx (zmul (hDig B 7 19 0 r) P) ≠ afx (zmul (hDig B 7 19 1 r) P)
  l23 : afx (zmul (hDig B 7 19 2 r) P) ≠ afx (zmul (hDig B 7 19 3 r) P)
  ra : r < 18 → afx (zmul (hHi B 7 19 4 (r + 1)) P) ≠ afx (zmul (s0 B r) P)
  rb : r < 18 → afx (zmul (hHi B 7 19 4 (r + 1)) P) ≠ afx (zmul (s1 B r) P)
  uv : afx (zmul (uV B r) P) ≠ afx (zmul (vV B r) P)

theorem col_ok {P : Point Spec.P521.curve} (h : Half Spec.P521.curve P) {k r : Nat} (h0 : 1 ≤ k) (hk : k < Spec.P521.n) (hr : r < 19) :
    Col P (k + c0) r := by
  have hf := wsum_fix (hEps_top hk)
  have eR := wsum_resF (hEps_top hk) (r := r + 1) hr
  have eR' := wsum_resF (hEps_top hk) (r := r) (Nat.le_of_lt hr)
  generalize hB : k + c0 = B at hf eR eR'
  have o := colOk_p521 r hr
  have odd := h.odd
  have w {l} (q : wchkN Spec.P521.n l = true) : ¬ (Spec.P521.curve.n : Int) ∣ wsum B l := wchkN_ok odd q B
  simp only [colOk, leafOk, addOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, ⟨⟨p1, p2⟩, p3⟩, ⟨q1, q2⟩, q3⟩, o6⟩, o7⟩ := o
  have e0 : wsum B (a0 r) = s0 B r := by rw [a0, wsum_append, wsum_leaf, wsum_leaf]; rfl
  have e1 : wsum B (a1 r) = s1 B r := by rw [a1, wsum_append, wsum_leaf, wsum_leaf]; rfl
  have p1 := w p1; have p2 := w p2; have p3 := w p3; have q1 := w q1; have q2 := w q2; have q3 := w q3; have o6 := w o6
  rw [hf, e0] at p1
  rw [hf, e1] at q1
  rw [wsum_append, hf, eR, wsum_neg, e0, Int.add_comm, ← Int.sub_eq_add_neg] at p2
  rw [wsum_append, hf, eR, wsum_neg, e1, Int.add_comm, ← Int.sub_eq_add_neg] at q2
  rw [wsum_append, hf, eR, e0, Int.add_comm] at p3
  rw [wsum_append, hf, eR, e1, Int.add_comm] at q3
  rw [hf, wsum_append, wsum_neg, e0, e1] at o6
  refine ⟨?_, ?_, fun h' => ?_, fun h' => ?_, h.afx_ne p3 q3 (fun hd => o6 ?_) ?_⟩
  · have := h.pairWN o1 B; rwa [wsum_leaf, wsum_leaf] at this
  · have := h.pairWN o2 B; rwa [wsum_leaf, wsum_leaf] at this
  · have := w (o3.resolve_left (Nat.ne_of_lt h'))
    rw [eR] at this
    exact h.afx_ne this p1 p2 p3
  · have := w (o3.resolve_left (Nat.ne_of_lt h'))
    rw [eR] at this
    exact h.afx_ne this q1 q2 q3
  · rw [← Int.dvd_neg]
    refine (congrArg (fun z => (Spec.P521.curve.n : Int) ∣ z) ?_).mp hd
    simp only [uV, vV]; omega_using []
  · rw [uv_sum B hr]
    rcases o7 with rfl | o7
    · rw [hHi_zero_eq (t := 7) (s := 19) (nc := 4) (n := Spec.P521.curve.n) hk (by decide +kernel) odd (by decide) hB.symm]
      intro hd
      have h2 : (Spec.P521.curve.n : Int) ∣ 2 * (k : Int) := by
        have := Int.dvd_add hd (Int.dvd_refl _)
        rwa [Int.sub_add_cancel] at this
      have := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.mp (dvd_of_dvd_two odd h2))
      exact absurd hk (Nat.not_lt.2 this)
    · rw [← eR']; exact w o7

end

end VG.Proof.P521.TreeTerms
