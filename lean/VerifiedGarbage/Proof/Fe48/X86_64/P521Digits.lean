module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Proof.P521.HComb64Two
public import VerifiedGarbage.Spec.P521

-- separate module: the kernel's checks of the comb's exceptional cases, built in parallel with the code

/-!
# The P-521 comb's points as signed digits

Every point of the comb's trees is a multiple of `P` that is a signed sum of the scalar's digits (`wsum B l`, as in
`P384Digits.lean`). Lane `l` of half `r` sums combs `l / 2 + 2 t` (`t < 11`) of round `r + 2 (l % 2)` in a tree, whose
chords `pairOk` checks; so are the first joins, of lanes `0` and `2` with four times lanes `1` and `3`. The second join's
sum and difference have a digit `±1` for every tooth (`HComb6Safe.lean`'s `ndvdU`), and the last steps, `2 A₁ + A₀`, are
`hcomb6Diff`'s and `2 k − n`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms

namespace W

/-- Leaf `t` of lane `l` in half `r`: the digit of comb `l / 2 + 2 t` in round `r + 2 (l % 2)`. -/
def leaf (l r t : Nat) : List (Nat × Nat × Int) :=
  (List.range 6).map fun j => (((l / 2 + 2 * t) * 6 + j) * 4 + (r + 2 * (l % 2)), ((l / 2 + 2 * t) * 6 + j) * 4, 1)

/-- The terms four times. -/
def quad (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wdbl (wdbl l)

/-- A level of a round's tree, as `P521Tree.nxt`. -/
def nxt (L : Nat → List (Nat × Nat × Int)) (n j : Nat) : List (Nat × Nat × Int) :=
  if j < n / 2 then nadd (L (2 * j)) (L (2 * j + 1)) else wneg (L (n - 1))

def L1 (l r : Nat) := nxt (leaf l r) 11
def L2 (l r : Nat) := nxt (L1 l r) 6
def L3 (l r : Nat) := nxt (L2 l r) 3
def RP (l r : Nat) := nxt (L3 l r) 2 0

def PU (k : Nat) := RP ([0, 2].getD (k % 2) 0) (if k < 2 then 0 else 1)
def PO (k : Nat) := RP ([1, 3].getD (k % 2) 0) (if k < 2 then 0 else 1)
def PV (k : Nat) := quad (PO k)
def PS (k : Nat) := nadd (PU k) (PV k)

/-- Every chord of half `r`'s tree in lane `l`. -/
noncomputable def roundOk (n l r : Nat) : Bool :=
  (List.range 5).all (fun j => pairOk n (leaf l r (2 * j)) (leaf l r (2 * j + 1))) &&
  (List.range 3).all (fun j => pairOk n (L1 l r (2 * j)) (L1 l r (2 * j + 1))) &&
  pairOk n (L2 l r 0) (L2 l r 1) && pairOk n (L3 l r 0) (L3 l r 1)

/-- The first joins, and the second's points. -/
noncomputable def joinOk (n : Nat) : Bool :=
  (List.range 4).all (fun k => pairOk n (PU k) (PV k) && wchk n (PS k) && wchk n (PO k))

end W

theorem roundOk_0_0 : W.roundOk Spec.P521.n 0 0 = true := by decide +kernel
theorem roundOk_0_1 : W.roundOk Spec.P521.n 0 1 = true := by decide +kernel
theorem roundOk_1_0 : W.roundOk Spec.P521.n 1 0 = true := by decide +kernel
theorem roundOk_1_1 : W.roundOk Spec.P521.n 1 1 = true := by decide +kernel
theorem roundOk_2_0 : W.roundOk Spec.P521.n 2 0 = true := by decide +kernel
theorem roundOk_2_1 : W.roundOk Spec.P521.n 2 1 = true := by decide +kernel
theorem roundOk_3_0 : W.roundOk Spec.P521.n 3 0 = true := by decide +kernel
theorem roundOk_3_1 : W.roundOk Spec.P521.n 3 1 = true := by decide +kernel
theorem joinOk_p521 : W.joinOk Spec.P521.n = true := by decide +kernel

/-! ## The sums -/

theorem wsum_leaf (B l r t : Nat) : wsum B (W.leaf l r t) = hDig B 6 4 (l / 2 + 2 * t) (r + 2 * (l % 2)) := by
  rw [W.leaf, wsum_range, Int.one_mul]; rfl

theorem wsum_quad (B : Nat) (l : List (Nat × Nat × Int)) : wsum B (W.quad l) = 4 * wsum B l := by
  rw [W.quad, wsum_dbl, wsum_dbl]; omega_using []

/-- A half's tree in lane `l`: its leaves' digits. -/
def tsum (B l r : Nat) : Int := isum (fun t => hDig B 6 4 (l / 2 + 2 * t) (r + 2 * (l % 2))) 11

theorem wsum_RP (B l r : Nat) : wsum B (W.RP l r) = tsum B l r := by
  simp only [Nat.reduceDiv, Nat.reduceLT, Nat.lt_irrefl, W.RP, W.L3, W.L2, W.L1, W.nxt, nadd, wsum_neg, wsum_append, wsum_leaf,
    tsum, isum, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  omega_using []

/-- What half `i` adds of comb `c`: round `i`'s digit, and four times round `i + 2`'s. -/
def cd (B i c : Nat) : Int := hDig B 6 4 c i + 4 * hDig B 6 4 c (i + 2)

/-- A signed sum of round `i`'s combs, as digits of the teeth. -/
theorem sgn_psum (B i : Nat) (σ : Nat → Int) : ∀ j, j * 6 ≤ 132 →
    isum (fun c => σ c * hDig B 6 4 c i) j = psum 4 (fun q => if q < j * 6 then σ (q / 6) * hEps B (q * 4 + i) else 0) 132
  | 0, _ => (psum_zero fun q _ => by rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero q)]).symm
  | j + 1, hj => by
    rw [Nat.succ_mul] at hj
    show isum (fun c => σ c * hDig B 6 4 c i) j + σ j * hDig B 6 4 j i = _
    rw [sgn_psum B i σ j (by omega_using [hj]), hDig_rsumN B 6 4 j i hj, ← psum_mul, ← psum_add]
    refine psum_congr fun q _ => ?_
    rw [Nat.succ_mul]
    by_cases h1 : q < j * 6
    · rw [ite_eq_left h1, ite_eq_right (by omega_using [h1]), ite_eq_left (by omega_using [h1]), Int.mul_zero,
        Int.add_zero]
    · by_cases h2 : q < j * 6 + 6
      · rw [ite_eq_right h1, ite_eq_left ⟨by omega_using [h1], h2⟩, ite_eq_left h2, Int.zero_add,
          show q / 6 = j by omega_using [h1, h2]]
      · rw [ite_eq_right h1, ite_eq_right (by omega_using [h2]), ite_eq_right h2, Int.mul_zero, Int.add_zero]

/-- No signed sum of a half's combs, every sign `±1`, is a multiple of `n`. -/
theorem ndvd_sgn (B i : Nat) {σ : Nat → Int} (hσ : ∀ c, σ c = 1 ∨ σ c = -1) :
    ¬ (Spec.P521.curve.n : Int) ∣ isum (fun c => σ c * cd B i c) 22 := by
  rw [isum_congr (g := fun c => σ c * hDig B 6 4 c i + 4 * (σ c * hDig B 6 4 c (i + 2))) fun c _ => by
      rw [cd, Int.mul_add, Int.mul_left_comm],
    isum_add_fn, isum_mul_left, sgn_psum B i σ 22 (by decide), sgn_psum B (i + 2) σ 22 (by decide), ← psum_mul, ← psum_add,
    P521.psum4_qsum]
  refine P521.ndvdU (c := 43) (by decide) fun q => ?_
  unfold P521.hu
  by_cases hq : q < 264
  · have h2 : q / 2 < 22 * 6 := by omega_using [hq]
    rw [ite_eq_left (show q < 43 * 6 + 6 by omega_using [hq])]
    split
    · rcases hσ (q / 2 / 6) with a | a <;> rcases hEps_pm B (q / 2 * 4 + i) with b | b <;> rw [a, b] <;> decide
    · rcases hσ (q / 2 / 6) with a | a <;> rcases hEps_pm B (q / 2 * 4 + (i + 2)) with b | b <;> rw [a, b] <;> decide
  · have h2 : ¬ q / 2 < 22 * 6 := by omega_using [hq]
    rw [ite_eq_right (show ¬ q < 43 * 6 + 6 by omega_using [hq])]
    split <;> decide

/-- Half `i`'s sum of every comb. -/
theorem cd_sum (B : Nat) {i : Nat} (hi : i < 2) : isum (cd B i) 22 = hLo B 6 i 44 := by
  rw [← P521.hHalf_two B hi]
  show isum (fun c => hDig B 6 4 c i + 4 * hDig B 6 4 c (i + 2)) 22 = _
  rw [isum_add_fn, isum_mul_left, hHalf, Nat.add_comm 2 i, Int.add_comm]; rfl

/-- The second join's sum and difference, for lanes `0` (half `0`) and `1` (half `1`). -/
theorem PS_sum (B : Nat) {i : Nat} (hi : i < 2) :
    wsum B (W.PS (2 * i)) + wsum B (W.PS (2 * i + 1)) = isum (fun c => (-1) * cd B i c) 22 := by
  match i, hi with
  | 0, _ =>
    simp only [Nat.reduceLT, W.PS, W.PU, W.PV, W.PO, nadd, wsum_neg, wsum_append, wsum_quad, wsum_RP, tsum, isum, cd,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []
  | 1, _ =>
    simp only [Nat.reduceLT, Nat.lt_irrefl, W.PS, W.PU, W.PV, W.PO, nadd, wsum_neg, wsum_append, wsum_quad, wsum_RP, tsum, isum, cd,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []

theorem PS_diff (B : Nat) {i : Nat} (hi : i < 2) :
    wsum B (W.PS (2 * i)) - wsum B (W.PS (2 * i + 1)) =
      isum (fun c => (if c % 2 = 0 then -1 else 1) * cd B i c) 22 := by
  match i, hi with
  | 0, _ =>
    simp only [Nat.reduceLT, W.PS, W.PU, W.PV, W.PO, nadd, wsum_neg, wsum_append, wsum_quad, wsum_RP, tsum, isum, cd,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []
  | 1, _ =>
    simp only [Nat.reduceLT, Nat.lt_irrefl, W.PS, W.PU, W.PV, W.PO, nadd, wsum_neg, wsum_append, wsum_quad, wsum_RP, tsum, isum, cd,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []

theorem isum_neg_one (f : Nat → Int) (k : Nat) : isum (fun c => (-1) * f c) k = -isum f k := by
  rw [isum_mul_left]; omega_using []

theorem roundOk_all (l r : Nat) (hl : l < 4) (hr : r < 2) : W.roundOk Spec.P521.curve.n l r = true := by
  match l, hl, r, hr with
  | 0, _, 0, _ => exact roundOk_0_0
  | 0, _, 1, _ => exact roundOk_0_1
  | 1, _, 0, _ => exact roundOk_1_0
  | 1, _, 1, _ => exact roundOk_1_1
  | 2, _, 0, _ => exact roundOk_2_0
  | 2, _, 1, _ => exact roundOk_2_1
  | 3, _, 0, _ => exact roundOk_3_0
  | 3, _, 1, _ => exact roundOk_3_1

/-! ## As points -/

section Points
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree VG.Proof.Fe48.X86_64.P521Tree
variable {C : Curve}

theorem nxt_pt {P : Point C} (h : Half C P) (B : Nat) {Pt : Nat → Point C} {L : Nat → List (Nat × Nat × Int)} {n : Nat}
    (hP : ∀ j < n, Pt j = zmul (wsum B (L j)) P) :
    ∀ j < n / 2 + n % 2, P521Tree.nxt Pt n j = zmul (wsum B (W.nxt L n j)) P := by
  intro j hj
  unfold P521Tree.nxt W.nxt
  split
  · exact h.naddW B (hP _ (by omega)) (hP _ (by omega))
  · rw [hP _ (by omega), wsum_neg, zmul_neg]

section Round
variable {P : Point C} (h : Half C P) (B : Nat) {o : Nat → Nat → Fe C × Fe C} {l r : Nat}
  (hL : ∀ t < 11, LP o l t = zmul (wsum B (W.leaf l r t)) P)
include h hL

theorem L1_pt : ∀ j < 6, L1 o l j = zmul (wsum B (W.L1 l r j)) P := nxt_pt h B hL
theorem L2_pt : ∀ j < 3, L2 o l j = zmul (wsum B (W.L2 l r j)) P := nxt_pt h B (L1_pt h B hL)
theorem L3_pt : ∀ j < 2, L3 o l j = zmul (wsum B (W.L3 l r j)) P := nxt_pt h B (L2_pt h B hL)
theorem RP_pt : RP o l = zmul (wsum B (W.RP l r)) P := nxt_pt h B (L3_pt h B hL) 0 (by decide)

theorem roundOk_pts (hr : W.roundOk C.n l r = true) : RoundOk o l := by
  simp only [W.roundOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · show afx (LP o l (2 * j)) ≠ afx (LP o l (2 * j + 1))
    rw [hL _ (by omega), hL _ (by omega)]; exact h.pairW (h1 j hj) B
  · rw [L1_pt h B hL _ (by omega), L1_pt h B hL _ (by omega)]; exact h.pairW (h2 j hj) B
  · obtain rfl : j = 0 := by omega
    rw [L2_pt h B hL _ (by omega), L2_pt h B hL _ (by omega)]; exact h.pairW h3 B
  · obtain rfl : j = 0 := by omega
    rw [L3_pt h B hL _ (by omega), L3_pt h B hL _ (by omega)]; exact h.pairW h4 B

end Round

end Points

end VG.Proof.Fe48.X86_64.P521Digits
