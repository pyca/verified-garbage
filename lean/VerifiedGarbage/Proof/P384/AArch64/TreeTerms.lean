module

public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: the kernel's checks of the tree comb's exceptional cases, built in parallel with the code's proofs

/-!
# The AArch64 P-384 tree comb's points as signed digits

The comb of 4 combs of 8 teeth in 12 columns sums, in column `r` (from 11 down to 0), the entries `L c` of the four
combs, each the signed digit `hDig B 8 12 c r` of the scalar's bits (`leaf`), by a tree of chords that each give minus
the sum of two points: `A₀ = −(L₀ + L₁)` and `A₁ = −(L₂ + L₃)`; in the first column the result is `−(A₀ + A₁)`, and
in the others, from the result `R` so far, `U = −(R + A₀)`, `V = −(R + A₁)` and `−(U + V) = 2 R − (L₀ + ⋯ + L₃)`,
so their entries are negated digits (`colSgn`). Every chord's points are multiples of `P` whose distinct abscissas the
merged checks (`pairOkN`) show whatever the scalar, but the last column's `U + V`, the result, which is `[k]G` for
`0 < k < n`.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.TreeTerms

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms

/-- The entry of comb `c` in column `r`, with sign `s`: the digit `hDig B 8 12 c r` times `s`. -/
def leaf (c r : Nat) (s : Int) : List (Nat × Nat × Int) :=
  (List.range 8).map fun j => ((c * 8 + j) * 12 + r, (c * 8 + j) * 12, s)

/-- The sign of the entries of column `r`: the first column's (`r = 11`) as they are, the others' negated. -/
def colSgn (r : Nat) : Int := if r = 11 then 1 else -1

def A0 (r : Nat) := nadd (leaf 0 r (colSgn r)) (leaf 1 r (colSgn r))
def A1 (r : Nat) := nadd (leaf 2 r (colSgn r)) (leaf 3 r (colSgn r))

/-- The result after the columns from 11 down to `r`: each comb's digit of column `r'` times `2^(r' − r)`. -/
def res (r : Nat) : List (Nat × Nat × Int) :=
  (List.range (12 - r)).flatMap fun x => (List.range 32).map fun q => (q * 12 + (r + x), q * 12, (2 ^ x : Int))

/-! ## The terms' sums -/

/-- The coefficients doubled. -/
def cdbl (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.map fun t => (t.1, t.2.1, 2 * t.2.2)

theorem wsum_cdbl (B : Nat) : ∀ l, wsum B (cdbl l) = 2 * wsum B l
  | [] => rfl
  | (b, e, c) :: l => by
    have ih := wsum_cdbl B l
    simp only [cdbl, List.map_cons, wsum] at ih ⊢
    rw [ih]; grind

theorem wsum_flatMap (B : Nat) (g : Nat → List (Nat × Nat × Int)) : ∀ t,
    wsum B ((List.range t).flatMap g) = isum (fun x => wsum B (g x)) t
  | 0 => rfl
  | t + 1 => by rw [List.range_succ, List.flatMap_append, wsum_append, wsum_flatMap B g t, isum]; simp

/-- Column `i`'s digits of every comb: `Σ_q ε_(12 q + i) 2^(12 q)`. -/
def dsum (B i : Nat) : Int := isum (fun q => hEps B (q * 12 + i) * 2 ^ (q * 12)) 32

theorem hRound_eq (B i : Nat) : hRound B 8 12 4 i = dsum B i := by
  simp only [hRound, hDig, dsum, isum, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add, Nat.zero_mul, Nat.one_mul,
    Int.reducePow]
  omega

theorem wsum_leaf (B c r : Nat) (s : Int) : wsum B (leaf c r s) = s * hDig B 8 12 c r := by
  rw [leaf, wsum_range]; rfl

theorem wsum_res_aux (B : Nat) : ∀ d r, r + d = 12 → wsum B (res r) = hHi B 8 12 4 r
  | 0, r, hd => by
    obtain rfl : r = 12 := by omega_using [hd]
    rw [hHi_top]; rfl
  | d + 1, r, hd => by
    have hlt : r < 12 := by omega_using [hd]
    have ih := wsum_res_aux B d (r + 1) (by omega_using [hd])
    have e : 12 - r = 12 - (r + 1) + 1 := by omega_using [hlt]
    rw [hHi_step hlt, hRound_eq, ← ih, res, res, e, List.range_succ_eq_map (n := 12 - (r + 1)), List.flatMap_cons,
      wsum_append, List.flatMap_map]
    have e2 : (List.range (12 - (r + 1))).flatMap (fun x => (List.range 32).map fun q =>
        (q * 12 + (r + Nat.succ x), q * 12, (2 ^ Nat.succ x : Int))) =
        cdbl ((List.range (12 - (r + 1))).flatMap fun x => (List.range 32).map fun q =>
          (q * 12 + (r + 1 + x), q * 12, (2 ^ x : Int))) := by
      rw [cdbl, List.map_flatMap]
      refine congrArg (List.flatMap · _) (funext fun x => ?_)
      rw [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, Int.pow_succ, Prod.mk.injEq, true_and]
      exact ⟨by omega_using [], by grind⟩
    rw [e2, wsum_cdbl, wsum_range, dsum]
    simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]

/-- The result's terms are the columns' rounds by Horner's rule. -/
theorem wsum_res (B : Nat) {r : Nat} (hr : r ≤ 12) : wsum B (res r) = hHi B 8 12 4 r :=
  wsum_res_aux B (12 - r) r (by omega_using [hr])

/-- A column's step: `−(U + V) = 2 R + A₀ + A₁` is the result after it. -/
theorem wsum_step (B : Nat) {r : Nat} (hr : r < 11) :
    wsum B (nadd (nadd (res (r + 1)) (A0 r)) (nadd (res (r + 1)) (A1 r))) = wsum B (res r) := by
  have h11 : r ≠ 11 := by omega_using [hr]
  rw [wsum_res B (r := r) (by omega_using [hr]), hHi_step (by omega_using [hr]), ← wsum_res B (r := r + 1) (by omega_using [hr])]
  simp only [nadd, A0, A1, colSgn, h11, ↓reduceIte, wsum_neg, wsum_append, wsum_leaf, hRound, isum]
  omega

theorem wsum_first (B : Nat) : wsum B (nadd (A0 11) (A1 11)) = wsum B (res 11) := by
  rw [wsum_res B (r := 11) (by decide), hHi_step (by decide), hHi_top]
  simp only [nadd, A0, A1, colSgn, ↓reduceIte, wsum_neg, wsum_append, wsum_leaf, hRound, isum]
  omega

/-- The first column's chords. -/
noncomputable def firstOk (n : Nat) : Bool :=
  pairOkN n (leaf 0 11 1) (leaf 1 11 1) && pairOkN n (leaf 2 11 1) (leaf 3 11 1) && pairOkN n (A0 11) (A1 11)

kernel_fn firstOk

/-- The chords of column `r < 11`, after the result `res (r + 1)`: `U = −(R + A₀)` and `V = −(R + A₁)`, whose
difference is `A₁ − A₀`; in the last column (`r = 0`), `U + V`, the result, left out. -/
noncomputable def colOk (n r : Nat) : Bool :=
  let R := res (r + 1)
  let U := nadd R (A0 r)
  let V := nadd R (A1 r)
  pairOkN n (leaf 0 r (-1)) (leaf 1 r (-1)) && pairOkN n (leaf 2 r (-1)) (leaf 3 r (-1)) &&
    pairOkN n R (A0 r) && pairOkN n R (A1 r) &&
    wchkN n U && wchkN n V && wchkN n (A1 r ++ wneg (A0 r)) && (r == 0 || wchkN n (U ++ V))

kernel_fn colOk

/-- Every check of the comb. -/
noncomputable def combOk (n : Nat) : Bool := firstOk n && (List.range 11).all (colOk n)

theorem colOk_p384_0 : colOk Spec.P384.n 0 = true := by lit_decide
theorem colOk_p384_1 : colOk Spec.P384.n 1 = true := by lit_decide
theorem colOk_p384_2 : colOk Spec.P384.n 2 = true := by lit_decide
theorem colOk_p384_3 : colOk Spec.P384.n 3 = true := by lit_decide
theorem colOk_p384_4 : colOk Spec.P384.n 4 = true := by lit_decide
theorem colOk_p384_5 : colOk Spec.P384.n 5 = true := by lit_decide
theorem colOk_p384_6 : colOk Spec.P384.n 6 = true := by lit_decide
theorem colOk_p384_7 : colOk Spec.P384.n 7 = true := by lit_decide
theorem colOk_p384_8 : colOk Spec.P384.n 8 = true := by lit_decide
theorem colOk_p384_9 : colOk Spec.P384.n 9 = true := by lit_decide
theorem colOk_p384_10 : colOk Spec.P384.n 10 = true := by lit_decide
theorem firstOk_p384 : firstOk Spec.P384.n = true := by lit_decide

theorem combOk_p384 : combOk Spec.P384.n = true := by
  simp only [combOk, firstOk_p384, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  match i, hi with
  | 0, _ => exact colOk_p384_0
  | 1, _ => exact colOk_p384_1
  | 2, _ => exact colOk_p384_2
  | 3, _ => exact colOk_p384_3
  | 4, _ => exact colOk_p384_4
  | 5, _ => exact colOk_p384_5
  | 6, _ => exact colOk_p384_6
  | 7, _ => exact colOk_p384_7
  | 8, _ => exact colOk_p384_8
  | 9, _ => exact colOk_p384_9
  | 10, _ => exact colOk_p384_10

end VG.Proof.P384.AArch64.TreeTerms
