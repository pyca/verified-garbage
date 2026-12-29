module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Spec.P384

-- separate module: P-384's comb and P-521's both use it

/-!
# The last joins of a comb as signed digits

Every point of a comb's tree is a multiple of `P` that is a signed sum of the scalar's digits (`Terms.wsum`). The point
of the quad-add step `-(4 R + T)` is one (`Half.joinW`), and `W.joinOk` checks that the step meets no exceptional case,
whatever the scalar (`Half.joinOk`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms
/-! ## The comb's terms -/

namespace W

/-- `−(4 r + t)`. -/
def join (r t : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wneg (wdbl (wdbl r) ++ t)

/-- What a join needs, but the multiple of its result. -/
noncomputable def joinOk (n : Nat) (r t : List (Nat × Nat × Int)) : Bool :=
  wchk n r && pairOk n (wdbl r) t && wchk n (wdbl r ++ t)

end W

/-! ## As points -/

section Points
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree
variable {C : Curve}

theorem Half.joinW {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) : joinPt R T = zmul (wsum B (W.join r t)) P := by
  rw [joinPt, hR, hT, h.dblW, h.law.add_zmul h.onP, h.law.add_zmul h.onP, ← zmul_neg, W.join, wsum_neg,
    wsum_append, wsum_dbl B (wdbl r), wsum_dbl B r]
  congr 1; omega_using []

/-- A join meets no exceptional case, for the checks and a result that is not a multiple of `n`. -/
theorem Half.joinOk {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) (hj : W.joinOk C.n r t = true)
    (hJ : ¬ (C.n : Int) ∣ wsum B (W.join r t)) : JoinOk R T := by
  simp only [W.joinOk, Bool.and_eq_true] at hj
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  have hp := h2
  simp only [pairOk, forceW_eq, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨p1, p2⟩, -⟩, -⟩ := hp
  subst hR hT
  refine ⟨h.afy_ne (wchk_ok h.odd h1 B), ?_, ?_⟩
  · rw [h.dblW]; exact h.pairW h2 B
  · rw [h.dblW, h.law.add_zmul h.onP, ← wsum_append]
    refine h.afx_ne (wchk_ok h.odd h3 B) (wchk_ok h.odd p1 B) ?_ ?_
    · rw [wsum_append]; have := wchk_ok h.odd p2 B; rwa [show ∀ x y : Int, x + y - x = y from fun _ _ => by omega_using []]
    · rw [W.join, wsum_neg, wsum_append, wsum_dbl B (wdbl r)] at hJ
      rw [wsum_append]; intro hd; exact hJ ((Int.dvd_neg).mpr (by
        rwa [show ∀ x y : Int, x + y + x = 2 * x + y from fun _ _ => by omega_using []] at hd))

/-- The scalar of the comb's terms: `2 k − n` for `B = k + (2^384 − 1 − n) / 2`. -/
theorem hHi_384 {n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ 384) (hodd : n % 2 = 1) :
    hHi (k + (2 ^ 384 - 1 - n) / 2) 6 4 16 0 = 2 * (k : Int) - n := by
  rw [hHi_zero]
  have hB : k + (2 ^ 384 - 1 - n) / 2 < 2 ^ (16 * 6 * 4) := by
    rw [show 16 * 6 * 4 = 384 by rfl]; omega_using [hk, hN, hodd]
  rw [Nat.mod_eq_of_lt hB, show 16 * 6 * 4 = 384 by rfl]
  have e0 : 2 * (k + (2 ^ 384 - 1 - n) / 2) + 1 + n = 2 * k + 2 ^ 384 := by omega_using [hk, hN, hodd]
  generalize k + (2 ^ 384 - 1 - n) / 2 = B at e0 ⊢
  have := congrArg (fun x : Nat => (x : Int)) e0
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
  omega_using [this]

end Points

end VG.Proof.Fe48.X86_64.P384Digits
