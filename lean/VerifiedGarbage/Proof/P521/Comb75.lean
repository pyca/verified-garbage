module

import VerifiedGarbage.Proof.P521.Comb7
import VerifiedGarbage.Proof.P521.Comb7Shape
import VerifiedGarbage.Proof.P521.Point
public import VerifiedGarbage.Proof.Weierstrass.CombCheckFast
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Spec.P521

/-!
# P-521: the comb's tables for a scalar of 521 bits are right

They are the first 75 of `p521Comb7`, so that its checks are theirs
(`combChecksW_take`), with their shape (`p521Comb75_length`, `p521Comb75_rows`).
-/

@[expose] public section

namespace VG.Proof.P521

open Spec.Weierstrass Weierstrass
open VG.Impl.P521 (p521Comb7 p521Comb75 p521Comb75Start)

theorem p521Comb75_length : p521Comb75.length = 75 := by
  rw [p521Comb75, List.length_take, p521Comb7_length]; rfl

theorem p521Comb75_getD {j : Nat} (hj : j < 75) : p521Comb75.getD j [] = p521Comb7.getD j [] := by
  rw [p521Comb75, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem p521Comb75_rows : ∀ j < 75, (p521Comb75.getD j []).length = 64 := fun j hj => by
  rw [p521Comb75_getD hj]; exact p521Comb7_rows j (by omega_using [hj])

/-- The checks of a comb's tables are those of its first `K`, whose start is
the partial sum there. -/
theorem combChecksW_take {p a : Nat} {g : Nat × Nat} {H J K : Nat} {tbl : List (List (Nat × Nat))}
    {sums : List (Nat × Nat)} {start start' : Nat × Nat} (hK : 1 ≤ K) (hKJ : K ≤ J)
    (h : combChecksW p a g H J tbl sums start = true) (hs : sums.getD (K - 1) (0, 0) = start') :
    combChecksW p a g H K (tbl.take K) sums start' = true := by
  have r : ∀ {j}, j < K → (tbl.take K).getD j [] = tbl.getD j [] := fun hj => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  have e : ∀ {j m}, j < K → combAt (tbl.take K) j m = combAt tbl j m := fun hj => by
    unfold combAt; rw [r hj]
  simp only [combChecksW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hJ⟩, hH⟩, hrows⟩, hg⟩, hchk⟩, hs0⟩, hsums⟩, -⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hK⟩, hH⟩, fun j hj => ?_⟩, ?_⟩, fun j hj => ?_⟩, ?_⟩, fun j hj => ?_⟩, hs⟩
  · rw [List.length_take, hlen]; omega_using [hKJ]
  · have := hrows j (by omega_using [hj, hKJ])
    rw [r hj]
    exact ⟨this.1, fun m hm => by rw [e hj]; exact this.2 m hm⟩
  · rw [e hK]; exact hg
  · have := hchk j (by omega_using [hj, hKJ])
    simp only [e hj, e (show j - 1 < K by omega_using [hj])]
    exact this
  · rw [e hK]; exact hs0
  · have := hsums j (by omega_using [hj, hKJ])
    rw [e (show j + 1 < K by omega_using [hj])]
    exact this

theorem combOk75 (hL : Law Spec.P521.curve) :
    CombOkW Spec.P521.curve 7 75 p521Comb75 p521Comb75Start :=
  combOkW_of_check hL onCurve_G (by decide) (combChecksW_take (K := 75) (by decide) (by decide) combChecks7_p521
    (by decide +kernel))

end VG.Proof.P521
