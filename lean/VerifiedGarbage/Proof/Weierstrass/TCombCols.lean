module

public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Weierstrass.TCombWords

/-!
# The comb's tables by columns: their entries

Word `m` of column `c` of table `j` of `tcombWordsCols` is word `c mod n` of
entry `m`'s `x` (`c < n`) or `y` (`tcombWordsCols_getD`), on any target.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG.Impl.Weierstrass

/-- Word `j` of column `c` of table `t`: word `c mod n` of the entry's `x` (`c < n`) or `y`. -/
theorem tcombWordsCols_getD {n H J : Nat} {tbl : List (List (Nat × Nat))} (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) {j c m : Nat} (hj : j < J) (hc : c < 2 * n) (hm : m < H) :
    (tcombWordsCols n tbl).getD (j * (2 * n * H) + (c * H + m)) 0 =
      wordOf (if c < n then (combAt tbl j m).1 else (combAt tbl j m).2) (c % n) := by
  unfold tcombWordsCols
  have hl : ∀ t ∈ tbl, ((List.range (2 * n)).flatMap fun c => t.map fun e => wordOf (if c < n then e.1 else e.2) (c % n)).length =
      2 * n * H := fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := hH j' (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
    simp only [Option.getD_some] at this
    rw [length_flatMap_uniform _ H _ fun c _ => by rw [List.length_map, this]]
    simp
  rw [getD_flatMap_uniform _ (2 * n * H) 0 tbl [] hl j (by omega) _ (by
      have := Nat.mul_le_mul_right H (show c + 1 ≤ 2 * n from hc); rw [Nat.succ_mul] at this; omega)]
  have hr : (List.range (2 * n)).getD c 0 = c := by rw [List.getD_eq_getElem?_getD, List.getElem?_range hc]; rfl
  have hm' : m < (tbl.getD j []).length := by rw [hH j hj]; exact hm
  rw [getD_flatMap_uniform _ H 0 _ 0 (fun c _ => by rw [List.length_map, hH j hj]) c (by simp; exact hc) m hm,
    List.getD_eq_getElem?_getD, List.getElem?_map, hr, List.getElem?_eq_getElem hm']
  simp only [Option.map_some, Option.getD_some, combAt]
  rw [show (tbl.getD j []).getD m (0, 0) = (tbl.getD j [])[m] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']; rfl]

end VG.Proof.Weierstrass
