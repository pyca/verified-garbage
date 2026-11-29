module
-- separate module: the tables' shape, which the kernel checks by walking every table, is target-independent, so other targets' combs can share it

public import VerifiedGarbage.Impl.BrainpoolP224r1.CombTable7

/-!
# brainpoolP224r1: the shape of the 7-bit comb's tables

`comb7` has 37 tables of 64 points, and `comb7x32` its first 32: what
`tcombWords_length` needs to count the words of the tables in memory. Proven
once here, with no target, as `Proof/P224/Comb7Shape.lean`.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1

open VG.Impl.BrainpoolP224r1 (comb7 comb7x32)

theorem comb7_length : comb7.length = 37 := by decide +kernel

/-- Every table has 64 points (checked by `List.all`, which walks the tables
once, rather than by `getD` at each index). -/
theorem comb7_rows : ∀ j < 37, (comb7.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show comb7.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (comb7_length ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

theorem comb7x32_length : comb7x32.length = 32 := by
  unfold comb7x32; rw [List.length_take, comb7_length]; rfl

theorem comb7x32_rows : ∀ j < 32, (comb7x32.getD j []).length = 64 := fun j hj => by
  unfold comb7x32
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
  exact comb7_rows j (Nat.lt_trans hj (by decide))

end VG.Proof.BrainpoolP224r1
