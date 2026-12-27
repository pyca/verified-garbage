module

public import VerifiedGarbage.Impl.P521.CombTable7
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Proof.Weierstrass.CombCheckFast
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.P521.Point

/-!
# P521: the shape of the 7-bit comb's tables

`p521Comb7` has 83 tables of 64 points: what `tcombWords_length` needs to count
the words of the tables in memory, on every target. Proven once here, with no
target: the kernel walks every table (a second for P-521's), which each
target's proof would otherwise repeat.
-/

@[expose] public section

namespace VG.Proof.P521

open VG.Impl.P521 (p521Comb7)

theorem p521Comb7_length : p521Comb7.length = 83 := by decide +kernel

/-- Every table has 64 points (checked by `List.all`, which walks the tables
once, rather than by `getD` at each index). -/
theorem p521Comb7_rows : ∀ j < 83, (p521Comb7.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show p521Comb7.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (p521Comb7_length ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

end VG.Proof.P521

end

/-!
# P-521: the 7-bit fixed-base comb's tables are right

`combChecksW` (`Proof/Weierstrass/CombCheckFast.lean`) checks every entry of
`p521Comb7` against the specification's group law, without inverses, and the
start `p521Comb7Start` through the partial sums below; the kernel evaluates
it once (by walking the lists: `combChecksF`), which gives
the facts the comb's proof needs.
-/

@[expose] public section

end

/-!
# P-521: the comb's tables for a scalar of 521 bits are right

They are the first 75 of `p521Comb7`, so that its checks are theirs,
with their shape (`p521Comb75_length`, `p521Comb75_rows`).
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

end VG.Proof.P521
