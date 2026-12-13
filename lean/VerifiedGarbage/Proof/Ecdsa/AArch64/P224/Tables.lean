module

public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA over P-224 on AArch64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `p224.tsym`, not wrapping
around, and apart from the writable regions; their length
(`p224_combWords_length`, from the tables' shape alone); and a memory
holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P224

open VG VG.AArch64
open VG.Impl.Ecdsa.AArch64 (p224)

/-- The comb's tables at the static `p224.tsym`, held, not wrapping around, and
apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p224.combWords.length,
    s.mem.readW (s.syms p224.tsym + BitVec.ofNat 64 (8 * i)) 64 = p224.combWords.getD i 0) ∧
  (s.syms p224.tsym).toNat + 8 * p224.combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms p224.tsym, 8 * p224.combWords.length⟩ r

theorem p224_combConsts : p224.combConsts = [(p224.tsym, p224.combWords)] := rfl

/-- The words of tables of affine points: `2 n` per entry. -/
theorem tcombWords_length_sum (n R p : Nat) (tbl : List (List (Nat × Nat))) :
    (Impl.Weierstrass.tcombWords n R p tbl).length = 2 * n * (tbl.map List.length).sum := by
  unfold Impl.Weierstrass.tcombWords
  induction tbl with
  | nil => simp
  | cons t tbl ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons, Nat.mul_add]
    congr 1
    induction t with
    | nil => simp
    | cons q t ih' => simp only [List.flatMap_cons, List.length_append, ih', List.length_map, List.length_range,
        List.length_cons, Nat.mul_succ]; omega_using []

theorem p224_tbl_entries : (Impl.P224.hcomb5.map List.length).sum = 354 := by decide

/-- `p224.combWords` has `(22 · 16 + 2) · 8` words. -/
theorem p224_combWords_length : p224.combWords.length = 2832 := by
  rw [Impl.Ecdsa.AArch64.Cfg.combWords, show p224.words = none from rfl, Option.getD_none, tcombWords_length_sum]
  show 2 * 4 * (Impl.P224.hcomb5.map List.length).sum = 2832
  rw [p224_tbl_entries]

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p224.combWords

theorem satMem_held : ∀ i < p224.combWords.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p224.combWords.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p224_combWords_length]; omega_using [])

end VG.Proof.Ecdsa.AArch64.P224
