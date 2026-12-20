module

public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Impl.P384.AArch64.Comb
public import VerifiedGarbage.Proof.Fe58.AArch64.Sym
public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.P384.AArch64.Steps
meta import VerifiedGarbage.Impl.P384.AArch64.Comb
meta import VerifiedGarbage.Proof.Fe58.AArch64.Sym
meta import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# P-384's mixed addition on AArch64, its operations inline at their slots' addresses

The comb's mixed addition (`Comb.madd`) runs `Comb.maddIP`'s operations inline, each with its operands and its result at
its slots' addresses (`Comb.stepAt`), after `x27 = x0 + 480`. A certificate (`Sym.build`, untrusted) names each value both
compute, and the kernel checks (`madd_check`) that the block ends with the words of slots 0 to 3 that the steps inlined
(`stepsI maddIP`) end with, `x19`, `x28` and `x30` as they were, and nothing from slot 14 on written; `maddB_ok` takes what
the steps do (`stepsI_ev`) to the block (`Sym.T.transfer`).
-/

-- separate module: the kernel's check of the block, which a change to the multiplication's proofs does not rebuild

@[expose] public section

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (T M Kv)

namespace MaddCert
meta section
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Op
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Node
deriving instance Lean.ToExpr for VG.Proof.Weierstrass.AArch64.Forward.Tree
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Built
end
end MaddCert

/-- The mixed addition's block: `x27` at slot 10, then the operations at their slots' addresses. -/
def maddBlock : List Instr := .addImm .x .x27 .x0 480 :: Comb.maddCode

materialize_value maddInline := stepsI Comb.maddIP
materialize_value maddLit := maddBlock
materialize_value maddCodeXLit := Comb.maddCode.flatMap VG.AArch64.Interleave.expand
materialize_value selLit := Comb.selM.flatMap VG.AArch64.Interleave.expand

forward_state maddCert := ((VG.Proof.Fe58.AArch64.Sym.build 84 (stepsI Comb.maddIP) maddBlock).getD ⟨.empty, [], []⟩ : VG.Proof.Fe58.AArch64.Sym.Built)

kernel_fn VG.Proof.Fe58.AArch64.Sym.checkK

theorem madd_check : VG.Proof.Fe58.AArch64.Sym.checkK maddCert.nodes 84 (stepsI Comb.maddIP) maddBlock maddCert.wa maddCert.wb
    (List.range 24) [.x19, .x28, .x29, .x30] = true := by
  rw [show stepsI Comb.maddIP = maddInline.lit from maddInline.lit_eq, show maddBlock = maddLit.lit from maddLit.lit_eq]
  lit_decide

kernel_fn VG.Proof.Fe58.AArch64.Comb.scalM
kernel_fn VG.Proof.Fe58.AArch64.Comb.vecM

/-- The operations, their pairs split, store only into the area, at `x0` or `x27`, write no vector register and neither
read nor write `x30`, so that they can be woven with the selection (`CombTable.weave_okM`). -/
theorem maddCode_scal : (Comb.maddCode.flatMap VG.AArch64.Interleave.expand).all (VG.Proof.Fe58.AArch64.Comb.scalM .x27) = true := by
  rw [show Comb.maddCode.flatMap VG.AArch64.Interleave.expand = maddCodeXLit.lit from maddCodeXLit.lit_eq]
  lit_decide

/-- The selection's 60 entries, its pairs split, read the table's 6144 bytes from its fourth entry on, `x30` moving. -/
theorem selM_vec : VG.Proof.Fe58.AArch64.Comb.vecM 6144 384 (Comb.selM.flatMap VG.AArch64.Interleave.expand) = true := by
  rw [show Comb.selM.flatMap VG.AArch64.Interleave.expand = selLit.lit from selLit.lit_eq]
  lit_decide

/-- The slots whose elements the mixed addition gives: the accumulator's. -/
def maddV (V : List Nat) : List Nat := (outV V Comb.maddIP).filter fun n => decide (n ≤ 3)

theorem madd_regs {r : Reg} (hr : r ∉ stepR) : r = .x0 ∨ r = .x19 ∨ r = .x28 ∨ r = .x29 := by
  revert hr; cases r <;> decide

section
variable {b : Addr} {q : Nat} [NeZero q]

/-- `x27` set to what it is: the instruction changes nothing. -/
theorem T.x27 {m : M} {is : List Instr} {Q : M → Prop} (h : m.g .x27 = m.g .x0 + 480#64)
    (k : T b (.block (.addImm .x .x27 .x0 480 :: is)) m Q) : T b (.block is) m Q := fun s hs hm => by
  have h' : s.gpr .x27 = s.gpr .x0 + 480#64 := by subst hm; exact h
  have hx : exec (.addImm .x .x27 .x0 480) s = some s := by
    show (if 480 < 4096 then some (s.write .x .x27 (s.read .x .x0 + BitVec.ofNat _ 480)) else none) = some s
    rw [ite_eq_left (by decide)]
    show some { s with gpr := fun r' => if r' = .x27 then (s.read .x .x0 + BitVec.ofNat _ 480).setWidth 64 else s.gpr r' } = some s
    congr 2
    funext r
    split
    · rename_i c; subst c; rw [h']; rfl
    · rfl
  obtain ⟨t, ht, hw⟩ := WP.block_cons_iff.mp (k s hs hm)
  rw [show isa.exec (.addImm .x .x27 .x0 480) s = some s from hx] at ht
  cases ht
  exact hw

theorem maddB_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okN && okSs V Comb.maddIP) = true) :
    T b (.block maddBlock) m fun m' => Bd (maddV V) m' ∧ (∀ n ∈ maddV V, ev q m' n = evs h (ev q m) Comb.maddIP n) ∧
      m'.g .x30 = m.g .x30 ∧ m'.e = m.e ∧ Kv stepR [] (fun j => j < 84) m m' := by
  obtain ⟨m1, m2, r1, r2, ho, hk, hx0, hhi, hv, he⟩ := VG.Proof.Fe58.AArch64.Sym.checkK_ok (b := (b : VG.Proof.Fe58.AArch64.Area)) (show 84 ≤ 512 by decide) madd_check (m := m) h0
  refine VG.Proof.Fe58.AArch64.Sym.T.transfer (stepsI_ev hq hh Comb.maddIP h0 hB hs) r1 r2 fun ⟨b1, e1, k1⟩ => ?_
  have s21 : ∀ i ∈ maddV V, i ≠ 8 → sl m2 i = sl m1 i := fun i hi h8 => by
    have hc := of_decide_eq_true (List.mem_filter.mp hi).2
    rw [sl, sl, ite_eq_right h8]
    exact wv_congr fun k h1 h2 => ho k (by simp only [List.mem_range]; omega)
  have mo : ∀ i ∈ maddV V, i ∈ outV V Comb.maddIP := fun i hi => (List.mem_filter.mp hi).1
  refine ⟨fun i hi h8 => (s21 i hi h8).symm ▸ b1 i (mo i hi) h8, fun i hi => ?_, hk .x30 (by simp), he, ⟨fun r hr => ?_, fun r _ => by rw [hv], fun i hi => ?_⟩⟩
  · rw [← e1 i (mo i hi)]
    by_cases h8 : i = 8
    · subst h8; exact absurd (of_decide_eq_true (List.mem_filter.mp hi).2) (by decide)
    · exact congrArg (Fin.ofNat q) (s21 i hi h8)
  · rcases madd_regs hr with rfl | rfl | rfl | rfl
    · exact hx0
    · exact hk .x19 (by simp)
    · exact hk .x28 (by simp)
    · exact hk .x29 (by simp)
  · exact hhi i (by omega)

end

end VG.Proof.P384.AArch64
