module

-- separate module: the taint analysis of the blocks, which builds in parallel with the proof of correctness.

public import VerifiedGarbage.Impl.SlhDsa.Arm.Tree
public import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Tree
meta import VerifiedGarbage.Proof.Framework.Arm.Taint

/-!
# SLH-DSA on ARMv7: `levels`' blocks, by the taint analysis

The blocks between the calls of `thash4` leak only what the registers that
address memory and count the loops say (`taint_decide`), for each of the
three sizes `n` (the code reads nothing else of its layout): the prologue
and the alignment from the arguments `r0`–`r3`; the scan from the nodes'
pointer `r5`, the path's node `r6` and the number of nodes `r8`; the lanes
from `scratch` (`r4`), `r5`, the height `r7` and the group `r9`; the
arguments of `thash4` and the epilogue from `r4`; the outputs from `r4`,
`r5`, `r8` and `r9`; the halving from nothing; the next height from `r4`.
`LevelsCT` relates two runs through them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm
open VG.Impl.SlhDsa.Arm

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

/-- The sizes `n` the code is built for. -/
abbrev NOk (n : Nat) : Prop := n = 16 ∨ n = 24 ∨ n = 32

theorem ck_pa : Ck [.r0, .r1, .r2, .r3] (.seq (.block Tree.pro) Tree.align) := ⟨_, by taint_decide⟩

theorem ck_scan {n : Nat} (hn : NOk n) (len : Nat) :
    Ck [.r5, .r6, .r8] (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody ⟨n, len⟩)) .ne)) := by
  rw [show Tree.scanBody ⟨n, len⟩ = Tree.scanBody ⟨n, 0⟩ from rfl]
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_lanes {n : Nat} (hn : NOk n) (len : Nat) : Ck [.r4, .r5, .r7, .r9] (.block (Tree.levelLanes ⟨n, len⟩)) := by
  rw [show Tree.levelLanes ⟨n, len⟩ = Tree.levelLanes ⟨n, 0⟩ from rfl]
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_args {n : Nat} (hn : NOk n) :
    Ck [.r4] (.block (thashArgs Layout.oA Layout.strideA (3 * n + 32) 4)) := by
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_out {n : Nat} (hn : NOk n) (len : Nat) : Ck [.r4, .r5, .r8, .r9] (.block (Tree.levelOut ⟨n, len⟩)) := by
  rw [show Tree.levelOut ⟨n, len⟩ = Tree.levelOut ⟨n, 0⟩ from rfl]
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_next {n : Nat} (hn : NOk n) (len : Nat) : Ck [.r4] (.block (Tree.nextHeight ⟨n, len⟩)) := by
  rw [show Tree.nextHeight ⟨n, len⟩ = Tree.nextHeight ⟨n, 0⟩ from rfl]
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_halve : Ck [] (.block Tree.halve) := ⟨_, by taint_decide⟩

theorem ck_restore : Ck [.r4] (.block (restoreRegs 3 Tree.saved)) := ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.Levels
