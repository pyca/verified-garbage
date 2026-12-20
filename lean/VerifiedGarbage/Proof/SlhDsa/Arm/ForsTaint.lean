module

-- separate module: the taint analysis of the blocks, which builds in parallel with the proof of correctness.

public import VerifiedGarbage.Impl.SlhDsa.Arm.Fors
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyBase
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Fors
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyBase

/-!
# SLH-DSA on ARMv7: `forsSign`'s blocks, by the taint analysis

The blocks between the calls of `thash4` and `levels` leak only what the
registers that address memory and count the loops say (`taint_decide`), for
each of the four parameter sets (`VSet`; the code reads `n`, `a` and `k`):
the prologue from the arguments `r0` and `r1`; the rest from `scratch`
(`r4`) and some of the tree `t` (`r7`), its signature (`r8`), the subtree's
first leaf (`r9`), the leaf (`r10`) and `t·2^a` (`r11`); not from `kp`
(`r5`) or the tree's index (`r6`), which reach only stored values and masks.
`ForsCT` relates two runs through them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa.Arm.VerifyBase (VSet)

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

section
variable {p : Params} (hv : VSet p)
include hv

theorem ck_front : Ck [.r0, .r1] (.seq (.block Fors.pro) (.seq (Fors.indices p.a p.k)
    (.block ([.mov .r7 (.imm 0), .mov .r11 (.imm 0)] : List Instr)))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_tree0 : Ck [.r4, .r7, .r8] (.block (([.dp .add .r0 .r4 (.shifted .r7 .lsl 2), .ldr .r6 .r0 Layout.oFidx] : List Instr) ++
    zeroWords .r8 0 ((p.a + 1) * p.n / 4) ++ ([.mov .r9 (.imm 0)] : List Instr))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_leaf1 : Ck [.r4, .r9, .r10, .r11] (.block (([.dp .add .r0 .r11 (.reg .r9), .dp .add .r0 .r0 (.reg .r10)] : List Instr) ++
    (List.range 4).flatMap (fun k' => Fors.leafAdrs ⟨p.n, p.len⟩ 6 k' ++
      copyWords .r4 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) .r4 Layout.oSkSeed (p.n / 4)))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_argsA : Ck [.r4] (.block (thashArgs Layout.oA Layout.strideA (2 * p.n + 32) 4)) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_leaf2 : Ck [.r4, .r8, .r9, .r10] (.block (([.dp .add .r1 .r9 (.reg .r10)] : List Instr) ++
    (List.range 4).flatMap (Fors.captureSk ⟨p.n, p.len⟩) ++
    (List.range 4).flatMap (fun k' => setField .r4 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 3))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_leaf3 : Ck [.r4, .r10] (.block (([mov .r0 .r10] : List Instr) ++ mulN p.n .r0 ++ ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
    addI .r0 Layout.oN .r1 ++
    (List.range 4).flatMap (fun k' => copyWords .r0 (p.n * k') .r4 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) (p.n / 4)) ++
    ([.dp .add .r10 .r10 (.imm 4)] : List Instr) ++ subsI .r1 .r10 (2 ^ Fors.s p.a) .r2)) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_subA : Ck [.r4, .r8, .r9, .r11] (.block (([.dp .add .r3 .r8 (.imm (BitVec.ofNat 32 p.n)),
    .dp .add .r0 .r11 (.reg .r9)] : List Instr) ++ Tree.setParams (.reg .r9) (.reg .r0) (.imm 3) (.reg .r5) (.reg .r6) ++
    ([mov .r0 .r4] : List Instr) ++ movI .r1 (2 ^ Fors.s p.a) ++ ([.mov .r2 (.imm 0)] : List Instr))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_subR : Ck [.r4, .r9] (.block (([.mov .r0 (.shifted .r9 .lsr (Fors.s p.a))] : List Instr) ++ mulN p.n .r0 ++
    ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++ addI .r0 Layout.oRoots .r1 ++ lea .r1 .r4 Layout.oN ++
    copyWords .r0 0 .r1 0 (p.n / 4))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_nextSub : Ck [.r9] (.block (addI .r9 (2 ^ Fors.s p.a) .r0 ++ subsI .r0 .r9 (2 ^ p.a) .r1)) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_topA : Ck [.r4, .r8, .r11] (.block (lea .r0 .r4 Layout.oRoots ++ lea .r1 .r4 Layout.oN ++
    copyWords .r1 0 .r0 0 (2 ^ (p.a - Fors.s p.a) * p.n / 4) ++ [mov .r3 .r8] ++
    addI .r3 (p.n + Fors.s p.a * p.n) .r12 ++ Tree.setParams (.imm 0) (.reg .r11) (.imm 3) (.reg .r5) (.reg .r6) ++
    [mov .r0 .r4] ++ movI .r1 (2 ^ (p.a - Fors.s p.a)) ++ movI .r2 (Fors.s p.a))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_topR : Ck [.r4, .r7] (.block (([mov .r0 .r7] : List Instr) ++ mulN p.n .r0 ++ ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
    addI .r0 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) .r1 ++ lea .r1 .r4 (Fors.rootOff p.a) ++
    copyWords .r0 0 .r1 0 (p.n / 4))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_treeEnd : Ck [.r7, .r8, .r11] (.block (addI .r8 ((p.a + 1) * p.n) .r0 ++ addI .r11 (2 ^ p.a) .r0 ++
    ([.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 p.k))] : List Instr))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_pkFields : Ck [.r4] (.block (lea .r1 .r4 (Layout.laneB 0) ++
    setField .r1 ((⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++ setFieldR .r1 ((⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r5 ++
    setField .r1 ((⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++ setField .r1 ((⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_pkCopy : Ck [.r4] (.block (lea .r0 .r4 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) ++
    copyWords .r4 Layout.oMsg .r0 0 (p.n / 4))) := by
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

theorem ck_j0 : Ck [] (.block [.mov .r10 (.imm 0)]) := ⟨_, by taint_decide⟩

theorem ck_restore : Ck [.r4] (.block (restoreRegs 2 Fors.saved)) := ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.Fors
