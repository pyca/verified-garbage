module

-- separate module: the taint analysis of the blocks, which builds in parallel with the proof of correctness.

public import VerifiedGarbage.Impl.SlhDsa.Arm.Xmss
public import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Xmss
meta import VerifiedGarbage.Proof.Framework.Arm.Taint

/-!
# SLH-DSA on ARMv7: `xmssTree`'s blocks, by the taint analysis

The blocks between the calls leak only what the registers that address
memory say (`taint_decide`), for each size `n` and height `h′` of the
parameter sets: the prologue and the digits from `scratch` (`r0`); the
moves before `wotsLeaves4` and the count of the leaves from nothing (they
access no memory); the heights block from `scratch` (`r4`) and `sig`
(`r6`); the epilogue from `scratch`. `XmssCT` relates two runs through them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Xmss

open VG VG.Arm
open VG.Impl.SlhDsa.Arm

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

/-- The sizes `n` the code is built for. -/
abbrev NOk (n : Nat) : Prop := n = 16 ∨ n = 24 ∨ n = 32

/-- The heights `h′` of the parameter sets. -/
abbrev Hps (hp : Nat) : Prop := hp = 3 ∨ hp = 8 ∨ hp = 9

theorem ck_entry {n : Nat} (hn : NOk n) :
    Ck [.r0] (.seq (.block Xmss.pro) (.seq (Xmss.digits ⟨n, 2 * n + 3⟩)
      (.block ([.mov .r7 (.imm 0)] : List Instr)))) := by
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_args : Ck [] (.block [mov .r0 .r4, mov .r1 .r7, mov .r2 .r5, mov .r3 .r6]) := ⟨_, by taint_decide⟩

theorem ck_next {hp : Nat} (hh : Hps hp) :
    Ck [] (.block (([.dp .add .r7 .r7 (.imm 4)] : List Instr) ++ subsI .r0 .r7 (2 ^ hp) .r1)) := by
  rcases hh with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_hb {n hp : Nat} (hn : NOk n) (hh : Hps hp) :
    Ck [.r4, .r6] (.seq (.block (([mov .r3 .r6] : List Instr) ++ addI .r3 ((2 * n + 3) * n) .r12 ++
        ([mov .r0 .r3] : List Instr)))
      (.seq (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 (n / 4) hp)
        (.block (Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) (.reg .r5) ++
          ([mov .r0 .r4] : List Instr) ++ movI .r1 (2 ^ hp) ++ ([.mov .r2 (.imm 0)] : List Instr))))) := by
  rcases hn with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_tail {n : Nat} (hn : NOk n) :
    Ck [.r4] (.block (lea .r0 .r4 Layout.oN ++ copyWords .r4 Layout.oMsg .r0 0 (n / 4) ++
      restoreRegs 1 Xmss.saved)) := by
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.Xmss
