module

-- separate module: the taint analysis of the blocks, which builds in parallel with the proof of correctness.

public import VerifiedGarbage.Impl.SlhDsa.Arm.Wots
public import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Wots
meta import VerifiedGarbage.Proof.Framework.Arm.Taint

/-!
# SLH-DSA on ARMv7: `wotsLeaves4`'s blocks, by the taint analysis

The blocks between the calls of `thash4` and the loops' conditions leak
only what the registers that address memory say (`taint_decide`), for each
of the three layouts (`Lays`): from `scratch`, `kp` and `sig` (`baseR`:
`r4`, `r5`, `r9`, which `Base` fixes), and in the chains also from `i`
(`chainR`: `r6`); the prologue from the arguments `r0`, `r1` and `r3`.
`WotsCT` relates two runs through them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Wots4

open VG VG.Arm
open VG.Impl.SlhDsa.Arm

/-- The three layouts. -/
def Lays (L : Layout) : Prop := L = ⟨16, 35⟩ ∨ L = ⟨24, 51⟩ ∨ L = ⟨32, 67⟩

/-- The registers that hold `scratch`, `kp` and `sig`, which `Base` fixes. -/
abbrev baseR : List Reg := [.r4, .r5, .r9]

/-- And `i`, in the chains. -/
abbrev chainR : List Reg := [.r4, .r5, .r6, .r9]

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

section
variable {L : Layout} (hL : Lays L)
include hL

theorem ck_start : Ck [.r0, .r1, .r3] (.block (Wots.pro ++ Wots.setup L)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_prf : Ck chainR (.block (Wots.prfLanes L)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_argsA : Ck baseR (.block (thashArgs Layout.oA Layout.strideA (2 * L.n + 32) 4)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_argsB : Ck baseR (.block (thashArgs Layout.oB Layout.strideB (L.n + 32 + L.len * L.n) 4)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_hashType : Ck baseR (.block (Wots.hashType L)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_cap : Ck chainR (.block (Wots.capture L ++ ([.cmp .r7 (.imm 15)] : List Instr))) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_hashAdrs : Ck chainR (.block (Wots.hashAdrs L)) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_end : Ck chainR (.block (Wots.toB L ++
    ([.dp .add .r6 .r6 (.imm 1), .cmp .r6 (.imm (BitVec.ofNat 32 L.len))] : List Instr))) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_leaf : Ck baseR (.block (Wots.leafPtr L ++ (List.range 4).flatMap fun k =>
    lea .r1 .r4 (Layout.laneB k + L.msgOff) ++ copyWords .r0 (L.n * k) .r1 0 (L.n / 4))) := by
  rcases hL with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

theorem ck_step2 : Ck [] (.block [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm 16)]) := ⟨_, by taint_decide⟩

theorem ck_nil : Ck [] (.block []) := ⟨_, by taint_decide⟩

theorem ck_restore : Ck baseR (.block (restoreRegs 0 Wots.saved)) := ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.Wots4
