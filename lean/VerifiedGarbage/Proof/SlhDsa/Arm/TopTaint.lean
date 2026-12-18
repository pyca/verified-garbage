module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Shake
public import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Shake
meta import VerifiedGarbage.Proof.Framework.Arm.Taint

/-!
# SLH-DSA on ARMv7: signing's blocks, by the taint analysis

The blocks of signing (`Impl/SlhDsa/Arm/Shake.lean`) leak only what the
registers that address memory say (`taint_decide`), for each parameter set
(`Set4`): the test of `ctx_len` and the prologue (`signPro`), which read the
stack arguments (`CkA`: the taint with the 16 bytes of stack arguments
public), from the arguments `r0`–`r3`; the Keccak state's zeroing from
`scratch` (`r4`); the block after the hashes from `scratch` and `sig`
(`r4`, `r10`); the hypertree's blocks from `scratch`, the next XMSS
signature and the layer (`r4`, `r5`, `r6`); the epilogue from `scratch`.
The proofs of constant time relate two runs through them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.TopTaint

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

/-- The taint in which the registers `rs` and the 16 bytes of stack arguments are public. -/
def τA (rs : List Reg) : VG.Arm.Taint.T := { regs := RegSet.ofList rs, flags := false, argLen := 16 }

/-- Code the taint analysis proves constant time from the registers `rs` and
the stack arguments. -/
abbrev CkA (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (τA rs) c hc).isSome = true

/-- The parameter sets on ARMv7. -/
abbrev Set4 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

theorem ck_branch : CkA [] (.block [.ldrSp .r12 0, .mov .r12 (.shifted .r12 .lsr 8), .cmp .r12 (.imm 0)]) :=
  ⟨_, by taint_decide⟩

theorem ck_ret2 : Ck [] (.block [.mov .r0 (.imm 2)]) := ⟨_, by taint_decide⟩

theorem ck_zero : Ck [.r4] (.block Shake.zeroState) := ⟨_, by taint_decide⟩

theorem ck_epi : Ck [.r4] (.block (restoreRegsAt Layout.oTop Shake.topSaved ++ ([.mov .r0 (.imm 1)] : List Instr))) :=
  ⟨_, by taint_decide⟩

section
variable {p : Params} (hp : Set4 p)
include hp

theorem ck_pro : CkA [.r0, .r1, .r2, .r3] (.block (Shake.signPro p 4)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_fblock : Ck [.r4, .r10] (.block (Shake.seedLanes p ++ Shake.parseIdx p ++ ([.mov .r6 (.imm 0)] : List Instr) ++
    Shake.treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, .dp .add .r1 .r10 (.imm (BitVec.ofNat 32 p.n)), mov .r2 .r9])) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_init : Ck [.r10] (.block (([.mov .r6 (.imm 0), mov .r5 .r10] : List Instr) ++ addI .r5 (p.n + p.forsSigLen) .r0)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_lblock : Ck [.r4, .r5, .r6] (.block (Shake.treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5])) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_next : Ck [.r5, .r6] (.block (addI .r5 p.xmssSigLen .r0 ++
    ([.mov .r9 (.shifted .r7 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp)),
      .mov .r7 (.shifted .r7 .lsr p.hp), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - p.hp)),
      .mov .r8 (.shifted .r8 .lsr p.hp), .dp .add .r6 .r6 (.imm 1), .cmp .r6 (.imm (BitVec.ofNat 32 p.d))] : List Instr))) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

end VG.Proof.SlhDsa.Arm.TopTaint
