module

-- separate module: the taint analysis of `forsPk`'s blocks, which builds in parallel with the proof of correctness

public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.Arm.Keep
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.Keep

/-!
# SLH-DSA on ARMv7: `forsPk`'s blocks, by the taint analysis

The blocks of `forsPk` (`Impl/SlhDsa/Arm/Verify.lean`) between the calls of
`thash4` leak only what the registers that address memory and count the
loops say (`taint_decide`), for each of the parameter sets (`VSet'`): the
prologue from the arguments `r0`–`r2`; a tree's leaf from `scratch` (`r4`),
`kp` (`r5`), the tree's signature (`r6`), the tree `r7` and `t·2^a` (`r10`);
the first part of a height, which branches on the index's bit, from `r4`,
`r6`, the height `r8` and the node's index `r9`, all public in
verification (the index is loaded from memory, which the analysis treats as
secret: the relational proof gives its value); a tree's end from `r4`, `r6`,
`r7` and `r10`; `pkFors`' blocks from `r4` and `r5`; the restores from `r4`. Also the registers each block without
calls writes (`writesOnly`), which `VerifyForsCT` keeps across it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm
open VG.Impl.SlhDsa.Arm.Verify (adrsA msgA fsaved)

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

/-- The parameter sets of the ARMv7 code (`VerifyBase.VSet`). -/
abbrev VSet' (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- The block of a tree's leaf. -/
def leafB (p : Params) : List Instr :=
  [.dp .add .r0 .r4 (.shifted .r7 .lsl 2), .ldr .r9 .r0 Layout.oFidx, .dp .add .r9 .r9 (.reg .r10)] ++
    setField .r4 (adrsA p 16) 3 ++ setFieldR .r4 (adrsA p 20) .r5 ++ setField .r4 (adrsA p 24) 0 ++
    setFieldR .r4 (adrsA p 28) .r9 ++ copyWords .r4 (msgA p) .r6 0 (p.n / 4)

/-- The first part of a height: the order, and the address. -/
def upU (p : Params) : Prog isa :=
  .seq (.seq (.block ([mov .r2 .r8] ++ mulN p.n .r2 ++
      [.dp .add .r2 .r2 (.reg .r6), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 p.n)),
        .dp .and .r0 .r9 (.imm 1), .cmp .r0 (.imm 0)]))
    (.ite .eq
        (.block (copyWords .r4 (msgA p + p.n) .r2 0 (p.n / 4)))
        (.block (copyWords .r4 (msgA p + p.n) .r4 (msgA p) (p.n / 4) ++ copyWords .r4 (msgA p) .r2 0 (p.n / 4)))))
    (.block ([.mov .r9 (.shifted .r9 .lsr 1), .dp .add .r0 .r8 (.imm 1)] ++
          setFieldR .r4 (adrsA p 24) .r0 ++ setFieldR .r4 (adrsA p 28) .r9))

/-- The end of a height. -/
def upE (p : Params) : List Instr := [.dp .add .r8 .r8 (.imm 1), .cmp .r8 (.imm (BitVec.ofNat 32 p.a))]

/-- The end of a tree. -/
def treeE (p : Params) : List Instr :=
  [mov .r0 .r7] ++ mulN p.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
    addI .r0 (Layout.laneB 0 + (Shake.layout p).msgOff) .r1 ++ copyWords .r0 0 .r4 (msgA p) (p.n / 4) ++
    addI .r6 ((p.a + 1) * p.n) .r0 ++ addI .r10 (2 ^ p.a) .r0 ++
    [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 p.k))]

/-- `pkFors`' fields, and its copy. -/
def pkF (p : Params) : List Instr :=
  lea .r1 .r4 (Layout.laneB 0) ++ setField .r1 ((Shake.layout p).adrsOff + 16) 4 ++
    setFieldR .r1 ((Shake.layout p).adrsOff + 20) .r5 ++ setField .r1 ((Shake.layout p).adrsOff + 24) 0 ++
    setField .r1 ((Shake.layout p).adrsOff + 28) 0

def pkC (p : Params) : List Instr :=
  lea .r0 .r4 (Layout.laneB 0 + (Shake.layout p).msgOff) ++ copyWords .r4 Layout.oMsg .r0 0 ((Shake.layout p).n / 4)

section
variable {p : Params} (hp : VSet' p)
include hp

theorem ck_entry : Ck [.r0, .r1, .r2] (.seq (.block Verify.fpro) (.seq (Fors.indices p.a p.k)
    (.block ([.mov .r7 (.imm 0), .mov .r10 (.imm 0)] : List Instr)))) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_leafB : Ck [.r4, .r5, .r6, .r7, .r10] (.block (leafB p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_leafB : writesOnly [.r0, .r9, .r12] (.block (leafB p)) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_upU : Ck [.r4, .r6, .r8, .r9] (upU p) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_upU : writesOnly [.r0, .r2, .r9, .r12] (upU p) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_upE : Ck [] (.block (upE p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_treeE : Ck [.r4, .r6, .r7, .r10] (.block (treeE p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_pkF : Ck [.r4, .r5] (.block (pkF p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_pkF : writesOnly [.r1, .r12] (.block (pkF p)) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_pkC : Ck [.r4] (.block (pkC p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

theorem ck_mov8 : Ck [] (.block [.mov .r8 (.imm 0)]) := ⟨_, by taint_decide⟩

theorem ck_frestore : Ck [.r4] (.block (restoreRegs 2 fsaved)) := ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.VerifyFors
