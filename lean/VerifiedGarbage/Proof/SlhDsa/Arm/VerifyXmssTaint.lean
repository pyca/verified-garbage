module

-- separate module: the taint analysis of `xmssPk`'s blocks, which builds in parallel with the proof of correctness

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTaint
meta import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTaint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.Keep

/-!
# SLH-DSA on ARMv7: `xmssPk`'s blocks, by the taint analysis

The blocks of `xmssPk` (`Impl/SlhDsa/Arm/Verify.lean`) between the calls of
`thash4` leak only what the registers that address memory and count the
loops say (`taint_decide`), for each of the parameter sets (`VSet'`): the
prologue from the arguments `r0`–`r2`; a chain's head from `scratch`
(`r4`), `idx` (`r5`), the chain `r7` and its signature value `r9`; a step's
address from `r4` and the step `r8`; a chain's end from `r4`, `r7` and `r9`;
the WOTS⁺ public key's blocks from `r4` and `r5`; the first part of a
height, which branches on `idx`'s bit, from `r4`, `sig` (`r6`), the height
`r10` and `⌊idx / 2^z⌋` (`r11`), all public in verification; the end from
`r4`. The digit a chain starts from is loaded from memory, which the analysis
treats as secret: the relational proof gives its value, and relates the
branch on it (`VerifyXmssCT`). Also the registers each block without calls
writes (`writesOnly`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyXmss

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm
open VG.Impl.SlhDsa.Arm.Verify (adrsA msgA xsaved)
open VG.Proof.SlhDsa.Arm.VerifyFors (Ck VSet')

/-- A chain's head. -/
def headB (p : Params) : List Instr :=
  setField .r4 (adrsA p 16) 0 ++ setFieldR .r4 (adrsA p 20) .r5 ++ setFieldR .r4 (adrsA p 24) .r7 ++
    copyWords .r4 (msgA p) .r9 0 (p.n / 4) ++
    [.dp .add .r0 .r4 (.reg .r7), .ldrb .r8 .r0 Layout.oDigits, .cmp .r8 (.imm 15)]

/-- A chain's end. -/
def ctailB (p : Params) : List Instr :=
  [mov .r0 .r7] ++ mulN p.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
    addI .r0 (Layout.laneB 0 + (Shake.layout p).msgOff) .r1 ++ copyWords .r0 0 .r4 (msgA p) (p.n / 4) ++
    [.dp .add .r9 .r9 (.imm (BitVec.ofNat 32 p.n)), .dp .add .r7 .r7 (.imm 1),
      .cmp .r7 (.imm (BitVec.ofNat 32 p.len))]

/-- The WOTS⁺ public key's fields, and its copy. -/
def wpkF (p : Params) : List Instr :=
  lea .r1 .r4 (Layout.laneB 0) ++ setField .r1 ((Shake.layout p).adrsOff + 16) 1 ++
    setFieldR .r1 ((Shake.layout p).adrsOff + 20) .r5 ++
    setField .r1 ((Shake.layout p).adrsOff + 24) 0 ++ setField .r1 ((Shake.layout p).adrsOff + 28) 0

def wpkC (p : Params) : List Instr :=
  lea .r0 .r4 (Layout.laneB 0 + (Shake.layout p).msgOff) ++ copyWords .r4 (msgA p) .r0 0 (p.n / 4)

/-- The first part of a height: the order, and the address. -/
def pathU (p : Params) : Prog isa :=
  .seq (.seq (.block ([mov .r2 .r10] ++ mulN p.n .r2 ++
      [.dp .add .r2 .r2 (.reg .r6)] ++ addI .r2 (p.len * p.n) .r3 ++
      [.dp .and .r0 .r11 (.imm 1), .cmp .r0 (.imm 0)]))
    (.ite .eq
        (.block (copyWords .r4 (msgA p + p.n) .r2 0 (p.n / 4)))
        (.block (copyWords .r4 (msgA p + p.n) .r4 (msgA p) (p.n / 4) ++ copyWords .r4 (msgA p) .r2 0 (p.n / 4)))))
    (.block (setField .r4 (adrsA p 16) 2 ++ setField .r4 (adrsA p 20) 0 ++
          [.dp .add .r0 .r10 (.imm 1)] ++ setFieldR .r4 (adrsA p 24) .r0 ++
          [.mov .r11 (.shifted .r11 .lsr 1)] ++ setFieldR .r4 (adrsA p 28) .r11))

/-- The end of a height. -/
def pathE (p : Params) : List Instr := [.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm (BitVec.ofNat 32 p.hp))]

/-- The root to `oMsg`, and the restores. -/
def finB (p : Params) : List Instr :=
  copyWords .r4 Layout.oMsg .r4 (msgA p) (p.n / 4) ++ restoreRegs 1 xsaved

section
variable {p : Params} (hp : VSet' p)
include hp

theorem ck_xentry : Ck [.r0, .r1, .r2] (.seq (.block Verify.xpro) (.seq (Xmss.digits (Shake.layout p))
    (.block ([.mov .r7 (.imm 0), mov .r9 .r6] : List Instr)))) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_head : Ck [.r4, .r5, .r7, .r9] (.block (headB p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_sf28 : Ck [.r4, .r8] (.block (setFieldR .r4 (adrsA p 28) .r8)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_sf28 : writesOnly [.r12] (.block (setFieldR .r4 (adrsA p 28) .r8)) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_ctail : Ck [.r4, .r7, .r9] (.block (ctailB p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_wpkF : Ck [.r4, .r5] (.block (wpkF p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_wpkF : writesOnly [.r1, .r12] (.block (wpkF p)) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_wpkC : Ck [.r4] (.block (wpkC p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_pathU : Ck [.r4, .r6, .r10, .r11] (pathU p) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem wo_pathU : writesOnly [.r0, .r2, .r3, .r11, .r12] (pathU p) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem ck_pathE : Ck [] (.block (pathE p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_fin : Ck [.r4] (.block (finB p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

theorem ck_stepE : Ck [] (.block [.dp .add .r8 .r8 (.imm 1), .cmp .r8 (.imm 15)]) := ⟨_, by taint_decide⟩

theorem ck_pstart : Ck [] (.block [.mov .r10 (.imm 0), mov .r11 .r5]) := ⟨_, by taint_decide⟩

end VG.Proof.SlhDsa.Arm.VerifyXmss
