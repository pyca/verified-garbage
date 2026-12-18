module

public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Impl.SlhDsa.X86.Tree
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Impl.SlhDsa.X86.Tree
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `levels`: the blocks, constant time

`levels` reads its pointers from its arguments, on the stack, into `edx`,
and addresses memory through them: the analysis of a block from registers
alone (`τr`) knows a value loaded from memory secret. So each block that
does is cut where the pointer is loaded (`scanA` and `scanB`, …), and each
part is checked from the registers that correctness determines from public
data at its start (`edx`, after the load). The blocks' lengths depend on `n`,
so each is checked for `n = 16` and `n = 32`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86
open VG.Impl.SlhDsa.X86 (Layout argAt mulN at_ setFieldR setFieldM copyWords)
open VG.Impl.SlhDsa.X86.Tree

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (L : Layout)

/-! ## The blocks, cut where a pointer is loaded -/

/-- `scanBody` up to the node's address in `edx`. -/
def scanA : List Instr :=
  [.mov .eax (.mem (var 5)), .alu .add .eax (.reg .edi), .alu .xor .eax (.mem (var 3)), .alu .sub .eax (.imm 1),
    .shift .shr .eax 31, .mov .ecx (.imm 0), .alu .sub .ecx (.reg .eax), .mov .edx (.reg .edi)] +++
  mulN L.n .edx +++ [.alu .add .edx (.mem aNodes)]

/-- The rest of `scanBody`. -/
def scanB : List Instr :=
  (List.range (L.n / 4)).flatMap (fun w =>
    [.mov .eax (.mem (at_ .edx (4 * w))), .alu .and .eax (.reg .ecx), .alu .xor .eax (.mem (at_ .ebx (oSel + 4 * w))),
      .store (at_ .ebx (oSel + 4 * w)) .eax]) +++
  [.alu .add .edi (.imm 1), .alu .cmp .edi (.reg .esi)]

theorem scanBody_eq : scanBody L = scanA L ++ scanB L := by
  simp only [scanBody, scanA, scanB, List.append_assoc, List.cons_append, List.nil_append]

/-- `halve` up to the path's node's address in `edx`. -/
def halveA : List Instr := [.mov .edx (.reg .ebp), .alu .sub .edx (.mem aZ0)] +++ mulN L.n .edx +++ [.alu .add .edx (.mem aAuth)]

/-- The rest of `halve`. -/
def halveB : List Instr :=
  ((List.range (L.n / 4)).flatMap fun w =>
    [.mov .eax (.mem (at_ .ebx (oSel + 4 * w))), .alu .xor .eax (.mem (at_ .edx (4 * w))), .store (at_ .edx (4 * w)) .eax]) +++
  [.shift .shr .esi 1, .mov .edi (.imm 0)]

theorem halve_eq : halve L = halveA L ++ halveB L := by
  simp only [halve, toPath, halveA, halveB, List.append_assoc, List.cons_append, List.nil_append]

/-- `levelLanes` up to the nodes' address in `edx`. -/
def lanesA : List Instr := [.mov .edx (.reg .edi)] +++ mulN (2 * L.n) .edx +++ [.alu .add .edx (.mem aNodes)]

/-- The rest of `levelLanes`. -/
def lanesB : List Instr := (List.range 4).flatMap (nodeLane L)

theorem levelLanes_eq : levelLanes L = lanesA L ++ lanesB L := by
  simp only [levelLanes, lanesA, lanesB, List.append_assoc, List.cons_append, List.nil_append]

/-- `levelOut` up to the nodes' address in `edx`. -/
def outA : List Instr := [.mov .edx (.reg .edi)] +++ mulN L.n .edx +++ [.alu .add .edx (.mem aNodes)]

/-- The rest of `levelOut`. -/
def outB : List Instr :=
  (List.range 4).flatMap (fun k => copyWords .edx (L.n * k) .ebx (Layout.laneA k + L.msgOff) (L.n / 4)) +++
    [.alu .add .edi (.imm 4), .alu .cmp .edi (.reg .esi)]

theorem levelOut_eq : levelOut L = outA L ++ outB L := by
  simp only [levelOut, outA, outB, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Constant time -/

theorem init_ct : (VG.X86.sseTaint.check (τr [.esp]) (.block [.mov .esi (.mem aCount), .mov .ebp (.mem aZ0)])
    (.block [] 1024)).isSome = true := by taint_decide

theorem next_ct : (VG.X86.sseTaint.check (τr [.ebx]) (.block nextHeight) (.block [] 1024)).isSome = true := by
  taint_decide

variable {L}

theorem scanInit_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx]) (.block (scanInit L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx]) (.block (scanInit ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx]) (.block (scanInit ⟨32, 0⟩)) _).isSome = true)⟩

theorem scanA_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (scanA L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (scanA ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (scanA ⟨32, 0⟩)) _).isSome = true)⟩

theorem scanB_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (scanB L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (scanB ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (scanB ⟨32, 0⟩)) _).isSome = true)⟩

theorem halveA_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block (halveA L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (halveA ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (halveA ⟨32, 0⟩)) _).isSome = true)⟩

theorem halveB_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (halveB L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (halveB ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (halveB ⟨32, 0⟩)) _).isSome = true)⟩

theorem lanesA_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block (lanesA L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (lanesA ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (lanesA ⟨32, 0⟩)) _).isSome = true)⟩

theorem lanesB_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (lanesB L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (lanesB ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (lanesB ⟨32, 0⟩)) _).isSome = true)⟩

theorem outA_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.esp]) (.block (outA L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (outA ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.esp]) (.block (outA ⟨32, 0⟩)) _).isSome = true)⟩

theorem outB_ct (hn : L.n = 16 ∨ L.n = 32) :
    ∃ hc, (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (outB L)) hc).isSome = true := by
  obtain ⟨n, len⟩ := L
  simp only at hn
  rcases hn with rfl | rfl
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (outB ⟨16, 0⟩)) _).isSome = true)⟩
  · exact ⟨_, (by taint_decide : (VG.X86.sseTaint.check (τr [.ebx, .edx]) (.block (outB ⟨32, 0⟩)) _).isSome = true)⟩

end VG.Proof.SlhDsa.X86.Levels
