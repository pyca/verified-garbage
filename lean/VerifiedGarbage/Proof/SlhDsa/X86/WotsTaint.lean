module

public import VerifiedGarbage.Impl.SlhDsa.X86.Wots
public import VerifiedGarbage.Proof.Framework.X86.Taint
public import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.SlhDsa.X86.Wots
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Framework.NativeTaint
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `wotsLeaves4`: the blocks the taint analysis checks

The straight-line blocks of `wotsLeaves4`, for each layout of the SHAKE
parameter sets (`n` 16 or 32), checked by the taint analysis from the taint
`τA rs`: the registers `rs` public, and above `esp` the leaf's frame of 16
bytes (as four slots the analysis never reads), the return address, then
the arguments `kp` and `sig`, public, which the blocks read as `[esp + 20]`
and `[esp + 24]`. `idx`, at `[esp + 28]`, is secret, and so are the digits,
the masks and every value in `scratch`: the blocks address memory only from
`esp`, `ebx` (`scratch`), `esi` (the chain), `kp` and `sig`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.Impl.SlhDsa.X86

/-- The registers `rs` public, and the arguments `kp` and `sig` 20 bytes
above `esp`. -/
def τA (rs : List Reg) : VG.X86.Taint.T :=
  { regs := .ofList rs, flags := false, argLen := 12, stk := [none, none, none, none] }

/-- The layouts of the SHAKE parameter sets. -/
abbrev L16 : Layout := ⟨16, 35⟩
abbrev L32 : Layout := ⟨32, 67⟩

/-- The blocks of `wotsLeaves4` for the layout `L`, constant time. -/
structure TaintOk (L : Layout) : Prop where
  setup : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx]) (.block (Wots.setup L)) hc).isSome = true
  prf : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx, .esi]) (.block (Wots.prfLanes L)) hc).isSome = true
  hashType : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx, .esi]) (.block (Wots.hashType L)) hc).isSome = true
  stepPre : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx, .esi])
    (.block (Wots.capture L ++ Wots.hashAdrs L)) hc).isSome = true
  final : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx, .esi]) (.block (Wots.capture L ++ (Wots.toB L ++
    [.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 L.len))]))) hc).isSome = true
  leaf : ∃ hc, (VG.X86.sseTaint.check (τA [.esp, .ebx]) (.block (Wots.leafPtr L ++ (List.range 4).flatMap fun k =>
    copyWords .edx (L.n * k) .ebx (Layout.laneB k + L.msgOff) (L.n / 4))) hc).isSome = true

theorem taintOk16 : TaintOk L16 :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩⟩

theorem taintOk32 : TaintOk L32 :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩⟩

/-- The blocks of `wotsLeaves4` for the layout `L` never write `esp`. -/
structure NoSpOk (L : Layout) : Prop where
  setup : (Wots.setup L).all (fun i => !VG.X86.Taint.clobbers i .esp) = true
  prf : (Wots.prfLanes L).all (fun i => !VG.X86.Taint.clobbers i .esp) = true
  hashType : (Wots.hashType L).all (fun i => !VG.X86.Taint.clobbers i .esp) = true
  stepPre : (Wots.capture L ++ Wots.hashAdrs L).all (fun i => !VG.X86.Taint.clobbers i .esp) = true
  final : (Wots.capture L ++ (Wots.toB L ++
    ([.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 L.len))] : List Instr))).all
      (fun i => !VG.X86.Taint.clobbers i .esp) = true
  leaf : (Wots.leafPtr L ++ (List.range 4).flatMap fun k =>
    copyWords .edx (L.n * k) .ebx (Layout.laneB k + L.msgOff) (L.n / 4)).all
      (fun i => !VG.X86.Taint.clobbers i .esp) = true
  fpSetup : (Wots.setup L).all (fun i => !VG.X86.Taint.clobbers i .ebp) = true
  fpPrf : (Wots.prfLanes L).all (fun i => !VG.X86.Taint.clobbers i .ebp) = true
  fpHashType : (Wots.hashType L).all (fun i => !VG.X86.Taint.clobbers i .ebp) = true
  fpStepPre : (Wots.capture L ++ Wots.hashAdrs L).all (fun i => !VG.X86.Taint.clobbers i .ebp) = true
  fpFinal : (Wots.capture L ++ (Wots.toB L ++
    ([.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 L.len))] : List Instr))).all
      (fun i => !VG.X86.Taint.clobbers i .ebp) = true
  fpLeaf : (Wots.leafPtr L ++ (List.range 4).flatMap fun k =>
    copyWords .edx (L.n * k) .ebx (Layout.laneB k + L.msgOff) (L.n / 4)).all
      (fun i => !VG.X86.Taint.clobbers i .ebp) = true

theorem noSpOk16 : NoSpOk L16 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem noSpOk32 : NoSpOk L32 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- A step's counter, which reads no memory. -/
theorem stepEnd_taint :
    (VG.X86.sseTaint.check (τr []) (.block [.alu .add .edi (.imm 1), .alu .cmp .edi (.imm 15)]) (.block [] 1024)).isSome =
      true := by
  taint_decide

end VG.Proof.SlhDsa.X86.Wots4
