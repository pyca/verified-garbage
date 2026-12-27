module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Proof.Framework.UnfoldStep
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep

/-!
# x86-64: the model's functions on constructors, without their equation lemmas

Each `dsimproc` here unfolds a function of the model applied to arguments
given by their constructors (`unfoldStep?`): pass it to `simp` in place of
the function (`reduceExec` for `exec`, `reduceInstrDst` for `Instr.dst`, `reduceXBinOpEval` for `XBinOp.eval`, `reduceVBinOpSse` for `VBinOp.sse`, `reduceVOpExec` for `VOp.exec`, `reduceAddrs` for `addrs`). Unlike the function's equation lemmas, it realizes
nothing in the module that uses it.
-/

public meta section

namespace VG.X86_64

/-- `exec` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceExec (exec _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `Instr.dst` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceInstrDst (Instr.dst _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `XBinOp.eval` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceXBinOpEval (XBinOp.eval _ _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `VBinOp.sse` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceVBinOpSse (VBinOp.sse _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `addrs` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceAddrs (addrs _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `VOp.exec` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceVOpExec (VOp.exec _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

end VG.X86_64

end

/-! ## What `add rsp` leaves but the flags

`addRspFlags` (the flags of `addRsp`, `TCB/X86_64/Isa.lean`) changes only the
flags: these keep its flags folded, as a function of `rsp`. -/

@[expose] public section

namespace VG.X86_64

variable (s : State) (b : Nat)

@[simp] theorem addRspFlags_gpr : (addRspFlags s b).gpr = s.gpr := rfl
@[simp] theorem addRspFlags_xmm : (addRspFlags s b).xmm = s.xmm := rfl
@[simp] theorem addRspFlags_ymmHi : (addRspFlags s b).ymmHi = s.ymmHi := rfl
@[simp] theorem addRspFlags_zmmHi : (addRspFlags s b).zmmHi = s.zmmHi := rfl
@[simp] theorem addRspFlags_ymmH : (addRspFlags s b).ymmH = s.ymmH := rfl
@[simp] theorem addRspFlags_zmmHiH : (addRspFlags s b).zmmHiH = s.zmmHiH := rfl
@[simp] theorem addRspFlags_mxcsr : (addRspFlags s b).mxcsr = s.mxcsr := rfl
@[simp] theorem addRspFlags_kreg : (addRspFlags s b).kreg = s.kreg := rfl
@[simp] theorem addRspFlags_mem : (addRspFlags s b).mem = s.mem := rfl
@[simp] theorem addRspFlags_rd : (addRspFlags s b).rd = s.rd := rfl
@[simp] theorem addRspFlags_wr : (addRspFlags s b).wr = s.wr := rfl
@[simp] theorem addRspFlags_unknowns : (addRspFlags s b).unknowns = s.unknowns := rfl
@[simp] theorem addRspFlags_syms : (addRspFlags s b).syms = s.syms := rfl

/-- The flags depend on `rsp` alone. -/
theorem addRspFlags_congr {s t : State} (h : s.gpr .rsp = t.gpr .rsp) (b : Nat) :
    (addRspFlags s b).cf = (addRspFlags t b).cf ∧ (addRspFlags s b).zf = (addRspFlags t b).zf ∧
      (addRspFlags s b).sf = (addRspFlags t b).sf ∧ (addRspFlags s b).of = (addRspFlags t b).of := by
  simp only [addRspFlags, State.setFlags, h, and_self]

/-! ## The instructions that push and pop frames

`push` and `pop` are `none` but for three instructions each. `cases isPush h`, of `h : isa.push i s = some s₁`,
leaves those three, where `cases i` leaves every instruction of the model to rule out. -/

/-- The instructions that push a frame. -/
inductive IsPush : Instr → Prop
  | push (rs : List Reg) : IsPush (.push rs)
  | subRsp (bytes : Nat) : IsPush (.subRsp bytes)
  | allocDyn (r tmp : Reg) (max : Nat) : IsPush (.allocDyn r tmp max)

/-- The instructions that pop a frame. -/
inductive IsPop : Instr → Prop
  | pop (r : Reg) (k : Nat) : IsPop (.pop r k)
  | addRsp (bytes : Nat) : IsPop (.addRsp bytes)
  | freeDyn : IsPop .freeDyn

theorem isPush {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) : IsPush i := by
  cases i <;> first | constructor | cases h

theorem isPop {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') : IsPop j := by
  cases j <;> first | constructor | cases h

end VG.X86_64
