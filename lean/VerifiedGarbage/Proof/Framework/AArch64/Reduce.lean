module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.Framework.UnfoldStep
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep

/-!
# AArch64: the model's functions on constructors, without their equation lemmas

Each `dsimproc` here unfolds a function of the model applied to arguments
given by their constructors (`unfoldStep?`): pass it to `simp` in place of
the function (`reduceExec` for `exec`, `reduceVOpEval` for `VOp.eval`). Unlike the function's equation lemmas, it realizes
nothing in the module that uses it.
-/

public meta section

namespace VG.AArch64

/-- `exec` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceExec (exec _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `VOp.eval` unfolded on constructors (see `unfoldStep?`). -/
dsimproc reduceVOpEval (VOp.eval _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `addrs` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceAddrs (addrs _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

end VG.AArch64

end

/-! ## The instructions that push and pop frames

`push` and `pop` are `none` but for six instructions each. `cases isPush h`, of `h : isa.push i s = some s₁`,
leaves those six, where `cases i` leaves every instruction of the model to rule out. -/

@[expose] public section

namespace VG.AArch64

/-- The instructions that push a frame. -/
inductive IsPush : Instr → Prop
  | push (r : Reg) : IsPush (.push r)
  | pushPair (t1 t2 : Reg) (bytes : Nat) : IsPush (.pushPair t1 t2 bytes)
  | strLrPre (bytes : Nat) : IsPush (.strLrPre bytes)
  | sturFp : IsPush .sturFp
  | alloc (bytes : Nat) : IsPush (.alloc bytes)
  | allocDyn (r tmp : Reg) (max : Nat) : IsPush (.allocDyn r tmp max)

/-- The instructions that pop a frame. -/
inductive IsPop : Instr → Prop
  | pop (r : Reg) : IsPop (.pop r)
  | popPair (t1 t2 : Reg) (bytes : Nat) : IsPop (.popPair t1 t2 bytes)
  | ldrLrPost (bytes : Nat) : IsPop (.ldrLrPost bytes)
  | ldurFp : IsPop .ldurFp
  | free (bytes : Nat) : IsPop (.free bytes)
  | freeDyn (tmp : Reg) : IsPop (.freeDyn tmp)

theorem isPush {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) : IsPush i := by
  cases i <;> first | constructor | cases h

theorem isPop {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') : IsPop j := by
  cases j <;> first | constructor | cases h

end VG.AArch64
