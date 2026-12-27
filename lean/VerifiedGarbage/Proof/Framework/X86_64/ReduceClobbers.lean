module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.Proof.Framework.UnfoldStep
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep

/-!
# x86-64: what an instruction writes, without equation lemmas

`Taint.clobbers`, `Taint.dstOf` and `Instr.vecLevel` of an instruction given by its constructor,
as `dsimproc`s (`Reduce.lean`): pass them to `simp` in place of the functions.
Each function's equation lemmas are about a `match` with a case for every
instruction, which `simp` tries in turn at every instruction.
-/

public meta section

namespace VG.X86_64

/-- `Taint.clobbers` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceClobbers (Taint.clobbers _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `Taint.dstOf` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceDstOf (Taint.dstOf _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

/-- `Instr.vecLevel` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceVecLevel (Instr.vecLevel _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

end VG.X86_64

end
