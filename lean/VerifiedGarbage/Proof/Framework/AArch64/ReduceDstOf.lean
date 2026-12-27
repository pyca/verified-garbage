module

public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Proof.Framework.UnfoldStep
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep

/-!
# AArch64: what an instruction writes, without equation lemmas

`dstOf` of an instruction given by its constructor, as a `dsimproc` (`Reduce.lean`): pass it to `simp` in
place of the function, whose equation lemmas are about a `match` with a case for every instruction.
-/

public meta section

namespace VG.AArch64

/-- `dstOf` unfolded on constructors (see `unfoldStep?`). -/
dsimproc_decl reduceDstOf (dstOf _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

end VG.AArch64

end
