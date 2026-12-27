module

public import VerifiedGarbage.Impl.Frame.AArch64.Go

/-!
# What Go's frames are for a function called (AArch64)

`toGo` has a case for each shape of a function called, so its equation lemmas take seconds to generate, in every
module that asks for them: these say it once, of the function (`goFn`).
-/

@[expose] public section

namespace VG.AArch64

open Impl.Frame.AArch64

/-- What `toGo` makes of a function called. -/
def goFn : Prog isa → Prog isa
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16) => goData (dataOf b) (toGo (dataOf b) b)
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16) => goFrame 16 (toGo 0 b)
  | .frame (.alloc m) (.block is) (.free _) => goLeaf m is
  | b => if writesLr b then .frame (.strLrPre 16) (toGo 16 b) (.ldrLrPost 16) else toGo 0 b

theorem toGo_call (k : Nat) (n : String) (b : Prog isa) : toGo k (.call n b) = .call n (goFn b) := by
  unfold goFn
  split
  · rw [toGo]
  · rw [toGo]; with_reducible assumption
  · rw [toGo]
  · rw [toGo] <;> with_reducible assumption

theorem toGo_icall (k : Nat) (i : Instr) (n : String) (b nx : Prog isa) :
    toGo k (.icall i n b nx) = .icall i n (goFn b) (toGo k nx) := by
  unfold goFn
  split
  · rw [toGo]
  · rw [toGo]; with_reducible assumption
  · rw [toGo]
  · rw [toGo] <;> with_reducible assumption

end VG.AArch64
