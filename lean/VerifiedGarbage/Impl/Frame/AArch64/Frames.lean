module

/-! # Whose stack frames a function keeps (AArch64) -/

-- separate module: registration files name `Frames` in their lists' types, and import no other
-- module of `Impl/` publicly.

@[expose] public section

namespace VG.Impl.Frame.AArch64

/-- Whose stack frames a function keeps: those of Rust and C (AAPCS64), whose
frame record is at the stack pointer, or those of Go's assembler, whose return
address is (`goFramed`). -/
inductive Frames where
  | rust
  | go
  deriving DecidableEq, Repr

/-- Whether the frames are AAPCS64's. -/
def Frames.isRust : Frames → Bool
  | .rust => true
  | .go => false

end VG.Impl.Frame.AArch64
