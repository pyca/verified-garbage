module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3

/-! # Calling `vg_keccak_f1600_x3` from code that keeps `x30` in its working space -/

@[expose] public section

namespace VG.Impl.Sha3.AArch64.Hybrid.X3

open VG VG.AArch64

/-- Permutes two states at `rb`, one `o₁` bytes after it, with 136 bytes of working space `o₂` bytes after it. -/
def call (sha3 : PairKernel) (rb : Reg) (o₁ o₂ : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128, .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁])
    (.seq (.call (name sha3) (code sha3)) (.block [.ldr .x .x30 rb (o₂ + 128)]))

end VG.Impl.Sha3.AArch64.Hybrid.X3
