module

public import VerifiedGarbage.Impl.X25519.X86.Field32

/-! The shared addition chain for inversion and square-root recovery. -/

@[expose] public section

namespace VG.Impl.Ed25519.X86
open VG.X86

def Z2 : Nat := 128
def T0 : Nat := 512
def T1 : Nat := 544
/-- From z in Z2, leave z^(2^250 - 1) in T1 and z^11 in T0: a call of
`vg_gf25519_r32_pow250` (`Field32.powCall`), which keeps them at these offsets. -/
def power250 : Prog isa := VG.Impl.X25519.X86.Field32.powCall

/-- `z^(p-2)` in T1 (`Field32.invert`). -/
def invert : Prog isa := VG.Impl.X25519.X86.Field32.invert

/-- `z^((p-5)/8)` in T1: the chain, two squarings, and the product by `z`, which the chain
leaves in its copy (`AC`); the squarings and the product by calls. -/
def rootPower : Prog isa :=
  .seq power250 (.seq (VG.Impl.X25519.X86.Field32.csqn T1 T1 2)
    (VG.Impl.X25519.X86.Field32.cmul T1 T1 VG.Impl.X25519.X86.Field32.AC))

end VG.Impl.Ed25519.X86
