module

public import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBasePrecomputed
public import VerifiedGarbage.Impl.X25519.X86_64.InvCall

/-!
# Ed25519's fixed-base multiplication on x86-64, its inversion's divsteps called

The code as emitted: the encoding's inversion is a call of
`vg_gf25519_r64_invert` as X25519 emits it (`invertCallC`, its divsteps
calls of `vg_gf25519_divsteps14`), where `pointEncode`, which the proofs run, calls
the inversion with its divsteps in place. Inlined, the two are the same code.
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64

/-- `pointAffine` as emitted. -/
def pointAffineC (fld : Arith) : Prog isa :=
  .seq VG.Impl.X25519.X86_64.invertCallC (.block (fieldCode fld affineOps))

/-- `pointEncode` as emitted. -/
def pointEncodeC (fld : Arith) : Prog isa :=
  .seq (pointAffineC fld) (.block (VG.Impl.X25519.X86_64.freeze 64 ++ pointSign ++
    VG.Impl.X25519.X86_64.freeze 96 ++ [.alu .add .r11 (.reg .rbx)]))

/-- `scalarBaseEngineOf` as emitted. -/
def scalarBaseEngineOfC (fld : Arith) (comb : Prog isa) : Prog isa :=
  .seq (scalarBasePrepare fld) (.seq comb (pointEncodeC fld))

/-- `vg_ed25519_scalar_base` as emitted. -/
def scalarBase_precomputedC (fld : Arith) : Prog isa :=
  scalarBaseWith (scalarBaseEngineOfC fld (combMultiply fld))

/-- `vg_ed25519_scalar_base_adx` as emitted. -/
def scalarBase_adxC : Prog isa :=
  scalarBaseWith (scalarBaseEngineOfC VG.Impl.X25519.X86_64.adx
    (combMultiply VG.Impl.X25519.X86_64.adx combSelectY))

/-- `vg_ed25519_scalar_base_ifma` as emitted. -/
def scalarBase_ifmaC : Prog isa :=
  scalarBaseWith (scalarBaseEngineOfC VG.Impl.X25519.X86_64.adx (Zmm.combCall VG.Impl.X25519.X86_64.adx))

end VG.Impl.Ed25519.X86_64
