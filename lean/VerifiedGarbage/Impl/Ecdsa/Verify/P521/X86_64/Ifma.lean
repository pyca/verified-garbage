module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2

/-!
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA or AVX2

The public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply `vg_ecdsa_p521_verify_adx`'s
points, a call of the same function.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

open VG.Impl.Fe48.X86_64 (Vec)

/-- `R = [u]G + [v]Q`, with ECDH's functions (`part`) for the table and for the parts of the loop. -/
def points521Vec (a : Vec) : Prog isa :=
  match a with
  | .ifma => Impl.Fe48.X86_64.P521.jwindow publicJointAdx p521vx.MP' p521vx.pPow (p521vx.sl U) (p521vx.sl V) (p521vx.sl TT) (p521vx.sl SM) pointsP521Adx
    (Impl.Fe48.X86_64.P521.part "add_or_set" (Impl.Fe48.X86_64.P521.addOrSet Impl.Fe48.X86_64.P521.part)) Impl.Fe48.X86_64.P521.part
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.jwindow publicJointAdx p521vx.MP' p521vx.pPow (p521vx.sl U) (p521vx.sl V) (p521vx.sl TT) (p521vx.sl SM) pointsP521Adx
    (Impl.Fe48.X86_64.P521.Avx2.part "add_or_set" (Impl.Fe48.X86_64.P521.Avx2.addOrSet Impl.Fe48.X86_64.P521.Avx2.part)) Impl.Fe48.X86_64.P521.Avx2.part

def jointVerifyP521Ifma : Prog isa := Cfg.jointVerifyWith p521vx (points521Vec .ifma)
def jointVerifyP521Avx2 : Prog isa := Cfg.jointVerifyWith p521vx (points521Vec .avx2)

end VG.Impl.Ecdsa.Verify.X86_64
