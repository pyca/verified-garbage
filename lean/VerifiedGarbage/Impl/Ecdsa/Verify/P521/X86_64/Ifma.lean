module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdh.P521.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2

/-!
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA or AVX2

The public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply the baseline's points, a call of
`vg_p521_joint` (`pointsP521`).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

open VG.Impl.Fe48.X86_64 (Vec)

/-- `R = [u]G + [v]Q`, with ECDH's functions (`part`) for the table and for the parts of the loop. -/
def points521Vec (a : Vec) (ci : Cfg := p521vx) : Prog isa :=
  match a with
  | .ifma => Impl.Fe48.X86_64.P521.jwindow publicJointAdx p521vx.MP' ci.pPow (p521vx.sl U) (p521vx.sl V) (p521vx.sl TT) (p521vx.sl SM) pointsP521
    (Impl.Fe48.X86_64.P521.part "add_or_set" (Impl.Fe48.X86_64.P521.addOrSet Impl.Fe48.X86_64.P521.part)) Impl.Fe48.X86_64.P521.part
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.jwindow publicJointAdx p521vx.MP' ci.pPow (p521vx.sl U) (p521vx.sl V) (p521vx.sl TT) (p521vx.sl SM) pointsP521
    (Impl.Fe48.X86_64.P521.Avx2.part "add_or_set" (Impl.Fe48.X86_64.P521.Avx2.addOrSet Impl.Fe48.X86_64.P521.Avx2.part)) Impl.Fe48.X86_64.P521.Avx2.part

/-- `p521vx` but for `invIfma`: `s⁻¹ mod n` by `vg_inv9_ifma`. -/
def p521vxi : Cfg := { p521vx with invIfma := true }

/-- The verifier with AVX512_IFMA: its inversions, of `s` modulo `n` and of its table's coordinates, by `vg_inv9_ifma`
(`p521vxi`, ECDH's `p521xi`). -/
def jointVerifyP521Ifma : Prog isa := Cfg.jointVerifyWith p521vxi.divs (points521Vec .ifma Impl.Ecdh.X86_64.p521xi.divs)
/-- `points521Vec .avx2` for CPUs with AVX2 and BMI2 but not ADX: its scalar products those of the baseline's
verifier (`p521v`, `publicJoint`), the parts that run them under names of their own (`partNoAdx`). -/
def points521Avx2NoAdx (ci : Cfg := p521v) : Prog isa :=
  Impl.Fe48.X86_64.P521.Avx2.jwindow publicJoint p521v.MP' ci.pPow (p521v.sl U) (p521v.sl V) (p521v.sl TT) (p521v.sl SM) pointsP521
    (Impl.Fe48.X86_64.P521.Avx2.partNoAdx "add_or_set" (Impl.Fe48.X86_64.P521.Avx2.addOrSet Impl.Fe48.X86_64.P521.Avx2.partNoAdx))
    Impl.Fe48.X86_64.P521.Avx2.partNoAdx

/-- The verifier in vectors without ADX: the baseline's (`p521v`) with `points521Avx2NoAdx` for its points. -/
def jointVerifyP521Avx2NoAdx : Prog isa := Cfg.jointVerifyWith p521v.divs (points521Avx2NoAdx p521v.divs)

end VG.Impl.Ecdsa.Verify.X86_64
