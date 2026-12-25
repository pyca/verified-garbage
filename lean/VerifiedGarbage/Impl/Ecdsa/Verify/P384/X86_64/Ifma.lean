module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA or AVX2

The public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply the
loop in scalar code of the baseline verification (`windowP384`), a function that they share.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P384.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

open VG.Impl.Fe48.X86_64 (Vec)

/-- `R = [u]G + [v]Q`, with ECDH's functions (`part`) for the parts of the table and of the loop. -/
def points384Vec (a : Vec) (ci : Cfg := p384x) : Prog isa :=
  Impl.Fe48.X86_64.P384.jwindow (Impl.Ecdh.X86_64.Cfg.jwinCfgO p384x) publicJointAdx (Impl.Ecdh.X86_64.Cfg.invJAProg ci)
    (2 * (p384x.R * p384x.R) % p384x.C.p) Impl.Fe48.X86_64.P384.rInv (p384vx.sl U) (p384vx.sl V) windowP384 a
    (Impl.Fe48.X86_64.P384.part a "add_or_set" (Impl.Fe48.X86_64.P384.addOrSet a (Impl.Fe48.X86_64.P384.part a))) (Impl.Fe48.X86_64.P384.part a)

/-- `p384vx` but for `invIfma`: `s⁻¹ mod n` by `vg_inv6_ifma`. -/
def p384vxi : Cfg := { p384vx with invIfma := true }

/-- The verifier with AVX512_IFMA: its inversions, of `s` modulo `n` and of its table's coordinates, by `vg_inv6_ifma`
(`p384vxi`, ECDH's `p384xi`). -/
def jointVerifyP384Ifma : Prog isa := Cfg.jointVerifyWith p384vxi (points384Vec .ifma Impl.Ecdh.X86_64.p384xi)
/-- `points384Vec .avx2` for CPUs with AVX2 but not ADX: its scalar products without BMI2 and ADX, those of ECDH's
(`p384xNoAdx`) and of the baseline's verifier (`p384v`, `publicJoint`). -/
def points384Avx2NoAdx (ci : Cfg := Impl.Ecdh.X86_64.p384xNoAdx) : Prog isa :=
  Impl.Fe48.X86_64.P384.jwindow (Impl.Ecdh.X86_64.Cfg.jwinCfgO Impl.Ecdh.X86_64.p384xNoAdx) publicJoint
    (Impl.Ecdh.X86_64.Cfg.invJAProg ci)
    (2 * (Impl.Ecdh.X86_64.p384xNoAdx.R * Impl.Ecdh.X86_64.p384xNoAdx.R) % Impl.Ecdh.X86_64.p384xNoAdx.C.p) Impl.Fe48.X86_64.P384.rInv
    (p384v.sl U) (p384v.sl V) windowP384 .avx2
    (Impl.Fe48.X86_64.P384.part .avx2 "add_or_set" (Impl.Fe48.X86_64.P384.addOrSet .avx2 (Impl.Fe48.X86_64.P384.part .avx2)))
    (Impl.Fe48.X86_64.P384.part .avx2)

/-- The verifier in vectors without ADX: the baseline's (`p384v`) with `points384Avx2NoAdx` for its points. -/
def jointVerifyP384Avx2NoAdx : Prog isa := Cfg.jointVerifyWith p384v.divs (points384Avx2NoAdx Impl.Ecdh.X86_64.p384xNoAdx.divs)

end VG.Impl.Ecdsa.Verify.X86_64
