module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA

The public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply `vg_ecdsa_p384_verify_adx`'s
loop, a call of the same function.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P384.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `R = [u]G + [v]Q`. -/
def points384Ifma : Prog isa :=
  Impl.Fe48.X86_64.P384.jwindow (Impl.Ecdh.X86_64.Cfg.jwinCfgO p384x) publicJointAdx (Impl.Ecdh.X86_64.Cfg.invJAProg p384x)
    (2 * (p384x.R * p384x.R) % p384x.C.p) Impl.Fe48.X86_64.P384.rInv (p384vx.sl U) (p384vx.sl V) windowP384Adx
    (.call "vg_p384_add_ifma" Impl.Fe48.X86_64.P384.addOrSet)

def jointVerifyP384Ifma : Prog isa := Cfg.jointVerifyWith p384vx points384Ifma

end VG.Impl.Ecdsa.Verify.X86_64
