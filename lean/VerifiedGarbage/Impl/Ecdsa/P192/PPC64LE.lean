module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.WindowP

/-! # ECDSA over P-192 on PPC64LE: three-word field elements and scalars

`[k]G` by the windows over the point functions (`WindowP.Cfg.mulAt`), the
function `vg_p192_windows` the public key and ECDH call too. -/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE

/-- P-192 as the code has it. -/
def p192 : Cfg := ⟨3, Spec.P192.curve, Impl.Weierstrass.Mont.p192p, Impl.Weierstrass.Mont.p192n, none, "VG_P192_FRAME_CONSTS"⟩

/-- `R = [k]G`, by `vg_p192_windows`. -/
def genP192 : Prog isa := WindowP.Cfg.mulAt p192 GX GY

/-- `vg_ecdsa_p192_sign`. -/
def signP192 : Prog isa := p192.signWith genP192

end VG.Impl.Ecdsa.PPC64LE
