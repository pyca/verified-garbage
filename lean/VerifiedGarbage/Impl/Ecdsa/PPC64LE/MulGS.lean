module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator and a narrower top comb, on PPC64LE

`[k]G` by `TCombCfg.combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): `k mod n`
first (`k < 2n`), so that `B = k mod n + c₀` has the comb's `N = 2 (w J + w')`
bits, the bit length of `n`; then the comb, called as `vg_<curve>_mul_g`.
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `R = [k]G` by `combS` of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` at `src`, the comb called (`gCall`). -/
def hGenSG (K : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) (c.gCall (K.combS (c.sl DX) w' c.hForm (c.mont c.C.b)))

/-- `hGenSG` by `combSL`, the rounds one loop over `r30`, which the call
keeps (`gCallR`). -/
def hGenSGL (K : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) (c.gCallR (K.combSL (c.sl DX) w' c.hForm (c.mont c.C.b)))

end Cfg

end VG.Impl.Ecdsa.PPC64LE
