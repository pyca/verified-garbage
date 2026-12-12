module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC

/-!
# `[k]G` by Hamburg's signed comb with the top combs undoubled, on PPC64LE

`Cfg.hGenA` and `Cfg.hGenWA` (`Impl/Ecdsa/PPC64LE/HComb.lean`,
`Impl/Ecdsa/PPC64LE/HCombW.lean`) with the comb whose tops' accumulator is
not doubled (`TCombCfg.combC`, `combCI`, `Impl/Weierstrass/PPC64LE/TCombHC.lean`),
which reads the top comb's scaled rows after the combs' in its table.
-/

-- separate module: only the generators of the curves whose comb reads the scaled rows use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `R = [k]G` by the comb `K` of `s` rounds with the top combs undoubled
(`combC`), from `k` (or, `red`, `k mod n`) at `src`. -/
def hGenC (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (K.combC (c.sl DX) s c.hForm (c.mont c.C.b))

/-- `R = [k]G` by the comb `K` of `s` rounds with the formulas inlined and
the top combs undoubled (`combCI`), with its accumulator at `accW`, from `k`
at `src`. -/
def hGenWC (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (K.combCI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b) c.accW)

end Cfg

end VG.Impl.Ecdsa.PPC64LE
