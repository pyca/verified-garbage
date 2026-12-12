module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSS

/-! # `[k]G` by the signed comb with a narrower top comb, on 32-bit ARM

`Cfg.hGenSS`: `Cfg.hGenS` (`HComb.lean`) with the comb of `J` combs of `w`
teeth and a top comb of `w'` per round (`TCombCfg.combSS`), over the
`N = 2 (w J + w')` bits of `k mod n + c₀`, then the results the comb cannot
give (`hfixS`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm

namespace Cfg

variable (c : Cfg)

/-- `R = [k]G` by the comb `K` with a top comb of `w'` teeth, for `k < 2 n` at
`src`, then the results it cannot give, for `[k₁]G = (x, y)`. -/
def hGenSS (K : TCombCfg) (w' src k1 x y : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) <|
  .seq (K.combSS (c.sl DX) w' c.hForm (c.mont c.C.b)) (.block (c.hfixS src k1 x y))

end Cfg

end VG.Impl.Ecdsa.Arm
