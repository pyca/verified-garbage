module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombT

/-!
# `vg_<curve>_mul_g` by the comb of any number of rounds with a top comb, on PPC64LE

`[k]G` by `TCombCfg.combTL` (`Impl/Weierstrass/PPC64LE/TCombT.lean`), called as
`vg_<curve>_mul_g` from `k` in `DX`, where each caller copies it
(`Cfg.hGenTLFrom`): in the call, `k mod n` (`k < 2n`), then
`B = k mod n + c₀`, which has the comb's `N = st (w J + w')` bits, with the `c₀`
of `Cfg.hC0R`, whose `r` makes every addition safe, then the comb.
`Cfg.hGenTW` is the same with `TCombCfg.combTI` (the formulas inlined).
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- The bits of `B = k mod n + c₀` to `DX`, from `k < 2n` in `DX` (`hRedT`, into `PT`). -/
def hPrepT (c0 : Nat) : Prog isa := .seq (.block c.hRedT) (c.hPrepC c0 false PT)

/-- `R = [k]G` by `combTL` of `st` rounds of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` in `DX`, the bits of `B` and the comb called (`gCallR`: it keeps `r30`). -/
def hGenTL (K : TCombCfg) (w' st r : Nat) : Prog isa :=
  c.gCallR (.seq (c.hPrepT (c.hC0R (K.J * K.w * st + w' * st) r)) (K.combTL (c.sl DX) w' st c.hForm (c.mont c.C.b)))

/-- `hGenTL` from `k < 2n` at `src`: `k` to `DX`, then the call. -/
def hGenTLFrom (K : TCombCfg) (w' st r src : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl DX) (c.sl src))) (c.hGenTL K w' st r)

/-- `R = [k]G` by `combTI` (the accumulator in `accW`, its `ZZZ` in `R`'s `z`), from `k < 2n` in
`DX`, the bits of `B` and the comb called (`gCallR`). -/
def hGenTW (K : TCombCfg) (w' st r : Nat) : Prog isa :=
  c.gCallR (.seq (c.hPrepWR (c.hC0R (K.J * K.w * st + w' * st) r)) (K.combTI c.hbW w' st c.accW K.L.R.z))

/-- `hGenTW` from `k < 2n` at `src`: `k` to `DX`, then the call. -/
def hGenTWFrom (K : TCombCfg) (w' st r src : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl DX) (c.sl src))) (c.hGenTW K w' st r)

end Cfg

end VG.Impl.Ecdsa.PPC64LE
