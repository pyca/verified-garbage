module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ

/-! # ECDSA on AArch64: the fixed-base comb with XYZZ additions and a narrower top comb

The configuration of Hamburg's signed comb in two rounds of `nf` full combs of 6 teeth and a top
comb of `t`, its one table the curve's `c.tbl` (the full combs' rows,
then the top comb's), from the bits of `k + c₀` (`c₀ = (2^N - 1 - n) / 2`, `N = 2 (6 nf + t)`),
which make them the signed teeth of `k`.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombZ
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64

/-- The comb's configuration: `nf` full combs of 6 teeth 2 bits apart (`J = 2 nf`, `12 nf` bits
at the first table of bits), the accumulator's `ZZZ` in `D.x`. -/
def cfgZ (c : Cfg) (nf : Nat) : TCombCfg := { GeneralSum.combCfg c with w := 6, J := 2 * nf, kbytes := 12 * nf }

/-- `c₀ = (2^N - 1 - n) / 2` for the `N = 2 (6 nf + t)` bits the comb reads. -/
def c0 (c : Cfg) (nf t : Nat) : Nat := (2 ^ (2 * (nf * 6 + t)) - 1 - c.C.n) / 2

end VG.Impl.Ecdsa.AArch64.CombZ
