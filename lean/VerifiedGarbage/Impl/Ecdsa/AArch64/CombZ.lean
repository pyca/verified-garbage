module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ

/-! # ECDSA on AArch64: the fixed-base comb with XYZZ additions and a narrower top comb

`comb c nf t`: Hamburg's signed comb in two rounds of `nf` full combs of 6 teeth and a top
comb of `t` (`TCombCfg.combHJT`), its one table the curve's `c.tbl` (the full combs' rows,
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

/-- `[k]G`: `k + c₀` (`n + 1` words) into `T0`'s and `T1`'s slots, its bits to the first table of
bits, then the comb. -/
def comb (c : Cfg) (nf t : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl T0) (c0 c nf t))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  TCombCfg.combHJT (cfgZ c nf) 2 t

end VG.Impl.Ecdsa.AArch64.CombZ
