module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHW

/-! # ECDSA on AArch64: the fixed-base comb with XYZZ additions woven with the selections

`comb c src w nf t madd ar`: Hamburg's signed comb in two rounds of `nf` full combs of `w` teeth
and a top comb of `t` (`combHW`, one group), every mixed addition `madd` (the woven addition,
inline or called), the doubling and the conversion `ar`'s, its one table the curve's `c.tbl`,
from the bits of `k + c₀` for the scalar `k` at the slot `src`
(`c₀ = (2^N - 1 - n) / 2`, `N = 2 (w nf + t)`), which make them the signed teeth of `k`.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombW
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64

/-- The comb's configuration: `nf` full combs of `w` teeth 2 bits apart (`J = 2 nf`, `2 w nf` bits
at the first table of bits), the accumulator's `ZZZ` in `D.x`. -/
def cfg (c : Cfg) (w nf : Nat) : TCombCfg :=
  { GeneralSum.combCfg c with w := w, J := 2 * nf, kbytes := 2 * w * nf }

/-- `c₀ = (2^N - 1 - n) / 2` for the `N = 2 (w nf + t)` bits the comb reads. -/
def c0 (c : Cfg) (w nf t : Nat) : Nat := (2 ^ (2 * (nf * w + t)) - 1 - c.C.n) / 2

/-- `[k]G` for `k` at `src`: `k + c₀` (`n + 1` words) into `T0`'s and `T1`'s slots, its bits to
the first table of bits, then the comb. -/
def comb (c : Cfg) (src w nf t : Nat) (madd : Prog isa) (ar : VG.Impl.Mont.Mod → List FOp → Prog isa) :
    Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl src) (c.sl T0) (c0 c w nf t))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  combHW [⟨cfg c w nf, 0⟩] ⟨(cfg c w nf).topCfg 2 t, (cfg c w nf).topRow 2 t⟩ 2 madd ar

end VG.Impl.Ecdsa.AArch64.CombW
