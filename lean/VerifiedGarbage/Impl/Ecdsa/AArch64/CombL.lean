module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoop

/-! # ECDSA on AArch64: the fixed-base comb of many rounds

`comb c ar src w nc s r`: Hamburg's signed comb in `s` rounds of `nc` combs of `w` teeth
(`TCombCfg.combL`), its table the curve's `c.tbl`, from the `N = nc w s` bits of `k + c₀`
(`c₀ = (2^N - 1 - n) / 2 + r n`), `k` at slot `src`, which make them the signed teeth of `k + r n`.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombL
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64

/-- The comb's configuration: `s` rounds of `nc` combs of `w` teeth, their bits at the first table
of bits, the accumulator's `ZZZ` in `D.x`. -/
def cfgL (c : Cfg) (w nc s : Nat) : TCombCfg :=
  { GeneralSum.combCfg c with w := w, J := s * nc, kbytes := w * (s * nc) }

/-- `c₀ = (2^N - 1 - n) / 2 + r n` for the `N = nc w s` bits the comb reads. -/
def c0 (c : Cfg) (w nc s r : Nat) : Nat := (2 ^ (nc * w * s) - 1 - c.C.n) / 2 + r * c.C.n

/-- The field programs by calls of the field's shared product, if its modulus has one. -/
def arShared (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa := fprogB M ops true

/-- `[k]G`, `k` at slot `src`: `k + c₀` (`n + 1` words) into `T0`'s and `T1`'s slots, its bits to
the first table of bits, then the comb, its field programs `ar`'s. -/
def comb (c : Cfg) (ar : VG.Impl.Mont.Mod → List FOp → Prog isa) (src w nc s r : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl src) (c.sl T0) (c0 c w nc s r))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  (cfgL c w nc s).combL ar s

end VG.Impl.Ecdsa.AArch64.CombL
