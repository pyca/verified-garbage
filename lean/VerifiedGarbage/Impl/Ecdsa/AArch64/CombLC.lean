module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopC

/-! # ECDSA on AArch64: the fixed-base comb of many rounds, its products woven with the selections

`comb c w nc s r`: `CombL.comb`'s comb by `TCombCfg.combLC`.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombLC
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64

/-- `[k]G`, by `TCombCfg.combLC`. -/
def comb (c : Cfg) (w nc s r : Nat) : Prog isa := CombL.combWith c K w nc s r ((CombL.cfgL c w nc s).combLC s)

end VG.Impl.Ecdsa.AArch64.CombLC
