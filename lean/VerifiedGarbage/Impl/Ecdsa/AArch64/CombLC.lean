module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopC

/-! # ECDSA on AArch64: the fixed-base comb of many rounds, its products woven with the selections

`comb c name w nc s r`: `CombL.combWith`'s comb by `TCombCfg.combLC`, its additions the function `name`.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombLC
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64

/-- `[k]G`, by `TCombCfg.combLC`. -/
def comb (c : Cfg) (name : String) (w nc s r : Nat) : Prog isa :=
  CombL.combWith c K w nc s r ((CombL.cfgL c w nc s).combLC name s)

end VG.Impl.Ecdsa.AArch64.CombLC
