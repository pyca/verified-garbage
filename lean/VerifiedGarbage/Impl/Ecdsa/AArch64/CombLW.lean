module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopW

/-! # ECDSA on AArch64: the fixed-base comb of a few rounds, its additions woven with the selections

`comb c src w nc s r madd ar`: `CombL.combWith`'s comb by `TCombCfg.combLW`, every mixed addition `madd` (the
woven addition, inline or called), the doubling and the conversion `ar`'s.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.AArch64.CombLW
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def comb (c : Cfg) (src w nc s r : Nat) (madd : Prog isa) (ar : VG.Impl.Mont.Mod → List FOp → Prog isa) : Prog isa :=
  CombL.combWith c src w nc s r ((CombL.cfgL c w nc s).combLW ar madd s)

end VG.Impl.Ecdsa.AArch64.CombLW
