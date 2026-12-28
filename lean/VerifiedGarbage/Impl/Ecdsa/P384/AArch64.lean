module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
public import VerifiedGarbage.Impl.P384.AArch64.Tree

/-! # ECDSA over P-384 on AArch64: six-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Impl.Fe58.AArch64.Area (near)
open VG.Impl.Ecdh.AArch64.P384Window (at_)

/-- Where the base-point code's area is: on the first cache line after the caller's slots. -/
def areaG : Nat := 2240

/-- `[k]G` for `k` from 1 to `n - 1`, in the 468 words at `areaG` (`Impl/P384/AArch64/Tree.lean`). -/
def Cfg.combPlain (c : Cfg) : Prog isa :=
  .seq (.block (copy 6 (at_ areaG 10) (c.sl K) ++ copy 6 (at_ areaG 11) (c.sl MN))) <|
  .seq (near P384.AArch64.Tree.mult 466 areaG) <|
  .block (copy 6 (c.sl RX) (at_ areaG 0) ++ (copy 6 (c.sl RY) (at_ areaG 1) ++ copy 6 (c.sl RZ) (at_ areaG 2)))

/-- The body of `vg_p384_comb`, which signatures and public keys call. -/
def combP384 : Prog isa := p384.combPlain

/-- `[k]G`, by a call of `vg_p384_comb`: `x30` kept in lane 0 of `v27`, which the comb does not write. -/
def gMulP384 : Prog isa := combCall "vg_p384_comb" (.vec .v27) combP384

/-- `vg_ecdsa_p384_sign`. -/
def signP384 : Prog isa := p384.signWith gMulP384

end VG.Impl.Ecdsa.AArch64
