module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mul
public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralWin

/-! # secp256k1 on AArch64, using complete general addition

`[k]P` (`vg_secp256k1_mul`) by signed 4-bit windows whose additions and
doublings are all calls of verification's complete addition (Algorithm 7,
`vg_secp256k1_verify_add`): `GeneralWin.mulAt`. -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- Four-word arithmetic without a precomputed comb table. -/
def secp256k1 : Cfg := ⟨4, Spec.Secp256k1.curve, [], (0, 0), "", true,
  some Impl.Weierstrass.Inverse.secp256k1, none, none, .whole⟩

namespace Secp256k1

/-- `R = [k]G`, for the `k` in `K`'s slot, by a call of `vg_secp256k1_mul`. -/
def gMul : Prog isa := VG.Impl.Ecdsa.Verify.AArch64.GeneralWin.mulAt secp256k1 "vg_secp256k1_mul" GX GY

end Secp256k1

/-- `vg_ecdsa_secp256k1_sign`. -/
def signSecp256k1 : Prog isa := secp256k1.signWith Secp256k1.gMul

end VG.Impl.Ecdsa.AArch64
