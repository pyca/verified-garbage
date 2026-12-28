module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mul

/-! # brainpoolP224r1 on AArch64, using complete general addition -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- Four-word arithmetic without a precomputed comb table; the 28-byte
encodings are read into and written from four words (`loadBytes`,
`storeBytes`). -/
def brainpoolp224r1 : Cfg := ⟨4, Spec.BrainpoolP224r1.curve, [], (0, 0), "", true,
  some Impl.Weierstrass.Inverse.brainpoolp224r1, none, none, .whole⟩

namespace BrainpoolP224r1

/-- `R = [k]G`, for the `k` in `K`'s slot, by a call of `vg_brainpoolp224r1_mul`. -/
def gMul : Prog isa := Verify.AArch64.GeneralMul.mulAt brainpoolp224r1 "vg_brainpoolp224r1_mul" GX GY

end BrainpoolP224r1

end VG.Impl.Ecdsa.AArch64
