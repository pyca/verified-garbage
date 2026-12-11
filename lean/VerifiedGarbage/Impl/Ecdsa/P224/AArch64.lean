module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P224.HCombTable
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # ECDSA over P-224 on AArch64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64

/-- P-224 as the code has it, its tables those of Hamburg's signed comb
(`Impl.P224.hcomb`). -/
def p224 : Cfg := ⟨4, Spec.P224.curve, Impl.P224.hcomb, (0, 0), "VG_P224_HCOMB", true,
  some Impl.Weierstrass.Inverse.p224, some Impl.Weierstrass.PointOps.p224⟩

/-- The complete additions' function, `vg_p224_proj_add` (`Cfg.padd`). -/
def paddP224 : Weierstrass.AArch64.AddFn :=
  { name := "vg_p224_proj_add", bAt := p224.sl EM, mul := Weierstrass.AArch64.Mont.regsName p224.n p224.C.p }

/-- The comb: the body of `vg_p224_comb`, which signatures and public keys
call: Hamburg's signed comb of 16 combs of 7 teeth 2 bits apart, 2 rounds
(`GeneralSum.hcombM3`), its entries added by Algorithm 5
(`vg_p224_proj_add_affine`) and its one doubling by Algorithm 4
(`vg_p224_proj_add`). -/
def combP224 : Prog isa := Verify.AArch64.GeneralSum.hcombM3 p224 16 K false paddP224

/-- `[u]G` for the verification, `u` in `XM` (`Verify.AArch64.U`), public: the
signed comb, its entries read directly (`selectPublic`), its additions those
of `combP224`, `b` already where they read it (`Cfg.preparePadd`). -/
def gMulVP224 : Prog isa :=
  Verify.AArch64.GeneralSum.hcombWith p224 16 XM true
    (Verify.AArch64.GeneralSum.hm3Add p224 16 (Verify.AArch64.GeneralSum.affFn paddP224))
    (Verify.AArch64.GeneralSum.hm3Dbl p224 16 paddP224)

/-- The code of `vg_p224_proj_add_affine`, the comb's mixed addition (Algorithm 5,
`GeneralSum.affFn`). -/
def projAddAffP224 : Prog isa :=
  let K := Verify.AArch64.GeneralSum.hcombCfg p224 16
  (Verify.AArch64.GeneralSum.affFn paddP224).codeM K.M K.S K.A K.E K.D

/-- `[k]G`, by a call of `vg_p224_comb`: `x30` kept in lane 1 of `v29`, whose lane 0 its
additions' calls write. -/
def gMulP224 : Prog isa := combCall "vg_p224_comb" (.lane .v29) combP224

/-- `vg_ecdsa_p224_sign`. -/
def signP224 : Prog isa := p224.signWith gMulP224

/-- `vg_p224_proj_add`, which P-224's code calls for its complete additions. -/
def projAddP224 : Prog isa := p224.projAddFn

/-- The shared variable-base window body used by ECDH and signature verification. -/
def windowP224 : Prog isa := VG.Impl.Weierstrass.AArch64.WinCfg.window (p224.winCfg RM SS) p224.padd

/-- Call the window body, saving the outer return address above its vector temporaries. -/
def windowCallP224 : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 1 .x30)])
    (.seq (.call "vg_p224_window" windowP224) (.block [.umov .x .x30 .v29 1]))

end VG.Impl.Ecdsa.AArch64
