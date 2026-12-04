module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.AArch64.WindowJ

/-! # ECDSA over P-521 on AArch64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-521 as the code has it. Its comb is `comb521`'s, over `n`'s
bits, not `combCfg`'s over its nine words. -/
def p521 : Cfg := ⟨9, Spec.P521.curve, Impl.P521.p521Comb75, Impl.P521.p521Comb75Start, "VG_P521_COMB", true,
  some Impl.Weierstrass.Inverse.p521, none⟩

/-- The comb's configuration: 75 windows of 7 bits, which cover the 521 bits of `n`. -/
def comb521 : TCombCfg := { p521.combCfg with kbytes := 525, J := 75 }

/-- The bits that the last window reads past `n`'s 521, cleared, so that the
comb computes `[k mod 2⁵²¹]G`. -/
def clearTop521 : List Instr :=
  zero7 :: (List.range 4).map fun i => .strb .x7 .x0 (comb521.bits + 521 + i)

/-- The comb's field operations: products, sums and differences by the functions
ECDH's window calls (`WinCfg.linProg`). -/
def combArith521 (M : Mod) (ops : List FOp) : Prog isa :=
  WinCfg.linProg (some ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩) M ops

/-- The comb, by Jacobian mixed additions: the body of `vg_p521_comb`, which signatures and
public keys call. -/
def combP521 : Prog isa :=
  .seq (.block clearTop521) (comb521.combJS combArith521 (.call "vg_p521_comb_select" (.block comb521.select)))

/-- `[k]G`, by a call of `vg_p521_comb`: `x30` kept in lane 0 of `v27`, which the comb does not write. -/
def gMulP521 : Prog isa := combCall "vg_p521_comb" (.vec .v27) combP521

/-- `vg_ecdsa_p521_sign`. -/
def signP521 : Prog isa := p521.signWith gMulP521

end VG.Impl.Ecdsa.AArch64
