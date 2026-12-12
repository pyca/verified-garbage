module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P224.HComb54Table
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombFix
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # ECDSA over P-224 on AArch64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-224 as the code has it, its table that of Hamburg's signed comb in two widths
(`Impl.P224.hcomb54`). -/
def p224 : Cfg := ⟨4, Spec.P224.curve, Impl.P224.hcomb54, (0, 0), "VG_P224_HCOMB", true,
  some Impl.Weierstrass.Inverse.p224, some Impl.Weierstrass.PointOps.p224⟩

/-- The complete additions' function, `vg_p224_proj_add` (`Cfg.padd`). -/
def paddP224 : Weierstrass.AArch64.AddFn :=
  { name := "vg_p224_proj_add", bAt := p224.sl EM, mul := Weierstrass.AArch64.Mont.regsName p224.n p224.C.p }

/-- The comb's 12 full combs of 5 teeth 2 bits apart (`J = 24`, the 120 bits from the first table of
bits' first), the accumulator's `ZZZ` in `D.x`: the table's rows `0`–`11`. -/
def cfg5P224 : TCombCfg :=
  { Verify.AArch64.GeneralSum.combCfg p224 with w := 5, J := 24, kbytes := 120 }

/-- Its 12 full combs of 4 teeth (the 96 bits after the first 120): rows `24`–`35` in rows of
their 8 entries. -/
def cfg4P224 : TCombCfg := { cfg5P224 with w := 4, J := 24, kbytes := 96, bits := cfg5P224.bits + 120 }

/-- The comb's groups, from the highest bits (added first in each round): the 4-tooth combs, then
the 5-tooth combs, which start at bit 0. -/
def groupsP224 : List TCombGroup := [⟨cfg4P224, 24⟩, ⟨cfg5P224, 0⟩]

/-- The top comb of 4 teeth (the last 8 bits): row `36` in rows of its 8 entries. -/
def topP224 : TCombGroup := ⟨cfg4P224.topCfg 2 4, 36⟩

/-- The woven mixed addition, a call of `vg_p224_comb_madd`: the forwarded `maddZIP`, woven with
the 5-tooth combs' selection pass (16 entries, which a 4-tooth comb's row and the rows after it
fill), `x30` kept in lane 0 of `v29`. -/
def maddP224 : Prog isa :=
  cfg5P224.maddCallW "vg_p224_comb_madd"
    (Forward.optimize (fprog cfg5P224.M (maddZIP cfg5P224.S cfg5P224.A cfg5P224.E cfg5P224.zzz)))

/-- The doubling's and the conversion's field programs: products by calls of
`vg_p224_mul4_mod_p`, `x30` kept in lane 0 of `v29`. -/
def arP224 (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa := fprogL paddP224.mul M ops .v29 0

/-- `c₀ = (2^224 - 1 - n) / 2`, which makes the bits of `k + c₀` the signed teeth of `k`. -/
def c0P224 : Nat := (2 ^ 224 - 1 - p224.C.n) / 2

/-- The comb: the body of `vg_p224_comb`, which signatures, public keys and verifications call,
for `k` at `XM`: `k + c₀` and its bits, Hamburg's signed comb in two rounds (`combHW`) of
12 combs of 4 teeth, 12 of 5 and a top comb of 4, each mixed addition woven with the next
entry's selection, then `[211]G` or `[n - 211]G` where the comb's last addition cannot give it
(`Cfg.fix`). -/
def combP224 : Prog isa :=
  .seq (.block (WinCfg.addConst p224.n (p224.sl XM) (p224.sl T0) c0P224)) <|
  .seq (bits (p224.sl T0) (bitsAt p224.n 0) (8 * (p224.n + 1))) <|
  .seq (combHW groupsP224 topP224 2 maddP224 arP224) <|
  .block (p224.fix XM 211 Impl.P224.hcomb54G211.1 Impl.P224.hcomb54G211.2)

/-- `[u]G` for the verification, `u` in `XM` (`Verify.AArch64.U`): a call of `vg_p224_comb`, `x30`
kept in lane 1 of `v29`, whose lane 0 its calls write. -/
def gMulVP224 : Prog isa := combCall "vg_p224_comb" (.lane .v29) combP224

/-- `[k]G`: `k` copied to `XM`, then a call of `vg_p224_comb`. -/
def gMulP224 : Prog isa := .seq (.block (copy p224.n (p224.sl XM) (p224.sl K))) gMulVP224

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
