module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.P224.PPC64LE
public import VerifiedGarbage.Impl.P224.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-224's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb of one accumulator (`Impl/Weierstrass/PPC64LE/TCombS.lean`, `Cfg.hGenSF`, called as
`vg_p224_mul_g`): two rounds of `18` combs of `6` teeth and a top comb of `4`, with P-224's tables
(`Impl/P224/HComb2Table.lean`, shared with the other targets), then `[k]G` for the two scalars its
last addition cannot give (`k mod n` one of `1235` and `n - 1235`, `Cfg.hfixP`), for `[k]G` in the
signatures and public keys (`k` in `K`) and the verification (`u` in `XM`), in place of the ladder.
The generator takes `k mod n` first (`Cfg.hRed`). -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-224's comb, on the signature's layout: its ladder's `R`, `a` and `3b`,
zero at `ZERO` and `-y` in `ACC` (the bits of `B` are in the ladder's slots
from `DX`). -/
def p224Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p224
  { L := c.ladderCfg, F := c.SP, w := 6, J := 18, tsym := "VG_P224_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.ACC }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p224CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2 ^ 256) VG.Spec.P224.curve.p VG.Impl.P224.hcomb2

def p224CombConsts : List (String × List (BitVec 64)) := [(p224Comb.tsym, p224CombWords)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP224 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p224.hGenSF p224Comb 4 VG.Impl.Ecdsa.PPC64LE.K 1235
    VG.Impl.P224.hcomb2G1235.1 VG.Impl.P224.hcomb2G1235.2

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP224 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p224.hGenSF p224Comb 4 VG.Impl.Ecdsa.PPC64LE.XM 1235
    VG.Impl.P224.hcomb2G1235.1 VG.Impl.P224.hcomb2G1235.2

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p224_public_key`, with `[d]G` by the comb. -/
def publicKeyP224Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p224 Weierstrass.PPC64LE.mulGeneratorP224

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p224_sign`, with `[k]G` by the comb. -/
def signP224Comb : Prog VG.PPC64LE.isa := p224.signWith Weierstrass.PPC64LE.mulGeneratorP224

end VG.Impl.Ecdsa.PPC64LE
