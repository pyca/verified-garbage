module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombZ
public import VerifiedGarbage.Impl.Ecdsa.P384.PPC64LE
public import VerifiedGarbage.Impl.P384.HComb6Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.PPC64LE

/-! # P-384's generator by Hamburg's signed comb on PPC64LE

Hamburg's comb with XYZZ mixed additions and doublings inlined
(`Impl/Weierstrass/PPC64LE/TCombHZ.lean`) of `32` combs of `6` teeth `2` bits apart, in two
rounds, with P-384's tables (`Impl/P384/HComb6Table.lean`, x86-64's), for `[k]G` in the signatures
and public keys (`k` in `K`, copied to `XM`) and the verification (`u` in `XM`), in place of the
ladder. `vg_p384_mul_g` (`Cfg.hGenZGS`) takes `k mod n`, the bits of `B`, the comb and its
fix-ups, from `k` in `XM`. The comb's last addition fails for `k mod n` one of `717` and
`n - 717`, whose `[k]G` it sets after it, for `k` one of `717`, `n + 717` and `n - 717`. -/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

/-- P-384's comb, on the signature's layout: the ladder's `R`, the entry in
its `T`, the sum in its `D`, `-y` in `D`'s `x` before it, and zero at
`ZERO` (the bits of `B` are in the fifth table of bits). -/
def p384Comb : TCombCfg :=
  let c := VG.Impl.Ecdsa.PPC64LE.p384
  { L := c.ladderCfg, F := c.SP, w := 6, J := 32, tsym := "VG_P384_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.PPC64LE.ZERO,
    neg := c.sl VG.Impl.Ecdsa.PPC64LE.DX, qBase := c.sl VG.Impl.Ecdsa.PPC64LE.TX }

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p384CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 6 (2 ^ 384) VG.Spec.P384.curve.p VG.Impl.P384.hcomb6

def p384CombConsts : List (String × List (BitVec 64)) := [(p384Comb.tsym, p384CombWords)]

/-- The scalars below `2^384` whose `[k]G` the comb's last addition cannot
give, and their `[k]G`, affine: `717`, `n + 717` and `n - 717`. -/
def p384CombFix : List (Nat × Nat × Nat) :=
  let g := VG.Impl.P384.hcomb6G717
  [(717, g.1, g.2), (VG.Spec.P384.curve.n + 717, g.1, g.2),
    (VG.Spec.P384.curve.n - 717, g.1, VG.Spec.P384.curve.p - g.2)]

/-- `R = [k]G` by the comb, from `k` in `K`. -/
def mulGeneratorP384 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p384.hGenZGSFrom p384Comb 2 VG.Impl.Ecdsa.PPC64LE.K VG.Impl.Ecdsa.PPC64LE.XM [] p384CombFix

/-- `R = [u]G` by the comb, from `u` in `XM` (the verification's `U`). -/
def mulGeneratorVP384 : Prog VG.PPC64LE.isa :=
  VG.Impl.Ecdsa.PPC64LE.p384.hGenZGS p384Comb 2 VG.Impl.Ecdsa.PPC64LE.XM [] p384CombFix

end VG.Impl.Weierstrass.PPC64LE

namespace VG.Impl.EcKey.PPC64LE

/-- `vg_ec_p384_public_key`, with `[d]G` by the comb. -/
def publicKeyP384Comb : Prog VG.PPC64LE.isa :=
  Cfg.publicKeyWith Impl.Ecdsa.PPC64LE.p384 Weierstrass.PPC64LE.mulGeneratorP384

end VG.Impl.EcKey.PPC64LE

namespace VG.Impl.Ecdsa.PPC64LE

/-- `vg_ecdsa_p384_sign`, with `[k]G` by the comb. -/
def signP384Comb : Prog VG.PPC64LE.isa := p384.signWith Weierstrass.PPC64LE.mulGeneratorP384

end VG.Impl.Ecdsa.PPC64LE
