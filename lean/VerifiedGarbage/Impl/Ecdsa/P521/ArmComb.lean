module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSSW
public import VerifiedGarbage.Impl.Ecdsa.P521.Arm
public import VerifiedGarbage.Impl.P521.HComb63Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # P-521's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb with one XYZZ accumulator and the formulas inlined
(`Impl/Weierstrass/Arm/TCombSSI.lean`'s `combUI`, `Cfg.hGenUW`; P-521's nine-word coordinates do not fit the
point functions') of `29` combs of `6` teeth `3` bits apart, in `3` rounds, with P-521's tables
(`Impl/P521/HComb63Table.lean`), on the bits of `k mod n`, which two multiplications modulo `n` give for any
`k`, and signing, public-key derivation and verification with it in place of the ladder for `[k]G`, from `k`
(or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout: the ladder's `R`, `a` and `3b`, the
entry in its `T`, the sum in its `D`, `-y` in `D`'s `x` before it, and zero
at `ZERO` (the bits of `B` are in the windows' table); its field
multiplications by `vg_p521_mul_mod_p_umaal` if `u`. -/
def p521CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.p521With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 29, tsym := "VG_P521_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.DX, u := u, qBase := c.sl VG.Impl.Ecdsa.Arm.TX, xyzz := true, rsel := true }

def p521Comb : TCombCfg := p521CombWith false

/-- The table's words, in Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 9 (2^576) VG.Spec.P521.curve.p VG.Impl.P521.hcomb63

def p521CombConsts : List (String × List (BitVec 64)) :=
  [(p521Comb.tsym,p521CombWords)]

/-- The comb's code, from `k` in `K`: `vg_p521_mul_g`'s body. -/
def combGeneratorP521With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.p521With u).hGenUW (p521CombWith u) 3 VG.Impl.Ecdsa.Arm.K

/-- Where `vg_p521_mul_g` keeps the callee-saved registers: past `PT`'s first word, which the comb leaves alone (its accumulator is in the slots past the numbered ones). -/
def mulGSaveP521With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.p521With u).sl VG.Impl.Ecdsa.Arm.PT + 8

/-- `vg_p521_mul_g`, or with `u` `vg_p521_mul_g_umaal`: the comb as a function. -/
def mulGFnP521With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveP521With u) (combGeneratorP521With u)

/-- `R = [k]G` by a call of `vg_p521_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorP521With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_p521_mul_g_umaal" else "vg_p521_mul_g") (mulGFnP521With u)

def mulGeneratorP521 : Prog VG.Arm.isa := mulGeneratorP521With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

/-- `vg_ecdsa_p521_sign`, or with `u` `vg_ecdsa_p521_sign_umaal`, with `[k]G` by the comb. -/
def signP521CombWith (u : Bool) : Prog VG.Arm.isa :=
  (p521With u).signWith (Weierstrass.Arm.mulGeneratorP521With u)

def signP521Comb : Prog VG.Arm.isa := signP521CombWith false

def signP521CombU : Prog VG.Arm.isa := signP521CombWith true

/-- `vg_ec_p521_public_key`, or with `u` its `_umaal` variant, with `[d]G` by the comb. -/
def publicKeyP521CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (p521With u) (Weierstrass.Arm.mulGeneratorP521With u)

def publicKeyP521Comb : Prog VG.Arm.isa := publicKeyP521CombWith false

def publicKeyP521CombU : Prog VG.Arm.isa := publicKeyP521CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_p521_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorP521With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorP521With u

/-- `vg_ecdsa_p521_verify`, or with `u` its `_umaal` variant, with `[u₁]G` by the comb. -/
def verifyP521CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (p521With u) (verifyGeneratorP521With u)

def verifyP521Comb : Prog VG.Arm.isa := verifyP521CombWith false

def verifyP521CombU : Prog VG.Arm.isa := verifyP521CombWith true

end VG.Impl.Ecdsa.Arm
