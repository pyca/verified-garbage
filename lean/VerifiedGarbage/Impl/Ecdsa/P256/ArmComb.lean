module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.P256.Arm
public import VerifiedGarbage.Impl.P256.HComb54Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # P-256's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombH.lean`, `Cfg.hGenSD`: one XYZZ accumulator, its combs from
the top down, with incomplete additions and no tail) of `13` combs of `5` teeth `4` bits apart, with P-256's
tables (`Impl/P256/HComb54Table.lean`), on the bits of `k mod n`, then the results of the scalars below
`2^256` its last addition cannot give (`k mod n` one of `69359`, `n - 69359`), and signing, public-key
derivation and verification with it in place of the ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_p256_point_add_umaal` if `u`. -/
def p256CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.p256With u
  { L := c.ladderCfg, F := c.SP, w := 5, J := 13, tsym := "VG_P256_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u, xyzz := true, rsel := true }

def p256Comb : TCombCfg := p256CombWith false

@[irreducible] def p256CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2^256) VG.Spec.P256.curve.p VG.Impl.P256.hcomb54

def p256CombConsts : List (String × List (BitVec 64)) :=
  [(p256Comb.tsym,p256CombWords)]

/-- The comb's code, from `k` in `K`: `vg_p256_mul_g`'s body. -/
def combGeneratorP256With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.p256With u).hGenSD (p256CombWith u) 4 VG.Impl.Ecdsa.Arm.K
    (some (69359, VG.Impl.P256.hcomb54G69359.1, VG.Impl.P256.hcomb54G69359.2))

/-- Where `vg_p256_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveP256With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.p256With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_p256_mul_g`, or with `u` `vg_p256_mul_g_umaal`: the comb as a function. -/
def mulGFnP256With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveP256With u) (combGeneratorP256With u)

/-- `R = [k]G` by a call of `vg_p256_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorP256With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_p256_mul_g_umaal" else "vg_p256_mul_g") (mulGFnP256With u)

def mulGeneratorP256 : Prog VG.Arm.isa := mulGeneratorP256With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signP256CombWith (u : Bool) : Prog VG.Arm.isa :=
  (p256With u).signWith (Weierstrass.Arm.mulGeneratorP256With u)

def signP256Comb : Prog VG.Arm.isa := signP256CombWith false

def signP256CombU : Prog VG.Arm.isa := signP256CombWith true

def publicKeyP256CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (p256With u) (Weierstrass.Arm.mulGeneratorP256With u)

def publicKeyP256Comb : Prog VG.Arm.isa := publicKeyP256CombWith false

def publicKeyP256CombU : Prog VG.Arm.isa := publicKeyP256CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_p256_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorP256With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorP256With u

def verifyP256CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (p256With u) (verifyGeneratorP256With u)

def verifyP256Comb : Prog VG.Arm.isa := verifyP256CombWith false

def verifyP256CombU : Prog VG.Arm.isa := verifyP256CombWith true

end VG.Impl.Ecdsa.Arm
