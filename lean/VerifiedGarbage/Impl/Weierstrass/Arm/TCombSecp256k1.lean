module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.Arm
public import VerifiedGarbage.Impl.Secp256k1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # secp256k1's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombSS.lean`, `Cfg.hGenSS`: one XYZZ accumulator, its combs from
the top down, with incomplete additions, the doubling for any `a`, and no tail) of `21` combs of `6` teeth `2`
bits apart and a top comb of `2`, with secp256k1's tables (`Impl/Secp256k1/HComb2Table.lean`), on the bits
of `k mod n`, which no scalar below `n` needs a fix after (`O`'s `Y` alone). -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions with `umaal` if `u`. -/
def secp256k1CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.secp256k1With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 21, tsym := "VG_SECP256K1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u, xyzz := true, rsel := true }

def secp256k1Comb : TCombCfg := secp256k1CombWith false

@[irreducible] def secp256k1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2^256) VG.Spec.Secp256k1.curve.p
    VG.Impl.Secp256k1.hcomb2

def secp256k1CombConsts : List (String × List (BitVec 64)) :=
  [(secp256k1Comb.tsym,secp256k1CombWords)]

/-- The comb's code, from `k` in `K`: `vg_secp256k1_mul_g`'s body. -/
def combGeneratorSecp256k1With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.secp256k1With u).hGenSS (secp256k1CombWith u) 2 VG.Impl.Ecdsa.Arm.K none

/-- Where `vg_secp256k1_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveSecp256k1With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.secp256k1With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_secp256k1_mul_g`, or with `u` `vg_secp256k1_mul_g_umaal`: the comb as a function. -/
def mulGFnSecp256k1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveSecp256k1With u) (combGeneratorSecp256k1With u)

/-- `R = [k]G` by a call of `vg_secp256k1_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorSecp256k1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_secp256k1_mul_g_umaal" else "vg_secp256k1_mul_g") (mulGFnSecp256k1With u)

end VG.Impl.Weierstrass.Arm
