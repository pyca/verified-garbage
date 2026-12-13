module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.Arm
public import VerifiedGarbage.Impl.BrainpoolP256r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # brainpoolP256r1's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombSS.lean`, `Cfg.hGenSS`: one XYZZ accumulator, its combs from
the top down, with incomplete additions, the doubling for any `a`, and no tail) of `21` combs of `6` teeth `2`
bits apart and a top comb of `2`, with the curve's tables (`Impl/BrainpoolP256r1/HComb2Table.lean`), on the bits of
`k mod n`, which no scalar below `n` needs a fix after (`O`'s `Y` alone), and signing, public-key derivation
and verification with it in place of the ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_brainpoolp256r1_point_add_umaal` if `u`. -/
def brainpoolp256r1CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.brainpoolp256r1With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 21, tsym := "VG_BRAINPOOLP256R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u, xyzz := true, rsel := true }

def brainpoolp256r1Comb : TCombCfg := brainpoolp256r1CombWith false

@[irreducible] def brainpoolp256r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2^256) VG.Spec.BrainpoolP256r1.curve.p VG.Impl.BrainpoolP256r1.hcomb2

def brainpoolp256r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolp256r1Comb.tsym,brainpoolp256r1CombWords)]

/-- The comb's code, from `k` in `K`: `vg_brainpoolp256r1_mul_g`'s body. -/
def combGeneratorBrainpoolP256r1With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.brainpoolp256r1With u).hGenSS (brainpoolp256r1CombWith u) 2 VG.Impl.Ecdsa.Arm.K none

/-- Where `vg_brainpoolp256r1_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveBrainpoolP256r1With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.brainpoolp256r1With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_brainpoolp256r1_mul_g`, or with `u` `vg_brainpoolp256r1_mul_g_umaal`: the comb as a function. -/
def mulGFnBrainpoolP256r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveBrainpoolP256r1With u) (combGeneratorBrainpoolP256r1With u)

/-- `R = [k]G` by a call of `vg_brainpoolp256r1_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorBrainpoolP256r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_brainpoolp256r1_mul_g_umaal" else "vg_brainpoolp256r1_mul_g") (mulGFnBrainpoolP256r1With u)

def mulGeneratorBrainpoolP256r1 : Prog VG.Arm.isa := mulGeneratorBrainpoolP256r1With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signBrainpoolP256r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  (brainpoolp256r1With u).signWith (Weierstrass.Arm.mulGeneratorBrainpoolP256r1With u)

def signBrainpoolP256r1Comb : Prog VG.Arm.isa := signBrainpoolP256r1CombWith false

def signBrainpoolP256r1CombU : Prog VG.Arm.isa := signBrainpoolP256r1CombWith true

def publicKeyBrainpoolP256r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (brainpoolp256r1With u) (Weierstrass.Arm.mulGeneratorBrainpoolP256r1With u)

def publicKeyBrainpoolP256r1Comb : Prog VG.Arm.isa := publicKeyBrainpoolP256r1CombWith false

def publicKeyBrainpoolP256r1CombU : Prog VG.Arm.isa := publicKeyBrainpoolP256r1CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_brainpoolp256r1_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorBrainpoolP256r1With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorBrainpoolP256r1With u

def verifyBrainpoolP256r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (brainpoolp256r1With u) (verifyGeneratorBrainpoolP256r1With u)

def verifyBrainpoolP256r1Comb : Prog VG.Arm.isa := verifyBrainpoolP256r1CombWith false

def verifyBrainpoolP256r1CombU : Prog VG.Arm.isa := verifyBrainpoolP256r1CombWith true

end VG.Impl.Ecdsa.Arm
