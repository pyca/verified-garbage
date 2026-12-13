module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.Arm
public import VerifiedGarbage.Impl.BrainpoolP384r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # brainpoolP384r1's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombSS.lean`, `Cfg.hGenSS`: one XYZZ accumulator, its combs from
the top down, with incomplete additions, the doubling for any `a`, and no tail) of `31` combs of `6` teeth `2`
bits apart and a top comb of `6`, with the curve's tables (`Impl/BrainpoolP384r1/HComb2Table.lean`), on the bits of
`k mod n`, which no scalar below `n` needs a fix after (`O`'s `Y` alone), and signing, public-key derivation
and verification with it in place of the ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_brainpoolp384r1_point_add_umaal` if `u`. -/
def brainpoolp384r1CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.brainpoolp384r1With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 31, tsym := "VG_BRAINPOOLP384R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u, xyzz := true, rsel := true }

def brainpoolp384r1Comb : TCombCfg := brainpoolp384r1CombWith false

@[irreducible] def brainpoolp384r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 6 (2^384) VG.Spec.BrainpoolP384r1.curve.p VG.Impl.BrainpoolP384r1.hcomb2

def brainpoolp384r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolp384r1Comb.tsym,brainpoolp384r1CombWords)]

/-- The comb's code, from `k` in `K`: `vg_brainpoolp384r1_mul_g`'s body. -/
def combGeneratorBrainpoolP384r1With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.brainpoolp384r1With u).hGenSS (brainpoolp384r1CombWith u) 6 VG.Impl.Ecdsa.Arm.K none

/-- Where `vg_brainpoolp384r1_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveBrainpoolP384r1With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.brainpoolp384r1With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_brainpoolp384r1_mul_g`, or with `u` `vg_brainpoolp384r1_mul_g_umaal`: the comb as a function. -/
def mulGFnBrainpoolP384r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveBrainpoolP384r1With u) (combGeneratorBrainpoolP384r1With u)

/-- `R = [k]G` by a call of `vg_brainpoolp384r1_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorBrainpoolP384r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_brainpoolp384r1_mul_g_umaal" else "vg_brainpoolp384r1_mul_g") (mulGFnBrainpoolP384r1With u)

def mulGeneratorBrainpoolP384r1 : Prog VG.Arm.isa := mulGeneratorBrainpoolP384r1With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signBrainpoolP384r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  (brainpoolp384r1With u).signWith (Weierstrass.Arm.mulGeneratorBrainpoolP384r1With u)

def signBrainpoolP384r1Comb : Prog VG.Arm.isa := signBrainpoolP384r1CombWith false

def signBrainpoolP384r1CombU : Prog VG.Arm.isa := signBrainpoolP384r1CombWith true

def publicKeyBrainpoolP384r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (brainpoolp384r1With u) (Weierstrass.Arm.mulGeneratorBrainpoolP384r1With u)

def publicKeyBrainpoolP384r1Comb : Prog VG.Arm.isa := publicKeyBrainpoolP384r1CombWith false

def publicKeyBrainpoolP384r1CombU : Prog VG.Arm.isa := publicKeyBrainpoolP384r1CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_brainpoolp384r1_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorBrainpoolP384r1With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorBrainpoolP384r1With u

def verifyBrainpoolP384r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (brainpoolp384r1With u) (verifyGeneratorBrainpoolP384r1With u)

def verifyBrainpoolP384r1Comb : Prog VG.Arm.isa := verifyBrainpoolP384r1CombWith false

def verifyBrainpoolP384r1CombU : Prog VG.Arm.isa := verifyBrainpoolP384r1CombWith true

end VG.Impl.Ecdsa.Arm
