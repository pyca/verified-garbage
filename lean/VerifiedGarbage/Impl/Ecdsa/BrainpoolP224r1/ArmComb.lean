module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TComb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.Arm
public import VerifiedGarbage.Impl.BrainpoolP224r1.CombTable7
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # brainpoolP224r1's generator by the shared signed seven-bit comb on 32-bit ARM

The comb of `TComb.lean` with the first 32 of brainpoolP224r1's tables (`Impl/BrainpoolP224r1/CombTable7.lean`, which has 37), and signing, public-key derivation and verification with it
in place of the ladder for `[k]G`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, its point additions by `vg_brainpoolp224r1_point_add_umaal` if `u`. -/
def brainpoolp224r1CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.brainpoolp224r1With u
  let start := VG.Impl.BrainpoolP224r1.comb7Start32
  { L := c.ladderCfg, F := c.SP, w := 7, J := 32, tsym := "VG_BRAINPOOLP224R1_COMB"
    start := (c.mont start.1,c.mont start.2)
    one := c.R%c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO, neg := c.ladderCfg.T.x, u := u }

def brainpoolp224r1Comb : TCombCfg := brainpoolp224r1CombWith false

@[irreducible] def brainpoolp224r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2^256) VG.Spec.BrainpoolP224r1.curve.p VG.Impl.BrainpoolP224r1.comb7x32

def brainpoolp224r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolp224r1Comb.tsym,brainpoolp224r1CombWords)]

def mulGeneratorBrainpoolP224r1With (u : Bool) : Prog VG.Arm.isa := (brainpoolp224r1CombWith u).comb

def mulGeneratorBrainpoolP224r1 : Prog VG.Arm.isa := mulGeneratorBrainpoolP224r1With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signBrainpoolP224r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  (brainpoolp224r1With u).signWith (Weierstrass.Arm.mulGeneratorBrainpoolP224r1With u)

def signBrainpoolP224r1Comb : Prog VG.Arm.isa := signBrainpoolP224r1CombWith false

def signBrainpoolP224r1CombU : Prog VG.Arm.isa := signBrainpoolP224r1CombWith true

def publicKeyBrainpoolP224r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (brainpoolp224r1With u) (Weierstrass.Arm.mulGeneratorBrainpoolP224r1With u)

def publicKeyBrainpoolP224r1Comb : Prog VG.Arm.isa := publicKeyBrainpoolP224r1CombWith false

def publicKeyBrainpoolP224r1CombU : Prog VG.Arm.isa := publicKeyBrainpoolP224r1CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_brainpoolp224r1_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), so the table of its bits that the comb reads
is made from it first. -/
def verifyGeneratorBrainpoolP224r1With (u : Bool) : Prog VG.Arm.isa :=
  .seq (Weierstrass.Arm.bits (brainpoolp224r1.sl K) (bitsAt brainpoolp224r1.n 0) (8 * brainpoolp224r1.n)) (Weierstrass.Arm.mulGeneratorBrainpoolP224r1With u)

def verifyBrainpoolP224r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (brainpoolp224r1With u) (verifyGeneratorBrainpoolP224r1With u)

def verifyBrainpoolP224r1Comb : Prog VG.Arm.isa := verifyBrainpoolP224r1CombWith false

def verifyBrainpoolP224r1CombU : Prog VG.Arm.isa := verifyBrainpoolP224r1CombWith true

end VG.Impl.Ecdsa.Arm
