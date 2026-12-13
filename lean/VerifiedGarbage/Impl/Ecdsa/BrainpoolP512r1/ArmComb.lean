module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSSW
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.Arm
public import VerifiedGarbage.Impl.BrainpoolP512r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # brainpoolP512r1's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb with one XYZZ accumulator and the formulas inlined
(`Impl/Weierstrass/Arm/TCombSSI.lean`, `Cfg.hGenSSW`; brainpoolP512r1's eight-word coordinates do not fit
the point functions') of `42` combs of `6` teeth `2` bits apart and a top comb of `4`, with the curve's
tables (`Impl/BrainpoolP512r1/HComb2Table.lean`), on the bits of `k mod n`, which no scalar below `n` needs
a fix after (`O`'s `Y` alone), and signing, public-key derivation and verification with it in place of the
ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout: the ladder's `R`, `a` and `3b`, the
entry in its `T`, the sum in its `D`, `-y` in `D`'s `x` before it, and zero
at `ZERO` (the bits of `B` are in the windows' table); its field
multiplications by `vg_brainpoolp512r1_mul_mod_p_umaal` if `u`. -/
def brainpoolp512r1CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.brainpoolp512r1With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 42, tsym := "VG_BRAINPOOLP512R1_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.DX, u := u, qBase := c.sl VG.Impl.Ecdsa.Arm.TX, xyzz := true, rsel := true }

def brainpoolp512r1Comb : TCombCfg := brainpoolp512r1CombWith false

/-- The table's words, in Montgomery's form. -/
@[irreducible] def brainpoolp512r1CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 8 (2^512) VG.Spec.BrainpoolP512r1.curve.p VG.Impl.BrainpoolP512r1.hcomb2

def brainpoolp512r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolp512r1Comb.tsym,brainpoolp512r1CombWords)]

/-- The comb's code, from `k` in `K`: `vg_brainpoolp512r1_mul_g`'s body. -/
def combGeneratorBrainpoolP512r1With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).hGenSSW (brainpoolp512r1CombWith u) 4 VG.Impl.Ecdsa.Arm.K none

/-- Where `vg_brainpoolp512r1_mul_g` keeps the callee-saved registers: past `PT`'s first word, which the comb
leaves alone (its accumulator is in the slots past the numbered ones), as `vg_p521_mul_g`'s. -/
def mulGSaveBrainpoolP512r1With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).sl VG.Impl.Ecdsa.Arm.PT + 8

/-- `vg_brainpoolp512r1_mul_g`, or with `u` `vg_brainpoolp512r1_mul_g_umaal`: the comb as a function. -/
def mulGFnBrainpoolP512r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveBrainpoolP512r1With u) (combGeneratorBrainpoolP512r1With u)

/-- `R = [k]G` by a call of `vg_brainpoolp512r1_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorBrainpoolP512r1With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_brainpoolp512r1_mul_g_umaal" else "vg_brainpoolp512r1_mul_g") (mulGFnBrainpoolP512r1With u)

def mulGeneratorBrainpoolP512r1 : Prog VG.Arm.isa := mulGeneratorBrainpoolP512r1With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

/-- `vg_ecdsa_brainpoolp512r1_sign`, or with `u` `vg_ecdsa_brainpoolp512r1_sign_umaal`, with `[k]G` by the comb. -/
def signBrainpoolP512r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  (brainpoolp512r1With u).signWith (Weierstrass.Arm.mulGeneratorBrainpoolP512r1With u)

def signBrainpoolP512r1Comb : Prog VG.Arm.isa := signBrainpoolP512r1CombWith false

def signBrainpoolP512r1CombU : Prog VG.Arm.isa := signBrainpoolP512r1CombWith true

/-- `vg_ec_brainpoolp512r1_public_key`, or with `u` its `_umaal` variant, with `[d]G` by the comb. -/
def publicKeyBrainpoolP512r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (brainpoolp512r1With u) (Weierstrass.Arm.mulGeneratorBrainpoolP512r1With u)

def publicKeyBrainpoolP512r1Comb : Prog VG.Arm.isa := publicKeyBrainpoolP512r1CombWith false

def publicKeyBrainpoolP512r1CombU : Prog VG.Arm.isa := publicKeyBrainpoolP512r1CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_brainpoolp512r1_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorBrainpoolP512r1With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorBrainpoolP512r1With u

/-- `vg_ecdsa_brainpoolp512r1_verify`, or with `u` its `_umaal` variant, with `[u₁]G` by the comb. -/
def verifyBrainpoolP512r1CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (brainpoolp512r1With u) (verifyGeneratorBrainpoolP512r1With u)

def verifyBrainpoolP512r1Comb : Prog VG.Arm.isa := verifyBrainpoolP512r1CombWith false

def verifyBrainpoolP512r1CombU : Prog VG.Arm.isa := verifyBrainpoolP512r1CombWith true

end VG.Impl.Ecdsa.Arm
