module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.P224.Arm
public import VerifiedGarbage.Impl.P224.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # P-224's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombSS.lean`, `Cfg.hGenSS`: one XYZZ accumulator, its combs from
the top down, with incomplete additions and no tail) of `18` combs of `6` teeth `2` bits apart and a top comb
of `4`, with P-224's tables (`Impl/P224/HComb2Table.lean`), on the bits of `k mod n`, then the results of the
scalars below `2^224` its last addition cannot give (`k mod n` one of `1235`, `n - 1235`), and signing, public-key derivation and verification with it in
place of the ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_p224_point_add_umaal` if `u`. -/
def p224CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.p224With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 18, tsym := "VG_P224_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u, xyzz := true, rsel := true }

def p224Comb : TCombCfg := p224CombWith false

@[irreducible] def p224CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 4 (2^256) VG.Spec.P224.curve.p VG.Impl.P224.hcomb2

def p224CombConsts : List (String × List (BitVec 64)) :=
  [(p224Comb.tsym,p224CombWords)]

/-- The comb's code, from `k` in `K`: `vg_p224_mul_g`'s body. -/
def combGeneratorP224With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.p224With u).hGenSS (p224CombWith u) 4 VG.Impl.Ecdsa.Arm.K
    (some (1235, VG.Impl.P224.hcomb2G1235.1, VG.Impl.P224.hcomb2G1235.2))

/-- Where `vg_p224_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveP224With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.p224With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_p224_mul_g`, or with `u` `vg_p224_mul_g_umaal`: the comb as a function. -/
def mulGFnP224With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveP224With u) (combGeneratorP224With u)

/-- `R = [k]G` by a call of `vg_p224_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorP224With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_p224_mul_g_umaal" else "vg_p224_mul_g") (mulGFnP224With u)

def mulGeneratorP224 : Prog VG.Arm.isa := mulGeneratorP224With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signP224CombWith (u : Bool) : Prog VG.Arm.isa :=
  (p224With u).signWith (Weierstrass.Arm.mulGeneratorP224With u)

def signP224Comb : Prog VG.Arm.isa := signP224CombWith false

def signP224CombU : Prog VG.Arm.isa := signP224CombWith true

def publicKeyP224CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (p224With u) (Weierstrass.Arm.mulGeneratorP224With u)

def publicKeyP224Comb : Prog VG.Arm.isa := publicKeyP224CombWith false

def publicKeyP224CombU : Prog VG.Arm.isa := publicKeyP224CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_p224_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorP224With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorP224With u

def verifyP224CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (p224With u) (verifyGeneratorP224With u)

def verifyP224Comb : Prog VG.Arm.isa := verifyP224CombWith false

def verifyP224CombU : Prog VG.Arm.isa := verifyP224CombWith true

end VG.Impl.Ecdsa.Arm
