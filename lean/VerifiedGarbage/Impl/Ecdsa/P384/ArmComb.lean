module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.Ecdsa.P384.Arm
public import VerifiedGarbage.Impl.P384.HComb6Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # P-384's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombH.lean`, `Cfg.hGenS`: one Jacobian accumulator, its combs from the
top down, with incomplete additions and no tail) of `32` combs of `6` teeth `2` bits apart, with P-384's
tables (`Impl/P384/HComb6Table.lean`), on the bits of `k mod n`, then the results of the scalars below
`2^384` its last addition cannot give (`k mod n` one of `717`, `n - 717`) and of `[k]G = O`, and signing, public-key derivation and verification with it in place of the
ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_p384_point_add_umaal` if `u`. -/
def p384CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.p384With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 32, tsym := "VG_P384_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u }

def p384Comb : TCombCfg := p384CombWith false

@[irreducible] def p384CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 6 (2^384) VG.Spec.P384.curve.p VG.Impl.P384.hcomb6

def p384CombConsts : List (String × List (BitVec 64)) :=
  [(p384Comb.tsym,p384CombWords)]

/-- The scalars below `2^384` whose `[k]G` the comb's last addition cannot
give, `k mod n` one of `717` and `n - 717`, and those of `[k]G = O`, with
`[k]G` (`(x, y, 1)`, affine; `(0, 1, 0)` for `O`). -/
def p384Fix : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 1, 0), (717, VG.Impl.P384.hcomb6G717.1, VG.Impl.P384.hcomb6G717.2, 1),
    (VG.Spec.P384.curve.n - 717, VG.Impl.P384.hcomb6G717.1, VG.Spec.P384.curve.p - VG.Impl.P384.hcomb6G717.2, 1),
    (VG.Spec.P384.curve.n, 0, 1, 0),
    (VG.Spec.P384.curve.n + 717, VG.Impl.P384.hcomb6G717.1, VG.Impl.P384.hcomb6G717.2, 1)]

/-- The comb's code, from `k` in `K`: `vg_p384_mul_g`'s body. -/
def combGeneratorP384With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.p384With u).hGenS (p384CombWith u) VG.Impl.Ecdsa.Arm.K p384Fix

/-- Where `vg_p384_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveP384With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.p384With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_p384_mul_g`, or with `u` `vg_p384_mul_g_umaal`: the comb as a function. -/
def mulGFnP384With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveP384With u) (combGeneratorP384With u)

/-- `R = [k]G` by a call of `vg_p384_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorP384With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_p384_mul_g_umaal" else "vg_p384_mul_g") (mulGFnP384With u)

def mulGeneratorP384 : Prog VG.Arm.isa := mulGeneratorP384With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signP384CombWith (u : Bool) : Prog VG.Arm.isa :=
  (p384With u).signWith (Weierstrass.Arm.mulGeneratorP384With u)

def signP384Comb : Prog VG.Arm.isa := signP384CombWith false

def signP384CombU : Prog VG.Arm.isa := signP384CombWith true

def publicKeyP384CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (p384With u) (Weierstrass.Arm.mulGeneratorP384With u)

def publicKeyP384Comb : Prog VG.Arm.isa := publicKeyP384CombWith false

def publicKeyP384CombU : Prog VG.Arm.isa := publicKeyP384CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_p384_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorP384With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorP384With u

def verifyP384CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (p384With u) (verifyGeneratorP384With u)

def verifyP384Comb : Prog VG.Arm.isa := verifyP384CombWith false

def verifyP384CombU : Prog VG.Arm.isa := verifyP384CombWith true

end VG.Impl.Ecdsa.Arm
