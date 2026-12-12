module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.Ecdsa.P192.Arm
public import VerifiedGarbage.Impl.P192.HComb6Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.EcKey.Arm
public import VerifiedGarbage.Impl.Ecdsa.Verify.Arm

/-! # P-192's generator by Hamburg's signed comb on 32-bit ARM

Hamburg's comb (`Impl/Weierstrass/Arm/TCombH.lean`, `Cfg.hGenS`: one Jacobian accumulator, its combs from the
top down, with incomplete additions and no tail) of `16` combs of `6` teeth `2` bits apart, with P-192's
tables (`Impl/P192/HComb6Table.lean`), then the results of the scalars its last addition cannot give
(`715`, `n - 715`) and of `0`, and signing, public-key derivation and verification with it in place of the
ladder for `[k]G`, from `k` (or `u`) in `K`. -/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm

/-- The comb, on the signature's layout (its ladder's `R`, `a` and `3b`, zero
at `ZERO`, `-y` in `ACC`, the bits of `B` in the ladder's slots from `DX`),
its point additions by `vg_p192_point_add_umaal` if `u`. -/
def p192CombWith (u : Bool) : TCombCfg :=
  let c := VG.Impl.Ecdsa.Arm.p192With u
  { L := c.ladderCfg, F := c.SP, w := 6, J := 16, tsym := "VG_P192_HCOMB"
    start := (0, 0), one := c.R % c.C.p, zero := c.sl VG.Impl.Ecdsa.Arm.ZERO,
    neg := c.sl VG.Impl.Ecdsa.Arm.ACC, u := u }

def p192Comb : TCombCfg := p192CombWith false

@[irreducible] def p192CombWords : List (BitVec 64) :=
  VG.Impl.Weierstrass.tcombWords 3 (2^192) VG.Spec.P192.curve.p VG.Impl.P192.hcomb6

def p192CombConsts : List (String × List (BitVec 64)) :=
  [(p192Comb.tsym,p192CombWords)]

/-- The scalars whose `[k]G` the comb's last addition cannot give, and `0`,
with `[k]G` (`(x, y, 1)`, affine; `(0, 1, 0)` for `O`). -/
def p192Fix : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 1, 0), (715, VG.Impl.P192.hcomb6G715.1, VG.Impl.P192.hcomb6G715.2, 1),
    (VG.Spec.P192.curve.n - 715, VG.Impl.P192.hcomb6G715.1, VG.Spec.P192.curve.p - VG.Impl.P192.hcomb6G715.2, 1)]

/-- The comb's code, from `k` in `K`: `vg_p192_mul_g`'s body. -/
def combGeneratorP192With (u : Bool) : Prog VG.Arm.isa :=
  (VG.Impl.Ecdsa.Arm.p192With u).hGenS (p192CombWith u) VG.Impl.Ecdsa.Arm.K p192Fix

/-- Where `vg_p192_mul_g` keeps the callee-saved registers: past the numbered slots, as `vg_<curve>_mul`'s. -/
def mulGSaveP192With (u : Bool) : Nat := (VG.Impl.Ecdsa.Arm.p192With u).sl VG.Impl.Ecdsa.Arm.nslots

/-- `vg_p192_mul_g`, or with `u` `vg_p192_mul_g_umaal`: the comb as a function. -/
def mulGFnP192With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.genFnOf (mulGSaveP192With u) (combGeneratorP192With u)

/-- `R = [k]G` by a call of `vg_p192_mul_g` (`_umaal` if `u`), from `k` in `K`. -/
def mulGeneratorP192With (u : Bool) : Prog VG.Arm.isa :=
  VG.Impl.Ecdsa.Arm.callGen (if u then "vg_p192_mul_g_umaal" else "vg_p192_mul_g") (mulGFnP192With u)

def mulGeneratorP192 : Prog VG.Arm.isa := mulGeneratorP192With false

end VG.Impl.Weierstrass.Arm

namespace VG.Impl.Ecdsa.Arm

def signP192CombWith (u : Bool) : Prog VG.Arm.isa :=
  (p192With u).signWith (Weierstrass.Arm.mulGeneratorP192With u)

def signP192Comb : Prog VG.Arm.isa := signP192CombWith false

def signP192CombU : Prog VG.Arm.isa := signP192CombWith true

def publicKeyP192CombWith (u : Bool) : Prog VG.Arm.isa :=
  EcKey.Arm.Cfg.publicKeyWith (p192With u) (Weierstrass.Arm.mulGeneratorP192With u)

def publicKeyP192Comb : Prog VG.Arm.isa := publicKeyP192CombWith false

def publicKeyP192CombU : Prog VG.Arm.isa := publicKeyP192CombWith true

/-- Verification's `[u]G`: `u` is in `K`'s slot, where `vg_p192_mul` reads it
(`Verify.Arm.Cfg.scalarAt`), and where the comb reads it. -/
def verifyGeneratorP192With (u : Bool) : Prog VG.Arm.isa := Weierstrass.Arm.mulGeneratorP192With u

def verifyP192CombWith (u : Bool) : Prog VG.Arm.isa :=
  Verify.Arm.Cfg.verifyWith (p192With u) (verifyGeneratorP192With u)

def verifyP192Comb : Prog VG.Arm.isa := verifyP192CombWith false

def verifyP192CombU : Prog VG.Arm.isa := verifyP192CombWith true

end VG.Impl.Ecdsa.Arm
