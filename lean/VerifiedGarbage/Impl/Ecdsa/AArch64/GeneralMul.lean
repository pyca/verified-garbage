module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # `vg_<curve>_mul` by calls of the verification's complete addition

For the curves whose field has a shared product: the ladder's doubling and
addition are both `GeneralSum.sum`, `R = R + T`. A bit doubles `R` (`T = R`),
then adds the point if it is set, else the point at infinity: `T` is chosen
by the bit's mask, and nothing else depends on it. -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

variable (c : Ecdsa.AArch64.Cfg)

/-- An iteration, for the bit `x19 - 1`: `R = 2 R`, then `R = R + T` for `T`
the point (at `ACC`, `PT` and `ONEP`) or the point at infinity. -/
def step : Prog isa :=
  .seq (.block (decCounter :: copyPt c.n (c.pt TX TY TZ) (c.pt RX RY RZ))) <|
  .seq (GeneralSum.sum c) <|
  .seq (.block (bitMask (bitsAt c.n 0) ++ selPt c.n (c.pt TX TY TZ) (c.pt ZERO ONEP ZERO) (c.pt ACC PT ONEP)))
    (GeneralSum.sum c)

/-- The function's body: `Cfg.mulBody` with this ladder, and `3 b R mod p` at
`EXPP`'s slot. -/
def mulBody : Prog isa :=
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl PT) (c.sl RY) ++
    copy c.n (c.sl RX) (c.sl ZERO) ++ copy c.n (c.sl RY) (c.sl ONEP) ++ copy c.n (c.sl RZ) (c.sl ZERO))) <|
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (64 * c.n)) 0]) (.loop (step c) (.nonzero .x .x19))

/-- The registers the function keeps past the table of bits: `Cfg.invKept`,
and the link, which its calls change. -/
def kept : List Reg := .x30 :: c.invKept

def mulFn : Prog isa :=
  .seq (.block (stAll (kept c) c.mulSave)) (.seq (mulBody c) (.block (ldAll (kept c) c.mulSave)))

/-- `R = [k]P` for the `k` in `K`'s slot and the point at `px`, `py` (affine,
Montgomery's form), by a call of the function `name`, with `3 b R mod p` at
`EXPP`'s slot. -/
def mulAt (name : String) (px py : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl px) ++ copy c.n (c.sl RY) (c.sl py) ++
    setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b))))
    (Cfg.invCall name (mulFn c))

end VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
