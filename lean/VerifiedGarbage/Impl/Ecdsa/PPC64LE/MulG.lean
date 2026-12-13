module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW

/-!
# `vg_<curve>_mul_g`: Hamburg's comb as one function, on PPC64LE

`[k]G` by the comb (`Cfg.hGenA`, `Cfg.hGen`, `Cfg.hGenW`) is in each of a
curve's public key, signature and verification. Here the comb itself, after
the preparation of `B = k + c₀`'s bits (`hPrep`, `hPrepW`, which read `k`
from the caller's slot), is the function `vg_<curve>_mul_g`, which the three
call: one copy of it per curve. It keeps `r31` (its combs' counter) and `lr`
(it calls the point functions) at the start of the table of bits at
`bitsAt n 0`, which no comb reads or writes.
-/

-- separate module: only the generators of the curves whose comb is a function use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- Where `vg_<curve>_mul_g` keeps `r31` (and `lr` past it). -/
def gAt : Nat := bitsAt c.n 0

/-- Code `m` as a function: `r31` and `lr` kept at `gAt` around it, through
`r0`. -/
def gFn (m : Prog isa) : Prog isa :=
  .seq (.block [.store .d .r31 wb c.gAt, .mflr .r0, .store .d .r0 wb (c.gAt + 8)]) <|
  .seq m (.block [.load .d .r0 wb (c.gAt + 8), .mtlr .r0, .load .d .r31 wb c.gAt])

/-- A call of the comb `m` as `vg_<curve>_mul_g`. -/
def gCall (m : Prog isa) : Prog isa := .call s!"vg_{c.SP.curve}_mul_g" (c.gFn m)

/-- `gFn`, also keeping `r30` (the round of a comb whose rounds are one loop) at `gAt + 16`. -/
def gFnR (m : Prog isa) : Prog isa :=
  .seq (.block [.store .d .r31 wb c.gAt, .mflr .r0, .store .d .r0 wb (c.gAt + 8), .store .d .r30 wb (c.gAt + 16)]) <|
  .seq m (.block [.load .d .r0 wb (c.gAt + 8), .mtlr .r0, .load .d .r31 wb c.gAt, .load .d .r30 wb (c.gAt + 16)])

/-- A call of the comb `m` as `vg_<curve>_mul_g`, which keeps `r30` too (`gFnR`). -/
def gCallR (m : Prog isa) : Prog isa := .call s!"vg_{c.SP.curve}_mul_g" (c.gFnR m)

/-- `hGen` with the comb called (`gCall`). -/
def hGenG (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (c.gCall (K.combH (c.sl DX) s c.hForm (c.mont c.C.b)))

/-- `hGenW` with the comb called (`gCall`). -/
def hGenWG (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (c.gCall (K.combHI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b)))

/-- `hGenA` with the comb called (`gCall`). -/
def hGenAG (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (c.gCall (K.combB (c.sl DX) s c.hForm (c.mont c.C.b)))

end Cfg

end VG.Impl.Ecdsa.PPC64LE
