module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # `vg_<curve>_mul` by windows of calls of the verification's complete addition

For the curves whose verification shares a complete addition (`GeneralSum.sum`,
`R = R + T`, which reads `3 b R` at `EXPP`'s slot): `[k]Q` by signed 4-bit
windows (`WinCfg.windowC`), every addition and doubling a call of it. The
window's `P` is `Q`'s copy at `ACC`, `PT` and `ONEP`; `R`, `E` (`T`) and `D`
are where the addition has them; the negation's scratch is the scalar's
offset copy (`winK`), free once its bits are in their table. -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralWin
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

variable (c : Ecdsa.AArch64.Cfg)

/-- The window method's slots. -/
def winM : WinCfg := { c.winCfg ACC PT with neg := c.winK }

/-- Where the function keeps `x19` and `x30`, which the window's counter and
its calls change. -/
def save : Nat := c.sl EXPN

/-- `vg_<curve>_mul`: `Q` (in `R`'s first two slots) copied to `ACC` and `PT`,
`k + 8 Σ 16^j` and its bits (`winPrep`), then `R = [k]Q` by the windows. -/
def mulFn : Prog isa :=
  .seq (.block ([.stp .x19 .x30 .x0 (save c)] ++
    copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl PT) (c.sl RY))) <|
  .seq (c.winPrep (c.sl K)) <|
  .seq (WinCfg.windowC (winM c) (GeneralSum.sum c))
    (.block [.ldp .x19 .x30 .x0 (save c)])

/-- `R = [k]P` for the `k` in `K`'s slot and the point at `px`, `py` (affine,
Montgomery's form), by a call of the function `name`: `P` copied to `R`'s
first two slots and `3 b R mod p` to `EXPP`'s slot, where it reads them. -/
def mulAt (name : String) (px py : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl px) ++ copy c.n (c.sl RY) (c.sl py) ++
    setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b))))
    (Cfg.invCall name (mulFn c))

end VG.Impl.Ecdsa.Verify.AArch64.GeneralWin
