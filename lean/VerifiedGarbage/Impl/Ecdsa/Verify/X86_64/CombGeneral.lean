module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64
public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WindowGeneral

/-!
# ECDSA verification on x86-64 with a comb for any `a`

`Cfg.verify` with `[u]G` by the signature's signed comb, whose additions are
the complete ones for any `a` (`Cfg.gMulG`), for a curve whose `a` is not `-3`
(so that `Cfg.comb`, whose additions are for `a = -3`, is none), rather than
by a call of `vg_<curve>_mul`:

* `mulVA`: `[v]Q` by ECDH's windows for any `a` (`WinCfg.windowA`: signed
  4-bit windows, the Jacobian doubling and the complete addition for any
  `a`, with `3 b R mod p` from the setup's `B3P`), where `mulV` has the
  ladder for a curve whose `a` is not `-3`; `v` is public, but the windows
  run in constant time all the same;
* `pointsGW gm`: `[u]G` by `gm` (the bits of `u + c₀`, `Cfg.hPrep`, and
  `Cfg.gMulG d s` from `d`'s tables), saved to `U` and `R` reset to `O`;
  then `[v]Q` by `mulVA`, and `[u]G + [v]Q` by the complete addition, into
  `R`: `Cfg.points` with `gm` in place of `gMul`, `mulVA` in place of `mulV`
  and the sum a call of `vg_<curve>_add_complete` (`sumC`).
* `verifyG d s`: `Cfg.verify` with the points by `pointsGW`.

The comb's tables are the static `d.tsym`, which the configuration declares
as its `gtab` (whose tables `Cfg.combConsts` lists). Its entries are scanned
in constant time, as the signature's are, though `u` is public.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64

namespace Cfg

variable (c : Impl.Ecdsa.X86_64.Cfg)

/-- `[v]Q`, into `R`, by the window method for any `a`: `v + offset J` and its
bits (`winPrep`), then `windowA` on `Q` (at ECDH's `PX`, `PY`), with
`3 b R mod p` put in `PT` for its complete additions, calls of
`vg_<curve>_add_complete` (`Cfg.addCompleteFn`). -/
def mulVA : Prog isa :=
  .seq (c.winPrep (c.sl V))
    (WinCfg.windowA (c.winCfg Impl.Ecdh.X86_64.PX Impl.Ecdh.X86_64.PY B3P)
      (c.mont (3 * c.C.b)) c.addCompleteFn)

/-- `[u]G + [v]Q`, into `R`, from `u` and `v`, `[u]G` by `gm` (from `u`), `[v]Q`
by `mulVA` and their sum by `sumC`. -/
def pointsGW (gm : Prog isa) : Prog isa :=
  .seq gm <| .seq (.block (save c)) <|
  .seq (mulVA c) (sumC c)

/-- Everything after the checks of the key, the points by `pointsGW gm`. -/
def backGW (gm : Prog isa) : Prog isa :=
  .seq (scalars c) <| .seq c.nPow <| .seq (uv c) <| .seq (pointsGW c gm) (tail c)

/-- `vg_ecdsa_<curve>_verify`, `[u]G` by `gm`. -/
def verifyGW (gm : Prog isa) : Prog isa :=
  .seq (.block (args c)) <| .seq (Impl.Ecdh.X86_64.Cfg.prefixC c (some D) true) <| .seq (.block (loadS c)) <|
  .seq (Impl.Ecdh.X86_64.Cfg.peerC c) <| .seq (Impl.Ecdh.X86_64.Cfg.check c) (backGW c gm)

/-- `vg_ecdsa_<curve>_verify`, `[u]G` by the bits of `u + c₀` (`Cfg.hPrep`)
and a call of the signature's comb of `d`, `vg_<curve>_comb_g`
(`Cfg.gMulGC`). -/
def verifyG (d : CombData) (s : Nat) : Prog isa := verifyGW c (.seq (c.hPrep d s (c.sl U)) (c.gMulGC d s))

end Cfg

end VG.Impl.Ecdsa.Verify.X86_64
