module

public import VerifiedGarbage.Impl.Ecdh.AArch64

/-! # ECDH on AArch64 by a call of the curve's ladder

For a curve of four words whose `[k]P` is the general complete ladder of
`vg_<curve>_mul` (`Cfg.mulAt`, the Brainpool curves of four words): the
peer's point multiplied by a call of it, then the shared secret's `x` as for
every curve (`Cfg.middle`). -/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.Cfg

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

variable (c : Ecdsa.AArch64.Cfg) (name : String)

/-- `R = [k]P`, for the `k` in `K`'s slot and the point `P` at `PX` and `PY`, by
a call of the function `name` (`vg_<curve>_mul`), with `3 b R mod p` at `EXPP`'s
slot for the complete addition that may follow. -/
def qMulL : Prog isa :=
  .seq (.block (setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b)))) (c.mulAt name PX PY)

/-- ECDH with a validated peer and the general complete ladder `name`. -/
def exchangeL : Prog isa :=
  .seq (.block Cfg.args) <|
  .seq (Cfg.prefix' c) <|
  .seq (.block (Cfg.peer c)) <|
  .seq (Cfg.validate c) <|
  .seq (qMulL c name) <|
  .seq c.pPow (Cfg.middle c)

end VG.Impl.Ecdh.AArch64.Cfg
