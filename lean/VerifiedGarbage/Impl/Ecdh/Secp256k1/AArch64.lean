module

public import VerifiedGarbage.Impl.Ecdh.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.Secp256k1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- `R = [k]P`, for the `k` in `K`'s slot and the point `P` at `PX` and `PY`, by
a call of `vg_secp256k1_mul` (`GeneralWin.mulAt`), which leaves `3 b R mod p`
at `EXPP`'s slot for the complete addition that may follow. -/
def qMul : Prog isa := VG.Impl.Ecdsa.Verify.AArch64.GeneralWin.mulAt secp256k1 "vg_secp256k1_mul" PX PY

/-- ECDH with a validated peer and the general complete ladder. -/
def exchange : Prog isa :=
  .seq (.block Cfg.args) <|
  .seq (Cfg.prefix' secp256k1) <|
  .seq (.block (Cfg.peer secp256k1)) <|
  .seq (Cfg.validate secp256k1) <|
  .seq qMul <|
  .seq secp256k1.pPow (Cfg.middle secp256k1)

end VG.Impl.Ecdh.AArch64.Secp256k1

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeSecp256k1`, cleanup included, before its frame. -/
def exchangeSecp256k1.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24,
      .v25, .v26, .v27, .v28, .v29, .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.Secp256k1.exchange

/-- ECDH over secp256k1 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeSecp256k1 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 exchangeSecp256k1.body)

end VG.Impl.Ecdh.AArch64.Fn
