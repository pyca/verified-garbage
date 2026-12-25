module

public import VerifiedGarbage.Impl.Ecdh.AArch64.Ladder
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P192

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64

/-- `R = [k]P`, for the `k` in `K`'s slot and the point `P` at `PX` and `PY`, by
a call of `vg_p192_mul`, with `3 b R mod p` at `EXPP`'s slot. -/
def qMul : Prog isa := Cfg.qMulL p192 "vg_p192_mul"

/-- ECDH with a validated peer and the general complete ladder. -/
def exchange : Prog isa := Cfg.exchangeL p192 "vg_p192_mul"

end VG.Impl.Ecdh.AArch64.P192

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeP192`, cleanup included, before its frame. -/
def exchangeP192.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v19, .v24, .v25, .v26, .v27, .v28, .v29,
      .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.P192.exchange

/-- ECDH over P-192 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeP192 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 exchangeP192.body)

end VG.Impl.Ecdh.AArch64.Fn
