module

public import VerifiedGarbage.Impl.Ecdh.AArch64.Ladder
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.BrainpoolP256r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64

/-- `R = [k]P`, for the `k` in `K`'s slot and the point `P` at `PX` and `PY`, by
a call of `vg_brainpoolp256r1_mul`, with `3 b R mod p` at `EXPP`'s slot. -/
def qMul : Prog isa := Cfg.qMulL brainpoolp256r1 "vg_brainpoolp256r1_mul"

/-- ECDH with a validated peer and the general complete ladder. -/
def exchange : Prog isa := Cfg.exchangeL brainpoolp256r1 "vg_brainpoolp256r1_mul"

end VG.Impl.Ecdh.AArch64.BrainpoolP256r1

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeBrainpoolP256r1`, cleanup included, before its frame. -/
def exchangeBrainpoolP256r1.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v19, .v24, .v25, .v26, .v27, .v28, .v29,
      .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.BrainpoolP256r1.exchange

/-- ECDH over brainpoolP256r1 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeBrainpoolP256r1 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 exchangeBrainpoolP256r1.body)

end VG.Impl.Ecdh.AArch64.Fn
