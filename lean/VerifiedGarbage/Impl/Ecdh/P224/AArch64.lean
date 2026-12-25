module

public import VerifiedGarbage.Impl.Ecdh.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

/-! # ECDH over P-224 on AArch64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64

open VG.AArch64

/-- `vg_ecdh_p224`. -/
def exchangeP224 : Prog isa := Cfg.exchangeWithWindow Impl.Ecdsa.AArch64.p224 Impl.Ecdsa.AArch64.windowCallP224

end VG.Impl.Ecdh.AArch64

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeP224`, cleanup included, before its frame. -/
def exchangeP224.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v24, .v25, .v26, .v27, .v28, .v29, .v30,
      .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.exchangeP224

/-- ECDH over P-224 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeP224 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 exchangeP224.body)

end VG.Impl.Ecdh.AArch64.Fn
