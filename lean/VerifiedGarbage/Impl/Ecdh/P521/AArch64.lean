module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64.Window
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Neon
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

/-! # ECDH over P-521 on AArch64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64

open VG.AArch64

/-- `vg_ecdh_p521`. -/
def exchangeP521 : Prog isa := P521Window.code

/-- `vg_ecdh_p521_neon`: its doublings and mixed additions two products at a time in AdvSIMD. -/
def exchangeP521Neon : Prog isa :=
  Cfg.exchangeWith Ecdsa.AArch64.p521 (P521Window.multiply Ecdsa.AArch64.p521 Fe58.AArch64.Neon.dblN Fe58.AArch64.Neon.maddN)

end VG.Impl.Ecdh.AArch64

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeP521`, cleanup included, before its frame. -/
def exchangeP521.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v24, .v25, .v26, .v28, .v29, .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.exchangeP521

/-- ECDH over P-521 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeP521 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 3 exchangeP521.body)

/-- The code of `exchangeP521Neon`, cleanup included, before its frame. -/
def exchangeP521Neon.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28,
      .v29, .v30, .v31],
     [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]⟩
    VG.Impl.Ecdh.AArch64.exchangeP521Neon

/-- `vg_ecdh_p521_neon` as emitted: as `exchangeP521`, and the high halves of `v8`–`v15`, which its doublings save,
use and restore, cleared. -/
def exchangeP521Neon : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 3 exchangeP521Neon.body)

/-- `exchangeP521` as Go's: with Go's frames, its own and those of the functions it calls that call others,
and the registers it writes cleared. -/
def exchangeP521.go : Prog VG.AArch64.isa :=
  VG.Impl.Frame.AArch64.goCalls 32 3 VG.Impl.Ecdh.AArch64.exchangeP521

end VG.Impl.Ecdh.AArch64.Fn
