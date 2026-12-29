module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.EcKey.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64

/-! # P-521 public keys on AArch64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.EcKey.AArch64

open VG.AArch64

/-- `vg_ec_p521_public_key`: `[d]G` by a call of `vg_p521_comb` (`gMulP521`). -/
def publicKeyP521 : Prog isa :=
  Cfg.publicKeyWith Impl.Ecdsa.AArch64.p521Compact Impl.Ecdsa.AArch64.gMulP521

/-! ## The functions, as emitted

Each function is its code, then its cleanup: the registers it writes that the
calling convention does not preserve, stated here, are cleared, but the 32
bits of its result (`Impl.Scrub.AArch64.scrubAll`), so
that it returns without secret residue. -/

namespace Fn

open VG.Impl.Scrub.AArch64 (scrubAllC withClears)

/-- The code of `publicKeyP521`, cleanup included, before its frame. -/
def publicKeyP521.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v24, .v25, .v26,
      .v27, .v28, .v29, .v30, .v31],
     []⟩
    EcKey.AArch64.publicKeyP521

/-- `vg_ec_p521_public_key`: its code, then the registers it writes cleared, but its
result. -/
def publicKeyP521 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 publicKeyP521.body)

/-- The code of `compressP521`, cleanup included, before its frame. -/
def compressP521.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v24, .v25, .v26, .v28, .v29],
     []⟩
    (Compressed.AArch64.compress Ecdsa.AArch64.p521Points)

/-- `vg_ec_p521_compress_public_key`: its code, then the registers it writes cleared, but its
result. -/
def compressP521 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 compressP521.body)

/-- The code of `decompressP521`, cleanup included, before its frame. -/
def decompressP521.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v29],
     []⟩
    (Compressed.AArch64.decompress Ecdsa.AArch64.p521Points)

/-- `vg_ec_p521_decompress_public_key`: its code, then the registers it writes cleared, but its
result. -/
def decompressP521 : Prog AArch64.isa :=
  Frame.AArch64.framed decompressP521.body

/-- `publicKeyP521` as Go's: with Go's frames, its own and those of the functions it calls that call others,
and the registers it writes cleared. -/
def publicKeyP521.go : Prog VG.AArch64.isa :=
  VG.Impl.Frame.AArch64.goCalls 32 2 EcKey.AArch64.publicKeyP521

end Fn

end VG.Impl.EcKey.AArch64
