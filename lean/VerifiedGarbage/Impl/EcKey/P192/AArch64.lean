module

public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.EcKey.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64

@[expose] public section

namespace VG.Impl.EcKey.AArch64

/-- p192 public-key derivation by the complete ladder. -/
def publicKeyP192 : Prog VG.AArch64.isa :=
  Cfg.publicKeyWith Ecdsa.AArch64.p192 Ecdsa.AArch64.P192.gMul

/-! ## The functions, as emitted

Each function is its code, then its cleanup: the registers it writes that the
calling convention does not preserve, stated here, are cleared, but the 32
bits of its result (`Impl.Scrub.AArch64.scrubAll`), so
that it returns without secret residue. -/

namespace Fn

open VG.Impl.Scrub.AArch64 (scrubAllC)

/-- The code of `publicKeyP192`, cleanup included, before its frame. -/
def publicKeyP192.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v19, .v24, .v25, .v26, .v27, .v28, .v29,
      .v30, .v31],
     []⟩
    EcKey.AArch64.publicKeyP192

/-- `vg_ec_p192_public_key`: its code, then the registers it writes cleared, but its
result. -/
def publicKeyP192 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 publicKeyP192.body)

/-- The code of `compressP192`, cleanup included, before its frame. -/
def compressP192.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v28, .v29],
     []⟩
    (Compressed.AArch64.compress Ecdsa.AArch64.p192)

/-- `vg_ec_p192_compress_public_key`: its code, then the registers it writes cleared, but its
result. -/
def compressP192 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 compressP192.body)

/-- The code of `decompressP192`, cleanup included, before its frame. -/
def decompressP192.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v16, .v17, .v29],
     []⟩
    (Compressed.AArch64.decompress Ecdsa.AArch64.p192)

/-- `vg_ec_p192_decompress_public_key`: its code, then the registers that held the
field elements, and the flags, cleared. -/
def decompressP192 : Prog AArch64.isa :=
  Frame.AArch64.framed decompressP192.body

end Fn

end VG.Impl.EcKey.AArch64
