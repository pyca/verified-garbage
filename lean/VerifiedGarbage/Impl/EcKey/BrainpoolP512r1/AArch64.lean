module

public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.EcKey.AArch64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64.Comb
public import VerifiedGarbage.Impl.Frame.AArch64

@[expose] public section

namespace VG.Impl.EcKey.AArch64

/-- brainpoolp512r1 public-key derivation by the complete ladder. -/
def publicKeyBrainpoolP512r1 : Prog VG.AArch64.isa :=
  Cfg.publicKeyWith Ecdsa.AArch64.BrainpoolP512r1.combCfg Ecdsa.AArch64.BrainpoolP512r1.combG

/-! ## The functions, as emitted

Each function is its code, then its cleanup: the registers it writes that the
calling convention does not preserve, stated here, are cleared, but the 32
bits of its result (`Impl.Scrub.AArch64.scrubAll`), so
that it returns without secret residue. -/

namespace Fn

open VG.Impl.Scrub.AArch64 (scrubAllC withClears)

/-- The code of `publicKeyBrainpoolP512r1`, cleanup included, before its frame. -/
def publicKeyBrainpoolP512r1.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22,
      .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31],
     []⟩
    EcKey.AArch64.publicKeyBrainpoolP512r1

/-- `vg_ec_brainpoolp512r1_public_key`: its code, then the registers it writes cleared, but its
result. -/
def publicKeyBrainpoolP512r1 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 publicKeyBrainpoolP512r1.body)

/-- The code of `compressBrainpoolP512r1`, cleanup included, before its frame. -/
def compressBrainpoolP512r1.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v24, .v25, .v26, .v28, .v30, .v31],
     []⟩
    (Compressed.AArch64.compress Ecdsa.AArch64.brainpoolp512r1)

/-- `vg_ec_brainpoolp512r1_compress_public_key`: its code, then the registers it writes cleared, but its
result. -/
def compressBrainpoolP512r1 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 compressBrainpoolP512r1.body)

/-- The code of `decompressBrainpoolP512r1`, cleanup included, before its frame. -/
def decompressBrainpoolP512r1.body : Prog VG.AArch64.isa :=
  scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17],
     [.v16, .v17, .v18, .v19, .v29],
     []⟩
    (Compressed.AArch64.decompress Ecdsa.AArch64.brainpoolp512r1)

/-- `vg_ec_brainpoolp512r1_decompress_public_key`: its code, then the registers it writes cleared, but its
result. -/
def decompressBrainpoolP512r1 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 decompressBrainpoolP512r1.body)

end Fn

end VG.Impl.EcKey.AArch64
