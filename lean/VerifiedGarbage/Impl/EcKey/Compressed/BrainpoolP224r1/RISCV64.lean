module

public import VerifiedGarbage.Impl.EcKey.Compressed.RISCV64
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.RISCV64
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64

/-! # brainpoolP224r1's point compression and decompression on RISC-V -/

@[expose] public section

namespace VG.Impl.EcKey.Compressed.RISCV64

open VG.RISCV64 VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdh.RISCV64

/-- `vg_ec_brainpoolp224r1_compress_public_key`. -/
def compressBrainpoolP224r1 : Prog isa := Cfg.compressFn brainpoolp224r1 "vg_brainpoolp224r1_check_point" checkBrainpoolP224r1

/-- `vg_ec_brainpoolp224r1_decompress_public_key`. -/
def decompressBrainpoolP224r1 : Prog isa := Cfg.decompressFn brainpoolp224r1

end VG.Impl.EcKey.Compressed.RISCV64

/-! ## The functions as emitted

Each function, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the
caller-saved registers cleared but the 32 bits of its result (it uses no
stack), so that it returns without secret residue. -/

namespace VG.Impl.EcKey.Compressed.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64

/-- `vg_ec_brainpoolp224r1_compress_public_key` as emitted. -/
def compressBrainpoolP224r1 : Prog isa := framed (Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.EcKey.Compressed.RISCV64.compressBrainpoolP224r1)

/-- `vg_ec_brainpoolp224r1_decompress_public_key` as emitted. -/
def decompressBrainpoolP224r1 : Prog isa := framed (Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.EcKey.Compressed.RISCV64.decompressBrainpoolP224r1)

end VG.Impl.EcKey.Compressed.RISCV64.Fn
