module

public import VerifiedGarbage.Impl.EcKey.Compressed.RISCV64
public import VerifiedGarbage.Impl.Ecdh.P192.RISCV64
public import VerifiedGarbage.Impl.Scrub.RISCV64

/-!
# P-192's point compression and decompression on RISC-V

As P-384's (`Impl/EcKey/Compressed/RISCV64.lean`, for `p ≡ 3 (mod 4)`),
with P-192's numbers of 24 bytes in four words whose top one is zero
(`vg_ec_load_be24_4w` zeroes it; `vg_ec_store_be24` writes the low three
words).
-/

@[expose] public section

namespace VG.Impl.EcKey.Compressed.RISCV64

open VG.RISCV64 VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdh.RISCV64

/-- `vg_ec_p192_compress_public_key`. -/
def compressP192 : Prog isa := Cfg.compressFn p192 "vg_p192_check_point" checkP192

/-- `vg_ec_p192_decompress_public_key`. -/
def decompressP192 : Prog isa := Cfg.decompressFn p192

end VG.Impl.EcKey.Compressed.RISCV64

/-! ## The functions as emitted

Each function, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the
caller-saved registers cleared but the 32 bits of its result (it uses no
stack), so that it returns without secret residue. -/

namespace VG.Impl.EcKey.Compressed.RISCV64.Fn

open VG.RISCV64

/-- `vg_ec_p192_compress_public_key` as emitted. -/
def compressP192 : Prog isa := Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.EcKey.Compressed.RISCV64.compressP192

/-- `vg_ec_p192_decompress_public_key` as emitted. -/
def decompressP192 : Prog isa := Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.EcKey.Compressed.RISCV64.decompressP192

end VG.Impl.EcKey.Compressed.RISCV64.Fn
