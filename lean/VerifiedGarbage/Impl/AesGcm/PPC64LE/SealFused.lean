module

public import VerifiedGarbage.Impl.AesGcm.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SplitBlocks

/-! # One-pass POWER8 AES-GCM seal

The whole-block helper shares the existing 1152-byte workspace: its 64-byte
header starts at W+448 and its 640-byte kernel area at W+512. The final
partial block and tag reuse the existing code. The entry and return are
shared with the original one-shot implementation.
-/

@[expose] public section
namespace VG.Impl.AesGcm.PPC64LE.SealFused
open VG.PPC64LE
open VG.Impl.Aes.PPC64LE.Crypto (mov)

def tailSetup : List Instr :=
  [.li .r0 15,.logic .and .r25 .r23 .r0,.sub .r12 .r23 .r25,.add .r24 .r27 .r12,.li .r26 0]

end VG.Impl.AesGcm.PPC64LE.SealFused
