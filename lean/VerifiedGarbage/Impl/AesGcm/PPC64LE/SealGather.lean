module

public import VerifiedGarbage.Impl.AesGcm.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealFused
public import VerifiedGarbage.Impl.Gather.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# AES-GCM encryption out of place, from a list of slices: PPC64LE implementation

`vg_aes_gcm_seal_gather(ctx = r3, rounds = r4, nonce = r5, nonce_len = r6,
aad = r7, aad_len = r8, src = r9, src_count = r10, dst, len, tag)`, its
ninth to eleventh arguments in memory (ELFv2 ABI §2.2.3.3, the Parameter
Save Area at `sp + 96`): it copies the slices `src` lists, one after the
other, to `dst` (`Impl/Gather/PPC64LE.lean`, with `src`, `src_count` and
`dst` in `r7`, `r8` and `r9`), and encrypts them there in place with a call
of `vg_aes_gcm_seal(ctx, rounds, nonce, nonce_len, aad, aad_len, dst, len,
tag)`, whose `tag` is its stack argument.

It allocates a frame of 160 bytes. Its Parameter Save Area holds the call's
stack argument `tag` (at `sp + 96`), and the doublewords after it (at
`sp + 104`) keep `ctx`, `rounds`, `nonce`, `nonce_len`, `aad` and `aad_len`,
which the gathering overwrites, and our return address, which the call
(`bl`) overwrites in the link register. Our stack arguments `dst`, `len` and
`tag` are then at `sp + 256`, `sp + 264` and `sp + 272`.
-/

@[expose] public section

namespace VG.Impl.AesGcm.PPC64LE.SealGather

open VG.PPC64LE
open VG.Impl.AesGcm.PPC64LE (mov)

/-- Our return address back from the frame. -/
def ret : List Instr := [.addSp .r12 0, .load .d .r0 .r12 152, .mtlr .r0]

end VG.Impl.AesGcm.PPC64LE.SealGather
