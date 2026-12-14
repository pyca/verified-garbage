module

public import VerifiedGarbage.Impl.Sha512.PPC64LE
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Md

/-!
# Streaming SHA-512: PPC64LE implementation

The streaming state (192 bytes at `state`) is the hash value followed by a
128-byte buffer (see `VG.Spec.Sha512.Repr`).

* `init iv (state = r3)` stores the initial hash value `iv`.
* `update` and `finalize` are the generic streaming code
  (`Impl/MdStream/PPC64LE.lean`) for SHA-512's parameters (`Md.lean`),
  calling the compression function (`vg_sha512_compress`): `update`
  compresses every whole block of `data` with one call while the buffer is
  empty. SHA-384's, SHA-512/256's and SHA-512/224's `finalize` write the first
  6 and 4 words of the final hash value, and the first 3 and the high half of
  the fourth (28 bytes).
-/

@[expose] public section

namespace VG.Impl.Sha512.PPC64LE.Stream

open VG.PPC64LE
open VG.Impl.Sha512.PPC64LE (compress movImm64 mdParams mdParams384 mdParams512_256 mdParams512_224)

def init (iv : Spec.Sha512.HashValue) : Prog isa :=
  .block ((List.range 8).flatMap fun k => movImm64 .r8 iv[k]! ++ [.store .d .r8 .r3 (8 * k)])

def update : Prog isa := MdStream.PPC64LE.update mdParams "vg_sha512_compress" compress

def finalize : Prog isa := MdStream.PPC64LE.finalize mdParams "vg_sha512_compress" compress

def finalize384 : Prog isa := MdStream.PPC64LE.finalize mdParams384 "vg_sha512_compress" compress
def finalize512_256 : Prog isa := MdStream.PPC64LE.finalize mdParams512_256 "vg_sha512_compress" compress
def finalize512_224 : Prog isa := MdStream.PPC64LE.finalize mdParams512_224 "vg_sha512_compress" compress

end VG.Impl.Sha512.PPC64LE.Stream
