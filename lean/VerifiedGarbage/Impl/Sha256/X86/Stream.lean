module

public import VerifiedGarbage.Impl.Sha256.X86
public import VerifiedGarbage.Impl.MdStream.X86

/-!
# Streaming SHA-256: x86 (32-bit) implementation

The streaming state (96 bytes at `state`) is the hash value followed by a
64-byte buffer (see `VG.Spec.Sha256.Repr`). Every argument is on the stack
(cdecl).

* `init(state)` stores `H⁽⁰⁾` (`init224`, SHA-224's).
* `update(state, count, data, len, scratch)` is the generic streaming code
  (`Impl/MdStream/X86.lean`): it compresses every whole block left in `data`
  with one call if the buffer is empty, and otherwise copies bytes into the
  buffer, compressing it once it is full.
* `finalize(state, count, out, scratch)` is the generic streaming code too:
  it pads the buffered bytes (one or two blocks), compresses them and writes
  the digest.

Both are the generic code with SHA-256's sizes, length field and digest
(`params`), calling `vg_sha256_compress` (`Impl.Sha256.X86.compress`) with
`scratch[0..112)` as its scratch space.
-/

@[expose] public section

namespace VG.Impl.Sha256.X86.Stream

open VG.X86
open VG.Impl.Sha256.X86 (at_ compress)

/-- Stores the initial hash value `iv`. -/
def initWith (iv : Spec.Sha256.HashValue) : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .esp 4))])
    (.block ((List.range 8).flatMap fun k =>
      [.mov .ecx (.imm iv[k]!), .store (at_ .eax (4 * k)) .ecx]))

/-- `vg_sha256_init`. -/
def init : Prog isa := initWith Spec.Sha256.H0

/-- `vg_sha224_init`. -/
def init224 : Prog isa := initWith Spec.Sha256.H0_224

/-! ## `update`

The generic streaming code (`Impl/MdStream/X86.lean`). -/

/-- SHA-256's sizes, length field and digest in the generic streaming code. -/
def params : MdStream.X86.Params where
  N := 32
  B := 64
  L := 8
  so := 112
  len := MdStream.X86.len64 88 true
  out := MdStream.X86.out32 8 true

def update : Prog isa := MdStream.X86.update params "vg_sha256_compress" compress

/-- SHA-224 outputs the first 28 bytes of the final hash value: `params`
with a digest of 7 words. -/
def params224 : MdStream.X86.Params := { params with out := MdStream.X86.out32 7 true }

/-- SHA-224's `finalize`, writing its digest, with the compression function
`name`/`code`. -/
def finalize224 (name : String) (code : Prog isa) : Prog isa := MdStream.X86.finalize params224 name code

/-- `finalize`: the generic streaming code. -/
def finalize : Prog isa := MdStream.X86.finalize params "vg_sha256_compress" compress

end VG.Impl.Sha256.X86.Stream
