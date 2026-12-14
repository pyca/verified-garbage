module

public import VerifiedGarbage.Impl.MdStream.PPC64LE

/-!
# The SHA-512 family on PPC64LE, as Merkle–Damgård hash functions

The parameters of the generic Merkle–Damgård code (`Impl/MdStream/PPC64LE.lean`)
for SHA-512 (`mdParams`), SHA-384 (`mdParams384`), SHA-512/256
(`mdParams512_256`) and SHA-512/224 (`mdParams512_224`): a digest of the
first 8, 6 or 4 words of the hash value, or the first 3 and the high half of
the fourth (`outHi`), with the compression function `vg_sha512_compress`,
which uses 176 bytes of scratch space. The streaming functions
(`Stream.lean`) and PBKDF2's iteration (`Impl/Pbkdf2/PPC64LE.lean`) are
built from them.
-/

@[expose] public section

namespace VG.Impl.Sha512.PPC64LE

open VG.PPC64LE

/-- The high half of word `k` (at offset `8 k + 4`, little-endian) to `out`,
big-endian: the last 4 bytes of SHA-512/224's digest, for `k = 3`. -/
def outHi (k : Nat) : List Instr :=
  [.load .w .r8 .r26 (8 * k + 4), .li .r11 (8 * k), .storeRev .w .r8 .r28 .r11]

def mdParams : MdStream.PPC64LE.Params where
  N := 64
  B := 128
  L := 16
  so := 176
  len := MdStream.PPC64LE.len128 176
  out := MdStream.PPC64LE.out64 8

def mdParams384 : MdStream.PPC64LE.Params := { mdParams with out := MdStream.PPC64LE.out64 6 }

def mdParams512_256 : MdStream.PPC64LE.Params := { mdParams with out := MdStream.PPC64LE.out64 4 }

def mdParams512_224 : MdStream.PPC64LE.Params :=
  { mdParams with out := MdStream.PPC64LE.out64 3 ++ outHi 3 }

end VG.Impl.Sha512.PPC64LE
