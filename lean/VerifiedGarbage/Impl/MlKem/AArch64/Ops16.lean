module

import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Impl.MlKem.AArch64.AddSubW
public import VerifiedGarbage.Impl.MlKem.AArch64.DotW
public import VerifiedGarbage.Impl.MlKem.AArch64.VecCodec
public import VerifiedGarbage.Impl.MlKem.AArch64.Top

/-! # AArch64 ML-KEM with 16-bit coefficients: the operations on `scratch`

The sums, conversions, codecs and dot products of polynomials stored with 16 bits in the first
512 bytes of each 544-byte slot of `scratch`, which `Kem16` and the decryption of
`Optimized.decryptM` use. -/

@[expose] public section
namespace VG.Impl.MlKem.AArch64.Kem16
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM

/-- `f ← f + g`, both stored with 16 bits in `scratch`. -/
def addWAt (f g : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 .x27 f ++ ptrTo .x1 .x27 g)) AddSubW.addW

/-- The name of the function `VecCodec.addCompress d`. -/
def addCompressName : Nat → String
  | 4 => "vg_mlkem_add_compress4"
  | 5 => "vg_mlkem_add_compress5"
  | 10 => "vg_mlkem_add_compress10"
  | _ => "vg_mlkem_add_compress11"

/-- The name of the function `VecCodec.decompress d`. -/
def decompressName : Nat → String
  | 1 => "vg_mlkem_decompress1"
  | 4 => "vg_mlkem_decompress4"
  | 5 => "vg_mlkem_decompress5"
  | 10 => "vg_mlkem_decompress10"
  | _ => "vg_mlkem_decompress11"

/-- `ByteEncode_d(Compress_d(f + g))` of two polynomials stored with 16 bits in `scratch`, into
`b + o`. -/
def addCeAt (f g d : Nat) (b : Reg) (o : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 .x27 f ++ (ptrTo .x1 .x27 g ++ ptrTo .x2 b o)))
    (.call (addCompressName d) (VecCodec.addCompress d).code)

/-- `ByteEncode₁(Compress₁(f - g))`, as `addCeAt`. -/
def subCe1At (f g : Nat) (b : Reg) (o : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 .x27 f ++ (ptrTo .x1 .x27 g ++ ptrTo .x2 b o)))
    (.call "vg_mlkem_sub_compress1" VecCodec.subCompress1.code)

/-- `Decompress_d(ByteDecode_d(B))` of the bytes at `b + o` into `off`, with 16 bits. -/
def ddWAt (b : Reg) (o d off : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 b o ++ ptrTo .x1 .x27 off)) (.call (decompressName d) (VecCodec.decompress d).code)

/-- `ByteDecode₁₂` of the 384 bytes at `b + o` into `off`, with 16 bits. -/
def dec12WAt (b : Reg) (o off : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 b o ++ ptrTo .x1 .x27 off)) (.call "vg_mlkem_decode12" VecCodec.decode12.code)

/-- `ByteEncode₁₂` of the polynomial at `off`, stored with 16 bits, into `b + o`. -/
def enc12WAt (off : Nat) (b : Reg) (o : Nat) : Prog isa :=
  .seq (.block (ptrTo .x0 .x27 off ++ ptrTo .x1 b o)) (.call "vg_mlkem_encode12" VecCodec.encode12.code)

/-- `enc12WAt off`, into `o` bytes past the pointer kept at `slot` of `scratch`. -/
def enc12WArg (off slot o : Nat) : Prog isa :=
  .seq (.block [.ldr .x .x1 .x27 slot]) (.seq (.block (ptrTo .x0 .x27 off ++ ptrTo .x1 .x1 o))
    (.call "vg_mlkem_encode12" VecCodec.encode12.code))

/-- The fused dot product into `out`, of terms in `scratch`. -/
def dotAt (out : Nat) (terms : List (Nat × Nat)) : Prog isa := DotW.dotW .x27 .x27 .x27 out terms

end VG.Impl.MlKem.AArch64.Kem16
