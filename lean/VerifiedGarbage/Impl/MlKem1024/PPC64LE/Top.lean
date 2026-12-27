module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Top
public import VerifiedGarbage.Impl.MlKem1024.PPC64LE.Poly

/-!
# ML-KEM-1024 on PPC64LE: key generation, encapsulation, decapsulation

The functions of ML-KEM-768 (`Impl/MlKem/PPC64LE/Top.lean`) for `k = 4`,
`d_u = 11` and `d_v = 5`, which compress with
`vg_mlkem1024_compress_encode` and `vg_mlkem1024_decode_decompress` (and the
message, to and from 1 bit, with ML-KEM-768's). `scratch` holds polynomials
`0` to `16` from 1328, the working space of the callees at 18736, `c'` at
23488 and the copy of `c` at 25056: its first 26624 bytes (of 36352).

The keys and ciphertexts are laid out as FIPS 203 says: `ek` is
`ByteEncode₁₂(t̂)` (1536 bytes) then `ρ`; `dk` is `ByteEncode₁₂(ŝ)`, `ek`
(at 1536), `H(ek)` (at 3104) and `z` (at 3136); `c` is the four
`ByteEncode₁₁(Compress₁₁(u[i]))` (352 bytes each) then
`ByteEncode₅(Compress₅(v))` (at 1408).
-/

@[expose] public section

namespace VG.Impl.MlKem1024.PPC64LE

open VG.PPC64LE
open VG.Impl.MlKem.PPC64LE (KemLay)

/-- ML-KEM-1024's parameters. -/
def kl1024 : KemLay :=
  ⟨Spec.MlKem.mlKem1024, 36352, "vg_mlkem1024_compress_encode", compressEncode1024,
    "vg_mlkem1024_decode_decompress", decodeDecompress1024⟩

abbrev keygen1024 : Prog isa := kl1024.keygen
abbrev encaps1024 : Prog isa := kl1024.encaps
abbrev encapsH1024 : Prog isa := kl1024.encapsH
abbrev decaps1024 : Prog isa := kl1024.decaps

end VG.Impl.MlKem1024.PPC64LE
