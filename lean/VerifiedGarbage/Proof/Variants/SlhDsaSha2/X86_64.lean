module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2CT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Side
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Variants.Sha256Compress.X86_64

/-! # The implementations of `SlhDsaSha2` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaSha2.X86_64

open VG.Impl.SlhDsa.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64
open VG.X86_64.Scrub (calleeSide_mono)

/-- The hashes with the scalar compression function, each chain of WOTS⁺ in
one of four lanes, a lane at a time. -/
def base : Sha2Impl :=
  ⟨"", .sse, Thash4Sha2.base16, Thash4Sha2.base16.side, "",
    fun name => Wots.wotsLeaves4 ⟨16, 35⟩ name Thash4Sha2.base16.code,
    fun name => Wots4.wotsFn WotsSha2.sz Thash4Sha2.base16 name,
    fun name => WotsSha2.side_seq (v := .sse) Thash4Sha2.base16.side name,
    Proof.Variants.Sha256Compress.X86_64.scalar, by decide,
    Proof.Variants.Sha256Compress.X86_64.scalar.side⟩

/-- The hashes with the SHA extensions, a lane at a time. -/
def shani : Sha2Impl :=
  ⟨"_shani", .sse, Thash4Sha2.shani16, Thash4Sha2.shani16.side, "",
    fun name => Wots.wotsLeaves4 ⟨16, 35⟩ name Thash4Sha2.shani16.code,
    fun name => Wots4.wotsFn WotsSha2.sz Thash4Sha2.shani16 name,
    fun name => WotsSha2.side_seq (v := .sse) Thash4Sha2.shani16.side name,
    Proof.Variants.Sha256Compress.X86_64.shaNi, by decide,
    Proof.Variants.Sha256Compress.X86_64.shaNi.side⟩

/-- `V`, with the chains of WOTS⁺ 16 at a time with AVX-512. -/
def withAvx512 (V : Sha2Impl) (sfx : String) (h : V.level = .sse) : Sha2Impl :=
  ⟨sfx, .evex, V.T, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side, "_avx512",
    fun name => WotsSha2.avx512.wotsLeaves name V.T.code,
    fun name => Proof.SlhDsa.X86_64.WotsSha2.wotsFn Proof.SlhDsa.X86_64.WotsSha2.group_avx512 V.T name,
    fun name => WotsSha2.side_avx512 (calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side) name,
    V.C, V.hso, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.side⟩

/-- `V`, with the chains of WOTS⁺ 8 at a time with AVX2. -/
def withAvx2 (V : Sha2Impl) (sfx : String) (h : V.level = .sse) : Sha2Impl :=
  ⟨sfx, .avx, V.T, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side, "_avx2",
    fun name => WotsSha2.avx2.wotsLeaves name V.T.code,
    fun name => Proof.SlhDsa.X86_64.WotsSha2.wotsFn Proof.SlhDsa.X86_64.WotsSha2.group_avx2 V.T name,
    fun name => WotsSha2.side_avx2 (calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side) name,
    V.C, V.hso, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.side⟩

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants : List Sha2Impl :=
  [withAvx512 shani "_avx512_shani" rfl, withAvx512 base "_avx512" rfl, shani, withAvx2 base "_avx2" rfl, base]

/-- Those that verification has: it computes no leaves of WOTS⁺, so the
others would only repeat these. -/
def verifyVariants : List Sha2Impl := [shani, base]

end VG.Proof.Variants.SlhDsaSha2.X86_64
