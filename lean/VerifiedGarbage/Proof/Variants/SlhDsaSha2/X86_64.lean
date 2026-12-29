module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2CT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Side
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Seq
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Side
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Vec
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsCT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsLeavesSide
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Side
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Vec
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
    "", fun name => Fors.leaves ⟨16, 35⟩ 12 name Thash4Sha2.base16.code,
    fun name => Proof.SlhDsa.X86_64.Fors.leavesFn ⟨KeyGenSha2.famOk_128s, by decide⟩ Thash4Sha2.base16 name,
    fun name => Proof.SlhDsa.X86_64.Fors.side_128s (v := .sse) Thash4Sha2.base16.side name,
    Proof.Variants.Sha256Compress.X86_64.scalar, by decide,
    Proof.Variants.Sha256Compress.X86_64.scalar.side,
    Thash4Sha2.one16, Thash4Sha2.one16.side, "",
    fun name => Sha2.chains4 Spec.SlhDsa.sha2_128s name Thash4Sha2.base16.code,
    fun name _ h h' => VerifyChainsSha2.chains4_ok Thash4Sha2.base16 name Thash4Sha2.base16.stack_le h h',
    fun name => VerifyChainsSha2.chains4_depth (Nat.le_of_eq Thash4Sha2.seqScalar_depth) name,
    fun name => VerifyChainsSha2.side_chains4 (v := .sse) Thash4Sha2.base16.side name⟩

/-- The hashes with the SHA extensions, two lanes at a time. -/
def shani : Sha2Impl :=
  ⟨"_shani", .sse, Thash4Sha2.shani16, Thash4Sha2.shani16.side, "",
    fun name => Wots.wotsLeaves4 ⟨16, 35⟩ name Thash4Sha2.shani16.code,
    fun name => Wots4.wotsFn WotsSha2.sz Thash4Sha2.shani16 name,
    fun name => WotsSha2.side_seq (v := .sse) Thash4Sha2.shani16.side name,
    "", fun name => Fors.leaves ⟨16, 35⟩ 12 name Thash4Sha2.shani16.code,
    fun name => Proof.SlhDsa.X86_64.Fors.leavesFn ⟨KeyGenSha2.famOk_128s, by decide⟩ Thash4Sha2.shani16 name,
    fun name => Proof.SlhDsa.X86_64.Fors.side_128s (v := .sse) Thash4Sha2.shani16.side name,
    Proof.Variants.Sha256Compress.X86_64.shaNi, by decide,
    Proof.Variants.Sha256Compress.X86_64.shaNi.side,
    Thash4Sha2.oneShani16, Thash4Sha2.oneShani16.side, "",
    fun name => Sha2.chains4 Spec.SlhDsa.sha2_128s name Thash4Sha2.shani16.code,
    fun name _ h h' => VerifyChainsSha2.chains4_ok Thash4Sha2.shani16 name Thash4Sha2.shani16.stack_le h h',
    fun name => VerifyChainsSha2.chains4_depth (Nat.le_of_eq Thash4Sha2.pairShaNi_depth) name,
    fun name => VerifyChainsSha2.side_chains4 (v := .sse) Thash4Sha2.shani16.side name⟩

theorem base_depth : 1 ≤ base.T.code.depth := by
  simp only [base, Thash4Sha2.base16]; exact Nat.le_of_eq Thash4Sha2.seqScalar_depth.symm

theorem shani_depth : 1 ≤ shani.T.code.depth := by
  simp only [shani, Thash4Sha2.shani16]; exact Nat.le_of_eq Thash4Sha2.pairShaNi_depth.symm

/-- `V`, with the chains of WOTS⁺, for signing and for verifying, and the leaves of FORS 16 at a time, with AVX-512. -/
def withAvx512 (V : Sha2Impl) (sfx : String) (h : V.level = .sse) (h8 : 8 ≤ V.T.stack) (hd : 1 ≤ V.T.code.depth) : Sha2Impl :=
  ⟨sfx, .evex, V.T, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side, "_avx512",
    fun name => WotsSha2.avx512.wotsLeaves name V.T.code,
    fun name => Proof.SlhDsa.X86_64.WotsSha2.wotsFn Proof.SlhDsa.X86_64.WotsSha2.group_avx512 V.T h8 hd name,
    fun name => WotsSha2.side_avx512 (calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side) name,
    "_avx512", fun _ => WotsSha2.avx512.fleaves,
    fun _ => WotsSha2.Lvs.leavesFn WotsSha2.Lvs.lgroup_avx512 (WotsSha2.Lvs.ldepth _) V.T hd, fun _ => WotsSha2.Lvs.side_avx512,
    V.C, V.hso, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.side,
    V.T1, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t1side, "_avx512", fun _ => WotsSha2.avx512.vchains,
    fun _ _ h h' => WotsSha2.Ver.chainsOk WotsSha2.Ver.vgroup_avx512 h h' (Nat.le_succ_of_le (WotsSha2.Ver.vdepth _)),
    fun _ => WotsSha2.Ver.vdepth _, fun _ => VerifyChainsSha2.side_avx512⟩

/-- `V`, with the chains of WOTS⁺, for signing and for verifying, and the leaves of FORS 8 at a time, with AVX2. -/
def withAvx2 (V : Sha2Impl) (sfx : String) (h : V.level = .sse) (h8 : 8 ≤ V.T.stack) (hd : 1 ≤ V.T.code.depth) : Sha2Impl :=
  ⟨sfx, .avx, V.T, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side, "_avx2",
    fun name => WotsSha2.avx2.wotsLeaves name V.T.code,
    fun name => Proof.SlhDsa.X86_64.WotsSha2.wotsFn Proof.SlhDsa.X86_64.WotsSha2.group_avx2 V.T h8 hd name,
    fun name => WotsSha2.side_avx2 (calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t4side) name,
    "_avx2", fun _ => WotsSha2.avx2.fleaves,
    fun _ => WotsSha2.Lvs.leavesFn WotsSha2.Lvs.lgroup_avx2 (WotsSha2.Lvs.ldepth _) V.T hd, fun _ => WotsSha2.Lvs.side_avx2,
    V.C, V.hso, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.side,
    V.T1, calleeSide_mono (by rw [h]; decide) (Nat.le_refl _) V.t1side, "_avx2", fun _ => WotsSha2.avx2.vchains,
    fun _ _ h h' => WotsSha2.Ver.chainsOk WotsSha2.Ver.vgroup_avx2 h h' (Nat.le_succ_of_le (WotsSha2.Ver.vdepth _)),
    fun _ => WotsSha2.Ver.vdepth _, fun _ => VerifyChainsSha2.side_avx2⟩

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants : List Sha2Impl :=
  [withAvx512 shani "_avx512_shani" rfl (Nat.le_refl 8) shani_depth,
    withAvx512 base "_avx512" rfl (Nat.le_refl 8) base_depth,
    shani,
    withAvx2 base "_avx2" rfl (Nat.le_refl 8) base_depth,
    base]

end VG.Proof.Variants.SlhDsaSha2.X86_64
