module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Impls
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeCT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeSide
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsCT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsLeavesSide
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shared

/-! # The implementations of `SlhDsaThash4` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaThash4.X86_64

open VG.Impl.SlhDsa.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64
open VG.Spec.SlhDsa (shake_128s shake_128f shake_256s)

open VG.Impl.SlhDsa.X86_64.Shared (t4Name)

/-- The parameter sets with outputs of 16 bytes, over the `thash4` `T`, each
chain of WOTS⁺ in one of its four lanes. -/
def seq128s (T : Thash4Impl .shake 16) : ShakeImpl shake_128s :=
  ⟨T, "vg_slhdsa_wots4_n16", Wots.wotsLeaves4 ⟨16, 35⟩ (t4Name 16 T.sfx) T.code,
    Wots4.wotsFn (KeyGen.Shake6.sz (.inl rfl)) T _, WotsShake.side_seq16 T.side _,
    "vg_slhdsa_forsleaves_128s", Fors.leaves ⟨16, 35⟩ 12 (t4Name 16 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_128s) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_128s T.side _⟩

@[inherit_doc seq128s] def seq128f (T : Thash4Impl .shake 16) : ShakeImpl shake_128f :=
  ⟨T, "vg_slhdsa_wots4_n16", Wots.wotsLeaves4 ⟨16, 35⟩ (t4Name 16 T.sfx) T.code,
    Wots4.wotsFn (KeyGen.Shake6.sz (.inr (.inl rfl))) T _, WotsShake.side_seq16 T.side _,
    "vg_slhdsa_forsleaves_128f", Fors.leaves ⟨16, 35⟩ 6 (t4Name 16 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_128f) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_128f T.side _⟩

/-- As `seq128s`, for outputs of 32 bytes. -/
def seq256s (T : Thash4Impl .shake 32) : ShakeImpl shake_256s :=
  ⟨T, "vg_slhdsa_wots4_n32", Wots.wotsLeaves4 ⟨32, 67⟩ (t4Name 32 T.sfx) T.code,
    Wots4.wotsFn (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) T _, WotsShake.side_seq32 T.side _,
    "vg_slhdsa_forsleaves_256s", Fors.leaves ⟨32, 67⟩ 14 (t4Name 32 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_256s) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_256s T.side _⟩

/-- The parameter sets with outputs of 16 bytes, over the `thash4` `T`, with
the chains of WOTS⁺ 8 at a time with AVX-512. -/
def wide128s (T : Thash4Impl .shake 16) (h : T.level = .evex) : ShakeImpl shake_128s :=
  ⟨T, "vg_slhdsa_shake_wots8_n16", WotsShake.wotsLeaves8 ⟨16, 35⟩ (t4Name 16 T.sfx) T.code,
    WotsShake.wotsFn (KeyGen.Shake6.sz (.inl rfl)) rfl WotsShake.group16 T _, (by
      have := T.side; rw [h] at this ⊢; exact WotsShake.side16 this _),
    "vg_slhdsa_forsleaves_128s", Fors.leaves ⟨16, 35⟩ 12 (t4Name 16 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_128s) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_128s T.side _⟩

@[inherit_doc wide128s] def wide128f (T : Thash4Impl .shake 16) (h : T.level = .evex) : ShakeImpl shake_128f :=
  ⟨T, "vg_slhdsa_shake_wots8_n16", WotsShake.wotsLeaves8 ⟨16, 35⟩ (t4Name 16 T.sfx) T.code,
    WotsShake.wotsFn (KeyGen.Shake6.sz (.inr (.inl rfl))) rfl WotsShake.group16 T _, (by
      have := T.side; rw [h] at this ⊢; exact WotsShake.side16 this _),
    "vg_slhdsa_forsleaves_128f", Fors.leaves ⟨16, 35⟩ 6 (t4Name 16 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_128f) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_128f T.side _⟩

/-- As `wide128s`, for outputs of 32 bytes. -/
def wide256s (T : Thash4Impl .shake 32) (h : T.level = .evex) : ShakeImpl shake_256s :=
  ⟨T, "vg_slhdsa_shake_wots8_n32", WotsShake.wotsLeaves8 ⟨32, 67⟩ (t4Name 32 T.sfx) T.code,
    WotsShake.wotsFn (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) rfl WotsShake.group32 T _, (by
      have := T.side; rw [h] at this ⊢; exact WotsShake.side32 this _),
    "vg_slhdsa_forsleaves_256s", Fors.leaves ⟨32, 67⟩ 14 (t4Name 32 T.sfx) T.code,
    Proof.SlhDsa.X86_64.Fors.leavesFn (p := shake_256s) ⟨FamOk.shake rfl, by decide⟩ T _,
    Proof.SlhDsa.X86_64.Fors.side_256s T.side _⟩

/-- Every implementation of SLH-DSA-SHAKE-128s, best first: each function
generic over them is emitted with each (the registration files that import
this), and its dispatcher tries them in this order. -/
def variants128s : List (ShakeImpl shake_128s) := [wide128s avx512vl_16 rfl, seq128s avx2_16, seq128s base16]

/-- Of SLH-DSA-SHAKE-128f, best first. -/
def variants128f : List (ShakeImpl shake_128f) := [wide128f avx512vl_16 rfl, seq128f avx2_16, seq128f base16]

/-- Of SLH-DSA-SHAKE-256s, best first. -/
def variants256s : List (ShakeImpl shake_256s) := [wide256s avx512vl_32 rfl, seq256s avx2_32, seq256s base32]

end VG.Proof.Variants.SlhDsaThash4.X86_64
