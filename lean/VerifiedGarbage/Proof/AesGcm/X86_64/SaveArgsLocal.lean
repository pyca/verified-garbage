module

public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.AesGcm.SealBuffers
import VerifiedGarbage.Proof.Gcm.X86_64.PrepareScrub
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.AesGcm.X86_64.Flag
import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract

/-! # AES-GCM on x86-64: the prepared functions' conditions read only their buffers

Untrusted: everything here is checked by Lean. The functions of AES-GCM with
arguments on the stack save `rbp` in a frame that copies them
(`Impl.Save.X86_64.withSaveArgs`), which needs their contracts' pre- and
postconditions and leaks to read the memory on entry only within their
buffers: the key context (the 1032 bytes of a prepared one), the nonce, the
additional data, the data and the tag, or the streaming state.
-/

-- separate module: `Leaves` is slow to build, and these lemmas change rarely

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.SaveArgsLocal

open VG VG.X86_64 VG.X86_64.Scrub VG.Spec.Gcm
open VG.Proof.AesGcm (agree_of bytesAt_congr streamRepr_congr)
open VG.Proof.Gcm.X86_64.PrepareScrub (preparedRepr_of powerCount_of)

/-- Two memories that agree on `N` bytes at `p` agree, the other way, on its
first `n`. -/
theorem agreeBack {m₁ m₂ : Mem} {p : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨p, N⟩ a 1 → m₁ a = m₂ a) (hn : n ≤ N) :
    ∀ a, Region.Contains ⟨p, n⟩ a 1 → m₂ a = m₁ a := fun a ha => by
  refine (h a ?_).symm
  simp only [Region.Contains] at ha ⊢
  omega

theorem flagLeakA_of {m₁ m₂ : Mem} {p : Addr} {N : Nat}
    (h : ∀ a, Region.Contains ⟨p, N⟩ a 1 → m₁ a = m₂ a) (hn : 1032 ≤ N) :
    flagLeak m₂ p = flagLeak m₁ p := by
  simp only [Spec.Gcm.flagLeak, powerCount_of h hn]

theorem keyRoundsA_of {m₁ m₂ : Mem} {p : Addr} {N : Nat} {rounds : Nat} {key : List Byte}
    (h : ∀ a, Region.Contains ⟨p, N⟩ a 1 → m₁ a = m₂ a) (hn : 256 ≤ N)
    (hk : KeyRounds m₂ p rounds key) : KeyRounds m₁ p rounds key :=
  SealBuffers.keyRounds_local (agreeBack h hn) hk

theorem bytesAtA_of {m₁ m₂ : Mem} {p : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨p, n⟩ a 1 → m₁ a = m₂ a) :
    Spec.Aes.bytesAt m₂ p n = Spec.Aes.bytesAt m₁ p n :=
  bytesAt_congr (agree_of h)

/-! ## `open_prepared` -/

theorem openPreparedPre_localA : PreLocalA (openPreparedSig) (openPreparedPre 64) := by
  refine PreLocalA.of ?_
  intro vs m₁ m₂ hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 9) hlen
  replace hlen := Nat.succ.inj hlen
  iterate 9
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPreparedPre 64) _ m₁ at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPreparedPre 64) _ m₂
  dsimp only [Curry.apply, openPreparedPre, ArgWord.ofRaw, IntTy.bits] at h ⊢
  exact ⟨h.1, preparedRepr_of hb.1 (by decide) h.2⟩

theorem openPreparedPost_localA : PostLocalA (openPreparedSig) (openPost 64) := by
  refine PostLocalA.of ?_
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 9) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPost 64) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPost 64) _ m₂ m' r
  dsimp only [Curry.apply, openPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
  simp only [BitVec.setWidth_eq] at h ⊢
  intro key hk
  rw [bytesAtA_of hb.2.1, bytesAtA_of hb.2.2.1, bytesAtA_of hb.2.2.2.1, bytesAtA_of hb.2.2.2.2]
  exact h key (keyRoundsA_of hb.1 (by decide) hk)

theorem openPreparedLeak_localA : Sig.LeakLocalL 64 (openPreparedSig) (some (openPreparedLeak 64)) := by
  refine Sig.LeakLocal.toL ?_
  intro vs m₁ m₂ hlen hb
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 9) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPreparedLeak 64) _ m₁ =
    Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
      ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openPreparedLeak 64) _ m₂
  dsimp only [Curry.apply, openPreparedLeak, Spec.Gcm.openLeak, ArgWord.ofRaw, IntTy.bits]
  simp only [BitVec.setWidth_eq]
  have hc : ∀ a, Region.Contains ⟨ctx, 256⟩ a 1 → m₂ a = m₁ a := agreeBack hb.1 (by decide)
  rw [flagLeakA_of hb.1 (by decide), ctxH_congr (agree_of (fun a ha => (hc a ha).symm)),
    bytesAtA_of hb.2.1, bytesAtA_of hb.2.2.1, bytesAtA_of hb.2.2.2.1, bytesAtA_of hb.2.2.2.2]
  by_cases hr : rd.toNat = 10 ∨ rd.toNat = 12 ∨ rd.toNat = 14
  · simp only [ctxCiph_congr (le15 hr) (agree_of (fun a ha => (hc a ha).symm))]
  · simp only [hr, not_false_eq_true, ↓reduceIte]

/-! ## The streams on a prepared key context -/

theorem streamCryptPreparedPre_localA : PreLocalA (streamCryptPreparedSig) (streamCryptPreparedPre 64) := by
  refine PreLocalA.of ?_
  intro vs m₁ m₂ hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [streamCryptPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamCryptPreparedPre 64) _ m₁ at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamCryptPreparedPre 64) _ m₂
  dsimp only [Curry.apply, streamCryptPreparedPre, ArgWord.ofRaw, IntTy.bits] at h ⊢
  exact ⟨h.1, preparedRepr_of hb.1 (by decide) h.2⟩

theorem streamEncryptPreparedPost_localA : PostLocalA (streamCryptPreparedSig) (streamEncryptPost 64) := by
  refine PostLocalA.of ?_
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [streamCryptPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamEncryptPost 64) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamEncryptPost 64) _ m₂ m' r
  dsimp only [Curry.apply, streamEncryptPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
  simp only [BitVec.setWidth_eq] at h ⊢
  intro key hk iv a p hr
  rw [bytesAtA_of hb.2.2]
  exact h key (keyRoundsA_of hb.1 (by decide) hk) iv a p
    (streamRepr_congr (agree_of (agreeBack hb.2.1 (Nat.le_refl _))) hr)

theorem streamDecryptPreparedPost_localA : PostLocalA (streamCryptPreparedSig) (streamDecryptPost 64) := by
  refine PostLocalA.of ?_
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [streamCryptPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamDecryptPost 64) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamDecryptPost 64) _ m₂ m' r
  dsimp only [Curry.apply, streamDecryptPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
  simp only [BitVec.setWidth_eq] at h ⊢
  intro key hk iv a c hr
  rw [bytesAtA_of hb.2.2]
  exact h key (keyRoundsA_of hb.1 (by decide) hk) iv a c
    (streamRepr_congr (agree_of (agreeBack hb.2.1 (Nat.le_refl _))) hr)

theorem streamCryptPreparedLeak_localA :
    Sig.LeakLocalL 64 (streamCryptPreparedSig) (some (streamCryptPreparedLeak 64)) := by
  refine Sig.LeakLocal.toL ?_
  intro vs m₁ m₂ hlen hb
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨data, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [streamCryptPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamCryptPreparedLeak 64) _ m₁ =
    Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamCryptPreparedLeak 64) _ m₂
  dsimp only [Curry.apply, streamCryptPreparedLeak, ArgWord.ofRaw, IntTy.bits]
  rw [flagLeakA_of hb.1 (by decide)]

/-! ## `stream_verify` -/

theorem streamVerifyPost_localA : PostLocalA streamVerifySig (streamVerifyPost 64) := by
  refine PostLocalA.of ?_
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tgl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [streamVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamVerifyPost 64) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 64,
    ArgWord.addr, ArgWord.int 64] (streamVerifyPost 64) _ m₂ m' r
  dsimp only [Curry.apply, streamVerifyPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
  simp only [BitVec.setWidth_eq] at h ⊢
  intro key hk iv a c hr
  rw [bytesAtA_of hb.2.2]
  exact h key (keyRoundsA_of hb.1 (by decide) hk) iv a c
    (streamRepr_congr (agree_of (agreeBack hb.2.1 (Nat.le_refl _))) hr)

/-! ## `open_to_prepared` -/

theorem openToPreparedPre_localA : PreLocalA (openToPreparedSig) (openToPreparedPre 64) := by
  refine PreLocalA.of ?_
  intro vs m₁ m₂ hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 11) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨src, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dst, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openToPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPreparedPre 64) _ m₁ at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPreparedPre 64) _ m₂
  dsimp only [Curry.apply, openToPreparedPre, ArgWord.ofRaw, IntTy.bits] at h ⊢
  exact ⟨h.1, h.2.1, preparedRepr_of hb.1 (by decide) h.2.2⟩

theorem openToPreparedPost_localA : PostLocalA (openToPreparedSig) (openToPost 64) := by
  refine PostLocalA.of ?_
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 11) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨src, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dst, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openToPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPost 64) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPost 64) _ m₂ m' r
  dsimp only [Curry.apply, openToPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
  simp only [BitVec.setWidth_eq] at h ⊢
  intro key hk
  rw [bytesAtA_of hb.2.1, bytesAtA_of hb.2.2.1, bytesAtA_of hb.2.2.2.1, bytesAtA_of hb.2.2.2.2.2]
  exact h key (keyRoundsA_of hb.1 (by decide) hk)

theorem openToPreparedLeak_localA :
    Sig.LeakLocalL 64 (openToPreparedSig) (some (openToPreparedLeak 64)) := by
  refine Sig.LeakLocal.toL ?_
  intro vs m₁ m₂ hlen hb
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 11) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨src, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dst, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openToPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPreparedLeak 64) _ m₁ = Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
    ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64] (openToPreparedLeak 64) _ m₂
  dsimp only [Curry.apply, openToPreparedLeak, openToLeak, ArgWord.ofRaw, IntTy.bits]
  simp only [BitVec.setWidth_eq]
  have hc : ∀ a, Region.Contains ⟨ctx, 256⟩ a 1 → m₂ a = m₁ a := agreeBack hb.1 (by decide)
  rw [flagLeakA_of hb.1 (by decide), ctxH_congr (agree_of (fun a ha => (hc a ha).symm)),
    bytesAtA_of hb.2.1, bytesAtA_of hb.2.2.1, bytesAtA_of hb.2.2.2.1, bytesAtA_of hb.2.2.2.2.2]
  by_cases hr : rd.toNat = 10 ∨ rd.toNat = 12 ∨ rd.toNat = 14
  · simp only [ctxCiph_congr (le15 hr) (agree_of (fun a ha => (hc a ha).symm))]
  · simp only [hr, not_false_eq_true, ↓reduceIte]

/-! ## States that meet the preconditions at the frames' stacks -/

theorem open_satA : ∃ s, (Spec.Gcm.openPreparedContract X86_64.abi 2680).pre s := by
  refine ⟨Flag.openSatF, ?_⟩
  sig_pre [Spec.Gcm.openPreparedContract, Spec.Gcm.openPreparedSig, Spec.Gcm.openPreparedPre, Spec.Gcm.PreparedRepr,
    X86_64.abi, X86_64.argRegs, Flag.openSatF, openFrameSat, openSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))

theorem streamEncrypt_satA : ∃ s, (Spec.Gcm.streamEncryptPreparedContract X86_64.abi 2640).pre s := by
  refine ⟨Flag.crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamEncryptPreparedContract, Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamCryptPreparedPre,
    Spec.Gcm.PreparedRepr, X86_64.abi, X86_64.argRegs, Flag.crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))

theorem streamDecrypt_satA : ∃ s, (Spec.Gcm.streamDecryptPreparedContract X86_64.abi 2640).pre s := by
  refine ⟨Flag.crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamDecryptPreparedContract, Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamCryptPreparedPre,
    Spec.Gcm.PreparedRepr, X86_64.abi, X86_64.argRegs, Flag.crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))

theorem openTo_satA : ∃ s, (Spec.Gcm.openToPreparedContract X86_64.abi 2840).pre s := by
  refine ⟨Flag.toSatF, ?_⟩
  sig_pre [Spec.Gcm.openToPreparedContract, Spec.Gcm.openToPreparedSig, Spec.Gcm.openToPreparedPre,
    Spec.Gcm.PreparedRepr, OpenTo.stackArgs_six, List.append_eq, stackArg, stackArgAddr, Mem.readW, Mem.read,
    X86_64.abi, X86_64.argRegs, Flag.toSatF, OpenTo.toSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false])
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false])
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false])))

theorem streamVerify_satA (n : Nat) (hn : n ≤ 2624) : ∃ s, (Spec.Gcm.streamVerifyContract X86_64.abi n).pre s := by
  have h : ∃ s, (Spec.Gcm.streamVerifyContract X86_64.abi 2624).pre s := by
    implies_sat [Spec.Gcm.streamVerifyContract, Spec.Gcm.streamVerifySig, Spec.Gcm.streamVerifyPre,
      Spec.Gcm.streamVerifyPost, X86_64.abi, X86_64.argRegs] [verFrameSat, verSat] using verFrameSat
  unfold Spec.Gcm.streamVerifyContract at h ⊢
  exact X86_64.sat_anti hn h

/-! ## What the frames need of each function -/

theorem open_saveFacts : SaveArgsFacts Spec.Gcm.openPreparedApi 2632 40 where
  uniform := ⟨_, _, _, fun _ => rfl, openPreparedPre_localA, openPreparedPost_localA, openPreparedLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Gcm.openPreparedSig.words 64).length ∧ 0 < nStack Spec.Gcm.openPreparedSig)
  frame := (by decide : 8 * nStack Spec.Gcm.openPreparedSig + 8 ≤ 40 ∧ 40 < 4096 ∧ 40 % 16 = 8)
  sat := open_satA

theorem streamEncrypt_saveFacts : SaveArgsFacts Spec.Gcm.streamEncryptPreparedApi 2608 24 where
  uniform := ⟨_, _, _, fun _ => rfl, streamCryptPreparedPre_localA, streamEncryptPreparedPost_localA,
    streamCryptPreparedLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Gcm.streamCryptPreparedSig.words 64).length ∧
    0 < nStack Spec.Gcm.streamCryptPreparedSig)
  frame := (by decide : 8 * nStack Spec.Gcm.streamCryptPreparedSig + 8 ≤ 24 ∧ 24 < 4096 ∧ 24 % 16 = 8)
  sat := streamEncrypt_satA

theorem streamDecrypt_saveFacts : SaveArgsFacts Spec.Gcm.streamDecryptPreparedApi 2608 24 where
  uniform := ⟨_, _, _, fun _ => rfl, streamCryptPreparedPre_localA, streamDecryptPreparedPost_localA,
    streamCryptPreparedLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Gcm.streamCryptPreparedSig.words 64).length ∧
    0 < nStack Spec.Gcm.streamCryptPreparedSig)
  frame := (by decide : 8 * nStack Spec.Gcm.streamCryptPreparedSig + 8 ≤ 24 ∧ 24 < 4096 ∧ 24 % 16 = 8)
  sat := streamDecrypt_satA

theorem openTo_saveFacts : SaveArgsFacts Spec.Gcm.openToPreparedApi 2776 56 where
  uniform := ⟨_, _, _, fun _ => rfl, openToPreparedPre_localA, openToPreparedPost_localA, openToPreparedLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Gcm.openToPreparedSig.words 64).length ∧ 0 < nStack Spec.Gcm.openToPreparedSig)
  frame := (by decide : 8 * nStack Spec.Gcm.openToPreparedSig + 8 ≤ 56 ∧ 56 < 4096 ∧ 56 % 16 = 8)
  sat := openTo_satA

theorem streamVerify_saveFacts (n : Nat) (hn : n ≤ 2592) : SaveArgsFacts Spec.Gcm.streamVerifyApi n 24 where
  uniform := ⟨_, _, none, fun _ => rfl, PreLocalA.of (Proof.AesGcm.streamVerifyPre_local 64),
    streamVerifyPost_localA, trivial⟩
  args := (by decide : 6 ≤ (Spec.Gcm.streamVerifySig.words 64).length ∧ 0 < nStack Spec.Gcm.streamVerifySig)
  frame := (by decide : 8 * nStack Spec.Gcm.streamVerifySig + 8 ≤ 24 ∧ 24 < 4096 ∧ 24 % 16 = 8)
  sat := streamVerify_satA _ (by omega)

end VG.Proof.AesGcm.X86_64.SaveArgsLocal
