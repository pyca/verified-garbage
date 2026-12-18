module

public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.AesGcm.SealBuffers
import VerifiedGarbage.Proof.Gcm.X86_64.PrepareScrub
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.AesGcm.X86_64.Flag
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract

/-! # AES-GCM on x86-64: `open_to_prepared`'s conditions read only its buffers

Untrusted: everything here is checked by Lean. `vg_aes_gcm_open_to_prepared`
saves `rbp` in a frame that copies its stack arguments
(`Impl.Save.X86_64.withSaveArgs`), which needs its contract's pre- and
postcondition and leak to read the memory on entry only within its buffers:
the key context (the 1032 bytes of a prepared one), the nonce, the
additional data, the data and the tag. (The other functions of AES-GCM with
arguments on the stack copy them once, in the frame of their working space
below the saved `rbp`: `Verified.saveArgScratch`.)
-/

-- separate module: `Leaves` is slow to build, and these lemmas change rarely

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.SaveArgsLocal

open VG VG.X86_64 VG.X86_64.Scrub VG.Spec.Gcm
open VG.Proof.AesGcm (agree_of bytesAt_congr)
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

/-! ## A state that meets the precondition at the frames' stack -/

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

/-! ## What the frames need of the function -/

theorem openTo_saveFacts : SaveArgsFacts Spec.Gcm.openToPreparedApi 2776 56 where
  uniform := ⟨_, _, _, fun _ => rfl, openToPreparedPre_localA, openToPreparedPost_localA, openToPreparedLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Gcm.openToPreparedSig.words 64).length ∧ 0 < nStack Spec.Gcm.openToPreparedSig)
  frame := (by decide : 8 * nStack Spec.Gcm.openToPreparedSig + 8 ≤ 56 ∧ 56 < 4096 ∧ 56 % 16 = 8)
  sat := openTo_satA

end VG.Proof.AesGcm.X86_64.SaveArgsLocal
