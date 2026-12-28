module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.EncodeHash
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.EncodeChecks
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Framework.X86.Taint
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.RsaPkcs1Sig.Verify

/-! # Complete byte-string correctness of the i686 EMSA encoder -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86
open VG VG.X86 VG.Proof.Mont.X86 VG.Proof.Bignum.X86
open VG.Impl.RsaPkcs1Sig.X86 Spec.RsaPkcs1Sig

theorem encodeBody_ok {s0 : State} {x : BitVec 32} {k : Nat} (pre : EPre s0 x k) :
    WP isa encodeBody s0 (EPost s0 x k) := by
  unfold encodeBody
  refine WP.seq (dispatch_ok (fun _ h => lens h) noLens x pre.hash hashes 0 (by decide) ?_ ?_
    s0 ⟨rfl, rfl, rfl, rfl⟩)
  · intro j hj eq s same
    have id : Hash.ofId x.toNat = some hashes[j] := by
      rw [eq, Nat.zero_add, ofId_hashes j hj]
    refine WP.mono (lens_ok hashes[j] s) fun s1 ⟨m1, l1, info, len⟩ => ?_
    exact checked_ok pre hashes[j] id ((same.keeps _).trans l1) (m1.trans same.2.1) info
      (by rw [len, ← congrFun same.1 .eax])
  · intro absent s same
    have large : hashes.length ≤ x.toNat := by
      by_contra no
      have member : x.toNat < hashes.length := by omega_using [no]
      exact absent _ member (by omega_using [])
    refine WP.mono (noLens_ok s) fun s1 ⟨m1, l1, info⟩ => ?_
    exact unchecked_ok pre (ofId_ge large) ((same.keeps _).trans l1) (m1.trans same.2.1) info

theorem EPre.callEntry {s : State} {x : BitVec 32} {k : Nat} (pre : EPre s x k) :
    EPre s.callEntry x k := by
  have dx : s.callEntry.gpr .edx = s.gpr .edx := State.callEntry_gpr s (by decide)
  have cx : s.callEntry.gpr .ecx = s.gpr .ecx := State.callEntry_gpr s (by decide)
  have di : s.callEntry.gpr .edi = s.gpr .edi := State.callEntry_gpr s (by decide)
  have si : s.callEntry.gpr .esi = s.gpr .esi := State.callEntry_gpr s (by decide)
  have bp : s.callEntry.gpr .eax = s.gpr .eax := State.callEntry_gpr s (by decide)
  obtain ⟨hash, length, bound, ⟨fit, writable⟩, ⟨dfit, readable, separate⟩⟩ := pre
  refine ⟨by rw [dx]; exact hash, by rw [cx]; exact length, bound,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [di]; exact fit
  · rw [di, State.callEntry_wr]; exact writable
  · rw [si, bp]; exact dfit
  · rw [si, bp, State.callEntry_rd, State.callEntry_wr]; exact readable
  · rw [si, bp, di]; exact separate

theorem encodeId_length {x : BitVec 32} {H em : List Byte} {k : Nat}
    (h : encodeId x H k = some em) : em.length = k := by
  unfold encodeId at h
  cases hh : Spec.RsaPkcs1Sig.Hash.ofId x.toNat with
  | none => simp [hh] at h
  | some hv => simp only [hh, Option.bind_some] at h; exact encode_length h

/-- The encoder as the function `vg_rsa_pkcs1_encode`: its result is
`encodeBody`'s from the state the call enters, whose return address is the
only other word it writes. -/
theorem encode_ok {s : State} {x : BitVec 32} {k : Nat} (pre : EPre s x k)
    (sep : (⟨(s.gpr .esp - 4).setWidth 64, 4⟩ : Region).Disjoint ⟨byteAddr (s.gpr .edi), k⟩) :
    WP isa VG.Impl.RsaPkcs1Sig.X86.encode s fun t => Keeps clob s t ∧
      EOut s.callEntry t (encodeId x
        (Spec.Rsa.bytesAt s.callEntry.mem (byteAddr (s.gpr .esi)) (s.gpr .eax).toNat) k) := by
  unfold VG.Impl.RsaPkcs1Sig.X86.encode
  refine WP.callBody (WP.mono (encodeBody_ok pre.callEntry) fun u ⟨K, out⟩ => ?_)
  have esi : s.callEntry.gpr .esi = s.gpr .esi := State.callEntry_gpr s (by decide)
  have ebp : s.callEntry.gpr .eax = s.gpr .eax := State.callEntry_gpr s (by decide)
  have edi : s.callEntry.gpr .edi = s.gpr .edi := State.callEntry_gpr s (by decide)
  rw [esi, ebp] at out
  have F : Frame [⟨byteAddr (s.gpr .edi), k⟩] s.callEntry.mem u.mem := by
    revert out
    cases result : encodeId x (Spec.Rsa.bytesAt s.callEntry.mem (byteAddr (s.gpr .esi)) (s.gpr .eax).toNat) k with
    | none => intro out; rw [out.2]; exact Frame.refl _ _
    | some em =>
      intro out
      rw [out.2, edi]
      exact WriteBytes.writeBytes_frame _ _ _ (by rw [encodeId_length result]; exact Region.contains_self _ _)
  have sp : u.gpr .esp = s.gpr .esp - 4 := by
    rw [K.1 .esp (by decide), State.callEntry_esp]
  refine ⟨sp, ?_, ?_, ?_⟩
  · rw [F.readW (r := ⟨(s.gpr .esp - 4).setWidth 64, 4⟩) (Region.contains_self _ _)
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact sep) (by decide),
      State.callEntry_mem, Mem.readW_writeW_self32]
  · refine ⟨fun r hr => ?_, by rw [RegUpd.rd_setReg, K.2.1, State.callEntry_rd],
      by rw [RegUpd.wr_setReg, K.2.2, State.callEntry_wr]⟩
    by_cases e : r = .esp
    · subst e; exact RegUpd.gpr_setReg_self _ _ _
    · rw [RegUpd.gpr_setReg_of_ne _ _ e, K.1 r hr, State.callEntry_gpr s e]
  · revert out
    cases encodeId x (Spec.Rsa.bytesAt s.callEntry.mem (byteAddr (s.gpr .esi)) (s.gpr .eax).toNat) k with
    | none =>
      intro out
      exact ⟨by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact out.1,
        by rw [RegUpd.mem_setReg]; exact out.2⟩
    | some em =>
      intro out
      exact ⟨by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact out.1,
        by rw [RegUpd.mem_setReg]; exact out.2⟩

end VG.Proof.RsaPkcs1Sig.X86
