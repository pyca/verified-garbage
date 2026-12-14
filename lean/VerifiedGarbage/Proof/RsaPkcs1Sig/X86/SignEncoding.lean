module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.EncodeHash
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignContext
import VerifiedGarbage.Proof.RsaPkcs1Sig.Mem
import VerifiedGarbage.Proof.RsaPkcs1Sig.Verify
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Encode
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignRegions
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignPrivateRegions
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Spec.Weierstrass

/-! # Encode the digest into the private frame and retain its exact bytes -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.Proof.Bignum.X86 VG.Proof.Mont.X86 VG.WriteBytes
open VG.Impl.RsaPkcs1Sig.X86.Sign

theorem Context.temporarySub {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : (⟨byteAddr g.temporary, g.length⟩ : Region).Sub g.innerRegion := by
  rw [Geometry.temporary, h.valid.offsetAddr (by decide)]
  exact Offset.sub_base _ (by have := h.valid.maxLength; simp only [emOffset, VG.Impl.RsaPkcs1Sig.X86.Sign.frameBytes]; omega_using [this])

theorem Context.temporaryWrite {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : InRegions s.wr (byteAddr g.temporary) g.length := by
  rw [Geometry.temporary, h.valid.offsetAddr (by decide)]
  exact h.inner.write (by have := h.valid.maxLength; simp only [emOffset, VG.Impl.RsaPkcs1Sig.X86.Sign.frameBytes]; omega_using [this])

theorem encoding_pre {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) (dst : s.gpr .edi = g.temporary)
    (len : s.gpr .ecx = BitVec.ofNat 32 g.length) (hash : s.gpr .edx = g.hash)
    (src : s.gpr .esi = g.sources 2) (count : s.gpr .ebp = BitVec.ofNat 32 g.digestLength) :
    EPre s g.hash g.length := by
  have df := h.valid.digestBound
  refine ⟨hash, len, h.valid.maxLength, ⟨by rw [dst]; exact h.valid.temporaryFit, ?_⟩, ?_⟩
  · intro i hi
    rw [dst, byteAddr_add (by have := h.valid.temporaryFit; omega_using [hi, this])]
    exact CallLay.inRegions_sub (off := i) h.temporaryWrite (by omega_using [hi]) (by have := h.valid.maxLength; omega_using [this])
  · rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt df]
    refine ⟨by rw [src]; exact (h.sources 2).fits, ?_, ?_⟩
    · intro i hi
      rw [src, byteAddr_add (by have := (h.sources 2).fits; change (g.sources 2).toNat + g.digestLength ≤ 2 ^ 32 at this; omega_using [hi, this])]
      exact CallLay.inRegions_sub (off := i) (h.sources 2).read (by exact Nat.succ_le_of_lt hi) (by change g.digestLength < 2 ^ 64; omega_using [df])
    · intro i hi j hj eq
      rw [src, byteAddr_add (by have := (h.sources 2).fits; change (g.sources 2).toNat + g.digestLength ≤ 2 ^ 32 at this; omega_using [hi, this]),
        dst, byteAddr_add (by have := h.valid.temporaryFit; omega_using [hj, this])] at eq
      have sep := ((h.valid.stackSources 2).sub_left (fun x hx => h.valid.innerSub x (h.temporarySub x hx))).symm
      apply sep (byteAddr (g.sources 2) + BitVec.ofNat 64 i)
      · exact Offset.contains_base _ (by change i + 1 ≤ g.digestLength; omega_using [hi]) (by omega_using [df, hi])
      · rw [eq]
        exact Offset.contains_base _ (by omega_using [hj]) (by have := h.valid.maxLength; omega_using [hj, this])

def Encoded (g : Geometry) (bs : Fin 8 → List Byte) (s : State) : Prop :=
  match encodeId g.hash (bs 2) g.length with
  | none => s.gpr .eax = 0
  | some em => s.gpr .eax = 1 ∧ Spec.Rsa.bytesAt s.mem (byteAddr g.temporary) g.length = em

theorem Context.callFrame {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : Frame [g.calleeRegion] s.mem s.callEntry.mem := by
  rw [State.callEntry_mem, h.sp]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
    (VG.X86.below_top (by decide : 4 ≤ calleeBytes) h.valid.stackLow (by decide : 4 ≤ 4))

theorem Context.callBytes {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) (i : Fin 8) :
    Spec.Rsa.bytesAt s.callEntry.mem (byteAddr (g.sources i)) (g.sourceLength i) = bs i := by
  exact (VG.Proof.Rsa.rsa_bytes_frame h.callFrame (by have := (h.sources i).fits; omega_using [this])
    (by intro r hr; obtain rfl := List.mem_singleton.mp hr
        exact ((h.valid.stackSources i).sub_left h.valid.calleeSub).symm)).trans (h.sources i).bytes

/-- What the encoder's call writes is part of the body's writes. -/
theorem encodingWrites_sub (g : Geometry) :
    ∀ r ∈ [g.innerRegion, g.calleeRegion], ∃ R ∈ bodyWrites g, r.Sub R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, by simp [bodyWrites], fun _ hx => hx⟩
  · exact ⟨_, by simp [bodyWrites], fun _ hx => hx⟩

theorem encoding_ok {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) (dst : s.gpr .edi = g.temporary)
    (len : s.gpr .ecx = BitVec.ofNat 32 g.length) (hash : s.gpr .edx = g.hash)
    (src : s.gpr .esi = g.sources 2) (count : s.gpr .ebp = BitVec.ofNat 32 g.digestLength) :
    WP isa VG.Impl.RsaPkcs1Sig.X86.encode s fun t => Context g bs t ∧
      Frame [g.innerRegion, g.calleeRegion] s.mem t.mem ∧ Keeps clob s t ∧ Encoded g bs t := by
  have sep : (⟨(s.gpr .esp - 4).setWidth 64, 4⟩ : Region).Disjoint ⟨byteAddr (s.gpr .edi), g.length⟩ := by
    rw [h.sp, dst]
    exact (h.valid.calleeInner.sub_left h.retSub).sub_right h.temporarySub
  refine WP.mono (encode_ok (encoding_pre h dst len hash src count) sep) ?_
  intro t post
  obtain ⟨K, out⟩ := post
  have df := h.valid.digestBound
  rw [src, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt df] at out
  have digestBytes : Spec.Rsa.bytesAt s.callEntry.mem (byteAddr (g.sources 2)) g.digestLength = bs 2 :=
    h.callBytes 2
  rw [digestBytes] at out
  have C : Frame [g.innerRegion, g.calleeRegion] s.mem s.callEntry.mem :=
    h.callFrame.mono (by simp)
  have sub := encodingWrites_sub g
  cases result : encodeId g.hash (bs 2) g.length with
  | none =>
    rw [result] at out
    have F : Frame [g.innerRegion, g.calleeRegion] s.mem t.mem := by rw [out.2]; exact C
    refine ⟨h.after (F.sub sub) K (K.1 .esp (by decide)), F, K, ?_⟩
    simp only [Encoded, result]; exact out.1
  | some em =>
    rw [result] at out
    have length : em.length = g.length := encodeId_length result
    have F : Frame [g.innerRegion, g.calleeRegion] s.mem t.mem := by
      rw [out.2, State.callEntry_gpr s (by decide), dst, Geometry.temporary, h.valid.offsetAddr (by decide)]
      refine C.trans ((WriteBytes.writeBytes_frame (R := g.innerRegion) _ _ _ (Offset.contains_base _ (by rw [length]; have := h.valid.maxLength; simp only [emOffset, VG.Impl.RsaPkcs1Sig.X86.Sign.frameBytes]; omega_using [this]) (by decide))).mono (by simp))
    refine ⟨h.after (F.sub sub) K (K.1 .esp (by decide)), F, K, ?_⟩
    simp only [Encoded, result]
    refine ⟨out.1, ?_⟩
    rw [out.2, State.callEntry_gpr s (by decide), dst, ← length]
    exact bytesAt_writeBytes _ _ _ (by rw [length]; have := h.valid.maxLength; omega_using [this])

end VG.Proof.RsaPkcs1Sig.X86.Sgn
