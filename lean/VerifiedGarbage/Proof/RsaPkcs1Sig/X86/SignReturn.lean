module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignContext
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignFnInput
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Dsa.X86.FailureLoop
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignEncoding
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignRegions
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignWipeArgs
import VerifiedGarbage.Spec.Weierstrass


/-! # Erase the complete temporary encoding while preserving the result status -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.X86.Wp VG.Proof.Bignum VG.Proof.Bignum.X86 VG.Proof.Mont.X86
open VG.Impl.RsaPkcs1Sig.X86.Sign

theorem wipe_ok {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : WP isa wipe s fun t => Context g bs t ∧
      Spec.Rsa.bytesAt t.mem (byteAddr g.temporary) g.length = List.replicate g.length 0 ∧
      t.gpr .eax = s.gpr .eax ∧ Frame [g.innerRegion] s.mem t.mem ∧ Keeps [.ebx, .eax, .esi, .ecx] s t := by
  unfold wipe
  refine WP.seq (WP.mono (wipeArgs_ok h) ?_)
  rintro u ⟨hu, M, K, status, zero, src, cnt⟩
  refine WP.seq (WP.mono (VG.Proof.Dsa.X86.failureLoop_ok
    (by have := h.valid.minLength; omega_using [this]) (by have := h.valid.maxLength; omega_using [this])
    h.valid.temporaryFit src cnt zero ?_) ?_)
  · intro i hi
    exact CallLay.inRegions_sub (off := i) hu.temporaryWrite (by omega_using [hi]) (by have := h.valid.maxLength; omega_using [this])
  · rintro v ⟨V, Z, O, T⟩
    have F : Frame [g.innerRegion] s.mem v.mem := by
      rw [M] at O
      have raw := outside_frame O (by have := h.valid.maxLength; omega_using [this])
      apply raw.sub
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simpa only [VG.Proof.Mont.off, BitVec.add_zero, Geometry.outputRegion, byteAddr] using h.temporarySub
    have keep := K.trans (T.mono (by decide))
    refine wp_movS rfl fun t U _ => WP.block_nil ?_
    have kt := keep.trans (U.keeps.mono (by decide))
    have ft : Frame [g.innerRegion] s.mem t.mem := by rw [U.mem]; exact F
    refine ⟨h.after (ft.sub ?_) kt (kt.1 .esp (by decide)), ?_, ?_, ft, kt⟩
    · intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨_, by simp [bodyWrites], fun _ hx => hx⟩
    · rw [U.mem]; exact V
    · rw [U.gpr, T.1 .ebx (by decide), status]

end VG.Proof.RsaPkcs1Sig.X86.Sgn

end

/-! # The wrapper preserves its caller's return address -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.Proof.Rsa.X86.PrivChecked VG.Impl.RsaPkcs1Sig.X86.Sign VG.Proof.Bignum.X86

theorem popped_four_value (s : State) :
    (popped .ebx 4 s).gpr .ebx = s.mem.readW ((s.gpr .esp + 12).setWidth 64) 32 := by
  change s.mem.readW ((((s.gpr .esp + 4) + 4) + 4).setWidth 64) 32 = _
  simp only [BitVec.add_assoc]
  rfl

theorem FnInput.returnWord {g : Geometry} {bs : Fin 8 → List Byte} {s t : State}
    (h : FnInput g bs s) (frame : Frame (bodyWrites g) (entered s).mem t.mem) :
    t.mem.readW ((s.gpr .esp).setWidth 64) 32 = s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
  have low : 16 ≤ (s.gpr .esp).toNat := by have := h.stackFit; unfold sigStack at this; omega_using [this]
  have savedFrame := pushed_frame (rs := savedRegisters) (s := s) (by decide) low
  have contains : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Contains ((s.gpr .esp).setWidth 64) (32 / 8) :=
    Region.contains_self _ _
  have savedSeparate : ∀ r ∈ [below (s.gpr .esp) 16],
      (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint r := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    unfold below
    rw [Taint.sub_setWidth low]
    have eq : (s.gpr .esp).setWidth 64 =
        (s.gpr .esp).setWidth 64 - 16 + BitVec.ofNat 64 16 := (BitVec.sub_add_cancel _ _).symm
    have sep := Offset.disjoint_base ((s.gpr .esp).setWidth 64 - 16)
      (by decide : 16 ≤ 16) (by decide : 16 + 4 ≤ 2 ^ 64)
    rw [← eq] at sep
    exact sep
  exact (frame.readW contains h.returnSeparate (by decide)).trans
    (savedFrame.readW contains savedSeparate (by decide))
end VG.Proof.RsaPkcs1Sig.X86.Sgn
