module

public import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Entry
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Depth

/-! # Saving the caller's registers around key preparation -/

-- separate module: generic ABI restoration is shared by public and secret preparation entry points.

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa.AArch64.Call (Ptr)
open VG.Spec.Sha3 (bytesAt)

theorem preserved_other_kept :
    ∀ r ∈ preserved, r ≠ .x24 → r ≠ .x30 → r ∈ keptRegs := by decide

/-- The frame's stores leave the key being prepared as it was. -/
theorem saved_source {bytes count : Nat} {σ : State} (h : EntryPre bytes count σ)
    (hb : bytes < 2 ^ 32) :
    VG.Spec.Sha3.bytesAt (saveAllState [.x25, .x26, .x27, .x30] σ).mem (σ.gpr .x0) bytes =
      VG.Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) bytes :=
  Proof.MlKem.bytesAt_frame (saveAllState_frame [.x25, .x26, .x27, .x30] σ (by decide)) (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR
    exact (h.si.sub_left (below_sub (by decide) (by decide))).symm) (by omega_using [hb])

theorem prepareFrame_correct {bytes count : Nat} {body : Prog isa}
    {B : Mem → Addr → Prop} {ws : List (Ptr × Nat)}
    (hdepth : 16 * body.aarch64Depth + 64 < 2 ^ 64)
    (hbody : ∀ s, Lay 16 (input bytes) (output bytes count) s →
      WP isa body s fun t => PPostB 16 s t ws ∧ t.gpr .x24 = s.gpr .x24 ∧
        bytesAt t.mem (pa s (.x26, 0)) bytes = bytesAt s.mem (pa s (.x25, 0)) bytes ∧
        B t.mem (pa s (.x26, 0)))
    {σ : State} (h : EntryPre bytes count σ)
    (hb : bytes < 2 ^ 32) (ho : bytes + 1024 * count < 2 ^ 32)
    (hBf : ∀ m m', Frame [below σ.sp 64] m m' → B m (σ.gpr .x1) → B m' (σ.gpr .x1)) :
    WP isa (prepareFrame body) σ fun t => abiPreserved σ t ∧
      bytesAt t.mem (σ.gpr .x1) bytes = bytesAt σ.mem (σ.gpr .x0) bytes ∧
      B t.mem (σ.gpr .x1) := by
  unfold prepareFrame
  refine WP.savingAll (by decide) (by decide) (Nat.le_trans (by decide) h.stack)
    (fun R hR => ?_) ?_ (by simpa only [Code.aarch64Depth, Nat.zero_max, List.length_cons, List.length_nil] using hdepth)
  · rw [h.wr] at hR
    have hs : Region.Sub (below σ.sp (16 * [Reg.x25, .x26, .x27, .x30].length)) (below σ.sp 80) :=
      below_sub (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    exacts [h.so.sub_left hs, h.st.sub_left hs]
  refine WP.seq (WP.mono (setup_ok (saveAllState [.x25, .x26, .x27, .x30] σ)) fun s ⟨hs, h25, h26, h28⟩ => ?_)
  change s.gpr .x25 = σ.gpr .x0 at h25
  change s.gpr .x26 = σ.gpr .x1 at h26
  change s.gpr .x27 = σ.gpr .x2 at h28
  have L := entry_layout h hb ho hs.rd hs.wr (hs.sp.trans (saveAllState_sp _ σ)) h25 h26 h28
  refine WP.mono (hbody s L) fun t ⟨ht, h24, hout, hB⟩ m0 u0 F => ?_
  refine ⟨⟨?_, rfl, ?_⟩, ?_, ?_⟩
  · intro r hr
    by_cases e25 : r = .x25
    · subst r
      simp [saveAllRestore, State.write]
    by_cases e26 : r = .x26
    · subst r
      simp [saveAllRestore, State.write]
    by_cases e28 : r = .x27
    · subst r
      simp [saveAllRestore, State.write]
    by_cases e30 : r = .x30
    · subst r
      simp [saveAllRestore, State.write]
    simp only [saveAllRestore, State.write, e25, e26, e28, e30, ite_false]
    by_cases e24 : r = .x24
    · subst r
      rw [h24, hs.get .x24]
      rfl
    · rw [ht.bs r (preserved_other_kept r hr e24 e30), hs.get r (by simp [e25, e26, e28])]
      rfl
  · intro r hr
    exact (ht.vcs r hr).trans (hs.keep.vcs r hr)
  · change bytesAt m0 (σ.gpr .x1) bytes = bytesAt σ.mem (σ.gpr .x0) bytes
    rw [pa, pa, h25, h26, BitVec.add_zero, BitVec.add_zero, hs.mem, saved_source h hb] at hout
    rw [Proof.MlKem.bytesAt_frame F (fun R hR => by
      simp only [List.mem_singleton] at hR; subst hR
      exact (h.so.sub_left (below_sub (by decide) (by decide))).symm.sub_left
        (Region.sub_prefix (Nat.le_add_right _ _))) (Nat.le_of_lt (Nat.lt_trans hb (by decide)))]
    exact hout
  · change B m0 (σ.gpr .x1)
    exact hBf _ _ F (by simpa only [pa, h26, BitVec.add_zero] using hB)

end VG.Proof.MlDsa.AArch64.PreparedKey
