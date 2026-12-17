module

public import VerifiedGarbage.Proof.RsaOaep.X86_64.Basic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.Sig

/-! # Preserve the hash frame while writing an external candidate buffer -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.RsaOaep.X86_64 VG.Proof.RsaOaep.X86_64

/-- The candidate and wrapped-seed buffers are apart from the hash state
and its caller frame. Separation is stated bytewise, allowing callers to
place them in larger shared allocations. -/
structure HashBufferSeparate (F S op : Addr) (len : Nat) : Prop where
  frame : ∀ i < len, ∀ j < frameBytes, off op i ≠ off F j
  scratch : ∀ i < len, ∀ j < oRsa, off op i ≠ off S j

theorem rep_of_external_write {m m' : Mem} {F S op : Addr} {len : Nat}
    {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep m F S V W)
    (hsep : HashBufferSeparate F S op len)
    (hf : ∀ a, (∀ i < len, a ≠ off op i) → m' a = m a) : Rep m' F S V W where
  scr j hj := by
    rw [hf _ (fun i hi => Ne.symm (hsep.scratch i hi j hj))]
    exact R.scr j hj
  fr k hk := by
    have he : word m' F (8 * k) = word m F (8 * k) := by
      apply Mem.readW_congr
      intro j hj
      change m' (off (off F (8 * k)) j) = m (off (off F (8 * k)) j)
      rw [off_off]
      exact hf _ (fun i hi => Ne.symm (hsep.frame i hi (8 * k + j) (by
        dsimp only [nW, frameBytes] at hk ⊢
        omega_using [hk, hj])))
    rw [he]
    exact R.fr k hk

/-- `rep_of_external_write`, where the write may also store return
addresses below `F`. -/
theorem rep_of_external_write_ret {m m' : Mem} {F S op : Addr} {len : Nat}
    {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep m F S V W)
    (hsep : HashBufferSeparate F S op len) (hRS : (retR F).Disjoint ⟨S, oRsa⟩)
    (hf : ∀ a, (∀ i < len, a ≠ off op i) → ¬ (retR F).Contains a 1 → m' a = m a) : Rep m' F S V W where
  scr j hj := by
    rw [hf _ (fun i hi => Ne.symm (hsep.scratch i hi j hj)) (fun hc => hRS _ hc
      (Offset.contains_base S (by omega_using [hj] : j + 1 ≤ oRsa) (by unfold oRsa at hj; omega_using [hj])))]
    exact R.scr j hj
  fr k hk := by
    have he : word m' F (8 * k) = word m F (8 * k) := by
      apply Mem.readW_congr
      intro j hj
      change m' (off (off F (8 * k)) j) = m (off (off F (8 * k)) j)
      rw [off_off]
      have hb : 8 * k + j + 1 ≤ frameBytes := by
        dsimp only [nW, frameBytes] at hk ⊢
        omega_using [hk, hj]
      exact hf _ (fun i hi => Ne.symm (hsep.frame i hi (8 * k + j) (by omega_using [hb])))
        (fun hc => Offset.below_disjoint F (m := 16) (l := frameBytes) (by decide) _ hc
          (Offset.contains_base F hb (by dsimp only [frameBytes] at hb; omega_using [hb])))
    rw [he]
    exact R.fr k hk

theorem lay_of_rep {s t : State} {F S : Addr} {V V' : Nat → Byte}
    {W W' : Nat → BitVec 64} (L : Lay s F S) (R : Rep s.mem F S V W)
    (Rt : Rep t.mem F S V' W') (h14 : W' 14 = W 14)
    (hsp : t.gpr .rsp = s.gpr .rsp) (hwr : t.wr = s.wr) : Lay t F S := by
  refine L.congr hsp hwr ?_
  change word t.mem F (8 * 14) = word s.mem F (8 * 14)
  rw [Rt.fr 14 (by decide), R.fr 14 (by decide), h14]

/-- Arithmetic calls preserve the complete hash representation when their
workspace, draw buffer and call stack are disjoint from it. -/
theorem rep_of_disjoint_frame {m m' : Mem} {F S : Addr} {rs : List Region}
    {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep m F S V W)
    (hf : Frame rs m m')
    (hF : ∀ r ∈ rs, (⟨F, frameBytes⟩ : Region).Disjoint r)
    (hS : ∀ r ∈ rs, (⟨S, oRsa⟩ : Region).Disjoint r) : Rep m' F S V W where
  scr o ho := by
    rw [hf _ (fun r hr hcontains => hS r hr _
      (Offset.contains_base S (by omega_using [ho] : o + 1 ≤ oRsa) (by unfold oRsa at ho; omega_using [ho])) hcontains)]
    exact R.scr o ho
  fr k hk := by
    have sub : Region.Sub ⟨off F (8 * k), 8⟩ ⟨F, frameBytes⟩ :=
      Offset.sub_base F (by simp only [nW, frameBytes] at hk ⊢; omega_using [hk])
    rw [VG.Proof.Bignum.word, hf.readW (r := ⟨off F (8 * k), 8⟩)
      (Region.contains_self _ _)
      (fun r hr a ha hb => hF r hr a (sub a ha) hb) (by decide)]
    exact R.fr k hk

end VG.Proof.Dsa.X86_64.Generation
