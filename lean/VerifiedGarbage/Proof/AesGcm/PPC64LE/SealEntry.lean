module

public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Seal
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamFinish
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Seal
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

-- separate module: the shared seal entry and return on caller-provided permissions.
/-! # Constant time of the shared seal entry with extended permissions -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealEntry
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE
open VG.Spec.Aes (bytesAt)


def ReturnI (W T sp : Addr) (s : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r31=W ∧ V .r20=T ∧ Env V sp s ∧ Covers [⟨T,16⟩] s.wr


theorem return_ct {W T sp : Addr} (hTW : (⟨T,16⟩ : Region).Disjoint ⟨W,16⟩) :
    CT (ReturnI W T sp) (.seq (.block tagOut) (.block restore)) := by
  refine CT.seq (J := fun s => s.gpr .r31=W ∧ s.sp=sp) ?_ ?_ ?_
  · obtain ⟨_,hc⟩ := tagOut_taint
    refine CT.taint _ (fun s₁ s₂ ⟨_,d₁,i₁,h₁,_⟩ ⟨_,d₂,i₂,h₂,_⟩ =>
      ⟨h₁.sp.trans h₂.sp.symm,fun r hr => ?_⟩) hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.fr _ (by decide),h₂.fr _ (by decide),i₁,i₂]
    · rw [h₁.r31,h₂.r31,d₁,d₂]
  · intro s ⟨V,d,i,he,hT⟩
    exact WP.mono (tagOut_ok he (by rw [i]; exact hT) (by rw [i,d]; exact hTW))
      fun s' ⟨_,_,hg,hk⟩ => ⟨by rw [hg _ (by decide),he.r31,d],by rw [hk.sp,he.sp]⟩
  · obtain ⟨_,hc⟩ := restore_taint
    exact CT.taintEq _ (fun _ => W) sp (fun _ hs => ⟨hs.2,by simp [hs.1]⟩) hc


end VG.Proof.AesGcm.PPC64LE.SealEntry
