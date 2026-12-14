module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Proof.Framework.RegSet

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE

open VG VG.PPC64LE

def thash4Sha2Taint : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5, .r6, .r7] [0, workLen] [(.r7, 1)]

theorem thash4Sha2_agree (s₁ s₂ : State) (h₁ : (thash4Contract sha2Fam 16).pre s₁)
    (h₂ : (thash4Contract sha2Fam 16).pre s₂) (hp : (thash4Contract sha2Fam 16).pub s₁ s₂) :
    SlotTaint.Agree thash4Sha2Taint s₁ s₂ := by
  obtain ⟨p3, p4, p5, p6, p7, hsp⟩ := hp
  have hw₁ := h₁.wr
  have hw₂ := h₂.wr
  have hd := h₁.lanes_work
  have hl := h₁.lanes_fit
  have hW := h₁.work_fit
  refine SlotTaint.agree_mk' hsp (fun r hr => ?_) (by rw [hw₁, hw₂, p3, p4, p7]) ?_ ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [hw₁]; exact .cons (Nat.zero_le _) (.cons (Nat.le_refl _) .nil)
  · rw [hw₁]
    exact .cons (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
      (.cons (fun r hr => absurd hr List.not_mem_nil) .nil)
  · rw [hw₁]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> simp only [workLen] at hW ⊢ <;> omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; simp [SlotTaint.region, hw₁]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; simp [SlotTaint.region, hw₂]

theorem thash4Sha2_ct : ConstantTime isa (thash4Contract sha2Fam 16).pre (thash4Contract sha2Fam 16).pub
    Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 :=
  VG.Taint.constantTime (A := slotTaint) thash4Sha2Taint thash4Sha2_agree (by taint_decide)

end VG.Proof.SlhDsa.PPC64LE
