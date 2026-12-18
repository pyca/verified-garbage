module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Correct
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Proof.Framework.RegSet

/-!
# SLH-DSA on PPC64LE: SHA2's `thash4` meets its contract

`Thash4Sha2.thash4` meets `thash4Contract sha2Fam 16`, and its one lane
`Thash4Sha2.thash1` `thash1Contract sha2Fam 16`: its correctness
(`Thash4Sha2.correct`), its constant time, and a state its precondition
holds in; it makes no frame (the compression function makes none). Its
constant time is the analysis with public slots of the writable regions
(`SlotTaint`), from the pointers, `stride` and `len`, with `work` the
writable region at `r7`: the compression function saves `r19` in its
scratch space, in `work`, and restores it, which only an analysis that
knows the slot public sees, and keeps `work` in `r24`. The implementation
of `thash4` of the SHA2 parameter sets is `Thash4Impl.sha2`.
-/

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

theorem thash1Sha2_ct : ConstantTime isa (thash1Contract sha2Fam 16).pre (thash1Contract sha2Fam 16).pub
    Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 :=
  VG.Taint.constantTime (A := slotTaint) thash4Sha2Taint thash4Sha2_agree (by taint_decide)

/-- A state `thash4`'s precondition holds in, for SHA2. -/
def thash4Sha2Sat : State where
  gpr r := match r with
    | .r3 => 0x10000 | .r4 => 128 | .r5 => 64 | .r6 => BitVec.ofNat 64 (0x10000 + 48) | .r7 => 0x20000
    | _ => 0
  lr := 0
  sp := 0x40000
  mem _ := 0
  rd := [⟨0x20000 + BitVec.ofNat 64 3152, 32⟩]
  wr := [⟨0x10000, 512⟩, ⟨0x20000, 1024⟩]

theorem thash4Sha2Sat_pre : Thash4Pre sha2Fam 16 thash4Sha2Sat :=
  ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    ⟨by decide, by decide⟩, by decide⟩

theorem thash4Sha2_verified :
    Verified PPC64LE.target Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 (thash4Contract sha2Fam 16) :=
  ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Thash4Sha2.correct hs
      exact ⟨t, s', he, h1, h2⟩, thash4Sha2_ct, ⟨_, thash4Sha2Sat_pre⟩⟩

theorem thash4Sha2_noFrames : Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4.noFrames = true := by lit_decide

theorem thash1Sha2_verified :
    Verified PPC64LE.target Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 (thash1Contract sha2Fam 16) :=
  ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Thash4Sha2.correct1 hs
      exact ⟨t, s', he, h1, h2⟩, thash1Sha2_ct, ⟨_, thash4Sha2Sat_pre⟩⟩

theorem thash1Sha2_noFrames : Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1.noFrames = true := by lit_decide

/-- SHA2's `thash4`. -/
def Thash4Impl.sha2 : Thash4Impl .sha2 16 where
  code := Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4
  code_eq h := nomatch h
  verified := thash4Sha2_verified
  noFrames := thash4Sha2_noFrames
  t1 := Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1
  t1_eq h := nomatch h
  t1_verified := thash1Sha2_verified
  t1_noFrames := thash1Sha2_noFrames

end VG.Proof.SlhDsa.PPC64LE
