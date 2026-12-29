module

-- separate module: the loop over the lanes in two runs, which the proofs of FORS and of the chains share

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkLanes
public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA on x86-64, verification: the loop over the lanes in two runs

Two runs of `Verify.overLanes` leak the same trace if two runs of its code at
the same lane do (`overLanes_rel`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.Sha3.X86_64 (at_)

/-- Code run for each lane, in two runs: that code in two runs at the same lane. -/
theorem overLanes_rel {N : Nat} (hN1 : 1 ≤ N) (hN : N ≤ 128) {S : Addr} {t₀ : Nat} (ht₀ : t₀ < N) {o : Nat} (ho : o + 8 ≤ 2 ^ 16) {c : Prog isa}
    {I : Nat → State → Prop} {A : State → Prop} (hI : Stable I)
    (hA : ∀ s, A s → I 0 s ∧ s.gpr .rbx = S ∧ s.mem.readW (at' S o) 64 = BitVec.ofNat 64 t₀ ∧
      (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr)
    (hst : (∀ a b, A a ∧ A b → ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r) →
      RelCT isa (fun a b => A a ∧ A b) (.block [.mov .r8 (.mem (at_ .rbx o)), .mov .rdi (.reg .rbx)]) fun _ _ => True)
    (hct : ∀ K < 4, RelCT isa (fun a b => (I K a ∧ LaneRegs N S t₀ K a) ∧ (I K b ∧ LaneRegs N S t₀ K b)) c fun _ _ => True)
    (hc : ∀ K < 4, ∀ u, I K u → LaneRegs N S t₀ K u → WP isa c u fun u' => I (K + 1) u' ∧ LaneRegs N S t₀ K u') :
    RelCT isa (fun a b => A a ∧ A b) (Impl.SlhDsa.X86_64.Verify.overLanes N (at_ .rbx o) c) fun _ _ => True := by
  have h₀ : ∀ s, A s → WP isa (.block [.mov .r8 (.mem (at_ .rbx o)), .mov .rdi (.reg .rbx)]) s
      fun u => I 0 u ∧ LaneRegs N S t₀ 0 u := fun s h => by
    obtain ⟨hi, hbx, hv, hw⟩ := hA s h
    exact WP.mono (laneStart_ok ht₀ ho hbx hv hw) fun _ ⟨hr, g, m, r, e⟩ => ⟨hI _ _ _ g m r e hi, hr⟩
  refine Levels.relSeq (hst (fun a b ⟨ha, hb⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [(hA a ha).2.1, (hA b hb).2.1])) h₀ h₀ ?_
  have hp := lanePass_ok hN1 hN ht₀ hI hc
  refine count_rel (fun K hK => ?_) hp hp (by decide)
  exact Levels.relSeq (B₁ := fun _ => True) (B₂ := fun _ => True) (hct K hK) (fun u h => WP.mono (hc K hK u h.1 h.2) fun _ _ => trivial)
    (fun u h => WP.mono (hc K hK u h.1 h.2) fun _ _ => trivial)
    (Levels.taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (hc := .block []) (by kernel_rfl))

end VG.Proof.SlhDsa.X86_64
