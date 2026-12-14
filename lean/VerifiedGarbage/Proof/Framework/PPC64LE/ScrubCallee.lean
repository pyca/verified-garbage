module

public import VerifiedGarbage.Proof.Framework.PPC64LE.Scrub
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Calling a function as emitted, its cleanup included (PPC64LE)

A function that another calls is usually emitted twice: on its own, as
`scrubAll`'s clearing of registers around its code, and as an internal
function of the code alone, which its callers call. A caller can call the
function as emitted instead, so that only one copy of the code is emitted:
`scrubAll_ok` and `scrubAll_ct` give the code with a clearing of no stack
(its code wipes its own working space) the contract `k` of the code itself,
if `k`'s postcondition reads only memory. The clearing zeroes only volatile
registers (`not_scratch_preserved`), leaves memory as it is, and leaves no
trace.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE

namespace VG.PPC64LE.Scrub

theorem chunks_zero : chunks 0 = [] := by decide

/-- What a run of `c` gives under `k`, `scrubAll rb 0 cl` gives too, if `k`'s
postcondition reads only memory. -/
theorem scrubAll_ok {k : Contract isa} {c : Prog isa} {rb : Nat} {cl : Clear} (hwf : cl.WF [])
    (hok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hpost : ∀ s u u', k.post s u → u'.mem = u.mem → k.post s u') :
    ∀ s, k.pre s → ∃ t s', Exec isa (scrubAll rb 0 cl c) s t s' ∧ abiPreserved s s' ∧ k.post s s' := by
  intro s hs
  obtain ⟨t, u, he, ha, hq⟩ := hok s hs
  have e := tail_run (rb := rb) (lp := false) (cs := chunks 0) (cl := cl) (chunks_ok (by decide) (.inl rfl))
    (chunks_zero ▸ hwf) u (by rw [chunks_zero]; exact Nat.zero_le _)
  refine ⟨_, _, .seq he e, ⟨fun r hr => ?_, ha.2.1, ha.2.2⟩, hpost s u _ hq ?_⟩
  · have hz := Clear.not_zeroes hwf (.inl hr)
    have h3 : r ≠ .r3 := (not_scratch_preserved r hr).2
    show finG rb cl u.gpr r = _
    simp only [finG, hz, h3, false_and, ite_false]
    exact ha.1 r hr
  · show wipeM (chunks 0) u.sp u.unknowns u.mem = u.mem
    rw [chunks_zero]; rfl

/-- `scrubAll rb 0 cl` is constant time under `k` if the code is. -/
theorem scrubAll_ct {k : Contract isa} {c : Prog isa} {rb : Nat} {cl : Clear} (hwf : cl.WF [])
    (hct : ConstantTime isa k.pre k.pub c) :
    ConstantTime isa k.pre k.pub (scrubAll rb 0 cl c) := by
  have tl : ∀ u t' u', Exec isa (scrubTail rb (chunks 0) cl) u t' u' → t' = [] := by
    intro u t' u' e
    have e' := tail_run (rb := rb) (lp := false) (cs := chunks 0) (cl := cl) (chunks_ok (by decide) (.inl rfl))
      (chunks_zero ▸ hwf) u (by rw [chunks_zero]; exact Nat.zero_le _)
    rw [(Exec.det e e').1, chunks_zero]; rfl
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, tl _ _ _ b₁, tl _ _ _ b₂]

end VG.PPC64LE.Scrub
