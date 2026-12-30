module

public import VerifiedGarbage.Proof.Framework.PPC64LE.Scrub
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Calling a function as emitted, its cleanup included (PPC64LE)

A function that another calls is usually emitted twice: on its own, as
`scrubAll`'s clearing of registers around its code, and as an internal
function of the code alone, which its callers call. A caller can call the
function as emitted instead, so that only one copy of the code is emitted:
`scrubAll_ok` and `scrubAll_ct` give the code with that clearing (code
that uses the stack wipes its own working space) the contract `k` of the code itself,
if `k`'s postcondition reads only memory. The clearing zeroes only volatile
registers (`not_scratch_preserved`), leaves memory as it is, and leaves no
trace.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE

namespace VG.PPC64LE.Scrub

/-- What a run of `c` gives under `k`, `scrubAll rb cl` gives too, if `k`'s
postcondition reads only memory. -/
theorem scrubAll_ok {k : Contract isa} {c : Prog isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (hok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hpost : ∀ s u u', k.post s u → u'.mem = u.mem → k.post s u') :
    ∀ s, k.pre s → ∃ t s', Exec isa (scrubAll rb cl c) s t s' ∧ abiPreserved s s' ∧ k.post s s' := by
  intro s hs
  obtain ⟨t, u, he, ha, hq⟩ := hok s hs
  refine ⟨_, _, .seq he (tail_run hwf u), ⟨fun r hr => ?_, ha.2.1, ha.2.2⟩, hpost s u _ hq rfl⟩
  · have hz := Clear.not_zeroes hwf (.inl hr)
    have h3 : r ≠ .r3 := (not_scratch_preserved r hr).2
    show finG rb cl u.gpr r = _
    simp only [finG, hz, h3, false_and, ite_false]
    exact ha.1 r hr

/-- `scrubAll rb cl` is constant time under `k` if the code is. -/
theorem scrubAll_ct {k : Contract isa} {c : Prog isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (hct : ConstantTime isa k.pre k.pub c) :
    ConstantTime isa k.pre k.pub (scrubAll rb cl c) := by
  have tl : ∀ u t' u', Exec isa (scrubTail rb cl) u t' u' → t' = [] :=
    fun u _ _ e => (Exec.det e (tail_run hwf u)).1
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, tl _ _ _ b₁, tl _ _ _ b₂]

end VG.PPC64LE.Scrub
