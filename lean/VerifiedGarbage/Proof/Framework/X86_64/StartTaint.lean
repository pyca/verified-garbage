module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# The start of the constant-time check of a compression function

A compression function `f(state = rdi, blocks = rsi, n = rdx, scratch = rcx)`
that keeps the number of blocks left in its scratch space branches on what it
reads back from there. The taint analysis knows that the count is public if it
starts from the regions of the state and of the scratch space (`mdStart`), not
from the registers alone.
-/

@[expose] public section

namespace VG.X86_64.Taint

/-- The public part of the input: the pointers, the number of blocks, and the
regions of the state (`l` bytes) and of the scratch space (`n` bytes). -/
def mdStart (l n : Nat) : T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx], flags := false, lens := [l, n],
    bases := [(.rdi, 0, 0), (.rcx, 1, 0)] }

theorem wf_mdStart {l n : Nat} (hl : l ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) {s : State}
    (hwr : s.wr = [⟨s.gpr .rdi, l⟩, ⟨s.gpr .rcx, n⟩])
    (hd : Region.Disjoint ⟨s.gpr .rdi, l⟩ ⟨s.gpr .rcx, n⟩) : Wf (mdStart l n) s := by
  refine ⟨fun _ => ⟨by simp [hwr, mdStart], by simpa [hwr] using hd, ?_⟩, fun p hp => ?_⟩
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact hl
    · exact hn
  · simp only [mdStart, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [region, hwr]

theorem agree_mdStart {l n : Nat} (hl : l ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) {s₁ s₂ : State}
    (hwr₁ : s₁.wr = [⟨s₁.gpr .rdi, l⟩, ⟨s₁.gpr .rcx, n⟩])
    (hd₁ : Region.Disjoint ⟨s₁.gpr .rdi, l⟩ ⟨s₁.gpr .rcx, n⟩)
    (hwr₂ : s₂.wr = [⟨s₂.gpr .rdi, l⟩, ⟨s₂.gpr .rcx, n⟩])
    (hd₂ : Region.Disjoint ⟨s₂.gpr .rdi, l⟩ ⟨s₂.gpr .rcx, n⟩)
    (rdi : s₁.gpr .rdi = s₂.gpr .rdi) (rsi : s₁.gpr .rsi = s₂.gpr .rsi)
    (rdx : s₁.gpr .rdx = s₂.gpr .rdx) (rcx : s₁.gpr .rcx = s₂.gpr .rcx) :
    Agree (mdStart l n) s₁ s₂ := by
  refine ⟨⟨fun r hr => ?_, fun h => by cases h⟩, fun _ => ?_, wf_mdStart hl hn hwr₁ hd₁,
    wf_mdStart hl hn hwr₂ hd₂, ?_, ?_, fun r hr => ?_, noXr, noKr⟩
  · simp only [mdStart, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [hwr₁, hwr₂, rdi, rcx]
  · intro sl h; simp [mdStart] at h
  · intro sl h; simp [mdStart] at h
  · simp [mdStart] at hr

end VG.X86_64.Taint
