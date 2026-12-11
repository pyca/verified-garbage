module

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-! # From the System V target to the Go ABI0 target

The Go target (`TCB/X86_64/Go/Target.lean`) has the System V target's ISA
model, calling convention and `noResidue`, and preserves a subset of what it
preserves (`rbp` and `rsp` of its callee-saved registers, the return address
and MXCSR's control bits). So every function verified on System V, without
secret residue, is verified on Go, with the same code and contract
(`ofSysV`), and every x86-64 artifact is one of the Go target
(`Artifact.toGoX86_64`): the Go build emits the x86-64 registrations
(`Artifacts/<Alg>/X86_64.lean`) themselves, with no registration of its
own. -/

@[expose] public section

namespace VG.Proof.X86_64Go

open VG.X86_64

theorem abiPreserved_of_sysV {s s' : State} (h : X86_64.abiPreserved s s') :
    X86_64Go.abiPreserved s s' := by
  obtain ⟨hr, hm, hx⟩ := h
  refine ⟨fun r hr' => hr r ?_, hm, hx⟩
  simp only [X86_64Go.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl <;> simp [X86_64.calleeSaved]

theorem verified_of_sysV {c : Prog X86_64.isa} {k : Contract X86_64.isa}
    (h : Verified X86_64.target c k) : Verified X86_64Go.target c k := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun s hs => ?_, h₂, h₃⟩
  obtain ⟨t, s', he, ha, hp⟩ := h₁ s hs
  exact ⟨t, s', he, abiPreserved_of_sysV ha, hp⟩

/-- A System V artifact's proof, on the Go target. -/
theorem ofSysV {c : Prog X86_64.isa} {k : Contract X86_64.isa} {b : Nat}
    (h : VerifiedScrubbed X86_64.target c k b) : VerifiedScrubbed X86_64Go.target c k b :=
  ⟨verified_of_sysV h.verified, h.noResidue, h.retAbi⟩

/-- An x86-64 artifact, as one of the Go target: the same code, contract and
facts, all of which read only what the two targets share (the ISA model and
calling convention), and `ofSysV`'s proof. -/
def _root_.VG.Artifact.toGoX86_64 (a : Artifact X86_64.target) : Artifact X86_64Go.target :=
  { a with verified := ofSysV a.verified }

end VG.Proof.X86_64Go
