module

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.AArch64.Go.Target

/-! # From the AAPCS64 target to the Go ABI0 target

The Go target (`TCB/AArch64/Go/Target.lean`) has the AAPCS64 target's ISA
model, calling convention and `noResidue`, and preserves a subset of what it
preserves (`x28`, `x30` and `sp`). So every function verified on AAPCS64,
without secret residue, is verified on Go, with the same code and contract
(`ofAapcs`), and every AArch64 artifact is one of the Go target
(`Artifact.toGoAArch64`): the Go build emits the AArch64 registrations
(`Artifacts/<Alg>/AArch64.lean`) themselves, with no registration of its
own, as on x86-64 (`Proof/Framework/X86_64/Go/OfSysV.lean`). That the code
never names `x28`, which Go also needs, is the Go printer's to check
(`TCB/AArch64/Go/Print.lean`). -/

@[expose] public section

namespace VG.Proof.AArch64Go

open VG.AArch64

theorem abiPreserved_of_aapcs {s s' : State} (h : AArch64.abiPreserved s s') :
    AArch64Go.abiPreserved s s' := by
  obtain ⟨hr, hsp, _⟩ := h
  refine ⟨fun r hr' => hr r ?_, hsp⟩
  simp only [AArch64Go.preserved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl <;> decide

theorem verified_of_aapcs {c : Prog AArch64.isa} {k : Contract AArch64.isa}
    (h : Verified AArch64.target c k) : Verified AArch64Go.target c k := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun s hs => ?_, h₂, h₃⟩
  obtain ⟨t, s', he, ha, hp⟩ := h₁ s hs
  exact ⟨t, s', he, abiPreserved_of_aapcs ha, hp⟩

/-- An AAPCS64 artifact's proof, on the Go target. -/
theorem ofAapcs {c : Prog AArch64.isa} {k : Contract AArch64.isa} {b : Nat}
    (h : VerifiedScrubbed AArch64.target c k b) : VerifiedScrubbed AArch64Go.target c k b :=
  ⟨verified_of_aapcs h.verified, h.noResidue, h.retAbi⟩

/-- An AArch64 artifact, as one of the Go target: the same code, contract and
facts, all of which read only what the two targets share (the ISA model and
calling convention), and `ofAapcs`'s proof. -/
def _root_.VG.Artifact.toGoAArch64 (a : Artifact AArch64.target) : Artifact AArch64Go.target :=
  { a with verified := ofAapcs a.verified }

end VG.Proof.AArch64Go
