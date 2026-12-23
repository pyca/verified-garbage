module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-! # From the System V target to the Go ABI0 target

The Go target (`TCB/X86_64/Go/Target.lean`) has the System V target's ISA
model, calling convention and `noResidue`, and preserves a subset of what it
preserves (`rbp` and `rsp` of its callee-saved registers, the return address
and MXCSR's control bits). So every function verified on System V, without
secret residue, is verified on Go, with the same code and contract
(`ofSysV`), and every x86-64 artifact is one of the Go target
(`Artifact.toGoX86_64`). The registration file of the Go target
(`Artifacts/Go/X86_64Go.lean`) binds no proof of its own: its artifacts
are those of x86-64 ones (`Artifacts/<Alg>/X86_64.lean`), of the
functions it names (`Artifact.toGoX86_64s`), so that an implementation
registered for x86-64 is one for Go. -/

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
  ⟨verified_of_sysV h.verified, h.noResidue, h.retAbi, h.fpSafe⟩

/-- An x86-64 artifact, as one of the Go target: the same code, contract and
facts, all of which read only what the two targets share (the ISA model and
calling convention), and `ofSysV`'s proof. -/
def _root_.VG.Artifact.toGoX86_64 (a : Artifact X86_64.target) : Artifact X86_64Go.target :=
  { a with verified := ofSysV a.verified }

/-- `as` for dispatchers that choose by CPU features alone, as Go's do: an
implementation that some microarchitectures never run (`Artifact.notWith`)
runs on them too, and those that run there in its place, the others of the
same function and features, are left out, so that the choice is that of every
other CPU. -/
def _root_.VG.Artifact.onEveryCore {T : Target} (as : List (Artifact T)) : List (Artifact T) :=
  (as.filter fun b => !(b.notWith.isEmpty && as.any fun a =>
    !a.notWith.isEmpty && a.api.name == b.api.name && a.features == b.features)).map
      fun a => { a with notWith := [] }

theorem _root_.VG.Artifact.onEveryCore_specApis {T : Target} {as : List (Artifact T)} {specs : List Api}
    (h : ∀ a ∈ as, a.api ∈ specs) : ∀ a ∈ Artifact.onEveryCore as, a.api ∈ specs := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact h b (List.mem_filter.mp hb).1

/-- The implementations of the functions `apis` among the x86-64 artifacts
`as` that Go's dispatchers can choose (`Go.select`, of `Artifact.onEveryCore`),
as artifacts of the Go target, in their order: what a registration file of
the Go target binds. -/
def _root_.VG.Artifact.toGoX86_64s (apis : List Api) (as : List (Artifact X86_64.target)) :
    List (Artifact X86_64Go.target) :=
  (Go.select apis (Artifact.onEveryCore as)).map Artifact.toGoX86_64

/-- Their `Api`s are among those of `as`: what `spec_apis` declares of a
registration file of the Go target, from the x86-64 ones'. -/
theorem _root_.VG.Artifact.toGoX86_64s_specApis (apis : List Api)
    {as : List (Artifact X86_64.target)} {specs : List Api} (h : ∀ a ∈ as, a.api ∈ specs) :
    ∀ a ∈ Artifact.toGoX86_64s apis as, a.api ∈ specs := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact Artifact.onEveryCore_specApis h b (List.mem_filter.mp hb).1

end VG.Proof.X86_64Go
