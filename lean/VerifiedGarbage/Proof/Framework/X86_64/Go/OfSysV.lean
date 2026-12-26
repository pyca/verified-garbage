module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.Proof.Framework.CodeOnce
public import VerifiedGarbage.Proof.Framework.X86_64.Abi

/-! # From the System V target to the Go ABI0 target

The Go target (`TCB/X86_64/Go/Target.lean`) has the System V target's ISA
model, calling convention and `noResidue`. Of what it preserves, `rbp`, `rsp`
and the return address are among what System V preserves, and MXCSR, of which
System V preserves only the control bits, is unchanged by code that never
loads it (`loadsMxcsr`, `Exec.mxcsr`). So every function verified on System V,
without secret residue, whose code never does, is verified on Go, with the
same code and contract (`ofSysV`), and every such x86-64 artifact is one of
the Go target (`Artifact.toGoX86_64?`, which decides it of the artifact's code
when the emitter runs, and has no artifact of a function that loads MXCSR: the
kernel evaluates no code for it), as on arm64
(`Proof/Framework/AArch64/Go/OfAapcs.lean`). The registration file of the Go target
(`Artifacts/Go/X86_64Go.lean`) binds no proof of its own: its artifacts
are those of x86-64 ones (`Artifacts/<Alg>/X86_64.lean`), of the
functions it names (`Artifact.toGoX86_64s`), so that an implementation
registered for x86-64 is one for Go. -/

@[expose] public section

namespace VG.Proof.X86_64Go

open VG.X86_64

/-- Code no instruction of which loads MXCSR, as `Code.all` says it, keeps it. -/
theorem mxcsr_of_noLoad {c : Prog X86_64.isa} (hc : c.all (fun i => !loadsMxcsr i) = true)
    {s s' : State} {t : List Leak} (h : Exec X86_64.isa c s t s') : s'.mxcsr = s.mxcsr := by
  have hi : (instrs c).all (fun i => !loadsMxcsr i) = true := by
    rw [← hc]
    clear h hc
    induction c <;> simp [instrs, Code.all, List.all_append, Bool.and_assoc, *]
  exact Exec.mxcsr (fun i hm => by simpa using List.all_eq_true.mp hi i hm) h

theorem abiPreserved_of_sysV {s s' : State} (h : X86_64.abiPreserved s s')
    (hx : s'.mxcsr = s.mxcsr) : X86_64Go.abiPreserved s s' := by
  obtain ⟨hr, hm, _⟩ := h
  refine ⟨fun r hr' => hr r ?_, hm, hx⟩
  simp only [X86_64Go.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl <;> simp [X86_64.calleeSaved]

theorem verified_of_sysV {c : Prog X86_64.isa} {k : Contract X86_64.isa}
    (hc : c.all (fun i => !loadsMxcsr i) = true) (h : Verified X86_64.target c k) : Verified X86_64Go.target c k := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun s hs => ?_, h₂, h₃⟩
  obtain ⟨t, s', he, ha, hp⟩ := h₁ s hs
  exact ⟨t, s', he, abiPreserved_of_sysV ha (mxcsr_of_noLoad hc he), hp⟩

/-- A System V artifact's proof, on the Go target. -/
theorem ofSysV {c : Prog X86_64.isa} {k : Contract X86_64.isa} {b : Nat}
    (hc : c.all (fun i => !loadsMxcsr i) = true) (h : VerifiedScrubbed X86_64.target c k b) :
    VerifiedScrubbed X86_64Go.target c k b :=
  ⟨verified_of_sysV hc h.verified, h.noResidue, h.retAbi, h.fpSafe⟩

/-- An x86-64 artifact whose code never loads MXCSR, as one of the Go target:
the same code, contract and facts, all of which read only what the two targets
share (the ISA model and calling convention), and `ofSysV`'s proof. None for
other code. The check follows the code of each function once
(`Code.allOnce`), not once per call of it, as compiled code. -/
def _root_.VG.Artifact.toGoX86_64? (a : Artifact X86_64.target) :
    Option (Artifact X86_64Go.target) :=
  if hc : a.code.allOnce (M := X86_64.isa) (fun i => !loadsMxcsr i) = true then
    some { a with verified := ofSysV ((Code.allOnce_eq (M := X86_64.isa) _ _).symm.trans hc) a.verified }
  else none

/-- The implementations of the functions `apis` among the x86-64 artifacts
`as` that Go's dispatchers can choose (`Go.select`) and whose code never loads
MXCSR, as artifacts of the Go target, in their order: what a registration file of the Go target binds. -/
def _root_.VG.Artifact.toGoX86_64s (apis : List Api) (as : List (Artifact X86_64.target)) :
    List (Artifact X86_64Go.target) :=
  (Go.select apis as).filterMap Artifact.toGoX86_64?

/-- Their `Api`s are among those of `as`: what `spec_apis` declares of a
registration file of the Go target, from the x86-64 ones'. -/
theorem _root_.VG.Artifact.toGoX86_64s_specApis (apis : List Api)
    {as : List (Artifact X86_64.target)} {specs : List Api} (h : ∀ a ∈ as, a.api ∈ specs) :
    ∀ a ∈ Artifact.toGoX86_64s apis as, a.api ∈ specs := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
  unfold Artifact.toGoX86_64? at hab
  split at hab
  · obtain rfl := Option.some.inj hab
    exact h b (List.mem_filter.mp hb).1
  · cases hab

end VG.Proof.X86_64Go
