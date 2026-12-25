module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.CodeOnce
public import VerifiedGarbage.Proof.Framework.Registration

/-! # From the AAPCS64 target to the Go ABI0 target

The Go target (`TCB/AArch64/Go/Target.lean`) has the AAPCS64 target's ISA
model, calling convention and `noResidue`. Of what it preserves, `x28`, `x30`
and `sp` are among what AAPCS64 preserves, and PSTATE.DIT, which AAPCS64
does not mention, is unchanged by code with no instruction that writes it
(`Instr.setsDit`, `Exec.dit_of_noSet`). So every function verified
on AAPCS64, without secret residue, whose code has no such instruction, is
verified on Go, with the same code and contract (`ofAapcs`), and every such
AArch64 artifact is one of the Go target (`Artifact.toGoAArch64?`, which
decides it of the artifact's code when the emitter runs, and has no artifact
of a function that sets PSTATE.DIT: the kernel evaluates no code for it).
The registration file of the Go target (`Artifacts/Go/AArch64Go.lean`)
binds no proof of its own: its artifacts are those of AArch64 ones
(`Artifacts/<Alg>/AArch64.lean`), of the functions it names
(`Artifact.toGoAArch64s`), as on x86-64
(`Proof/Framework/X86_64/Go/OfSysV.lean`). That the code
never names `x28`, which Go also needs, is the Go printer's to check
(`TCB/AArch64/Go/Print.lean`).

A function with Go's frames (`Impl.Frame.AArch64.goCalls`) makes calls only in
frames that hold a frame record if its code without them does once the
functions it calls have theirs (`callsFramed_goCalls`); it makes them inside a
record of its own, Go's frame, whatever its code (`InRecordCode` of it). -/

@[expose] public section

namespace VG.Proof.AArch64Go

open VG.AArch64

theorem abiPreserved_of_aapcs {s s' : State} (h : AArch64.abiPreserved s s')
    (hd : s'.dit = s.dit) : AArch64Go.abiPreserved s s' := by
  obtain ⟨hr, hsp, _⟩ := h
  refine ⟨fun r hr' => hr r ?_, hsp, hd⟩
  simp only [AArch64Go.preserved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl <;> decide

theorem verified_of_aapcs {c : Prog AArch64.isa} {k : Contract AArch64.isa}
    (hc : c.all (fun i => !i.setsDit) = true) (h : Verified AArch64.target c k) : Verified AArch64Go.target c k := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun s hs => ?_, h₂, h₃⟩
  obtain ⟨t, s', he, ha, hp⟩ := h₁ s hs
  exact ⟨t, s', he, abiPreserved_of_aapcs ha (Exec.dit_of_noSet hc he), hp⟩

open VG.Impl.Frame.AArch64 VG.Impl.Scrub.AArch64 in
theorem callsFramed_goBody {rb : Nat} {cl : Clear} {c : Prog isa} {f : Bool} (h : CallsFramed.P f c) :
    CallsFramed.P f (goBody rb cl c) :=
  CallsFramed.seq (CallsFramed.seq h CallsFramed.block) CallsFramed.block

open VG.Impl.Frame.AArch64 in
/-- Go's frames hold the frame records of the calls in them: what `calls_framed` checks of the
code `c` without them is that the functions it calls hold theirs, nested at most `d` deep. -/
theorem callsFramed_goCalls {rb d : Nat} {c : Prog isa}
    (h : (decide (d < 1022) && CallsFramed.recFramed false d true c) = true) :
    (goCalls rb d c).callsFramed isa.savesFp false = true := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have h := CallsFramed.rec_ok (j := 0) (by rw [Nat.zero_add]; exact h.1) h.2
  unfold goCalls goEntry
  split
  · exact CallsFramed.goFrame (CallsFramed.toGo (callsFramed_goBody h))
  · exact CallsFramed.goData (CallsFramed.toGo (callsFramed_goBody h))

open VG.Impl.Frame.AArch64 in
/-- `Registration.callsInRecord` of Go's frames: their push saves the record. -/
instance {rb d : Nat} {c : Prog isa} : InRecordCode (goCalls rb d c) :=
  ⟨by unfold goCalls goEntry; split <;> rfl⟩

/-- An AAPCS64 artifact's proof, on the Go target. -/
theorem ofAapcs {c : Prog AArch64.isa} {k : Contract AArch64.isa} {b : Nat}
    (hc : c.all (fun i => !i.setsDit) = true) (h : VerifiedScrubbed AArch64.target c k b) : VerifiedScrubbed AArch64Go.target c k b :=
  ⟨verified_of_aapcs hc h.verified, h.noResidue, h.retAbi, h.fpSafe⟩

/-- An AArch64 artifact whose code does not write PSTATE.DIT, as
one of the Go target: the same code, contract and facts, all of which read
only what the two targets share (the ISA model and calling convention), and
`ofAapcs`'s proof. None for other code. The check follows the code of each
function once (`Code.allOnce`), not once per call of it, as compiled code (`codeAny`). -/
def _root_.VG.Artifact.toGoAArch64? (a : Artifact AArch64.target) :
    Option (Artifact AArch64Go.target) :=
  if hc : Impl.Scrub.AArch64.codeAny Instr.setsDit a.code = false then
    some { a with verified := ofAapcs ((Code.allOnce_eq (M := AArch64.isa) _ _).symm.trans (Bool.not_inj hc)) a.verified }
  else none

/-- The implementations of the functions `apis` among the AArch64 artifacts
`as` that Go's dispatchers can choose (`Go.select`) and whose code leaves
PSTATE.DIT alone, as artifacts of the Go target, in their order: what a
registration file of the Go target binds. -/
def _root_.VG.Artifact.toGoAArch64s (apis : List Api) (as : List (Artifact AArch64.target)) :
    List (Artifact AArch64Go.target) :=
  (Go.select apis as).filterMap Artifact.toGoAArch64?

/-- Their `Api`s are among those of `as`: what `spec_apis` declares of a
registration file of the Go target, from the AArch64 ones'. -/
theorem _root_.VG.Artifact.toGoAArch64s_specApis (apis : List Api)
    {as : List (Artifact AArch64.target)} {specs : List Api} (h : ∀ a ∈ as, a.api ∈ specs) :
    ∀ a ∈ Artifact.toGoAArch64s apis as, a.api ∈ specs := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
  unfold Artifact.toGoAArch64? at hab
  split at hab
  · obtain rfl := Option.some.inj hab
    exact h b (List.mem_filter.mp hb).1
  · cases hab

end VG.Proof.AArch64Go
