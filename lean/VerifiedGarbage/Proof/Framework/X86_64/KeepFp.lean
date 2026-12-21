module

public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# Code that leaves `rbp` alone

`rbp` is the caller's frame pointer throughout code of which no instruction
writes it (`noFp`), so the invariants of its proof need not say so:
`WP.gprPreserved_fp` adds it to what the proof shows of the other registers
the calling convention preserves.
-/

@[expose] public section

namespace VG.X86_64

/-- No instruction of `c`, or of the functions it calls, writes `rbp`. -/
def noFp (c : Prog isa) : Bool := c.all fun i => !Taint.clobbers i .rbp

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .rbp = s.gpr .rbp :=
  Exec.gpr (fun i hi => by simpa using Code.all_instrs hc i hi) h

/-- What code that never writes `rbp` leaves may be shown from `rbp` being as it was. -/
theorem WP.of_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.gpr .rbp = s.gpr .rbp → Q s') : WP isa c s Q :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q (Exec.fp hc e)⟩

/-- `gprPreserved`, but for `rbp`. -/
def gprPreservedButFp (s s' : State) : Prop :=
  (∀ r ∈ calleeSaved, r ≠ .rbp → s'.gpr r = s.gpr r) ∧
    s'.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64

theorem WP.gprPreserved_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => gprPreservedButFp s s' ∧ Q s') : WP isa c s fun s' => gprPreserved s s' ∧ Q s' := by
  refine WP.of_fp hc (WP.mono h fun s' ⟨⟨hr, hm⟩, q⟩ hbp => ⟨⟨fun r hr' => ?_, hm⟩, q⟩)
  by_cases h : r = .rbp
  · rw [h, hbp]
  · exact hr r hr' h

end VG.X86_64
