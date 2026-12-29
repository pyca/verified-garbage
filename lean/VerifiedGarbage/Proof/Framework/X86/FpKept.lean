module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp

/-!
# `ebp` across code that calls a function with a frame record

A function with a frame record (`Impl/Frame/X86.lean`) writes `ebp`, so `noFp` is false of code that calls it.
That the call restores `ebp` is part of the function's contract. These lemmas put the two together, step by step.
-/

public section

namespace VG.X86

theorem WP.and {c : Prog isa} {s : State} {P Q : State → Prop} (hp : WP isa c s P) (hq : WP isa c s Q) :
    WP isa c s fun s' => P s' ∧ Q s' := by
  obtain ⟨t, s', e, p⟩ := hp
  obtain ⟨t', s'', e', q⟩ := hq
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨t, s', e, p, q⟩

/-- What code leaves, and that `ebp` is as it was, for code that never writes it. -/
theorem WP.fp_kept {c : Prog isa} (hc : noFp c = true) {s : State} {P : State → Prop} (h : WP isa c s P) :
    WP isa c s fun s' => P s' ∧ s'.gpr .ebp = s.gpr .ebp :=
  WP.of_fp hc (WP.mono h fun _ p e => ⟨p, e⟩)

end VG.X86
