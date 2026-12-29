module

public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.TCB.Arm.Target

/-!
# The callee-saved registers of code that never writes `r11` (ARMv7)

Code that restores the callee-saved registers but `r11`, and never writes
`r11`, keeps them all.
-/

-- separate module: `KeepFp`, which every ARM proof uses, does not need the target.

@[expose] public section

namespace VG.Arm

/-- `r11` after code that never writes it, with what else holds. -/
theorem WP.and_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => s'.gpr .r11 = s.gpr .r11 ∧ Q s' :=
  WP.of_fp hc (WP.mono h fun _ q e => ⟨e, q⟩)

/-- The callee-saved registers of code that restores all but `r11`. -/
theorem WP.preserved_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => (∀ r ∈ preserved, r ≠ .r11 → s'.gpr r = s.gpr r) ∧ Q s') :
    WP isa c s fun s' => (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ Q s' :=
  WP.of_fp hc (WP.mono h fun _ q e => ⟨regs_fp q.1 e, q.2⟩)

/-- What the calling convention asks, but for `r11`. -/
def restPreserved (s s' : State) : Prop :=
  (∀ r ∈ preserved, r ≠ .r11 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp

theorem restPreserved.abi {s s' : State} (h : restPreserved s s') (hfp : s'.gpr .r11 = s.gpr .r11) :
    abiPreserved s s' := ⟨regs_fp h.1 hfp, h.2⟩

/-- `abiPreserved` of code that restores the callee-saved registers but `r11`. -/
theorem WP.abi_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => restPreserved s s' ∧ Q s') :
    WP isa c s fun s' => abiPreserved s s' ∧ Q s' :=
  WP.of_fp hc (WP.mono h fun _ q e => ⟨q.1.abi e, q.2⟩)

end VG.Arm
