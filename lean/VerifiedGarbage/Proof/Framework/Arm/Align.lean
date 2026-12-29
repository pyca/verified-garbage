module

public import VerifiedGarbage.Proof.Framework.Arm.FpSafe
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.RelCT

/-! # Alignment padding before code (ARMv7)

`align k` is a NOP in the model that accesses no memory (`TCB/Arm/Isa.lean`),
so code that starts with it runs as the code after it, with the same
trace: what a function's proof states of its code holds of the code with
`align k` first, as a function places it to align its start. -/

@[expose] public section

namespace VG.Arm

/-- Code after `align k` runs as the code itself. -/
theorem exec_align_seq {k : Nat} {c : Prog isa} :
    Exec isa (.seq (.block [.align k]) c) = Exec isa c := by
  funext s t s'
  apply propext
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₁ with
      | block e =>
        cases e
        exact h₂
  · intro h
    rw [← List.nil_append t]
    exact Exec.seq (Exec.block rfl) h

/-- What code with `align k` first leads to is what the code leads to. -/
theorem wp_align {k : Nat} {c : Prog isa} {s : State} {Q : State → Prop} :
    WP isa (.seq (.block [.align k]) c) s Q ↔ WP isa c s Q := by
  unfold WP
  rw [exec_align_seq]

/-- Code with `align k` first leaks what the code leaks. -/
theorem relCT_align {k : Nat} {c : Prog isa} {P Q : State → State → Prop} :
    RelCT isa P (.seq (.block [.align k]) c) Q ↔ RelCT isa P c Q := by
  unfold RelCT
  rw [exec_align_seq]

/-- A function's proof, for its code with `align k` first. -/
theorem verified_align {c : Prog isa} {K : Contract isa} (k : Nat) (h : Verified target c K) :
    Verified target (.seq (.block [.align k]) c) K := by
  unfold Verified ConstantTime at *
  change (∀ s, K.pre s → ∃ t s', Exec isa (.seq (.block [.align k]) c) s t s' ∧ _) ∧
    (∀ s₁ s₂ t₁ t₂ s₁' s₂', _ → _ → _ → Exec isa (.seq (.block [.align k]) c) s₁ t₁ s₁' →
      Exec isa (.seq (.block [.align k]) c) s₂ t₂ s₂' → t₁ = t₂) ∧ _
  rw [exec_align_seq]
  exact h

/-- A registered function's proof, for its code with `align k` first. -/
theorem verifiedScrubbed_align {c : Prog isa} {K : Contract isa} {r : Nat} (k : Nat)
    (h : VerifiedScrubbed target c K r) : VerifiedScrubbed target (.seq (.block [.align k]) c) K r := by
  obtain ⟨v, n, a, fp⟩ := h
  refine ⟨verified_align k v, ?_, ?_, fpSafe_of_verified (verified_align k v)
    ⟨fpSafe_of_fpOk (c := .block [.align k]) rfl, fp.sets⟩⟩
  · change NoResidue (.seq (.block [.align k]) c) K r
    unfold NoResidue
    rw [exec_align_seq]
    exact n
  · unfold RetAbi at *
    change ∀ ty f, _ → _ → ∀ s t s', K.pre s → Exec isa (.seq (.block [.align k]) c) s t s' → _
    rw [exec_align_seq]
    exact a

/-- What a function's outputs reveal, for its code with `align k` first. -/
theorem publicOut_align {A : Abi isa} {sig : Sig} {o : PublicOut sig} {c : Prog isa} {K : Contract isa}
    (k : Nat) (h : o.Of A c K) : o.Of A (.seq (.block [.align k]) c) K := by
  unfold PublicOut.Of at *
  rw [exec_align_seq]
  exact h

end VG.Arm
