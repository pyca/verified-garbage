module

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.KeepFp

/-! # Alignment padding before code (RISC-V)

`align k` is a NOP in the model that accesses no memory (`TCB/RISCV64/Isa.lean`),
so code that starts with it runs as the code after it, with the same
trace: what a function's proof states of its code holds of the code with
`align k` first, as a function places it to align its start. -/

@[expose] public section

namespace VG.RISCV64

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
  obtain ⟨v, n, a, f⟩ := h
  refine ⟨verified_align k v, ?_, ?_, ?_⟩
  · change NoResidue (.seq (.block [.align k]) c) K r
    unfold NoResidue
    rw [exec_align_seq]
    exact n
  · unfold RetAbi at *
    change ∀ ty f, _ → _ → ∀ s t s', K.pre s → Exec isa (.seq (.block [.align k]) c) s t s' → _
    rw [exec_align_seq]
    exact a
  · have hk : isa.KeepsFp (.align k) := keepsFp_of (by simp only [dstOf]; exact nofun)
    have fs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := f.sets
    have hb : Code.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false (.block [Instr.align k] : Prog isa) := by
      simp only [Code.fpSafe, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil]
      exact ⟨hk, fun _ h => h.elim⟩
    have hs : Code.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false (.seq (.block [.align k]) c) := by
      simp only [Code.fpSafe]; exact ⟨hb, fs⟩
    have hkept : ∀ s t s', K.pre s → Exec isa (.seq (.block [.align k]) c) s t s' → isa.fp s' = isa.fp s := by
      rw [exec_align_seq]; exact f.kept
    exact ⟨hs, hkept⟩

/-- What a function's outputs reveal, for its code with `align k` first. -/
theorem publicOut_align {A : Abi isa} {sig : Sig} {o : PublicOut sig} {c : Prog isa} {K : Contract isa}
    (k : Nat) (h : o.Of A c K) : o.Of A (.seq (.block [.align k]) c) K := by
  unfold PublicOut.Of at *
  rw [exec_align_seq]
  exact h

/-- Padding of `ori t0, t0, 0` (4 bytes) and `addi t0, t0, 0` (2 bytes, compressed) leaves the
state as it is. -/
theorem wp_nops : ∀ (l : List Instr), (∀ i ∈ l, i = .logicImm .or .t0 .t0 0 ∨ i = .addi .t0 .t0 0) →
    ∀ s, WP isa (.block l) s (· = s)
  | [], _, s => WP.block_nil rfl
  | i :: l, h, s => by
    rcases h i List.mem_cons_self with rfl | rfl
    · refine Steps.WP.cons (exec_logicImm (by decide)) ?_
      simp only [BitVec.ofInt_ofNat, BitVec.or_zero, ByteLoad.write_self]
      exact wp_nops l (fun j hj => h j (List.mem_cons_of_mem _ hj)) s
    · refine Steps.WP.cons (exec_addi (by decide)) ?_
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero, ByteLoad.write_self]
      exact wp_nops l (fun j hj => h j (List.mem_cons_of_mem _ hj)) s

end VG.RISCV64
