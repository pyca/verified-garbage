module

public import VerifiedGarbage.Proof.Framework.Flat
import VerifiedGarbage.Proof.Framework.Merge

/-!
# Code up to how its sequences nest

`Code.nf c` is `c` with every sequence, in it and in the code its branches,
loops, calls and frames run, written as one right-nested list of the
programs that are not sequences (`Code.seqL`): codes that differ only in how
their sequences nest have one `nf`. A code and its `nf` run the same and leak
the same trace (`exec_nf`), so two codes with the same `nf` do
(`Exec.iff_of_nf_eq`): code that runs a run of pieces as a call of one
function is, inlined, the code it was made from up to how its sequences nest,
and a proof of one is a proof of the other (`ConstantTime.of_nf_eq`).
-/

@[expose] public section

namespace VG

variable {I C : Type}

/-- The programs of `c` in order, every sequence split, and the code inside
each in that form too. -/
def Code.nfL : Code I C → List (Code I C)
  | .seq a b => a.nfL ++ b.nfL
  | .ite c t e => [.ite c (Code.seqL t.nfL) (Code.seqL e.nfL)]
  | .loop b c => [.loop (Code.seqL b.nfL) c]
  | .call n b => [.call n (Code.seqL b.nfL)]
  | .frame i b j => [.frame i (Code.seqL b.nfL) j]
  | c => [c]

/-- `c` up to how its sequences nest. -/
def Code.nf (c : Code I C) : Code I C := Code.seqL c.nfL

variable {M : ISA}

theorem exec_seqL_single {c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (Code.seqL [c]) s t s' ↔ Exec M c s t s' := by
  simp only [Code.seqL]
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => obtain ⟨rfl, rfl⟩ := exec_nil_iff.mp h₂; rw [List.append_nil]; exact h₁
  · intro h; rw [← List.append_nil t]; exact .seq h (.block rfl)

theorem Exec.ite_mono {c : M.Cond} {t₀ e₀ t₁ e₁ : Prog M}
    (ht : ∀ {s t s'}, Exec M t₀ s t s' → Exec M t₁ s t s')
    (he : ∀ {s t s'}, Exec M e₀ s t s' → Exec M e₁ s t s') {s s' : M.State} {t : List Leak}
    (h : Exec M (.ite c t₀ e₀) s t s') : Exec M (.ite c t₁ e₁) s t s' := by
  cases h with
  | iteT hc h => exact .iteT hc (ht h)
  | iteF hc h => exact .iteF hc (he h)

theorem Exec.call_mono {n : String} {b₀ b₁ : Prog M}
    (hb : ∀ {s t s'}, Exec M b₀ s t s' → Exec M b₁ s t s') {s s' : M.State} {t : List Leak}
    (h : Exec M (.call n b₀) s t s') : Exec M (.call n b₁) s t s' := by
  cases h with
  | call hc h hr => exact .call hc (hb h) hr

theorem Exec.frame_mono {i j : M.Instr} {b₀ b₁ : Prog M}
    (hb : ∀ {s t s'}, Exec M b₀ s t s' → Exec M b₁ s t s') {s s' : M.State} {t : List Leak}
    (h : Exec M (.frame i b₀ j) s t s') : Exec M (.frame i b₁ j) s t s' := by
  cases h with
  | frame hp h hq => exact .frame hp (hb h) hq

/-- A code and its `nf` run the same and leak the same trace. -/
theorem exec_nf {c : Prog M} : ∀ {s s' : M.State} {t : List Leak}, Exec M c s t s' ↔ Exec M c.nf s t s' := by
  induction c with
  | seq a b iha ihb =>
    intro s s' t
    simp only [Code.nf, Code.nfL] at iha ihb ⊢
    rw [exec_seqL_append]
    constructor
    · intro h
      cases h with
      | seq h₁ h₂ => exact ⟨_, _, _, rfl, iha.mp h₁, ihb.mp h₂⟩
    · rintro ⟨t₁, t₂, u, rfl, e₁, e₂⟩
      exact .seq (iha.mpr e₁) (ihb.mpr e₂)
  | ite c t e iht ihe =>
    intro s s' tr
    simp only [Code.nf, Code.nfL] at iht ihe ⊢
    rw [exec_seqL_single]
    exact ⟨Exec.ite_mono iht.mp ihe.mp, Exec.ite_mono iht.mpr ihe.mpr⟩
  | loop b c ih =>
    intro s s' t
    simp only [Code.nf, Code.nfL] at ih ⊢
    rw [exec_seqL_single]
    exact ⟨Exec.loop_mono fun _ _ _ => ih.mp, Exec.loop_mono fun _ _ _ => ih.mpr⟩
  | call n b ih =>
    intro s s' t
    simp only [Code.nf, Code.nfL] at ih ⊢
    rw [exec_seqL_single]
    exact ⟨Exec.call_mono ih.mp, Exec.call_mono ih.mpr⟩
  | frame i b j ih =>
    intro s s' t
    simp only [Code.nf, Code.nfL] at ih ⊢
    rw [exec_seqL_single]
    exact ⟨Exec.frame_mono ih.mp, Exec.frame_mono ih.mpr⟩
  | block l =>
    intro s s' t
    simp only [Code.nf, Code.nfL]
    exact exec_seqL_single.symm
  | icall i n b nx =>
    intro s s' t
    simp only [Code.nf, Code.nfL]
    exact exec_seqL_single.symm

/-- Two codes with the same `nf` run the same and leak the same trace. -/
theorem Exec.iff_of_nf_eq {c d : Prog M} (h : c.nf = d.nf) {s s' : M.State} {t : List Leak} :
    Exec M c s t s' ↔ Exec M d s t s' := by
  rw [exec_nf, h, ← exec_nf]

/-- Constant time of a code is that of any code with the same `nf`. -/
theorem ConstantTime.of_nf_eq {c d : Prog M} (h : c.nf = d.nf) {P : M.State → Prop}
    {Q : M.State → M.State → Prop} (hd : ConstantTime M P Q d) : ConstantTime M P Q c :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ =>
    hd s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ((Exec.iff_of_nf_eq h).mp e₁) ((Exec.iff_of_nf_eq h).mp e₂)

end VG
