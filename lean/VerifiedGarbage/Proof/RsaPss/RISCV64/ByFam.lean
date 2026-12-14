module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Wp
public import VerifiedGarbage.Impl.RsaPss.RISCV64
import VerifiedGarbage.Proof.Framework.RISCV64.Syms
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Two
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.Wp
meta import VerifiedGarbage.Impl.RsaPss.RISCV64

/-!
# RSASSA-PSS on RISC-V: the code for a hash function's family

Untrusted: everything here is checked by Lean. `byFam b` with the index `I`
in `t5`, one of `idxs`, runs `b (famOf I)` (`byFam_ok`). Two runs, each with
an index of the same family (not necessarily the same index), leak alike
(`byFam_ct2`): each comparison is of `t5` into `t4`, by the taint analysis,
and gives the same result in both runs (`fam_d0`, `fam_d1`, `fam_d3`). Which
branch each index takes is a finite fact (`fam₀` … `fam₅`), and the shape of
a family's hash function names the family (`fam_shape`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.RISCV64

open VG VG.RISCV64 VG.Impl.RsaPss.RISCV64 VG.Proof.RsaPkcs1Sig.RISCV64

theorem fam₀ : ∀ I < 8, (BitVec.ofNat 64 I == 0) = true → famOf I = 0 := by decide

theorem fam₁ : ∀ I < 8, (BitVec.ofNat 64 I == 0) = false →
    (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = true → famOf I = 1 := by decide

theorem fam₃ : ∀ I < 8, (BitVec.ofNat 64 I == 0) = false → (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = false →
    ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = true → famOf I = 3 := by decide

theorem fam₅ : ∀ I < 8, (BitVec.ofNat 64 I == 0) = false → (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = false →
    ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = false → famOf I = 5 := by decide

section
variable {b : Nat → Prog isa} {I : Nat} (hI : I < 8)
include hI

/-- `byFam b`, with `I` in `t5`, runs `b (famOf I)`. -/
theorem byFam_ok {F : State → Prop} {Q : State → Prop} (h5 : ∀ t, F t → t.gpr .t5 = BitVec.ofNat 64 I)
    (hF : ∀ t t', F t → Only [.t4] t t' → t'.syms = t.syms → F t') (hb : ∀ t, F t → WP isa (b (famOf I)) t Q)
    (t : State) (ht : F t) : WP isa (byFam b) t Q := by
  refine WP.ite _ (eval_zero _ _) (fun c₀ => ?_) (fun c₀ => ?_)
  · rw [h5 t ht] at c₀
    have := hb t ht; rwa [fam₀ I hI c₀] at this
  rw [h5 t ht] at c₀
  refine WP.seq (WP.of_syms (wp_subi (imm := 1) fun t₁ o₁ e₁ => wp_nil fun y₁ => ?_))
  have ht₁ := hF t t₁ ht o₁ y₁
  have g₁ : t₁.gpr .t5 = BitVec.ofNat 64 I := by rw [o₁.get .t5, h5 t ht]
  refine WP.ite _ (eval_zero _ _) (fun c₁ => ?_) (fun c₁ => ?_)
  · rw [e₁, h5 t ht] at c₁
    have := hb t₁ ht₁; rwa [fam₁ I hI c₀ c₁] at this
  rw [e₁, h5 t ht] at c₁
  refine WP.seq (WP.of_syms (wp_subi (imm := 4) fun t₂ o₂ e₂ => wp_srl fun t₃ o₃ e₃ => wp_nil fun y₃ => ?_))
  have ht₃ := hF t₁ t₃ ht₁ (o₂.trans o₃).mono y₃
  refine WP.ite _ (eval_nonzero _ _) (fun c₂ => ?_) (fun c₂ => ?_)
  · rw [e₃, e₂, g₁] at c₂
    have := hb t₃ ht₃; rwa [fam₃ I hI c₀ c₁ c₂] at this
  · rw [e₃, e₂, g₁] at c₂
    have := hb t₃ ht₃; rwa [fam₅ I hI c₀ c₁ c₂] at this

end

/-! ## Two runs with indices of one family -/

theorem fam_d0 : ∀ I < 8, (BitVec.ofNat 64 I == 0) = decide (famOf I = 0) := by decide

theorem fam_d1 : ∀ I < 8, (BitVec.ofNat 64 I == 0) = false →
    (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = decide (famOf I = 1) := by decide

theorem fam_d3 : ∀ I < 8, (BitVec.ofNat 64 I == 0) = false → (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = false →
    ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = decide (famOf I = 3) := by decide

/-- The shape of a family's hash function names the family. -/
theorem fam_shape : ∀ I₁ < 8, ∀ I₂ < 8, (ofIdx (famOf I₁)).b = (ofIdx (famOf I₂)).b →
    (ofIdx (famOf I₁)).N = (ofIdx (famOf I₂)).N → famOf I₁ = famOf I₂ := by decide

theorem famOf_cases : ∀ I < 8, famOf I = 0 ∨ famOf I = 1 ∨ famOf I = 3 ∨ famOf I = 5 := by decide

theorem fam_cert₃ : ∃ hc, (taint.check (VG.RISCV64.Taint.ofRegs []) (.block [.addi .t4 .t5 (-1)]) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem fam_cert₄ : ∃ hc, (taint.check (VG.RISCV64.Taint.ofRegs [])
    (.block [.addi .t4 .t5 (-4), .shift .srl .d .t4 .t4 63]) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-- Two runs of `byFam b`, each with in `t5` an index of the family `fm`
(not necessarily the same index), are two runs of `b fm`: every comparison
gives the same result in both. -/
theorem byFam_ct2 {b : Nat → Prog isa} {α : Type} {Φ : α → State → Prop} {R : State → State → Prop} {fm : Nat}
    (h5 : ∀ a t, Φ a t → ∃ I < 8, t.gpr .t5 = BitVec.ofNat 64 I ∧ famOf I = fm)
    (hsp : ∀ a t₁ t₂, Φ a t₁ → Φ a t₂ → t₁.sp = t₂.sp)
    (hF : ∀ a t t', Φ a t → Only [.t4] t t' → t'.syms = t.syms → Φ a t') (hb : RelCT isa (Two Φ) (b fm) R) :
    RelCT isa (Two Φ) (byFam b) R := by
  have pin : ∀ {Ψ : α → State → Prop}, (∀ a t, Ψ a t → Φ a t) → Pins Ψ [] := fun hΨ a t₁ t₂ h₁ h₂ =>
    ⟨hsp a t₁ t₂ (hΨ a t₁ h₁) (hΨ a t₂ h₂), fun _ h => nomatch h⟩
  have v0 : ∀ a t, Φ a t → (t.gpr .t5 == 0) = decide (fm = 0) := fun a t h => by
    obtain ⟨I, hI, e, hf⟩ := h5 a t h; rw [e, ← hf]; exact fam_d0 I hI
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_zero, eval_zero, v0 a t₁ h₁, v0 a t₂ h₂]) ?_ ?_
  · by_cases hz : fm = 0
    · subst hz; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1, h₂.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
        have := h₁.2; rw [eval_zero, v0 a _ h₁.1] at this; simp [hz] at this
  have z0 : ∀ {a t}, Φ a t → isa.eval (.zero .t5) t = some false → fm ≠ 0 := fun {a t} h e hz => by
    rw [eval_zero, v0 a t h, hz] at e; simp at e
  let P2 := fun a t => (Φ a t ∧ fm ≠ 0) ∧ t.gpr .t4 = t.gpr .t5 - BitVec.ofNat 64 1
  obtain ⟨_, hc₃⟩ := fam_cert₃
  obtain ⟨_, hc₄⟩ := fam_cert₄
  refine RelCT.seq (two_post (Ψ := P2) (two_taint [] (pin fun a t h => h.1) hc₃) fun a t ht =>
    WP.of_syms (wp_subi (imm := 1) fun t' o e => wp_nil fun y =>
      ⟨⟨hF a t t' ht.1 o y, z0 ht.1 ht.2⟩, by rw [e, o.get .t5]⟩)) ?_
  have v1 : ∀ a t, P2 a t → (t.gpr .t4 == 0) = decide (fm = 1) := fun a t h => by
    obtain ⟨I, hI, e, hf⟩ := h5 a t h.1.1
    have n0 := fam_d0 I hI
    rw [hf, decide_eq_false h.1.2] at n0
    rw [h.2, e, ← hf]; exact fam_d1 I hI n0
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_zero, eval_zero, v1 a t₁ h₁, v1 a t₂ h₂]) ?_ ?_
  · by_cases h1 : fm = 1
    · subst h1; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1.1, h₂.1.1.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
        have := h₁.2; rw [eval_zero, v1 a _ h₁.1] at this; simp [h1] at this
  let P4 := fun a t => ((Φ a t ∧ fm ≠ 0) ∧ fm ≠ 1) ∧ t.gpr .t4 = (t.gpr .t5 - BitVec.ofNat 64 4) >>> 63
  refine RelCT.seq (two_post (Ψ := P4) (two_taint [] (pin fun a t h => h.1.1.1) hc₄) fun a t ht =>
    WP.of_syms (wp_subi (imm := 4) fun t' o e => wp_srl fun t'' o' e' => wp_nil fun y =>
      ⟨⟨⟨hF a t t'' ht.1.1.1 (o.trans o').mono y, ht.1.1.2⟩, fun h1 => by
        have := ht.2; rw [eval_zero, v1 a t ht.1, h1] at this; simp at this⟩,
        by rw [e', e, (o.trans o').get .t5]⟩)) ?_
  have v3 : ∀ a t, P4 a t → (t.gpr .t4 != 0) = decide (fm = 3) := fun a t h => by
    obtain ⟨I, hI, e, hf⟩ := h5 a t h.1.1.1
    have n0 := fam_d0 I hI
    rw [hf, decide_eq_false h.1.1.2] at n0
    have n1 := fam_d1 I hI n0
    rw [hf, decide_eq_false h.1.2] at n1
    rw [h.2, e, ← hf]; exact fam_d3 I hI n0 n1
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_nonzero, eval_nonzero, v3 a t₁ h₁, v3 a t₂ h₂]) ?_ ?_
  · by_cases h3 : fm = 3
    · subst h3; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1.1.1, h₂.1.1.1.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
        have := h₁.2; rw [eval_nonzero, v3 a _ h₁.1] at this; simp [h3] at this
  · by_cases h5' : fm = 5
    · subst h5'; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1.1.1, h₂.1.1.1.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
        obtain ⟨I, hI, e, hf⟩ := h5 a _ h₁.1.1.1.1
        have := h₁.2; rw [eval_nonzero, v3 a _ h₁.1] at this
        have h3 : fm ≠ 3 := by simpa using this
        rcases famOf_cases I hI with e' | e' | e' | e' <;> rw [hf] at e'
        exacts [h₁.1.1.1.2 e', h₁.1.1.2 e', h3 e', h5' e']

end VG.Proof.RsaPss.RISCV64
