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
in `t5`, one of `idxs`, runs `b (famOf I)` (`byFam_ok`), and two runs with
the same `I` leak alike (`byFam_ct`): each comparison is of `t5` into `t4`,
by the taint analysis with `t5` public (`fam_cert₁`, `fam_cert₂`), and its
branch on a public value. Which branch each index takes is a finite fact
(`fam₀` … `fam₅`).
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

theorem fam_cert₁ : ∃ hc, (taint.check (VG.RISCV64.Taint.ofRegs [.t5]) (.block [.addi .t4 .t5 (-1)]) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem fam_cert₂ : ∃ hc, (taint.check (VG.RISCV64.Taint.ofRegs [.t5])
    (.block [.addi .t4 .t5 (-4), .shift .srl .d .t4 .t4 63]) hc).isSome = true :=
  ⟨_, by taint_decide⟩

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

/-- Two runs of `byFam b`, with `I` in `t5`, are two runs of `b (famOf I)`. -/
theorem byFam_ct {α : Type} {Φ : α → State → Prop} {R : State → State → Prop}
    (h5 : ∀ a t, Φ a t → t.gpr .t5 = BitVec.ofNat 64 I) (hsp : ∀ a t₁ t₂, Φ a t₁ → Φ a t₂ → t₁.sp = t₂.sp)
    (hF : ∀ a t t', Φ a t → Only [.t4] t t' → t'.syms = t.syms → Φ a t') (hb : RelCT isa (Two Φ) (b (famOf I)) R) :
    RelCT isa (Two Φ) (byFam b) R := by
  have pin : ∀ {Ψ : α → State → Prop}, (∀ a t, Ψ a t → Φ a t) → Pins Ψ [.t5] := fun hΨ a t₁ t₂ h₁ h₂ =>
    ⟨hsp a t₁ t₂ (hΨ a t₁ h₁) (hΨ a t₂ h₂), fun r hr => by
      rw [List.mem_singleton.mp hr, h5 a t₁ (hΨ a t₁ h₁), h5 a t₂ (hΨ a t₂ h₂)]⟩
  obtain ⟨_, hc₁⟩ := fam_cert₁
  obtain ⟨_, hc₂⟩ := fam_cert₂
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_zero, eval_zero, h5 a t₁ h₁, h5 a t₂ h₂]) ?_ ?_
  · by_cases c₀ : (BitVec.ofNat 64 I == 0) = true
    · rw [fam₀ I hI c₀] at hb; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1, h₂.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => c₀ (by
        have := h₁.2; rw [eval_zero, h5 a _ h₁.1] at this; exact Option.some.inj this)
  by_cases c₀ : (BitVec.ofNat 64 I == 0) = true
  · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
      have := h₁.2; rw [eval_zero, h5 a _ h₁.1, c₀] at this; exact Bool.noConfusion (Option.some.inj this)
  obtain c₀ : (BitVec.ofNat 64 I == 0) = false := by simpa using c₀
  let Ψ₁ : α → State → Prop := fun a t => Φ a t ∧ t.gpr .t4 = BitVec.ofNat 64 I - BitVec.ofNat 64 1
  refine RelCT.seq (two_post (Ψ := Ψ₁) (two_taint [.t5] (pin fun a t h => h.1) hc₁)
    fun a t ht => WP.of_syms (wp_subi (imm := 1) fun t' o e => wp_nil fun y => ⟨hF a t t' ht.1 o y,
      by rw [e, h5 a t ht.1]⟩)) ?_
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_zero, eval_zero, h₁.2, h₂.2]) ?_ ?_
  · by_cases c₁ : (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = true
    · rw [fam₁ I hI c₀ c₁] at hb; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1, h₂.1.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => c₁ (by
        have := h₁.2; rw [eval_zero, h₁.1.2] at this; exact Option.some.inj this)
  by_cases c₁ : (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = true
  · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
      have := h₁.2; rw [eval_zero, h₁.1.2, c₁] at this; exact Bool.noConfusion (Option.some.inj this)
  obtain c₁ : (BitVec.ofNat 64 I - BitVec.ofNat 64 1 == 0) = false := by simpa using c₁
  let Ψ₂ : α → State → Prop := fun a t => Φ a t ∧
    t.gpr .t4 = (BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63
  refine RelCT.seq (two_post (Ψ := Ψ₂) (two_taint [.t5] (pin fun a t h => h.1.1) hc₂)
    fun a t ht => WP.of_syms (wp_subi (imm := 4) fun t' o e => wp_srl fun t'' o' e' => wp_nil fun y =>
      ⟨hF a t t'' ht.1.1 (o.trans o').mono y, by rw [e', e, h5 a t ht.1.1]⟩)) ?_
  refine two_ite (fun a t₁ t₂ h₁ h₂ => by rw [eval_nonzero, eval_nonzero, h₁.2, h₂.2]) ?_ ?_
  · by_cases c₂ : ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = true
    · rw [fam₃ I hI c₀ c₁ c₂] at hb; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1, h₂.1.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => c₂ (by
        have := h₁.2; rw [eval_nonzero, h₁.1.2] at this; exact Option.some.inj this)
  · by_cases c₂ : ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = true
    · exact RelCT.of_false fun _ _ ⟨a, h₁, _⟩ => by
        have := h₁.2; rw [eval_nonzero, h₁.1.2, c₂] at this; exact Bool.noConfusion (Option.some.inj this)
    · obtain c₂ : ((BitVec.ofNat 64 I - BitVec.ofNat 64 4) >>> 63 != 0) = false := by simpa using c₂
      rw [fam₅ I hI c₀ c₁ c₂] at hb; exact hb.mono (fun _ _ ⟨a, h₁, h₂⟩ => ⟨a, h₁.1.1, h₂.1.1⟩) fun _ _ h => h

end

end VG.Proof.RsaPss.RISCV64
