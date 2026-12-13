module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.X86_64Scal
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# x86-64: code that does not write an `xmm` register

`keepsXCode x` holds of code whose every instruction leaves the SSE register `x` as it is
(`keepsXI x`): `scalarI`'s, the SSE operations and loads of another register, and the stores of
one. Such code leaves `x` as it is (`WP.xKeep`), which a proof that keeps a value there (a
register saved in `x` around code that uses it) need not state of every step.
-/

@[expose] public section

namespace VG.X86_64

/-- The instructions that leave `xmm` register `x` as it is: `scalarI`'s, the SSE operations and
the 16-byte loads of another register, and the 16-byte stores. -/
def keepsXI (x : XReg) : Instr → Bool
  | .xop op => op.dst != x
  | .movdquLoad d _ => d != x
  | .movdquStore .. => true
  | i => scalarI i

/-- Whether every instruction of `c`, and of the functions it calls, is in `keepsXI x`, with no
frames. -/
def keepsXCode (x : XReg) : Prog isa → Bool
  | .block is => is.all (keepsXI x)
  | .seq a b => keepsXCode x a && keepsXCode x b
  | .ite _ a b => keepsXCode x a && keepsXCode x b
  | .loop b _ => keepsXCode x b
  | .call _ b => keepsXCode x b
  | _ => false

theorem exec_keepsX {x : XReg} {i : Instr} (hi : keepsXI x i = true) {s t : State} (h : exec i s = some t) :
    t.xmm x = s.xmm x := by
  cases i
  case xop op =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; exact Taint.XOp.exec_xmm hi s
  case movdquLoad d m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    simp only [State.setXmm, Ne.symm hi, ↓reduceIte]
  case movdquStore m r =>
    simp only [reduceExec, State.store128] at h
    split at h
    · cases h; rfl
    · cases h
  all_goals exact congrFun (exec_vec (by simpa only [keepsXI] using hi) h).1 x

theorem execBlock_keepsX {x : XReg} : ∀ {is : List Instr}, is.all (keepsXI x) = true → ∀ {s s' : State}
    {t : List Leak}, execBlock isa is s = some (s', t) → s'.xmm x = s.xmm x
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1]
      exact (execBlock_keepsX hs.2 h).trans (exec_keepsX hs.1 he)

theorem exec_keepsXCode {x : XReg} {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hc : keepsXCode x c = true) : s'.xmm x = s.xmm x := by
  revert hc
  induction h with
  | icall | icallNext => intro hc; simp only [keepsXCode, Bool.false_eq_true] at hc
  | block e => exact fun hc => execBlock_keepsX hc e
  | seq _ _ ih₁ ih₂ =>
    intro hc
    simp only [keepsXCode, Bool.and_eq_true] at hc
    exact (ih₂ hc.2).trans (ih₁ hc.1)
  | iteT _ _ ih => intro hc; simp only [keepsXCode, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => intro hc; simp only [keepsXCode, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => intro hc; exact (ih₂ hc).trans (ih₁ hc)
  | call hc₁ _ hr ih =>
    intro hc
    obtain a := ih hc
    simp only [isa, call, Option.some.injEq] at hc₁
    subst hc₁
    simp only [isa, ret] at hr
    split at hr <;> cases hr
    exact a
  | frame => intro hc; simp only [keepsXCode, Bool.false_eq_true] at hc

/-- Code of `keepsXI x` keeps `x`. -/
theorem WP.xKeep {x : XReg} {c : Prog isa} (hc : keepsXCode x c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s Q) : WP isa c s fun t => Q t ∧ t.xmm x = s.xmm x :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q, exec_keepsXCode e hc⟩

end VG.X86_64
