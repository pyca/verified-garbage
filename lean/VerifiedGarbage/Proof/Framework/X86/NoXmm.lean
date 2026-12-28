/- The XMM registers across code that writes none. -/
module

public import VerifiedGarbage.TCB.X86.Isa
public import VerifiedGarbage.Proof.Framework.Semantics

/-! # Code that writes no XMM register

`scalarP c`: no instruction of `c`, of its calls and frames too, writes an
XMM register, so `c` keeps them all (`Exec.xmm_scalar`, `WP.keepX`): code
that keeps values in XMM registers across calls of scalar functions. -/

@[expose] public section

namespace VG.X86.NoXmm

open VG VG.X86

/-- An instruction that writes no XMM register. -/
def scalarI : Instr → Bool
  | .movdquLoad .. | .movqLoad .. | .movdquTbl .. | .movqTbl .. | .xop _ | .mop _ | .pmuludq .. | .pmullw ..
  | .pmulhw .. => false
  | _ => true

/-- Code, its calls and frames too, whose instructions write no XMM register. -/
def scalarP : Prog isa → Bool
  | .block is => is.all scalarI
  | .seq a b => scalarP a && scalarP b
  | .ite _ a b => scalarP a && scalarP b
  | .loop b _ => scalarP b
  | .call _ b => scalarP b
  | .frame _ b _ => scalarP b
  | _ => false

theorem alu_xmm {op : AluOp} {d : Reg} {src : Src} {s s' : State} (h : execAlu op d src s = some s') :
    s'.xmm = s.xmm := by
  unfold execAlu at h
  cases hr : readSrc s src with
  | none => rw [hr] at h; simp at h
  | some b =>
    rw [hr, Option.bind_some] at h
    cases op <;> dsimp only at h
    all_goals first
      | (cases h; rfl)
      | (obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)

theorem shift_xmm {op : ShiftOp} {d : Reg} {n : Nat} {s s' : State} (h : execShift op d n s = some s') :
    s'.xmm = s.xmm := by
  unfold execShift at h
  split at h
  · cases op <;> dsimp only at h <;> (cases h; rfl)
  · simp at h

theorem store_xmm {s s' : State} {f : State → Option State} (hf : ∀ t, f s = some t → t.xmm = s.xmm)
    (h : f s = some s') : s'.xmm = s.xmm := hf _ h

theorem exec_xmm {i : Instr} {s s' : State} (hi : scalarI i = true) (h : exec i s = some s') : s'.xmm = s.xmm := by
  cases i with
  | mov d src => obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | store m r =>
    simp only [exec, State.store32] at h; split at h
    · cases h; rfl
    · simp at h
  | alu op d src => exact alu_xmm h
  | shift op d n => exact shift_xmm h
  | bswap d => cases h; rfl
  | movzx8 d m => obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | store8 m r =>
    simp only [exec, State.store8] at h; split at h
    · cases h; rfl
    · simp at h
  | mul r => cases h; rfl
  | imul3 d r v => cases h; rfl
  | movdX d r => cases h; rfl
  | movdquStore m r =>
    simp only [exec, State.store128] at h; split at h
    · cases h; rfl
    · simp at h
  | movqStore m r =>
    simp only [exec, State.store64] at h; split at h
    · cases h; rfl
    · simp at h
  | mmxStore m r =>
    simp only [exec] at h; split at h
    · simp only [State.store64] at h; split at h
      · cases h; rfl
      · simp at h
    · simp at h
  | movdquLoad | movqLoad | movdquTbl | movqTbl | xop | mop | pmuludq | pmullw | pmulhw =>
    simp [scalarI] at hi
  | symPush | push | pop | alloc | free | allocDyn | freeDyn | callr | mmxEnter | mcdtEnter | mcdtLeave
  | emms =>
    simp [exec] at h
  | align k => cases h; rfl

theorem execBlock_xmm : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    is.all scalarI = true → execBlock isa is s = some (s', t) → s'.xmm = s.xmm
  | [], s, s', t, _, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | i :: is, s, s', t, hw, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hw
    simp only [execBlock] at h
    split at h
    · simp at h
    · rename_i s₁ h₁
      obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      rw [execBlock_xmm hw.2 hp, exec_xmm hw.1 h₁]

theorem pushRegs_xmm : ∀ (s : State) (rs : List Reg), (pushRegs s rs).xmm = s.xmm
  | _, [] => rfl
  | _, _ :: rs => (pushRegs_xmm _ rs).trans rfl

theorem popReg_xmm : ∀ (s : State) (r : Reg) (k : Nat), (popReg s r k).xmm = s.xmm
  | _, _, 0 => rfl
  | _, r, k + 1 => (popReg_xmm _ r k).trans rfl

theorem push_xmm {i : Instr} {s s' : State} (h : push i s = some s') : s'.xmm = s.xmm := by
  cases i <;> simp only [push] at h <;> (try split at h) <;> (try simp at h)
  all_goals first
    | (cases h; rfl)
    | (cases h; exact pushRegs_xmm _ _)

theorem pop_xmm {i : Instr} {s₁ s₂ s' : State} (h : pop i s₁ s₂ = some s') : s'.xmm = s₂.xmm := by
  cases i <;> simp only [pop] at h <;> (try split at h) <;> (try split at h) <;> (try simp at h)
  all_goals first
    | (cases h; rfl)
    | (cases h; exact popReg_xmm _ _ _)

/-- Scalar code keeps the XMM registers. -/
theorem Exec.xmm_scalar {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    scalarP c = true → s'.xmm = s.xmm := by
  induction h with
  | block he => intro hc; exact execBlock_xmm hc he
  | seq _ _ ih₁ ih₂ =>
    intro hc; simp only [scalarP, Bool.and_eq_true] at hc; rw [ih₂ hc.2, ih₁ hc.1]
  | iteT _ _ ih => intro hc; simp only [scalarP, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => intro hc; simp only [scalarP, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => intro hc; exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => intro hc; rw [ih₂ hc, ih₁ hc]
  | @call _ _ s s₁ s₂ s' _ hc₁ _ hr ih =>
    intro hc
    simp only [scalarP] at hc
    have e1 : s₁.xmm = s.xmm := by
      simp only [isa, call, Option.some.injEq] at hc₁; subst hc₁; rfl
    have e2 : s'.xmm = s₂.xmm := by
      simp only [isa, ret] at hr; split at hr
      · cases hr; rfl
      · simp at hr
    rw [e2, ih hc, e1]
  | frame hp _ hq ih =>
    intro hc
    simp only [scalarP] at hc
    rw [pop_xmm hq, ih hc, push_xmm hp]
  | icall | icallNext => intro hc; simp [scalarP] at hc

/-- `WP` of scalar code, and the XMM registers kept. -/
theorem WP.keepX {c : Prog isa} {s : State} {Q : State → Prop} (hc : scalarP c = true) (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ s'.xmm = s.xmm := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.xmm_scalar he hc⟩

end VG.X86.NoXmm
