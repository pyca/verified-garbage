module

public import VerifiedGarbage.Impl.Dsa.Arm.Validate
public import VerifiedGarbage.Proof.Framework.Arm.Keep
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Dsa.SameTrace
public import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Mont.Arm.Dyn.Timing

/-! # DSA on 32-bit ARM: a piece called as a function, the working space's base passed in `r0`

`viaR0 nm body` (`Impl/Dsa/Arm/Validate.lean`) copies `r12`, the working
space's base, to `r0`, and calls `nm`, which moves it back to `r12` and runs
`body`; no instruction of `body` writes `lr` (`WP.keep`), so it returns with
the return address the call gave it. So `body` runs from a state that differs
from the caller's only in `r0`, `lr` and the flags (`wp_viaR0`), and the call
leaks what `body` leaks (`viaR0_trace`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Proof.X25519.Arm VG.Impl.Dsa.Arm.Validate

/-- Every register but `lr`. -/
abbrev notLr : List Reg := [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- The state `body` starts from: the caller's but `r0`, `lr` and the flags. -/
theorem viaR0_entry {s s₁ u : State} (u₁ : Upd s s₁ .r0 (s.gpr .r12))
    (u₂ : Upd s₁.callEntry u .r12 (s₁.callEntry.gpr .r0)) : Rest [.r0, .lr] s u ∧ u.mem = s.mem := by
  refine ⟨⟨fun r hr => ?_, by rw [u₂.rd, ← u₁.rd]; rfl, ?_, ?_⟩, by
    rw [u₂.mem, State.callEntry_mem, u₁.mem]⟩
  · by_cases h12 : r = .r12
    · subst h12
      rw [u₂.gpr, State.callEntry_gpr _ (by decide), u₁.gpr]
    · rw [u₂.other _ h12, State.callEntry_gpr _ (by
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h12, fun e => hr (by simp [e])⟩), u₁.other _ (fun e => hr (by simp [e]))]
  · rw [u₂.wr, ← u₁.wr]; rfl
  · rw [u₂.sp, ← u₁.sp]; rfl

theorem wp_viaR0 {nm : String} {body : Prog isa} {s : State} {Q : State → Prop}
    (hw : writesOnly notLr body = true) (hn : body.noCalls = true)
    (h : ∀ u, Rest [.r0, .lr] s u → u.mem = s.mem → WP isa body u Q) : WP isa (viaR0 nm body) s Q := by
  refine WP.seq (wp_mov (op2_reg _ _) fun s₁ u₁ => WP.block_nil ?_)
  obtain ⟨tr, t, he, hl, hq⟩ : WP isa (.seq (.block [.mov .r12 (.reg .r0)]) body) s₁.callEntry
      fun t => t.gpr .lr = s₁.callEntry.gpr .lr ∧ Q t := by
    refine WP.seq (wp_mov (op2_reg _ _) fun u u₂ => WP.block_nil ?_)
    obtain ⟨R, M⟩ := viaR0_entry u₁ u₂
    exact WP.mono (WP.keep notLr (h u R M) hw hn) fun t ⟨q, r⟩ =>
      ⟨by rw [r.gpr .lr (by decide), u₂.other _ (by decide)], q⟩
  exact ⟨_, t, .call (call_callEntry s₁) he (by show (if _ then _ else _) = _; rw [ite_eq_left hl]), hq⟩

private theorem mov_trace {d r : Reg} {s₁ s₂ : State} :
    SameTrace isa (.block [.mov d (.reg r)]) s₁ s₂ :=
  SameTrace.of_relCT (Mont.Arm.Dyn.relCT_of_check (τ := VG.Arm.Taint.ofRegs []) (σ := VG.Arm.Taint.ofRegs [])
      (h := .block []) (by cases d <;> cases r <;> decide))
    (VG.Arm.Taint.agree_ofRegs fun _ h => nomatch h)

theorem viaR0_trace {nm : String} {body : Prog isa} {s₁ s₂ : State}
    (h : ∀ u₁ u₂, Rest [.r0, .lr] s₁ u₁ → u₁.mem = s₁.mem → Rest [.r0, .lr] s₂ u₂ → u₂.mem = s₂.mem →
      SameTrace isa body u₁ u₂) : SameTrace isa (viaR0 nm body) s₁ s₂ := by
  refine SameTrace.seq mov_trace (wp_mov (op2_reg _ _) fun a ua => WP.block_nil ua)
    (wp_mov (op2_reg _ _) fun a ua => WP.block_nil ua) fun a₁ a₂ ua₁ ua₂ => ?_
  have hc : SameTrace isa (.seq (.block [.mov .r12 (.reg .r0)]) body) a₁.callEntry a₂.callEntry :=
    SameTrace.seq mov_trace (wp_mov (op2_reg _ _) fun a ua => WP.block_nil ua)
      (wp_mov (op2_reg _ _) fun a ua => WP.block_nil ua) fun b₁ b₂ ub₁ ub₂ => by
        obtain ⟨R₁, M₁⟩ := viaR0_entry ua₁ ub₁
        obtain ⟨R₂, M₂⟩ := viaR0_entry ua₂ ub₂
        exact h _ _ R₁ M₁ R₂ M₂
  intro tr₁ tr₂ t₁ t₂ e₁ e₂
  cases e₁ with
  | call hx bx _ =>
    cases e₂ with
    | call hy b' _ =>
      rw [call_callEntry, Option.some.injEq] at hx hy
      subst hx hy
      rw [hc _ _ _ _ bx b']

end VG.Proof.Dsa.Arm
