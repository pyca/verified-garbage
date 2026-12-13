module

public import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
public import VerifiedGarbage.Proof.Framework.Arm.Keep
public import VerifiedGarbage.Impl.Rsa.Arm.RecoverDet
public import VerifiedGarbage.Proof.Framework.Arm.Call
meta import VerifiedGarbage.Proof.Framework.Arm.Taint

/-! # The ARMv7 key stages: a piece called as a function that keeps its return address in `r5`

`viaR5 nm body` (`Impl/Rsa/Arm/RecoverDet.lean`) runs `body` as the function
`nm`, from the state a call enters it in (`State.callEntry`: `lr` the return
address, `r12` and the flags unknown), with the return address moved to `r5`,
which no instruction of `body` writes (`WP.keep`), and back to `lr` for the
return. So a piece proven at stages that hold whatever `r5`, `r12`, `lr` and the
flags are (`VP.viaR5`) is proven called so: the call leaks what `body` does,
and the moves nothing.
-/

@[expose] public section

namespace VG.Proof.Rsa.Arm.Recover
open VG VG.Arm VG.Proof.X25519.Arm VG.Impl.Rsa.Arm.RecoverDet

/-- Every register but `r5`. -/
abbrev notR5 : List Reg := [.r0, .r1, .r2, .r3, .r4, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .lr]

theorem rest_callEntry (s : State) : Rest [.lr, .r12, .r5] s s.callEntry :=
  ⟨fun r hr => State.callEntry_gpr s fun h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp), rfl, rfl, rfl⟩

theorem movR5_taint : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [])
    (.block [.mov .r5 (.reg .lr)]) hc).isSome = true := ⟨_, by taint_decide⟩

theorem movLr_taint : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [])
    (.block [.mov .lr (.reg .r5)]) hc).isSome = true := ⟨_, by taint_decide⟩

/-- A call of code that returns to where it was called from. -/
theorem wp_callR5 {nm : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun t => t.gpr .lr = s.callEntry.gpr .lr ∧ Q t) : WP isa (.call nm c) s Q := by
  obtain ⟨tr, t, he, hl, hq⟩ := h
  exact ⟨_, t, .call (call_callEntry s) he (by show (if _ then _ else _) = _; rw [ite_eq_left hl]), hq⟩

/-- A piece called as a function that keeps its return address in `r5`. -/
theorem VP.viaR5 {F G : State → State → Prop} {nm : String} {body : Prog isa} (h : VP F body G)
    (hF : ∀ σ s u, F σ s → Rest [.lr, .r12, .r5] s u → u.mem = s.mem → F σ u)
    (hG : ∀ σ s u, G σ s → Rest [.lr] s u → u.mem = s.mem → G σ u)
    (hw : writesOnly notR5 body = true) (hn : body.noCalls = true) :
    VP F (viaR5 nm body) G := by
  -- The callee's run from the entry, with `r5` forgotten.
  have hc : VP (fun σ u => ∃ s, F σ s ∧ u = s.callEntry)
      (.seq (.block [.mov .r5 (.reg .lr)]) (.seq body (.block [.mov .lr (.reg .r5)]))) G := by
    refine VP.seq (VP.taint [] movR5_taint (fun _ _ _ _ _ _ r hr => by simp at hr)
      fun σ u ⟨s, hs, hu⟩ => wp_mov (op2_reg _ _) fun u' up => WP.block_nil
        (hF σ s u' hs (by subst hu; exact (rest_callEntry s).trans (up.rest (by simp))) (by rw [up.mem, hu]; rfl)))
      (VP.seq h (VP.taint [] movLr_taint (fun _ _ _ _ _ _ r hr => by simp at hr)
        fun σ u hu => wp_mov (op2_reg _ _) fun u' up => WP.block_nil
          (hG σ u u' hu (up.rest (by simp)) up.mem)))
  refine ⟨fun σ s hs => ?_, ?_⟩
  · refine wp_callR5 ?_
    refine WP.seq (wp_mov (op2_reg _ _) fun u up => WP.block_nil ?_)
    refine WP.seq (WP.mono (WP.keep notR5 (h.wp σ u (hF σ s u hs ((rest_callEntry s).trans
      (up.rest (by simp))) (by rw [up.mem]; rfl))) hw hn) fun t ⟨ht, hr⟩ => ?_)
    refine wp_mov (op2_reg _ _) fun t' ut => WP.block_nil ⟨?_, hG σ t t' ht (ut.rest (by simp)) ut.mem⟩
    rw [ut.gpr, hr.gpr .r5 (by decide), up.gpr]
  · intro x y tx ty x' y' ⟨σ₁, σ₂, h₁, h₂⟩ ex ey
    cases ex with
    | call hx bx e₁ =>
      cases ey with
      | call hy b' e₂ =>
        rw [call_callEntry, Option.some.injEq] at hx hy
        subst hx hy
        obtain ⟨ht, hq⟩ := hc.ct _ _ _ _ _ _ ⟨σ₁, σ₂, ⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩⟩ bx b'
        simp only [isa, ret] at e₁ e₂
        split at e₁ <;> split at e₂ <;> simp only [Option.some.injEq, reduceCtorEq] at e₁ e₂
        subst e₁ e₂
        exact ⟨by rw [ht], hq⟩

end VG.Proof.Rsa.Arm.Recover
