module

public import VerifiedGarbage.Impl.Dsa.Arm.Shape
public import VerifiedGarbage.Proof.Dsa.Arm.ValidateTrace
import VerifiedGarbage.Proof.Dsa.Arm.Shape
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# DSA on 32-bit ARM: the shape check's trace

The shape check loads p and q through their pointers, the same in both
runs, and computes its masks without branching on them.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm VG.Impl.Dsa.Layout
open VG.Proof.X25519.Arm (Rest wp_mov op2_reg)

theorem optionalWidth_relCT (n a tmp bits : Nat) :
    RelCT isa (VG.Arm.Taint.Agree T0) (optionalWidth n a tmp bits) (VG.Arm.Taint.Agree T0) := by
  unfold optionalWidth
  split
  · unfold widthMask
    refine RelCT.seq (lessThanConstant_relCT _ _ _ _) (RelCT.seq (block_relCT_T0 _ rfl) ?_)
    split
    · exact RelCT.seq (lessThanConstant_relCT _ _ _ _) (block_relCT_T0 _ rfl)
    · exact block_relCT_T0 _ rfl
  · exact block_relCT_T0 _ rfl

theorem saveWidth_relCT (n bits offset : Nat) :
    RelCT isa (VG.Arm.Taint.Agree T0) (Shape.saveWidth n bits offset) (VG.Arm.Taint.Agree T0) :=
  RelCT.seq (optionalWidth_relCT _ _ _ _)
    (erased_relCT (c₀ := .block [.str .r2 .r12 0]) (VG.Taint.hintOf taintU T0 (.block [.str .r2 .r12 0])) (by kernel_rfl)
      (wsT_noBase _ _) (by kernel_rfl))

theorem threeWidths_relCT (n a b c output : Nat) :
    RelCT isa (VG.Arm.Taint.Agree T0) (Shape.threeWidths n a b c output) (VG.Arm.Taint.Agree T0) :=
  RelCT.seq (saveWidth_relCT _ _ _) (RelCT.seq (saveWidth_relCT _ _ _) (saveWidth_relCT _ _ _))

theorem inspectP_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ : Nat} (pLen : Nat) (hs₁ : Ws s₁ base size₁)
    (hs₂ : Ws s₂ base size₂) (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (he : PtrEq base s₁ s₂ (.input .p)) :
    SameTrace isa (Shape.inspectP pLen) s₁ s₂ := by
  unfold Shape.inspectP Shape.loadWidths
  dsimp only
  refine SameTrace.assoc_left (loadThen_trace (p := .input _) (Q := fun _ _ => True) hs₁ hs₂ (by omega_using [hz₁]) (by omega_using [hz₂])
    (by decide : Impl.Dsa.Layout.Field.p ≠ .mask) he (relCT_T10 ?_))
  refine (RelCT.seq (threeWidths_relCT _ _ _ _ _)
    (erased_relCT (c := .block (Shape.saveParity ((pLen + 7) / 8))) (σ := T0) (c₀ := .block (Shape.saveParity 0)) (VG.Taint.hintOf taintU T0 (.block (Shape.saveParity 0))) (by kernel_rfl)
      (wsT_noBase _ _) (by kernel_rfl))).mono (fun _ _ h => h) fun _ _ _ => trivial

theorem inspectQ_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ : Nat} (qLen : Nat) (hs₁ : Ws s₁ base size₁)
    (hs₂ : Ws s₂ base size₂) (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (he : PtrEq base s₁ s₂ (.input .q)) :
    SameTrace isa (Shape.inspectQ qLen) s₁ s₂ := by
  unfold Shape.inspectQ Shape.loadWidths
  dsimp only
  refine SameTrace.assoc_left (loadThen_trace (p := .input _) (Q := fun _ _ => True) hs₁ hs₂ (by omega_using [hz₁]) (by omega_using [hz₂])
    (by decide : Impl.Dsa.Layout.Field.q ≠ .mask) he (relCT_T10 ?_))
  refine (RelCT.seq (threeWidths_relCT _ _ _ _ _)
    (erased_relCT (c := .block (Shape.parity ((qLen + 7) / 8) ++ Shape.combine)) (σ := T0)
      (c₀ := .block (Shape.parity 0 ++ Shape.combine))
      (VG.Taint.hintOf taintU T0 (.block (Shape.parity 0 ++ Shape.combine))) (by kernel_rfl)
      (wsT_noBase _ _) (by kernel_rfl))).mono (fun _ _ h => h) fun _ _ _ => trivial

theorem checkBody_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} (hs₁ : Ws s₁ base size₁)
    (hs₂ : Ws s₂ base size₂) (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (wp : Width pLen nP) (wq : Width qLen nQ)
    (Rp₁ : Ready s₁ base (.input .p) pLen) (Rp₂ : Ready s₂ base (.input .p) pLen)
    (Rq₁ : Ready s₁ base (.input .q) qLen) (Rq₂ : Ready s₂ base (.input .q) qLen)
    (hep : PtrEq base s₁ s₂ (.input .p)) (heq : PtrEq base s₁ s₂ (.input .q)) :
    SameTrace isa (Shape.checkBody pLen qLen) s₁ s₂ := by
  simp only [Shape.checkBody, Core.sequence, List.foldr]
  refine SameTrace.seq (inspectP_trace pLen hs₁ hs₂ hz₁ hz₂ hep) (inspectP_ok hs₁ hz₁ wp Rp₁ rfl)
    (inspectP_ok hs₂ hz₂ wp Rp₂ rfl) fun u₁ u₂ ⟨E₁, E₂, E₃, E₄, R₁, O₁⟩ ⟨F₁, F₂, F₃, F₄, R₂, O₂⟩ => ?_
  have w₁ := hs₁.of_rest R₁ (by decide)
  have w₂ := hs₂.of_rest R₂ (by decide)
  have pq : PtrEq base u₁ u₂ (.input .q) := by
    unfold PtrEq
    rw [pointerValue_keep (R₁.gpr .r12 (by decide)) O₁ (by decide) Rq₁.ok,
      pointerValue_keep (R₂.gpr .r12 (by decide)) O₂ (by decide) Rq₁.ok]
    exact heq
  refine SameTrace.seq (inspectQ_trace qLen w₁ w₂ hz₁ hz₂ pq)
    (inspectQ_ok w₁ hz₁ wq (Rq₁.keep_rest R₁ (O := O₁) (hO := by decide)) rfl E₁ E₂ E₃ E₄)
    (inspectQ_ok w₂ hz₂ wq (Rq₂.keep_rest R₂ (O := O₂) (hO := by decide)) rfl F₁ F₂ F₃ F₄)
    fun v₁ v₂ ⟨_, _, _, _, S₁, _⟩ ⟨_, _, _, _, S₂, _⟩ => ?_
  exact SameTrace.of_relCT (RelCT.seq (block_relCT_T0 _ rfl)
    (RelCT.block_nil (Q := fun _ _ => True) fun _ _ _ => trivial))
    (agree0 (w₁.of_rest S₁ (by decide)) (w₂.of_rest S₂ (by decide)))

/-- Moves leak nothing. -/
theorem shapeMov_trace {s₁ s₂ : State} (d r : Reg) : SameTrace isa (.block [.mov d (.reg r)]) s₁ s₂ :=
  SameTrace.of_relCT (erased_relCT (τ := VG.Arm.Taint.ofRegs []) (σ := VG.Arm.Taint.ofRegs [])
    (c₀ := .block [.mov d (.reg r)]) (.block []) rfl (Taint.noBase_ofRegs _) (by cases d <;> cases r <;> decide))
    (VG.Arm.Taint.agree_ofRegs fun _ h => nomatch h)

theorem shapeBody_trace {e₁ e₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat}
    (hb₁ : State.addr (e₁.gpr .r0) = base) (hb₂ : State.addr (e₂.gpr .r0) = base)
    (hw₁ : ∃ len, size₁ ≤ len ∧ len ≤ 2 ^ 32 ∧ (⟨base, len⟩ : Region) ∈ e₁.wr)
    (hw₂ : ∃ len, size₂ ≤ len ∧ len ≤ 2 ^ 32 ∧ (⟨base, len⟩ : Region) ∈ e₂.wr)
    (nw₁ : base.toNat + size₁ ≤ 2 ^ 32) (nw₂ : base.toNat + size₂ ≤ 2 ^ 32)
    (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (wp : Width pLen nP) (wq : Width qLen nQ)
    (Rp₁ : Ready e₁ base (.input .p) pLen) (Rp₂ : Ready e₂ base (.input .p) pLen)
    (Rq₁ : Ready e₁ base (.input .q) qLen) (Rq₂ : Ready e₂ base (.input .q) qLen)
    (hep : PtrEq base e₁ e₂ (.input .p)) (heq : PtrEq base e₁ e₂ (.input .q)) :
    SameTrace isa (Shape.body pLen qLen) e₁ e₂ := by
  unfold Shape.body
  refine SameTrace.seq (shapeMov_trace .r12 .r0) (wp_mov (op2_reg e₁ .r0) fun u U => WP.block_nil U)
    (wp_mov (op2_reg e₂ .r0) fun u U => WP.block_nil U) fun u₁ u₂ U₁ U₂ => ?_
  have M₁ : PtrEq base u₁ u₂ (.input .p) := by simpa only [PtrEq, pointerValue, U₁.mem, U₂.mem] using hep
  have M₂ : PtrEq base u₁ u₂ (.input .q) := by simpa only [PtrEq, pointerValue, U₁.mem, U₂.mem] using heq
  exact checkBody_trace ⟨by rw [U₁.gpr]; exact hb₁, U₁.wr ▸ hw₁, nw₁⟩ ⟨by rw [U₂.gpr]; exact hb₂, U₂.wr ▸ hw₂, nw₂⟩
    hz₁ hz₂ wp wq (Rp₁.of_mem U₁.mem U₁.rd U₁.wr) (Rp₂.of_mem U₂.mem U₂.rd U₂.wr)
    (Rq₁.of_mem U₁.mem U₁.rd U₁.wr) (Rq₂.of_mem U₂.mem U₂.rd U₂.wr) M₁ M₂

theorem shapeCall_trace {u₁ u₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat}
    (hs₁ : Ws u₁ base size₁) (hs₂ : Ws u₂ base size₂)
    (h0₁ : u₁.gpr .r0 = u₁.gpr .r12) (h0₂ : u₂.gpr .r0 = u₂.gpr .r12)
    (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (wp : Width pLen nP) (wq : Width qLen nQ)
    (Rp₁ : Ready u₁ base (.input .p) pLen) (Rp₂ : Ready u₂ base (.input .p) pLen)
    (Rq₁ : Ready u₁ base (.input .q) qLen) (Rq₂ : Ready u₂ base (.input .q) qLen)
    (hep : PtrEq base u₁ u₂ (.input .p)) (heq : PtrEq base u₁ u₂ (.input .q)) :
    SameTrace isa (.call (Shape.name pLen qLen) (Shape.body pLen qLen)) u₁ u₂ := by
  have T := shapeBody_trace (e₁ := u₁.callEntry) (e₂ := u₂.callEntry)
    (by rw [State.callEntry_gpr _ (by decide), h0₁]; exact hs₁.wb)
    (by rw [State.callEntry_gpr _ (by decide), h0₂]; exact hs₂.wb)
    (by rw [State.callEntry_wr]; exact hs₁.wr) (by rw [State.callEntry_wr]; exact hs₂.wr) hs₁.nowrap hs₂.nowrap
    hz₁ hz₂ wp wq
    (Rp₁.of_mem (State.callEntry_mem u₁) (State.callEntry_rd u₁) (State.callEntry_wr u₁))
    (Rp₂.of_mem (State.callEntry_mem u₂) (State.callEntry_rd u₂) (State.callEntry_wr u₂))
    (Rq₁.of_mem (State.callEntry_mem u₁) (State.callEntry_rd u₁) (State.callEntry_wr u₁))
    (Rq₂.of_mem (State.callEntry_mem u₂) (State.callEntry_rd u₂) (State.callEntry_wr u₂))
    (by simpa only [PtrEq, pointerValue, State.callEntry_mem] using hep)
    (by simpa only [PtrEq, pointerValue, State.callEntry_mem] using heq)
  intro tr₁ tr₂ t₁ t₂ Ex₁ Ex₂
  cases Ex₁ with
  | call A₁ H₁ Ret₁ =>
    cases Ex₂ with
    | call A₂ H₂ Ret₂ =>
      rw [call_callEntry, Option.some.injEq] at A₁ A₂
      subst A₁; subst A₂
      have HT := T _ _ _ _ H₁ H₂
      simp only [List.map_nil, List.nil_append, List.append_nil, HT]

theorem check_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} (hs₁ : Ws s₁ base size₁)
    (hs₂ : Ws s₂ base size₂) (hz₁ : 12016 ≤ size₁) (hz₂ : 12016 ≤ size₂) (wp : Width pLen nP) (wq : Width qLen nQ)
    (Rp₁ : Ready s₁ base (.input .p) pLen) (Rp₂ : Ready s₂ base (.input .p) pLen)
    (Rq₁ : Ready s₁ base (.input .q) qLen) (Rq₂ : Ready s₂ base (.input .q) qLen)
    (hep : PtrEq base s₁ s₂ (.input .p)) (heq : PtrEq base s₁ s₂ (.input .q)) :
    SameTrace isa (Shape.check pLen qLen) s₁ s₂ := by
  unfold Shape.check
  refine SameTrace.seq (shapeMov_trace .r0 .r12) (wp_mov (op2_reg s₁ .r12) fun u U => WP.block_nil U)
    (wp_mov (op2_reg s₂ .r12) fun u U => WP.block_nil U) fun u₁ u₂ U₁ U₂ => ?_
  have w₁ : Ws u₁ base size₁ := hs₁.of_upd U₁ (by decide)
  have w₂ : Ws u₂ base size₂ := hs₂.of_upd U₂ (by decide)
  have M₁ : PtrEq base u₁ u₂ (.input .p) := by simpa only [PtrEq, pointerValue, U₁.mem, U₂.mem] using hep
  have M₂ : PtrEq base u₁ u₂ (.input .q) := by simpa only [PtrEq, pointerValue, U₁.mem, U₂.mem] using heq
  have g₁ : u₁.gpr .r0 = u₁.gpr .r12 := by rw [U₁.gpr, U₁.other _ (by decide)]
  have g₂ : u₂.gpr .r0 = u₂.gpr .r12 := by rw [U₂.gpr, U₂.other _ (by decide)]
  refine SameTrace.seq (shapeCall_trace w₁ w₂ g₁ g₂ hz₁ hz₂ wp wq (Rp₁.of_mem U₁.mem U₁.rd U₁.wr)
      (Rp₂.of_mem U₂.mem U₂.rd U₂.wr) (Rq₁.of_mem U₁.mem U₁.rd U₁.wr) (Rq₂.of_mem U₂.mem U₂.rd U₂.wr) M₁ M₂)
    (shapeCall_ok (P := operand base u₁ (.input .p) pLen) (Q := operand base u₁ (.input .q) qLen) w₁ g₁ hz₁ wp wq
      (Rp₁.of_mem U₁.mem U₁.rd U₁.wr) (Rq₁.of_mem U₁.mem U₁.rd U₁.wr) rfl rfl)
    (shapeCall_ok (P := operand base u₂ (.input .p) pLen) (Q := operand base u₂ (.input .q) qLen) w₂ g₂ hz₂ wp wq
      (Rp₂.of_mem U₂.mem U₂.rd U₂.wr) (Rq₂.of_mem U₂.mem U₂.rd U₂.wr) rfl rfl)
    fun v₁ v₂ ⟨V₁, _⟩ ⟨V₂, _⟩ => ?_
  exact SameTrace.of_relCT (block_relCT_T0 _ rfl) (agree0 V₁ V₂)

end VG.Proof.Dsa.Arm
