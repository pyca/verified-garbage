module

public import VerifiedGarbage.Proof.Dsa.Arm.Body
public import VerifiedGarbage.Proof.Dsa.Arm.OpTrace
import VerifiedGarbage.Proof.Dsa.Arm.GenerateCompute
import VerifiedGarbage.Proof.Dsa.Arm.ValidateTrace
import VerifiedGarbage.Proof.Dsa.Arm.Dispatch
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Dsa.Arm.Pow
public import VerifiedGarbage.Impl.Dsa.Arm.Generate
public import VerifiedGarbage.Proof.Dsa.SameTrace
public import VerifiedGarbage.Proof.Mont.Arm.Dyn.Ws

/-!
# DSA domain checks and key derivation on 32-bit ARM: the traces

As the key checks' (`KeyTrace.lean`): the dispatch compares the public
widths (`genDispatch_trace`), and each operation reads its operands through
pointers that are the same in both runs (`parameters_trace`,
`keyCompute_trace`, `deriveCompute_trace`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm VG.Impl.Dsa.Layout
open VG.Proof.X25519.Arm (Rest eval_eq wp_mov op2_reg)

variable {umaal : Bool}

theorem genDispatch_trace (sized : Nat → Nat → Prog isa) (widths : List (Nat × Nat))
    {s₁ s₂ : State} {base : Addr} {size₁ size₂ pLen qLen : Nat}
    (h₁ : Ws s₁ base size₁) (h₂ : Ws s₂ base size₂) (hz₁ : 120 ≤ size₁) (hz₂ : 120 ≤ size₂)
    (member : (pLen, qLen) ∈ widths) (bound : ∀ w ∈ widths, w.1 < 2 ^ 16 ∧ w.2 < 2 ^ 16)
    (hp₁ : (hdr base s₁ 100).toNat = pLen) (hq₁ : (hdr base s₁ 104).toNat = qLen)
    (hp₂ : (hdr base s₂ 100).toNat = pLen) (hq₂ : (hdr base s₂ 104).toNat = qLen)
    (body : ∀ t₁ t₂, Rest [.r4, .r5] s₁ t₁ → t₁.mem = s₁.mem → Rest [.r4, .r5] s₂ t₂ → t₂.mem = s₂.mem →
      SameTrace isa (.seq (sized pLen qLen) Tail) t₁ t₂) :
    SameTrace isa (.seq (Generate.dispatch sized widths) Tail) s₁ s₂ := by
  induction widths generalizing s₁ s₂ with
  | nil => simp only [List.not_mem_nil] at member
  | cons w rest ih =>
    obtain ⟨wp, wq⟩ := w
    have B := bound (wp, wq) List.mem_cons_self
    unfold Generate.dispatch
    refine SameTrace.assoc_left (SameTrace.seq (widthMatch_trace h₁ h₂ hz₁ hz₂ hp₁ hp₂ B.1)
      (widthMatch_ok h₁ hz₁ hp₁ hq₁ B.1 B.2) (widthMatch_ok h₂ hz₂ hp₂ hq₂ B.1 B.2)
      fun t₁ t₂ ⟨Z₁, R₁, M₁⟩ ⟨Z₂, R₂, M₂⟩ => ?_)
    refine SameTrace.seq_ite (by rw [eval_eq, eval_eq, Z₁, Z₂]) (fun ht => ?_) (fun hf => ?_)
    · have Both : pLen = wp ∧ qLen = wq := of_decide_eq_true (by rw [eval_eq, Z₁] at ht; exact Option.some.inj ht)
      rw [← Both.1, ← Both.2]
      exact body t₁ t₂ R₁ M₁ R₂ M₂
    · have Both : ¬ (pLen = wp ∧ qLen = wq) :=
        of_decide_eq_false (by rw [eval_eq, Z₁] at hf; exact Option.some.inj hf)
      exact ih (h₁.of_rest R₁ (by decide)) (h₂.of_rest R₂ (by decide))
        (by simpa only [List.mem_cons, Prod.mk.injEq, Both, false_or] using member)
        (fun w hw => bound w (List.mem_cons_of_mem _ hw))
        (by simp only [hdr, M₁]; exact hp₁) (by simp only [hdr, M₁]; exact hq₁)
        (by simp only [hdr, M₂]; exact hp₂) (by simp only [hdr, M₂]; exact hq₂)
        fun u₁ u₂ Ru₁ Mu₁ Ru₂ Mu₂ => body u₁ u₂ (R₁.trans Ru₁) (Mu₁.trans M₁) (R₂.trans Ru₂) (Mu₂.trans M₂)

theorem domain_gen_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.domain pLen qLen) s₁ s₂ := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := X.C₁.S.lens
  have b₁ := X.C₁.S.big
  have b₂ := X.C₂.S.big
  have Lt : Impl.Dsa.Layout.t = 14944 := rfl
  have Lu : Impl.Dsa.Layout.u = 14816 := rfl
  simp only [Generate.domain, Core.sequence, List.foldr]
  refine SameTrace.seq (range_trace X.C₁.S.ws X.C₂.S.ws (by omega_arith) (by omega_arith) X.C₁.S.wp
      (X.C₁.inp mp).toReady (X.C₂.inp mp).toReady (X.C₁.inp mg).toReady (X.E _ mp) (X.E _ mg) true)
    (range_ok X.C₁.S.ws (by omega_arith) X.C₁.S.wp (X.C₁.inp mp).toReady (X.C₁.inp mg).toReady true)
    (range_ok X.C₂.S.ws (by omega_arith) X.C₁.S.wp (X.C₂.inp mp).toReady (X.C₂.inp mg).toReady true)
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₂ := X.run (St₁.run (.inl ⟨rfl, rfl⟩)) (St₂.run (.inl ⟨rfl, rfl⟩))
  -- `p - 1`
  refine SameTrace.seq (minus_trace (amount := 1) (output := Impl.Dsa.Layout.t)
      (X₂.C₁.opPre mp X.C₁.S.wp D₁.hP D₁.hPo) (X₂.C₂.opPre mp X.C₁.S.wp D₂.hP D₂.hPo) (X₂.E _ mp))
    (minus_ok (output := Impl.Dsa.Layout.t) X₂.C₁.S.ws (by omega_arith) X.C₁.S.wp (X₂.C₁.inp mp).toReady
      (X₂.C₁.inp mp).value D₁.hP D₁.hPo (by have := D₁.hP; omega_arith) (by decide) (by decide) (by omega_arith) (by decide))
    (minus_ok (output := Impl.Dsa.Layout.t) X₂.C₂.S.ws (by omega_arith) X.C₁.S.wp (X₂.C₂.inp mp).toReady
      (X₂.C₂.inp mp).value D₂.hP D₂.hPo (by have := D₂.hP; omega_arith) (by decide) (by decide) (by omega_arith) (by decide))
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₃ := X₂.run (St₁.run (.inr ⟨by omega_arith, by omega_arith⟩)) (St₂.run (.inr ⟨by omega_arith, by omega_arith⟩))
  -- `(p - 1) mod q`
  refine SameTrace.seq (reduce_trace (output := Impl.Dsa.Layout.u) (count := .imm pLen)
      (X₃.C₁.opPre mq X.C₁.S.wq (by have := D₁.hQ; omega_arith) D₁.hQo)
      (X₃.C₂.opPre mq X.C₁.S.wq (by have := D₂.hQ; omega_arith) D₂.hQo)
      (show PtrOk (.local Impl.Dsa.Layout.t) from (by decide : Impl.Dsa.Layout.t < 2 ^ 16))
      (show pLen < 2 ^ 16 by omega_arith) (X₃.E _ mq) (ptrEq_local X₃.C₁.S.ws X₃.C₂.S.ws _) rfl
      (localReady X₃.C₁.S.ws (by decide) (by simp only [countValue]; omega_arith) (by decide))
      (localReady X₃.C₂.S.ws (by decide) (by simp only [countValue]; omega_arith) (by decide)) D₁.hQ D₂.hQ)
    (reduce_ok (output := Impl.Dsa.Layout.u) X₃.C₁.S.ws (by omega_arith) X.C₁.S.wq (X₃.C₁.inp mq).toReady
      (count := .imm pLen) (input := .local Impl.Dsa.Layout.t) (show pLen < 2 ^ 16 by omega_arith)
      (localReady X₃.C₁.S.ws (by decide) (by simp only [countValue]; omega_arith) (by decide))
      (X₃.C₁.inp mq).value D₁.hQ D₁.hQo (by decide) (by omega_arith) (by decide))
    (reduce_ok (output := Impl.Dsa.Layout.u) X₃.C₂.S.ws (by omega_arith) X.C₁.S.wq (X₃.C₂.inp mq).toReady
      (count := .imm pLen) (input := .local Impl.Dsa.Layout.t) (show pLen < 2 ^ 16 by omega_arith)
      (localReady X₃.C₂.S.ws (by decide) (by simp only [countValue]; omega_arith) (by decide))
      (X₃.C₂.inp mq).value D₂.hQ D₂.hQo (by decide) (by omega_arith) (by decide))
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₄ := X₃.run (St₁.run (.inr ⟨by omega_arith, by omega_arith⟩)) (St₂.run (.inr ⟨by omega_arith, by omega_arith⟩))
  -- `q ∣ p - 1`
  refine SameTrace.seq (zero_trace X₄.C₁.S.ws X₄.C₂.S.ws (by omega_arith) (by omega_arith)
      (show PtrOk (.local Impl.Dsa.Layout.u) from (by decide : Impl.Dsa.Layout.u < 2 ^ 16))
      (ptrEq_local X₄.C₁.S.ws X₄.C₂.S.ws _) false)
    (zero_ok X₄.C₁.S.ws (by omega_arith) X.C₁.S.wq
      (localReady (len := qLen) X₄.C₁.S.ws (by decide) (by omega_arith) (by decide)) false)
    (zero_ok X₄.C₂.S.ws (by omega_arith) X.C₁.S.wq
      (localReady (len := qLen) X₄.C₂.S.ws (by decide) (by omega_arith) (by decide)) false)
    fun _ _ _ _ => SameTrace.block_nil

theorem subgroup_gen_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.subgroup umaal pLen qLen) s₁ s₂ := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := X.C₁.S.lens
  have b₁ := X.C₁.S.big
  have b₂ := X.C₂.S.big
  have Lt : Impl.Dsa.Layout.t = 14944 := rfl
  have ho : 12016 ≤ Impl.Dsa.Layout.t ∧ Impl.Dsa.Layout.t + pLen ≤ 15712 := by omega_arith
  have pt : PtrOk (.local Impl.Dsa.Layout.t) := (by decide : Impl.Dsa.Layout.t < 2 ^ 16)
  unfold Generate.subgroup
  refine SameTrace.seq (power_trace (output := Impl.Dsa.Layout.t) (X.C₁.opPre mp X.C₁.S.wp D₁.hP D₁.hPo)
      (X.C₂.opPre mp X.C₁.S.wp D₂.hP D₂.hPo) (X.C₁.inp mg).toReady (X.C₂.inp mg).toReady (X.C₁.inp mq).toReady
      (X.E _ mp) (X.E _ mg) (X.E _ mq)
      (X.C₂.inp mq).toReady q4 qp qw X.P)
    (power_ok (output := Impl.Dsa.Layout.t) X.C₁.S.ws (by omega_arith) X.C₁.S.wp q4 qp qw (X.C₁.inp mp).toReady
      (X.C₁.inp mg).toReady (X.C₁.inp mq).toReady (X.C₁.inp mp).value D₁.hP D₁.hPo ho.1 (by omega_arith) (by decide))
    (power_ok (output := Impl.Dsa.Layout.t) X.C₂.S.ws (by omega_arith) X.C₁.S.wp q4 qp qw (X.C₂.inp mp).toReady
      (X.C₂.inp mg).toReady (X.C₂.inp mq).toReady (X.C₂.inp mp).value D₂.hP D₂.hPo ho.1 (by omega_arith) (by decide))
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₁ := X.run (St₁.run (.inr ho)) (St₂.run (.inr ho))
  exact isOne_trace X₁.C₁.S.ws X₁.C₂.S.ws (by omega_arith) (by omega_arith) pt (ptrEq_local X₁.C₁.S.ws X₁.C₂.S.ws _)

theorem parametersBody_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.parametersBody umaal pLen qLen) s₁ s₂ :=
  SameTrace.seq (domain_gen_trace X mp mq mg D₁ D₂)
    (domain_gen_ok X.C₁.S (X.C₁.inp mp) (X.C₁.inp mq) (X.C₁.inp mg) D₁.hP D₁.hPo D₁.hQ D₁.hQo)
    (domain_gen_ok X.C₂.S (X.C₂.inp mp) (X.C₂.inp mq) (X.C₂.inp mg) D₂.hP D₂.hPo D₂.hQ D₂.hQo)
    fun _ _ ⟨_, Rn₁⟩ ⟨_, Rn₂⟩ => subgroup_gen_trace (X.run Rn₁.toRun Rn₂.toRun) mp mq mg D₁ D₂

/-- `vg_dsa_parameters_{p_len}_{q_len}`'s entry: `r12 := r0`, and `lr` saved. -/
theorem parametersSave_ok {s : State} {base : Addr} {size : Nat}
    (E : Pow.Entry s base size) (big : 204 ≤ size) :
    WP isa (.block (.mov .r12 (.reg .r0) :: Generate.lrSlots.map fun (r, o) => .str r .r12 o)) s fun t =>
      Ws t base size ∧
      (∀ f, f ≠ Field.mask → pointerValue base t (.input f) = pointerValue base s (.input f)) ∧
      (∀ f len v, Input s base size (.input f) len v → Input t base size (.input f) len v) := by
  refine wp_mov (op2_reg s .r0) fun s₁ U => ?_
  have W : Ws s₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
  refine WP.mono (Pow.stores_ok Generate.lrSlots W (lrSlots_fit big) (by unfold Pow.Apart; decide))
    fun t ⟨_, O, R⟩ => ?_
  refine ⟨W.of_rest R (by decide), ?_, fun f len v I => (I.of_mem U.mem U.rd U.wr).of_lrSave R O⟩
  intro f hf
  rw [pointerValue_keep (p := .input f) (R.gpr .r12 (by decide)) O (by decide) hf]
  simp only [pointerValue, U.mem]

/-- The operands of `vg_dsa_parameters_{p_len}_{q_len}`. -/
def parametersInputs (pLen qLen : Nat) : List (Pointer × Nat) :=
  [(.input .p, pLen), (.input .q, qLen), (.input .g, pLen)]

theorem parametersFn_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat}
    {val₁ val₂ : Pointer → Nat}
    (E₁ : Pow.Entry s₁ base size₁) (E₂ : Pow.Entry s₂ base size₂)
    (b₁ : 15712 < size₁) (b₂ : 15712 < size₂)
    (wp : Width pLen nP) (wq : Width qLen nQ) (qp : qLen ≤ pLen) (q32 : qLen ≤ 32)
    (I₁ : ∀ i ∈ parametersInputs pLen qLen, Input s₁ base size₁ i.1 i.2 (val₁ i.1))
    (I₂ : ∀ i ∈ parametersInputs pLen qLen, Input s₂ base size₂ i.1 i.2 (val₂ i.1))
    (PE : ∀ i ∈ parametersInputs pLen qLen, PtrEq base s₁ s₂ i.1)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q)))
    (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q)))
    (eP : val₁ (.input .p) = val₂ (.input .p)) (eQ : val₁ (.input .q) = val₂ (.input .q)) :
    SameTrace isa (Generate.parametersFn umaal pLen qLen) s₁ s₂ := by
  have R0 : s₁.gpr .r0 = s₂.gpr .r0 := by
    apply BitVec.eq_of_toNat_eq
    have H := E₁.wb.trans E₂.wb.symm
    have H' := congrArg BitVec.toNat H
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using H'
  unfold Generate.parametersFn
  refine SameTrace.seq (SameTrace.of_relCT
    (relCT_of_check (τ := Taint.ofRegs [.r0]) (σ := wsT false false) (h := .block []) (by decide))
    (Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact R0))
    (parametersSave_ok E₁ (by omega_using [b₁])) (parametersSave_ok E₂ (by omega_using [b₂]))
    fun t₁ t₂ ⟨W₁, P₁, J₁⟩ ⟨W₂, P₂, J₂⟩ => ?_
  have X : Pair base size₁ size₂ pLen qLen nP nQ (parametersInputs pLen qLen) val₁ val₂ t₁ t₂ := by
    refine ⟨⟨⟨W₁, b₁, wp, wq, qp, q32⟩, ?_⟩, ⟨⟨W₂, b₂, wp, wq, qp, q32⟩, ?_⟩, ?_, eP, eQ⟩
    · intro i hi
      simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact J₁ _ _ _ (I₁ (.input .p, pLen) (by simp [parametersInputs]))
      · exact J₁ _ _ _ (I₁ (.input .q, qLen) (by simp [parametersInputs]))
      · exact J₁ _ _ _ (I₁ (.input .g, pLen) (by simp [parametersInputs]))
    · intro i hi
      simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact J₂ _ _ _ (I₂ (.input .p, pLen) (by simp [parametersInputs]))
      · exact J₂ _ _ _ (I₂ (.input .q, qLen) (by simp [parametersInputs]))
      · exact J₂ _ _ _ (I₂ (.input .g, pLen) (by simp [parametersInputs]))
    · intro i hi
      have H := PE i hi
      simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> unfold PtrEq at * <;>
        rw [P₁ _ (by decide), P₂ _ (by decide)] <;> exact H
  have mp : (.input .p, pLen) ∈ parametersInputs pLen qLen := by simp [parametersInputs]
  have mq : (.input .q, qLen) ∈ parametersInputs pLen qLen := by simp [parametersInputs]
  have mg : (.input .g, pLen) ∈ parametersInputs pLen qLen := by simp [parametersInputs]
  refine SameTrace.seq (parametersBody_trace X mp mq mg D₁ D₂)
    (parametersBody_ok X.C₁.S (X.C₁.inp mp) (X.C₁.inp mq) (X.C₁.inp mg) D₁.hP D₁.hPo D₁.hQ D₁.hQo)
    (parametersBody_ok X.C₂.S (X.C₂.inp mp) (X.C₂.inp mq) (X.C₂.inp mg) D₂.hP D₂.hPo D₂.hQ D₂.hQo)
    fun u₁ u₂ ⟨_, R₁⟩ ⟨_, R₂⟩ => ?_
  exact SameTrace.of_relCT
    (relCT_of_check (τ := wsT false false) (σ := Taint.ofRegs []) (h := .block []) (by decide))
    (Taint.agree_ofRegs fun r hr => by
      simp only [wsRegs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hr
      subst r
      exact Ws.r12_eq (R₁.toRun.ws W₁) (R₂.toRun.ws W₂))

theorem parametersHead_ok {s : State} :
    WP isa (.block [.mov .r0 (.reg .r12)]) s fun u =>
      u.gpr .r0 = s.gpr .r12 ∧ Rest [.r0] s u ∧ u.mem = s.mem :=
  wp_mov (op2_reg s .r12) fun _ U => WP.block_nil ⟨U.gpr, U.rest (by decide), U.mem⟩

theorem parameters_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.parameters umaal pLen qLen) s₁ s₂ := by
  have w₁ := X.C₁.S.ws
  have w₂ := X.C₂.S.ws
  unfold Generate.parameters
  refine SameTrace.seq (SameTrace.of_relCT
      (relCT_of_check (τ := wsT false false) (σ := Taint.ofRegs []) (h := .block []) (by decide))
      (Taint.agree_ofRegs fun r hr => by
        simp only [wsRegs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hr
        subst r; exact Ws.r12_eq w₁ w₂))
    parametersHead_ok parametersHead_ok fun u₁ u₂ ⟨h0₁, R₁, M₁⟩ ⟨h0₂, R₂, M₂⟩ => ?_
  have E₁ : Pow.Entry u₁.callEntry base size₁ :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h0₁, w₁.wb], by rw [State.callEntry_wr, R₁.wr]; exact w₁.wr, w₁.nowrap⟩
  have E₂ : Pow.Entry u₂.callEntry base size₂ :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h0₂, w₂.wb], by rw [State.callEntry_wr, R₂.wr]; exact w₂.wr, w₂.nowrap⟩
  have subset : ∀ i ∈ parametersInputs pLen qLen, i ∈ ins := by
    intro i hi
    simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> with_reducible assumption
  have I₁ : ∀ i ∈ parametersInputs pLen qLen, Input u₁.callEntry base size₁ i.1 i.2 (val₁ i.1) := by
    intro i hi
    have I := X.C₁.I i (subset i hi)
    simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact I.of_mem (by rw [State.callEntry_mem, M₁]) (by rw [State.callEntry_rd, R₁.rd])
        (by rw [State.callEntry_wr, R₁.wr])
  have I₂ : ∀ i ∈ parametersInputs pLen qLen, Input u₂.callEntry base size₂ i.1 i.2 (val₂ i.1) := by
    intro i hi
    have I := X.C₂.I i (subset i hi)
    simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact I.of_mem (by rw [State.callEntry_mem, M₂]) (by rw [State.callEntry_rd, R₂.rd])
        (by rw [State.callEntry_wr, R₂.wr])
  have PE : ∀ i ∈ parametersInputs pLen qLen, PtrEq base u₁.callEntry u₂.callEntry i.1 := by
    intro i hi
    have H := X.E i (subset i hi)
    simp only [parametersInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simpa only [PtrEq, pointerValue, State.callEntry_mem, M₁, M₂] using H
  have T := parametersFn_trace (umaal := umaal) E₁ E₂ X.C₁.S.big X.C₂.S.big X.C₁.S.wp X.C₁.S.wq X.C₁.S.qp
    X.C₁.S.q32 I₁ I₂ PE D₁ D₂ X.P X.Q
  intro tr₁ tr₂ t₁ t₂ Ex₁ Ex₂
  cases Ex₁ with
  | call A₁ H₁ Ret₁ =>
    cases Ex₂ with
    | call A₂ H₂ Ret₂ =>
      rw [call_callEntry, Option.some.injEq] at A₁ A₂
      subst A₁; subst A₂
      have HT := T _ _ _ _ H₁ H₂
      simp only [List.map_nil, List.nil_append, List.append_nil, HT]

theorem keyCompute_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (mx : (.input .nonce, qLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.keyCompute umaal pLen qLen) s₁ s₂ := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := X.C₁.S.lens
  have b₁ := X.C₁.S.big
  have b₂ := X.C₂.S.big
  have L2 : Impl.Dsa.Layout.t2 = 15328 := rfl
  have ho : 12016 ≤ Impl.Dsa.Layout.t2 ∧ Impl.Dsa.Layout.t2 + pLen ≤ 15712 := by omega_arith
  simp only [Generate.keyCompute, Core.sequence, List.foldr]
  refine SameTrace.seq (range_trace X.C₁.S.ws X.C₂.S.ws (by omega_arith) (by omega_arith) X.C₁.S.wq
      (X.C₁.inp mq).toReady (X.C₂.inp mq).toReady (X.C₁.inp mx).toReady (X.E _ mq) (X.E _ mx) false)
    (range_ok X.C₁.S.ws (by omega_arith) X.C₁.S.wq (X.C₁.inp mq).toReady (X.C₁.inp mx).toReady false)
    (range_ok X.C₂.S.ws (by omega_arith) X.C₁.S.wq (X.C₂.inp mq).toReady (X.C₂.inp mx).toReady false)
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₂ := X.run (St₁.run (.inl ⟨rfl, rfl⟩)) (St₂.run (.inl ⟨rfl, rfl⟩))
  refine SameTrace.seq (power_trace (output := Impl.Dsa.Layout.t2) (X₂.C₁.opPre mp X.C₁.S.wp D₁.hP D₁.hPo)
      (X₂.C₂.opPre mp X.C₁.S.wp D₂.hP D₂.hPo) (X₂.C₁.inp mg).toReady (X₂.C₂.inp mg).toReady (X₂.C₁.inp mx).toReady
      (X₂.E _ mp) (X₂.E _ mg) (X₂.E _ mx)
      (X₂.C₂.inp mx).toReady q4 qp qw X.P)
    (power_ok (output := Impl.Dsa.Layout.t2) X₂.C₁.S.ws (by omega_arith) X.C₁.S.wp q4 qp qw (X₂.C₁.inp mp).toReady
      (X₂.C₁.inp mg).toReady (X₂.C₁.inp mx).toReady (X₂.C₁.inp mp).value D₁.hP D₁.hPo ho.1 (by omega_arith) (by decide))
    (power_ok (output := Impl.Dsa.Layout.t2) X₂.C₂.S.ws (by omega_arith) X.C₁.S.wp q4 qp qw (X₂.C₂.inp mp).toReady
      (X₂.C₂.inp mg).toReady (X₂.C₂.inp mx).toReady (X₂.C₂.inp mp).value D₂.hP D₂.hPo ho.1 (by omega_arith) (by decide))
    fun v₁ v₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  have X₃ := X₂.run (St₁.run (.inr ho)) (St₂.run (.inr ho))
  refine SameTrace.seq (range_trace X₃.C₁.S.ws X₃.C₂.S.ws (by omega_arith) (by omega_arith) X.C₁.S.wp
      (X₃.C₁.inp mp).toReady (X₃.C₂.inp mp).toReady (localReady X₃.C₁.S.ws ho.1 (by omega_arith) (by decide))
      (X₃.E _ mp) (ptrEq_local X₃.C₁.S.ws X₃.C₂.S.ws _) true)
    (range_ok X₃.C₁.S.ws (by omega_arith) X.C₁.S.wp (X₃.C₁.inp mp).toReady
      (localReady X₃.C₁.S.ws ho.1 (by omega_arith) (by decide)) true)
    (range_ok X₃.C₂.S.ws (by omega_arith) X.C₁.S.wp (X₃.C₂.inp mp).toReady
      (localReady X₃.C₂.S.ws ho.1 (by omega_arith) (by decide)) true)
    fun _ _ _ _ => SameTrace.block_nil

theorem deriveCompute_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (mx : (.input .nonce, qLen) ∈ ins)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Generate.deriveCompute umaal pLen qLen) s₁ s₂ :=
  SameTrace.seq (parameters_trace X mp mq mg D₁ D₂)
    (parameters_ok X.C₁.S (X.C₁.inp mp) (X.C₁.inp mq) (X.C₁.inp mg) D₁.hP D₁.hPo D₁.hQ D₁.hQo)
    (parameters_ok X.C₂.S (X.C₂.inp mp) (X.C₂.inp mq) (X.C₂.inp mg) D₂.hP D₂.hPo D₂.hQ D₂.hQo)
    fun _ _ ⟨_, Rn₁⟩ ⟨_, Rn₂⟩ => keyCompute_trace (X.run Rn₁ Rn₂) mp mq mg mx D₁ D₂

/-- A derivation's computation reads its operands through the same pointers in
two runs. -/
def ComputeTrace (compute : Nat → Nat → Prog isa) : Prop :=
  ∀ {base : Addr} {size₁ size₂ pLen qLen nP nQ : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State}, Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂ →
    (.input .p, pLen) ∈ ins → (.input .q, qLen) ∈ ins → (.input .g, pLen) ∈ ins → (.input .nonce, qLen) ∈ ins →
    DomainOk (val₁ (.input .p)) (val₁ (.input .q)) → DomainOk (val₂ (.input .p)) (val₂ (.input .q)) →
    SameTrace isa (compute pLen qLen) s₁ s₂

theorem keyCompute_computeTrace : ComputeTrace (Generate.keyCompute umaal) := keyCompute_trace
theorem deriveCompute_computeTrace : ComputeTrace (Generate.deriveCompute umaal) := deriveCompute_trace

end VG.Proof.Dsa.Arm
