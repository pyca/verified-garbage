module

public import VerifiedGarbage.Proof.Dsa.Arm.PublicKey
public import VerifiedGarbage.Impl.Dsa.Arm.Generate
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Dsa.Encoding
import VerifiedGarbage.Proof.Dsa.Arm.Pow
import VerifiedGarbage.Proof.Framework.Arm.Call

/-!
# DSA domain checks and key derivation on 32-bit ARM: the computations

`domain_gen_ok`: the flag `&=` g's range and `q ∣ p - 1`; `subgroup_gen_ok`:
`g^q = 1 mod p`; `parameters_ok`: both. `keyCompute_ok`: the flag `&=`
x's range and y's, with y = g^x mod p stored at `t2`; `deriveCompute_ok`:
both.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm
open VG.Proof.Ecdsa.Arm (mask32 mask32_and)
open VG.Proof.X25519.Arm (Rest wp_mov op2_reg)

variable {umaal : Bool}

/-- The checks of a domain beyond its shape. -/
abbrev domainChecks (P Q G : Nat) : Prop := ((1 < G ∧ G < P) ∧ (P - 1) % Q = 0) ∧ G ^ Q % P = 1

/-- The checks of a key beyond its domain's: x's range and y's. -/
abbrev keyChecks (P Q G X : Nat) : Prop := (0 < X ∧ X < Q) ∧ (1 < G ^ X % P ∧ G ^ X % P < P)

/-- The checks of a derivation beyond the domain's shape. -/
abbrev deriveChecks (P Q G X : Nat) : Prop := domainChecks P Q G ∧ keyChecks P Q G X

theorem domain_gen_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Generate.domain pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 ((1 < G ∧ G < P) ∧ (P - 1) % Q = 0) ∧ ValidationRun base s t := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := S.lens
  have big := S.big
  have fits := S.fits
  have Qlt := operand_lt_of Iq
  simp only [Generate.domain, Core.sequence, List.foldr]
  refine WP.seq (WP.mono (range_ok S.ws (by omega_arith) S.wp Ip.toReady Ig.toReady true) fun v₁ ⟨F₁, St₁⟩ => ?_)
  have S₁ := S.stage St₁
  have Ip₁ := Ip.next S St₁ (.inl ⟨rfl, rfl⟩)
  have Iq₁ := Iq.next S St₁ (.inl ⟨rfl, rfl⟩)
  rw [Ip.value, Ig.value] at F₁
  -- `p - 1`
  refine WP.seq (WP.mono (minus_ok (output := Impl.Dsa.Layout.t) S₁.ws (by omega_arith) S.wp Ip₁.toReady Ip₁.value hP hPo
    (by omega_arith) (by decide) (by decide) (by simp only [Impl.Dsa.Layout.t]; omega_arith) (by decide))
    fun v₃ ⟨B₃, St₃⟩ => ?_)
  have S₃ := S₁.stage St₃
  have ho₃ : 12016 ≤ Impl.Dsa.Layout.t ∧ Impl.Dsa.Layout.t + pLen ≤ 15712 := by
    simp only [Impl.Dsa.Layout.t]; omega_arith
  have Iq₃ := Iq₁.next S₁ St₃ (.inr ho₃)
  have L₃ : localVal base v₃ Impl.Dsa.Layout.t pLen = P - 1 := localVal_of_bytes B₃ (by
    have := operand_lt_of Ip; omega_arith)
  -- `(p - 1) mod q`
  refine WP.seq (WP.mono (reduce_ok (output := Impl.Dsa.Layout.u) S₃.ws (by omega_arith) S.wq Iq₃.toReady
    (count := .imm pLen) (input := .local Impl.Dsa.Layout.t) (show pLen < 2 ^ 16 by omega_arith)
    (localReady S₃.ws (by decide) (by simp only [countValue, Impl.Dsa.Layout.t]; omega_arith) (by decide))
    Iq₃.value hQ hQo (by decide) (by simp only [Impl.Dsa.Layout.u]; omega_arith) (by decide)) fun v₄ ⟨B₄, St₄⟩ => ?_)
  rw [countValue, local_operand S₃.ws (by simp only [Impl.Dsa.Layout.t]; omega_arith), L₃] at B₄
  have S₄ := S₃.stage St₄
  have ho₄ : 12016 ≤ Impl.Dsa.Layout.u ∧ Impl.Dsa.Layout.u + qLen ≤ 15712 := by
    simp only [Impl.Dsa.Layout.u]; omega_arith
  have L₄ : localVal base v₄ Impl.Dsa.Layout.u qLen = (P - 1) % Q :=
    localVal_of_bytes B₄ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega_arith)) (Nat.le_of_lt Qlt))
  -- `q ∣ p - 1`
  refine WP.seq (WP.mono (zero_ok S₄.ws (by omega_arith) S.wq
    (localReady (len := qLen) S₄.ws (by decide) (by simp only [Impl.Dsa.Layout.u]; omega_arith) (by decide)) false)
    fun v₅ ⟨F₅, St₅⟩ => WP.block_nil ⟨?_, ?_⟩)
  · rw [local_operand S₄.ws (by simp only [Impl.Dsa.Layout.u]; omega_arith), L₄] at F₅
    rw [F₅, St₄.maskW (by decide), St₃.maskW (by decide), F₁, BitVec.and_assoc, mask32_and]
    exact congrArg _ (mask32_iff (by simp only [↓reduceIte, Bool.false_eq_true] <;> omega_arith))
  · exact (((St₁.validationRun (.inl ⟨rfl, rfl⟩)).trans (St₃.validationRun (.inr ho₃))).trans
      (St₄.validationRun (.inr ho₄))).trans (St₅.validationRun (.inl ⟨rfl, rfl⟩))

theorem subgroup_gen_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G) (hP : 1 < P) (hPo : P % 2 = 1) :
    WP isa (Generate.subgroup umaal pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (G ^ Q % P = 1) ∧ ValidationRun base s t := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := S.lens
  have big := S.big
  have Plt := operand_lt_of Ip
  have ho : 12016 ≤ Impl.Dsa.Layout.t ∧ Impl.Dsa.Layout.t + pLen ≤ 15712 := by
    simp only [Impl.Dsa.Layout.t]; omega_arith
  have ht : Impl.Dsa.Layout.t + pLen < size := by omega_arith
  unfold Generate.subgroup
  refine WP.seq (WP.mono (power_ok (output := Impl.Dsa.Layout.t) S.ws (by omega_arith) S.wp q4 qp qw Ip.toReady
    Ig.toReady Iq.toReady Ip.value hP hPo ho.1 (by omega_arith) (by decide)) fun v₁ ⟨B₁, St₁⟩ => ?_)
  rw [Ig.value, Iq.value] at B₁
  have S₁ := S.stage St₁
  refine WP.mono (isOne_ok S₁.ws (by omega_arith) S.wp (localReady S₁.ws ho.1 ht (by decide)))
    fun v₂ ⟨F₂, St₂⟩ => ⟨?_, (St₁.validationRun (.inr ho)).trans (St₂.validationRun (.inl ⟨rfl, rfl⟩))⟩
  rw [local_operand S₁.ws (by omega_arith), localVal_of_bytes B₁ (Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) Plt)] at F₂
  rw [F₂, St₁.maskW (by decide)]

theorem parametersBody_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Generate.parametersBody umaal pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (domainChecks P Q G) ∧ ValidationRun base s t := by
  have big := S.big
  have fits := S.fits
  unfold Generate.parametersBody
  refine WP.seq (WP.mono (domain_gen_ok S Ip Iq Ig hP hPo hQ hQo) fun u ⟨Fu, Ru⟩ =>
    WP.mono (subgroup_gen_ok (S.run Ru.toRun) (Ip.run Ru.toRun (by omega_arith) fits)
      (Iq.run Ru.toRun (by omega_arith) fits) (Ig.run Ru.toRun (by omega_arith) fits) hP hPo)
      fun t ⟨Ft, Rt⟩ => ⟨?_, Ru.trans Rt⟩)
  rw [Ft, Fu, BitVec.and_assoc, mask32_and]

theorem lrSlots_fit {size : Nat} (hz : 204 ≤ size) : Pow.Fit size Generate.lrSlots := by
  intro x hx
  simp only [Generate.lrSlots, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨by decide, by omega_using [hz]⟩

/-- An input in a state of the same memory and regions. -/
theorem Input.of_mem {s t : State} {base : Addr} {size len v : Nat} {f : Impl.Dsa.Layout.Field}
    (I : Input s base size (.input f) len v) (M : t.mem = s.mem) (R : t.rd = s.rd) (W : t.wr = s.wr) :
    Input t base size (.input f) len v := by
  have P : pointerValue base t (.input f) = pointerValue base s (.input f) := by simp only [pointerValue, M]
  exact ⟨⟨I.ok, by rw [P]; exact I.fits, by rw [P, R, W]; exact I.reads,
    by rw [P]; exact I.apart⟩, by rw [P]; exact I.outside, by rw [operand, P, M]; exact I.value⟩

/-- An input after `lr` is saved. -/
theorem Input.of_lrSave {s t : State} {base : Addr} {size len v : Nat} {p : Impl.Dsa.Layout.Pointer}
    (I : Input s base size p len v) (R : Rest [] s t) (O : Outs base (Pow.words Generate.lrSlots) s.mem t.mem) :
    Input t base size p len v := by
  have H : ∀ r ∈ Pow.words Generate.lrSlots, r.1 + r.2 ≤ 64 ∨ 116 ≤ r.1 := by decide
  have P := pointerValue_keep (R.gpr .r12 (by decide)) O H I.ok
  refine ⟨I.toReady.keep_rest R (O := O) (hO := H), by rw [P]; exact I.outside, ?_⟩
  rw [operand, P, I.toReady.bytes O (by decide)]
  exact I.value

/-- `vg_dsa_parameters_{p_len}_{q_len}` from its entry, its working space in `r0`:
`parametersBody`, with `lr` kept and the working space left in `r12`. -/
theorem parametersFn_ok {e : State} {base : Addr} {size pLen qLen nP nQ P Q G : Nat}
    (E : Pow.Entry e base size) (big : 15712 < size)
    (wp : Width pLen nP) (wq : Width qLen nQ) (qp : qLen ≤ pLen) (q32 : qLen ≤ 32)
    (Ip : Input e base size (.input .p) pLen P) (Iq : Input e base size (.input .q) qLen Q)
    (Ig : Input e base size (.input .g) pLen G)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Generate.parametersFn umaal pLen qLen) e fun t =>
      maskW base t = maskW base e &&& mask32 (domainChecks P Q G) ∧
      Rest (.r12 :: coreClob) e t ∧ Outs base runRanges e.mem t.mem ∧
      t.gpr .lr = e.gpr .lr ∧ t.gpr .r12 = e.gpr .r0 := by
  have fits : size ≤ 2 ^ 32 := by have := E.nowrap; omega_using [this]
  unfold Generate.parametersFn
  refine WP.seq (wp_mov (op2_reg e .r0) fun s₁ U => ?_)
  have W₁ : Ws s₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
  refine WP.mono (Pow.stores_ok Generate.lrSlots W₁ (lrSlots_fit (by omega_using [big])) (by unfold Pow.Apart; decide))
    fun s₂ ⟨Saved, O, R⟩ => ?_
  have S₂ : Sched s₂ base size pLen qLen nP nQ := ⟨W₁.of_rest R (by decide), big, wp, wq, qp, q32⟩
  refine WP.seq (WP.mono (parametersBody_ok (umaal := umaal) S₂
    ((Ip.of_mem U.mem U.rd U.wr).of_lrSave R O) ((Iq.of_mem U.mem U.rd U.wr).of_lrSave R O)
    ((Ig.of_mem U.mem U.rd U.wr).of_lrSave R O) hP hPo hQ hQo) fun s₃ ⟨F, Rn⟩ => ?_)
  refine WP.mono (Pow.loads_ok Generate.lrSlots (Rn.toRun.ws S₂.ws) (lrSlots_fit (by omega_using [big]))
    (by decide) (by decide)) fun t ⟨L, R₄, M⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩
  · have K := maskW_keep O (by
      intro r hr
      simp only [Pow.words, Generate.lrSlots, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      exact .inr (by decide))
    rw [show maskW base t = maskW base s₃ from congrArg (fun m => m.readW (off base 116) 32) M, F, K,
      show maskW base s₁ = maskW base e from congrArg (fun m => m.readW (off base 116) 32) U.mem]
  · refine ⟨fun r hr => ?_, by rw [R₄.rd, Rn.rest.rd, R.rd, U.rd], by rw [R₄.wr, Rn.rest.wr, R.wr, U.wr],
      by rw [R₄.sp, Rn.rest.sp, R.sp, U.sp]⟩
    have hr' : r ≠ .lr ∧ r ≠ .r12 ∧ r ∉ coreClob := by revert hr; cases r <;> decide
    rw [R₄.gpr _ (by simp only [Generate.lrSlots, List.map_cons, List.map_nil, List.mem_singleton]; exact hr'.1),
      Rn.rest.gpr _ hr'.2.2, R.gpr _ (by simp), U.other _ hr'.2.1]
  · rw [M, ← U.mem]
    refine (Pow.outs_within O fun r hr => ?_).trans Rn.mem
    simp only [Pow.words, Generate.lrSlots, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨(168, 36), by simp [runRanges], by decide, by decide⟩
  · have L' := L (.lr, 168) (by simp [Generate.lrSlots])
    rw [L', Rn.saved 168 (by decide) (by decide), Saved (.lr, 168) (by simp [Generate.lrSlots]),
      U.other _ (by decide)]
  · rw [R₄.gpr _ (by simp [Generate.lrSlots]), Rn.rest.gpr _ (by decide), R.gpr _ (by simp), U.gpr]

theorem parameters_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Generate.parameters umaal pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (domainChecks P Q G) ∧ Run base s t := by
  unfold Generate.parameters
  refine WP.seq (wp_mov (op2_reg s .r12) fun u U => WP.block_nil ?_)
  have Mu : u.callEntry.mem = s.mem := by rw [State.callEntry_mem, U.mem]
  have Ru : u.callEntry.rd = s.rd := by rw [State.callEntry_rd, U.rd]
  have Wu : u.callEntry.wr = s.wr := by rw [State.callEntry_wr, U.wr]
  have e0 : u.callEntry.gpr .r0 = s.gpr .r12 := by rw [State.callEntry_gpr _ (by decide), U.gpr]
  have E : Pow.Entry u.callEntry base size := ⟨by rw [e0]; exact S.ws.wb, by rw [Wu]; exact S.ws.wr, S.ws.nowrap⟩
  obtain ⟨tr, v, Ex, F, Rv, Ov, L, V12⟩ := parametersFn_ok (umaal := umaal) (P := P) (Q := Q) (G := G) E S.big
    S.wp S.wq S.qp S.q32 (Ip.of_mem Mu Ru Wu) (Iq.of_mem Mu Ru Wu) (Ig.of_mem Mu Ru Wu) hP hPo hQ hQo
  have Ret : isa.ret u.callEntry v = some v := by
    simp only [isa, ret, L, ite_true]
  refine ⟨_, v, .call (call_callEntry u) Ex Ret, ?_, ?_, ?_⟩
  · rw [F, show maskW base u.callEntry = maskW base s from congrArg (fun m => m.readW (off base 116) 32) Mu]
  · refine ⟨fun r hr => ?_, by rw [Rv.rd, Ru], by rw [Rv.wr, Wu], by rw [Rv.sp, State.callEntry_sp, U.sp]⟩
    have hr' : r = .r11 ∨ r = .r12 := by revert hr; cases r <;> decide
    rcases hr' with rfl | rfl
    · rw [Rv.gpr .r11 (by decide), State.callEntry_gpr _ (by decide), U.other .r11 (by decide)]
    · rw [V12, e0]
  · rw [← Mu]; exact Ov

/-- The flag `&=` x's range and y's, with y = g^x mod p stored at `t2`. -/
theorem keyCompute_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G X : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G) (Ix : Input s base size (.input .nonce) qLen X)
    (hP : 1 < P) (hPo : P % 2 = 1) :
    WP isa (Generate.keyCompute umaal pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (keyChecks P Q G X) ∧
      Spec.Rsa.bytesAt t.mem (off base Impl.Dsa.Layout.t2) pLen = Spec.Dsa.encodeBE pLen (G ^ X % P) ∧
      Run base s t := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := S.lens
  have big := S.big
  have fits := S.fits
  have Plt := operand_lt_of Ip
  have ho : 12016 ≤ Impl.Dsa.Layout.t2 ∧ Impl.Dsa.Layout.t2 + pLen ≤ 15712 := by
    simp only [Impl.Dsa.Layout.t2]; omega_arith
  have ht : Impl.Dsa.Layout.t2 + pLen < size := by omega_arith
  simp only [Generate.keyCompute, Core.sequence, List.foldr]
  -- `0 < x < q`
  refine WP.seq (WP.mono (range_ok S.ws (by omega_arith) S.wq Iq.toReady Ix.toReady false)
    fun v₂ ⟨F₂, St₂⟩ => ?_)
  rw [Iq.value, Ix.value] at F₂
  have S₂ := S.stage St₂
  have nx₂ : ∀ {p : Impl.Dsa.Layout.Pointer} {len v : Nat}, Input s base size p len v → Input v₂ base size p len v :=
    fun I => I.next S St₂ (.inl ⟨rfl, rfl⟩)
  -- `y = g^x mod p`
  refine WP.seq (WP.mono (power_ok (output := Impl.Dsa.Layout.t2) S₂.ws (by omega_arith) S.wp q4 qp qw (nx₂ Ip).toReady
    (nx₂ Ig).toReady (nx₂ Ix).toReady (nx₂ Ip).value hP hPo ho.1 (by omega_arith) (by decide)) fun v₃ ⟨B₃, St₃⟩ => ?_)
  rw [(nx₂ Ig).value, (nx₂ Ix).value] at B₃
  have S₃ := S₂.stage St₃
  have Ip₃ := (nx₂ Ip).next S₂ St₃ (.inr ho)
  -- `1 < y < p`
  refine WP.seq (WP.mono (range_ok S₃.ws (by omega_arith) S.wp Ip₃.toReady (localReady S₃.ws ho.1 ht (by decide)) true)
    fun v₄ ⟨F₄, St₄⟩ => WP.block_nil ⟨?_, ?_, ?_⟩)
  · rw [local_operand S₃.ws (by omega_arith), localVal_of_bytes B₃ (Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) Plt),
      Ip₃.value] at F₄
    rw [F₄, St₃.maskW (by decide), F₂, BitVec.and_assoc, mask32_and]
    exact congrArg _ (mask32_iff (by simp only [Bool.false_eq_true, ↓reduceIte, keyChecks] <;> omega_arith))
  · have K : localVal base v₄ Impl.Dsa.Layout.t2 pLen = G ^ X % P :=
      (St₄.localVal_eq (by decide) (by omega_arith) (by decide) (.inr (by simp only [Impl.Dsa.Layout.t2]; omega_arith))).trans
        (localVal_of_bytes B₃ (Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) Plt))
    have L : (Spec.Rsa.bytesAt v₄.mem (off base Impl.Dsa.Layout.t2) pLen).length = pLen := by
      simp [Spec.Rsa.bytesAt]
    have e := VG.Proof.Dsa.encodeBE_decodeBE (Spec.Rsa.bytesAt v₄.mem (off base Impl.Dsa.Layout.t2) pLen)
    rw [L] at e
    rw [← K]
    exact e.symm
  · exact ((St₂.run (.inl ⟨rfl, rfl⟩)).trans (St₃.run (.inr ho))).trans (St₄.run (.inl ⟨rfl, rfl⟩))

/-- What a derivation's computation does, with `C` the checks it makes:
the flag `&=` them, y = g^x mod p at `t2`, and nothing else changed. -/
def ComputeOk (compute : Nat → Nat → Prog isa) (C : Nat → Nat → Nat → Nat → Prop)
    [∀ P Q G X, Decidable (C P Q G X)] : Prop :=
  ∀ {s : State} {base : Addr} {size pLen qLen nP nQ P Q G X : Nat},
    Sched s base size pLen qLen nP nQ → Input s base size (.input .p) pLen P →
    Input s base size (.input .q) qLen Q → Input s base size (.input .g) pLen G →
    Input s base size (.input .nonce) qLen X → 1 < P → P % 2 = 1 → 255 < Q → Q % 2 = 1 →
    WP isa (compute pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (C P Q G X) ∧
      Spec.Rsa.bytesAt t.mem (off base Impl.Dsa.Layout.t2) pLen = Spec.Dsa.encodeBE pLen (G ^ X % P) ∧
      Run base s t

theorem deriveCompute_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G X : Nat}
    (S : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G) (Ix : Input s base size (.input .nonce) qLen X)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Generate.deriveCompute umaal pLen qLen) s fun t =>
      maskW base t = maskW base s &&& mask32 (deriveChecks P Q G X) ∧
      Spec.Rsa.bytesAt t.mem (off base Impl.Dsa.Layout.t2) pLen = Spec.Dsa.encodeBE pLen (G ^ X % P) ∧
      Run base s t := by
  have big := S.big
  have fits := S.fits
  unfold Generate.deriveCompute
  refine WP.seq (WP.mono (parameters_ok S Ip Iq Ig hP hPo hQ hQo) fun v₁ ⟨F₁, R₁⟩ => ?_)
  have nx : ∀ {p : Impl.Dsa.Layout.Pointer} {len v : Nat}, Input s base size p len v → Input v₁ base size p len v :=
    fun I => I.run R₁ (by omega_arith) fits
  refine WP.mono (keyCompute_ok (S.run R₁) (nx Ip) (nx Iq) (nx Ig) (nx Ix) hP hPo) fun t ⟨F, Y, R⟩ =>
    ⟨?_, Y, R₁.trans R⟩
  rw [F, F₁, BitVec.and_assoc, mask32_and]

theorem keyCompute_computeOk : ComputeOk (Generate.keyCompute umaal) keyChecks :=
  fun S Ip Iq Ig Ix hP hPo _ _ => keyCompute_ok S Ip Iq Ig Ix hP hPo

theorem deriveCompute_computeOk : ComputeOk (Generate.deriveCompute umaal) deriveChecks :=
  fun S Ip Iq Ig Ix hP hPo hQ hQo => deriveCompute_ok S Ip Iq Ig Ix hP hPo hQ hQo

end VG.Proof.Dsa.Arm
