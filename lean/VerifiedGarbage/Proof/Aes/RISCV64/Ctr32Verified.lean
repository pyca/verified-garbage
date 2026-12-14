module

public import VerifiedGarbage.Proof.Aes.RISCV64.Ctr32
public import VerifiedGarbage.Proof.Aes.RISCV64.Ctr32Bs
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Proof.Gcm.Contract
meta import VerifiedGarbage.Proof.Gcm.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Aes.RISCV64.Ctr32
meta import VerifiedGarbage.Proof.Aes.RISCV64.Ctr32Bs
meta import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Gcm.Contract
meta import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.Impl.Aes.RISCV64.Ctr32

/-!
# AES counter mode on RISC-V: `Verified`

Correctness (`Ctr32.lean`), constant time (by taint tracking,
`taint_decide`: only the pointers, `rounds`, `n` and what is computed from
them reach addresses and branches), and a state satisfying the
precondition, against `Proof.Aes.ctr32RISCV64`, then moved to the shared
contract of `Spec/Gcm/Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.Aes.RISCV64

open VG VG.RISCV64 VG.Proof.Aes

/-! ## Constant time

On data not at multiples of 8, the groups keep the data's address and the
blocks left in the scratch buffer across the call of the loop of groups,
where the taint analysis, whose memory is secret, does not see them as
public. So two runs are related (`RelCT`), as AES-GCM's are
(`Proof/AesGcm/RISCV64/CTBase.lean`): `CTI I c`, two runs of `c` from states
that both satisfy `I` leak the same, where `I` fixes the public values
(pointers, `rounds`, `n`) as parameters and leaves the secrets existential.
Each piece is checked by the taint analysis from the registers whose values
`I` fixes, and the correctness lemmas give each run's state after it. -/

open VG.Impl.Aes.RISCV64 (uIn uLoad uOut uBody uLoop stS uA1 alignTest ctrGroups srcReg ctrCall ctrCallK t0 t1 t2 sb)
open VG.RISCV64.Steps (Upd)

abbrev Both (I : State → Prop) : State → State → Prop := fun s₁ s₂ => I s₁ ∧ I s₂

abbrev CTI (I : State → Prop) (c : Prog isa) : Prop := RelCT isa (Both I) c fun _ _ => True

theorem CTI.mono {I J : State → Prop} {c : Prog isa} (h : CTI I c) (hi : ∀ s, J s → I s) : CTI J c :=
  RelCT.mono h (fun _ _ hh => ⟨hi _ hh.1, hi _ hh.2⟩) fun _ _ _ => trivial

theorem CTI.seq {I J : State → Prop} {c₁ c₂ : Prog isa} (h₁ : CTI I c₁) (w : ∀ s, I s → WP isa c₁ s J)
    (h₂ : CTI J c₂) : CTI I (.seq c₁ c₂) :=
  ((h₁.wp fun s₁ s₂ h => ⟨w s₁ h.1, w s₂ h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2).seq h₂

theorem CTI.ite {I : State → Prop} {c : Cond} {t e : Prog isa} (b : Bool)
    (ev : ∀ s, I s → isa.eval c s = some b) (ht : b = true → CTI I t) (he : b = false → CTI I e) :
    CTI I (.ite c t e) := by
  refine RelCT.ite (fun _ _ h => by rw [ev _ h.1, ev _ h.2]) ?_ ?_
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨hp, hc⟩ e₁ e₂
    rw [ev _ hp.1] at hc
    exact ht (Option.some.inj hc) _ _ _ _ _ _ hp e₁ e₂
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨hp, hc⟩ e₁ e₂
    rw [ev _ hp.1] at hc
    exact he (Option.some.inj hc) _ _ _ _ _ _ hp e₁ e₂

/-- Code the taint analysis checks from the registers `rs`, whose values `I` fixes. -/
theorem CTI.taintEq {I : State → Prop} {c : Prog isa} (rs : List Reg) (v : Reg → BitVec 64) (sp : Addr)
    (hp : ∀ s, I s → s.sp = sp ∧ ∀ r ∈ rs, s.gpr r = v r)
    (hc : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs rs) c h).isSome = true) : CTI I c := by
  obtain ⟨h, hc⟩ := hc
  exact RelCT.taint (A := VG.RISCV64.taint) (Taint.ofRegs rs) (fun x y hh =>
    ⟨(hp x hh.1).1.trans (hp y hh.2).1.symm, fun r hr =>
      ((hp x hh.1).2 r (Taint.mem_ofRegs.mp hr)).trans ((hp y hh.2).2 r (Taint.mem_ofRegs.mp hr)).symm⟩) hc

theorem CTI.skip {I : State → Prop} : CTI I (.block []) := by
  intro _ _ _ _ _ _ _ e₁ e₂
  cases e₁ with
  | block h₁ =>
    cases e₂ with
    | block h₂ =>
      simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact ⟨h₁.2.symm.trans h₂.2, trivial⟩

/-- Three pieces in sequence, checked together, and then the rest. -/
theorem CTI.split3 {I J : State → Prop} {a b c r : Prog isa} (h : CTI I (.seq a (.seq b c)))
    (w : ∀ s, I s → WP isa (.seq a (.seq b c)) s J) (hr : CTI J r) : CTI I (.seq a (.seq b (.seq c r))) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨i₁, i₂⟩ e₁ e₂
  cases e₁ with
  | seq ea₁ e₁ =>
    cases e₁ with
    | seq eb₁ e₁ =>
      cases e₁ with
      | seq ec₁ er₁ =>
        cases e₂ with
        | seq ea₂ e₂ =>
          cases e₂ with
          | seq eb₂ e₂ =>
            cases e₂ with
            | seq ec₂ er₂ =>
              obtain ⟨ht, -⟩ := h _ _ _ _ _ _ ⟨i₁, i₂⟩ (.seq ea₁ (.seq eb₁ ec₁)) (.seq ea₂ (.seq eb₂ ec₂))
              obtain ⟨_, _, f₁, j₁⟩ := w _ i₁
              obtain ⟨_, _, f₂, j₂⟩ := w _ i₂
              obtain ⟨-, rfl⟩ := Exec.det (.seq ea₁ (.seq eb₁ ec₁)) f₁
              obtain ⟨-, rfl⟩ := Exec.det (.seq ea₂ (.seq eb₂ ec₂)) f₂
              obtain ⟨hr', -⟩ := hr _ _ _ _ _ _ ⟨j₁, j₂⟩ er₁ er₂
              simp only [← List.append_assoc] at ht ⊢
              rw [ht, hr']
              exact ⟨rfl, trivial⟩

/-- Constant time, from an invariant both initial states satisfy. -/
theorem ct_of {pre : State → Prop} {pub : State → State → Prop} {c : Prog isa}
    (h : ∀ σ₁ σ₂, pre σ₁ → pre σ₂ → pub σ₁ σ₂ → ∃ I : State → Prop, I σ₁ ∧ I σ₂ ∧ CTI I c) :
    ConstantTime isa pre pub c := fun _ _ _ _ _ _ h₁ h₂ hp e₁ e₂ => by
  obtain ⟨I, i₁, i₂, hc⟩ := h _ _ h₁ h₂ hp
  exact (hc _ _ _ _ _ _ ⟨i₁, i₂⟩ e₁ e₂).1

/-! ### The groups of data not at multiples of 8 -/

section U

variable {o : Bool} {call : Prog isa} {X b S D : Addr} {n R : Nat} {SP A0 : Addr} {PA : BitVec 64 → Prop}

/-- Before group `g`: the public values are the parameters. -/
def UI (o : Bool) (call : Prog isa) (X b S D : Addr) (n R : Nat) (SP A0 : Addr) (PA : BitVec 64 → Prop)
    (g : Nat) (s : State) : Prop :=
  ∃ (m₀ : Mem) (s₂ : State) (w : List Byte) (icb : Spec.Gcm.Block) (A1 : BitVec 64),
    DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧ s₂.gpr .a0 = A0 ∧ PA A1 ∧
    (∀ g s, UPre s₂ b D n icb A1 g s → WP isa call s (UPost b n R w icb g s)) ∧
    UInv o m₀ s₂ b S D n R w icb A1 g s

/-- What the call on a group copied to the buffer needs. -/
def UC (o : Bool) (X b S D : Addr) (n : Nat) (SP A0 : Addr) (PA : BitVec 64 → Prop) (g : Nat) (s : State) :
    Prop :=
  ∃ (s₂ : State) (icb : Spec.Gcm.Block) (A1 : BitVec 64),
    DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧ s₂.gpr .a0 = A0 ∧ PA A1 ∧ UPre s₂ b D n icb A1 g s

/-- The registers the copy in reads. -/
def uInRegs (o : Bool) : List Reg := if o then [.a2, .a3, .a4, .a5] else [.a3, .a4, .a5]

theorem uBody_ct
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (hct : ∀ g, CTI (UC o X b S D n SP A0 PA g) call) (g : Nat) :
    CTI (UI o call X b S D n R SP A0 PA g) (uBody call o) := by
  unfold uBody
  refine CTI.seq (J := fun s => ∃ (m₀ : Mem) (s₂ : State) (w : List Byte) (icb : Spec.Gcm.Block) (A1 : BitVec 64),
      DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧ s₂.gpr .a0 = A0 ∧ PA A1 ∧
      (∀ g s, UPre s₂ b D n icb A1 g s → WP isa call s (UPost b n R w icb g s)) ∧
      UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s) ?_ ?_ ?_
  · refine CTI.taintEq (uInRegs o) (fun r => if r = .a2 then S + BitVec.ofNat 64 (64 * g) else
      if r = .a3 then D + BitVec.ofNat 64 (64 * g) else if r = .a4 then BitVec.ofNat 64 (n - 4 * g) else b) SP
      (fun s ⟨_, _, _, _, _, hd, hsp, _, _, _, hi⟩ => ⟨hi.sp.trans hsp, fun r hr => ?_⟩) hIn
    cases o with
    | false =>
      simp only [uInRegs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hi.a3
      · exact hi.a4
      · exact hi.base
    | true =>
      simp only [uInRegs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hi.sr
      · exact hi.a3
      · exact hi.a4
      · exact hi.base
  · intro s ⟨m₀, s₂, w, icb, A1, hd, hsp, ha0, hpa, hU, hi⟩
    exact WP.mono (uIn_ok hd hi) fun s' hm => ⟨m₀, s₂, w, icb, A1, hd, hsp, ha0, hpa, hU, hm⟩
  refine CTI.seq (J := fun s => ∃ (m₀ : Mem) (s₂ : State) (w : List Byte) (icb : Spec.Gcm.Block) (A1 : BitVec 64)
      (s₅ : State), DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧ s₂.gpr .a0 = A0 ∧
      UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s₅ ∧ UPost b n R w icb g s₅ s) ?_ ?_ ?_
  · exact (hct g).mono fun s ⟨_, s₂, _, icb, A1, hd, hsp, ha0, hpa, _, hm⟩ => ⟨s₂, icb, A1, hd, hsp, ha0, hpa, hm.pre⟩
  · intro s ⟨m₀, s₂, w, icb, A1, hd, hsp, ha0, _, hU, hm⟩
    exact WP.mono (hU g s hm.pre) fun s' hp => ⟨m₀, s₂, w, icb, A1, s, hd, hsp, ha0, hm, hp⟩
  refine CTI.seq (J := fun s₈ => ∃ (m₀ : Mem) (s₂ : State) (w : List Byte) (icb : Spec.Gcm.Block) (A1 : BitVec 64)
      (s₅ s : State), DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧
      UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s₅ ∧ UPost b n R w icb g s₅ s ∧
      s₈.gpr .a3 = D + BitVec.ofNat 64 (64 * g) ∧ s₈.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) ∧
      (∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s₈.gpr r = s.gpr r) ∧ s₈.sp = s.sp) ?_ ?_ ?_
  · exact CTI.taintEq [.a5] (fun _ => b) SP (fun s ⟨_, _, _, _, _, _, _, hsp, _, hm, hp⟩ =>
      ⟨hp.sp.trans (hm.pre.sp.trans hsp), fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.base⟩) hLd
  · intro s ⟨m₀, s₂, w, icb, A1, s₅, hd, hsp, _, hm, hp⟩
    exact WP.mono (uLoad_ok hd hm hp) fun s₈ ⟨a3, a4, _, l, _, _, _, sp⟩ =>
      ⟨m₀, s₂, w, icb, A1, s₅, s, hd, hsp, hm, hp, a3, a4, l, sp⟩
  · exact CTI.taintEq [.a3, .a4, .a5] (fun r => if r = .a3 then D + BitVec.ofNat 64 (64 * g) else
      if r = .a4 then BitVec.ofNat 64 (n - 4 * g) else b) SP
      (fun s₈ ⟨_, _, _, _, _, _, _, _, hsp, hm, hp, a3, a4, l, sp⟩ => ⟨sp.trans (hp.sp.trans (hm.pre.sp.trans hsp)),
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact a3
          · exact a4
          · rw [l _ (by decide) (by decide) (by decide)]; exact hp.base⟩) hOut

theorem uBody_rel
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (hct : ∀ g, CTI (UC o X b S D n SP A0 PA g) call) (k : Nat) :
    RelCT isa (fun s₁ s₂ => ∃ g, k = n - 4 * g ∧ UI o call X b S D n R SP A0 PA g s₁ ∧
        UI o call X b S D n R SP A0 PA g s₂) (uBody call o)
      fun s₁ s₂ => isa.eval (.nonzero .a4) s₁ = isa.eval (.nonzero .a4) s₂ ∧
        (isa.eval (.nonzero .a4) s₁ = some false → True) ∧
        (isa.eval (.nonzero .a4) s₁ = some true → ∃ m < k, ∃ g, m = n - 4 * g ∧
          UI o call X b S D n R SP A0 PA g s₁ ∧ UI o call X b S D n R SP A0 PA g s₂) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨g, hk, h₁, h₂⟩ e₁ e₂
  obtain ⟨ht, -⟩ := uBody_ct hIn hLd hOut hct g _ _ _ _ _ _ ⟨h₁, h₂⟩ e₁ e₂
  obtain ⟨m₁, r₁, w₁, c₁, a₁, hd₁, sp₁, a0₁, pa₁, hU₁, hi₁⟩ := h₁
  obtain ⟨m₂, r₂, w₂, c₂, a₂, hd₂, sp₂, a0₂, pa₂, hU₂, hi₂⟩ := h₂
  obtain ⟨_, _, f₁, q₁⟩ := uBody_ok hd₁ hU₁ hi₁
  obtain ⟨_, _, f₂, q₂⟩ := uBody_ok hd₂ hU₂ hi₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  refine ⟨ht, ?_⟩
  rcases q₁ with ⟨z₁, l₁, -⟩ | ⟨z₁, i₁⟩ <;> rcases q₂ with ⟨z₂, l₂, -⟩ | ⟨z₂, i₂⟩
  · exact ⟨by rw [z₁, z₂], fun _ => trivial, fun h => by rw [z₁] at h; cases h⟩
  · exact absurd i₂.hg (by omega_using [l₁])
  · exact absurd i₁.hg (by omega_using [l₂])
  · exact ⟨by rw [z₁, z₂], fun _ => trivial, fun _ => ⟨n - 4 * (g + 1), by have := hi₁.hg; omega_using [hk, this],
      g + 1, rfl, ⟨m₁, r₁, w₁, c₁, a₁, hd₁, sp₁, a0₁, pa₁, hU₁, i₁⟩, ⟨m₂, r₂, w₂, c₂, a₂, hd₂, sp₂, a0₂, pa₂, hU₂, i₂⟩⟩⟩

/-- At the groups of data not at multiples of 8. -/
def UE (o : Bool) (call : Prog isa) (X b S D : Addr) (n R : Nat) (SP A0 : Addr) (PA : BitVec 64 → Prop)
    (s : State) : Prop :=
  ∃ (m₀ : Mem) (s₂ : State) (w : List Byte) (icb : Spec.Gcm.Block),
    DSetup o s₂ X b S D n ∧ s₂.sp = SP ∧ s₂.gpr .a0 = A0 ∧ PA (s.gpr .a1) ∧
    (∀ g s', UPre s₂ b D n icb (s.gpr .a1) g s' → WP isa call s' (UPost b n R w icb g s')) ∧
    GInvK o m₀ s₂ b S D n R w icb 0 s

theorem uLoop_ct
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (hct : ∀ g, CTI (UC o X b S D n SP A0 PA g) call) :
    CTI (UE o call X b S D n R SP A0 PA) (uLoop call o) := by
  unfold uLoop
  refine CTI.seq (J := UI o call X b S D n R SP A0 PA 0)
    (CTI.taintEq [.a5] (fun _ => b) SP (fun s ⟨_, _, _, _, _, hsp, _, _, _, hi⟩ => ⟨hi.sp.trans hsp, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hi.base⟩) hSt) ?_ ?_
  · intro s ⟨m₀, s₂, w, icb, hd, hsp, ha0, hpa, hU, hi⟩
    exact WP.mono (uStart_ok hd hi) fun s' h => ⟨m₀, s₂, w, icb, s.gpr .a1, hd, hsp, ha0, hpa, hU, h⟩
  · exact (RelCT.loop _ (uBody_rel hIn hLd hOut hct) n).mono (fun s₁ s₂ h => ⟨0, by simp, h.1, h.2⟩)
      fun _ _ _ => trivial

/-- At the groups. -/
def GE (o : Bool) (callU : Prog isa) (X b S D : Addr) (n R : Nat) (SP A0 : Addr) (PA : BitVec 64 → Prop)
    (s : State) : Prop :=
  ∃ (m₀ : Mem) (w : List Byte) (icb : Spec.Gcm.Block),
    DSetup o s X b S D n ∧ s.sp = SP ∧ s.gpr .a0 = A0 ∧ PA (s.gpr .a1) ∧
    (∀ g s', UPre s b D n icb (s.gpr .a1) g s' → WP isa callU s' (UPost b n R w icb g s')) ∧
    GInvK o m₀ s b S D n R w icb 0 s

/-- The registers the alignment test reads. -/
def atRegs (o : Bool) : List Reg := if o then [.a2, .a3] else [.a3]

theorem ctrGroups_ct {callA callU : Prog isa}
    (hAT : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (atRegs o)) (.block (alignTest o)) h).isSome = true)
    (hA : CTI (fun s' => ∃ s v, GE o callU X b S D n R SP A0 PA s ∧ Upd s s' t0 v) callA)
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (hct : ∀ g, CTI (UC o X b S D n SP A0 PA g) callU) :
    CTI (GE o callU X b S D n R SP A0 PA) (ctrGroups callA callU o) := by
  unfold ctrGroups
  refine CTI.seq (J := fun s' => ∃ s v, GE o callU X b S D n R SP A0 PA s ∧ Upd s s' t0 v ∧
      isa.eval (.zero t0) s' = some (decide (D.toNat % 8 = 0 ∧ S.toNat % 8 = 0))) ?_ ?_ ?_
  · refine CTI.taintEq (atRegs o) (fun r => if r = .a2 then S else D) SP
      (fun s ⟨_, _, _, hd, hsp, _, _, _, hi⟩ => ⟨hsp, fun r hr => ?_⟩) hAT
    cases o with
    | false =>
      simp only [atRegs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr; subst hr
      have := hi.a3; simpa using this
    | true =>
      simp only [atRegs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := hi.sr; simpa [srcReg] using this
      · have := hi.a3; simpa using this
  · intro s hs
    obtain ⟨_, _, _, hd, _, _, _, _, hi⟩ := id hs
    exact alignTest_wp (by have := hi.a3; simpa using this) (by have := hi.sr; simpa using this) hd.inPlace
      fun s' v u ev => ⟨s, v, hs, u, ev⟩
  refine CTI.ite (decide (D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)) (fun s ⟨_, _, _, _, ev⟩ => ev)
    (fun _ => hA.mono fun s ⟨s₂, v, hs, u, _⟩ => ⟨s₂, v, hs, u⟩) (fun _ => ?_)
  refine (uLoop_ct (R := R) hSt hIn hLd hOut hct).mono fun s' ⟨s, v, ⟨m₀, w, icb, hd, hsp, ha0, hpa, hU, hi⟩, u, _⟩ => ?_
  obtain a1 : s'.gpr .a1 = s.gpr .a1 := u.other _ (by decide)
  refine ⟨m₀, s, w, icb, hd, hsp, ha0, by rw [a1]; exact hpa, by rw [a1]; exact hU, ?_⟩
  exact ⟨hi.hg, by rw [u.other _ (by decide)]; exact hi.a3, by rw [u.other _ (srcReg_keep o).1]; exact hi.sr,
    by rw [u.other _ (by decide)]; exact hi.a4,
    by rw [u.other _ (by decide)]; exact hi.base, u.other _ (by decide),
    u.other _ (by decide), u.rd.trans hi.rd, u.wr.trans hi.wr, u.sp.trans hi.sp,
    u.mem ▸ hi.frame, by rw [u.mem]; exact hi.num, u.mem ▸ hi.data⟩

end U

/-! ### `vg_aes_ctr32` and `vg_aes_ctr32_to` -/

/-- The public registers on entry. -/
def pubRegs (o : Bool) : List Reg := if o then [.a0, .a1, .a2, .a3, .a4, .a5, .a6] else [.a0, .a1, .a2, .a3, .a4, .a5]

/-- The source. -/
def srcOf (o : Bool) (s : State) : Addr := if o then s.gpr .a6 else s.gpr .a3

/-- The registers the call on aligned data reads. -/
def callRegs (o : Bool) : List Reg := if o then [.a0, .a2, .a3, .a4, .a5] else [.a0, .a3, .a4, .a5]

theorem pub_mem (o : Bool) : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5], r ∈ pubRegs o := by
  cases o <;> decide

/-- The groups of `ctr32With`, from the state after the round keys. -/
theorem cmid_ge {o : Bool} {s₀ s : State} {S : Addr} (hp : CPre o s₀ S) (hm : CMid o s₀ S s)
    (hn0 : (s₀.gpr .a4).toNat ≠ 0) :
    GE o (ctrCall false) (s₀.gpr .a5) (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat s₀.sp
      (cbase s₀ + BitVec.ofNat 64 (1920 - 64 * (s₀.gpr .a1).toNat)) (fun _ => True) s := by
  have hs := hm.setup
  exact ⟨s₀.mem, cw s₀, cicb s₀, hs.dsetup hp.inPlace, hm.sp, hm.a0, trivial, callU_ok hs hm.a0 _,
    ⟨by omega_using [hn0], by rw [hm.a3]; simp, by rw [hm.sr]; simp, by rw [hm.a4]; simp, hs.base, rfl, rfl,
      rfl, rfl, rfl, Frame.refl _ _, hm.num, hm.data⟩⟩

/-- What the groups need fixed, from the public registers. -/
theorem ge_pub {o : Bool} {callU : Prog isa} {s₀ σ s : State} {PA : BitVec 64 → Prop}
    (hr : ∀ r ∈ pubRegs o, s₀.gpr r = σ.gpr r) (hsp : s₀.sp = σ.sp)
    (h : GE o callU (s₀.gpr .a5) (cbase s₀) (srcOf o s₀) (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat
      s₀.sp (cbase s₀ + BitVec.ofNat 64 (1920 - 64 * (s₀.gpr .a1).toNat)) PA s) :
    GE o callU (σ.gpr .a5) (cbase σ) (srcOf o σ) (σ.gpr .a3) (σ.gpr .a4).toNat (σ.gpr .a1).toNat
      σ.sp (cbase σ + BitVec.ofNat 64 (1920 - 64 * (σ.gpr .a1).toNat)) PA s := by
  obtain e : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5], s₀.gpr r = σ.gpr r := fun r h' => hr r (pub_mem o r h')
  obtain eS : srcOf o s₀ = srcOf o σ := by
    cases o with
    | false => exact e .a3 (by simp)
    | true => exact hr .a6 (by simp [pubRegs])
  simp only [cbase] at h ⊢
  rwa [e .a5 (by simp), e .a3 (by simp), e .a4 (by simp), e .a1 (by simp), hsp, eS] at h

/-- The groups with the round keys in the scratch buffer. -/
theorem gNonK_ct {o : Bool}
    (hAT : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (atRegs o)) (.block (alignTest o)) h).isSome = true)
    (hA : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (callRegs o)) (ctrCall o) h).isSome = true)
    (hU : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a3, .a4, .a5]) (ctrCall false) h).isSome = true)
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (X b S D : Addr) (n R : Nat) (SP : Addr) :
    CTI (GE o (ctrCall false) X b S D n R SP (b + BitVec.ofNat 64 (1920 - 64 * R)) (fun _ => True))
      (ctrGroups (ctrCall o) (ctrCall false) o) := by
  let A0 := b + BitVec.ofNat 64 (1920 - 64 * R)
  refine ctrGroups_ct (callA := ctrCall o) (X := X) (b := b) (S := S) (D := D) (n := n) (R := R)
    (SP := SP) (A0 := A0) (PA := fun _ => True) hAT ?_ hSt hIn hLd hOut ?_
  · refine CTI.taintEq (callRegs o) (fun r => if r = .a0 then A0 else if r = .a2 then S else
      if r = .a3 then D else if r = .a4 then BitVec.ofNat 64 n else b) SP
      (fun s' ⟨s, v, ⟨_, _, _, hd, hsp, ha0, _, _, hi⟩, u⟩ => ⟨u.sp.trans hsp, fun r hr => ?_⟩) hA
    cases o with
    | false =>
      simp only [callRegs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [u.other _ (by decide)]; exact ha0
      · rw [u.other _ (by decide)]; have := hi.a3; simpa using this
      · rw [u.other _ (by decide)]; have := hi.a4; simpa using this
      · rw [u.other _ (by decide)]; exact hd.base
    | true =>
      simp only [callRegs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [u.other _ (by decide)]; exact ha0
      · rw [u.other _ (by decide)]; have := hi.sr; simpa [srcReg] using this
      · rw [u.other _ (by decide)]; have := hi.a3; simpa using this
      · rw [u.other _ (by decide)]; have := hi.a4; simpa using this
      · rw [u.other _ (by decide)]; exact hd.base
  · intro g
    refine CTI.taintEq [.a0, .a3, .a4, .a5] (fun r => if r = .a0 then A0 else if r = .a3 then bufA b else
      if r = .a4 then BitVec.ofNat 64 (min 4 (n - 4 * g)) else b) SP
      (fun s ⟨s₂, _, _, _, hsp, ha0, _, hp⟩ => ⟨hp.sp.trans hsp, fun r hr => ?_⟩) hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hp.a0]; exact ha0
    · exact hp.a3
    · exact hp.a4
    · exact hp.base

/-- The precondition of `ctr32With` with the public values of `σ`. -/
def I₀ (o : Bool) (σ s : State) : Prop :=
  CPre o s (srcOf o s) ∧ (∀ r ∈ pubRegs o, s.gpr r = σ.gpr r) ∧ s.sp = σ.sp

theorem ctr32With_ct {o : Bool}
    (hPre : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (pubRegs o)) (ctrPre o) h).isSome = true)
    (hEpi : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5])
      (.block (Impl.Aes.RISCV64.restoreRegs ++ Impl.Aes.RISCV64.srcRestore)) h).isSome = true)
    (hAT : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (atRegs o)) (.block (alignTest o)) h).isSome = true)
    (hA : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (callRegs o)) (ctrCall o) h).isSome = true)
    (hU : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a3, .a4, .a5]) (ctrCall false) h).isSome = true)
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (σ : State) : CTI (I₀ o σ) (Impl.Aes.RISCV64.ctr32With o) := by
  let b := cbase σ
  let R := (σ.gpr .a1).toNat
  let A0 := b + BitVec.ofNat 64 (1920 - 64 * R)
  let n := (σ.gpr .a4).toNat
  unfold Impl.Aes.RISCV64.ctr32With
  refine CTI.split3 (J := fun s => ∃ s₀, I₀ o σ s₀ ∧ CMid o s₀ (srcOf o s₀) s)
    (CTI.taintEq (pubRegs o) σ.gpr σ.sp (fun s ⟨_, hr, hsp⟩ => ⟨hsp, hr⟩) hPre)
    (fun s i => WP.mono (prefixWith i.1) fun s' hm => ⟨s, i, hm⟩) ?_
  refine CTI.seq (J := fun s => ∃ s₀, I₀ o σ s₀ ∧ s.gpr sb = cbase s₀ ∧ s.sp = s₀.sp) ?_
    (fun s ⟨s₀, i₀, hm⟩ => WP.mono (itePart_ok i₀.1 hm) fun s' gd => ⟨s₀, i₀, gd.base, gd.sp.trans hm.sp⟩) ?_
  · refine CTI.ite (decide (n = 0)) (fun s ⟨s₀, ⟨_, hr, _⟩, hm⟩ => VG.RISCV64.Steps.eval_zero_ofNat _ _
      (BitVec.isLt _)
      (by rw [hm.a4, hr .a4 (pub_mem o _ (by simp))]; simp [n])) (fun _ => CTI.skip) (fun h0 => ?_)
    have hn0 : n ≠ 0 := by simpa using h0
    exact (gNonK_ct hAT hA hU hSt hIn hLd hOut (σ.gpr .a5) b (srcOf o σ) (σ.gpr .a3) n R σ.sp).mono
      fun s ⟨s₀, ⟨hp, hr, hsp⟩, hm⟩ => ge_pub hr hsp (cmid_ge hp hm (by rw [hr .a4 (pub_mem o _ (by simp))]; exact hn0))
  · refine CTI.taintEq [.a5] (fun _ => b) σ.sp (fun s ⟨s₀, ⟨_, hr, hsp⟩, hb, hsp'⟩ => ⟨hsp'.trans hsp, fun r h => ?_⟩) hEpi
    simp only [List.mem_singleton] at h; subst h
    exact hb.trans (by simp only [cbase, b]; rw [hr .a5 (pub_mem o _ (by simp))])


theorem ctr32_ct : ConstantTime isa Proof.Aes.ctr32RISCV64.pre Proof.Aes.ctr32RISCV64.pub
    Impl.Aes.RISCV64.ctr32 :=
  ct_of fun σ₁ σ₂ h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, esp⟩ => ⟨I₀ false σ₁, ⟨cpre_of h₁, fun _ _ => rfl, rfl⟩,
    ⟨cpre_of h₂, fun r hr => by
      simp only [pubRegs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm], esp.symm⟩,
    ctr32With_ct (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum [])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum]) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum])
      (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) σ₁⟩

theorem ctr32To_ct : ConstantTime isa Proof.Aes.ctr32ToRISCV64.pre Proof.Aes.ctr32ToRISCV64.pub
    Impl.Aes.RISCV64.ctr32To :=
  ct_of fun σ₁ σ₂ h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, e6, esp⟩ => ⟨I₀ true σ₁, ⟨cpreTo_of h₁, fun _ _ => rfl, rfl⟩,
    ⟨cpreTo_of h₂, fun r hr => by
      simp only [pubRegs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm], esp.symm⟩,
    ctr32With_ct (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum [])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum]) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum])
      (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) σ₁⟩

/-! ### `vg_aes_ctr32_bs` and `vg_aes_ctr32_bs_to` -/

/-- The registers the call with the round keys bitsliced on aligned data reads. -/
def callRegsK (o : Bool) : List Reg := if o then [.a0, .a1, .a2, .a3, .a4, .a5] else [.a0, .a1, .a3, .a4, .a5]

/-- The groups with the round keys bitsliced. -/
theorem gK_ct {o : Bool}
    (hAT : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (atRegs o)) (.block (alignTest o)) h).isSome = true)
    (hA : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (callRegsK o)) (ctrCallK o) h).isSome = true)
    (hU : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a1, .a3, .a4, .a5]) (ctrCallK false) h).isSome =
      true)
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (X b S D : Addr) (n R : Nat) (SP A0 : Addr) :
    CTI (GE o (ctrCallK false) X b S D n R SP A0 (fun A1 => A1 = BitVec.ofNat 64 R))
      (ctrGroups (ctrCallK o) (ctrCallK false) o) := by
  refine ctrGroups_ct (callA := ctrCallK o) (X := X) (b := b) (S := S) (D := D) (n := n) (R := R)
    (SP := SP) (A0 := A0) (PA := fun A1 => A1 = BitVec.ofNat 64 R) hAT ?_ hSt hIn hLd hOut ?_
  · refine CTI.taintEq (callRegsK o) (fun r => if r = .a0 then A0 else if r = .a1 then BitVec.ofNat 64 R else
      if r = .a2 then S else if r = .a3 then D else if r = .a4 then BitVec.ofNat 64 n else b) SP
      (fun s' ⟨s, v, ⟨_, _, _, hd, hsp, ha0, ha1, _, hi⟩, u⟩ => ⟨u.sp.trans hsp, fun r hr => ?_⟩) hA
    cases o with
    | false =>
      simp only [callRegsK, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [u.other _ (by decide)]; exact ha0
      · rw [u.other _ (by decide)]; exact ha1
      · rw [u.other _ (by decide)]; have := hi.a3; simpa using this
      · rw [u.other _ (by decide)]; have := hi.a4; simpa using this
      · rw [u.other _ (by decide)]; exact hd.base
    | true =>
      simp only [callRegsK, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [u.other _ (by decide)]; exact ha0
      · rw [u.other _ (by decide)]; exact ha1
      · rw [u.other _ (by decide)]; have := hi.sr; simpa [srcReg] using this
      · rw [u.other _ (by decide)]; have := hi.a3; simpa using this
      · rw [u.other _ (by decide)]; have := hi.a4; simpa using this
      · rw [u.other _ (by decide)]; exact hd.base
  · intro g
    refine CTI.taintEq [.a0, .a1, .a3, .a4, .a5] (fun r => if r = .a0 then A0 else if r = .a1 then BitVec.ofNat 64 R
      else if r = .a3 then bufA b else if r = .a4 then BitVec.ofNat 64 (min 4 (n - 4 * g)) else b) SP
      (fun s ⟨s₂, _, A1, _, hsp, ha0, hpa, hp⟩ => ⟨hp.sp.trans hsp, fun r hr => ?_⟩) hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hp.a0]; exact ha0
    · rw [hp.a1]; exact hpa
    · exact hp.a3
    · exact hp.a4
    · exact hp.base

/-- The groups from eight blocks, from the state after the round keys of `encrypt4`. -/
theorem amid_ge {o : Bool} {s₀ s₄ s : State} {S : Addr} {w : List Byte} (hp : BPre o s₀ S w)
    (hm : BMid o s₀ S w s₄) (am : AMid o s₀ S w s₄ s) (hn0 : (s₀.gpr .a4).toNat ≠ 0) :
    GE o (ctrCall false) (s₀.gpr .a5) (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat s₀.sp
      (cbase s₀ + BitVec.ofNat 64 (1920 - 64 * (s₀.gpr .a1).toNat)) (fun _ => True) s := by
  have hg := am.setup
  exact ⟨s₀.mem, w, cicb s₀, hg.dsetup hp.inPlace, am.sp.trans hm.sp, am.a0, trivial, callU_ok hg am.a0 _,
    ⟨by omega_using [hn0], by rw [am.a3]; simp, by rw [am.sr]; simp, by rw [am.a4]; simp, hg.base, rfl,
      rfl, rfl, rfl, rfl, Frame.refl _ _, am.num, am.data⟩⟩

/-- The groups with the round keys bitsliced, from the state after `bsSrc`. -/
theorem bgeK {o : Bool} {s₀ s₄ s₆ : State} {S : Addr} {w : List Byte} (hp : BPre o s₀ S w)
    (hm : BMid o s₀ S w s₄) (ld₆ : o = true → s₆.gpr .a2 = s₄.gpr .a6)
    (ok₆ : ∀ r, r ≠ .a2 → s₆.gpr r = s₄.gpr r) (mem₆ : s₆.mem = s₄.mem) (rd₆ : s₆.rd = s₄.rd)
    (wr₆ : s₆.wr = s₄.wr) (sp₆ : s₆.sp = s₄.sp) (hn0 : (s₀.gpr .a4).toNat ≠ 0) :
    GE o (ctrCallK false) (s₀.gpr .a5) (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat s₀.sp
      (s₀.gpr .a0) (fun A1 => A1 = BitVec.ofNat 64 (s₀.gpr .a1).toNat) s₆ := by
  obtain n16 : 16 * (s₀.gpr .a4).toNat < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hc => hp.dCD (s₀.gpr .a2) (by simp [Region.Contains]) ?_
    simp only [Region.Contains]
    have := (s₀.gpr .a2 - s₀.gpr .a3).isLt
    omega_arith
  obtain kc : KeysIn ⟨s₀.gpr .a0, 960⟩ (s₀.gpr .a0) (s₀.gpr .a1).toNat := fun j hj k hk => by
    have hR := hp.rounds
    rw [VG.RISCV64.Straight.wordAddr, Offset.add_add]
    exact Offset.contains_base _ (by omega_arith) (by omega_arith)
  obtain k₆ : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ sb → r ≠ .a2 → s₆.gpr r = s₀.gpr r :=
    fun r h0 h1 h2 h3 h4 => by rw [ok₆ r h4, hm.keep r h0 h1 h2 h3]
  obtain hb₆ : s₆.gpr sb = cbase s₀ := by rw [ok₆ _ (by decide)]; exact hm.base
  obtain hsr : s₆.gpr (srcReg o) = S := by
    cases o with
    | false => exact (k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hp.inPlace rfl).symm
    | true =>
      show s₆.gpr .a2 = S
      rw [ld₆ rfl, hm.keep _ (by decide) (by decide) (by decide) (by decide)]
      exact hp.outOf rfl
  obtain hd : DSetup o s₆ (s₀.gpr .a5) (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat :=
    ⟨hm.scr.congr wr₆ (by rw [hb₆, hm.base]), hb₆, by rw [wr₆, hm.wr]; exact hp.wD,
      by rw [rd₆, wr₆, hm.rd, hm.wr]; exact hp.src, hp.alias, hp.inPlace, n16, hp.dDS, hp.sS⟩
  obtain hk : KKeys s₆ (s₀.gpr .a5) (s₀.gpr .a0) (s₀.gpr .a1).toNat w :=
    ⟨by rw [rd₆, hm.rd]; exact hp.keys, hp.kal, kc, by rw [mem₆]; exact hm.kat, hp.rounds, hp.dKS⟩
  obtain a0₆ : s₆.gpr .a0 = s₀.gpr .a0 := k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain a1₆ : s₆.gpr .a1 = BitVec.ofNat 64 (s₀.gpr .a1).toNat := by
    rw [k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
  obtain mk : MasksAt s₆.mem (cbase s₀) allKs := by rw [mem₆]; exact hm.masks
  obtain lo : ∀ i < 8, ∀ j < 8, (cloW s₆.mem (cbase s₀)).getLsbD (8 * i + j) = (cicb s₀).getLsbD (8 * (15 - i) + j) := by
    rw [mem₆]; exact hm.lo
  obtain hi : ∀ i < 4, ∀ j < 8, (chiLo s₆.mem (cbase s₀)).getLsbD (8 * i + j) = (cicb s₀).getLsbD (8 * (7 - i) + j) := by
    rw [mem₆]; exact hm.hi
  exact ⟨s₀.mem, w, cicb s₀, hd, sp₆.trans hm.sp, a0₆, a1₆,
    fun g s hu => callUK_ok hd hk hp.dKD mk lo hi a0₆ g s (by rw [← a1₆]; exact hu),
    ⟨by omega_using [hn0], by rw [k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp,
      by rw [hsr]; simp, by rw [k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp, hb₆, rfl,
      rfl, rfl, rfl, rfl, Frame.refl _ _, by rw [mem₆]; exact hm.num, by rw [mem₆]; exact hm.data⟩⟩

theorem ge_pubK {o : Bool} {callU : Prog isa} {s₀ σ s : State}
    (hr : ∀ r ∈ pubRegs o, s₀.gpr r = σ.gpr r) (hsp : s₀.sp = σ.sp)
    (h : GE o callU (s₀.gpr .a5) (cbase s₀) (srcOf o s₀) (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat
      s₀.sp (s₀.gpr .a0) (fun A1 => A1 = BitVec.ofNat 64 (s₀.gpr .a1).toNat) s) :
    GE o callU (σ.gpr .a5) (cbase σ) (srcOf o σ) (σ.gpr .a3) (σ.gpr .a4).toNat (σ.gpr .a1).toNat
      σ.sp (σ.gpr .a0) (fun A1 => A1 = BitVec.ofNat 64 (σ.gpr .a1).toNat) s := by
  obtain e : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5], s₀.gpr r = σ.gpr r := fun r h' => hr r (pub_mem o r h')
  obtain eS : srcOf o s₀ = srcOf o σ := by
    cases o with
    | false => exact e .a3 (by simp)
    | true => exact hr .a6 (by simp [pubRegs])
  simp only [cbase] at h ⊢
  rwa [e .a5 (by simp), e .a3 (by simp), e .a4 (by simp), e .a1 (by simp), e .a0 (by simp), hsp, eS] at h

/-- The precondition of `ctr32BsWith` with the public values of `σ`. -/
def I₀B (o : Bool) (σ s : State) : Prop :=
  (∃ w, BPre o s (srcOf o s) w) ∧ (∀ r ∈ pubRegs o, s.gpr r = σ.gpr r) ∧ s.sp = σ.sp

theorem ctr32BsWith_ct {o : Bool}
    (hPre : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (pubRegs o)) (.block bsPre) h).isSome = true)
    (hEpi : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5])
      (.block (Impl.Aes.RISCV64.restoreRegs ++ Impl.Aes.RISCV64.srcRestore)) h).isSome = true)
    (hAP : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a1, .a5]) (bsAPre o) h).isSome = true)
    (hSrc : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs []) (.block (Impl.Aes.RISCV64.bsSrc o)) h).isSome =
      true)
    (hAT : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (atRegs o)) (.block (alignTest o)) h).isSome = true)
    (hA : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (callRegs o)) (ctrCall o) h).isSome = true)
    (hU : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a3, .a4, .a5]) (ctrCall false) h).isSome = true)
    (hAK : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (callRegsK o)) (ctrCallK o) h).isSome = true)
    (hUK : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a0, .a1, .a3, .a4, .a5]) (ctrCallK false) h).isSome =
      true)
    (hSt : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block [stS uA1 .a1]) h).isSome = true)
    (hIn : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs (uInRegs o)) (uIn o) h).isSome = true)
    (hLd : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a5]) (.block (uLoad o)) h).isSome = true)
    (hOut : ∃ h, (VG.Taint.check VG.RISCV64.taint (Taint.ofRegs [.a3, .a4, .a5]) (uOut o) h).isSome = true)
    (σ : State) : CTI (I₀B o σ) (Impl.Aes.RISCV64.ctr32BsWith o) := by
  let b := cbase σ
  let R := (σ.gpr .a1).toNat
  let n := (σ.gpr .a4).toNat
  show CTI _ (.seq (.block bsPre) (bsRest o))
  refine CTI.seq (J := fun s => ∃ s₀ w, I₀B o σ s₀ ∧ BPre o s₀ (srcOf o s₀) w ∧ BMid o s₀ (srcOf o s₀) w s)
    (CTI.taintEq (pubRegs o) σ.gpr σ.sp (fun s ⟨_, hr, hsp⟩ => ⟨hsp, hr⟩) hPre)
    (fun s i => by
      obtain ⟨w, hp⟩ := i.1
      exact WP.mono (prefixBs hp) fun s' hm => ⟨s, w, i, hp, hm⟩) ?_
  unfold bsRest
  refine CTI.seq (J := fun s => ∃ s₀, I₀B o σ s₀ ∧ s.gpr sb = cbase s₀ ∧ s.sp = s₀.sp) ?_
    (fun s ⟨s₀, w, i, hp, hm⟩ => WP.mono (WP.ite (decide (8 ≤ (s₀.gpr .a4).toNat)) hm.ev
      (fun h8 => branchA hp hm (by simpa using h8)) (fun _ => branchB hp hm))
      fun s' q => ⟨s₀, i, q.1, q.2.2.2.1.trans hm.sp⟩) ?_
  · refine CTI.ite (decide (8 ≤ n)) (fun s ⟨s₀, w, ⟨_, hr, _⟩, hp, hm⟩ => by
      rw [hm.ev, hr .a4 (pub_mem o _ (by simp))]) (fun h8 => ?_) (fun _ => ?_)
    · have hn8 : 8 ≤ n := by simpa using h8
      unfold bsA
      refine CTI.split3 (J := fun s => ∃ s₀ w s₄, I₀B o σ s₀ ∧ BPre o s₀ (srcOf o s₀) w ∧
          BMid o s₀ (srcOf o s₀) w s₄ ∧ AMid o s₀ (srcOf o s₀) w s₄ s)
        (CTI.taintEq [.a0, .a1, .a5] (fun r => if r = .a5 then b else σ.gpr r) σ.sp
          (fun s ⟨s₀, w, ⟨_, hr, hsp⟩, hp, hm⟩ => ⟨hm.sp.trans hsp, fun r h => ?_⟩) hAP)
        (fun s ⟨s₀, w, i, hp, hm⟩ => WP.mono (aPre_ok hp hm (by rw [i.2.1 .a4 (pub_mem o _ (by simp))]; exact hn8))
          fun s' am => ⟨s₀, w, s, i, hp, hm, am⟩) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · rw [hm.keep _ (by decide) (by decide) (by decide) (by decide)]; exact hr _ (pub_mem o _ (by simp))
        · rw [hm.keep _ (by decide) (by decide) (by decide) (by decide)]; exact hr _ (pub_mem o _ (by simp))
        · exact hm.base.trans (by simp only [cbase, b, ↓reduceIte]; rw [hr .a5 (pub_mem o _ (by simp))])
      · exact (gNonK_ct hAT hA hU hSt hIn hLd hOut (σ.gpr .a5) b (srcOf o σ) (σ.gpr .a3) n R σ.sp).mono
          fun s ⟨s₀, w, s₄, ⟨_, hr, hsp⟩, hp, hm, am⟩ => ge_pub hr hsp (amid_ge hp hm am (by
            rw [hr .a4 (pub_mem o _ (by simp))]; omega_using [hn8]))
    · unfold bsB
      refine CTI.seq (J := fun s => ∃ s₀ w s₄, I₀B o σ s₀ ∧ BPre o s₀ (srcOf o s₀) w ∧
          BMid o s₀ (srcOf o s₀) w s₄ ∧ (o = true → s.gpr .a2 = s₄.gpr .a6) ∧ (∀ r, r ≠ .a2 → s.gpr r = s₄.gpr r) ∧
          s.mem = s₄.mem ∧ s.rd = s₄.rd ∧ s.wr = s₄.wr ∧ s.sp = s₄.sp)
        (CTI.taintEq [] (fun _ => 0) σ.sp (fun s ⟨s₀, w, ⟨_, _, hsp⟩, hp, hm⟩ => ⟨hm.sp.trans hsp,
          fun r h => absurd h List.not_mem_nil⟩) hSrc)
        (fun s ⟨s₀, w, i, hp, hm⟩ => bsSrc_wp fun s' ld ok mem rd wr sp => ⟨s₀, w, s, i, hp, hm, ld, ok, mem, rd, wr, sp⟩)
        ?_
      refine CTI.ite (decide (n = 0)) (fun s ⟨s₀, w, s₄, ⟨_, hr, _⟩, hp, hm, _, ok, _⟩ =>
        VG.RISCV64.Steps.eval_zero_ofNat _ _ (BitVec.isLt _) (by
          rw [ok _ (by decide), hm.keep _ (by decide) (by decide) (by decide) (by decide),
            hr .a4 (pub_mem o _ (by simp))]; simp [n])) (fun _ => CTI.skip) (fun h0 => ?_)
      have hn0 : n ≠ 0 := by simpa using h0
      exact (gK_ct hAT hAK hUK hSt hIn hLd hOut (σ.gpr .a5) b (srcOf o σ) (σ.gpr .a3) n R σ.sp (σ.gpr .a0)).mono
        fun s ⟨s₀, w, s₄, ⟨_, hr, hsp⟩, hp, hm, ld, ok, mem, rd, wr, sp⟩ => ge_pubK hr hsp
          (bgeK hp hm ld ok mem rd wr sp (by rw [hr .a4 (pub_mem o _ (by simp))]; exact hn0))
  · refine CTI.taintEq [.a5] (fun _ => b) σ.sp (fun s ⟨s₀, ⟨_, hr, hsp⟩, hb, hsp'⟩ => ⟨hsp'.trans hsp, fun r h => ?_⟩) hEpi
    simp only [List.mem_singleton] at h; subst h
    exact hb.trans (by simp only [cbase, b]; rw [hr .a5 (pub_mem o _ (by simp))])

theorem ctr32Bs_ct : ConstantTime isa Proof.Aes.ctr32BsRISCV64.pre Proof.Aes.ctr32BsRISCV64.pub
    Impl.Aes.RISCV64.ctr32Bs :=
  ct_of fun σ₁ σ₂ h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, esp⟩ => ⟨I₀B false σ₁, ⟨bpre_of h₁, fun _ _ => rfl, rfl⟩,
    ⟨bpre_of h₂, fun r hr => by
      simp only [pubRegs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm], esp.symm⟩,
    ctr32BsWith_ct (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum [])
      (by taint_decide_sum []) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum]) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4RaSum])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4RaSum])
      (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) σ₁⟩

theorem ctr32BsTo_ct : ConstantTime isa Proof.Aes.ctr32BsToRISCV64.pre Proof.Aes.ctr32BsToRISCV64.pub
    Impl.Aes.RISCV64.ctr32BsTo :=
  ct_of fun σ₁ σ₂ h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, e6, esp⟩ => ⟨I₀B true σ₁, ⟨bpreTo_of h₁, fun _ _ => rfl, rfl⟩,
    ⟨bpreTo_of h₂, fun r hr => by
      simp only [pubRegs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm], esp.symm⟩,
    ctr32BsWith_ct (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum [])
      (by taint_decide_sum []) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum]) (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4RaSum])
      (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4RaSum])
      (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) (by taint_decide_sum []) σ₁⟩

theorem ctr32Bs_noFrames : Impl.Aes.RISCV64.ctr32Bs.noFrames = true := by lit_decide

theorem ctr32BsTo_noFrames : Impl.Aes.RISCV64.ctr32BsTo.noFrames = true := by lit_decide

theorem ctr32To_noFrames : Impl.Aes.RISCV64.ctr32To.noFrames = true := by lit_decide

end VG.Proof.Aes.RISCV64
