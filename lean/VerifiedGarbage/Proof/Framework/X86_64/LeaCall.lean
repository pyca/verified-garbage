module

public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration

/-!
# Code with `lea r11` before it (x86-64)

A caller that calls a function `n` through a slot by `r11` (`mov r11, [rsp +
d]; call r11`, `Slotted.slotR` in `SlotCalls.lean`) reaches `n`'s code `c`
with `n`'s address in `r11`. A proof of the caller runs `leaCall n c`, `lea
r11, [rip + n]` then `c`, in its place, which reaches `c` in the same state
(`Impl/ForwardCall/X86_64Slots.lean`). This file shows that what is verified
of `c`, against a contract that does not read `r11`, is verified of `leaCall
n c` (`Verified.leaCall`): every `Sig.contract` under the System V convention
is such a contract (`Insens.sig`, `abiInsens`).

`Scr s u` says that `u` is `s` but for `r10`, `r11` and the flags, the scratch
registers that no calling convention keeps; `Insens K`, that the contract `K`
reads none of them.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.ForwardCall.X86_64 (leaCall)

/-! ## States equal but for `r10`, `r11` and the flags -/

/-- `u` is `s` but for `r10`, `r11` and the flags: scratch registers, which no
calling convention keeps. -/
def Scr (s u : State) : Prop :=
  ∃ v w cf of zf sf, u = ((s.setReg .r10 v).setReg .r11 w).setFlags cf of zf sf

namespace Scr

theorem refl (s : State) : Scr s s := by
  refine ⟨s.gpr .r10, s.gpr .r11, s.cf, s.of, s.zf, s.sf, ?_⟩
  cases s
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; rfl
    · simp [e, e']

theorem trans {s u w : State} (h₁ : Scr s u) (h₂ : Scr u w) : Scr s w := by
  obtain ⟨v, x, a, b, c, d, rfl⟩ := h₁
  obtain ⟨v', x', a', b', c', d', rfl⟩ := h₂
  refine ⟨v', x', a', b', c', d', ?_⟩
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; simp
    · simp [e, e']

theorem setReg11 (s : State) (v : BitVec 64) : Scr s (s.setReg .r11 v) := by
  refine ⟨s.gpr .r10, v, s.cf, s.of, s.zf, s.sf, ?_⟩
  cases s
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; rfl
    · simp [e, e']

variable {s u : State} (h : Scr s u)
include h

theorem gpr {r : Reg} (hr : r ≠ .r10) (hr' : r ≠ .r11) : u.gpr r = s.gpr r := by
  obtain ⟨v, x, a, b, c, d, rfl⟩ := h; simp [State.setFlags, State.setReg, hr, hr']
theorem mem : u.mem = s.mem := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem rd : u.rd = s.rd := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem wr : u.wr = s.wr := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem syms : u.syms = s.syms := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem mxcsr : u.mxcsr = s.mxcsr := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem rsp : u.gpr .rsp = s.gpr .rsp := h.gpr (by decide) (by decide)

/-- A return reads nothing it changes. -/
theorem ret (s₂ : State) : isa.ret u s₂ = isa.ret s s₂ := by
  show X86_64.ret u s₂ = X86_64.ret s s₂
  simp only [X86_64.ret, h.rsp, h.mem]

/-- The calling convention's obligations do not read what it changes. -/
theorem abiPreserved {s' : State} (ha : X86_64.abiPreserved u s') : X86_64.abiPreserved s s' := by
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [ha.1 r hr, h.gpr (by intro e; subst e; simp [calleeSaved] at hr)
      (by intro e; subst e; simp [calleeSaved] at hr)]
  · rw [← h.rsp, ← h.mem]; exact ha.2.1
  · rw [← h.mxcsr]; exact ha.2.2

end Scr

/-! ## Contracts that do not read them -/

/-- A contract that does not read `r10`, `r11` or the flags. -/
structure Insens (K : Contract isa) : Prop where
  pre : ∀ s u, Scr s u → K.pre s → K.pre u
  post : ∀ s u s', Scr s u → K.post u s' → K.post s s'
  pub : ∀ s₁ s₂ u₁ u₂, Scr s₁ u₁ → Scr s₂ u₂ → K.pub s₁ s₂ → K.pub u₁ u₂

/-- A calling convention that reads nothing `Scr` changes. -/
structure AbiInsens (A : Abi isa) : Prop where
  args : ∀ ws vals, A.args ws = some vals → ∀ s u, Scr s u → vals u = vals s
  argArea : ∀ ws s u, Scr s u → A.argArea ws u = A.argArea ws s
  reserved : ∀ n s u, Scr s u → A.reserved n u = A.reserved n s
  wf : ∀ ws n s u, Scr s u → A.wf ws n u = A.wf ws n s
  pub : ∀ s₁ s₂ u₁ u₂, Scr s₁ u₁ → Scr s₂ u₂ → A.pub u₁ u₂ = A.pub s₁ s₂
  mem : ∀ s u, Scr s u → A.mem u = A.mem s
  rd : ∀ s u, Scr s u → A.rd u = A.rd s
  wr : ∀ s u, Scr s u → A.wr u = A.wr s

/-- The System V convention reads neither `r10`, `r11` nor the flags. -/
theorem abiInsens : AbiInsens abi where
  args ws vals h s u hs := by
    have hr : ∀ r ∈ argRegs, u.gpr r = s.gpr r := fun r hr =>
      hs.gpr (by intro e; subst e; simp [argRegs] at hr) (by intro e; subst e; simp [argRegs] at hr)
    have hk : ∀ i, stackArg u i = stackArg s i := fun i => by
      simp only [stackArg, stackArgAddr, hs.mem, hs.rsp]
    simp only [abi] at h
    split at h <;> cases h
    · exact List.map_congr_left fun r h => hr r (List.mem_of_mem_take h)
    · show List.map u.gpr argRegs ++ _ = _
      rw [List.map_congr_left fun r h => hr r h, funext hk]
  argArea ws s u hs := by simp only [abi, stackArgAddr, hs.rsp]
  reserved n s u hs := by simp only [abi, hs.rsp]
  wf ws n s u hs := by simp only [abi, hs.rsp]
  pub s₁ s₂ u₁ u₂ h₁ h₂ := by simp only [abi, h₁.rsp, h₂.rsp, h₁.mxcsr, h₂.mxcsr]
  mem s u hs := hs.mem
  rd s u hs := hs.rd
  wr s u hs := hs.wr

/-- A contract of a signature, under a calling convention that reads neither
`r10`, `r11` nor the flags, reads none of them. -/
theorem Insens.sig {A : Abi isa} (hA : AbiInsens A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} :
    Insens (sig.contract A pre post wa stack leak) := by
  refine ⟨fun s u h hp => ?_, fun s u s' h hp => ?_, fun s₁ s₂ u₁ u₂ h₁ h₂ hp => ?_⟩ <;>
    simp only [Sig.contract] at hp ⊢ <;>
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) <;> simp only [e] at hp ⊢
  all_goals rename_i vals
  · rw [hA.args _ _ e s u h, hA.mem s u h, hA.wf _ _ s u h, hA.rd s u h, hA.wr s u h, hA.argArea _ s u h,
      hA.reserved _ s u h]
    exact hp
  · rw [← hA.args _ _ e s u h, ← hA.mem s u h]; exact hp
  · rw [hA.args _ _ e s₁ u₁ h₁, hA.args _ _ e s₂ u₂ h₂, hA.mem s₁ u₁ h₁, hA.mem s₂ u₂ h₂,
      hA.pub s₁ s₂ u₁ u₂ h₁ h₂]
    exact hp

/-! ## `leaCall` -/

/-- The state `lea r11, [rip + n]` leaves. -/
abbrev leaState (n : String) (s : State) : State := s.setReg .r11 (s.syms n)

theorem execBlock_lea11 (n : String) (s : State) :
    execBlock isa [.leaSym .r11 n] s = some (leaState n s, []) := rfl

/-- Every run of `leaCall n c` is one of `c` from `leaState n`, with the same leakage. -/
theorem exec_leaCall_iff {n : String} {c : Prog isa} {s s' : State} {t : List Leak} :
    Exec isa (leaCall n c) s t s' ↔ Exec isa c (leaState n s) t s' := by
  refine ⟨fun e => ?_, fun e => .seq (t₁ := []) (.block (execBlock_lea11 n s)) e⟩
  cases e with
  | seq a b =>
    rw [Exec.block_iff, execBlock_lea11, Option.some.injEq, Prod.mk.injEq] at a
    obtain ⟨rfl, rfl⟩ := a
    exact b

/-- Correctness of `leaCall n c`, from `c`'s, against a contract that reads
neither `r10`, `r11` nor the flags. -/
theorem correct_leaCall {n : String} {c : Prog isa} {K : Contract isa} (hK : Insens K)
    (h : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s') :
    ∀ s, K.pre s → ∃ t s', Exec isa (leaCall n c) s t s' ∧ abiPreserved s s' ∧ K.post s s' := by
  intro s hp
  have hs := Scr.setReg11 s (s.syms n)
  obtain ⟨t, s', e, ha, hq⟩ := h _ (hK.pre _ _ hs hp)
  exact ⟨_, _, exec_leaCall_iff.mpr e, hs.abiPreserved ha, hK.post _ _ _ hs hq⟩

/-- Constant time of `leaCall n c`, from `c`'s. -/
theorem ct_leaCall {n : String} {c : Prog isa} {K : Contract isa} (hK : Insens K)
    (h : ConstantTime isa K.pre K.pub c) : ConstantTime isa K.pre K.pub (leaCall n c) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂
  have hs₁ := Scr.setReg11 s₁ (s₁.syms n)
  have hs₂ := Scr.setReg11 s₂ (s₂.syms n)
  exact h _ _ _ _ _ _ (hK.pre _ _ hs₁ p₁) (hK.pre _ _ hs₂ p₂) (hK.pub _ _ _ _ hs₁ hs₂ hp)
    (exec_leaCall_iff.mp e₁) (exec_leaCall_iff.mp e₂)

/-- Two runs of `leaCall n c` from states of a contract that reads neither
`r10`, `r11` nor the flags are two runs of `c`: what holds of `c`'s holds of
them. -/
theorem relCT_leaCall {n : String} {c : Prog isa} {K : Contract isa} (hK : Insens K)
    {Q : State → State → Prop} (h : RelCT isa (fun s₁ s₂ => K.pre s₁ ∧ K.pre s₂ ∧ K.pub s₁ s₂) c Q) :
    RelCT isa (fun s₁ s₂ => K.pre s₁ ∧ K.pre s₂ ∧ K.pub s₁ s₂) (leaCall n c) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨p₁, p₂, hp⟩ e₁ e₂
  have hs₁ := Scr.setReg11 s₁ (s₁.syms n)
  have hs₂ := Scr.setReg11 s₂ (s₂.syms n)
  exact h _ _ _ _ _ _ ⟨hK.pre _ _ hs₁ p₁, hK.pre _ _ hs₂ p₂, hK.pub _ _ _ _ hs₁ hs₂ hp⟩
    (exec_leaCall_iff.mp e₁) (exec_leaCall_iff.mp e₂)

/-- Code verified against a contract that does not read `r10`, `r11` or the
flags is verified against it with `lea r11, [rip + n]` before it. -/
theorem _root_.VG.X86_64.Verified.leaCall {n : String} {c : Prog isa} {K : Contract isa}
    (h : Verified target c K) (hK : Insens K) : Verified target (leaCall n c) K :=
  ⟨correct_leaCall hK h.1, ct_leaCall hK h.2.1, h.2.2⟩

end VG.X86_64
