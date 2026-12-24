module

public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# AArch64: the addresses of statics never change

No instruction, call, return or frame changes `State.syms`, the addresses of
the statics the code names (`adrSym`), so neither does a run (`Exec.syms`):
`WP.mono_syms` lets a proof use that the state after some code names the
same addresses as before it.

Likewise for PSTATE.DIT, which only `msr DIT` writes (`Instr.writesDit`):
code without it keeps the mode (`Exec.dit`), so leaves the same mode in two
runs from the same (`DitDet`), what a caller needs of a callee to relate the
mode of its two runs after the call, now that the mode is public
(`abi.pub`).
-/

@[expose] public section

namespace VG.AArch64

theorem exec_syms {i : Instr} {s s' : State} (h : exec i s = some s') : s'.syms = s.syms := by
  cases i
  case ldrPost => obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h; rfl
  case ld1Post => obtain ⟨_, rfl⟩ := exec_ld1Post_eq h; rfl
  case ldpqPost => obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h; rfl
  case stpqPost => obtain ⟨_, rfl⟩ := exec_stpqPost_eq h; rfl
  case strPost => obtain ⟨_, rfl⟩ := exec_strPost_eq h; rfl
  case ldrdPost => obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h; rfl
  case ld1PostR => obtain ⟨_, rfl⟩ := exec_ld1PostR_eq h; rfl
  case ld1rPost => obtain ⟨_, rfl⟩ := exec_ld1rPost_eq h; rfl
  case ld1x4 => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h; rfl
  case ld1x4Post => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h; rfl
  case st1Post => obtain ⟨_, rfl⟩ := exec_st1Post_eq h; rfl
  case st1PostR => obtain ⟨_, rfl⟩ := exec_st1PostR_eq h; rfl
  case st1x4 => obtain ⟨_, rfl⟩ := exec_st1x4_eq h; rfl
  case st1x4Post => obtain ⟨_, rfl⟩ := exec_st1x4Post_eq h; rfl
  case ldp | ldpSp | ldpPost | ldpq =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  case stp | stpq | stpz =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁; split at h₂ <;> cases h₂; rfl
  all_goals simp only [reduceExec] at h <;> (repeat' split at h) <;>
    simp_all [State.write, State.addWithCarry, State.store, State.setV, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] <;> (try subst h) <;> (try rfl) <;>
    (obtain ⟨_, _, _, _, rfl⟩ := h; rfl)

theorem push_syms {i : Instr} {s s' : State} (h : push i s = some s') : s'.syms = s.syms := by
  cases i <;> simp only [push] at h <;> (repeat' split at h) <;> simp_all <;> (subst h; rfl)

theorem pop_syms {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') : s'.syms = s₂.syms := by
  cases j <;> simp only [pop] at h <;> (repeat' split at h) <;> simp_all <;> (subst h; rfl)

theorem execBlock_syms : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.syms = s.syms
  | [], _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, s, s', t, h => by
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨⟨s₂, t₂⟩, h₂, e₂⟩ := Option.map_eq_some_iff.mp h
      cases e₂
      exact (execBlock_syms h₂).trans (exec_syms e)

theorem Exec.syms {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.syms = s.syms := by
  induction h with
  | icall _ e₁ _ e₂ ih =>
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih
  | icallNext _ _ _ ih => exact ih
  | block e => exact execBlock_syms e
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | iteT _ _ ih | iteF _ _ ih => exact ih
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | call e₁ _ e₂ ih =>
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih
  | frame e₁ _ e₂ ih => exact (pop_syms e₂).trans (ih.trans (push_syms e₁))

/-- The state after `c` names the same addresses of statics as before it. -/
theorem WP.mono_syms {c : Prog isa} {s : State} {Q R : State → Prop} (h : WP isa c s Q)
    (k : ∀ s', Q s' → s'.syms = s.syms → R s') : WP isa c s R := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, k s' hq (Exec.syms he)⟩

/-- `Q` of the state after `c`, which may assume it names the same addresses
of statics as before. -/
theorem WP.of_syms {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.syms = s.syms → Q s') : WP isa c s Q :=
  WP.mono_syms h fun _ hq sy => hq sy

/-! ## PSTATE.DIT -/

/-- Whether `i` writes PSTATE.DIT, or uses the frame pointer
(`Instr.usesFp`), which no function's frames save yet: code without either
also meets `VerifiedScrubbed.fpSafe` (`fpSafe_of_noDit`). -/
def Instr.writesDit : Instr → Bool
  | .msrDitImm _ => true
  | i => i.usesFp

theorem Instr.usesFp_of_writesDit {i : Instr} (h : i.writesDit = false) : i.usesFp = false := by
  cases i <;> first | exact h | rfl

/-- No instruction of code that never writes PSTATE.DIT, nor uses the frame
pointer, does the latter. -/
theorem usesFp_of_noDit {c : Prog isa} (h : c.all (fun i => !i.writesDit) = true) :
    ∀ i ∈ instrs c, i.usesFp = false := fun i hi => by
  refine Instr.usesFp_of_writesDit ?_
  rw [← Bool.not_eq_true']
  induction c with
  | block is => exact List.all_eq_true.mp h i hi
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h
    rcases List.mem_append.mp hi with hi | hi
    · exact iha h.1 hi
    · exact ihb h.2 hi
  | loop b _ ih | call _ b ih => exact ih h hi
  | frame _ b _ ih =>
    simp only [Code.all, Bool.and_eq_true] at h
    simp only [instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hi) | rfl
    · exact h.1.1
    · exact ih h.1.2 hi
    · exact h.2
  | icall _ _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true] at h
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    · exact h.1.1
    · exact ihb h.1.2 hi
    · exact ihn h.2 hi

/-- Whether `i` writes PSTATE.DIT, and no more (`Instr.writesDit`). -/
def Instr.setsDit : Instr → Bool
  | .msrDitImm _ => true
  | _ => false

theorem Instr.setsDit_of_writesDit {i : Instr} (h : i.writesDit = false) : i.setsDit = false := by
  cases i <;> first | exact h | rfl

/-- Code that never writes PSTATE.DIT, nor uses the frame pointer, does not do the former. -/
theorem noSet_of_noDit {c : Prog isa} (h : c.all (fun i => !i.writesDit) = true) :
    c.all (fun i => !i.setsDit) = true := by
  have one {i : Instr} (h : (!i.writesDit) = true) : (!i.setsDit) = true := by
    rw [Bool.not_eq_true'] at h ⊢; exact Instr.setsDit_of_writesDit h
  induction c with
  | block is => exact List.all_eq_true.mpr fun i hi => one (List.all_eq_true.mp h i hi)
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop b _ ih | call _ b ih => exact ih h
  | frame _ b _ ih =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨one h.1.1, ih h.1.2⟩, one h.2⟩
  | icall _ _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨one h.1.1, ihb h.1.2⟩, ihn h.2⟩

theorem exec_dit {i : Instr} {s s' : State} (hi : i.setsDit = false) (h : exec i s = some s') :
    s'.dit = s.dit := by
  cases i
  case msrDitImm => cases hi
  case ldrPost => obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h; rfl
  case ld1Post => obtain ⟨_, rfl⟩ := exec_ld1Post_eq h; rfl
  case ldpqPost => obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h; rfl
  case stpqPost => obtain ⟨_, rfl⟩ := exec_stpqPost_eq h; rfl
  case strPost => obtain ⟨_, rfl⟩ := exec_strPost_eq h; rfl
  case ldrdPost => obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h; rfl
  case ld1PostR => obtain ⟨_, rfl⟩ := exec_ld1PostR_eq h; rfl
  case ld1rPost => obtain ⟨_, rfl⟩ := exec_ld1rPost_eq h; rfl
  case ld1x4 => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h; rfl
  case ld1x4Post => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h; rfl
  case st1Post => obtain ⟨_, rfl⟩ := exec_st1Post_eq h; rfl
  case st1PostR => obtain ⟨_, rfl⟩ := exec_st1PostR_eq h; rfl
  case st1x4 => obtain ⟨_, rfl⟩ := exec_st1x4_eq h; rfl
  case st1x4Post => obtain ⟨_, rfl⟩ := exec_st1x4Post_eq h; rfl
  case ldp | ldpSp | ldpPost | ldpq =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  case stp | stpq | stpz =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁; split at h₂ <;> cases h₂; rfl
  all_goals simp only [reduceExec] at h <;> (repeat' split at h) <;>
    simp_all [State.write, State.addWithCarry, State.store, State.setV, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] <;> (try subst h) <;> (try rfl) <;>
    (obtain ⟨_, _, _, _, rfl⟩ := h; rfl)

theorem push_dit {i : Instr} {s s' : State} (h : push i s = some s') : s'.dit = s.dit := by
  cases i <;> simp only [push] at h <;> (repeat' split at h) <;> simp_all <;> (subst h; rfl)

theorem pop_dit {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') : s'.dit = s₂.dit := by
  cases j <;> simp only [pop] at h <;> (repeat' split at h) <;> simp_all <;> (subst h; rfl)

theorem execBlock_dit : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    (∀ i ∈ is, i.setsDit = false) → execBlock isa is s = some (s', t) → s'.dit = s.dit
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, s, s', t, hw, h => by
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨⟨s₂, t₂⟩, h₂, e₂⟩ := Option.map_eq_some_iff.mp h
      cases e₂
      exact (execBlock_dit (fun j hj => hw j (List.mem_cons_of_mem _ hj)) h₂).trans
        (exec_dit (hw i (List.mem_cons_self ..)) e)

/-- Code without `msr DIT` keeps PSTATE.DIT. -/
theorem Exec.dit_of_noSet {c : Prog isa} (hc : c.all (fun i => !i.setsDit) = true) {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : s'.dit = s.dit := by
  induction h with
  | icall _ e₁ _ e₂ ih =>
    simp only [Code.all, Bool.and_eq_true] at hc
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih hc.1.2
  | icallNext _ _ _ ih => exact ih (by simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact hc.2)
  | block e =>
    simp only [Code.all, List.all_eq_true, Bool.not_eq_true'] at hc
    exact execBlock_dit hc e
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.all, Bool.and_eq_true] at hc; exact (ih₂ hc.2).trans (ih₁ hc.1)
  | iteT _ _ ih => simp only [Code.all, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => simp only [Code.all, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => exact (ih₂ hc).trans (ih₁ hc)
  | call e₁ _ e₂ ih =>
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih hc
  | frame e₁ _ e₂ ih =>
    simp only [Code.all, Bool.and_eq_true] at hc
    exact (pop_dit e₂).trans ((ih hc.1.2).trans (push_dit e₁))

/-- Code that never writes PSTATE.DIT keeps it. -/
theorem Exec.dit {c : Prog isa} (hc : c.all (fun i => !i.writesDit) = true) {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : s'.dit = s.dit :=
  Exec.dit_of_noSet (noSet_of_noDit hc) h

/-- `Q`, from `Q` given the entry's PSTATE.DIT, for code that never writes it. -/
theorem WP.of_dit {c : Prog isa} (hc : c.all (fun i => !i.writesDit) = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun t => t.dit = s.dit → Q t) : WP isa c s Q :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q (Exec.dit hc e)⟩

/-- `WP.of_dit` of code that may use the frame pointer. -/
theorem WP.of_noSet {c : Prog isa} (hc : c.all (fun i => !i.setsDit) = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun t => t.dit = s.dit → Q t) : WP isa c s Q :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q (Exec.dit_of_noSet hc e)⟩

/-- `WP`, and the mode kept, for code that never writes it. -/
theorem WP.dit {c : Prog isa} (hc : c.all (fun i => !i.writesDit) = true) {s : State} {Q : State → Prop}
    (h : WP isa c s Q) : WP isa c s fun t => Q t ∧ t.dit = s.dit :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q, Exec.dit hc e⟩

/-- Two runs of `c` along the same trace from the same PSTATE.DIT leave the
same PSTATE.DIT. -/
def DitDet (c : Prog isa) : Prop :=
  ∀ s₁ s₂ t s₁' s₂', Exec isa c s₁ t s₁' → Exec isa c s₂ t s₂' → s₁.dit = s₂.dit → s₁'.dit = s₂'.dit

/-- Code that never writes PSTATE.DIT (the kernel checks `hc` by evaluating the code). -/
theorem DitDet.of_noWrite {c : Prog isa} (hc : c.all (fun i => !i.writesDit) = true) : DitDet c :=
  fun _ _ _ _ _ e₁ e₂ hd => by rw [Exec.dit hc e₁, Exec.dit hc e₂, hd]

/-! ## Code that saves frame records

`c.all p` for code whose functions called may save frame records, as
`Impl.Frame.AArch64.framed` does: its push, the instruction that sets the frame
pointer and its pop, and no other use of the frame pointer, are apart from
what `p` says of the instructions. -/

/-- `p` of every instruction of `c`, but those of its frame records. Only the
kernel evaluates it (`Code.allInstrs`). -/
noncomputable def recAll (p : Instr → Bool) : Prog isa → Bool
  | .block is => Code.allInstrs p (.block is : Prog isa)
  | .seq a b => recAll p a && recAll p b
  | .ite _ t e => recAll p t && recAll p e
  | .loop b _ => recAll p b
  | .call _ b => recAll p b
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16) => recAll p c
  | .frame i b j => p i && recAll p b && p j
  | .icall i _ b n => p i && recAll p b && recAll p n

/-- `recAll`, as a predicate to do induction on. -/
inductive RecAll (p : Instr → Bool) : Prog isa → Prop
  | block {is} : (∀ i ∈ is, p i = true) → RecAll p (.block is)
  | seq {a b} : RecAll p a → RecAll p b → RecAll p (.seq a b)
  | ite {c a b} : RecAll p a → RecAll p b → RecAll p (.ite c a b)
  | loop {b c} : RecAll p b → RecAll p (.loop b c)
  | call {n b} : RecAll p b → RecAll p (.call n b)
  | record {c} : RecAll p c →
      RecAll p (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16))
  | frame {i b j} : p i = true → RecAll p b → p j = true → RecAll p (.frame i b j)
  | icall {i n b x} : p i = true → RecAll p b → RecAll p x → RecAll p (.icall i n b x)

theorem RecAll.of_recAll {p : Instr → Bool} {c : Prog isa} (h : recAll p c = true) : RecAll p c := by
  fun_induction recAll p c with
  | case1 is =>
    rw [Code.allInstrs_eq] at h
    exact .block (List.all_eq_true.mp h)
  | case2 a b iha ihb => rw [Bool.and_eq_true] at h; exact .seq (iha h.1) (ihb h.2)
  | case3 _ a b iha ihb => rw [Bool.and_eq_true] at h; exact .ite (iha h.1) (ihb h.2)
  | case4 _ _ ih => exact .loop (ih h)
  | case5 _ _ ih => exact .call (ih h)
  | case6 _ ih => exact .record (ih h)
  | case7 _ _ _ _ ih => rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact .frame h.1.1 (ih h.1.2) h.2
  | case8 _ _ _ _ iha ihb => rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact .icall h.1.1 (iha h.1.2) (ihb h.2)

/-- Code all of whose instructions `p` holds of, those of frame records included. -/
theorem recAll_of_all {p : Instr → Bool} {c : Prog isa} (h : c.all p = true) : recAll p c = true := by
  fun_induction recAll p c with
  | case1 is => rw [Code.allInstrs_eq]; exact h
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | case4 _ _ ih | case5 _ _ ih => exact ih h
  | case6 _ ih => simp only [Code.all, Bool.and_eq_true] at h; exact ih h.1.2.2
  | case7 _ _ _ _ ih => simp only [Code.all, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, ih h.1.2⟩, h.2⟩
  | case8 _ _ _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, iha h.1.2⟩, ihb h.2⟩

theorem recAll_frame {p : Instr → Bool} {i j : Instr} {b : Prog isa} (hi : p i = true) (hb : recAll p b = true)
    (hj : p j = true) : recAll p (.frame i b j) = true := by
  unfold recAll
  split <;> rename_i e <;> cases e
  · exact (Bool.and_eq_true_iff.mp hb).2
  · rw [hi, hb, hj]; rfl

/-- An instruction of a frame record (`recAll`). -/
def IsRecord (i : Instr) : Prop := i = .pushPair .x29 .x30 16 ∨ i = .addSp .x29 0 ∨ i = .popPair .x29 .x30 16

/-- An instruction of code that `recAll p` holds of is one `p` holds of, or a frame record's. -/
theorem RecAll.instrs {p : Instr → Bool} {c : Prog isa} (h : RecAll p c) :
    ∀ i ∈ VG.instrs c, p i = true ∨ IsRecord i := by
  induction h with
  | block h => exact fun i hi => .inl (h i hi)
  | seq _ _ iha ihb | ite _ _ iha ihb => exact fun i hi => (List.mem_append.mp hi).elim (iha i) (ihb i)
  | loop _ ih | call _ ih => exact ih
  | record _ ih =>
    intro i hi
    simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | hi) | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact ih i hi
    · exact .inr (.inr (.inr rfl))
  | frame hi₁ _ hj ih =>
    intro i hi
    simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hi) | rfl
    · exact .inl hi₁
    · exact ih i hi
    · exact .inl hj
  | icall hi₁ _ _ iha ihb =>
    intro i hi
    simp only [VG.instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    · exact .inl hi₁
    · exact iha i hi
    · exact ihb i hi

theorem recAll_mono {p q : Instr → Bool} (h : ∀ i, p i = true → q i = true) {c : Prog isa} (hc : recAll p c = true) :
    recAll q c = true := by
  fun_induction recAll p c with
  | case1 is =>
    rw [Code.allInstrs_eq, List.all_eq_true] at hc
    rw [recAll, Code.allInstrs_eq, List.all_eq_true]
    exact fun i hi => h i (hc i hi)
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    rw [Bool.and_eq_true] at hc; rw [recAll, Bool.and_eq_true]; exact ⟨iha hc.1, ihb hc.2⟩
  | case4 _ _ ih | case5 _ _ ih | case6 _ ih => rw [recAll]; exact ih hc
  | case7 _ _ _ hn ih =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [recAll, Bool.and_eq_true, Bool.and_eq_true]
    · exact ⟨⟨h _ hc.1.1, ih hc.1.2⟩, h _ hc.2⟩
    · exact hn
  | case8 _ _ _ _ iha ihb =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [recAll, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h _ hc.1.1, iha hc.1.2⟩, ihb hc.2⟩

/-- Code whose instructions, but those of frame records, never write
PSTATE.DIT never writes it. -/
theorem noSet_of_recAll {c : Prog isa} (h : recAll (fun i => !i.writesDit) c = true) :
    c.all (fun i => !i.setsDit) = true := by
  refine Code.all_of_allInstrs ?_
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  rcases (RecAll.of_recAll h).instrs i hi with h | rfl | rfl | rfl
  · rw [Bool.not_eq_true'] at h ⊢; exact Instr.setsDit_of_writesDit h
  all_goals rfl

end VG.AArch64
