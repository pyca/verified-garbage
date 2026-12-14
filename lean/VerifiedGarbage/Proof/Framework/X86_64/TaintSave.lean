module

public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
import VerifiedGarbage.Proof.Framework.RegSetOrder

/-!
# Frames that save registers, in the constant-time analysis (x86-64)

The push of a frame that saves registers (`save rs`) stores them below the
stack pointer, which must be public, and puts a region of no bytes at the
head of the writable regions: the taint's regions move up by one, and its
public slots are forgotten (the stores are not known to miss them). The pop
(`restore rs`) loads the registers from the stack, so they are no longer
known to be public, and drops the head region.
-/

@[expose] public section

namespace VG.X86_64.Taint

/-- `s` without the registers `rs`. -/
def eraseAll (s : RegSet Reg) (rs : List Reg) : RegSet Reg := rs.foldl RegSet.erase s

theorem mem_eraseAll {s : RegSet Reg} {rs : List Reg} {r : Reg} : r ∈ eraseAll s rs ↔ r ∈ s ∧ r ∉ rs := by
  induction rs generalizing s with
  | nil => simp [eraseAll]
  | cons x xs ih =>
    show r ∈ eraseAll (s.erase x) xs ↔ _
    rw [ih, RegSet.mem_erase, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₂, h₁, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- The push of a frame that saves registers. -/
def saveStep (τ : T) : Option T :=
  bif pub τ .rsp then
    some { τ with
      lens := bif τ.lens.isEmpty then [] else 0 :: τ.lens
      bases := (kill τ .rsp).map fun p => (p.1, p.2.1 + 1, p.2.2)
      slots := []
      lo := .empty }
  else none

/-- The taint after the pop of a frame that saves `rs`. -/
def restoreT (τ : T) (rs : List Reg) : T :=
  { τ with
    regs := eraseAll τ.regs rs
    lens := τ.lens.tail
    bases := (kill τ .rsp).filterMap fun p =>
      bif Nat.beq p.2.1 0 || rs.contains p.1 then none else some (p.1, p.2.1 - 1, p.2.2)
    slots := []
    lo := .empty }

/-- The pop of a frame that saves `rs`. -/
def restoreStep (τ : T) (rs : List Reg) : Option T :=
  bif pub τ .rsp then some (restoreT τ rs) else none

def pushStep (τ : T) : Instr → Option T
  | .save _ => saveStep τ
  | _ => none

def popStep (τ : T) : Instr → Option T
  | .restore rs => restoreStep τ rs
  | _ => none

theorem pushRegs_shape' (s : State) (rs : List Reg) :
    pushRegs s rs = { s with gpr := (pushRegs s rs).gpr, mem := (pushRegs s rs).mem } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [pushRegs]; rw [ih]; rfl

theorem popRegs_shape' (s : State) (rs : List Reg) :
    popRegs s rs = { s with gpr := (popRegs s rs).gpr, mem := (popRegs s rs).mem } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [popRegs]; rw [ih]; rfl

theorem save_sound {τ τ' : T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hs : pushStep τ i = some τ') (e₁ : isa.push i s₁ = some s₁') (e₂ : isa.push i s₂ = some s₂') :
    isa.addrs i s₁ = isa.addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  obtain ⟨rs, rfl⟩ : ∃ rs, i = .save rs := by
    cases i <;> first | exact ⟨_, rfl⟩ | (simp only [pushStep, reduceCtorEq] at hs)
  simp only [pushStep, saveStep] at hs
  cases hp : pub τ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq] at hs
  cases hs
  have hsp := ha.reg hp
  simp only [isa, push] at e₁ e₂
  split at e₁ <;> [skip; cases e₁]
  split at e₂ <;> [skip; cases e₂]
  cases e₁; cases e₂
  obtain ⟨-, w₁, sp₁, g₁⟩ := pushRegs_eq s₁ rs
  obtain ⟨-, w₂, sp₂, g₂⟩ := pushRegs_eq s₂ rs
  have sh₁ := pushRegs_shape' s₁ rs
  have sh₂ := pushRegs_shape' s₂ rs
  -- What `τ` says of each state, for the state after the push.
  have wf : ∀ {s : State}, Wf τ s → Wf
      { τ with
        lens := bif τ.lens.isEmpty then [] else 0 :: τ.lens
        bases := (kill τ .rsp).map fun p => (p.1, p.2.1 + 1, p.2.2)
        slots := []
        lo := .empty }
      { pushRegs s rs with wr := ⟨s.gpr .rsp, 0⟩ :: s.wr } := by
    intro s hw
    obtain ⟨-, w, -, g⟩ := pushRegs_eq s rs
    refine ⟨fun hl => ?_, fun p hp => ?_⟩
    · cases e : τ.lens.isEmpty
      · simp only [e, Bool.cond_false] at hl ⊢
        have hl' : τ.lens ≠ [] := fun h => by rw [h] at e; cases e
        obtain ⟨h₁, h₂, h₃⟩ := hw.1 hl'
        refine ⟨.cons (Nat.zero_le _) h₁, List.pairwise_cons.mpr ⟨fun r _ x hx => ?_, h₂⟩, ?_⟩
        · simp only [Region.Contains] at hx; omega_using [hx]
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · show 0 ≤ 2 ^ 64; omega_using []
          · exact h₃ r hr
      · simp only [e, Bool.cond_true] at hl; exact absurd rfl hl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp only [kill, List.mem_filter, bne_iff_ne, ne_eq] at hq
      show (pushRegs s rs).gpr q.1 = (((⟨s.gpr .rsp, 0⟩ : Region) :: s.wr).getD (q.2.1 + 1) ⟨0, 0⟩).base + _
      rw [g q.1 hq.2, List.getD_cons_succ]
      exact hw.2 q hq.1
  refine ⟨by show List.map _ _ = List.map _ _; rw [hsp], ⟨⟨fun r hr => ?_, fun hf => ?_⟩, fun hl => ?_,
    wf ha.wf₁, wf ha.wf₂, (fun _ h => by cases h), (fun _ h => by cases h), noLo, ?_, ?_⟩⟩
  · by_cases h : r = .rsp
    · subst h; show (pushRegs s₁ rs).gpr .rsp = (pushRegs s₂ rs).gpr .rsp; rw [sp₁, sp₂, hsp]
    · show (pushRegs s₁ rs).gpr r = (pushRegs s₂ rs).gpr r; rw [g₁ r h, g₂ r h]; exact ha.rf.1 r hr
  · show (pushRegs s₁ rs).cf = (pushRegs s₂ rs).cf ∧ (pushRegs s₁ rs).zf = (pushRegs s₂ rs).zf ∧
      (pushRegs s₁ rs).sf = (pushRegs s₂ rs).sf ∧ (pushRegs s₁ rs).of = (pushRegs s₂ rs).of
    rw [sh₁, sh₂]; exact ha.rf.2 hf
  · show (⟨s₁.gpr .rsp, 0⟩ : Region) :: s₁.wr = ⟨s₂.gpr .rsp, 0⟩ :: s₂.wr
    cases e : τ.lens.isEmpty
    · rw [hsp, ha.wr fun h => by rw [h] at e; cases e]
    · simp only [e, Bool.cond_true] at hl; exact absurd rfl hl
  · intro r hr; show (pushRegs s₁ rs).xmm r = (pushRegs s₂ rs).xmm r; rw [sh₁, sh₂]; exact ha.xr r hr
  · intro k hk; show (pushRegs s₁ rs).kreg k = (pushRegs s₂ rs).kreg k; rw [sh₁, sh₂]; exact ha.kr k hk

theorem forall₂_tail {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁.tail l₂.tail
  | _, _, .nil => .nil
  | _, _, .cons _ h => h

theorem getD_tail {α : Type} (l : List α) (n : Nat) (d : α) (h : n ≠ 0) : l.tail.getD (n - 1) d = l.getD n d := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => cases l <;> simp

/-- The pop of a frame that saves `rs`, from states of the same stack pointer. -/
theorem restoreT_agree {τ : T} {rs : List Reg} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : Agree τ b₁ b₂)
    (hsp : b₁.gpr .rsp = b₂.gpr .rsp) (e₁ : isa.pop (.restore rs) a₁ b₁ = some c₁)
    (e₂ : isa.pop (.restore rs) a₂ b₂ = some c₂) : Agree (restoreT τ rs) c₁ c₂ := by
  simp only [isa, pop] at e₁ e₂
  split at e₁ <;> [skip; cases e₁]
  split at e₂ <;> [skip; cases e₂]
  cases e₁; cases e₂
  have hrev : ∀ r, r ∉ rs → r ∉ rs.reverse := fun r h hm => h (List.mem_reverse.mp hm)
  obtain ⟨-, -, sp₁, g₁⟩ := popRegs_eq b₁ rs.reverse
  obtain ⟨-, -, sp₂, g₂⟩ := popRegs_eq b₂ rs.reverse
  have sh₁ := popRegs_shape' b₁ rs.reverse
  have sh₂ := popRegs_shape' b₂ rs.reverse
  have wf : ∀ {s : State}, Wf τ s → Wf (restoreT τ rs)
      { popRegs s rs.reverse with
        wr := s.wr.tail, mem := lose s.mem (s.gpr .rsp) (8 * rs.length) s.unknowns,
        unknowns := fun m => s.unknowns (m + 2 * rs.length) } := by
    intro s hw
    obtain ⟨-, -, -, g⟩ := popRegs_eq s rs.reverse
    refine ⟨fun hl => ?_, fun p hp => ?_⟩
    · have hl' : τ.lens ≠ [] := fun h => hl (by simp only [restoreT, h, List.tail_nil])
      obtain ⟨h₁, h₂, h₃⟩ := hw.1 hl'
      refine ⟨?_, h₂.sublist (List.tail_sublist _),
        fun r hr => h₃ r (List.mem_of_mem_tail hr)⟩
      exact forall₂_tail h₁
    · obtain ⟨q, hq, e⟩ := List.mem_filterMap.mp hp
      cases h0 : (Nat.beq q.2.1 0 || rs.contains q.1)
      · simp only [h0, Bool.cond_false, Option.some.injEq] at e
        subst e
        obtain ⟨h0a, h0b⟩ := Bool.or_eq_false_iff.mp h0
        have hi : q.2.1 ≠ 0 := fun e => by rw [e] at h0a; cases h0a
        have hm' : q.1 ∉ rs := fun h => by rw [List.contains_iff_mem.mpr h] at h0b; cases h0b
        simp only [kill, List.mem_filter, bne_iff_ne, ne_eq] at hq
        show (popRegs s rs.reverse).gpr q.1 = (s.wr.tail.getD (q.2.1 - 1) ⟨0, 0⟩).base + _
        rw [g q.1 hq.2 (hrev _ hm')]
        rw [getD_tail _ _ _ hi]
        exact hw.2 q hq.1
      · simp only [h0, Bool.cond_true, reduceCtorEq] at e
  refine ⟨⟨fun r hr => ?_, fun hf => ?_⟩, fun hl => ?_,
    wf ha.wf₁, wf ha.wf₂, (fun _ h => by cases h), (fun _ h => by cases h), noLo, ?_, ?_⟩
  · obtain ⟨hr, hn⟩ := mem_eraseAll.mp hr
    by_cases h : r = .rsp
    · subst h; show (popRegs b₁ rs.reverse).gpr .rsp = (popRegs b₂ rs.reverse).gpr .rsp; rw [sp₁, sp₂, hsp]
    · show (popRegs b₁ rs.reverse).gpr r = (popRegs b₂ rs.reverse).gpr r
      rw [g₁ r h (hrev r hn), g₂ r h (hrev r hn)]; exact ha.rf.1 r hr
  · show (popRegs b₁ rs.reverse).cf = (popRegs b₂ rs.reverse).cf ∧
      (popRegs b₁ rs.reverse).zf = (popRegs b₂ rs.reverse).zf ∧
      (popRegs b₁ rs.reverse).sf = (popRegs b₂ rs.reverse).sf ∧ (popRegs b₁ rs.reverse).of = (popRegs b₂ rs.reverse).of
    rw [sh₁, sh₂]; exact ha.rf.2 hf
  · show b₁.wr.tail = b₂.wr.tail
    rw [ha.wr fun h => hl (by simp only [restoreT, h, List.tail_nil])]
  · intro r hr; show (popRegs b₁ rs.reverse).xmm r = (popRegs b₂ rs.reverse).xmm r; rw [sh₁, sh₂]; exact ha.xr r hr
  · intro k hk; show (popRegs b₁ rs.reverse).kreg k = (popRegs b₂ rs.reverse).kreg k; rw [sh₁, sh₂]; exact ha.kr k hk

theorem restore_sound {τ τ' : T} {j : Instr} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : Agree τ b₁ b₂)
    (hs : popStep τ j = some τ') (e₁ : isa.pop j a₁ b₁ = some c₁) (e₂ : isa.pop j a₂ b₂ = some c₂) :
    isa.addrs j b₁ = isa.addrs j b₂ ∧ Agree τ' c₁ c₂ := by
  obtain ⟨rs, rfl⟩ : ∃ rs, j = .restore rs := by
    cases j <;> first | exact ⟨_, rfl⟩ | (simp only [popStep, reduceCtorEq] at hs)
  simp only [popStep, restoreStep] at hs
  cases hp : pub τ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq] at hs
  cases hs
  have hsp := ha.reg hp
  exact ⟨by show List.map _ _ = List.map _ _; rw [hsp], restoreT_agree ha hsp e₁ e₂⟩

/-! ## Monotonicity -/

theorem testBit_eraseAll (s : RegSet Reg) (rs : List Reg) (j : Nat) :
    (eraseAll s rs).bits.testBit j = true ↔ s.bits.testBit j = true ∧ ∀ x ∈ rs, RegIdx.idx x ≠ j := by
  induction rs generalizing s with
  | nil => simp [eraseAll]
  | cons x xs ih =>
    show (eraseAll (s.erase x) xs).bits.testBit j = true ↔ _
    rw [ih, RegSet.erase_bits, Nat.testBit_xor, Nat.testBit_and, RegSet.testBit_bit]
    by_cases h : RegIdx.idx x = j
    · simp [h]
    · simp only [h, decide_false, Bool.and_false, Bool.bne_false, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨a, b⟩ => ⟨a, h, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩

theorem eraseAll_mono {a b : RegSet Reg} (h : a.subset b = true) (rs : List Reg) :
    (eraseAll a rs).subset (eraseAll b rs) = true := by
  refine RegSet.subset_iff.mpr fun j hj => ?_
  rw [testBit_eraseAll] at hj ⊢
  exact ⟨RegSet.subset_iff.mp h j hj.1, hj.2⟩

variable {τ σ τ' : T}

theorem saveStep_mono (h : Le τ σ) (hs : saveStep τ = some τ') : ∃ σ', saveStep σ = some σ' ∧ Le τ' σ' := by
  unfold saveStep at hs ⊢
  cases hp : pub τ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq] at hs
  cases hs
  rw [h.toLeW.pubM hp, Bool.cond_true]
  obtain ⟨hb, hfn⟩ := h.killM .rsp
  refine ⟨_, rfl, ⟨⟨h.regs, h.flags, ?_, fun p hp => ?_, (fun _ hx => by cases hx), empty_subset', h.xregs,
    h.kregs⟩, fun p hp q hq e => ?_⟩⟩
  · rcases h.lens with e | ⟨e, -⟩
    · exact .inl (by simp only [e])
    · exact .inr ⟨by simp only [e, List.isEmpty_nil, Bool.cond_true], rfl⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨p', hb p' hp', rfl⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    rw [hfn p' hp' q' hq' e]

theorem restoreStep_mono (h : Le τ σ) (rs : List Reg) (hs : restoreStep τ rs = some τ') :
    ∃ σ', restoreStep σ rs = some σ' ∧ Le τ' σ' := by
  unfold restoreStep at hs ⊢
  cases hp : pub τ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq] at hs
  cases hs
  rw [h.toLeW.pubM hp, Bool.cond_true]
  obtain ⟨hb, hfn⟩ := h.killM .rsp
  refine ⟨_, rfl, ⟨⟨eraseAll_mono h.regs rs, h.flags, ?_, fun p hp => ?_, (fun _ hx => by cases hx),
    empty_subset', h.xregs, h.kregs⟩, fun p hp q hq e => ?_⟩⟩
  · rcases h.lens with e | ⟨e, -⟩
    · exact .inl (by simp only [restoreT, e])
    · exact .inr ⟨by simp only [restoreT, e, List.tail_nil], rfl⟩
  · obtain ⟨p', hp', e'⟩ := List.mem_filterMap.mp hp
    exact List.mem_filterMap.mpr ⟨p', hb p' hp', e'⟩
  · obtain ⟨p', hp', e₁⟩ := List.mem_filterMap.mp hp
    obtain ⟨q', hq', e₂⟩ := List.mem_filterMap.mp hq
    have k₁ : p.1 = p'.1 := by
      revert e₁; cases (Nat.beq p'.2.1 0 || rs.contains p'.1) <;> intro e₁ <;> cases e₁; rfl
    have k₂ : q.1 = q'.1 := by
      revert e₂; cases (Nat.beq q'.2.1 0 || rs.contains q'.1) <;> intro e₂ <;> cases e₂; rfl
    have := hfn p' hp' q' hq' (k₁.symm.trans (e.trans k₂))
    subst this
    exact Option.some.inj (e₁.symm.trans e₂)

theorem pushStep_mono (h : Le τ σ) (i : Instr) (hs : pushStep τ i = some τ') :
    ∃ σ', pushStep σ i = some σ' ∧ Le τ' σ' := by
  cases i <;> first | exact saveStep_mono h hs | (simp only [pushStep, reduceCtorEq] at hs)

theorem popStep_mono (h : Le τ σ) (i : Instr) (hs : popStep τ i = some τ') :
    ∃ σ', popStep σ i = some σ' ∧ Le τ' σ' := by
  cases i <;> first | exact restoreStep_mono h _ hs | (simp only [popStep, reduceCtorEq] at hs)

theorem pushStep_regs {i : Instr} (hs : pushStep σ i = some τ') : τ'.regs = σ.regs := by
  cases i <;> simp only [pushStep, reduceCtorEq] at hs
  unfold saveStep at hs
  cases hp : pub σ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at hs
  rw [← hs]

theorem popStep_regs {i : Instr} (hs : popStep σ i = some τ') :
    ∃ rs, i = .restore rs ∧ τ'.regs = eraseAll σ.regs rs := by
  cases i <;> simp only [popStep, reduceCtorEq] at hs
  rename_i rs
  unfold restoreStep at hs
  cases hp : pub σ .rsp <;> simp only [hp, Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at hs
  exact ⟨rs, rfl, by rw [← hs]; rfl⟩

theorem pushStep_keeps {F Φ : T} (i : Instr) (hk : keepsI F i = true) (hΦF : Le Φ F) (hΦ : Le Φ σ)
    (hs : pushStep σ i = some τ') : Le Φ τ' := by
  simp only [keepsI, Bool.and_eq_true] at hk
  obtain ⟨σ'', hs', hle⟩ := pushStep_mono hΦ.right i hs
  rw [hs] at hs'; cases hs'
  exact le_of_frame hk.1 hΦF (by rw [pushStep_regs hs]; exact hΦ.regs) hle.fn

theorem popStep_keeps {F Φ : T} (i : Instr) (hk : keepsI F i = true) (hΦF : Le Φ F) (hΦ : Le Φ σ)
    (hs : popStep σ i = some τ') : Le Φ τ' := by
  simp only [keepsI, Bool.and_eq_true, KList.all_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hk
  obtain ⟨σ'', hs', hle⟩ := popStep_mono hΦ.right i hs
  rw [hs] at hs'; cases hs'
  obtain ⟨rs, rfl, hr⟩ := popStep_regs hs
  refine le_of_frame hk.1 hΦF (RegSet.subset_iff.mpr fun j hj => ?_) hle.fn
  rw [hr, testBit_eraseAll]
  refine ⟨RegSet.subset_iff.mp hΦ.regs j hj, fun x hx e => ?_⟩
  have hF : F.regs.mem x = true := RegSet.mem_iff.mpr (e ▸ RegSet.subset_iff.mp hΦF.regs j hj)
  have := hk.2 x (mem_allRegs x)
  rw [hF] at this
  have hc : clobbers (.restore rs) x = true := by
    simp only [clobbers, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]; exact .inr hx
  rw [hc] at this
  exact this.elim Bool.noConfusion Bool.noConfusion

end VG.X86_64.Taint
