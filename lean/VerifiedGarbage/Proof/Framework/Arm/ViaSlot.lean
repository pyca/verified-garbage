module

public import VerifiedGarbage.Proof.Framework.Arm.ViaReg
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd

-- separate module: the importers of `ViaReg` do not need it, and other generic callers on ARM can use it.

/-!
# Calls of a function made calls by its address in a stack slot, on ARMv7

`Code.viaSlotAt n off c r` is `c` with each call of the function `n` made a
call by the address in the stack slot at `sp + off`
(`ldr r, [sp, #off]; blx r`, one candidate, through `r12` or `lr`): the code
of a function that
is the same for every implementation of `n` it calls, whose caller stores
`n`'s address in that slot. Code without frames never moves `sp`, and writes
memory only within the regions it may write, so where the slot holds `n`'s
address and is none of them (`SlotAt`), it still does at each call, and each
run of `c` is one of `c` made so (`Exec.toSlot`), from the same state to the
same state: the load writes only `r`, which the call changes anyway
(`r ∈ linkRegs`: a call writes `lr` with its return address, and `r12`, after
`blx r` has read the address in `r`).

A contract `k` of `c` is lifted to `Contract.slot n off k`, whose states may
also read the slot, as their last readable region (`k` holds of the state
without it, `narrow`), for runs that agree on `n`'s address: code verified
against `k` is verified made so against it (`Exec.viaSlotAt_ok`,
`ConstantTime.viaSlotAt`), since a run of it leaks what the run of `c` does,
with the slot's address and `n`'s at each call (`Exec.ofSlot₂`), which two
runs from the same `sp` agree on, at the same places in two runs whose runs
of `c` leak the same (`Exec.prefixSingle`).

Code made so has indirect calls, of one candidate each (`Code.singleICalls`),
which a further `Code.viaSlotAt` keeps, and runs of such code still tell
where they end, so the lifts compose: code made to call each function of a
list by its own slot (`Code.viaSlotsAt`) is verified against the contract
lifted for each (`Contract.slots`, `Exec.viaSlotsAt_ok`,
`ConstantTime.viaSlotsAt`).
-/

@[expose] public section

namespace VG.Proof.Arm

open VG VG.Arm VG.Impl.Arm

/-- The address of the stack slot at `sp + off`. -/
def slotAddr (off : Nat) (s : State) : Addr := State.addr (s.sp + BitVec.ofNat 32 off)

/-- The stack slot at `sp + off`. -/
def slotReg (off : Nat) (s : State) : Region := ⟨slotAddr off s, 4⟩

/-- The stack slot at `sp + off` holds `n`'s address, and none of the regions
the code may write overlaps it. -/
def SlotAt (n : String) (off : Nat) (s : State) : Prop :=
  s.load32 (slotAddr off s) = some (s.syms n) ∧ ∀ r ∈ s.wr, (slotReg off s).Disjoint r

/-! ## The slot along a run -/

/-- The slot holds what it held in a state with the same regions, `sp`,
statics and memory where it may not write. -/
theorem SlotAt.congr {n : String} {off : Nat} {s s' : State} (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hsp : s'.sp = s.sp) (hy : s'.syms = s.syms) (hf : Frame s.wr s.mem s'.mem) (h : SlotAt n off s) :
    SlotAt n off s' := by
  unfold SlotAt slotReg slotAddr at h ⊢
  obtain ⟨hl, hd⟩ := h
  rw [hw, hsp, hy]
  refine ⟨?_, hd⟩
  unfold State.load32 at hl ⊢
  rw [hr, hw]
  split at hl
  · next hi =>
    rw [ite_eq_left hi, hf.readW (r := ⟨State.addr (s.sp + BitVec.ofNat 32 off), 4⟩)
      (Region.contains_self _ _) hd (by decide)]
    exact hl
  · cases hl

theorem SlotAt.exec {n : String} {off : Nat} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (hn : c.noFrames = true) (h : SlotAt n off s) : SlotAt n off s' :=
  let ⟨hr, hw, hsp, hf⟩ := Exec.regions e hn
  h.congr hr hw hsp (Exec.syms e) hf

theorem SlotAt.call {n : String} {off : Nat} {s s' : State} (hc : isa.call s = some s')
    (h : SlotAt n off s) : SlotAt n off s' :=
  let ⟨hr, hw, hsp, hm, _⟩ := call_eq hc
  h.congr hr hw hsp (call_syms hc) (by rw [hm]; exact Frame.refl _ _)

/-- A call does not see what `r12` or `lr` held: it changes them. -/
theorem call_setReg_link {r : Reg} (hr : r ∈ linkRegs) (s : State) (x : BitVec 32) :
    isa.call (s.setReg r x) = isa.call s := by
  simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [isa, VG.Arm.call, State.setReg, Option.some.injEq]
  congr 2
  funext r'
  rcases hr with rfl | rfl <;> by_cases h₁ : r' = .r12 <;> by_cases h₂ : r' = .lr <;>
    simp only [h₁, h₂, ite_true, ite_false]

/-- A call does not see what `r12` held: it changes it. -/
theorem call_setReg_r12 (s : State) (x : BitVec 32) : isa.call (s.setReg .r12 x) = isa.call s :=
  call_setReg_link (List.mem_cons_self ..) s x

/-- `ldr r, [sp, #off]` from a state whose slot holds `n`'s address. -/
theorem execBlock_ldrSlot {n : String} {off : Nat} (ho : off < 4096) {s : State} {r : Reg} (h : SlotAt n off s) :
    execBlock isa [.ldrSp r off] s = some (s.setReg r (s.syms n), [Leak.addr (slotAddr off s)]) := by
  have hl : s.load32 (State.addr (s.sp + BitVec.ofNat 32 off)) = some (s.syms n) := h.1
  simp only [execBlock, isa, reduceExec, ho, ite_true, hl, Option.map_some, addrs, slotAddr,
    List.map_cons, List.map_nil, List.append_nil]

theorem regAt_ldrSlot {n : String} {s : State} (r : Reg := .r12) : RegAt n r (s.setReg r (s.syms n)) := by
  unfold RegAt; rw [RegUpd.gpr_setReg_self, RegUpd.syms_setReg]

/-- The run of `callSlot n off b` from a state whose slot holds `n`'s
address, from the run of the call of `n`. -/
theorem Exec.callBySlot {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs) {b : Prog isa}
    {s s₁ s₂ s' : State} {t : List Leak} (hd : SlotAt n off s) (hc : isa.call s = some s₁) (e : Exec isa b s₁ t s₂)
    (hr : isa.ret s₁ s₂ = some s') :
    Exec isa (callSlot n off b r) s ([Leak.addr (slotAddr off s)] ++ .addr ((s.syms n).setWidth 64) :: t) s' := by
  have e' := Exec.callByReg (regAt_ldrSlot (n := n) (s := s) r) (by rw [call_setReg_link hl]; exact hc) e hr
  rw [RegUpd.syms_setReg] at e'
  exact Exec.seq (Exec.block (execBlock_ldrSlot ho hd)) e'

/-- A run of `callSlot n off b` from a state whose slot holds `n`'s address:
the call of `n` from the state it starts in, the slot's address and `n`'s
leaked first. -/
theorem Exec.callSlot_inv {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs) {b : Prog isa}
    {s s' : State} {t : List Leak} (hd : SlotAt n off s) (e : Exec isa (callSlot n off b r) s t s') :
    ∃ s₁ s₂ tb, isa.call s = some s₁ ∧ Exec isa b s₁ tb s₂ ∧ isa.ret s₁ s₂ = some s' ∧
      t = [Leak.addr (slotAddr off s)] ++ .addr ((s.syms n).setWidth 64) :: tb := by
  unfold callSlot at e
  cases e with
  | seq e₁ e₂ =>
    cases e₁ with
    | block h =>
      rw [execBlock_ldrSlot ho hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s₁, s₂, tb, hc, fb, hr, rfl⟩ := Exec.callReg_inv e₂
      rw [call_setReg_link hl] at hc
      exact ⟨s₁, s₂, tb, hc, fb, hr, by rw [RegUpd.syms_setReg]⟩

/-- **The run of `c` made to call `n` by the slot**, from a run of `c`. -/
theorem Exec.toSlot {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs) {c : Prog isa}
    {s s' : State} {t : List Leak} (e : Exec isa c s t s') (hn : c.noFrames = true) (hd : SlotAt n off s) :
    ∃ t', Exec isa (Code.viaSlotAt n off c r) s t' s' := by
  induction e with
  | block h => exact ⟨_, Exec.block h⟩
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    obtain ⟨_, e₁'⟩ := ih₁ hn.1 hd
    obtain ⟨_, e₂'⟩ := ih₂ hn.2 (SlotAt.exec e₁ hn.1 hd)
    exact ⟨_, Exec.seq e₁' e₂'⟩
  | iteT hc _ ih =>
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    obtain ⟨_, e'⟩ := ih hn.1 hd
    exact ⟨_, Exec.iteT hc e'⟩
  | iteF hc _ ih =>
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    obtain ⟨_, e'⟩ := ih hn.2 hd
    exact ⟨_, Exec.iteF hc e'⟩
  | loopExit _ hc ih =>
    obtain ⟨_, e'⟩ := ih hn hd
    exact ⟨_, Exec.loopExit e' hc⟩
  | loopNext e₁ hc _ ih₁ ih₂ =>
    obtain ⟨_, e₁'⟩ := ih₁ hn hd
    obtain ⟨_, e₂'⟩ := ih₂ hn (SlotAt.exec e₁ hn hd)
    exact ⟨_, Exec.loopNext e₁' hc e₂'⟩
  | @call m b _ _ _ _ _ hc _ hr ih =>
    simp only [Code.noFrames] at hn
    obtain ⟨_, e'⟩ := ih hn (SlotAt.call hc hd)
    by_cases hm : m = n
    · subst hm
      exact ⟨_, by simp only [Code.viaSlotAt, ↓reduceIte]; exact Exec.callBySlot ho hl hd hc e' hr⟩
    · exact ⟨_, by simp only [Code.viaSlotAt, hm, ↓reduceIte]; exact Exec.call hc e' hr⟩
  | frame => simp only [Code.noFrames, Bool.false_eq_true] at hn
  | icall h₁ h₂ e h₃ _ => exact ⟨_, Exec.icall h₁ h₂ e h₃⟩
  | icallNext h₁ h₂ e _ => exact ⟨_, Exec.icallNext h₁ h₂ e⟩

/-! ## Where a run's leaks end, with calls of one candidate -/

/-- Whether each indirect call of code has one candidate, as code made to call
by a slot or a register has (`Code.icalls i [(n, b)]`), and none in the
candidates' bodies has more. -/
def Code.singleICalls : Prog isa → Bool
  | .block _ => true
  | .seq a b => singleICalls a && singleICalls b
  | .ite _ a b => singleICalls a && singleICalls b
  | .loop b _ => singleICalls b
  | .call _ b => singleICalls b
  | .frame _ b _ => singleICalls b
  | .icall _ _ b nx => singleICalls b && (match nx with | .block [] => true | _ => false)

theorem Code.singleICalls_of_icallFree : ∀ {c : Prog isa}, Code.icallFree c = true → Code.singleICalls c = true
  | .block _, _ => rfl
  | .seq _ _, h | .ite _ _ _, h => by
    simp only [Code.icallFree, Bool.and_eq_true] at h
    simp only [Code.singleICalls, Code.singleICalls_of_icallFree h.1, Code.singleICalls_of_icallFree h.2,
      Bool.and_self]
  | .loop _ _, h | .call _ _, h | .frame _ _ _, h => by
    simp only [Code.icallFree] at h
    simp only [Code.singleICalls, Code.singleICalls_of_icallFree h]
  | .icall .., h => by simp only [Code.icallFree, Bool.false_eq_true] at h

/-- **What a run of code whose indirect calls have one candidate each leaks
tells where it ends**, as `Exec.prefix`: each call leaks where it calls, and
then what the run of its one candidate does. -/
theorem Exec.prefixSingle {c : Prog isa} (hc : Code.singleICalls c = true) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ : List Leak} (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') {u₁ u₂ : List Leak}
    (h : t₁ ++ u₁ = t₂ ++ u₂) : t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ u₁ u₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact (List.append_inj h (execBlock_length h₁ h₂)).1
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      rw [List.append_assoc, List.append_assoc] at h
      have ha := ih₁ hc.1 f₁ h
      rw [ha] at h
      rw [ha, ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
  | iteF _ _ ih =>
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.2 f h]
  | loopExit _ _ ih =>
    simp only [Code.singleICalls] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.singleton_append] at h
      rw [ih hc f h]
    | loopNext f _ _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
  | loopNext _ _ _ ih₁ ih₂ =>
    have hc' := hc
    simp only [Code.singleICalls] at hc
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
      exact absurd h.1 (by decide)
    | loopNext f _ f' =>
      simp only [List.append_assoc, List.cons_append] at h
      have hb := ih₁ hc f h
      rw [hb] at h
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      rw [hb, ih₂ hc' f' h]
  | call _ _ _ ih =>
    simp only [Code.singleICalls] at hc
    cases e₂ with
    | call _ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      exact ih hc f h
  | frame _ _ _ ih =>
    simp only [Code.singleICalls] at hc
    cases e₂ with
    | frame _ f _ =>
      simp only [List.append_assoc] at h
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      have hT := ih hc f hA.2
      rw [hT] at hA
      have hB := List.append_inj (List.append_cancel_left hA.2)
        (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [hA.1, hT, hB.1]
  | icall _ _ _ _ ih =>
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    cases e₂ with
    | icall _ _ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at h ⊢
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [List.cons.injEq] at hA
      rw [hA.1, hA.2.1, ih hc.1 f hA.2.2]
    | icallNext => simp only [Bool.false_eq_true, and_false] at hc
  | icallNext => simp only [Code.singleICalls, Bool.and_false, Bool.false_eq_true] at hc

/-! ## Runs of the code made so are runs of the code -/

/-- **A run of `c` made to call `n` by the slot is a run of `c`**, from and
to the same states. -/
theorem Exec.ofSlot₁ {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs) :
    ∀ (c : Prog isa), Code.singleICalls c = true →
    c.noFrames = true → ∀ {s s' : State} {t' : List Leak},
    Exec isa (Code.viaSlotAt n off c r) s t' s' → SlotAt n off s → ∃ t, Exec isa c s t s'
  | .block is, _, _, _, _, _, e, _ => ⟨_, e⟩
  | .seq a b, hc, hn, _, _, _, e, hd => by
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    cases e with
    | seq e₁ e₂ =>
      obtain ⟨_, o₁⟩ := Exec.ofSlot₁ ho hl a hc.1 hn.1 e₁ hd
      obtain ⟨_, o₂⟩ := Exec.ofSlot₁ ho hl b hc.2 hn.2 e₂ (SlotAt.exec o₁ hn.1 hd)
      exact ⟨_, Exec.seq o₁ o₂⟩
  | .ite cd a b, hc, hn, _, _, _, e, hd => by
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    cases e with
    | iteT h e =>
      obtain ⟨_, o⟩ := Exec.ofSlot₁ ho hl a hc.1 hn.1 e hd
      exact ⟨_, Exec.iteT h o⟩
    | iteF h e =>
      obtain ⟨_, o⟩ := Exec.ofSlot₁ ho hl b hc.2 hn.2 e hd
      exact ⟨_, Exec.iteF h o⟩
  | .loop b cd, hc, hn, s, s', t', e, hd => by
    simp only [Code.singleICalls] at hc
    simp only [Code.noFrames] at hn
    change Exec isa (.loop (Code.viaSlotAt n off b r) cd) s t' s' at e
    have ihb := fun {s s' : State} {t' : List Leak} (e : Exec isa (Code.viaSlotAt n off b r) s t' s')
      (hd : SlotAt n off s) => Exec.ofSlot₁ ho hl b hc hn e hd
    generalize hL : (Code.loop (Code.viaSlotAt n off b r) cd : Prog isa) = L at e
    induction e with
    | loopExit f h =>
      cases hL
      obtain ⟨_, o⟩ := ihb f hd
      exact ⟨_, Exec.loopExit o h⟩
    | loopNext f h _ _ ihr =>
      cases hL
      obtain ⟨_, o⟩ := ihb f hd
      obtain ⟨_, r⟩ := ihr (SlotAt.exec o hn hd) rfl
      exact ⟨_, Exec.loopNext o h r⟩
    | _ => cases hL
  | .call m b, hc, hn, s, s', t', e, hd => by
    simp only [Code.singleICalls] at hc
    simp only [Code.noFrames] at hn
    by_cases hm : m = n
    · subst hm
      have e' : Exec isa (callSlot m off (Code.viaSlotAt m off b r) r) s t' s' := by
        rw [Code.viaSlotAt, ite_eq_left rfl] at e; exact e
      obtain ⟨s₁, _, _, hcall, fb, hr, -⟩ := Exec.callSlot_inv ho hl hd e'
      obtain ⟨_, o⟩ := Exec.ofSlot₁ ho hl b hc hn fb (SlotAt.call hcall hd)
      exact ⟨_, Exec.call hcall o hr⟩
    · have e' : Exec isa (.call m (Code.viaSlotAt n off b r)) s t' s' := by
        rw [Code.viaSlotAt, ite_eq_right hm] at e; exact e
      cases e' with
      | call hcall fb hr =>
        obtain ⟨_, o⟩ := Exec.ofSlot₁ ho hl b hc hn fb (SlotAt.call hcall hd)
        exact ⟨_, Exec.call hcall o hr⟩
  | .frame .., _, hn, _, _, _, _, _ => by simp only [Code.noFrames, Bool.false_eq_true] at hn
  | .icall .., _, _, _, _, _, e, _ => ⟨_, e⟩

/-! ## Two runs leak the same if the runs of the code do -/

/-- The run of the code that a run of it made to call `n` by the slot is:
from the same state, to the same state. -/
theorem Exec.ofSlot_det {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs)
    {c : Prog isa} (hc : Code.singleICalls c = true) (hn : c.noFrames = true) {s s' s'' : State} {t' t : List Leak}
    (e : Exec isa (Code.viaSlotAt n off c r) s t' s') (o : Exec isa c s t s'') (hd : SlotAt n off s) :
    s'' = s' := by
  obtain ⟨_, x⟩ := Exec.ofSlot₁ ho hl c hc hn e hd
  exact (Exec.det o x).2

/-- What two runs agree on along the code: `sp` and `n`'s address, and the
slot holding it. -/
def SlotPair (n : String) (off : Nat) (s₁ s₂ : State) : Prop :=
  SlotAt n off s₁ ∧ SlotAt n off s₂ ∧ s₁.sp = s₂.sp ∧ s₁.syms n = s₂.syms n

theorem SlotPair.exec {n : String} {off : Nat} {c : Prog isa} (hn : c.noFrames = true)
    {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak} (h : SlotPair n off s₁ s₂)
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') : SlotPair n off s₁' s₂' :=
  ⟨SlotAt.exec e₁ hn h.1, SlotAt.exec e₂ hn h.2.1, by rw [Exec.sp e₁, Exec.sp e₂]; exact h.2.2.1,
    by rw [Exec.syms e₁, Exec.syms e₂]; exact h.2.2.2⟩

theorem SlotPair.call {n : String} {off : Nat} {s₁ s₂ s₁' s₂' : State} (h : SlotPair n off s₁ s₂)
    (h₁ : isa.call s₁ = some s₁') (h₂ : isa.call s₂ = some s₂') : SlotPair n off s₁' s₂' :=
  ⟨h.1.call h₁, h.2.1.call h₂, by rw [(call_eq h₁).2.2.1, (call_eq h₂).2.2.1]; exact h.2.2.1,
    by rw [call_syms h₁, call_syms h₂]; exact h.2.2.2⟩

/-- **Two runs of `c` made to call `n` by the slot, from states that agree on
`sp` and on `n`'s address, held by the slot, leak the same if the runs of `c`
do**: each leaks what that run of `c` does, with the slot's address and `n`'s
at the same places. -/
theorem Exec.ofSlot₂ {n : String} {off : Nat} (ho : off < 4096) {r : Reg} (hl : r ∈ linkRegs) :
    ∀ (c : Prog isa), Code.singleICalls c = true →
    c.noFrames = true → ∀ {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak},
    Exec isa (Code.viaSlotAt n off c r) s₁ t₁' s₁' → Exec isa (Code.viaSlotAt n off c r) s₂ t₂' s₂' →
    SlotPair n off s₁ s₂ → Exec isa c s₁ t₁ s₁' → Exec isa c s₂ t₂ s₂' → t₁ = t₂ → t₁' = t₂'
  | .block is, _, _, _, _, _, _, _, _, _, _, e₁, e₂, _, o₁, o₂, h => by
    rw [(Exec.det e₁ o₁).1, (Exec.det e₂ o₂).1]; exact h
  | .seq a b, hc, hn, _, _, _, _, _, _, _, _, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    cases o₁ with
    | seq p₁ q₁ =>
    cases o₂ with
    | seq p₂ q₂ =>
    obtain rfl := Exec.ofSlot_det ho hl hc.1 hn.1 f₁ p₁ hp.1
    obtain rfl := Exec.ofSlot_det ho hl hc.1 hn.1 f₂ p₂ hp.2.1
    have hA := Exec.prefixSingle hc.1 p₁ p₂ h
    rw [hA] at h
    have hB := List.append_cancel_left h
    rw [Exec.ofSlot₂ ho hl a hc.1 hn.1 f₁ f₂ hp p₁ p₂ hA,
      Exec.ofSlot₂ ho hl b hc.2 hn.2 g₁ g₂ (hp.exec hn.1 p₁ p₂) q₁ q₂ hB]
  | .ite cd a b, hc, hn, _, _, _, _, _, _, _, _, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.singleICalls, Bool.and_eq_true] at hc
    simp only [Code.noFrames, Bool.and_eq_true] at hn
    cases e₁ with
    | iteT c₁ f₁ =>
      cases o₁ with
      | iteF c₁' _ => rw [c₁] at c₁'; cases c₁'
      | iteT _ p₁ =>
        cases e₂ with
        | iteF c₂ _ =>
          cases o₂ with
          | iteT c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteF _ _ => simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
        | iteT c₂ f₂ =>
          cases o₂ with
          | iteF c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteT _ p₂ =>
            simp only [List.cons.injEq, true_and] at h ⊢
            exact Exec.ofSlot₂ ho hl a hc.1 hn.1 f₁ f₂ hp p₁ p₂ h
    | iteF c₁ f₁ =>
      cases o₁ with
      | iteT c₁' _ => rw [c₁] at c₁'; cases c₁'
      | iteF _ p₁ =>
        cases e₂ with
        | iteT c₂ _ =>
          cases o₂ with
          | iteF c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteT _ _ => simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
        | iteF c₂ f₂ =>
          cases o₂ with
          | iteT c₂' _ => rw [c₂] at c₂'; cases c₂'
          | iteF _ p₂ =>
            simp only [List.cons.injEq, true_and] at h ⊢
            exact Exec.ofSlot₂ ho hl b hc.2 hn.2 f₁ f₂ hp p₁ p₂ h
  | .loop b cd, hc, hn, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.singleICalls] at hc
    simp only [Code.noFrames] at hn
    have ihb := fun {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak}
      (e₁ : Exec isa (Code.viaSlotAt n off b r) s₁ t₁' s₁') (e₂ : Exec isa (Code.viaSlotAt n off b r) s₂ t₂' s₂')
      (hp : SlotPair n off s₁ s₂) (o₁ : Exec isa b s₁ t₁ s₁') (o₂ : Exec isa b s₂ t₂ s₂') (h : t₁ = t₂) =>
      Exec.ofSlot₂ ho hl b hc hn e₁ e₂ hp o₁ o₂ h
    change Exec isa (.loop (Code.viaSlotAt n off b r) cd) s₁ t₁' s₁' at e₁
    change Exec isa (.loop (Code.viaSlotAt n off b r) cd) s₂ t₂' s₂' at e₂
    generalize hL : (Code.loop (Code.viaSlotAt n off b r) cd : Prog isa) = L at e₁ e₂
    induction e₁ generalizing s₂ s₂' t₂' t₁ t₂ with
    | loopExit f₁ c₁ =>
      cases hL
      cases o₁ with
      | loopNext p₁ c₁' _ =>
        rw [Exec.ofSlot_det ho hl hc hn f₁ p₁ hp.1, c₁] at c₁'; cases c₁'
      | loopExit p₁ _ =>
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [Exec.ofSlot_det ho hl hc hn f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefixSingle hc p₁ p₂ h
            rw [ihb f₁ f₂ hp p₁ p₂ hb]
        | loopNext f₂ c₂ _ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [Exec.ofSlot_det ho hl hc hn f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ _ =>
            have hb := Exec.prefixSingle hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
      | _ => skip
    | loopNext f₁ c₁ r₁ _ ihr =>
      cases hL
      cases o₁ with
      | loopExit p₁ c₁' =>
        rw [Exec.ofSlot_det ho hl hc hn f₁ p₁ hp.1, c₁] at c₁'; cases c₁'
      | loopNext p₁ _ q₁ =>
        obtain rfl := Exec.ofSlot_det ho hl hc hn f₁ p₁ hp.1
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [Exec.ofSlot_det ho hl hc hn f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefixSingle hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
        | loopNext f₂ c₂ r₂ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [Exec.ofSlot_det ho hl hc hn f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ q₂ =>
            obtain rfl := Exec.ofSlot_det ho hl hc hn f₂ p₂ hp.2.1
            have hb := Exec.prefixSingle hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq, List.cons.injEq] at h
            rw [ihb f₁ f₂ hp p₁ p₂ hb, ihr _ _ _ _ _ (hp.exec hn p₁ p₂) q₁ q₂ h.2 rfl r₂]
    | _ => cases hL
  | .call m b, hc, hn, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.singleICalls] at hc
    simp only [Code.noFrames] at hn
    cases o₁ with
    | call hco₁ p₁ hro₁ =>
    cases o₂ with
    | call hco₂ p₂ hro₂ =>
    simp only [List.map_nil, List.nil_append, List.append_nil] at h
    by_cases hm : m = n
    · subst hm
      have e₁' : Exec isa (callSlot m off (Code.viaSlotAt m off b r) r) s₁ t₁' s₁' := by
        rw [Code.viaSlotAt, ite_eq_left rfl] at e₁; exact e₁
      have e₂' : Exec isa (callSlot m off (Code.viaSlotAt m off b r) r) s₂ t₂' s₂' := by
        rw [Code.viaSlotAt, ite_eq_left rfl] at e₂; exact e₂
      obtain ⟨r₁, q₁, _, hc₁, fb₁, hr₁, rfl⟩ := Exec.callSlot_inv ho hl hp.1 e₁'
      obtain ⟨r₂, q₂, _, hc₂, fb₂, hr₂, rfl⟩ := Exec.callSlot_inv ho hl hp.2.1 e₂'
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      have hq := hp.call hc₁ hc₂
      obtain rfl := Exec.ofSlot_det ho hl hc hn fb₁ p₁ hq.1
      obtain rfl := Exec.ofSlot_det ho hl hc hn fb₂ p₂ hq.2.1
      rw [show slotAddr off s₁ = slotAddr off s₂ by unfold slotAddr; rw [hp.2.2.1], hp.2.2.2,
        Exec.ofSlot₂ ho hl b hc hn fb₁ fb₂ hq p₁ p₂ h]
    · have e₁' : Exec isa (.call m (Code.viaSlotAt n off b r)) s₁ t₁' s₁' := by
        rw [Code.viaSlotAt, ite_eq_right hm] at e₁; exact e₁
      have e₂' : Exec isa (.call m (Code.viaSlotAt n off b r)) s₂ t₂' s₂' := by
        rw [Code.viaSlotAt, ite_eq_right hm] at e₂; exact e₂
      cases e₁' with
      | call hc₁ fb₁ hr₁ =>
      cases e₂' with
      | call hc₂ fb₂ hr₂ =>
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      have hq := hp.call hc₁ hc₂
      obtain rfl := Exec.ofSlot_det ho hl hc hn fb₁ p₁ hq.1
      obtain rfl := Exec.ofSlot_det ho hl hc hn fb₂ p₂ hq.2.1
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact Exec.ofSlot₂ ho hl b hc hn fb₁ fb₂ hq p₁ p₂ h
  | .frame .., _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Code.noFrames, Bool.false_eq_true] at hn
  | .icall .., _, _, _, _, _, _, _, _, _, _, e₁, e₂, _, o₁, o₂, h => by
    rw [(Exec.det e₁ o₁).1, (Exec.det e₂ o₂).1]; exact h

/-! ## Contracts -/

/-- `s` without its last readable region, the slot. -/
def narrow (s : State) : State := s.withRegions s.rd.dropLast s.wr

/-- `k` from states that may also read the slot at `sp + off`, as their last
readable region, which holds `n`'s address, for runs that agree on it. -/
def Contract.slot (n : String) (off : Nat) (k : Contract isa) : Contract isa :=
  ⟨fun s => k.pre (narrow s) ∧ s.rd = s.rd.dropLast ++ [slotReg off s] ∧ SlotAt n off s,
    fun s s' => k.post (narrow s) (narrow s'),
    fun s t => k.pub (narrow s) (narrow t) ∧ s.syms n = t.syms n, k.retExt⟩

/-- The state that may read the regions `rd` and then the slot, without the slot. -/
@[simp] theorem narrow_snoc (s : State) (rd : List Region) (r : Region) (wr : List Region) :
    narrow (s.withRegions (rd ++ [r]) wr) = s.withRegions rd wr := by
  simp only [narrow, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr,
    List.dropLast_concat]

/-- The lifted precondition, for a caller that lets the code read the regions
`rd` and then the slot, which holds `n`'s address and is none of `wr`. -/
theorem Contract.slot_pre {n : String} {off : Nat} {k : Contract isa} {s : State} {rd wr : List Region}
    (hp : k.pre (s.withRegions rd wr)) (hl : s.mem.readW (slotAddr off s) 32 = s.syms n)
    (hd : ∀ w ∈ wr, (slotReg off s).Disjoint w) :
    (Contract.slot n off k).pre (s.withRegions (rd ++ [slotReg off s]) wr) := by
  refine ⟨by rw [narrow_snoc]; exact hp, by simp only [State.withRegions_rd, List.dropLast_concat]; rfl,
    ?_, hd⟩
  show (if InRegions ((rd ++ [slotReg off s]) ++ wr) (slotAddr off s) 4 then
    some (s.mem.readW (slotAddr off s) 32) else none) = some (s.syms n)
  rw [ite_eq_left ⟨slotReg off s, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
    Region.contains_self _ _⟩, hl]

/-- The lifted postcondition is `k`'s, for a caller that lets the code read
`rd` and then the slot. -/
theorem Contract.slot_post {n : String} {off : Nat} {k : Contract isa} {s s' : State} {rd wr : List Region}
    {r : Region} (h : (Contract.slot n off k).post (s.withRegions (rd ++ [r]) wr) (s'.withRegions (rd ++ [r]) wr)) :
    k.post (s.withRegions rd wr) (s'.withRegions rd wr) := by
  have h' : k.post (narrow (s.withRegions (rd ++ [r]) wr)) (narrow (s'.withRegions (rd ++ [r]) wr)) := h
  rwa [narrow_snoc, narrow_snoc] at h'

/-- The lifted public relation, for callers that let the code read regions
and then the slot. -/
theorem Contract.slot_pub {n : String} {off : Nat} {k : Contract isa} {s t : State}
    {rd wr rd' wr' : List Region} {r r' : Region}
    (h : k.pub (s.withRegions rd wr) (t.withRegions rd' wr')) (hy : s.syms n = t.syms n) :
    (Contract.slot n off k).pub (s.withRegions (rd ++ [r]) wr) (t.withRegions (rd' ++ [r']) wr') :=
  ⟨by rw [narrow_snoc, narrow_snoc]; exact h, hy⟩

/-- The run of `c` from the state without the slot, from the state with it. -/
theorem Exec.ofNarrow {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c (narrow s) t s') :
    Exec isa c s t (s'.withRegions s.rd s.wr) := by
  have e' := Exec.widen e (rd := s.rd) (wr := s.wr)
    (Covers.append (Covers.of_mem fun r hr => List.dropLast_subset _ hr) (Covers.refl _))
    (Covers.refl _)
  simpa only [narrow, State.withRegions_withRegions, State.withRegions_self] using e'

theorem narrow_after {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c (narrow s) t s') :
    narrow (s'.withRegions s.rd s.wr) = s' := by
  obtain ⟨hr, hw, -⟩ := Exec.rdwr e
  simp only [narrow, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr] at hr hw ⊢
  rw [← hr, ← hw]; rfl

/-- What runs of `c` from states where `k.pre` holds reach, runs of `c` made
to call `n` by the slot reach, from states that may also read the slot. -/
theorem Exec.viaSlotAt_ok {n : String} {off : Nat} (ho : off < 4096) {c : Prog isa} {k : Contract isa}
    {r : Reg} (hn : c.noFrames = true)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hl : r ∈ linkRegs := by decide) :
    ∀ s, (Contract.slot n off k).pre s →
      ∃ t s', Exec isa (Code.viaSlotAt n off c r) s t s' ∧ abiPreserved s s' ∧ (Contract.slot n off k).post s s' :=
  fun s ⟨hp, _, hd⟩ => by
    obtain ⟨_, s', e, ha, hq⟩ := h _ hp
    obtain ⟨t', e'⟩ := Exec.toSlot ho hl (Exec.ofNarrow e) hn hd
    refine ⟨t', _, e', ha, ?_⟩
    show k.post (narrow s) (narrow (s'.withRegions s.rd s.wr))
    rw [narrow_after e]; exact hq

/-- Code whose indirect calls have one candidate each, that leaks the same
from states that `k` relates, made to call `n` by the slot, leaks the same
from states that `Contract.slot n off k` relates, if `k` relates only states
with the same `sp`. -/
theorem ConstantTime.viaSlotAtSingle {n : String} {off : Nat} (ho : off < 4096) {c : Prog isa}
    {k : Contract isa} {r : Reg} (hc : Code.singleICalls c = true) (hn : c.noFrames = true)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : ∀ s t, k.pub s t → s.sp = t.sp)
    (hl : r ∈ linkRegs := by decide) :
    ConstantTime isa (Contract.slot n off k).pre (Contract.slot n off k).pub (Code.viaSlotAt n off c r) :=
  fun s₁ s₂ _ _ _ _ ⟨hp₁, _, hd₁⟩ ⟨hp₂, _, hd₂⟩ ⟨hpub, hy⟩ e₁ e₂ => by
    obtain ⟨_, o₁⟩ := Exec.ofSlot₁ ho hl c hc hn e₁ hd₁
    obtain ⟨_, o₂⟩ := Exec.ofSlot₁ ho hl c hc hn e₂ hd₂
    obtain ⟨_, _, f₁, -, -⟩ := h _ hp₁
    obtain ⟨_, _, f₂, -, -⟩ := h _ hp₂
    have ht := hct _ _ _ _ _ _ hp₁ hp₂ hpub f₁ f₂
    have d₁ := (Exec.det (Exec.ofNarrow f₁) o₁).1
    have d₂ := (Exec.det (Exec.ofNarrow f₂) o₂).1
    exact Exec.ofSlot₂ ho hl c hc hn e₁ e₂ ⟨hd₁, hd₂, (hsp _ _ hpub : (narrow s₁).sp = (narrow s₂).sp), hy⟩ o₁ o₂ (d₁.symm.trans (ht.trans d₂))

/-- Code that leaks the same from states that `k` relates, made to call `n`
by the slot, leaks the same from states that `Contract.slot n off k`
relates, if `k` relates only states with the same `sp`. -/
theorem ConstantTime.viaSlotAt {n : String} {off : Nat} (ho : off < 4096) {c : Prog isa} {k : Contract isa}
    {r : Reg} (hc : Code.icallFree c = true) (hn : c.noFrames = true)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : ∀ s t, k.pub s t → s.sp = t.sp)
    (hl : r ∈ linkRegs := by decide) :
    ConstantTime isa (Contract.slot n off k).pre (Contract.slot n off k).pub (Code.viaSlotAt n off c r) :=
  ConstantTime.viaSlotAtSingle ho (Code.singleICalls_of_icallFree hc) hn h hct hsp hl

/-- Code made to call a function by the slot has the frames it had. -/
theorem noFrames_viaSlotAt (n : String) (off : Nat) (c : Prog isa) (r : Reg) :
    (Code.viaSlotAt n off c r).noFrames = c.noFrames := by
  induction c with
  | call m b ih =>
    simp only [Code.viaSlotAt]
    split
    · simp only [callSlot, callReg, Code.icalls, Code.noFrames, ih, Bool.and_true, Bool.true_and]
    · simp only [Code.noFrames, ih]
  | _ => simp only [Code.viaSlotAt, Code.noFrames, *]

/-- Code made to call a function by the slot has indirect calls of one
candidate each where it had. -/
theorem singleICalls_viaSlotAt (n : String) (off : Nat) (c : Prog isa) (r : Reg) :
    Code.singleICalls (Code.viaSlotAt n off c r) = Code.singleICalls c := by
  induction c with
  | call m b ih =>
    simp only [Code.viaSlotAt]
    split
    · simp only [callSlot, callReg, Code.icalls, Code.singleICalls, ih, Bool.and_true, Bool.true_and]
    · simp only [Code.singleICalls, ih]
  | _ => simp only [Code.viaSlotAt, Code.singleICalls, *]

/-! ## Calls of several functions by their slots -/

/-- `k` lifted for each slot of `ns`, as `Code.viaSlotsAt ns` makes code. -/
def Contract.slots (ns : List (String × Nat)) (k : Contract isa) : Contract isa :=
  ns.foldr (fun p k => Contract.slot p.1 p.2 k) k

theorem noFrames_viaSlotsAt (ns : List (String × Nat)) (c : Prog isa) (r : Reg) :
    (Code.viaSlotsAt ns c r).noFrames = c.noFrames := by
  induction ns with
  | nil => rfl
  | cons p ns ih => exact (noFrames_viaSlotAt p.1 p.2 _ r).trans ih

theorem singleICalls_viaSlotsAt (ns : List (String × Nat)) (c : Prog isa) (r : Reg) :
    Code.singleICalls (Code.viaSlotsAt ns c r) = Code.singleICalls c := by
  induction ns with
  | nil => rfl
  | cons p ns ih => exact (singleICalls_viaSlotAt p.1 p.2 _ r).trans ih

/-- The lifted public relation relates only states with the same `sp` if `k`'s does. -/
theorem Contract.slot_pub_sp {n : String} {off : Nat} {k : Contract isa} (hsp : ∀ s t, k.pub s t → s.sp = t.sp) :
    ∀ s t, (Contract.slot n off k).pub s t → s.sp = t.sp :=
  fun _ _ h => (hsp _ _ h.1 : (narrow _).sp = (narrow _).sp)

theorem Contract.slots_pub_sp {ns : List (String × Nat)} {k : Contract isa} (hsp : ∀ s t, k.pub s t → s.sp = t.sp) :
    ∀ s t, (Contract.slots ns k).pub s t → s.sp = t.sp := by
  induction ns with
  | nil => exact hsp
  | cons p ns ih => exact Contract.slot_pub_sp ih

/-- **What runs of `c` from states where `k.pre` holds reach, runs of `c` made
to call each function of `ns` by its slot reach**, from states that may also
read the slots. -/
theorem Exec.viaSlotsAt_ok {ns : List (String × Nat)} (ho : ∀ p ∈ ns, p.2 < 4096) {c : Prog isa}
    {k : Contract isa} {r : Reg} (hn : c.noFrames = true)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hl : r ∈ linkRegs := by decide) :
    ∀ s, (Contract.slots ns k).pre s →
      ∃ t s', Exec isa (Code.viaSlotsAt ns c r) s t s' ∧ abiPreserved s s' ∧ (Contract.slots ns k).post s s' := by
  induction ns with
  | nil => exact h
  | cons p ns ih =>
    exact Exec.viaSlotAt_ok (ho p (List.mem_cons_self ..)) ((noFrames_viaSlotsAt ns c r).trans hn)
      (ih fun q hq => ho q (List.mem_cons_of_mem _ hq)) hl

/-- **Code whose indirect calls have one candidate each, that leaks the same
from states that `k` relates, made to call each function of `ns` by its
slot, leaks the same from states that `Contract.slots ns k` relates**, if
`k` relates only states with the same `sp`. -/
theorem ConstantTime.viaSlotsAt {ns : List (String × Nat)} (ho : ∀ p ∈ ns, p.2 < 4096) {c : Prog isa}
    {k : Contract isa} {r : Reg} (hc : Code.singleICalls c = true) (hn : c.noFrames = true)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : ∀ s t, k.pub s t → s.sp = t.sp)
    (hl : r ∈ linkRegs := by decide) :
    ConstantTime isa (Contract.slots ns k).pre (Contract.slots ns k).pub (Code.viaSlotsAt ns c r) := by
  induction ns with
  | nil => exact hct
  | cons p ns ih =>
    have ho' : ∀ q ∈ ns, q.2 < 4096 := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    exact ConstantTime.viaSlotAtSingle (ho p (List.mem_cons_self ..)) ((singleICalls_viaSlotsAt ns c r).trans hc)
      ((noFrames_viaSlotsAt ns c r).trans hn) (Exec.viaSlotsAt_ok ho' hn h hl) (ih ho')
      (Contract.slots_pub_sp hsp) hl

end VG.Proof.Arm
