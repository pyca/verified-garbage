module

public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Impl.ICall.ArmSlots
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Calls by addresses in stack slots, from code with frames, on ARMv7

`Code.viaSlotsAt ns c` (`Impl/ICall/ArmSlots.lean`) is `c` with each call of
a function that `ns` names made a call by the address in its stack slot,
`ldr r12, [sp, #off]; blx r12`, where `off` is the slot's offset from the
stack pointer at the call: the offset `ns` gives from the one `c` starts
with, plus the bytes of the frames around the call. This generalizes
`Code.viaSlotAt` (`ViaSlot.lean`) to code with frames and to several
functions.

Each slot is above the stack pointer `c` starts with, and none of the
regions it may write (`SlotsAt`). Code changes memory only within those
regions and below its stack pointer (`Exec.frameSp`), and a frame's push and
pop only below the stack pointer it starts from, so each slot still holds its
function's address at each call, where it is at that offset; and each run of
`c` is one of `c` made so (`Exec.toSlots`), from the same state to the same
state, as the load writes only `r12`, which the call changes anyway. Runs of
`c` made so are runs of `c` (`Exec.ofSlots₁`), and two of them leak the same
if the runs of `c` do (`Exec.ofSlots₂`).

A contract `k` of `c` is lifted to `Contract.slots ns k`, whose states may
also read the slots, as their last readable regions (`k` holds of the state
without them, `narrowN`), for runs that agree on the functions' addresses
(`Exec.viaSlotsAt_ok`, `ConstantTime.viaSlotsAt`).
-/

@[expose] public section

namespace VG.Proof.Arm

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Arm

/-- Each slot `ns` names holds its function's address, apart from the
regions the code may write, above the stack pointer and within the address
space. -/
def SlotsAt (ns : List (String × Nat)) (s : State) : Prop :=
  ∀ p ∈ ns, SlotAt p.1 p.2 s ∧ s.sp.toNat + p.2 + 4 ≤ 2 ^ 32

/-- What a code's slots need of their offsets: each is within the reach of
`ldr`, at each call, however deep in its frames. -/
def SlotsFit (ns : List (String × Nat)) (c : Prog isa) : Prop :=
  ∀ p ∈ ns, p.2 + armStack c < 4096

theorem slotReg_disjoint_below {off d : Nat} {s : State} (hd : d ≤ s.sp.toNat)
    (hf : s.sp.toNat + off + 4 ≤ 2 ^ 32) : (slotReg off s).Disjoint (belowA s.sp d) := by
  have hsp := s.sp.isLt
  refine (Offset.disjoint_of_le ?_ ?_).symm
  · simp only [slotReg, slotAddr, addr_sub' hd, addr_add (show s.sp.toNat + off < 2 ^ 32 by omega)]
    simp only [State.addr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := s.sp.toNat) (by omega), Nat.mod_eq_of_lt (a := d) (by omega),
      Nat.mod_eq_of_lt (a := off) (by omega)]
    omega
  · simp only [slotReg, slotAddr, addr_add (show s.sp.toNat + off < 2 ^ 32 by omega)]
    simp only [State.addr, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := s.sp.toNat) (by omega), Nat.mod_eq_of_lt (a := off) (by omega)]
    omega

/-- The slot holds what it held in a state with the same regions, `sp` and
statics, whose memory differs only in regions apart from it. -/
theorem SlotAt.congrF {n : String} {off : Nat} {s s' : State} {rs : List Region} (hr : s'.rd = s.rd)
    (hw : s'.wr = s.wr) (hsp : s'.sp = s.sp) (hy : s'.syms = s.syms) (hf : Frame rs s.mem s'.mem)
    (hd : ∀ r ∈ rs, (slotReg off s).Disjoint r) (h : SlotAt n off s) : SlotAt n off s' := by
  unfold SlotAt slotReg slotAddr at h ⊢
  unfold slotReg slotAddr at hd
  obtain ⟨hl, hd'⟩ := h
  rw [hw, hsp, hy]
  refine ⟨?_, hd'⟩
  unfold State.load32 at hl ⊢
  rw [hr, hw]
  split at hl
  · next hi =>
    rw [ite_eq_left hi, hf.readW (r := ⟨State.addr (s.sp + BitVec.ofNat 32 off), 4⟩)
      (Region.contains_self _ _) hd (by decide)]
    exact hl
  · cases hl

/-! ## The slots along a run -/

theorem SlotsAt.exec {ns : List (String × Nat)} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (hroom : armStack c ≤ s.sp.toNat) (h : SlotsAt ns s) : SlotsAt ns s' := by
  obtain ⟨hr, hw, hsp⟩ := Exec.rdwr e
  have hf := Exec.frameSp e hroom
  intro p hp
  obtain ⟨hs, hfit⟩ := h p hp
  refine ⟨hs.congrF hr hw hsp (Exec.syms e) hf ?_, by rw [hsp]; exact hfit⟩
  intro r hr'
  rcases List.mem_append.mp hr' with hr' | hr'
  · exact hs.2 r hr'
  · rw [List.mem_singleton.mp hr']; exact slotReg_disjoint_below hroom hfit

theorem SlotsAt.call {ns : List (String × Nat)} {s s' : State} (hc : isa.call s = some s')
    (h : SlotsAt ns s) : SlotsAt ns s' := fun p hp =>
  ⟨(h p hp).1.call hc, by rw [(call_eq hc).2.2.1]; exact (h p hp).2⟩

/-- What a frame's push does. -/
theorem push_facts {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    frameBytes i ≤ s.sp.toNat ∧ s₁.sp = s.sp - BitVec.ofNat 32 (frameBytes i) ∧ s₁.rd = s.rd ∧
      s₁.wr = belowA s.sp (frameBytes i) :: s.wr ∧ s₁.syms = s.syms ∧
      Frame [belowA s.sp (frameBytes i)] s.mem s₁.mem := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  · next hc => exact ⟨hc.2.2.2.2, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  · next rs hc => exact ⟨hc.2, rfl, rfl, rfl, rfl, pushed_frameA (rs := rs) hc.2⟩

/-- A frame's stack is its body's and its own. -/
theorem armStack_frame {i j : Instr} {b : Prog isa} {s s₁ : State} (h : isa.push i s = some s₁) :
    armStack (.frame i b j) = armStack b + frameBytes i := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h <;> rfl

theorem shiftSlots_mem {k : Nat} {ns : List (String × Nat)} {q : String × Nat} (h : q ∈ shiftSlots k ns) :
    ∃ p ∈ ns, q = (p.1, p.2 + k) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

/-- The slots, from the stack pointer of a frame's body. -/
theorem SlotsAt.push {ns : List (String × Nat)} {i : Instr} {s s₁ : State} (hp : isa.push i s = some s₁)
    (h : SlotsAt ns s) : SlotsAt (shiftSlots (frameBytes i) ns) s₁ := by
  obtain ⟨hk, hsp, hrd, hwr, hsy, hf⟩ := push_facts hp
  have hspN : s₁.sp.toNat = s.sp.toNat - frameBytes i := by rw [hsp]; exact sub_toNat' hk
  intro q hq
  obtain ⟨p, hp', rfl⟩ := shiftSlots_mem hq
  obtain ⟨⟨hl, hd⟩, hfit⟩ := h p hp'
  have hA : slotAddr (p.2 + frameBytes i) s₁ = slotAddr p.2 s := by
    unfold slotAddr
    rw [hsp, ← BitVec.ofNat_add_ofNat, BitVec.add_comm (BitVec.ofNat 32 p.2), ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hR : slotReg (p.2 + frameBytes i) s₁ = slotReg p.2 s := by unfold slotReg; rw [hA]
  have hdB := slotReg_disjoint_below hk hfit
  refine ⟨⟨?_, ?_⟩, by rw [hspN]; omega⟩
  · show s₁.load32 (slotAddr (p.2 + frameBytes i) s₁) = some (s₁.syms p.1)
    rw [hA, hsy]
    unfold State.load32 at hl ⊢
    split at hl
    · next hi =>
      rw [ite_eq_left (by
        obtain ⟨r, hr, hc⟩ := hi
        rw [hrd, hwr]
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, List.mem_append_left _ hr, hc⟩
        · exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩)]
      rw [hf.readW (r := slotReg p.2 s) (Region.contains_self _ _) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hdB) (by decide)]
      exact hl
    · cases hl
  · rw [hR, hwr]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hdB
    · exact hd r hr

/-- A slot that `ns` looks up is one of its slots. -/
theorem mem_of_lookup {ns : List (String × Nat)} {m : String} {off : Nat} (h : ns.lookup m = some off) :
    (m, off) ∈ ns := by
  induction ns with
  | nil => cases h
  | cons p ns ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · next he =>
      cases h
      have : m = a := (beq_iff_eq.mp he)
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem viaSlotsAt_call_some {ns : List (String × Nat)} {m : String} {b : Prog isa} {off : Nat}
    (h : ns.lookup m = some off) :
    Code.viaSlotsAt ns (.call m b) = callSlot m off (Code.viaSlotsAt ns b) := by
  simp only [Code.viaSlotsAt, h]

theorem viaSlotsAt_call_none {ns : List (String × Nat)} {m : String} {b : Prog isa}
    (h : ns.lookup m = none) :
    Code.viaSlotsAt ns (.call m b) = .call m (Code.viaSlotsAt ns b) := by
  simp only [Code.viaSlotsAt, h]

/-- **The run of `c` made to call the functions `ns` names by their slots**,
from a run of `c`. -/
theorem Exec.toSlots {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    ∀ {ns : List (String × Nat)}, armStack c ≤ s.sp.toNat → SlotsFit ns c → SlotsAt ns s →
      ∃ t', Exec isa (Code.viaSlotsAt ns c) s t' s' := by
  induction e with
  | block h => exact fun _ _ _ => ⟨_, Exec.block h⟩
  | @seq c₁ c₂ _ _ _ _ _ e₁ _ ih₁ ih₂ =>
    intro ns hr hb hd
    simp only [armStack] at hr
    have hb₁ : SlotsFit ns c₁ := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hb₂ : SlotsFit ns c₂ := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    obtain ⟨_, e₁'⟩ := ih₁ (by omega) hb₁ hd
    obtain ⟨_, e₂'⟩ := ih₂ (by rw [(Exec.rdwr e₁).2.2]; omega) hb₂ (SlotsAt.exec e₁ (by omega) hd)
    exact ⟨_, Exec.seq e₁' e₂'⟩
  | iteT hc _ ih =>
    intro ns hr hb hd
    simp only [armStack] at hr
    obtain ⟨_, e'⟩ := ih (by omega) (fun p hp => by have := hb p hp; simp only [armStack] at this; omega) hd
    exact ⟨_, Exec.iteT hc e'⟩
  | iteF hc _ ih =>
    intro ns hr hb hd
    simp only [armStack] at hr
    obtain ⟨_, e'⟩ := ih (by omega) (fun p hp => by have := hb p hp; simp only [armStack] at this; omega) hd
    exact ⟨_, Exec.iteF hc e'⟩
  | loopExit _ hc ih =>
    intro ns hr hb hd
    obtain ⟨_, e'⟩ := ih hr hb hd
    exact ⟨_, Exec.loopExit e' hc⟩
  | loopNext e₁ hc _ ih₁ ih₂ =>
    intro ns hr hb hd
    obtain ⟨_, e₁'⟩ := ih₁ hr hb hd
    obtain ⟨_, e₂'⟩ := ih₂ (by rw [(Exec.rdwr e₁).2.2]; exact hr) hb (SlotsAt.exec e₁ hr hd)
    exact ⟨_, Exec.loopNext e₁' hc e₂'⟩
  | @call m b _ _ _ _ _ hc _ hret ih =>
    intro ns hr hb hd
    obtain ⟨_, e'⟩ := ih (by rw [(call_eq hc).2.2.1]; exact hr) hb (SlotsAt.call hc hd)
    cases hl : ns.lookup m with
    | some off =>
      have hm := mem_of_lookup hl
      have ho : off < 4096 := by have := hb _ hm; omega
      rw [viaSlotsAt_call_some hl]
      exact ⟨_, Exec.callBySlot ho (hd _ hm).1 hc e' hret⟩
    | none =>
      rw [viaSlotsAt_call_none hl]
      exact ⟨_, Exec.call hc e' hret⟩
  | @frame i j _ s _ _ _ _ hp _ hq ih =>
    intro ns hr hb hd
    rw [armStack_frame hp] at hr
    have hb' := hb
    rw [SlotsFit, armStack_frame hp] at hb'
    obtain ⟨hk, hsp, -⟩ := push_facts hp
    obtain ⟨_, e'⟩ := ih (by rw [hsp, sub_toNat' hk]; omega)
      (fun q hq => by
        obtain ⟨p, hp', rfl⟩ := shiftSlots_mem hq
        have := hb' p hp'; simp only; omega)
      (SlotsAt.push hp hd)
    exact ⟨_, Exec.frame hp e' hq⟩
  | icall h₁ h₂ e h₃ _ => exact fun _ _ _ => ⟨_, Exec.icall h₁ h₂ e h₃⟩
  | icallNext h₁ h₂ e _ => exact fun _ _ _ => ⟨_, Exec.icallNext h₁ h₂ e⟩

/-! ## Runs of the code made so are runs of the code -/

/-- **A run of `c` made to call the functions `ns` names by their slots is a
run of `c`**, from and to the same states. -/
theorem Exec.ofSlots₁ : ∀ (c : Prog isa) (ns : List (String × Nat)), Code.icallFree c = true →
    SlotsFit ns c → ∀ {s s' : State} {t' : List Leak}, armStack c ≤ s.sp.toNat →
    Exec isa (Code.viaSlotsAt ns c) s t' s' → SlotsAt ns s → ∃ t, Exec isa c s t s'
  | .block is, _, _, _, _, _, _, _, e, _ => ⟨_, e⟩
  | .seq a b, ns, hc, hb, _, _, _, hr, e, hd => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    simp only [armStack] at hr
    have hba : SlotsFit ns a := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    cases e with
    | seq e₁ e₂ =>
      obtain ⟨_, o₁⟩ := Exec.ofSlots₁ a ns hc.1 hba (by omega) e₁ hd
      obtain ⟨_, o₂⟩ := Exec.ofSlots₁ b ns hc.2 hbb (by rw [(Exec.rdwr o₁).2.2]; omega) e₂
        (SlotsAt.exec o₁ (by omega) hd)
      exact ⟨_, Exec.seq o₁ o₂⟩
  | .ite cd a b, ns, hc, hb, _, _, _, hr, e, hd => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    simp only [armStack] at hr
    have hba : SlotsFit ns a := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    cases e with
    | iteT h e =>
      obtain ⟨_, o⟩ := Exec.ofSlots₁ a ns hc.1 hba (by omega) e hd
      exact ⟨_, Exec.iteT h o⟩
    | iteF h e =>
      obtain ⟨_, o⟩ := Exec.ofSlots₁ b ns hc.2 hbb (by omega) e hd
      exact ⟨_, Exec.iteF h o⟩
  | .loop b cd, ns, hc, hb, s, s', t', hr, e, hd => by
    simp only [Code.icallFree] at hc
    simp only [armStack] at hr
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    change Exec isa (.loop (Code.viaSlotsAt ns b) cd) s t' s' at e
    have ihb := fun {s s' : State} {t' : List Leak} (hr : armStack b ≤ s.sp.toNat)
      (e : Exec isa (Code.viaSlotsAt ns b) s t' s') (hd : SlotsAt ns s) => Exec.ofSlots₁ b ns hc hbb hr e hd
    generalize hL : (Code.loop (Code.viaSlotsAt ns b) cd : Prog isa) = L at e
    induction e with
    | loopExit f h =>
      cases hL
      obtain ⟨_, o⟩ := ihb hr f hd
      exact ⟨_, Exec.loopExit o h⟩
    | loopNext f h _ _ ihr =>
      cases hL
      obtain ⟨_, o⟩ := ihb hr f hd
      obtain ⟨_, r⟩ := ihr (by rw [(Exec.rdwr o).2.2]; exact hr) (SlotsAt.exec o hr hd) rfl
      exact ⟨_, Exec.loopNext o h r⟩
    | _ => cases hL
  | .call m b, ns, hc, hb, s, s', t', hr, e, hd => by
    simp only [Code.icallFree] at hc
    simp only [armStack] at hr
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    cases hl : ns.lookup m with
    | some off =>
      have hm := mem_of_lookup hl
      have ho : off < 4096 := by have := hb _ hm; simp only [armStack] at this; omega
      rw [viaSlotsAt_call_some hl] at e
      obtain ⟨s₁, _, _, hcall, fb, hret, -⟩ := Exec.callSlot_inv ho (hd _ hm).1 e
      obtain ⟨_, o⟩ := Exec.ofSlots₁ b ns hc hbb (by rw [(call_eq hcall).2.2.1]; exact hr) fb
        (SlotsAt.call hcall hd)
      exact ⟨_, Exec.call hcall o hret⟩
    | none =>
      rw [viaSlotsAt_call_none hl] at e
      cases e with
      | call hcall fb hret =>
        obtain ⟨_, o⟩ := Exec.ofSlots₁ b ns hc hbb (by rw [(call_eq hcall).2.2.1]; exact hr) fb
          (SlotsAt.call hcall hd)
        exact ⟨_, Exec.call hcall o hret⟩
  | .frame i b j, ns, hc, hb, s, s', t', hr, e, hd => by
    simp only [Code.icallFree] at hc
    cases e with
    | frame hp fb hq =>
      rw [armStack_frame hp] at hr
      have hb' := hb
      rw [SlotsFit, armStack_frame hp] at hb'
      obtain ⟨hk, hsp, -⟩ := push_facts hp
      obtain ⟨_, o⟩ := Exec.ofSlots₁ b (shiftSlots (frameBytes i) ns) hc
        (fun q hq => by obtain ⟨p, hp', rfl⟩ := shiftSlots_mem hq; have := hb' p hp'; simp only; omega)
        (by rw [hsp, sub_toNat' hk]; omega) fb (SlotsAt.push hp hd)
      exact ⟨_, Exec.frame hp o hq⟩
  | .icall .., _, hc, _, _, _, _, _, _, _ => by simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## Two runs leak the same if the runs of the code do -/

theorem Exec.ofSlots_det {c : Prog isa} {ns : List (String × Nat)} (hc : Code.icallFree c = true)
    (hb : SlotsFit ns c) {s s' s'' : State} {t' t : List Leak} (hr : armStack c ≤ s.sp.toNat)
    (e : Exec isa (Code.viaSlotsAt ns c) s t' s') (o : Exec isa c s t s'') (hd : SlotsAt ns s) : s'' = s' := by
  obtain ⟨_, x⟩ := Exec.ofSlots₁ c ns hc hb hr e hd
  exact (Exec.det o x).2

/-- What two runs agree on along the code: `sp` and the functions' addresses,
held by their slots. -/
def SlotsPair (ns : List (String × Nat)) (s₁ s₂ : State) : Prop :=
  SlotsAt ns s₁ ∧ SlotsAt ns s₂ ∧ s₁.sp = s₂.sp ∧ ∀ p ∈ ns, s₁.syms p.1 = s₂.syms p.1

theorem SlotsPair.exec {ns : List (String × Nat)} {c : Prog isa} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (hr : armStack c ≤ s₁.sp.toNat) (h : SlotsPair ns s₁ s₂) (e₁ : Exec isa c s₁ t₁ s₁')
    (e₂ : Exec isa c s₂ t₂ s₂') : SlotsPair ns s₁' s₂' :=
  ⟨SlotsAt.exec e₁ hr h.1, SlotsAt.exec e₂ (by rw [← h.2.2.1]; exact hr) h.2.1,
    by rw [Exec.sp e₁, Exec.sp e₂]; exact h.2.2.1,
    fun p hp => by rw [Exec.syms e₁, Exec.syms e₂]; exact h.2.2.2 p hp⟩

theorem SlotsPair.call {ns : List (String × Nat)} {s₁ s₂ s₁' s₂' : State} (h : SlotsPair ns s₁ s₂)
    (h₁ : isa.call s₁ = some s₁') (h₂ : isa.call s₂ = some s₂') : SlotsPair ns s₁' s₂' :=
  ⟨h.1.call h₁, h.2.1.call h₂, by rw [(call_eq h₁).2.2.1, (call_eq h₂).2.2.1]; exact h.2.2.1,
    fun p hp => by rw [call_syms h₁, call_syms h₂]; exact h.2.2.2 p hp⟩

theorem SlotsPair.push {ns : List (String × Nat)} {i : Instr} {s₁ s₂ s₁' s₂' : State} (h : SlotsPair ns s₁ s₂)
    (h₁ : isa.push i s₁ = some s₁') (h₂ : isa.push i s₂ = some s₂') :
    SlotsPair (shiftSlots (frameBytes i) ns) s₁' s₂' :=
  ⟨h.1.push h₁, h.2.1.push h₂, by rw [(push_facts h₁).2.1, (push_facts h₂).2.1, h.2.2.1],
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := shiftSlots_mem hq
      rw [(push_facts h₁).2.2.2.2.1, (push_facts h₂).2.2.2.2.1]; exact h.2.2.2 p hp⟩

/-- **Two runs of `c` made to call the functions `ns` names by their slots,
from states that agree on `sp` and on the functions' addresses, held by
their slots, leak the same if the runs of `c` do**: each leaks what that run
of `c` does, with the slot's address and the function's at the same places. -/
theorem Exec.ofSlots₂ : ∀ (c : Prog isa) (ns : List (String × Nat)), Code.icallFree c = true →
    SlotsFit ns c → ∀ {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak}, armStack c ≤ s₁.sp.toNat →
    Exec isa (Code.viaSlotsAt ns c) s₁ t₁' s₁' → Exec isa (Code.viaSlotsAt ns c) s₂ t₂' s₂' →
    SlotsPair ns s₁ s₂ → Exec isa c s₁ t₁ s₁' → Exec isa c s₂ t₂ s₂' → t₁ = t₂ → t₁' = t₂'
  | .block is, _, _, _, _, _, _, _, _, _, _, _, _, e₁, e₂, _, o₁, o₂, h => by
    rw [(Exec.det e₁ o₁).1, (Exec.det e₂ o₂).1]; exact h
  | .seq a b, ns, hc, hb, s₁, s₂, _, _, _, _, _, _, hr, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    simp only [armStack] at hr
    have hba : SlotsFit ns a := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hr₂ : armStack a ≤ s₂.sp.toNat := by rw [← hp.2.2.1]; omega
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    cases o₁ with
    | seq p₁ q₁ =>
    cases o₂ with
    | seq p₂ q₂ =>
    obtain rfl := Exec.ofSlots_det hc.1 hba (by omega) f₁ p₁ hp.1
    obtain rfl := Exec.ofSlots_det hc.1 hba hr₂ f₂ p₂ hp.2.1
    have hA := Exec.prefix hc.1 p₁ p₂ h
    rw [hA] at h
    have hB := List.append_cancel_left h
    rw [Exec.ofSlots₂ a ns hc.1 hba (by omega) f₁ f₂ hp p₁ p₂ hA,
      Exec.ofSlots₂ b ns hc.2 hbb (by rw [(Exec.rdwr p₁).2.2]; omega) g₁ g₂ (hp.exec (by omega) p₁ p₂) q₁ q₂ hB]
  | .ite cd a b, ns, hc, hb, _, _, _, _, _, _, _, _, hr, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    simp only [armStack] at hr
    have hba : SlotsFit ns a := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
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
            exact Exec.ofSlots₂ a ns hc.1 hba (by omega) f₁ f₂ hp p₁ p₂ h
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
            exact Exec.ofSlots₂ b ns hc.2 hbb (by omega) f₁ f₂ hp p₁ p₂ h
  | .loop b cd, ns, hc, hb, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, hr, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    simp only [armStack] at hr
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    have ihb := fun {s₁ s₂ s₁' s₂' : State} {t₁' t₂' t₁ t₂ : List Leak} (hr : armStack b ≤ s₁.sp.toNat)
      (e₁ : Exec isa (Code.viaSlotsAt ns b) s₁ t₁' s₁') (e₂ : Exec isa (Code.viaSlotsAt ns b) s₂ t₂' s₂')
      (hp : SlotsPair ns s₁ s₂) (o₁ : Exec isa b s₁ t₁ s₁') (o₂ : Exec isa b s₂ t₂ s₂') (h : t₁ = t₂) =>
      Exec.ofSlots₂ b ns hc hbb hr e₁ e₂ hp o₁ o₂ h
    have hdet := fun {s s' s'' : State} {t' t : List Leak} (hr : armStack b ≤ s.sp.toNat)
      (e : Exec isa (Code.viaSlotsAt ns b) s t' s') (o : Exec isa b s t s'') (hd : SlotsAt ns s) =>
      Exec.ofSlots_det hc hbb hr e o hd
    change Exec isa (.loop (Code.viaSlotsAt ns b) cd) s₁ t₁' s₁' at e₁
    change Exec isa (.loop (Code.viaSlotsAt ns b) cd) s₂ t₂' s₂' at e₂
    generalize hL : (Code.loop (Code.viaSlotsAt ns b) cd : Prog isa) = L at e₁ e₂
    induction e₁ generalizing s₂ s₂' t₂' t₁ t₂ with
    | loopExit f₁ c₁ =>
      cases hL
      have hr₂ : armStack b ≤ s₂.sp.toNat := by rw [← hp.2.2.1]; exact hr
      cases o₁ with
      | loopNext p₁ c₁' _ =>
        rw [hdet hr f₁ p₁ hp.1, c₁] at c₁'; cases c₁'
      | loopExit p₁ _ =>
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [hdet hr₂ f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [ihb hr f₁ f₂ hp p₁ p₂ hb]
        | loopNext f₂ c₂ _ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [hdet hr₂ f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
      | _ => skip
    | loopNext f₁ c₁ r₁ _ ihr =>
      cases hL
      have hr₂ : armStack b ≤ s₂.sp.toNat := by rw [← hp.2.2.1]; exact hr
      cases o₁ with
      | loopExit p₁ c₁' =>
        rw [hdet hr f₁ p₁ hp.1, c₁] at c₁'; cases c₁'
      | loopNext p₁ _ q₁ =>
        obtain rfl := hdet hr f₁ p₁ hp.1
        cases e₂ with
        | loopExit f₂ c₂ =>
          cases o₂ with
          | loopNext p₂ c₂' _ => rw [hdet hr₂ f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopExit p₂ _ =>
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq] at h
            simp at h
        | loopNext f₂ c₂ r₂ =>
          cases o₂ with
          | loopExit p₂ c₂' => rw [hdet hr₂ f₂ p₂ hp.2.1, c₂] at c₂'; cases c₂'
          | loopNext p₂ _ q₂ =>
            obtain rfl := hdet hr₂ f₂ p₂ hp.2.1
            have hb := Exec.prefix hc p₁ p₂ h
            rw [hb, List.append_cancel_left_eq, List.cons.injEq] at h
            rw [ihb hr f₁ f₂ hp p₁ p₂ hb, ihr _ _ _ _ _ (by rw [(Exec.rdwr p₁).2.2]; exact hr)
              (hp.exec hr p₁ p₂) q₁ q₂ h.2 rfl r₂]
    | _ => cases hL
  | .call m b, ns, hc, hb, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, hr, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    simp only [armStack] at hr
    have hbb : SlotsFit ns b := fun p hp => by have := hb p hp; simp only [armStack] at this; omega
    cases o₁ with
    | call hco₁ p₁ hro₁ =>
    cases o₂ with
    | call hco₂ p₂ hro₂ =>
    simp only [List.map_nil, List.nil_append, List.append_nil] at h
    have hr₁' : ∀ {x}, isa.call s₁ = some x → armStack b ≤ x.sp.toNat := fun hx => by
      rw [(call_eq hx).2.2.1]; exact hr
    have hr₂' : ∀ {x}, isa.call s₂ = some x → armStack b ≤ x.sp.toNat := fun hx => by
      rw [(call_eq hx).2.2.1, ← hp.2.2.1]; exact hr
    cases hl : ns.lookup m with
    | some off =>
      have hm := mem_of_lookup hl
      have ho : off < 4096 := by have := hb _ hm; simp only [armStack] at this; omega
      rw [viaSlotsAt_call_some hl] at e₁ e₂
      obtain ⟨r₁, q₁, _, hc₁, fb₁, hr₁, rfl⟩ := Exec.callSlot_inv ho (hp.1 _ hm).1 e₁
      obtain ⟨r₂, q₂, _, hc₂, fb₂, hr₂, rfl⟩ := Exec.callSlot_inv ho (hp.2.1 _ hm).1 e₂
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      have hq := hp.call hc₁ hc₂
      obtain rfl := Exec.ofSlots_det hc hbb (hr₁' hc₁) fb₁ p₁ hq.1
      obtain rfl := Exec.ofSlots_det hc hbb (hr₂' hc₂) fb₂ p₂ hq.2.1
      rw [show slotAddr off s₁ = slotAddr off s₂ by unfold slotAddr; rw [hp.2.2.1], hp.2.2.2 _ hm,
        Exec.ofSlots₂ b ns hc hbb (hr₁' hc₁) fb₁ fb₂ hq p₁ p₂ h]
    | none =>
      rw [viaSlotsAt_call_none hl] at e₁ e₂
      cases e₁ with
      | call hc₁ fb₁ hr₁ =>
      cases e₂ with
      | call hc₂ fb₂ hr₂ =>
      rw [hc₁, Option.some.injEq] at hco₁
      rw [hc₂, Option.some.injEq] at hco₂
      subst hco₁ hco₂
      have hq := hp.call hc₁ hc₂
      obtain rfl := Exec.ofSlots_det hc hbb (hr₁' hc₁) fb₁ p₁ hq.1
      obtain rfl := Exec.ofSlots_det hc hbb (hr₂' hc₂) fb₂ p₂ hq.2.1
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact Exec.ofSlots₂ b ns hc hbb (hr₁' hc₁) fb₁ fb₂ hq p₁ p₂ h
  | .frame i b j, ns, hc, hb, s₁, s₂, s₁', s₂', t₁', t₂', t₁, t₂, hr, e₁, e₂, hp, o₁, o₂, h => by
    simp only [Code.icallFree] at hc
    cases o₁ with
    | frame hpo₁ p₁ hqo₁ =>
    cases o₂ with
    | frame hpo₂ p₂ hqo₂ =>
    cases e₁ with
    | frame hp₁ f₁ hq₁ =>
    cases e₂ with
    | frame hp₂ f₂ hq₂ =>
    rw [hp₁, Option.some.injEq] at hpo₁
    rw [hp₂, Option.some.injEq] at hpo₂
    subst hpo₁ hpo₂
    rw [armStack_frame hp₁] at hr
    have hb' := hb
    rw [SlotsFit, armStack_frame hp₁] at hb'
    have hbs : SlotsFit (shiftSlots (frameBytes i) ns) b := fun q hq => by
      obtain ⟨p, hp', rfl⟩ := shiftSlots_mem hq; have := hb' p hp'; simp only; omega
    obtain ⟨hk₁, hsp₁, -⟩ := push_facts hp₁
    obtain ⟨hk₂, hsp₂, -⟩ := push_facts hp₂
    have hr₁ : ∀ {x}, isa.push i s₁ = some x → armStack b ≤ x.sp.toNat := fun hx => by
      rw [(push_facts hx).2.1, sub_toNat' hk₁]; omega
    have hr₂ : ∀ {x}, isa.push i s₂ = some x → armStack b ≤ x.sp.toNat := fun hx => by
      rw [(push_facts hx).2.1, sub_toNat' hk₂, ← hp.2.2.1]; omega
    have hq := hp.push hp₁ hp₂
    obtain rfl := Exec.ofSlots_det hc hbs (hr₁ hp₁) f₁ p₁ hq.1
    obtain rfl := Exec.ofSlots_det hc hbs (hr₂ hp₂) f₂ p₂ hq.2.1
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨hA, h'⟩ := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
    have hB := Exec.prefix hc p₁ p₂ h'
    rw [hB] at h'
    have hC := List.append_cancel_left h'
    rw [List.append_assoc, List.append_assoc, hA, hC, Exec.ofSlots₂ b _ hc hbs (hr₁ hp₁) f₁ f₂ hq p₁ p₂ hB]
  | .icall .., _, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## Contracts -/

/-- `s` without its last `m` readable regions, the slots. -/
def narrowN (m : Nat) (s : State) : State := s.withRegions (s.rd.take (s.rd.length - m)) s.wr

/-- `k` from states that may also read the slots `ns` names, as their last
readable regions, which hold the functions' addresses, for runs that agree
on them. -/
def Contract.slots (ns : List (String × Nat)) (k : Contract isa) : Contract isa :=
  ⟨fun s => k.pre (narrowN ns.length s) ∧ SlotsAt ns s,
    fun s s' => k.post (narrowN ns.length s) (narrowN ns.length s'),
    fun s t => k.pub (narrowN ns.length s) (narrowN ns.length t) ∧ ∀ p ∈ ns, s.syms p.1 = t.syms p.1,
    k.retExt⟩

/-- The state that may read the regions `rd` and then the slots, without the slots. -/
@[simp] theorem narrowN_append (s : State) (rd rs wr : List Region) :
    narrowN rs.length (s.withRegions (rd ++ rs) wr) = s.withRegions rd wr := by
  simp only [narrowN, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr,
    List.length_append, Nat.add_sub_cancel, List.take_left']

/-- The run of `c` from the state without the slots, from the state with them. -/
theorem Exec.ofNarrowN {m : Nat} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c (narrowN m s) t s') : Exec isa c s t (s'.withRegions s.rd s.wr) := by
  have e' := Exec.widen e (rd := s.rd) (wr := s.wr)
    (Covers.append (Covers.of_mem fun r hr => List.take_subset _ _ hr) (Covers.refl _))
    (Covers.refl _)
  simpa only [narrowN, State.withRegions_withRegions, State.withRegions_self] using e'

theorem narrowN_after {m : Nat} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c (narrowN m s) t s') : narrowN m (s'.withRegions s.rd s.wr) = s' := by
  obtain ⟨hr, hw, -⟩ := Exec.rdwr e
  simp only [narrowN, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr] at hr hw ⊢
  rw [← hr, ← hw]; rfl

/-- What runs of `c` from states where `k.pre` holds reach, runs of `c` made
to call the functions `ns` names by their slots reach, from states that may
also read the slots. -/
theorem Exec.viaSlotsAt_ok {ns : List (String × Nat)} {c : Prog isa} {k : Contract isa}
    (hb : SlotsFit ns c) (hroom : ∀ s, k.pre s → armStack c ≤ s.sp.toNat)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s') :
    ∀ s, (Contract.slots ns k).pre s →
      ∃ t s', Exec isa (Code.viaSlotsAt ns c) s t s' ∧ abiPreserved s s' ∧ (Contract.slots ns k).post s s' :=
  fun s ⟨hp, hd⟩ => by
    obtain ⟨_, s', e, ha, hq⟩ := h _ hp
    obtain ⟨t', e'⟩ := Exec.toSlots (Exec.ofNarrowN e) (by simpa only [narrowN, State.withRegions_sp] using hroom _ hp) hb hd
    refine ⟨t', _, e', ha, ?_⟩
    show k.post (narrowN ns.length s) (narrowN ns.length (s'.withRegions s.rd s.wr))
    rw [narrowN_after e]; exact hq

/-- Code that leaks the same from states that `k` relates, made to call the
functions `ns` names by their slots, leaks the same from states that
`Contract.slots ns k` relates, if `k` relates only states with the same
`sp`. -/
theorem ConstantTime.viaSlotsAt {ns : List (String × Nat)} {c : Prog isa} {k : Contract isa}
    (hc : Code.icallFree c = true) (hb : SlotsFit ns c) (hroom : ∀ s, k.pre s → armStack c ≤ s.sp.toNat)
    (h : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : ∀ s t, k.pub s t → s.sp = t.sp) :
    ConstantTime isa (Contract.slots ns k).pre (Contract.slots ns k).pub (Code.viaSlotsAt ns c) :=
  fun s₁ s₂ _ _ _ _ ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩ ⟨hpub, hy⟩ e₁ e₂ => by
    have hr : armStack c ≤ s₁.sp.toNat := by simpa only [narrowN, State.withRegions_sp] using hroom _ hp₁
    obtain ⟨_, o₁⟩ := Exec.ofSlots₁ c ns hc hb hr e₁ hd₁
    obtain ⟨_, o₂⟩ := Exec.ofSlots₁ c ns hc hb
      (by simpa only [narrowN, State.withRegions_sp] using hroom _ hp₂) e₂ hd₂
    obtain ⟨_, _, f₁, -, -⟩ := h _ hp₁
    obtain ⟨_, _, f₂, -, -⟩ := h _ hp₂
    have ht := hct _ _ _ _ _ _ hp₁ hp₂ hpub f₁ f₂
    have d₁ := (Exec.det (Exec.ofNarrowN f₁) o₁).1
    have d₂ := (Exec.det (Exec.ofNarrowN f₂) o₂).1
    exact Exec.ofSlots₂ c ns hc hb hr e₁ e₂
      ⟨hd₁, hd₂, by simpa only [narrowN, State.withRegions_sp] using hsp _ _ hpub, hy⟩ o₁ o₂
      (d₁.symm.trans (ht.trans d₂))

/-- Code made to call functions by their slots has the stack it had. -/
theorem armStack_viaSlotsAt (ns : List (String × Nat)) (c : Prog isa) :
    armStack (Code.viaSlotsAt ns c) = armStack c := by
  induction c generalizing ns with
  | call m b ih =>
    cases hl : ns.lookup m with
    | some off =>
      rw [viaSlotsAt_call_some hl]
      simp only [callSlot, callReg, Code.icalls, armStack, ih, Nat.max_zero, Nat.zero_max]
    | none => rw [viaSlotsAt_call_none hl]; simp only [armStack, ih]
  | frame i b j ih =>
    cases i <;> simp only [Code.viaSlotsAt, armStack, ih]
  | _ => simp only [Code.viaSlotsAt, armStack, *]

end VG.Proof.Arm
