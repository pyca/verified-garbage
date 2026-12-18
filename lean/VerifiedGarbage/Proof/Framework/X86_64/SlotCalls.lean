module

public import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlots
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.LeaCall
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Code whose calls are made through slots instead (x86-64)

A function generic over the functions it calls directly is one function per
choice of them. Called through slots above its stack arguments instead
(`call qword ptr [rsp + disp]`), they are its caller's choice, and it is one
function (`ForwardSlots.lean`). `Slotted slots off c c'` says that `c'` is `c`
with some of its direct calls made through `slots`, wherever they are: in its
frames, and in the functions it calls. The slots are named by their offset
from `rsp` on entry, and `off` is how far `rsp` is below that.

The slots hold the addresses of their functions and nothing writes them, as
`c` writes only its regions and the stack below `rsp` (`Exec.stackFrame`):
so a run of `c` is one of `c'`, to the same state, whose leakage adds the
slots' addresses and their functions' (`Slotted.run`). What is verified of
`c` is then verified of `c'`, with the slots (`SlotVerified.of_slotted`), and
its callers give it (`Verified.forwardS`).
-/

@[expose] public section

namespace VG.X86_64

/-- The instruction of a call through the slot `[rsp + d]`. -/
abbrev slotCall (d : Nat) : Instr := .callm { base := .rsp, disp := (d : Int) }

/-- The slot `[rsp + d]`, as a memory operand. -/
abbrev slotOp (d : Nat) : MemOp := { base := .rsp, disp := (d : Int) }

open VG.Impl.ForwardCall.X86_64 (leaCall) in
/-- The call through the slot `[rsp + d]` by `r11`, of the function `n` whose
code is `b`: `mov r11, [rsp + d]; call r11`. -/
abbrev slotCallR (d : Nat) (n : String) (b : Prog isa) : Prog isa :=
  .seq (.block [.mov .r11 (.mem (slotOp d))]) (.icall (.callr .r11) n b (.block []))

/-- `c'` is `c`, which runs with `rsp` at `off` bytes below its value on
entry, with direct calls of `n` made through a slot `(j, n)` of `slots`, the
8 bytes at `j` from `rsp` on entry, and the names of calls of code that is
changed so changed. -/
inductive Slotted (slots : List (Nat × String)) : Nat → Prog isa → Prog isa → Prop
  | refl {off : Nat} (c : Prog isa) : Slotted slots off c c
  | slot {off j : Nat} {n : String} (b : Prog isa) :
      (j, n) ∈ slots → Slotted slots off (.call n b) (.icall (slotCall (off + j)) n b (.block []))
  /-- A call through the slot by `r11`, which reaches `b` with the address of
  `n` in `r11`, as a direct call of `n` whose code is `leaCall n b`. -/
  | slotR {off j : Nat} {n : String} (b : Prog isa) :
      (j, n) ∈ slots → Slotted slots off (.call n (VG.Impl.ForwardCall.X86_64.leaCall n b)) (slotCallR (off + j) n b)
  | seq {off : Nat} {a b a' b' : Prog isa} :
      Slotted slots off a a' → Slotted slots off b b' → Slotted slots off (.seq a b) (.seq a' b')
  | ite {off : Nat} {t e t' e' : Prog isa} (k : Cond) :
      Slotted slots off t t' → Slotted slots off e e' → Slotted slots off (.ite k t e) (.ite k t' e')
  | loop {off : Nat} {b b' : Prog isa} (k : Cond) :
      Slotted slots off b b' → Slotted slots off (.loop b k) (.loop b' k)
  | call {off : Nat} {b b' : Prog isa} (n n' : String) :
      Slotted slots (off + 8) b b' → Slotted slots off (.call n b) (.call n' b')
  | frame {off : Nat} {b b' : Prog isa} (i j : Instr) (h : Slotted slots (off + i.frameBytes) b b')
      (hi : i.dynFrame = false := by decide) : Slotted slots off (.frame i b j) (.frame i b' j)

/-! ## What the code with slots keeps -/

namespace Slotted

variable {slots : List (Nat × String)} {off : Nat} {c c' : Prog isa}

theorem depth (h : Slotted slots off c c') : c'.x86_64Depth = c.x86_64Depth := by
  induction h with
  | refl => rfl
  | slot => simp [Code.x86_64Depth]
  | slotR => simp [Code.x86_64Depth, VG.Impl.ForwardCall.X86_64.leaCall]
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [Code.x86_64Depth, iha, ihb]
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => simp only [Code.x86_64Depth, ih]

theorem all {p : Instr → Bool} (hp : ∀ d, p (slotCall d) = true) (h : Slotted slots off c c')
    (hc : c.all p = true)
    (hpR : (∀ d, p (.mov .r11 (.mem (slotOp d))) = true) ∧ p (.callr .r11) = true := by exact ⟨fun _ => rfl, rfl⟩) :
    c'.all p = true := by
  induction h with
  | refl => exact hc
  | slot => simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hp _, hc⟩, by simp⟩
  | slotR =>
    simp only [Code.all, VG.Impl.ForwardCall.X86_64.leaCall, Bool.and_eq_true] at hc ⊢
    simp [hpR.1, hpR.2, hc.2]
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.all] at hc ⊢; exact ih hc
  | frame _ _ _ _ ih => simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

theorem allInstrs {p : Instr → Bool} (hp : ∀ d, p (slotCall d) = true) (h : Slotted slots off c c')
    (hc : c.allInstrs p = true)
    (hpR : (∀ d, p (.mov .r11 (.mem (slotOp d))) = true) ∧ p (.callr .r11) = true := by exact ⟨fun _ => rfl, rfl⟩) :
    c'.allInstrs p = true := by
  induction h with
  | refl => exact hc
  | slot => simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hp _, hc⟩, by simp⟩
  | slotR =>
    simp only [Code.allInstrs, VG.Impl.ForwardCall.X86_64.leaCall, Bool.and_eq_true] at hc ⊢
    simp [hpR.1, hpR.2, hc.2]
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.allInstrs] at hc ⊢; exact ih hc
  | frame _ _ _ _ ih =>
    simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

/-- Where `c` calls nothing indirectly, `c'` calls only the slots' functions so. -/
theorem inames (h : Slotted slots off c c') (hc : UpperLock.inames c = []) :
    ∀ n ∈ UpperLock.inames c', n ∈ slots.map (·.2) := by
  induction h with
  | refl => simp [hc]
  | slot b hm =>
    simp only [UpperLock.inames] at hc ⊢
    intro n hn
    simp only [hc, List.append_nil, List.mem_singleton] at hn
    subst hn
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  | slotR b hm =>
    simp only [UpperLock.inames, VG.Impl.ForwardCall.X86_64.leaCall, List.nil_append] at hc ⊢
    intro n hn
    simp only [hc, List.append_nil, List.mem_singleton] at hn
    subst hn
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hc
    simp only [UpperLock.inames, List.mem_append]
    exact fun n hn => hn.elim (iha hc.1 n) (ihb hc.2 n)
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => exact ih hc

end Slotted

/-! ## The slots, while the code runs -/

/-- `s` runs with `rsp` at `off` below `sp`, and each slot holds its function's
address, may be read, and is none of what `s` may write nor of the `D` bytes
below `sp`. -/
structure SlotInv (slots : List (Nat × String)) (sp : Addr) (D off : Nat) (s : State) : Prop where
  rsp : s.gpr .rsp = sp - BitVec.ofNat 64 off
  ld : ∀ p ∈ slots, s.load64 (sp + BitVec.ofNat 64 p.1) = some (s.syms p.2)
  wr : ∀ p ∈ slots, ∀ r ∈ s.wr, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint r
  below : ∀ p ∈ slots, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (below sp D)

namespace SlotInv

variable {slots : List (Nat × String)} {sp : Addr} {D off : Nat} {s s' : State}

/-- A slot is none of the `n` bytes below `rsp`. -/
theorem belowSp (h : SlotInv slots sp D off s) {n : Nat} (hn : n + off ≤ D) (hD : D < 2 ^ 64) :
    ∀ p ∈ slots, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (VG.X86_64.below (s.gpr .rsp) n) := fun p hp =>
  (Region.Disjoint.sub_left (h.below p hp).symm fun x hx =>
    below_sub (sp := sp) (a := n + off) (b := D) hn hD x (by
      rw [h.rsp] at hx; exact below_below sp off n x hx)).symm

/-- A slot holds what it did past changes elsewhere. -/
theorem load (h : SlotInv slots sp D off s) (hf : Frame (s.wr ++ [VG.X86_64.below (s.gpr .rsp) (D - off)]) s.mem s'.mem)
    (ho : off ≤ D) (hD : D < 2 ^ 64) (hs : s'.syms = s.syms) (hin : Covers (s.rd ++ s.wr) (s'.rd ++ s'.wr)) :
    ∀ p ∈ slots, s'.load64 (sp + BitVec.ofNat 64 p.1) = some (s'.syms p.2) := fun p hp => by
  have hl := h.ld p hp
  simp only [State.load64] at hl ⊢
  split at hl <;> [skip; cases hl]
  rename_i hi
  rw [ite_eq_left (hin _ _ hi), hs, ← hl]
  congr 1
  refine hf.readW (r := ⟨sp + BitVec.ofNat 64 p.1, 8⟩) (Region.contains_self _ 8) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact h.wr p hp r hr
  · rw [List.mem_singleton.mp hr]
    exact h.belowSp (by omega) hD p hp

/-- Code keeps it. -/
theorem of_exec (h : SlotInv slots sp D off s) {c : Prog isa} (hc : SpSafe c) {t : List Leak}
    (he : Exec isa c s t s') (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) : SlotInv slots sp D off s' := by
  obtain ⟨hr, hw⟩ := Exec.rdwr he
  refine ⟨(Exec.rsp hc he).trans h.rsp, h.load ?_ (by omega) hD (Exec.syms he) ?_, by rw [hw]; exact h.wr, h.below⟩
  · exact Frame.below_mono (Exec.stackFrame hc he (by omega)) (by omega) (by omega)
  · rw [hr, hw]; exact fun _ _ h => h

/-- A call's entry. -/
theorem callEntry (h : SlotInv slots sp D off s) (hd : off + 8 ≤ D) (hD : D < 2 ^ 64) :
    SlotInv slots sp D (off + 8) s.callEntry := by
  refine ⟨?_, h.load ?_ (by omega) hD rfl fun _ _ h => h, h.wr, h.below⟩
  · rw [State.callEntry_rsp, h.rsp, BitVec.ofNat_add, BitVec.sub_sub]; rfl
  · exact Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
      (below_call _ (by omega) (by omega))

/-- A frame's push. -/
theorem push (h : SlotInv slots sp D off s) {i : Instr} (hi : i.dynFrame = false) (hp : isa.push i s = some s') (hd : off + i.frameBytes ≤ D)
    (hD : D < 2 ^ 64) : SlotInv slots sp D (off + i.frameBytes) s' := by
  obtain ⟨e, w, -, f⟩ := push_frame hi hp
  have hsub : Region.Sub (VG.X86_64.below (s.gpr .rsp) i.frameBytes) (VG.X86_64.below (s.gpr .rsp) (D - off)) :=
    below_sub (by omega) (by omega)
  refine ⟨by rw [e, h.rsp, BitVec.ofNat_add, BitVec.sub_sub], h.load ?_ (by omega) hD (push_syms hp) ?_, ?_, h.below⟩
  · exact Frame.sub f fun r hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hr]; exact hsub⟩
  · obtain ⟨hr, -⟩ := push_eqS hi hp
    rw [hr, w]
    exact fun _ _ ⟨r, hr, hc⟩ => ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩
  · intro p hp' r hr
    rw [w] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (h.belowSp (n := i.frameBytes) (by omega) hD p hp').sub_right (frameWr_sub _ _)
    · exact h.wr p hp' r hr

end SlotInv

/-! ## The runs -/

/-- A body's leakage between that of an entry and that of an exit, whose
numbers of addresses two runs agree on. -/
theorem leak_mid {a₁ a₂ b₁ b₂ t₁ t₂ r₁ r₂ : List Leak} (ha : a₁.length = a₂.length) (hb : b₁.length = b₂.length)
    (ht : t₁ ++ (b₁ ++ r₁) = t₂ ++ (b₂ ++ r₂) → t₁ = t₂)
    (h : a₁ ++ t₁ ++ b₁ ++ r₁ = a₂ ++ t₂ ++ b₂ ++ r₂) :
    a₁ = a₂ ∧ t₁ = t₂ ∧ b₁ = b₂ ∧ a₁ ++ t₁ ++ b₁ = a₂ ++ t₂ ++ b₂ := by
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h'⟩ := List.append_inj h ha
  obtain rfl := ht h'
  obtain ⟨rfl, -⟩ := List.append_inj (List.append_cancel_left h') hb
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Two runs of code that calls nothing indirectly leak the same if what they
leak starts the same. -/
theorem Exec.prefix {c : Prog isa} (hc : UpperLock.inames c = []) {s₁ s₂ s₁' s₂' : State} {t₁ t₂ r₁ r₂ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') (h : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ r₁ r₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact List.append_inj_left h ((execBlock_length h₁).trans (execBlock_length h₂).symm)
  | seq _ _ ih₁ ih₂ =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hc.1 f₁ h
      rw [ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ f => simp at h
  | iteF _ _ ih =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hc
    cases e₂ with
    | iteT _ f => simp at h
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.2 f h]
  | loopExit _ _ ih =>
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      rw [ih hc f h]
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih hc f h
      simp at h
  | loopNext _ _ _ ih₁ ih₂ =>
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hc f h
      simp at h
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hc f h
      have h := List.append_cancel_left h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      rw [ih₂ hc f' h]
  | call _ _ _ ih =>
    cases e₂ with
    | call _ f _ =>
      exact (leak_mid (by simp only [List.length_map]; rfl) (by simp only [List.length_map]; rfl) (ih hc f) h).2.2.2
  | frame _ _ _ ih =>
    cases e₂ with
    | frame _ f _ =>
      exact (leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
        (by simp only [List.length_map]; exact addrs_length _ _ _) (ih hc f) h).2.2.2
  | icall | icallNext => simp [UpperLock.inames] at hc

/-- The address a slot's call reads. -/
theorem ea_slot {s : State} {sp : Addr} {off j : Nat} (h : s.gpr .rsp = sp - BitVec.ofNat 64 off) :
    s.ea { base := .rsp, disp := ((off + j : Nat) : Int) } = sp + BitVec.ofNat 64 j := by
  simp only [State.ea, h, ofInt_natCast]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

namespace Slotted

variable {slots : List (Nat × String)} {sp : Addr} {D : Nat}

/-- A run of a call is one of the call through its slot, with the slot's
address and its function's in its leakage. -/
theorem slot_run {off j : Nat} {n : String} {b : Prog isa} {s s' : State} {t : List Leak}
    (i : SlotInv slots sp D off s) (hm : (j, n) ∈ slots) (e : Exec isa (.call n b) s t s') :
    Exec isa (.icall (slotCall (off + j)) n b (.block [])) s
      (.addr (sp + BitVec.ofNat 64 j) :: .addr (s.syms n) :: t) s' := by
  cases e with
  | call hc hb hr =>
    have hl := i.ld _ hm
    have hi : isa.icall (slotCall (off + j)) s = some (isa.fnAddr s n) := by
      show s.load64 (s.ea _) = some (s.syms n)
      rw [ea_slot i.rsp]
      exact hl
    have := Exec.icall (next := .block []) hi hc hb hr
    simp only [isa, addrs, ea_slot i.rsp, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at this ⊢
    exact this

theorem callEntry_setReg11 (s : State) (v : BitVec 64) :
    (s.setReg .r11 v).callEntry = s.callEntry.setReg .r11 v := by
  simp only [State.callEntry, State.setReg, State.mk.injEq, reduceCtorEq, ↓reduceIte, and_true]
  funext r
  by_cases e : r = .rsp
  · subst e; simp
  · by_cases e' : r = .r11
    · subst e'; simp
    · simp [e, e']

theorem execBlock_mov11 {m : MemOp} {s : State} {v : BitVec 64} (h : s.load64 (s.ea m) = some v) :
    execBlock isa [.mov .r11 (.mem m)] s = some (s.setReg .r11 v, [.addr (s.ea m)]) := by
  have e : exec (.mov .r11 (.mem m)) s = some (s.setReg .r11 v) := by
    show (readSrc s (.mem m)).map _ = _
    simp only [readSrc, h, Option.map_some]
  simp only [execBlock, e, Option.map_some]
  rfl

/-- The slot of `n` holds its address. -/
theorem slotR_load {off j : Nat} {n : String} {s : State} (i : SlotInv slots sp D off s) (hm : (j, n) ∈ slots) :
    s.load64 (s.ea (slotOp (off + j))) = some (s.syms n) := by
  have hea : s.ea (slotOp (off + j)) = sp + BitVec.ofNat 64 j := ea_slot i.rsp
  rw [hea]
  exact i.ld (j, n) hm

open VG.Impl.ForwardCall.X86_64 (leaCall) in
/-- A run of a call of `n` whose code is `leaCall n b` is one of the call
through its slot by `r11`, with the slot's address and its function's in its
leakage: `mov r11, [slot]` leaves the address of `n` in `r11`, as `lea r11,
[rip + n]` does after the call's push, which reads neither. -/
theorem slotR_run {off j : Nat} {n : String} {b : Prog isa} {s s' : State} {t : List Leak}
    (i : SlotInv slots sp D off s) (hm : (j, n) ∈ slots) (e : Exec isa (.call n (leaCall n b)) s t s') :
    Exec isa (slotCallR (off + j) n b) s (.addr (sp + BitVec.ofNat 64 j) :: .addr (s.syms n) :: t) s' := by
  cases e with
  | call hc hb hr =>
    rename_i s₁ s₂ t₀
    obtain rfl : s₁ = s.callEntry := (Option.some.inj ((call_callEntry s).symm.trans hc)).symm
    have he : (s.setReg .r11 (s.syms n)).callEntry = leaState n s.callEntry := callEntry_setReg11 s (s.syms n)
    have hb' : Exec isa b (s.setReg .r11 (s.syms n)).callEntry t₀ s₂ := he ▸ exec_leaCall_iff.mp hb
    have hr' : isa.ret (s.setReg .r11 (s.syms n)).callEntry s₂ = some s' :=
      (congrArg (fun x => isa.ret x s₂) he).trans (((Scr.setReg11 s.callEntry _).ret s₂).trans hr)
    have hi : isa.icall (.callr .r11) (s.setReg .r11 (s.syms n)) =
        some (isa.fnAddr (s.setReg .r11 (s.syms n)) n) := rfl
    have hx := Exec.icall (next := .block []) hi (call_callEntry _) hb' hr'
    have hea : s.ea (slotOp (off + j)) = sp + BitVec.ofNat 64 j := ea_slot i.rsp
    have hy := Exec.seq (.block (execBlock_mov11 (slotR_load i hm))) hx
    have hca : isa.callAddrs (s.setReg .r11 (s.syms n)) = isa.callAddrs s := rfl
    have had : isa.addrs (.callr .r11) (s.setReg .r11 (s.syms n)) = [] := rfl
    have hfn : isa.fnAddr (s.setReg .r11 (s.syms n)) n = s.syms n := rfl
    rw [hea, hca, had, hfn] at hy
    simpa only [List.map_nil, List.nil_append, List.singleton_append] using hy

/-- Two runs of `c` that leak the same are two runs of `c'` that leak the
same, to the same states. -/
theorem run₂ {off : Nat} {c c' : Prog isa} (h : Slotted slots off c c') (hc : SpSafe c)
    (hn : UpperLock.inames c = []) (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ r₁ r₂ : List Leak} (i₁ : SlotInv slots sp D off s₁) (i₂ : SlotInv slots sp D off s₂)
    (hs : ∀ p ∈ slots, s₁.syms p.2 = s₂.syms p.2) (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂')
    (ht : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ ∧ ∃ u, Exec isa c' s₁ u s₁' ∧ Exec isa c' s₂ u s₂' := by
  induction h generalizing s₁ s₂ s₁' s₂' t₁ t₂ r₁ r₂ with
  | refl c =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    exact ⟨rfl, _, e₁, e₂⟩
  | slot b hm =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    refine ⟨rfl, _, slot_run i₁ hm e₁, ?_⟩
    rw [hs _ hm]
    exact slot_run i₂ hm e₂
  | slotR b hm =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    refine ⟨rfl, _, slotR_run i₁ hm e₁, ?_⟩
    rw [hs _ hm]
    exact slotR_run i₂ hm e₂
  | seq _ _ iha ihb =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hn
    simp only [Code.x86_64Depth] at hd
    have hca : SpSafe _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : SpSafe _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    simp only [List.append_assoc] at ht
    obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega) i₁ i₂ hs f₁ f₂ ht
    obtain ⟨rfl, v, b₁, b₂⟩ := ihb hcb hn.2 (by omega) (i₁.of_exec hca f₁ (by omega) hD)
      (i₂.of_exec hca f₂ (by omega) hD) (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) g₁ g₂
      (List.append_cancel_left ht)
    exact ⟨rfl, _, .seq a₁ b₁, .seq a₂ b₂⟩
  | ite k _ _ iha ihb =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hn
    simp only [Code.x86_64Depth] at hd
    have hca : SpSafe _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : SpSafe _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | iteT k₁ f₁ =>
      cases e₂ with
      | iteT k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega) i₁ i₂ hs f₁ f₂ ht
        exact ⟨rfl, _, .iteT k₁ a₁, .iteT k₂ a₂⟩
      | iteF => simp at ht
    | iteF k₁ f₁ =>
      cases e₂ with
      | iteT => simp at ht
      | iteF k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ihb hcb hn.2 (by omega) i₁ i₂ hs f₁ f₂ ht
        exact ⟨rfl, _, .iteF k₁ a₁, .iteF k₂ a₂⟩
  | @loop off b b' k _ ih =>
    have hcb : SpSafe b := hc
    generalize e : (Code.loop b k : Prog isa) = L at e₁
    induction e₁ generalizing s₂ t₂ r₁ r₂ with
    | block | seq | iteT | iteF | call | frame | icall | icallNext => cases e
    | loopExit f₁ k₁ _ =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hn hd i₁ i₂ hs f₁ f₂ ht
        exact ⟨rfl, _, .loopExit a₁ k₁, .loopExit a₂ k₂⟩
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hn hd i₁ i₂ hs f₁ f₂ ht
        simp at ht
    | loopNext f₁ k₁ g₁ _ ihn =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hn hd i₁ i₂ hs f₁ f₂ ht
        simp at ht
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hn hd i₁ i₂ hs f₁ f₂ ht
        have ht := List.append_cancel_left ht
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, v, b₁, b₂⟩ := ihn (i₁.of_exec hcb f₁ hd hD) (i₂.of_exec hcb f₂ hd hD)
          (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) g₂ ht rfl
        exact ⟨rfl, _, .loopNext a₁ k₁ b₁, .loopNext a₂ k₂ b₂⟩
  | call n n' _ ih =>
    simp only [Code.x86_64Depth] at hd
    cases e₁ with
    | @call _ _ _ _ _ _ _ c₁ f₁ q₁ =>
    cases e₂ with
    | @call _ _ _ _ _ _ _ c₂ f₂ q₂ =>
    obtain rfl := Option.some.inj ((call_callEntry s₁).symm.trans c₁)
    obtain rfl := Option.some.inj ((call_callEntry s₂).symm.trans c₂)
    have j₁ := i₁.callEntry (by omega) hD
    have j₂ := i₂.callEntry (by omega) hD
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; rfl) (by simp only [List.length_map]; rfl)
      (fun h => (ih hc hn (by omega) j₁ j₂ hs f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hc hn (by omega) j₁ j₂ hs f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .call c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .call c₂ a₂ q₂
  | @frame off b b' i j _ hi ih =>
    simp only [Code.x86_64Depth] at hd
    have hcb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    cases e₁ with
    | frame c₁ f₁ q₁ =>
    cases e₂ with
    | frame c₂ f₂ q₂ =>
    have j₁ := i₁.push hi c₁ (by omega) hD
    have j₂ := i₂.push hi c₂ (by omega) hD
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (push_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (push_syms c₂) p.2).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
      (by simp only [List.length_map]; exact addrs_length _ _ _)
      (fun h => (ih hcb hn (by omega) j₁ j₂ hs' f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hcb hn (by omega) j₁ j₂ hs' f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .frame c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .frame c₂ a₂ q₂

end Slotted

/-! ## What is verified of it -/

/-- The slots of `slotsOf`, by their offsets. -/
def slotOffs (m : Nat) (fns : List String) : List (Nat × String) := fns.zipIdx.map fun p => (8 * (m + 1 + p.2), p.1)

/-- What is verified of `c` is verified, with the slots, of `c'`, which calls
the functions `fns` through them. -/
theorem SlotVerified.of_slotted {c c' : Prog isa} {K : Contract isa} {m : Nat} {fns : List String} {D : Nat}
    (h : Slotted (slotOffs m fns) 0 c c') (hc : SpSafe c) (hn : UpperLock.inames c = [])
    (hd : c.x86_64Depth ≤ D) (hm : D + 8 * (m + 1 + fns.length) ≤ 2 ^ 64)
    (hcor : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hct : ConstantTime isa K.pre K.pub c)
    (hrsp : ∀ s₁ s₂, K.pre s₁ → K.pre s₂ → K.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp) :
    SlotVerified c' K m fns := by
  have hD : D < 2 ^ 64 := by omega
  have inv : ∀ s, (K.withSlots m fns).pre s → SlotInv (slotOffs m fns) (s.gpr .rsp) D 0 s := fun s hs => by
    have hm' : ∀ p ∈ slotOffs m fns, 8 * (m + 1) ≤ p.1 ∧ p.1 + 8 ≤ 8 * (m + 1 + fns.length) ∧
        ((p.1 : Int), p.2) ∈ slotsOf m fns := fun p hp => by
      obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp
      have := (List.mem_zipIdx hi).2.1
      refine ⟨by dsimp only; omega, by dsimp only; omega, List.mem_map.mpr ⟨_, hi, rfl⟩⟩
    refine ⟨by simp, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · have := (hs.2.2 _ (hm' p hp).2.2).1
      rwa [ofInt_natCast] at this
    · have := (hs.2.2 _ (hm' p hp).2.2).2
      rwa [ofInt_natCast] at this
    · exact Offset.disjoint_below _ (by have := (hm' p hp).2.1; omega)
  have hrun : ∀ s, (K.withSlots m fns).pre s → ∃ t b, Exec isa c s t (b.withRegions s.rd s.wr) ∧
      Exec isa c (dropSlot s) t b ∧ abiPreserved (dropSlot s) b ∧ K.post (dropSlot s) b := fun s hs =>
    let ⟨t, b, he, ha, hp⟩ := hcor _ hs.2.1
    ⟨t, b, exec_of_dropSlot he, he, ha, hp⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_⟩
  · obtain ⟨t, b, hw, he, ha, hp⟩ := hrun s hs
    obtain ⟨-, u, f, -⟩ := h.run₂ hc hn hd hD (inv s hs) (inv s hs) (fun _ _ => rfl) hw hw rfl (r₁ := []) (r₂ := [])
    refine ⟨u, _, f, ha, ?_⟩
    have hb := Exec.rdwr he
    show K.post (dropSlot s) (dropSlot (b.withRegions s.rd s.wr))
    rw [dropSlot_withRegions hb.1 hb.2]
    exact hp
  · obtain ⟨u₁, b₁, w₁, f₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, b₂, w₂, f₂, -⟩ := hrun s₂ h₂
    have hu := hct _ _ _ _ _ _ h₁.2.1 h₂.2.1 hp.1 f₁ f₂
    have hr : s₁.gpr .rsp = s₂.gpr .rsp :=
      hrsp (dropSlot s₁) (dropSlot s₂) h₁.2.1 h₂.2.1 hp.1
    have i₂ := inv s₂ h₂
    rw [← hr] at i₂
    obtain ⟨-, u, g₁, g₂⟩ := h.run₂ hc hn hd hD (inv s₁ h₁) i₂ (fun p hp' => hp.2 _ (by
      obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp'
      exact List.fst_mem_of_mem_zipIdx hi)) w₁ w₂ (r₁ := []) (r₂ := []) (by rw [hu])
    rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1]

/-! ## Its callers, with their cleanup -/

open VG.Impl.ForwardCall.X86_64 in
/-- The blocks of `forwardS` have no vector instruction and load no MXCSR. -/
theorem forwardS_side {k bytes m : Nat} {fns : List String} {name : String} {c : Prog isa}
    (h : c.allInstrs (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true) :
    (forwardS bytes m fns name c).allInstrs (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true := by
  have hc : (copies bytes m).all (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]
  have hs : ∀ j, (storeAddrs j fns).all (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true := by
    induction fns with
    | nil => intro j; rfl
    | cons n ns ih =>
      intro j
      simp only [storeAddrs, List.all_append, ih, Bool.and_true]
      simp [storeAddr, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]
  rw [Code.allInstrs_eq] at h ⊢
  simp only [forwardS, instrs, List.all_append, List.all_cons, List.all_nil, hc, hs, h, Bool.and_true]
  simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open Scrub VG.Impl.Scrub.X86_64 VG.Impl.ForwardCall.X86_64 in
/-- `c'`, which is `c` with the functions `x :: xs` called through slots
(`Slotted`), called by `forwardS` with their addresses, and the cleanup of its
whole stack after it: what is verified of `c` is verified of it, with the
addresses public, and it returns without secret residue. -/
theorem verifiedScrubbedSlotted {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs (nStack sig) (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb (stack + bytes + 8) (forwardS bytes (nStack sig) (x :: xs) name c') (lm := lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb := by
  subst hrb
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hslot : SlotVerified c' (sig.contract abi pre post wa stack leak) (nStack sig) (x :: xs) :=
    SlotVerified.of_slotted hc (SpSafe.of_all hsp) hn hd (by omega) h.1 h.2.1
      fun s₁ s₂ _ _ hp => ((pubL_args hk).mp hp).1.1.1
  have hi' : c'.allInstrs (fun i => decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) = true :=
    hc.allInstrs (fun _ => by simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]) hi
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (forwardS_side (bytes := bytes) (m := nStack sig)
    (fns := x :: xs) (name := name) hi')
  refine verifiedScrubbedAllFns v (Verified.forwardSP hslot hk hb hst hsp' (by rw [hc.depth]; exact hd) hpre hpost
    (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) hsat hleak)
    (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut)) (forwardS_spSafe hsp') ?_ hlv (mxSame_of_noLoad hmx) ?_ rfl hl
  · simp only [forwardS, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    omega
  · intro n hn'
    have := hc.inames hn n (by simpa [forwardS, UpperLock.inames] using hn')
    simpa [slotOffs, List.mem_map, Function.comp_def] using this

open Scrub VG.Impl.Scrub.X86_64 VG.Impl.ForwardCall.X86_64 in
/-- `verifiedScrubbedSlotted` in a frame that saves `rbp` and copies the stack
arguments (`Impl.Save.X86_64.withSaveArgs`), `b + 8` bytes more of stack. -/
theorem verifiedScrubbedSlottedA {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa} (v : VecLevel) {rb b : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs (nStack sig) (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hbA : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hst : stack + bytes + 8 + b + 16 ≤ 2 ^ 64)
    (hpre : PreLocalA sig pre) (hpost : PostLocalP sig pre post)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + b + 8) leak).pre s)
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target
      (Impl.Save.X86_64.withSaveArgs b (nStack sig) (scrubAll v rb (stack + bytes + 8) (forwardS bytes (nStack sig) (x :: xs) name c') lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + b + 8) leak) rb := by
  have hsat₀ : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s :=
    sat_anti (by omega) hsat
  have h₀ := verifiedScrubbedSlotted (lm := lm) (name := name) v h hc hsp hside hk hb (by omega)
    (fun vs m₁ m₂ hl hb hls hp => hpre vs m₁ m₂ hl hb hls hp)
    hpost hpostOut hsat₀
    (fun f hf vs m₁ m₂ hl hp hb hls => by
      subst hf
      have e := Sig.lists_eq_of_agree 64 hls
      exact (hleak vs m₂ m₁ hl hp (fun b hb' a ha => (hb b hb' a ha).symm)
        (fun r hr a ha => (hls r (e ▸ hr) a ha).symm)).symm) hrb hl
  subst hrb
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, -⟩, hn⟩ := hside
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  refine VerifiedScrubbed.saveArgsFns h₀ hk hm hbA (scrubKs_spSafe (forwardS_spSafe hsp'))
    (scrubKs_depth_of (by simp only [forwardS, Code.x86_64Depth, hc.depth, Instr.frameBytes]; omega) hl'.1.1.2)
    hpre hpost (postOut_of_local_pre ScrubAbi.plain hpostOut) hleak ?_ hsat (by omega)
  intro n hn'
  unfold scrubAll at hn'
  rw [scrubKs_inames_eq] at hn'
  have := hc.inames hn n (by simpa [forwardS, UpperLock.inames] using hn')
  simpa [slotOffs, List.mem_map, Function.comp_def] using this

end

/-- A contract's precondition, with less of the stack. -/
theorem _root_.VG.Sig.contract_pre_stack {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {n n' : Nat} (hk : 6 ≤ (sig.words abi.ptrBits).length) (hn : n ≤ n') {s : State}
    (h : (sig.contract abi pre post wa n' leak).pre s) : (sig.contract abi pre post wa n leak).pre s := by
  rw [pre_args hk] at h ⊢
  obtain ⟨⟨hs, hwf⟩, hr, hw, hpw, hd, hb, ht⟩ := h
  refine ⟨⟨?_, hwf⟩, hr, hw, hpw, ?_, hb, ht⟩
  · right; rcases hs with hs | hs <;> omega
  · intro r hr a ha
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hd _ (List.mem_cons_self ..) a ha
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [stackBelow] at hr
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hr
        subst hr
        have hn0 : 0 < n' := by omega
        refine (hd (below (s.gpr .rsp) n') (List.mem_cons_of_mem _ (by rw [stackBelow_pos _ hn0]; simp)) a ha).sub_left
          (below_sub hn (by rcases hs with hs | hs <;> omega))

end VG.X86_64
