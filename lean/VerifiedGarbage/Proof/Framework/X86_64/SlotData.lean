module

public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Code whose constants and calls are read from slots (x86-64)

`SlotCalls.lean` makes some of the direct calls of code `c` calls through
slots above its return address, which its caller fills (`Slotted`). Here the
code may also read constants from slots there: `SlottedD slots ds off c c'`
says that `c'` is `c` with some calls of `slots`' functions made through
their slots (`call qword ptr [rsp + o]`), and some instructions that set a
register to a constant (`movabs r, v`; `mov r32, v`) replaced by the load
of a data slot `(j, v)` of `ds`, the 8 bytes at `j` above `rsp` on entry,
which holds that constant (`mov r, [rsp + o]`, `InstrD`). So one function
serves callers that differ in those constants and functions.

The slots hold their values and nothing writes them (`SlotInvD`), so two runs
of `c` that leak the same are two runs of `c'`, to the same states, that leak
the same (`SlottedD.run₂`): the slots' addresses, which `c'` adds to the
leakage, are the same in both. The code may call other functions indirectly
(a table's), if the two runs agree on their addresses (`Exec.prefixS`).
-/

@[expose] public section

namespace VG.X86_64

/-- `i'` is `i`, or, for an instruction setting a register other than `rsp`
to a constant, the load of a data slot `(j, v)` holding it, which `rsp` is
`off` bytes below the address on entry of. -/
inductive InstrD (ds : List (Nat × BitVec 64)) (off : Nat) : Instr → Instr → Prop
  | refl (i : Instr) : InstrD ds off i i
  | imm64 {j : Nat} {r : Reg} {v : BitVec 64} : (j, v) ∈ ds → r ≠ .rsp →
      InstrD ds off (.movImm64 r v) (.mov r (.mem (slotOp (off + j))))
  | imm32 {j : Nat} {r : Reg} {v : BitVec 32} : (j, v.setWidth 64) ∈ ds → r ≠ .rsp →
      InstrD ds off (.mov32 r (.imm v)) (.mov r (.mem (slotOp (off + j))))

/-- `c'` is `c`, which runs with `rsp` at `off` bytes below its value on
entry, with direct calls of `n` made through a slot `(j, n)` of `slots`, and
constants read from the data slots `ds` (`InstrD`). -/
inductive SlottedD (slots : List (Nat × String)) (ds : List (Nat × BitVec 64)) : Nat → Prog isa → Prog isa → Prop
  | refl {off : Nat} (c : Prog isa) : SlottedD slots ds off c c
  | slot {off j : Nat} {n : String} (b : Prog isa) :
      (j, n) ∈ slots → SlottedD slots ds off (.call n b) (.icall (slotCall (off + j)) n b (.block []))
  | block {off : Nat} {is is' : List Instr} :
      List.Forall₂ (InstrD ds off) is is' → SlottedD slots ds off (.block is) (.block is')
  | seq {off : Nat} {a b a' b' : Prog isa} :
      SlottedD slots ds off a a' → SlottedD slots ds off b b' → SlottedD slots ds off (.seq a b) (.seq a' b')
  | ite {off : Nat} {t e t' e' : Prog isa} (k : Cond) :
      SlottedD slots ds off t t' → SlottedD slots ds off e e' → SlottedD slots ds off (.ite k t e) (.ite k t' e')
  | loop {off : Nat} {b b' : Prog isa} (k : Cond) :
      SlottedD slots ds off b b' → SlottedD slots ds off (.loop b k) (.loop b' k)
  | call {off : Nat} {b b' : Prog isa} (n n' : String) :
      SlottedD slots ds (off + 8) b b' → SlottedD slots ds off (.call n b) (.call n' b')
  | frame {off : Nat} {b b' : Prog isa} (i j : Instr) (h : SlottedD slots ds (off + i.frameBytes) b b')
      (hi : i.dynFrame = false := by decide) : SlottedD slots ds off (.frame i b j) (.frame i b' j)

/-! ## What the code with slots keeps -/

namespace InstrD

variable {ds : List (Nat × BitVec 64)} {off : Nat} {i i' : Instr}

theorem prop {p : Instr → Bool} (hp : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true)
    (h : InstrD ds off i i') (hi : p i = true) : p i' = true := by
  cases h with
  | refl => exact hi
  | imm64 _ hr => exact hp _ _ hr
  | imm32 _ hr => exact hp _ _ hr

theorem forall₂_all {p : Instr → Bool} (hp : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true)
    {is is' : List Instr} (h : List.Forall₂ (InstrD ds off) is is') (hi : is.all p = true) : is'.all p = true := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hi ⊢
    exact ⟨hx.prop hp hi.1, ih hi.2⟩

theorem forall₂_rec {p : Instr → Bool} (hp : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true)
    {is is' : List Instr} (h : List.Forall₂ (InstrD ds off) is is')
    (hi : List.rec (motive := fun _ => Bool) true (fun i _ ih => p i && ih) is = true) :
    List.rec (motive := fun _ => Bool) true (fun i _ ih => p i && ih) is' = true := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [Bool.and_eq_true] at hi ⊢
    exact ⟨hx.prop hp hi.1, ih hi.2⟩

end InstrD

namespace SlottedD

variable {slots : List (Nat × String)} {ds : List (Nat × BitVec 64)} {off : Nat} {c c' : Prog isa}

theorem depth (h : SlottedD slots ds off c c') : c'.x86_64Depth = c.x86_64Depth := by
  induction h with
  | refl => rfl
  | slot => simp [Code.x86_64Depth]
  | block => simp [Code.x86_64Depth]
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [Code.x86_64Depth, iha, ihb]
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => simp only [Code.x86_64Depth, ih]

theorem all {p : Instr → Bool} (hp : ∀ d, p (slotCall d) = true)
    (hpD : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true) (h : SlottedD slots ds off c c')
    (hc : c.all p = true) : c'.all p = true := by
  induction h with
  | refl => exact hc
  | slot => simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hp _, hc⟩, by simp⟩
  | block hf => exact InstrD.forall₂_all hpD hf hc
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.all] at hc ⊢; exact ih hc
  | frame _ _ _ _ ih => simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

theorem allInstrs {p : Instr → Bool} (hp : ∀ d, p (slotCall d) = true)
    (hpD : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true) (h : SlottedD slots ds off c c')
    (hc : c.allInstrs p = true) : c'.allInstrs p = true := by
  induction h with
  | refl => exact hc
  | slot => simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hp _, hc⟩, by simp⟩
  | block hf => exact InstrD.forall₂_rec hpD hf hc
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.allInstrs] at hc ⊢; exact ih hc
  | frame _ _ _ _ ih =>
    simp only [Code.allInstrs, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

/-- `c'` calls indirectly what `c` does, and the slots' functions. -/
theorem inames (h : SlottedD slots ds off c c') :
    ∀ n ∈ UpperLock.inames c', n ∈ UpperLock.inames c ∨ n ∈ slots.map (·.2) := by
  induction h with
  | refl => exact fun n hn => .inl hn
  | slot b hm =>
    intro n hn
    simp only [UpperLock.inames, List.append_nil, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact .inr (List.mem_map.mpr ⟨_, hm, rfl⟩)
    · exact .inl (by simpa [UpperLock.inames] using hn)
  | block => simp [UpperLock.inames]
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [UpperLock.inames, List.mem_append]
    intro n hn
    rcases hn with hn | hn
    · exact (iha n hn).imp_left .inl
    · exact (ihb n hn).imp_left .inr
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => exact ih

end SlottedD

/-! ## The data slots, while the code runs -/

/-- `s` runs with `rsp` at `off` below `sp`, and each data slot holds its
value, may be read, and is none of what `s` may write nor of the `D` bytes
below `sp`. -/
structure DataInv (ds : List (Nat × BitVec 64)) (sp : Addr) (D off : Nat) (s : State) : Prop where
  rsp : s.gpr .rsp = sp - BitVec.ofNat 64 off
  ld : ∀ p ∈ ds, s.load64 (sp + BitVec.ofNat 64 p.1) = some p.2
  wr : ∀ p ∈ ds, ∀ r ∈ s.wr, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint r
  below : ∀ p ∈ ds, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (below sp D)

namespace DataInv

variable {ds : List (Nat × BitVec 64)} {sp : Addr} {D off : Nat} {s s' : State}

theorem belowSp (h : DataInv ds sp D off s) {n : Nat} (hn : n + off ≤ D) (hD : D < 2 ^ 64) :
    ∀ p ∈ ds, (⟨sp + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (VG.X86_64.below (s.gpr .rsp) n) := fun p hp =>
  (Region.Disjoint.sub_left (h.below p hp).symm fun x hx =>
    below_sub (sp := sp) (a := n + off) (b := D) hn hD x (by
      rw [h.rsp] at hx; exact below_below sp off n x hx)).symm

theorem load (h : DataInv ds sp D off s) (hf : Frame (s.wr ++ [VG.X86_64.below (s.gpr .rsp) (D - off)]) s.mem s'.mem)
    (ho : off ≤ D) (hD : D < 2 ^ 64) (hin : Covers (s.rd ++ s.wr) (s'.rd ++ s'.wr)) :
    ∀ p ∈ ds, s'.load64 (sp + BitVec.ofNat 64 p.1) = some p.2 := fun p hp => by
  have hl := h.ld p hp
  simp only [State.load64] at hl ⊢
  split at hl <;> [skip; cases hl]
  rename_i hi
  rw [ite_eq_left (hin _ _ hi), ← hl]
  congr 1
  refine hf.readW (r := ⟨sp + BitVec.ofNat 64 p.1, 8⟩) (Region.contains_self _ 8) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact h.wr p hp r hr
  · rw [List.mem_singleton.mp hr]
    exact h.belowSp (by omega) hD p hp

theorem of_exec (h : DataInv ds sp D off s) {c : Prog isa} (hc : SpSafe c) {t : List Leak}
    (he : Exec isa c s t s') (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) : DataInv ds sp D off s' := by
  obtain ⟨hr, hw⟩ := Exec.rdwr he
  refine ⟨(Exec.rsp hc he).trans h.rsp, h.load ?_ (by omega) hD ?_, by rw [hw]; exact h.wr, h.below⟩
  · exact Frame.below_mono (Exec.stackFrame hc he (by omega)) (by omega) (by omega)
  · rw [hr, hw]; exact fun _ _ h => h

theorem callEntry (h : DataInv ds sp D off s) (hd : off + 8 ≤ D) (hD : D < 2 ^ 64) :
    DataInv ds sp D (off + 8) s.callEntry := by
  refine ⟨?_, h.load ?_ (by omega) hD fun _ _ h => h, h.wr, h.below⟩
  · rw [State.callEntry_rsp, h.rsp, BitVec.ofNat_add, BitVec.sub_sub]; rfl
  · exact Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
      (below_call _ (by omega) (by omega))

theorem push (h : DataInv ds sp D off s) {i : Instr} (hi : i.dynFrame = false) (hp : isa.push i s = some s') (hd : off + i.frameBytes ≤ D)
    (hD : D < 2 ^ 64) : DataInv ds sp D (off + i.frameBytes) s' := by
  obtain ⟨e, w, -, f⟩ := push_frame hi hp
  have hsub : Region.Sub (VG.X86_64.below (s.gpr .rsp) i.frameBytes) (VG.X86_64.below (s.gpr .rsp) (D - off)) :=
    below_sub (by omega) (by omega)
  refine ⟨by rw [e, h.rsp, BitVec.ofNat_add, BitVec.sub_sub], h.load ?_ (by omega) hD ?_, ?_, h.below⟩
  · exact Frame.sub f fun r hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hr]; exact hsub⟩
  · obtain ⟨_, hr, -, -, -⟩ := push_eq hp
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

end DataInv

/-! ## The runs -/

/-- A run of an indirect call leaks first the addresses its instruction reads,
then the address it calls. -/
theorem icall_leak {i : Instr} {n : String} {b nx : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (.icall i n b nx) s t s') :
    ∃ a rest, isa.icall i s = some a ∧ t = (isa.addrs i s).map .addr ++ .addr a :: rest := by
  generalize hc : (Code.icall i n b nx : Prog isa) = c at e
  induction e generalizing n b nx with
  | block | seq | iteT | iteF | loopExit | loopNext | call | frame => cases hc
  | icall hi => cases hc; exact ⟨_, _, hi, rfl⟩
  | icallNext _ _ _ ih => cases hc; exact ih rfl

/-- Two runs of code leak the same if what they leak starts the same and
they agree on the addresses of the functions the code calls indirectly. -/
theorem Exec.prefixS {c : Prog isa} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ r₁ r₂ : List Leak}
    (hs : ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') (h : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ r₁ r₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact List.append_inj_left h ((execBlock_length h₁).trans (execBlock_length h₂).symm)
  | seq f₁ _ ih₁ ih₂ =>
    simp only [UpperLock.inames, List.mem_append] at hs
    cases e₂ with
    | seq g₁ g₂ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ (fun n hn => hs n (.inl hn)) g₁ h
      rw [ih₂ (fun n hn => by rw [Exec.syms f₁, Exec.syms g₁]; exact hs n (.inr hn)) g₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [UpperLock.inames, List.mem_append] at hs
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih (fun n hn => hs n (.inl hn)) f h]
    | iteF _ f => simp at h
  | iteF _ _ ih =>
    simp only [UpperLock.inames, List.mem_append] at hs
    cases e₂ with
    | iteT _ f => simp at h
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih (fun n hn => hs n (.inr hn)) f h]
  | loopExit _ _ ih =>
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      rw [ih hs f h]
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih hs f h
      simp at h
  | loopNext f₁ _ _ ih₁ ih₂ =>
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hs f h
      simp at h
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hs f h
      have h := List.append_cancel_left h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      rw [ih₂ (fun n hn => by rw [Exec.syms f₁, Exec.syms f]; exact hs n hn) f' h]
  | call c₁ f₁ _ ih =>
    cases e₂ with
    | call c₂ f _ =>
      obtain rfl := Option.some.inj ((call_callEntry _).symm.trans c₁)
      obtain rfl := Option.some.inj ((call_callEntry _).symm.trans c₂)
      exact (leak_mid (by simp only [List.length_map]; rfl) (by simp only [List.length_map]; rfl)
        (fun h' => ih (s₂ := s₂.callEntry) (fun n hn => hs n hn) f h') h).2.2.2
  | frame p₁ f₁ _ ih =>
    cases e₂ with
    | frame p₂ f _ =>
      exact (leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
        (by simp only [List.length_map]; exact addrs_length _ _ _)
        (ih (fun n hn => by rw [push_syms p₁, push_syms p₂]; exact hs n hn) f) h).2.2.2
  | @icall i name body next s0 s1 s2 s3 t hi c₁ f₁ q₁ ih =>
    have hN : s0.syms name = s₂.syms name := hs name (List.mem_cons_self ..)
    obtain rfl := Option.some.inj ((call_callEntry _).symm.trans c₁)
    cases e₂ with
    | @icall _ _ _ _ _ _ u2 _ _ hi₂ c₂ f₂ q₂ =>
      obtain rfl := Option.some.inj ((call_callEntry _).symm.trans c₂)
      simp only [List.append_assoc, List.cons_append] at h ⊢
      obtain ⟨hA, h'⟩ := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq] at h'
      obtain ⟨ha, h'⟩ := h'
      have hsy : ∀ n ∈ UpperLock.inames body, s0.callEntry.syms n = s₂.callEntry.syms n :=
        fun n hn => hs n (List.mem_cons_of_mem _ (List.mem_append_left _ hn))
      obtain ⟨-, -, -, e₅⟩ := leak_mid (a₁ := (isa.callAddrs s0).map .addr) (a₂ := (isa.callAddrs s₂).map .addr)
        (b₁ := (isa.retAddrs s2).map .addr) (b₂ := (isa.retAddrs u2).map .addr) rfl rfl
        (fun h'' => ih (s₂ := s₂.callEntry) hsy f₂ h'') (by simpa only [List.append_assoc] using h')
      rw [hA, ha]
      simp only [List.append_assoc] at e₅
      rw [e₅]
    | icallNext hi₂ hne f₂ =>
      exfalso
      obtain ⟨a', rest, hi', ht⟩ := icall_leak f₂
      obtain rfl := Option.some.inj (hi₂.symm.trans hi')
      rw [ht] at h
      simp only [List.append_assoc, List.cons_append] at h
      obtain ⟨-, h'⟩ := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at h'
      exact hne (h'.1.symm.trans hN)
  | @icallNext i name body name' body' next s0 s3 t a hi hne f₁ ih =>
    have hN : s0.syms name = s₂.syms name := hs name (List.mem_cons_self ..)
    cases e₂ with
    | icall hi₂ c₂ f₂ q₂ =>
      exfalso
      obtain ⟨a', rest, hi', ht⟩ := icall_leak f₁
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      rw [ht] at h
      simp only [List.append_assoc, List.cons_append] at h
      obtain ⟨-, h'⟩ := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at h'
      exact hne (h'.1.trans hN.symm)
    | icallNext _ _ f₂ =>
      exact ih (fun n hn => hs n (List.mem_cons_of_mem _ (List.mem_append_right _ hn))) f₂ h


/-! ## Blocks -/

theorem execBlock_cons_some {i : Instr} {is : List Instr} {s s₁ : State} (h : exec i s = some s₁) :
    execBlock isa (i :: is) s = (execBlock isa is s₁).map fun p => (p.1, (addrs i s).map Leak.addr ++ p.2) := by
  simp only [execBlock, isa, h]

theorem DataInv.slot {ds : List (Nat × BitVec 64)} {sp : Addr} {D off j : Nat} {v : BitVec 64} {s : State}
    (d : DataInv ds sp D off s) (hm : (j, v) ∈ ds) : s.load64 (s.ea (slotOp (off + j))) = some v := by
  have h := d.ld (j, v) hm
  rw [ea_slot d.rsp]
  exact h

namespace InstrD

variable {ds : List (Nat × BitVec 64)} {sp : Addr} {D off : Nat}

/-- Two steps of an instruction that read the same addresses are two steps of
the instruction with slots, to the same states, that read the same addresses. -/
theorem step₂ {i i' : Instr} {s₁ s₂ a₁ a₂ : State} (d₁ : DataInv ds sp D off s₁) (d₂ : DataInv ds sp D off s₂)
    (h : InstrD ds off i i') (e₁ : exec i s₁ = some a₁) (e₂ : exec i s₂ = some a₂)
    (ha : addrs i s₁ = addrs i s₂) :
    exec i' s₁ = some a₁ ∧ exec i' s₂ = some a₂ ∧ addrs i' s₁ = addrs i' s₂ := by
  cases h with
  | refl => exact ⟨e₁, e₂, ha⟩
  | @imm64 j r v hm hr =>
    have l₁ := d₁.slot hm
    have l₂ := d₂.slot hm
    simp only [reduceExec, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    refine ⟨?_, ?_, ?_⟩
    · simp only [reduceExec, readSrc, l₁, Option.map_some]
    · simp only [reduceExec, readSrc, l₂, Option.map_some]
    · simp only [addrs, srcAddrs, ea_slot d₁.rsp, ea_slot d₂.rsp]
  | @imm32 j r v hm hr =>
    have l₁ := d₁.slot hm
    have l₂ := d₂.slot hm
    simp only [reduceExec, readSrc32, Option.map_some, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    refine ⟨?_, ?_, ?_⟩
    · simp only [reduceExec, readSrc, l₁, Option.map_some, State.setReg32]
    · simp only [reduceExec, readSrc, l₂, Option.map_some, State.setReg32]
    · simp only [addrs, srcAddrs, ea_slot d₁.rsp, ea_slot d₂.rsp]

/-- Two runs of a block that leak the same are two runs of the block with
slots, to the same states, that leak the same. -/
theorem block₂ {is is' : List Instr} (hf : List.Forall₂ (InstrD ds off) is is')
    (hsp : ∀ i ∈ is, isa.writesSp i = false) (ho : off ≤ D) (hD : D < 2 ^ 64) :
    ∀ {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}, DataInv ds sp D off s₁ → DataInv ds sp D off s₂ →
    execBlock isa is s₁ = some (s₁', t₁) → execBlock isa is s₂ = some (s₂', t₂) → t₁ = t₂ →
    ∃ u, execBlock isa is' s₁ = some (s₁', u) ∧ execBlock isa is' s₂ = some (s₂', u) := by
  induction hf with
  | nil =>
    intro s₁ s₂ s₁' s₂' t₁ t₂ _ _ e₁ e₂ _
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, -⟩ := e₁; obtain ⟨rfl, -⟩ := e₂
    exact ⟨[], rfl, rfl⟩
  | @cons i i' is is' hx _ ih =>
    intro s₁ s₂ s₁' s₂' t₁ t₂ d₁ d₂ e₁ e₂ ht
    simp only [execBlock, isa] at e₁ e₂
    split at e₁ <;> [cases e₁; skip]
    rename_i a₁ x₁
    split at e₂ <;> [cases e₂; skip]
    rename_i a₂ x₂
    obtain ⟨⟨s₁'', u₁⟩, f₁, g₁⟩ := Option.map_eq_some_iff.mp e₁
    obtain ⟨⟨s₂'', u₂⟩, f₂, g₂⟩ := Option.map_eq_some_iff.mp e₂
    simp only [Prod.mk.injEq] at g₁ g₂
    obtain ⟨rfl, rfl⟩ := g₁; obtain ⟨rfl, rfl⟩ := g₂
    have hl : ((addrs i s₁).map Leak.addr).length = ((addrs i s₂).map Leak.addr).length := by
      simp only [List.length_map]; exact addrs_length _ _ _
    obtain ⟨ha, hu⟩ := List.append_inj ht hl
    have ha' : addrs i s₁ = addrs i s₂ := (List.map_inj_right (fun _ _ h => Leak.addr.inj h)).mp ha
    obtain ⟨y₁, y₂, ya⟩ := hx.step₂ d₁ d₂ x₁ x₂ ha'
    have hs1 : SpSafe (.block [i] : Prog isa) := fun j hj => by
      simp only [instrs, List.mem_singleton] at hj; subst hj; simpa using hsp _ (List.mem_cons_self ..)
    have b₁ : execBlock isa [i] s₁ = some (a₁, (addrs i s₁).map Leak.addr) := by
      rw [execBlock_cons_some x₁]; simp [execBlock]
    have b₂ : execBlock isa [i] s₂ = some (a₂, (addrs i s₂).map Leak.addr) := by
      rw [execBlock_cons_some x₂]; simp [execBlock]
    have k₁ := d₁.of_exec hs1 (Exec.block b₁) (by simp [Code.x86_64Depth]; omega) hD
    have k₂ := d₂.of_exec hs1 (Exec.block b₂) (by simp [Code.x86_64Depth]; omega) hD
    obtain ⟨v, z₁, z₂⟩ := ih (fun j hj => hsp j (List.mem_cons_of_mem _ hj)) k₁ k₂ f₁ f₂ hu
    refine ⟨(addrs i' s₁).map Leak.addr ++ v, ?_, ?_⟩
    · rw [execBlock_cons_some y₁, z₁]; rfl
    · rw [execBlock_cons_some y₂, z₂, ya]; rfl

end InstrD

namespace SlottedD

variable {slots : List (Nat × String)} {ds : List (Nat × BitVec 64)} {sp : Addr} {D : Nat}

/-- Two runs of `c` that leak the same, which agree on the addresses of the
functions `c` calls indirectly and of the slots' functions, are two runs of
`c'` that leak the same, to the same states. -/
theorem run₂ {off : Nat} {c c' : Prog isa} (h : SlottedD slots ds off c c') (hc : SpSafe c)
    (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ r₁ r₂ : List Leak} (i₁ : SlotInv slots sp D off s₁) (i₂ : SlotInv slots sp D off s₂)
    (j₁ : DataInv ds sp D off s₁) (j₂ : DataInv ds sp D off s₂)
    (hs : ∀ p ∈ slots, s₁.syms p.2 = s₂.syms p.2) (hn : ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂')
    (ht : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ ∧ ∃ u, Exec isa c' s₁ u s₁' ∧ Exec isa c' s₂ u s₂' := by
  induction h generalizing s₁ s₂ s₁' s₂' t₁ t₂ r₁ r₂ with
  | refl c =>
    obtain rfl := Exec.prefixS hn e₁ e₂ ht
    exact ⟨rfl, _, e₁, e₂⟩
  | slot b hm =>
    obtain rfl := Exec.prefixS hn e₁ e₂ ht
    refine ⟨rfl, _, Slotted.slot_run i₁ hm e₁, ?_⟩
    rw [hs _ hm]
    exact Slotted.slot_run i₂ hm e₂
  | @block off is is' hf =>
    cases e₁ with
    | block f₁ =>
    cases e₂ with
    | block f₂ =>
    obtain rfl := List.append_inj_left ht ((execBlock_length f₁).trans (execBlock_length f₂).symm)
    obtain ⟨u, g₁, g₂⟩ := InstrD.block₂ hf (fun i hi => by simpa using hc i (by simpa [instrs] using hi))
      (by simp only [Code.x86_64Depth] at hd; omega) hD j₁ j₂ f₁ f₂ rfl
    exact ⟨rfl, u, .block g₁, .block g₂⟩
  | seq _ _ iha ihb =>
    simp only [UpperLock.inames, List.mem_append] at hn
    simp only [Code.x86_64Depth] at hd
    have hca : SpSafe _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : SpSafe _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    simp only [List.append_assoc] at ht
    obtain ⟨rfl, u, a₁, a₂⟩ := iha hca (by omega) i₁ i₂ j₁ j₂ hs (fun n h => hn n (.inl h)) f₁ f₂ ht
    obtain ⟨rfl, v, b₁, b₂⟩ := ihb hcb (by omega) (i₁.of_exec hca f₁ (by omega) hD)
      (i₂.of_exec hca f₂ (by omega) hD) (j₁.of_exec hca f₁ (by omega) hD) (j₂.of_exec hca f₂ (by omega) hD)
      (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs)
      (fun n h => by rw [Exec.syms f₁, Exec.syms f₂]; exact hn n (.inr h)) g₁ g₂
      (List.append_cancel_left ht)
    exact ⟨rfl, _, .seq a₁ b₁, .seq a₂ b₂⟩
  | ite k _ _ iha ihb =>
    simp only [UpperLock.inames, List.mem_append] at hn
    simp only [Code.x86_64Depth] at hd
    have hca : SpSafe _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : SpSafe _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | iteT k₁ f₁ =>
      cases e₂ with
      | iteT k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := iha hca (by omega) i₁ i₂ j₁ j₂ hs (fun n h => hn n (.inl h)) f₁ f₂ ht
        exact ⟨rfl, _, .iteT k₁ a₁, .iteT k₂ a₂⟩
      | iteF => simp at ht
    | iteF k₁ f₁ =>
      cases e₂ with
      | iteT => simp at ht
      | iteF k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ihb hcb (by omega) i₁ i₂ j₁ j₂ hs (fun n h => hn n (.inr h)) f₁ f₂ ht
        exact ⟨rfl, _, .iteF k₁ a₁, .iteF k₂ a₂⟩
  | @loop off b b' k _ ih =>
    have hcb : SpSafe b := hc
    have hnb : ∀ n ∈ UpperLock.inames b, s₁.syms n = s₂.syms n := hn
    generalize e : (Code.loop b k : Prog isa) = L at e₁
    induction e₁ generalizing s₂ t₂ r₁ r₂ with
    | block | seq | iteT | iteF | call | frame | icall | icallNext => cases e
    | loopExit f₁ k₁ _ =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hd i₁ i₂ j₁ j₂ hs hnb f₁ f₂ ht
        exact ⟨rfl, _, .loopExit a₁ k₁, .loopExit a₂ k₂⟩
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hd i₁ i₂ j₁ j₂ hs hnb f₁ f₂ ht
        simp at ht
    | loopNext f₁ k₁ g₁ _ ihn =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hd i₁ i₂ j₁ j₂ hs hnb f₁ f₂ ht
        simp at ht
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hd i₁ i₂ j₁ j₂ hs hnb f₁ f₂ ht
        have ht := List.append_cancel_left ht
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, v, b₁, b₂⟩ := ihn (i₁ := i₁.of_exec hcb f₁ hd hD) (j₁ := j₁.of_exec hcb f₁ hd hD)
          (hs := by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) (hn := by rw [Exec.syms f₁, Exec.syms f₂]; exact hn)
          (hnb := by rw [Exec.syms f₁, Exec.syms f₂]; exact hnb)
          (i₂ := i₂.of_exec hcb f₂ hd hD) (j₂ := j₂.of_exec hcb f₂ hd hD) (e₂ := g₂) (ht := ht) (e := rfl)
        exact ⟨rfl, _, .loopNext a₁ k₁ b₁, .loopNext a₂ k₂ b₂⟩
  | call n n' _ ih =>
    simp only [Code.x86_64Depth] at hd
    cases e₁ with
    | @call _ _ _ _ _ _ _ c₁ f₁ q₁ =>
    cases e₂ with
    | @call _ _ _ _ _ _ _ c₂ f₂ q₂ =>
    obtain rfl := Option.some.inj ((call_callEntry s₁).symm.trans c₁)
    obtain rfl := Option.some.inj ((call_callEntry s₂).symm.trans c₂)
    have k₁ := i₁.callEntry (by omega) hD
    have k₂ := i₂.callEntry (by omega) hD
    have l₁ := j₁.callEntry (by omega) hD
    have l₂ := j₂.callEntry (by omega) hD
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; rfl) (by simp only [List.length_map]; rfl)
      (fun h => (ih hc (by omega) k₁ k₂ l₁ l₂ hs hn f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hc (by omega) k₁ k₂ l₁ l₂ hs hn f₁ f₂ (r₁ := []) (r₂ := []) rfl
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
    have k₁ := i₁.push hi c₁ (by omega) hD
    have k₂ := i₂.push hi c₂ (by omega) hD
    have l₁ := j₁.push hi c₁ (by omega) hD
    have l₂ := j₂.push hi c₂ (by omega) hD
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (push_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (push_syms c₂) p.2).symm)
    have hn' : ∀ n ∈ UpperLock.inames b, _ := fun n hn'' => (congrFun (push_syms c₁) n).trans
      ((hn n hn'').trans (congrFun (push_syms c₂) n).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
      (by simp only [List.length_map]; exact addrs_length _ _ _)
      (fun h => (ih hcb (by omega) k₁ k₂ l₁ l₂ hs' hn' f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hcb (by omega) k₁ k₂ l₁ l₂ hs' hn' f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .frame c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .frame c₂ a₂ q₂

/-- A run of `c` is one of `c'`, to the same state. -/
theorem run {off : Nat} {c c' : Prog isa} (h : SlottedD slots ds off c c') (hc : SpSafe c)
    (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) {s s' : State} {t : List Leak}
    (i : SlotInv slots sp D off s) (j : DataInv ds sp D off s) (e : Exec isa c s t s') :
    ∃ u, Exec isa c' s u s' :=
  let ⟨_, u, f, _⟩ := h.run₂ hc hd hD i i j j (fun _ _ => rfl) (fun _ _ => rfl) e e (r₁ := []) (r₂ := []) rfl
  ⟨u, f⟩

end SlottedD

end VG.X86_64
