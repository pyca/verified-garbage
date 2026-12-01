module

public import VerifiedGarbage.Impl.ForwardCall.AArch64Slots
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipe
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratchConsts
import VerifiedGarbage.Proof.Framework.AArch64.ResidueCT
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.StackStore
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Code whose calls are made through slots instead (AArch64)

A function generic over the functions it calls directly is one function per
choice of them. Called through slots at its stack pointer on entry instead
(`slotCall`: `ldr x16, [sp, #disp]`, `blr x16`), they are its caller's choice,
and it is one function. `Slotted slots off c c'` says that `c'` is `c` with
some of its direct calls made through `slots`, wherever they are: in its
frames, and in the functions it calls. The slots are named by their offset
from `sp` on entry, and `off` is how far `sp` is below that.

The slots hold the addresses of their functions and nothing writes them, as
`c` writes only its regions and the stack below `sp` (`Exec.frameSp`). `x16`,
which the call takes the address in, is one of the registers a call leaves
unknown anyway, so a run of `c` is one of `c'`, to the same state, whose
leakage adds the slots' addresses and their functions' (`Slotted.run₂`). As on
x86-64 (`Proof/Framework/X86_64/SlotCalls.lean`).
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.ForwardCall.AArch64 (slotCall)

/-- `c'` is `c`, which runs with `sp` at `off` bytes below its value on
entry, with direct calls of `n` made through a slot `(j, n)` of `slots`, the
8 bytes at `j` from `sp` on entry, and the names of calls of code that is
changed so changed. -/
inductive Slotted (slots : List (Nat × String)) : Nat → Prog isa → Prog isa → Prop
  | refl {off : Nat} (c : Prog isa) : Slotted slots off c c
  | slot {off j : Nat} {n : String} (b : Prog isa) :
      (j, n) ∈ slots → (off + j) % 8 = 0 ∧ off + j < 32768 →
        Slotted slots off (.call n b) (slotCall (off + j) n b)
  | seq {off : Nat} {a b a' b' : Prog isa} :
      Slotted slots off a a' → Slotted slots off b b' → Slotted slots off (.seq a b) (.seq a' b')
  | ite {off : Nat} {t e t' e' : Prog isa} (k : Cond) :
      Slotted slots off t t' → Slotted slots off e e' → Slotted slots off (.ite k t e) (.ite k t' e')
  | loop {off : Nat} {b b' : Prog isa} (k : Cond) :
      Slotted slots off b b' → Slotted slots off (.loop b k) (.loop b' k)
  | call {off : Nat} {b b' : Prog isa} (n n' : String) :
      Slotted slots off b b' → Slotted slots off (.call n b) (.call n' b')
  | frame {off : Nat} {b b' : Prog isa} (i j : Instr) :
      Slotted slots (off + 16 * i.frameUnits) b b' → Slotted slots off (.frame i b j) (.frame i b' j)

/-! ## What the code with slots keeps -/

namespace Slotted

variable {slots : List (Nat × String)} {off : Nat} {c c' : Prog isa}

theorem depth (h : Slotted slots off c c') : c'.aarch64Depth = c.aarch64Depth := by
  induction h with
  | refl => rfl
  | slot => simp [slotCall, Code.aarch64Depth]
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [Code.aarch64Depth, iha, ihb]
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ ih => simp only [Code.aarch64Depth, ih]

theorem all {p : Instr → Bool} (hp : ∀ d, p (.ldrSp .x16 d) = true) (hb : p (.blr .x16) = true)
    (h : Slotted slots off c c') (hc : c.all p = true) : c'.all p = true := by
  induction h with
  | refl => exact hc
  | slot => simp only [Code.all] at hc; simp [slotCall, Code.all, hp, hb, hc]
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.all] at hc ⊢; exact ih hc
  | frame _ _ _ ih => simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

/-- `c'` calls indirectly only the slots' functions, and those `c` does. -/
theorem inames (h : Slotted slots off c c') :
    ∀ n ∈ Scrub.inames c', n ∈ Scrub.inames c ∨ n ∈ slots.map (·.2) := by
  induction h with
  | refl => exact fun _ h => .inl h
  | slot b hm =>
    intro n hn
    simp only [slotCall, Scrub.inames, List.append_nil, List.nil_append, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact .inr (List.mem_map.mpr ⟨_, hm, rfl⟩)
    · exact .inl hn
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Scrub.inames, List.mem_append]
    exact fun n hn => hn.elim (fun h => (iha n h).imp_left .inl) fun h => (ihb n h).imp_left .inr
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ ih => exact ih

end Slotted

/-! ## The slots, while the code runs -/

/-- `s` runs with `sp` at `off` below `S`, and each slot holds its function's
address, may be read, and is none of what `s` may write nor of the `D` bytes
below `S`. -/
structure SlotInv (slots : List (Nat × String)) (S : Addr) (D off : Nat) (s : State) : Prop where
  sp : s.sp = S - BitVec.ofNat 64 off
  rd : ∀ p ∈ slots, InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 p.1) 8
  val : ∀ p ∈ slots, s.mem.readW (S + BitVec.ofNat 64 p.1) 64 = s.syms p.2
  wr : ∀ p ∈ slots, ∀ r ∈ s.wr, (⟨S + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint r
  below : ∀ p ∈ slots, (⟨S + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (below S D)

/-- The size of a frame, from its instruction. -/
theorem push_units {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    s₁.wr = ⟨s₁.sp, 16 * i.frameUnits⟩ :: s.wr ∧ s₁.sp = s.sp - BitVec.ofNat 64 (16 * i.frameUnits) ∧
      s₁.rd = s.rd ∧ 16 * i.frameUnits ≤ s.sp.toNat ∧
      Frame [⟨s₁.sp, 16 * i.frameUnits⟩] s.mem s₁.mem := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case alloc b =>
    split at h <;> cases h
    next hc =>
      have e : 16 * (Instr.alloc b).frameUnits = b := by simp only [Instr.frameUnits]; omega
      rw [e]
      exact ⟨rfl, rfl, rfl, hc.2.2.2, Frame.refl _ _⟩
  case push r =>
    split at h <;> cases h
    next hc =>
      refine ⟨rfl, rfl, rfl, hc, ?_⟩
      exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains, Instr.frameUnits])

namespace SlotInv

variable {slots : List (Nat × String)} {S : Addr} {D off : Nat} {s s' : State}

/-- A slot is none of the `n` bytes below `sp`. -/
theorem belowSp (h : SlotInv slots S D off s) {n : Nat} (hn : n + off ≤ D) (hD : D < 2 ^ 64) :
    ∀ p ∈ slots, (⟨S + BitVec.ofNat 64 p.1, 8⟩ : Region).Disjoint (VG.AArch64.below s.sp n) := fun p hp => by
  refine (h.below p hp).sub_right ?_
  rw [h.sp]
  exact fun x hx => below_sub (sp := S) (a := n + off) (b := D) hn hD x (below_below _ _ _ x hx)

/-- A slot holds what it did past changes elsewhere. -/
theorem keep (h : SlotInv slots S D off s) {n : Nat} (hf : Frame (s.wr ++ [VG.AArch64.below s.sp n]) s.mem s'.mem)
    (ho : n + off ≤ D) (hD : D < 2 ^ 64) (hs : s'.syms = s.syms) :
    ∀ p ∈ slots, s'.mem.readW (S + BitVec.ofNat 64 p.1) 64 = s'.syms p.2 := fun p hp => by
  rw [hs, ← h.val p hp]
  refine hf.readW (r := ⟨S + BitVec.ofNat 64 p.1, 8⟩) (Region.contains_self _ 8) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact h.wr p hp r hr
  · rw [List.mem_singleton.mp hr]
    exact h.belowSp ho hD p hp

/-- Code keeps it. -/
theorem of_exec (h : SlotInv slots S D off s) {c : Prog isa} {t : List Leak} (he : Exec isa c s t s')
    (hd : 16 * c.aarch64Depth + off ≤ D) (hD : D < 2 ^ 64) : SlotInv slots S D off s' := by
  obtain ⟨hr, hw, hp⟩ := Exec.rdwr he
  exact ⟨hp.trans h.sp, by rw [hr, hw]; exact h.rd,
    h.keep (Exec.frameSp he (by omega)) hd hD (Exec.syms he), by rw [hw]; exact h.wr, h.below⟩

/-- A call's entry. -/
theorem call (h : SlotInv slots S D off s) (hc : isa.call s = some s') : SlotInv slots S D off s' := by
  simp only [isa, VG.AArch64.call, Option.some.injEq] at hc
  subst hc
  exact ⟨h.sp, h.rd, h.val, h.wr, h.below⟩

/-- A frame's push. -/
theorem push (h : SlotInv slots S D off s) {i : Instr} (hp : isa.push i s = some s')
    (hd : off + 16 * i.frameUnits ≤ D) (hD : D < 2 ^ 64) : SlotInv slots S D (off + 16 * i.frameUnits) s' := by
  obtain ⟨w, e, r, -, f⟩ := push_units hp
  rw [e] at w f
  refine ⟨by rw [e, h.sp, BitVec.ofNat_add, BitVec.sub_sub], fun p hp' => ?_, ?_, fun p hp' r' hr => ?_, h.below⟩
  · obtain ⟨r', hr, hc⟩ := h.rd p hp'
    rw [r, w]
    exact ⟨r', by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩
  · exact h.keep (n := 16 * i.frameUnits)
      (Frame.sub f fun r' hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        rw [List.mem_singleton.mp hr]; exact fun _ hx => hx⟩) (by omega) hD (push_syms hp)
  · rw [w] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.belowSp (n := 16 * i.frameUnits) (by omega) hD p hp'
    · exact h.wr p hp' r' hr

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

private theorem addrs_len (i : Instr) (s₁ s₂ : State) :
    (List.map Leak.addr (isa.addrs i s₁)).length = (List.map Leak.addr (isa.addrs i s₂)).length := by
  simp only [List.length_map]; exact RTaintCT.addrs_length i s₁ s₂

private theorem block_len : ∀ {is : List Instr} {s₁ s₂ a b : State} {t₁ t₂ : List Leak},
    execBlock isa is s₁ = some (a, t₁) → execBlock isa is s₂ = some (b, t₂) → t₁.length = t₂.length :=
  fun h₁ h₂ => (Scrub.execBlock_unknowns h₁ h₂).1

/-- Two runs of code leak the same if what they leak starts the same, and they
agree on the addresses of the functions it calls indirectly. -/
theorem Exec.prefix {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak} (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ r₁ r₂ : List Leak}, Exec isa c s₂ t₂ s₂' →
      (∀ n ∈ Scrub.inames c, s₁.syms n = s₂.syms n) → t₁ ++ r₁ = t₂ ++ r₂ → t₁ = t₂ := by
  induction e₁ with
  | block h₁ =>
    intro _ _ _ _ _ e₂ _ h
    cases e₂ with
    | block h₂ => exact List.append_inj_left h (block_len h₁ h₂)
  | seq x₁ _ ih₁ ih₂ =>
    intro _ _ _ _ _ e₂ hf h
    simp only [Scrub.inames, List.mem_append] at hf
    cases e₂ with
    | seq f₁ f₂ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ f₁ (fun n hn => hf n (.inl hn)) h
      rw [ih₂ f₂ (fun n hn => by rw [Exec.syms x₁, Exec.syms f₁]; exact hf n (.inr hn)) (List.append_cancel_left h)]
  | iteT _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    simp only [Scrub.inames, List.mem_append] at hf
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih f (fun n hn => hf n (.inl hn)) h]
    | iteF _ f => simp at h
  | iteF _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    simp only [Scrub.inames, List.mem_append] at hf
    cases e₂ with
    | iteT _ f => simp at h
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih f (fun n hn => hf n (.inr hn)) h]
  | loopExit _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      rw [ih f hf h]
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih f hf h
      simp at h
  | loopNext x₁ _ _ ih₁ ih₂ =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | loopExit f _ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ f hf h
      simp at h
    | loopNext f _ f' =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ f hf h
      have h := List.append_cancel_left h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      rw [ih₂ f' (fun n hn => by rw [Exec.syms x₁, Exec.syms f]; exact hf n hn) h]
  | call hc₁ _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | call hc₂ f _ =>
      exact (leak_mid rfl rfl (ih f (by rw [Scrub.call_syms hc₁, Scrub.call_syms hc₂]; exact hf)) h).2.2.2
  | frame hp₁ _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | frame hp₂ f _ =>
      exact (leak_mid (addrs_len _ _ _) (addrs_len _ _ _)
        (ih f (by rw [Scrub.push_syms hp₁, Scrub.push_syms hp₂]; exact hf)) h).2.2.2
  | icall hi₁ hc₁ _ _ ih =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | icall hi₂ hc₂ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at h ⊢
      obtain ⟨h₀, h⟩ := List.append_inj h (addrs_len _ _ _)
      simp only [List.cons.injEq] at h
      rw [h₀, h.1, ih f (fun m hm => by
        rw [Scrub.call_syms hc₁, Scrub.call_syms hc₂]; exact hf m (by simp [Scrub.inames, hm])) h.2]
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := Scrub.icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at h
      simp only [List.append_assoc, List.cons_append] at h
      obtain ⟨-, h⟩ := List.append_inj h (addrs_len _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at h
      exact hne₂ (h.1.symm.trans (hf _ (List.mem_cons_self ..)))
  | icallNext hi₁ hne₁ x₁ ih =>
    intro _ _ _ _ _ e₂ hf h
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih x₂ (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) h
    | icall hi₂ hc₂ x₂ hr₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := Scrub.icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at h
      simp only [List.append_assoc, List.cons_append] at h
      obtain ⟨-, h⟩ := List.append_inj h (addrs_len _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at h
      exact hne₁ (h.1.trans (hf _ (List.mem_cons_self ..)).symm)

namespace Slotted

variable {slots : List (Nat × String)} {S : Addr} {D : Nat}

/-- A call reads nothing of `x16`. -/
theorem call_x16 (s : State) (v : BitVec 64) : isa.call (s.write .x .x16 v) = isa.call s := by
  simp only [isa, VG.AArch64.call, State.write, Option.some.injEq, State.mk.injEq, and_true]
  funext r
  by_cases h : r = .x16 <;> simp [h]

/-- A run of a call is one of the call through its slot, with the slot's
address and its function's in its leakage. -/
theorem slot_run {off j : Nat} {n : String} {b : Prog isa} {s s' : State} {t : List Leak}
    (i : SlotInv slots S D off s) (hm : (j, n) ∈ slots) (ho : (off + j) % 8 = 0 ∧ off + j < 32768)
    (e : Exec isa (.call n b) s t s') :
    Exec isa (slotCall (off + j) n b) s
      (.addr (S + BitVec.ofNat 64 j) :: .addr (s.syms n) :: t) s' := by
  have ha : s.sp + BitVec.ofNat 64 (off + j) = S + BitVec.ofNat 64 j := by
    rw [i.sp, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  cases e with
  | call hc hb hr =>
    have hx : exec (.ldrSp .x16 (off + j)) s = some (s.write .x .x16 (s.syms n)) := by
      simp only [reduceExec, ho, and_self, ite_true, ha, State.load, ite_eq_left (i.rd _ hm), Option.map_some]
      have := i.val _ hm
      simp only [Mem.readW] at this
      exact congrArg (fun v => some (s.write .x .x16 v)) this
    have hblk : Exec isa (.block [.ldrSp .x16 (off + j)]) s [.addr (S + BitVec.ofNat 64 j)]
        (s.write .x .x16 (s.syms n)) :=
      .block (by simp only [execBlock, isa, hx, Option.map_some, addrs, ha, List.map_cons, List.map_nil, List.append_nil])
    have hi : isa.icall (.blr .x16) (s.write .x .x16 (s.syms n)) =
        some (isa.fnAddr (s.write .x .x16 (s.syms n)) n) := by
      simp [icall, State.write]
    have hcall := Exec.icall (next := .block []) hi ((call_x16 s _).trans hc) hb hr
    have := Exec.seq hblk hcall
    simpa [isa, addrs, State.write, slotCall] using this

/-- Two runs of `c` that leak the same are two runs of `c'` that leak the
same, to the same states. -/
theorem run₂ {off : Nat} {c c' : Prog isa} (h : Slotted slots off c c')
    (hd : 16 * c.aarch64Depth + off ≤ D) (hD : D < 2 ^ 64) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ r₁ r₂ : List Leak} (i₁ : SlotInv slots S D off s₁) (i₂ : SlotInv slots S D off s₂)
    (hs : ∀ p ∈ slots, s₁.syms p.2 = s₂.syms p.2)
    (hf : ∀ n ∈ Scrub.inames c, s₁.syms n = s₂.syms n) (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂')
    (ht : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ ∧ ∃ u, Exec isa c' s₁ u s₁' ∧ Exec isa c' s₂ u s₂' := by
  induction h generalizing s₁ s₂ s₁' s₂' t₁ t₂ r₁ r₂ with
  | refl c =>
    obtain rfl := Exec.prefix e₁ e₂ hf ht
    exact ⟨rfl, _, e₁, e₂⟩
  | slot b hm ho =>
    obtain rfl := Exec.prefix e₁ e₂ hf ht
    refine ⟨rfl, _, slot_run i₁ hm ho e₁, ?_⟩
    rw [hs _ hm]
    exact slot_run i₂ hm ho e₂
  | seq _ _ iha ihb =>
    simp only [Scrub.inames, List.mem_append] at hf
    simp only [Code.aarch64Depth] at hd
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    simp only [List.append_assoc] at ht
    obtain ⟨rfl, u, a₁, a₂⟩ := iha (by omega) i₁ i₂ hs (fun n hn => hf n (.inl hn)) f₁ f₂ ht
    obtain ⟨rfl, v, b₁, b₂⟩ := ihb (by omega) (i₁.of_exec f₁ (by omega) hD)
      (i₂.of_exec f₂ (by omega) hD) (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs)
      (by rw [Exec.syms f₁, Exec.syms f₂]; exact fun n hn => hf n (.inr hn)) g₁ g₂
      (List.append_cancel_left ht)
    exact ⟨rfl, _, .seq a₁ b₁, .seq a₂ b₂⟩
  | ite k _ _ iha ihb =>
    simp only [Scrub.inames, List.mem_append] at hf
    simp only [Code.aarch64Depth] at hd
    cases e₁ with
    | iteT k₁ f₁ =>
      cases e₂ with
      | iteT k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := iha (by omega) i₁ i₂ hs (fun n hn => hf n (.inl hn)) f₁ f₂ ht
        exact ⟨rfl, _, .iteT k₁ a₁, .iteT k₂ a₂⟩
      | iteF => simp at ht
    | iteF k₁ f₁ =>
      cases e₂ with
      | iteT => simp at ht
      | iteF k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ihb (by omega) i₁ i₂ hs (fun n hn => hf n (.inr hn)) f₁ f₂ ht
        exact ⟨rfl, _, .iteF k₁ a₁, .iteF k₂ a₂⟩
  | @loop off b b' k _ ih =>
    generalize e : (Code.loop b k : Prog isa) = L at e₁
    induction e₁ generalizing s₂ t₂ r₁ r₂ with
    | block | seq | iteT | iteF | call | frame | icall | icallNext => cases e
    | loopExit f₁ k₁ _ =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hd i₁ i₂ hs hf f₁ f₂ ht
        exact ⟨rfl, _, .loopExit a₁ k₁, .loopExit a₂ k₂⟩
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hd i₁ i₂ hs hf f₁ f₂ ht
        simp at ht
    | loopNext f₁ k₁ g₁ _ ihn =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hd i₁ i₂ hs hf f₁ f₂ ht
        simp at ht
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hd i₁ i₂ hs hf f₁ f₂ ht
        have ht := List.append_cancel_left ht
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, v, b₁, b₂⟩ := ihn (i₁.of_exec f₁ hd hD) (i₂.of_exec f₂ hd hD)
          (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) (by rw [Exec.syms f₁, Exec.syms f₂]; exact hf) g₂ ht rfl
        exact ⟨rfl, _, .loopNext a₁ k₁ b₁, .loopNext a₂ k₂ b₂⟩
  | call n n' _ ih =>
    cases e₁ with
    | call c₁ f₁ q₁ =>
    cases e₂ with
    | call c₂ f₂ q₂ =>
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (Scrub.call_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (Scrub.call_syms c₂) p.2).symm)
    have hf' : ∀ n ∈ Scrub.inames _, _ := fun n hn => (congrFun (Scrub.call_syms c₁) n).trans
      ((hf n hn).trans (congrFun (Scrub.call_syms c₂) n).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid rfl rfl
      (fun h => (ih hd (i₁.call c₁) (i₂.call c₂) hs' hf' f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hd (i₁.call c₁) (i₂.call c₂) hs' hf' f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .call c₁ a₁ q₁, ?_⟩
    have e := Exec.call (name := n') c₂ a₂ q₂
    exact e
  | @frame off b b' i j _ ih =>
    simp only [Code.aarch64Depth] at hd
    cases e₁ with
    | frame c₁ f₁ q₁ =>
    cases e₂ with
    | frame c₂ f₂ q₂ =>
    have j₁ := i₁.push c₁ (by omega) hD
    have j₂ := i₂.push c₂ (by omega) hD
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (push_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (push_syms c₂) p.2).symm)
    have hf' : ∀ n ∈ Scrub.inames b, _ := fun n hn => (congrFun (push_syms c₁) n).trans
      ((hf n hn).trans (congrFun (push_syms c₂) n).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (addrs_len _ _ _) (addrs_len _ _ _)
      (fun h => (ih (by omega) j₁ j₂ hs' hf' f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih (by omega) j₁ j₂ hs' hf' f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .frame c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .frame c₂ a₂ q₂

end Slotted

/-! ## The caller -/

open VG.Impl.ForwardCall.AArch64 (storeAddr storeAddrs forwardSlots)

/-- The slots of the functions `fns`, by their offsets. -/
def slotOffs (fns : List String) : List (Nat × String) := fns.zipIdx.map fun p => (8 * p.2, p.1)

/-- The addresses `storeAddrs j fns` stores at, from `sp`. -/
def slotTrace (sp : Addr) (j : Nat) (fns : List String) : List Leak :=
  (List.range' j fns.length).map fun k => .addr (sp + BitVec.ofNat 64 (8 * k))

/-- The addresses of the functions, stored. -/
theorem stores_run {bytes : Nat} (hb : bytes < 4096) : ∀ {fns : List String} {j : Nat} {s : State},
    ⟨s.sp, bytes⟩ ∈ s.wr → 8 * (j + fns.length) ≤ bytes →
      ∃ z, execBlock isa (storeAddrs j fns) s = some (z, slotTrace s.sp j fns) ∧
        z = { s with gpr := z.gpr, mem := z.mem } ∧ (∀ q, q ≠ .x16 → z.gpr q = s.gpr q) ∧
        Frame [⟨s.sp + BitVec.ofNat 64 (8 * j), 8 * fns.length⟩] s.mem z.mem ∧
        ∀ i (h : i < fns.length), z.mem.readW (s.sp + BitVec.ofNat 64 (8 * (j + i))) 64 = s.syms fns[i]
  | [], j, s, _, _ => ⟨s, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n :: ns, j, s, hw, hl => by
    simp only [List.length_cons] at hl
    have hin : InRegions s.wr (s.sp + BitVec.ofNat 64 (8 * j)) 8 :=
      ⟨_, hw, Offset.contains_base _ (by omega) (by omega)⟩
    let s₁ : State := s.write .x .x16 (s.syms n)
    let s₂ : State := { s₁ with mem := s.mem.writeW (s.sp + BitVec.ofNat 64 (8 * j)) (s.syms n) }
    have hx : exec (.strSp .x16 (8 * j)) s₁ = some s₂ := by
      have := Proof.Bignum.AArch64.exec_storeSp (s := s₁) (t := .x16) (off := 8 * j) ⟨by omega, by omega⟩ hin
      rw [this]
      simp [s₁, s₂, State.write]
    obtain ⟨z, e, hz, hg, hf, hv⟩ := stores_run hb (fns := ns) (j := j + 1) (s := s₂) hw (by omega)
    have h1 : exec (.adrSym .x16 n) s = some s₁ := rfl
    refine ⟨z, ?_, hz, fun q hq => ?_, ?_, fun i hi => ?_⟩
    · show execBlock isa (.adrSym .x16 n :: .strSp .x16 (8 * j) :: storeAddrs (j + 1) ns) s = _
      simp only [execBlock, isa, h1, hx]
      rw [show execBlock isa (storeAddrs (j + 1) ns) s₂ = _ from e]
      simp [addrs, slotTrace, List.range'_succ, s₁, s₂, State.write]
    · rw [hg q hq]; simp [s₂, s₁, State.write, hq]
    · refine Frame.trans ((Frame.refl _ _).writeW (List.mem_singleton_self _) (s.syms n)
        (b := s.sp + BitVec.ofNat 64 (8 * j)) ?_) (Frame.sub hf fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · simpa using Offset.contains_base (s.sp + BitVec.ofNat 64 (8 * j)) (d := 0) (n := 8)
          (k := 8 * (n :: ns).length) (by simp only [List.length_cons]; omega) (by decide)
      · rw [List.mem_singleton.mp hr]
        show Region.Sub ⟨s.sp + BitVec.ofNat 64 (8 * (j + 1)), _⟩ _
        rw [show 8 * (j + 1) = 8 * j + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact Offset.sub_base _ (by simp only [List.length_cons]; omega)
    · cases i with
      | zero =>
        rw [hf.readW (r := ⟨s.sp + BitVec.ofNat 64 (8 * (j + 0)), 8⟩) (Region.contains_self _ 8) (fun r hr => ?_) (by decide)]
        · exact Mem.readW_writeW_self64 _ _ _
        · rw [List.mem_singleton.mp hr]
          show Region.Disjoint _ ⟨s.sp + BitVec.ofNat 64 (8 * (j + 1)), _⟩
          exact Offset.disjoint _ (by omega) (by omega) (by omega)
      | succ i =>
        have := hv i (by simp only [List.length_cons] at hi; omega)
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact this

/-- `e` is `s` at the entry of a function called in a frame of `bytes` bytes,
with the permissions of `s`. -/
structure Lowered (bytes : Nat) (s e : State) : Prop where
  sp : e.sp = s.sp - BitVec.ofNat 64 bytes
  gpr : ∀ q, q ∉ linkRegs → e.gpr q = s.gpr q
  dit : e.dit = s.dit
  syms : e.syms = s.syms
  v : e.v = s.v
  rd : e.rd = s.rd
  wr : e.wr = s.wr
  mem : Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s.mem e.mem

/-- What `forwardSlots` leaks around its callee's `t`, from `sp`. -/
def fwdTrace (sp : Addr) (bytes : Nat) (fns : List String) (t : List Leak) : List Leak :=
  .addr (sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length)) ::
    slotTrace (sp - BitVec.ofNat 64 bytes) 0 fns ++ t ++
      [.addr (sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length))]

variable {bytes : Nat} {fns : List String}

/-- The state of `forwardSlots`'s callee on its entry, and the run of
`forwardSlots` that a run of the callee from it is. -/
theorem forwardSlots_entry (hb : 8 * (fns.length + 1) ≤ bytes ∧ bytes < 4096 ∧ bytes % 16 = 0) {s : State}
    {st : Nat} (hr : st + bytes ≤ s.sp.toNat)
    (hw : ∀ r ∈ s.wr, (below s.sp (st + bytes)).Disjoint r) :
    ∃ e, Lowered bytes s e ∧
      SlotInv (slotOffs fns) e.sp st 0 (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) ∧
      ∀ {c : Prog isa} {t : List Leak} {s₃ : State} (name : String), 16 * c.aarch64Depth ≤ st →
        Exec isa c (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) t s₃ → abiPreserved e s₃ →
        ∃ s', Exec isa (forwardSlots bytes fns name c) s (fwdTrace s.sp bytes fns t) s' ∧ abiPreserved s s' ∧
          s'.gpr .x0 = s₃.gpr .x0 ∧ Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem s'.mem := by
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have hsp := s.sp.isLt
  let a : State := allocated bytes s
  have ha : isa.push (.alloc bytes) s = some a := by
    simp only [isa, push, show 0 < bytes by omega, hb2, hb3, show bytes ≤ s.sp.toNat by omega, and_self, ite_true]
    rfl
  have hasp : a.sp = s.sp - BitVec.ofNat 64 bytes := rfl
  have hin : InRegions a.wr (a.sp + BitVec.ofNat 64 (8 * fns.length)) 8 :=
    ⟨⟨a.sp, bytes⟩, List.mem_cons_self .., Offset.contains_base _ (by omega) (by omega)⟩
  let b : State := { a with mem := a.mem.writeW (a.sp + BitVec.ofNat 64 (8 * fns.length)) (a.gpr .x30) }
  have hb' : exec (.strSp .x30 (8 * fns.length)) a = some b :=
    Proof.Bignum.AArch64.exec_storeSp ⟨by omega, by omega⟩ hin
  obtain ⟨z, ez, hz, hzg, hzf, hzv⟩ := stores_run hb2 (fns := fns) (j := 0) (s := b) (List.mem_cons_self ..) (by omega)
  obtain ⟨y, hy⟩ : ∃ y, isa.call z = some y := ⟨_, rfl⟩
  have hyv : y.v = s.v ∧ y.dit = s.dit ∧ y.syms = s.syms := by
    simp only [isa, VG.AArch64.call, Option.some.injEq] at hy
    subst hy
    rw [hz]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨yr, yw, ys, ym, yg⟩ := call_eq hy
  have zr : z.rd = s.rd := by rw [hz]; rfl
  have zw : z.wr = ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr := by rw [hz]; rfl
  have zs : z.sp = s.sp - BitVec.ofNat 64 bytes := by rw [hz]; rfl
  have hframe : Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s.mem z.mem := by
    refine Frame.trans ((Frame.refl _ s.mem).writeW (List.mem_singleton_self _) (a.gpr .x30)
      (b := a.sp + BitVec.ofNat 64 (8 * fns.length)) (Offset.contains_base _ (by omega) (by omega)))
      (Frame.sub hzf fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    rw [List.mem_singleton.mp hr]
    exact Offset.sub_base _ (by omega)
  let e : State := y.withRegions s.rd s.wr
  have hslot : ∀ p ∈ slotOffs fns, ∃ i, ∃ h : i < fns.length, p = (8 * i, fns[i]) := fun p hp => by
    obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp
    have h := List.mem_zipIdx hi
    exact ⟨i, by omega, by simpa using h.2.2⟩
  have hesp : e.sp = s.sp - BitVec.ofNat 64 bytes := ys.trans zs
  have hsub : Region.Sub (below (s.sp - BitVec.ofNat 64 bytes) st) (below s.sp (st + bytes)) := below_below _ _ _
  have hfsub : Region.Sub ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ (below s.sp (st + bytes)) :=
    Offset.sub_below _ (by omega) (by omega)
  have hx30 : z.mem.readW (s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length)) 64 = s.gpr .x30 := by
    rw [hzf.readW (r := ⟨s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length), 8⟩)
      (Region.contains_self _ 8) (fun r hr => ?_) (by decide)]
    · exact Mem.readW_writeW_self64 _ _ _
    · rw [List.mem_singleton.mp hr]
      show Region.Disjoint _ ⟨s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * 0), _⟩
      exact (Offset.disjoint _ (by omega) (by omega) (by omega)).symm
  refine ⟨e, ⟨hesp, fun q hq => ?_, hyv.2.1, hyv.2.2, hyv.1, rfl, rfl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show y.gpr q = _
    rw [yg q hq, hzg q (by rintro rfl; exact hq (by decide))]
    rfl
  · show Frame _ _ y.mem
    rw [ym]; exact hframe
  · show y.sp = y.sp - BitVec.ofNat 64 0
    simp
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := hslot p hp
    refine ⟨⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩, List.mem_append_left _ (List.mem_cons_self ..), ?_⟩
    rw [hesp]
    exact Offset.contains_base _ (by omega) (by omega)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := hslot p hp
    show y.mem.readW (e.sp + _) 64 = y.syms _
    rw [ym, hesp, hyv.2.2]
    have := hzv i hi
    rw [Nat.zero_add] at this
    exact this
  · intro p hp r hr'
    obtain ⟨i, hi, rfl⟩ := hslot p hp
    refine ((hw r hr').sub_left fun x hx => hfsub x ?_)
    rw [hesp] at hx
    exact Offset.sub_base _ (by omega) x hx
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := hslot p hp
    exact Offset.disjoint_below _ (by omega)
  · intro c t s₃ name hd he hab
    -- The frame writable, as `forwardSlots` runs it.
    have hwide := Exec.widen he (rd := s.rd) (wr := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) (by
        refine Covers.of_mem fun r hr' => ?_
        simp only [State.withRegions_rd, State.withRegions_wr, List.cons_append, List.mem_cons, List.mem_append] at hr' ⊢
        exact hr'.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h))
      (Covers.of_mem fun r hr' => List.mem_cons_of_mem _ hr')
    have hyy : (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr).withRegions s.rd
        (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) = y := by
      show y.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) = y
      rw [← zr, ← zw, ← yr, ← yw]
      rfl
    rw [hyy] at hwide
    let w : State := s₃.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)
    have hwsp : w.sp = s.sp - BitVec.ofNat 64 bytes := hab.2.1.trans hesp
    have hret : isa.ret y w = some w := by
      simp only [isa, ret]
      exact ite_eq_left (hab.1 .x30 (by decide))
    -- The return address, which the callee keeps.
    have hk : s₃.mem.readW (s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length)) 64 = s.gpr .x30 := by
      rw [(Exec.frameSp he (by omega)).readW (r := ⟨s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length), 8⟩)
        (Region.contains_self _ 8) (fun r hr' => ?_) (by decide)]
      · show y.mem.readW _ _ = _
        rw [ym, hx30]
      · rcases List.mem_append.mp hr' with hr' | hr'
        · refine (hw r hr').sub_left fun x hx => hfsub x ?_
          exact Offset.sub_base _ (by omega) x hx
        · rw [List.mem_singleton.mp hr', State.withRegions_sp, hesp]
          exact Offset.disjoint_below _ (by omega)
    let w' : State := w.write .x .x30 (s.gpr .x30)
    have hld : exec (.ldrSp .x30 (8 * fns.length)) w = some w' := by
      simp only [reduceExec, show 8 * fns.length % 8 = 0 ∧ 8 * fns.length < 32768 from ⟨by omega, by omega⟩, and_self,
        ite_true, State.load, hwsp]
      rw [ite_eq_left ⟨⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩, List.mem_append_right _ (List.mem_cons_self ..),
        Offset.contains_base _ (by omega) (by omega)⟩]
      simp only [Mem.readW] at hk
      exact congrArg (fun v => some (w.write .x .x30 v)) hk
    have hpop : isa.pop (.free bytes) a w' = some { w' with
        sp := w'.sp + BitVec.ofNat 64 bytes, wr := w'.wr.tail, mem := lose w'.mem w'.sp bytes w'.unknowns,
        unknowns := fun n => w'.unknowns (n + bytes / 4) } := by
      have h1 : w'.sp = a.sp := hwsp
      have h2 : w'.wr = a.wr := rfl
      have h3 : a.wr.head? = some ⟨a.sp, bytes⟩ := rfl
      simp only [isa, pop]
      exact ite_eq_left ⟨by omega, hb2, hb3, h1, h2, h3⟩
    have hblk : Exec isa (.block (.strSp .x30 (8 * fns.length) :: storeAddrs 0 fns)) a
        (.addr (s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length)) ::
          slotTrace (s.sp - BitVec.ofNat 64 bytes) 0 fns) z :=
      .block (by
        simp only [execBlock, isa, hb']
        rw [show execBlock isa (storeAddrs 0 fns) b = _ from ez]
        rfl)
    have hblk' : Exec isa (.block [.ldrSp .x30 (8 * fns.length)]) w
        [.addr (s.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * fns.length))] w' :=
      .block (by simp only [execBlock, isa, hld, Option.map_some, addrs, hwsp, List.map_cons, List.map_nil, List.append_nil])
    have hrun := Exec.frame ha (Exec.seq hblk (Exec.seq (Exec.call (name := name) hy hwide hret) hblk')) hpop
    have hl : w'.sp = s.sp - BitVec.ofNat 64 bytes := hwsp
    have htr : ∀ {f : State} {u : List Leak}, Exec isa (forwardSlots bytes fns name c) s u f →
        u = fwdTrace s.sp bytes fns t → Exec isa (forwardSlots bytes fns name c) s (fwdTrace s.sp bytes fns t) f :=
      fun h e => e ▸ h
    refine ⟨_, htr hrun ?_, ⟨fun q hq => ?_, ?_, fun q hq => ?_⟩, ?_, ?_⟩
    · simp only [addrs, fwdTrace, List.map_nil, List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
    · show w'.gpr q = s.gpr q
      by_cases h30 : q = .x30
      · subst h30; simp [w', State.write]
      · have : w'.gpr q = s₃.gpr q := by simp [w', w, State.write, h30]
        rw [this, hab.1 q hq]
        show y.gpr q = _
        have hnl : q ∉ linkRegs := by
          revert h30 hq; cases q <;> decide
        rw [yg q hnl, hzg q (by rintro rfl; exact hnl (by decide))]
        rfl
    · show w'.sp + BitVec.ofNat 64 bytes = s.sp
      rw [hl, BitVec.sub_add_cancel]
    · show (s₃.v q).extractLsb' 0 64 = _
      rw [hab.2.2 q hq]
      show (y.v q).extractLsb' 0 64 = _
      rw [hyv.1]
    · show w'.gpr .x0 = _
      simp [w', w, State.write]
    · show Frame _ s₃.mem (lose w'.mem w'.sp bytes w'.unknowns)
      rw [hl]
      exact lose_frame _ _ _ _

/-- What is verified of `c` against `K` is verified of `c'`, which calls the
functions `fns` through slots, called by `forwardSlots` with their addresses,
against a contract `K'` that gives `K`'s at the callee's entry, and has the
addresses public. -/
theorem Verified.forwardSlots {K K' : Contract isa} {c c' : Prog isa} {st : Nat} {name : String}
    (hv : Verified target c K) (hc : Slotted (slotOffs fns) 0 c c')
    (hd : 16 * c.aarch64Depth ≤ st) (hb : 8 * (fns.length + 1) ≤ bytes ∧ bytes < 4096 ∧ bytes % 16 = 0)
    (hroom : ∀ s, K'.pre s → st + bytes ≤ s.sp.toNat ∧ ∀ r ∈ s.wr, (below s.sp (st + bytes)).Disjoint r)
    (hpre : ∀ s e, K'.pre s → Lowered bytes s e → K.pre e)
    (hpost : ∀ s e s₃ s', K'.pre s → Lowered bytes s e → K.post e s₃ → s'.gpr .x0 = s₃.gpr .x0 →
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem s'.mem → K'.post s s')
    (hpub : ∀ s₁ s₂ e₁ e₂, K'.pre s₁ → K'.pre s₂ → Lowered bytes s₁ e₁ → Lowered bytes s₂ e₂ → K'.pub s₁ s₂ →
      K.pub e₁ e₂ ∧ s₁.sp = s₂.sp ∧ ∀ f, f ∈ fns ∨ f ∈ Scrub.inames c → s₁.syms f = s₂.syms f)
    (hsat : ∃ s, K'.pre s) : Verified target (forwardSlots bytes fns name c') K' := by
  obtain ⟨hcor, hct, -⟩ := hv
  -- A run of `c`, from the entry with the slots readable.
  have key : ∀ s, K'.pre s → ∃ e t s₃, Lowered bytes s e ∧
      SlotInv (slotOffs fns) e.sp st 0 (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) ∧
      Exec isa c e t s₃ ∧ K.post e s₃ ∧
      Exec isa c (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) t
        (s₃.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) ∧
      ∀ {u : List Leak}, Exec isa c' (e.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) u
        (s₃.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) →
        ∃ s', Exec isa (Impl.ForwardCall.AArch64.forwardSlots bytes fns name c') s (fwdTrace s.sp bytes fns u) s' ∧
          abiPreserved s s' ∧ s'.gpr .x0 = s₃.gpr .x0 ∧
          Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem s'.mem := by
    intro s hs
    obtain ⟨hr, hw⟩ := hroom s hs
    obtain ⟨e, hl, hi, hrun⟩ := forwardSlots_entry (fns := fns) hb hr hw
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor e (hpre s e hs hl)
    have hwide := Exec.widen he (rd := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) (wr := s.wr)
      (by
        rw [hl.rd, hl.wr]
        exact Covers.of_mem fun r hr' => List.mem_cons_of_mem _ hr')
      (by rw [hl.wr]; exact Covers.refl _)
    exact ⟨e, t, s₃, hl, hi, he, hq, hwide, fun hu =>
      hrun (s₃ := s₃.withRegions (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.rd) s.wr) name (by rw [hc.depth]; exact hd) hu ha⟩
  have hD : ∀ s, K'.pre s → st < 2 ^ 64 := fun s hs => by
    have := (hroom s hs).1
    have := s.sp.isLt
    omega
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp x₁ x₂ => ?_, hsat⟩
  · obtain ⟨e, t, s₃, hl, hi, he, hq, hw, hrun⟩ := key s hs
    obtain ⟨-, u, f, -⟩ := hc.run₂ (by omega) (hD s hs) hi hi (fun _ _ => rfl) (fun _ _ => rfl) hw hw rfl (r₁ := []) (r₂ := [])
    obtain ⟨s', hx, ha, h0, hm⟩ := hrun f
    exact ⟨_, s', hx, ha, hpost s e s₃ s' hs hl hq h0 hm⟩
  · obtain ⟨e₁, u₁, r₁, l₁, i₁, f₁, -, w₁, g₁⟩ := key s₁ h₁
    obtain ⟨e₂, u₂, r₂, l₂, i₂, f₂, -, w₂, g₂⟩ := key s₂ h₂
    obtain ⟨hpe, hsp, hf⟩ := hpub s₁ s₂ e₁ e₂ h₁ h₂ l₁ l₂ hp
    have hu := hct _ _ _ _ _ _ (hpre s₁ e₁ h₁ l₁) (hpre s₂ e₂ h₂ l₂) hpe f₁ f₂
    subst hu
    have he : e₂.sp = e₁.sp := by rw [l₁.sp, l₂.sp, hsp]
    rw [he] at i₂
    obtain ⟨-, u, a₁, a₂⟩ := hc.run₂ (by omega) (hD s₁ h₁) i₁ i₂ (fun p hp' => by
      obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp'
      show e₁.syms n = e₂.syms n
      rw [l₁.syms, l₂.syms]
      exact hf n (.inl (List.fst_mem_of_mem_zipIdx hi))) (fun n hn => by
      show e₁.syms n = e₂.syms n
      rw [l₁.syms, l₂.syms]
      exact hf n (.inr hn)) w₁ w₂ rfl (r₁ := []) (r₂ := [])
    obtain ⟨_, y₁, -⟩ := g₁ a₁
    obtain ⟨_, y₂, -⟩ := g₂ a₂
    rw [(Exec.det x₁ y₁).1, (Exec.det x₂ y₂).1, hsp]

/-! ## Contracts of functions whose arguments are all in registers -/

section
variable {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The public data of a contract with functions of public address. -/
theorem pub_withFns {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {x : String} {xs : List String} {s₁ s₂ : State} :
    (sig.contract (A.withFns (x :: xs)) pre post wa st leak).pub s₁ s₂ ↔
      (sig.contract A pre post wa st leak).pub s₁ s₂ ∧ ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f := by
  simp only [Sig.contract, Abi.withFns]
  split
  · simp
  · cases leak with
    | none =>
      exact ⟨fun ⟨⟨a, f⟩, b⟩ => ⟨⟨a, b⟩, f⟩, fun ⟨⟨a, b⟩, f⟩ => ⟨⟨a, f⟩, b⟩⟩
    | some g =>
      exact ⟨fun ⟨⟨⟨a, f⟩, l⟩, b⟩ => ⟨⟨⟨a, l⟩, b⟩, f⟩, fun ⟨⟨⟨a, l⟩, b⟩, f⟩ => ⟨⟨⟨a, f⟩, l⟩, b⟩⟩

theorem Lowered.args {bytes : Nat} {s e : State} (h : Lowered bytes s e) (sig : Sig) : regArgs sig e = regArgs sig s :=
  List.map_congr_left fun q hq => h.gpr q fun hl => by
    have := List.mem_of_mem_take hq
    revert hl this
    cases q <;> decide

/-- What a contract says of the stack. -/
theorem room_regs {bytes : Nat} (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) (hb : 0 < bytes)
    {s : State} (hs : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s) :
    st + bytes ≤ s.sp.toNat ∧
      ∀ b ∈ Sig.bufs sig.params (regArgs sig s), (below s.sp (st + bytes)).Disjoint b.1 := by
  obtain ⟨hw, -, -, -, hd, -, -⟩ := (pre_regs' hk hl).mp (pre_consts.mp hs).1
  refine ⟨by rcases hw with h | h <;> [omega; exact h], fun b hb' => hd _ ?_ b hb'⟩
  rw [stackBelow_pos _ (by omega)]
  exact List.mem_singleton_self _

/-- A buffer is what it was at the callee's entry. -/
theorem Lowered.buf {bytes : Nat} {s e : State} (h : Lowered bytes s e)
    (hd : ∀ b ∈ Sig.bufs sig.params (regArgs sig s), (below s.sp (st + bytes)).Disjoint b.1) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ a, b.1.Contains a 1 → e.mem a = s.mem a := fun b hb a ha =>
  h.mem a fun r hr hc => by
    rw [List.mem_singleton.mp hr] at hc
    exact hd b hb a (Offset.sub_below _ (by omega) (by omega) a hc) ha

theorem Lowered.contract_pre {bytes : Nat} (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hb : 0 < bytes)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s e : State} (hs : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s)
    (h : Lowered bytes s e) : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa st leak).pre e := by
  obtain ⟨hr, hd⟩ := room_regs hk hl hb hs
  obtain ⟨hs', hcd, hch, hct, hca⟩ := pre_consts.mp hs
  obtain ⟨-, hrd, hwr, hpw, -, hfit, hp⟩ := (pre_regs' hk hl).mp hs'
  have hR : below s.sp (st + bytes) ∈ abi.reserved (st + bytes) s := by
    show _ ∈ stackBelow s.sp (st + bytes)
    rw [stackBelow_pos _ (by omega)]
    exact List.mem_singleton_self _
  have hA : regArgs sig (stripConsts (c₀ :: cs) e) = regArgs sig (stripConsts (c₀ :: cs) s) := h.args sig
  have hst : ∀ r ∈ stackBelow e.sp st, Region.Sub r (below s.sp (st + bytes)) := fun r hr' => by
    rcases Nat.eq_zero_or_pos st with h0 | h0
    · subst h0; simp [stackBelow] at hr'
    · rw [stackBelow_pos _ h0, List.mem_singleton] at hr'
      rw [hr', h.sp]
      exact below_below _ _ _
  refine pre_consts.mpr ⟨(pre_regs' hk hl).mpr ⟨.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun t ht => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [stripConsts_sp, h.sp, toNat_sub_ofNat' (by omega)]
    omega
  · rw [hA, ← hrd]
    show e.rd.take (e.rd.length - _) = s.rd.take (s.rd.length - _)
    rw [h.rd]
  · rw [hA, ← hwr]
    exact h.wr
  · rw [hA]; exact hpw
  · rw [hA]
    exact fun r hr' a ha => (hd a ha).sub_left (hst r hr')
  · rw [hA]; exact hfit
  · rw [hA]
    exact hpre _ _ _ (regArgs_length sig _ hk) (fun b hb' a ha => (h.buf hd b hb' a ha).symm) hp
  · show e.rd.drop (e.rd.length - _) = Abi.constRegions (fun name => e.syms name) _
    rw [h.rd, h.syms]
    exact hcd
  · intro c hc i hi
    show e.mem.readW (e.syms c.1 + _) 64 = _
    have hh := hch c hc i hi
    rw [h.syms, ← hh]
    have hmem : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ constRegs (c₀ :: cs) s := List.mem_map.mpr ⟨c, hc, rfl⟩
    refine h.mem.readW (r := ⟨s.syms c.1, 8 * c.2.length⟩) ?_ (fun r hr' => ?_) (by decide)
    · have := (hct _ hmem).1
      exact Offset.contains_base _ (by omega) (by
        have : (s.syms c.1).toNat + 8 * c.2.length ≤ 2 ^ 64 := this
        omega)
    · rw [List.mem_singleton.mp hr']
      exact ((hct _ hmem).2.2 _ hR).sub_right (Offset.sub_below _ (by omega) (by omega))
  · have ht' : t ∈ constRegs (c₀ :: cs) s := by
      have e' : constRegs (c₀ :: cs) e = constRegs (c₀ :: cs) s := by
        show Abi.constRegions (fun name => e.syms name) _ = _
        rw [h.syms]
      rw [← e']; exact ht
    exact (hct t ht').1
  · have ht' : t ∈ constRegs (c₀ :: cs) s := by
      have e' : constRegs (c₀ :: cs) e = constRegs (c₀ :: cs) s := by
        show Abi.constRegions (fun name => e.syms name) _ = _
        rw [h.syms]
      rw [← e']; exact ht
    rw [h.wr]
    exact (hct t ht').2.1
  · have ht' : t ∈ constRegs (c₀ :: cs) s := by
      have e' : constRegs (c₀ :: cs) e = constRegs (c₀ :: cs) s := by
        show Abi.constRegions (fun name => e.syms name) _ = _
        rw [h.syms]
      rw [← e']; exact ht
    exact fun r hr' => ((hct t ht').2.2 _ hR).sub_right (hst r hr')
  · show ∀ t ∈ Abi.constRegions (fun name => e.syms name) _, _
    rw [h.syms]
    exact hca

theorem Lowered.contract_pub {bytes : Nat} (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hb : 0 < bytes) (hleak : Sig.LeakLocal abi.ptrBits sig leak) {s₁ s₂ e₁ e₂ : State}
    (h₁ : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s₁)
    (h₂ : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s₂)
    (l₁ : Lowered bytes s₁ e₁) (l₂ : Lowered bytes s₂ e₂)
    (hp : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pub s₁ s₂) :
    (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa st leak).pub e₁ e₂ ∧ s₁.sp = s₂.sp := by
  obtain ⟨hp, hsy⟩ := pub_consts.mp hp
  obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, hpa, -⟩ := (pub_regs hk).mp hp
  have b₁ := l₁.buf (room_regs hk hl hb h₁).2
  have b₂ := l₂.buf (room_regs hk hl hb h₂).2
  refine ⟨pub_consts.mpr ⟨(pub_regs hk).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, fun c hc => ?_⟩, hsp⟩
  · rw [l₁.sp, l₂.sp, hsp]
  · rw [l₁.dit, l₂.dit, hdit]
  · cases leak with
    | none => trivial
    | some f =>
      show Curry.apply _ f (regArgs sig e₁) e₁.mem = Curry.apply _ f (regArgs sig e₂) e₂.mem
      rw [l₁.args, l₂.args, hleak _ _ _ (regArgs_length sig s₁ hk) b₁, hleak _ _ _ (regArgs_length sig s₂ hk) b₂]
      exact hlk
  · rw [l₁.args, l₂.args]; exact hpa
  · intro R hR
    rw [Sig.descs_of_noLists 64 _ _ hl] at hR
    exact absurd hR List.not_mem_nil
  · rw [l₁.syms, l₂.syms]; exact hsy c hc

/-- `Verified.forwardSlots` for a function whose arguments are all in
registers and which reads the tables `c₀ :: cs`, whose code calls indirectly
only the functions `g :: gs`. -/
theorem Verified.forwardSlotsC {bytes : Nat} {name g : String} {gs fns : List String} {c c' : Prog isa}
    (hv : Verified target c (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (g :: gs)) pre post wa st leak))
    (hc : Slotted (slotOffs fns) 0 c c') (hin : ∀ n ∈ Scrub.inames c, n ∈ g :: gs)
    (hd : 16 * c.aarch64Depth ≤ st) (hb : 8 * (fns.length + 1) ≤ bytes ∧ bytes < 4096 ∧ bytes % 16 = 0)
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x → Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (VG.Impl.ForwardCall.AArch64.forwardSlots bytes fns name c')
      (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (g :: gs ++ fns)) pre post wa (st + bytes) leak) := by
  have h0 : 0 < bytes := by omega
  have hrm := fun s hs => room_regs (pre := pre) (post := post) (wa := wa) (st := st) (leak := leak) (c₀ := c₀) (cs := cs)
    hk hl h0 (s := s) hs
  refine Verified.forwardSlots hv hc hd hb (fun s hs => ?_) (fun s e hs l => ?_) (fun s e s₃ s' hs l hq h0' hm => ?_)
    (fun s₁ s₂ e₁ e₂ h₁ h₂ l₁ l₂ hp => ?_) hsat
  · obtain ⟨hr, hd⟩ := hrm s hs
    refine ⟨hr, fun r hr' => ?_⟩
    have hs' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (st + bytes) leak).pre s := hs
    have hwr := ((pre_regs' hk hl).mp (pre_consts.mp hs').1).2.2.1
    rw [show s.wr = _ from hwr] at hr'
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hr'
    exact hd b (List.mem_filter.mp hb').1
  · exact Lowered.contract_pre (post := post) (wa := wa) (leak := leak) hk hl h0 hpre hs l
  · have hd := (hrm s hs).2
    have hq' := (post_regs (pre := pre) (wa := wa) (stack := st) (leak := leak) hk).mp hq
    refine (post_regs (pre := pre) (wa := wa) (stack := st + bytes) (leak := leak) hk).mpr ?_
    rw [l.args] at hq'
    rw [h0']
    have hlen := regArgs_length sig s hk
    refine hpostR _ _ _ _ _ hlen (fun b hb' a ha => ?_) (hpost _ _ s.mem _ _ hlen (l.buf hd) hq')
    exact (hm a fun r hr hc => by
      rw [List.mem_singleton.mp hr] at hc
      exact hd b hb' a (Offset.sub_below _ (by omega) (by omega) a hc) ha).symm
  · obtain ⟨hp, hf⟩ := pub_withFns.mp hp
    obtain ⟨hpe, hsp⟩ := Lowered.contract_pub hk hl h0 hleak h₁ h₂ l₁ l₂ hp
    refine ⟨pub_withFns.mpr ⟨hpe, fun f hf' => ?_⟩, hsp, fun f hf' => hf f ?_⟩
    · rw [l₁.syms, l₂.syms]
      exact hf f (List.mem_append_left _ hf')
    · exact hf'.elim (fun h => List.mem_append_right (g :: gs) h) fun h => List.mem_append_left fns (hin f h)

end

end VG.AArch64
