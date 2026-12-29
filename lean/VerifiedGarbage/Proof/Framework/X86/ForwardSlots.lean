module

public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.SymFrame
public import VerifiedGarbage.Proof.Framework.X86.CallWipe
public import VerifiedGarbage.Impl.CallFwd.X86Slots
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Code whose calls are made through slots, and its callers (x86, 32-bit)

A function generic over the functions it calls directly is one function per
choice of them. Called through slots above its arguments instead
(`Impl.CallFwd.X86.slotCall`: `mov eax, [esp + d]; call eax`), they are its
caller's choice, and it is one function.
`Slotted slots off c c'` says that `c'` is `c` with some of its direct calls
made through `slots`, wherever they are: in its frames, and in the functions
it calls. The slots are named by their offset from `esp` on entry, and `off`
is how far `esp` is below that.

The x86 model has no call through memory: the slot's word goes through
`eax`, so the callee is entered with its address in `eax`, where the direct
call leaves `eax` as it was. A function called so must not read `eax` before
it writes it: its code starts with `mov eax, src` for a `src` that does not
read `eax` (`eaxFirst`), so that it runs from either state alike
(`Exec.setEax`).

The slots hold the addresses of their functions and nothing writes them, as
`c` writes only its regions and the stack below `esp` (`Exec.frameSp`): so
a run of `c` is one of `c'`, to the same state, whose leakage adds the
slots' addresses and their functions' (`Slotted.run₂`).

## A function that calls its callees through slots

A function `c'` whose calls of the functions `fns` are calls through slots
above its arguments (`Slotted`) can be shared by callers
that call different functions: each caller stores the addresses of its
callees in the slots (`Impl.CallFwd.X86.callFwdS`).

`c'`'s contract is `slotContract K m fns`: `K`, for a function whose
arguments take `m` four-byte slots, with one more read-only region last in
`rd`, the `4 * fns.length` bytes above the arguments, holding the addresses
of `fns`, on which two runs agree. `SlotVerified.of_slotted` proves it from
`K`'s proof of the code `c` that calls `fns` directly: `c` runs from the
state without the slots' region (`dropSlot`) as it does with it
(`Exec.widen`), and a run of `c` is one of `c'` (`Slotted.run₂`).

Its callers call it by `callFwdS`, which copies their arguments into a frame,
as `callFwd` does (`CallFwd.lean`), and stores the addresses of `fns` above
them, from the frame's word `K` up (`K` at least the number of argument
slots, the frame `frameSize K` bytes): so that callers whose arguments take
fewer slots can put the slots where others do. `Verified.callFwdS` gives the caller the callee's contract, for the
stack the frame adds, with the addresses of `fns` public (`Abi.withFns`), on
which the callee's constant time depends; `verifiedScrubbedSlotted` adds the
cleanup of the caller's whole stack.
-/

@[expose] public section

namespace VG.X86

open VG.Impl.CallFwd.X86 (slotCall srcFree movEax? eaxFirst)

/-! ## Code that writes `eax` first -/

theorem movEax?_eq {i : Instr} {src : Src} (h : movEax? i = some src) : i = .mov .eax src := by
  unfold movEax? at h
  split at h
  · cases h; rfl
  · cases h

theorem setReg_setReg_eax (s : State) (v w : BitVec 32) :
    (s.setReg .eax v).setReg .eax w = s.setReg .eax w := by
  simp only [State.setReg, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .eax <;> simp [e]

theorem readSrc_setEax {s : State} {v : BitVec 32} {src : Src} (h : srcFree src = true) :
    readSrc (s.setReg .eax v) src = readSrc s src ∧ srcAddrs (s.setReg .eax v) src = srcAddrs s src := by
  have hea : ∀ m : MemOp, m.base ≠ .eax → (s.setReg .eax v).ea m = s.ea m := fun m hm => by
    simp [State.ea, State.setReg, hm]
  cases src with
  | reg r =>
    simp only [srcFree, bne_iff_ne, ne_eq] at h
    exact ⟨by simp [readSrc, State.setReg, h], rfl⟩
  | imm _ => exact ⟨rfl, rfl⟩
  | mem m =>
    simp only [srcFree, bne_iff_ne, ne_eq] at h
    exact ⟨by simp only [readSrc, hea m h]; rfl, by simp only [srcAddrs, hea m h]⟩

theorem execBlock_cons_congr {i : Instr} {is : List Instr} {s₁ s₂ : State}
    (he : isa.exec i s₁ = isa.exec i s₂) (ha : isa.addrs i s₁ = isa.addrs i s₂) :
    execBlock isa (i :: is) s₁ = execBlock isa (i :: is) s₂ := by
  have he' : exec i s₁ = exec i s₂ := he
  have ha' : addrs i s₁ = addrs i s₂ := ha
  simp only [execBlock]
  rw [he', ha']

/-- Code that writes `eax` first runs alike whatever `eax` holds on entry. -/
theorem Exec.setEax : ∀ {c : Prog isa}, eaxFirst c = true → ∀ {s s' : State} {t : List Leak} (v : BitVec 32),
    Exec isa c s t s' → Exec isa c (s.setReg .eax v) t s'
  | .block [], h, _, _, _, _, _ => by simp [eaxFirst] at h
  | .block (i :: is), h, s, _, _, v, e => by
    simp only [eaxFirst] at h
    split at h
    · rename_i src hs
      obtain rfl := movEax?_eq hs
      obtain ⟨h₁, h₂⟩ := readSrc_setEax (s := s) (v := v) h
      cases e with
      | block e =>
        refine .block ?_
        rw [execBlock_cons_congr (s₂ := s) ?_ ?_]
        · exact e
        · show (readSrc _ src).map _ = (readSrc _ src).map _
          rw [h₁]
          cases readSrc s src <;> simp [setReg_setReg_eax]
        · exact h₂
    · cases h
  | .seq a _, h, _, _, _, v, e => by
    simp only [eaxFirst] at h
    cases e with
    | seq e₁ e₂ => exact .seq (Exec.setEax h v e₁) e₂
  | .ite .., h, _, _, _, _, _ | .loop .., h, _, _, _, _, _ | .call .., h, _, _, _, _, _
  | .frame .., h, _, _, _, _, _ | .icall .., h, _, _, _, _, _ => by simp [eaxFirst] at h

theorem callEntry_setEax (s : State) (v : BitVec 32) :
    (s.setReg .eax v).callEntry = s.callEntry.setReg .eax v := by
  simp only [State.callEntry, State.setReg, State.mk.injEq, reduceCtorEq, ↓reduceIte, and_true]
  funext r
  by_cases e : r = .esp
  · subst e; simp
  · by_cases e' : r = .eax
    · subst e'; simp
    · simp [e, e']

theorem ret_setEax (s₁ s₂ : State) (v : BitVec 32) : isa.ret (s₁.setReg .eax v) s₂ = isa.ret s₁ s₂ := by
  simp [isa, ret, State.setReg]

/-! ## Frames of a fixed size -/

/-- Whether a frame's push moves `esp` by exactly `frameBytes i`: every
push but `allocDyn`'s. -/
def fixedFrame : Instr → Bool
  | .allocDyn .. => false
  | _ => true

theorem push_esp_fixed {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (hi : fixedFrame i = true) :
    s₁.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (frameBytes i) := by
  obtain ⟨n, hn, he, -, -, -⟩ := push_frame h
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case allocDyn => simp [fixedFrame] at hi
  case push rs =>
    obtain ⟨-, -, -, rfl⟩ := push_some (rs := rs) (by simpa only [isa, push] using h)
    exact pushed_esp rs s
  case alloc bytes =>
    split at h <;> cases h
    simp [State.setReg, frameBytes]
  case mmxEnter =>
    split at h <;> cases h
    simp [frameBytes]
  case mcdtEnter d =>
    split at h <;> cases h
    rename_i hc
    simp [State.setReg, Ne.symm hc.1, frameBytes]
  case symPush d name =>
    split at h <;> cases h
    rename_i hc
    simp [State.setReg, arithFlags, Ne.symm hc.1, frameBytes]

/-! ## The relation -/

/-- `c'` is `c`, which runs with `esp` at `off` bytes below its value on
entry, with direct calls of `n`, whose code writes `eax` first, made through
a slot `(j, n)` of `slots`, the word at `j` from `esp` on entry, and the
names of calls of code that is changed so changed. -/
inductive Slotted (slots : List (Nat × String)) : Nat → Prog isa → Prog isa → Prop
  | refl {off : Nat} (c : Prog isa) : Slotted slots off c c
  | slot {off j : Nat} {n : String} (b : Prog isa) :
      (j, n) ∈ slots → eaxFirst b = true → Slotted slots off (.call n b) (slotCall (off + j) n b)
  | seq {off : Nat} {a b a' b' : Prog isa} :
      Slotted slots off a a' → Slotted slots off b b' → Slotted slots off (.seq a b) (.seq a' b')
  | ite {off : Nat} {t e t' e' : Prog isa} (k : Cond) :
      Slotted slots off t t' → Slotted slots off e e' → Slotted slots off (.ite k t e) (.ite k t' e')
  | loop {off : Nat} {b b' : Prog isa} (k : Cond) :
      Slotted slots off b b' → Slotted slots off (.loop b k) (.loop b' k)
  | call {off : Nat} {b b' : Prog isa} (n n' : String) :
      Slotted slots (off + 4) b b' → Slotted slots off (.call n b) (.call n' b')
  | frame {off : Nat} {b b' : Prog isa} (i j : Instr) (h : Slotted slots (off + frameBytes i) b b')
      (hi : fixedFrame i = true := by decide) : Slotted slots off (.frame i b j) (.frame i b' j)

/-! ## What the code with slots keeps -/

namespace Slotted

variable {slots : List (Nat × String)} {off : Nat} {c c' : Prog isa}

theorem stackUse_eq (h : Slotted slots off c c') : stackUse c' = stackUse c := by
  induction h with
  | refl => rfl
  | slot => simp [slotCall, stackUse]
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [stackUse, iha, ihb]
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => simp only [stackUse, ih]

theorem instrs_sub (h : Slotted slots off c c') :
    ∀ i ∈ instrs c', i ∈ instrs c ∨ (∃ d, i = .mov .eax (.mem ⟨.esp, d⟩)) ∨ i = .callr .eax := by
  induction h with
  | refl => exact fun i hi => .inl hi
  | slot =>
    intro i hi
    simp only [slotCall, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | hi
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)
    · exact .inl hi
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    intro i hi
    simp only [instrs, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · rcases iha i hi with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases ihb i hi with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | loop _ _ ih | call _ _ _ ih => exact ih
  | frame _ _ _ _ ih =>
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with (rfl | hi) | (rfl | hi)
    · exact .inl (.inl (.inl rfl))
    · rcases ih i hi with h | h
      · exact .inl (.inl (.inr h))
      · exact .inr h
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr hi))

theorem noSp (h : Slotted slots off c c') (hc : NoSp c) : NoSp c' := fun i hi => by
  rcases h.instrs_sub i hi with h | ⟨d, rfl⟩ | rfl
  · exact hc i h
  · rfl
  · rfl

/-- `c'` leaves the frame pointer to frame records if `c` does. -/
theorem fpOk_of (h : Slotted slots off c c') {f : Bool} (ha : fpOk c f = true) : fpOk c' f = true := by
  induction h generalizing f with
  | refl => exact ha
  | slot =>
    simp only [fpOk, CodeWalk.fpWalk_call, Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨rfl, hb⟩ := ha
    simp only [slotCall, fpOk, CodeWalk.fpWalk_seq, CodeWalk.fpWalk_icall, hb]
    rfl
  | seq _ _ iha ihb => rw [fpOk_seq, Bool.and_eq_true] at ha ⊢; exact ⟨iha ha.1, ihb ha.2⟩
  | ite _ _ _ iha ihb =>
    simp only [fpOk, CodeWalk.fpWalk_ite, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, iha ha.2.1, ihb ha.2.2⟩
  | loop _ _ ih => simp only [fpOk, CodeWalk.fpWalk_loop, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ih ha.2⟩
  | call _ _ _ ih => simp only [fpOk, CodeWalk.fpWalk_call, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ih ha.2⟩
  | frame _ _ _ _ ih =>
    simp only [fpOk, CodeWalk.fpWalk_frame, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ha.2.1, ha.2.2.1, ih ha.2.2.2⟩

/-- Where `c` calls nothing indirectly, `c'` calls only the slots' functions so. -/
theorem inames_sub (h : Slotted slots off c c') (hc : inames c = []) :
    ∀ n ∈ inames c', n ∈ slots.map (·.2) := by
  induction h with
  | refl => simp [hc]
  | slot b hm =>
    simp only [inames] at hc
    intro n hn
    simp only [slotCall, inames, hc, List.nil_append, List.append_nil, List.mem_singleton] at hn
    subst hn
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [inames, List.append_eq_nil_iff] at hc
    simp only [inames, List.mem_append]
    exact fun n hn => hn.elim (iha hc.1 n) (ihb hc.2 n)
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ _ ih => exact ih hc

end Slotted

/-! ## The slots, while the code runs -/

/-- The word of a slot, `j` bytes above `sp`. -/
abbrev slotWord (sp : BitVec 32) (j : Nat) : Region := ⟨(sp + BitVec.ofNat 32 j).setWidth 64, 4⟩

/-- `s` runs with `esp` at `off` below `sp`, and each slot holds its
function's address, may be read, and is none of what `s` may write nor of
the `D` bytes below `sp`. -/
structure SlotInv (slots : List (Nat × String)) (sp : BitVec 32) (D off : Nat) (s : State) : Prop where
  esp : s.gpr .esp = sp - BitVec.ofNat 32 off
  ld : ∀ p ∈ slots, s.load32 (slotWord sp p.1).base = some (s.syms p.2)
  wr : ∀ p ∈ slots, ∀ r ∈ s.wr, (slotWord sp p.1).Disjoint r
  below : ∀ p ∈ slots, (slotWord sp p.1).Disjoint (below sp D)
  hD : D ≤ sp.toNat

namespace SlotInv

variable {slots : List (Nat × String)} {sp : BitVec 32} {D off : Nat} {s s' : State}

theorem esp_toNat (h : SlotInv slots sp D off s) (ho : off ≤ D) : (s.gpr .esp).toNat = sp.toNat - off := by
  rw [h.esp, sub_toNat (by have := h.hD; omega_using [ho, this])]

/-- A slot is none of the `D - off` bytes below `esp`. -/
theorem belowSp (h : SlotInv slots sp D off s) (ho : off ≤ D) :
    ∀ p ∈ slots, (slotWord sp p.1).Disjoint (VG.X86.below (s.gpr .esp) (D - off)) := fun p hp => by
  rw [h.esp]
  exact (h.below p hp).sub_right (below_inner (by omega_using [ho]) h.hD)

/-- A slot holds what it did past changes elsewhere. -/
theorem load (h : SlotInv slots sp D off s)
    (hf : Frame (s.wr ++ [VG.X86.below (s.gpr .esp) (D - off)]) s.mem s'.mem) (ho : off ≤ D)
    (hs : s'.syms = s.syms) (hin : Covers (s.rd ++ s.wr) (s'.rd ++ s'.wr)) :
    ∀ p ∈ slots, s'.load32 (slotWord sp p.1).base = some (s'.syms p.2) := fun p hp => by
  have hl := h.ld p hp
  simp only [State.load32] at hl ⊢
  split at hl <;> [skip; cases hl]
  rename_i hi
  rw [ite_eq_left (hin _ _ hi), hs, ← hl]
  congr 1
  refine hf.readW (r := slotWord sp p.1) (Region.contains_self _ 4) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact h.wr p hp r hr
  · rw [List.mem_singleton.mp hr]
    exact h.belowSp ho p hp

/-- Code keeps it. -/
theorem of_exec (h : SlotInv slots sp D off s) {c : Prog isa} (hc : NoSp c) {t : List Leak}
    (he : Exec isa c s t s') (hd : stackUse c + off ≤ D) : SlotInv slots sp D off s' := by
  obtain ⟨hr, hw⟩ := Exec.rdwr he
  have hsp : s'.gpr .esp = s.gpr .esp := Exec.gpr hc he
  have hn := h.esp_toNat (by omega_using [hd])
  refine ⟨hsp.trans h.esp, h.load ?_ (by omega_using [hd]) (Exec.syms he) ?_, by rw [hw]; exact h.wr, h.below, h.hD⟩
  · exact Frame.below_mono (Exec.frameSp he hc (by have := h.hD; omega_using [hn, hd, this]))
      (by omega_using [hd]) (by have := h.hD; omega_using [hn, this])
  · rw [hr, hw]; exact fun _ _ h => h

/-- A call's entry. -/
theorem callEntry (h : SlotInv slots sp D off s) (hd : off + 4 ≤ D) :
    SlotInv slots sp D (off + 4) s.callEntry := by
  have hn := h.esp_toNat (by omega_using [hd])
  have hD := h.hD
  refine ⟨?_, h.load ?_ (by omega_using [hd]) rfl fun _ _ h => h, h.wr, h.below, h.hD⟩
  · rw [State.callEntry_esp, h.esp, BitVec.ofNat_add, BitVec.sub_sub]; rfl
  · exact Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
      (below_top (k := 4) (by omega_using [hd]) (by omega_using [hn, hD]) (by decide))

/-- A frame's push. -/
theorem push (h : SlotInv slots sp D off s) {i : Instr} (hi : fixedFrame i = true)
    (hp : isa.push i s = some s') (hd : off + frameBytes i ≤ D) :
    SlotInv slots sp D (off + frameBytes i) s' := by
  obtain ⟨n, hnb, -, ⟨f, w, hf⟩, -, fr⟩ := push_frame hp
  have hn := h.esp_toNat (by omega_using [hd])
  have hD := h.hD
  have e := push_esp_fixed hp hi
  have hsub : Region.Sub (VG.X86.below (s.gpr .esp) n) (VG.X86.below (s.gpr .esp) (D - off)) :=
    below_sub (by omega_using [hnb, hd]) (by omega_using [hn, hD])
  refine ⟨by rw [e, h.esp, BitVec.ofNat_add, BitVec.sub_sub], h.load ?_ (by omega_using [hd]) (push_syms hp) ?_, ?_,
    h.below, h.hD⟩
  · exact Frame.sub fr fun r hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hr]; exact hsub⟩
  · obtain ⟨-, -, -, -, -, hr, -⟩ := push_eq hp
    rw [hr, w]
    exact fun _ _ ⟨r, hr, hc⟩ => ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩
  · intro p hp' r hr
    rw [w] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ((h.belowSp (by omega_using [hd]) p hp').sub_right (fun x hx => hsub x (hf x hx)))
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
theorem Exec.prefix {c : Prog isa} (hc : inames c = []) {s₁ s₂ s₁' s₂' : State} {t₁ t₂ r₁ r₂ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') (h : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ r₁ r₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact List.append_inj_left h (execBlock_path h₁ h₂).1
  | seq _ _ ih₁ ih₂ =>
    simp only [inames, List.append_eq_nil_iff] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      simp only [List.append_assoc] at h
      obtain rfl := ih₁ hc.1 f₁ h
      rw [ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [inames, List.append_eq_nil_iff] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ f => simp at h
  | iteF _ _ ih =>
    simp only [inames, List.append_eq_nil_iff] at hc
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
  | icall | icallNext => simp [inames] at hc

/-- The address a slot's call reads. -/
theorem ea_slot {s : State} {sp : BitVec 32} {off j : Nat} (h : s.gpr .esp = sp - BitVec.ofNat 32 off) :
    s.ea ⟨.esp, off + j⟩ = (slotWord sp j).base := by
  have e : sp - BitVec.ofNat 32 off + BitVec.ofNat 32 (off + j) = sp + BitVec.ofNat 32 j := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  show (s.gpr .esp + BitVec.ofNat 32 (off + j)).setWidth 64 = (sp + BitVec.ofNat 32 j).setWidth 64
  rw [h, e]

namespace Slotted

variable {slots : List (Nat × String)} {sp : BitVec 32} {D : Nat}

/-- A run of a call is one of the call through its slot, with the slot's
address and its function's in its leakage: `mov eax, [slot]` leaves the
address of `n` in `eax`, which the callee writes before it reads it. -/
theorem slot_run {off j : Nat} {n : String} {b : Prog isa} {s s' : State} {t : List Leak}
    (i : SlotInv slots sp D off s) (hm : (j, n) ∈ slots) (hb : eaxFirst b = true)
    (e : Exec isa (.call n b) s t s') :
    Exec isa (slotCall (off + j) n b) s
      (.addr (slotWord sp j).base :: .addr ((s.syms n).setWidth 64) :: t) s' := by
  cases e with
  | call hc he hr =>
    rename_i s₁ s₂ t₀
    obtain rfl : s₁ = s.callEntry := (Option.some.inj ((call_callEntry s).symm.trans hc)).symm
    have hea : s.ea ⟨.esp, off + j⟩ = (slotWord sp j).base := ea_slot i.esp
    have hl : s.load32 (s.ea ⟨.esp, off + j⟩) = some (s.syms n) := by
      have h₀ := i.ld (j, n) hm
      dsimp only at h₀
      rw [hea]; exact h₀
    have hblk : execBlock isa [.mov .eax (.mem ⟨.esp, off + j⟩)] s =
        some (s.setReg .eax (s.syms n), [.addr (slotWord sp j).base]) := by
      have ex : exec (.mov .eax (.mem ⟨.esp, off + j⟩)) s = some (s.setReg .eax (s.syms n)) := by
        show (readSrc s (.mem _)).map _ = _
        simp only [readSrc, hl, Option.map_some]
      have ha : addrs (.mov .eax (.mem ⟨.esp, off + j⟩)) s = [(slotWord sp j).base] := by
        show srcAddrs s (.mem _) = _
        simp only [srcAddrs, hea]
      simp only [execBlock]
      rw [ex, ha]
      rfl
    have he' : Exec isa b (s.setReg .eax (s.syms n)).callEntry t₀ s₂ := by
      rw [callEntry_setEax]; exact Exec.setEax hb _ he
    have hr' : isa.ret (s.setReg .eax (s.syms n)).callEntry s₂ = some s' := by
      rw [callEntry_setEax, ret_setEax]; exact hr
    have hi : isa.icall (.callr .eax) (s.setReg .eax (s.syms n)) =
        some (isa.fnAddr (s.setReg .eax (s.syms n)) n) := rfl
    have hx := Exec.icall (next := .block []) hi (call_callEntry _) he' hr'
    have hy := Exec.seq (.block hblk) hx
    have hca : isa.callAddrs (s.setReg .eax (s.syms n)) = isa.callAddrs s := rfl
    have had : isa.addrs (.callr .eax) (s.setReg .eax (s.syms n)) = [] := rfl
    have hfn : isa.fnAddr (s.setReg .eax (s.syms n)) n = (s.syms n).setWidth 64 := rfl
    rw [hca, had, hfn] at hy
    simpa only [slotCall, List.map_nil, List.nil_append, List.singleton_append] using hy

/-- Two runs of `c` that leak the same are two runs of `c'` that leak the
same, to the same states. -/
theorem run₂ {off : Nat} {c c' : Prog isa} (h : Slotted slots off c c') (hc : NoSp c)
    (hn : inames c = []) (hd : stackUse c + off ≤ D) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ r₁ r₂ : List Leak} (i₁ : SlotInv slots sp D off s₁) (i₂ : SlotInv slots sp D off s₂)
    (hs : ∀ p ∈ slots, s₁.syms p.2 = s₂.syms p.2) (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂')
    (ht : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ ∧ ∃ u, Exec isa c' s₁ u s₁' ∧ Exec isa c' s₂ u s₂' := by
  induction h generalizing s₁ s₂ s₁' s₂' t₁ t₂ r₁ r₂ with
  | refl c =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    exact ⟨rfl, _, e₁, e₂⟩
  | slot b hm hb =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    refine ⟨rfl, _, slot_run i₁ hm hb e₁, ?_⟩
    rw [hs _ hm]
    exact slot_run i₂ hm hb e₂
  | seq _ _ iha ihb =>
    simp only [inames, List.append_eq_nil_iff] at hn
    simp only [stackUse] at hd
    have hca : NoSp _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : NoSp _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    simp only [List.append_assoc] at ht
    obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega_using [hd]) i₁ i₂ hs f₁ f₂ ht
    obtain ⟨rfl, v, b₁, b₂⟩ := ihb hcb hn.2 (by omega_using [hd]) (i₁.of_exec hca f₁ (by omega_using [hd]))
      (i₂.of_exec hca f₂ (by omega_using [hd])) (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) g₁ g₂
      (List.append_cancel_left ht)
    exact ⟨rfl, _, .seq a₁ b₁, .seq a₂ b₂⟩
  | ite k _ _ iha ihb =>
    simp only [inames, List.append_eq_nil_iff] at hn
    simp only [stackUse] at hd
    have hca : NoSp _ := fun i hi => hc i (List.mem_append_left _ hi)
    have hcb : NoSp _ := fun i hi => hc i (List.mem_append_right _ hi)
    cases e₁ with
    | iteT k₁ f₁ =>
      cases e₂ with
      | iteT k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega_using [hd]) i₁ i₂ hs f₁ f₂ ht
        exact ⟨rfl, _, .iteT k₁ a₁, .iteT k₂ a₂⟩
      | iteF => simp at ht
    | iteF k₁ f₁ =>
      cases e₂ with
      | iteT => simp at ht
      | iteF k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ihb hcb hn.2 (by omega_using [hd]) i₁ i₂ hs f₁ f₂ ht
        exact ⟨rfl, _, .iteF k₁ a₁, .iteF k₂ a₂⟩
  | @loop off b b' k _ ih =>
    have hcb : NoSp b := hc
    simp only [stackUse] at hd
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
        obtain ⟨rfl, v, b₁, b₂⟩ := ihn (i₁.of_exec hcb f₁ hd) (i₂.of_exec hcb f₂ hd)
          (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) g₂ ht rfl
        exact ⟨rfl, _, .loopNext a₁ k₁ b₁, .loopNext a₂ k₂ b₂⟩
  | call n n' _ ih =>
    simp only [stackUse] at hd
    cases e₁ with
    | @call _ _ _ _ _ _ _ c₁ f₁ q₁ =>
    cases e₂ with
    | @call _ _ _ _ _ _ _ c₂ f₂ q₂ =>
    obtain rfl := Option.some.inj ((call_callEntry s₁).symm.trans c₁)
    obtain rfl := Option.some.inj ((call_callEntry s₂).symm.trans c₂)
    have j₁ := i₁.callEntry (by omega_using [hd])
    have j₂ := i₂.callEntry (by omega_using [hd])
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; rfl) (by simp only [List.length_map]; rfl)
      (fun h => (ih hc hn (by omega_using [hd]) j₁ j₂ hs f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hc hn (by omega_using [hd]) j₁ j₂ hs f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .call c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .call c₂ a₂ q₂
  | @frame off b b' i j _ hi ih =>
    simp only [stackUse] at hd
    have hcb : NoSp b := fun x hx => hc x (by simp [instrs, hx])
    cases e₁ with
    | frame c₁ f₁ q₁ =>
    cases e₂ with
    | frame c₂ f₂ q₂ =>
    have j₁ := i₁.push hi c₁ (by omega_using [hd])
    have j₂ := i₂.push hi c₂ (by omega_using [hd])
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (push_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (push_syms c₂) p.2).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
      (by simp only [List.length_map]; exact addrs_length _ _ _)
      (fun h => (ih hcb hn (by omega_using [hd]) j₁ j₂ hs' f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hcb hn (by omega_using [hd]) j₁ j₂ hs' f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .frame c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .frame c₂ a₂ q₂

end Slotted

end VG.X86

namespace VG.X86

/-! ## The slots' contract -/

/-- The slots of the functions `fns`, from the word above the first `m`
stack words of arguments up (the callee's argument slots, and any word of
its caller's frame above them), by their offsets from `esp` on entry. -/
def slotsOf (m : Nat) (fns : List String) : List (Nat × String) :=
  fns.zipIdx.map fun p => (4 * (m + 1 + p.2), p.1)

/-- The slots' region: the `4 k` bytes above the first `m` words of
arguments. -/
def fnSlotRegion (m k : Nat) (s : State) : Region := ⟨addr (s.gpr .esp) (4 * (m + 1)), 4 * k⟩

/-- `s` without its last read-only region, the slots'. -/
def dropSlot (s : State) : State := s.withRegions s.rd.dropLast s.wr

@[simp] theorem dropSlot_gpr (s : State) : (dropSlot s).gpr = s.gpr := rfl
@[simp] theorem dropSlot_mem (s : State) : (dropSlot s).mem = s.mem := rfl
@[simp] theorem dropSlot_syms (s : State) : (dropSlot s).syms = s.syms := rfl
@[simp] theorem dropSlot_wr (s : State) : (dropSlot s).wr = s.wr := rfl
@[simp] theorem dropSlot_rd (s : State) : (dropSlot s).rd = s.rd.dropLast := rfl

/-- Each slot holds its function's address, and none of what `s` may
write. -/
def SlotsOk (slots : List (Nat × String)) (s : State) : Prop :=
  ∀ p ∈ slots, s.load32 (slotWord (s.gpr .esp) p.1).base = some (s.syms p.2) ∧
    ∀ r ∈ s.wr, (slotWord (s.gpr .esp) p.1).Disjoint r

/-- `K` for a function that finds the addresses of `fns` in slots above its
`m` argument slots, a read-only region last in `rd`. -/
def slotContract (K : Contract isa) (m : Nat) (fns : List String) : Contract isa where
  pre s := s.rd.getLast? = some (fnSlotRegion m fns.length s) ∧ K.pre (dropSlot s) ∧
    (s.gpr .esp).toNat + 4 * (m + 1 + fns.length) < 2 ^ 32 ∧ SlotsOk (slotsOf m fns) s
  post s s' := K.post (dropSlot s) (dropSlot s')
  pub s₁ s₂ := K.pub (dropSlot s₁) (dropSlot s₂) ∧ ∀ n ∈ fns, s₁.syms n = s₂.syms n

/-- What a function verified against `slotContract K m fns` gives: its runs,
and constant time. (Its contract need not be satisfiable: only its
callers' are.) -/
def SlotVerified (c : Prog isa) (K : Contract isa) (m : Nat) (fns : List String) : Prop :=
  (∀ s, (slotContract K m fns).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧
    (slotContract K m fns).post s s') ∧
  ConstantTime isa (slotContract K m fns).pre (slotContract K m fns).pub c

theorem dropSlot_widen (s : State) : (dropSlot s).withRegions s.rd s.wr = s := rfl

theorem covers_dropSlot (s : State) : Covers ((dropSlot s).rd ++ (dropSlot s).wr) (s.rd ++ s.wr) :=
  fun _ _ ⟨r, hr, hc⟩ => ⟨r, by
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ (List.dropLast_subset _ h)
    · exact List.mem_append_right _ h, hc⟩

/-- A run from `dropSlot s` is one from `s`. -/
theorem exec_of_dropSlot {c : Prog isa} {s b : State} {t : List Leak} (h : Exec isa c (dropSlot s) t b) :
    Exec isa c s t (b.withRegions s.rd s.wr) := by
  have := Exec.widen h (rd := s.rd) (wr := s.wr) (covers_dropSlot s) (fun _ _ h => h)
  rwa [dropSlot_widen] at this

theorem dropSlot_withRegions {s b : State} (h : b.rd = (dropSlot s).rd) (hw : b.wr = s.wr) :
    dropSlot (b.withRegions s.rd s.wr) = b := by
  have h' : s.rd.dropLast = b.rd := h.symm
  simp only [dropSlot, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr]
  rw [h', ← hw]
  rfl

/-- A slot is none of the `D` bytes below `sp`. -/
theorem slotWord_below {sp : BitVec 32} {j D : Nat} (hD : D ≤ sp.toNat) (hj : sp.toNat + j + 4 ≤ 2 ^ 32) :
    (slotWord sp j).Disjoint (below sp D) := by
  show Region.Disjoint ⟨addr sp j, 4⟩ ⟨(sp - BitVec.ofNat 32 D).setWidth 64, D⟩
  rw [addr_eq (by omega_using [hj]), Taint.sub_setWidth hD]
  exact Offset.disjoint_below _ (by omega_using [hj, hD])

theorem mem_slotsOf {m : Nat} {fns : List String} {p : Nat × String} (hp : p ∈ slotsOf m fns) :
    4 * (m + 1) ≤ p.1 ∧ p.1 + 4 ≤ 4 * (m + 1 + fns.length) ∧ p.2 ∈ fns := by
  obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp
  have := (List.mem_zipIdx hi).2.1
  exact ⟨by dsimp only; omega_using [], by dsimp only; omega_using [this], List.fst_mem_of_mem_zipIdx hi⟩

/-- What is verified of `c` is verified, with the slots, of `c'`, which calls
the functions `fns` through them. -/
theorem SlotVerified.of_slotted {c c' : Prog isa} {K : Contract isa} {m : Nat} {fns : List String} {D : Nat}
    (h : Slotted (slotsOf m fns) 0 c c') (hc : NoSp c) (hn : inames c = []) (hd : stackUse c ≤ D)
    (hcor : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hct : ConstantTime isa K.pre K.pub c)
    (hesp : ∀ s₁ s₂, K.pre s₁ → K.pre s₂ → K.pub s₁ s₂ → s₁.gpr .esp = s₂.gpr .esp)
    (hD : ∀ s, K.pre s → D ≤ (s.gpr .esp).toNat) :
    SlotVerified c' K m fns := by
  have inv : ∀ s, (slotContract K m fns).pre s → SlotInv (slotsOf m fns) (s.gpr .esp) D 0 s := fun s hs => by
    refine ⟨by simp, fun p hp => (hs.2.2.2 p hp).1, fun p hp => (hs.2.2.2 p hp).2, fun p hp => ?_, hD (dropSlot s) hs.2.1⟩
    have := mem_slotsOf hp
    exact slotWord_below (hD (dropSlot s) hs.2.1) (by omega_using [this, hs.2.2.1])
  have hrun : ∀ s, (slotContract K m fns).pre s → ∃ t b, Exec isa c s t (b.withRegions s.rd s.wr) ∧
      Exec isa c (dropSlot s) t b ∧ abiPreserved (dropSlot s) b ∧ K.post (dropSlot s) b := fun s hs =>
    let ⟨t, b, he, ha, hp⟩ := hcor _ hs.2.1
    ⟨t, b, exec_of_dropSlot he, he, ha, hp⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_⟩
  · obtain ⟨t, b, hw, he, ha, hp⟩ := hrun s hs
    obtain ⟨-, u, f, -⟩ := h.run₂ hc hn (by omega_using [hd]) (inv s hs) (inv s hs) (fun _ _ => rfl) hw hw rfl
      (r₁ := []) (r₂ := [])
    refine ⟨u, _, f, ha, ?_⟩
    have hb := Exec.rdwr he
    show K.post (dropSlot s) (dropSlot (b.withRegions s.rd s.wr))
    rw [dropSlot_withRegions hb.1 hb.2]
    exact hp
  · obtain ⟨u₁, b₁, w₁, f₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, b₂, w₂, f₂, -⟩ := hrun s₂ h₂
    have hu := hct _ _ _ _ _ _ h₁.2.1 h₂.2.1 hp.1 f₁ f₂
    have hr : s₁.gpr .esp = s₂.gpr .esp := hesp (dropSlot s₁) (dropSlot s₂) h₁.2.1 h₂.2.1 hp.1
    have i₂ := inv s₂ h₂
    rw [← hr] at i₂
    obtain ⟨-, u, g₁, g₂⟩ := h.run₂ hc hn (by omega_using [hd]) (inv s₁ h₁) i₂ (fun p hp' => hp.2 _
      (mem_slotsOf hp').2.2) w₁ w₂ (r₁ := []) (r₂ := []) (by rw [hu])
    rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1]

/-! ## Storing the addresses -/

open VG.Impl.CallFwd.X86 (storeAddr storeAddrs)

/-- What `storeAddrs j fns` leaves, from `u`: the addresses of `fns` in the
words `j` up of `esp`, and the memory otherwise unchanged but for the word
below `esp` that `symPush`'s frame takes; `eax` and `ecx` and the flags
changed. -/
structure Stored (j : Nat) (fns : List String) (u a : State) : Prop where
  rd : a.rd = u.rd
  wr : a.wr = u.wr
  gpr : ∀ r, r ≠ .eax → r ≠ .ecx → a.gpr r = u.gpr r
  syms : a.syms = u.syms
  frame : Frame [⟨(u.gpr .esp).setWidth 64 - 4, 4⟩, ⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j), 4 * fns.length⟩]
    u.mem a.mem
  ld : ∀ i (h : i < fns.length),
    a.mem.readW ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * (j + i))) 32 = u.syms fns[i]

theorem execBlock_one {i : Instr} {s s' : State} (he : isa.exec i s = some s') :
    execBlock isa [i] s = some (s', (isa.addrs i s).map Leak.addr) := by
  have he' : exec i s = some s' := he
  simp only [execBlock]
  rw [he']
  simp

/-- The trace of `storeAddrs j fns` from a state whose `esp` is `sp`: for
each function, `symPush`'s three accesses of the word below `esp`, and the
store. -/
def storeTrace (sp : BitVec 32) : Nat → List String → List Leak
  | _, [] => []
  | j, _ :: ns => List.replicate 3 (.addr ((sp - 4).setWidth 64)) ++
      .addr (sp.setWidth 64 + BitVec.ofNat 64 (4 * j)) :: storeTrace sp (j + 1) ns

theorem mem_pair {α : Type} {r a b : α} (h : r ∈ [a, b]) : r = a ∨ r = b := by simpa using h

theorem storeAddr_run {j : Nat} {n : String} {u : State} (hsp : 4 ≤ (u.gpr .esp).toNat)
    (hfit : (u.gpr .esp).toNat + 4 * j + 4 < 2 ^ 32)
    (hw : InRegions u.wr ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j)) 4) :
    ∃ a, Exec isa (storeAddr j n) u (storeTrace (u.gpr .esp) j [n]) a ∧ Stored j [n] u a := by
  have hA : addr (u.gpr .esp) (4 * j) = (u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j) :=
    addr_eq (by omega_using [hfit])
  have hB : (below (u.gpr .esp) 4) = ⟨(u.gpr .esp).setWidth 64 - 4, 4⟩ := by
    show (⟨(u.gpr .esp - BitVec.ofNat 32 4).setWidth 64, 4⟩ : Region) = _
    rw [Taint.sub_setWidth hsp]; rfl
  obtain ⟨t₀, v, e₀, hv⟩ := symFrame_ok n u hsp
  have ht₀ := symFrame_trace hsp e₀
  have hesp : v.gpr .esp = u.gpr .esp := hv.gpr .esp (by decide)
  have hst : isa.exec (.store ⟨.esp, 4 * j⟩ .eax) v =
      some { v with mem := v.mem.writeW ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j)) (u.syms n) } := by
    show State.store32 v (v.ea ⟨.esp, 4 * j⟩) (v.gpr .eax) = _
    rw [ea_mk, hesp, hA, hv.addr]
    simp only [State.store32, hv.wr, hw, ite_true]
  have ha : isa.addrs (.store ⟨.esp, 4 * j⟩ .eax) v = [(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j)] := by
    show [v.ea ⟨.esp, 4 * j⟩] = _
    rw [ea_mk, hesp, hA]
  refine ⟨{ v with mem := v.mem.writeW ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j)) (u.syms n) }, ?_, ?_⟩
  · have := Exec.seq e₀ (.block (execBlock_one hst))
    rw [ha, ht₀] at this
    simpa [storeTrace, storeAddr] using this
  · refine ⟨by rw [← hv.rd], by rw [← hv.wr], fun r h₁ h₂ => hv.gpr r (by simp [h₁, h₂]), hv.syms, ?_, ?_⟩
    · refine Frame.writeW (Frame.mono (hB ▸ hv.frame) fun r hr => ?_) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        _ (by simpa using Region.contains_self _ 4)
      rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..
    · intro i hi
      obtain rfl : i = 0 := by simp at hi; omega_using [hi]
      simp only [Nat.add_zero, List.getElem_singleton]
      exact Mem.readW_writeW_self32 _ _ _

theorem storeAddrs_run : ∀ (fns : List String) (j : Nat) (u : State), 4 ≤ (u.gpr .esp).toNat →
    (u.gpr .esp).toNat + 4 * (j + fns.length) < 2 ^ 32 →
    (∀ i < fns.length, InRegions u.wr ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * (j + i))) 4) →
    ∃ a, Exec isa (storeAddrs j fns) u (storeTrace (u.gpr .esp) j fns) a ∧ Stored j fns u a
  | [], j, u, _, _, _ => ⟨u, .block rfl, ⟨rfl, rfl, fun _ _ _ => rfl, rfl, Frame.refl _ _, fun _ h => by simp at h⟩⟩
  | n :: ns, j, u, hsp, hfit, hw => by
    simp only [List.length_cons] at hfit hw
    obtain ⟨v, ev, hv⟩ := storeAddr_run (j := j) (n := n) hsp (by omega_using [hfit]) (by simpa using hw 0 (by omega_using []))
    have hesp : v.gpr .esp = u.gpr .esp := hv.gpr .esp (by decide) (by decide)
    obtain ⟨a, ea, ha⟩ := storeAddrs_run ns (j + 1) v (by rw [hesp]; exact hsp) (by rw [hesp]; omega_using [hfit])
      (fun i hi => by rw [hesp, hv.wr, show j + 1 + i = j + (i + 1) by omega_using []]; exact hw _ (by omega_using [hi]))
    have haf := ha.frame
    have hal := ha.ld
    rw [hesp] at ea haf hal
    have hP := (u.gpr .esp).isLt
    refine ⟨a, ?_, ⟨ha.rd.trans hv.rd, ha.wr.trans hv.wr, fun r h₁ h₂ => (ha.gpr r h₁ h₂).trans (hv.gpr r h₁ h₂),
      ha.syms.trans hv.syms, ?_, ?_⟩⟩
    · have := Exec.seq ev ea
      show Exec isa (.seq (storeAddr j n) (storeAddrs (j + 1) ns)) u _ a
      simpa [storeTrace, List.append_assoc] using this
    · refine Frame.trans (Frame.sub hv.frame fun r hr => ?_) (Frame.sub haf fun r hr => ?_)
      · rcases mem_pair hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Region.sub_prefix (by simp only [List.length_cons, List.length_nil]; omega_using [])⟩
      · rcases mem_pair hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Offset.sub _ ?_ ?_⟩ <;>
            (try simp only [List.length_cons]) <;> omega_using []
    · intro i hi
      rcases i with _ | i
      · simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [haf.readW (r := ⟨(u.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * j), 4⟩) (Region.contains_self _ 4)
          (fun r hr => ?_) (by decide)]
        · simpa using hv.ld 0 (by simp)
        · rcases mem_pair hr with rfl | rfl
          · exact Offset.disjoint_below _ (n := 4) (by omega_using [hfit])
          · exact Offset.disjoint _ (.inl (by omega_using [])) (by omega_using [hfit]) (by omega_using [hfit])
      · have := hal i (by simpa using hi)
        rw [hv.syms, show j + 1 + i = j + (i + 1) by omega_using []] at this
        simpa using this

/-! ## A contract's precondition, past changes outside its regions -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `Y` has `X`'s arguments where memory changed only in regions `G` apart
from `X`'s argument area. -/
theorem stackArgs_congrG (hl : Sig.noLists sig.params = true) {X Y : State}
    (h : (sig.contract abi pre post wa stack leak).pre X) (he : Y.gpr .esp = X.gpr .esp)
    {G : List Region} (hf : Frame G X.mem Y.mem) (hg : ∀ g ∈ G, ∀ a ∈ allRegions sig wa X, g.Disjoint a.1) :
    stackArgs sig Y = stackArgs sig X := by
  rw [pre_stack hl] at h
  obtain ⟨⟨-, hfit⟩, -⟩ := h
  refine stackArgs_congr sig fun k hk => ?_
  have h0 : slots sig ≠ 0 := by omega_using [hk]
  have hA : ∀ j, j < slots sig → argAddr X j = (X.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 + 4 * j) :=
    fun j hj => addr_eq (x := X.gpr .esp) (by omega_using [hfit, hj])
  show Y.mem.readW (argAddr Y k) 32 = X.mem.readW (argAddr X k) 32
  rw [show argAddr Y k = argAddr X k by simp only [argAddr, he]]
  refine hf.readW (r := ⟨argAddr X k, 4⟩) (Region.contains_self _ 4) (fun g hg' => ?_) (by decide)
  refine ((hg g hg' _ (argArea_mem (wa := wa) h0)).symm.sub_left ?_)
  rw [hA k hk, hA 0 (by omega_using [h0])]
  exact Offset.sub _ (by omega_using []) (by omega_using [hk])

/-- `sig.contract`'s precondition holds of `Y` if it holds of `X`, and `Y` has
`X`'s `esp` and regions and memory changed only in regions `G` apart from
`X`'s buffers and argument area. -/
theorem pre_congrG (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {X Y : State} (h : (sig.contract abi pre post wa stack leak).pre X) (he : Y.gpr .esp = X.gpr .esp)
    (hrd : Y.rd = X.rd) (hwr : Y.wr = X.wr)
    {G : List Region} (hf : Frame G X.mem Y.mem) (hg : ∀ g ∈ G, ∀ a ∈ allRegions sig wa X, g.Disjoint a.1) :
    (sig.contract abi pre post wa stack leak).pre Y := by
  have hsa := stackArgs_congrG hl h he hf hg
  have hAR : allRegions sig wa Y = allRegions sig wa X := by
    simp only [allRegions, hsa, argAddr, he]
  have hag : ∀ a ∈ allRegions sig wa X, ∀ x, a.1.Contains x 1 → X.mem x = Y.mem x :=
    fun a ha x hx => (hf x fun g hg' hc => hg g hg' a ha x hc hx).symm
  rw [pre_stack hl] at h ⊢
  obtain ⟨⟨hs, hfit⟩, hrdX, hwrX, hpw, hres, hbnd, hp⟩ := h
  refine ⟨⟨by rw [he]; exact hs, by rw [he]; exact hfit⟩, by rw [hrd, hAR]; exact hrdX, by rw [hwr, hAR]; exact hwrX,
    by rw [hAR]; exact hpw, by rw [hAR, he]; exact hres, by rw [hsa]; exact hbnd, ?_⟩
  rw [hsa]
  exact hpre _ _ _ (stackArgs_length sig X) (fun b hb x hx => hag b (bufs_mem hb) x hx) hp

/-- `sig.contract`'s public data, likewise. -/
theorem pub_congrG (hl : Sig.noLists sig.params = true) (hleak : Sig.LeakLocal abi.ptrBits sig leak)
    {X₁ X₂ Y₁ Y₂ : State} (h₁ : (sig.contract abi pre post wa stack leak).pre X₁)
    (h₂ : (sig.contract abi pre post wa stack leak).pre X₂)
    (hp : (sig.contract abi pre post wa stack leak).pub X₁ X₂)
    (he₁ : Y₁.gpr .esp = X₁.gpr .esp) (he₂ : Y₂.gpr .esp = X₂.gpr .esp)
    {G₁ G₂ : List Region} (hf₁ : Frame G₁ X₁.mem Y₁.mem) (hf₂ : Frame G₂ X₂.mem Y₂.mem)
    (hg₁ : ∀ g ∈ G₁, ∀ a ∈ allRegions sig wa X₁, g.Disjoint a.1)
    (hg₂ : ∀ g ∈ G₂, ∀ a ∈ allRegions sig wa X₂, g.Disjoint a.1) :
    (sig.contract abi pre post wa stack leak).pub Y₁ Y₂ := by
  have hs₁ := stackArgs_congrG hl h₁ he₁ hf₁ hg₁
  have hs₂ := stackArgs_congrG hl h₂ he₂ hf₂ hg₂
  rw [pubL_stack hl] at hp ⊢
  obtain ⟨⟨hsp, hlk⟩, hpa⟩ := hp
  rw [hs₁, hs₂, he₁, he₂]
  refine ⟨⟨hsp, ?_⟩, hpa⟩
  cases leak with
  | none => trivial
  | some f =>
    show Curry.apply _ f (stackArgs sig X₁) Y₁.mem = Curry.apply _ f (stackArgs sig X₂) Y₂.mem
    rw [hleak _ _ _ (stackArgs_length sig X₁) (fun b hb x hx => hf₁ x fun g hg' hc => hg₁ g hg' b (bufs_mem hb) x hc hx),
      hleak _ _ _ (stackArgs_length sig X₂) (fun b hb x hx => hf₂ x fun g hg' hc => hg₂ g hg' b (bufs_mem hb) x hc hx)]
    exact hlk

end

/-! ## The call, with the slots -/

open VG.Impl.CallWipe.X86 (frameSize) in
/-- A frame of `callFwd k`'s holds the copies of `m ≤ k` argument slots and
the two words of `callWipe`'s result. -/
theorem frameSize_bound_of_le {m k : Nat} (h : m ≤ k) : 4 * m + 8 ≤ frameSize k :=
  Nat.le_trans (by omega_using [h]) (frameSize_bound k)

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs)

/-- The slots' region, from the caller's state `s`: the `4 k` bytes from word
`K` of the frame of `frameSize K` bytes, above the copies of the arguments. -/
def slotsAt (K k : Nat) (s : State) : Region :=
  ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) + BitVec.ofNat 64 (4 * K), 4 * k⟩

/-- Where the frame is, and the words just below it and above the copies. -/
theorem frame_geom (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s) :
    ((cwW sig s (frameSize K)).gpr .esp).setWidth 64 = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) ∧
    (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) - 4 =
      (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4) ∧
    (((cwW sig s (frameSize K)).gpr .esp - 4).setWidth 64) =
      (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4) := by
  obtain ⟨hsb, -⟩ := cw_sp hl hs
  have hF := (cw_esp64 (wa := wa) hl hs).1
  have e : (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) - 4 =
      (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4) := by
    rw [BitVec.sub_sub, BitVec.ofNat_add]; rfl
  refine ⟨by rw [cwW_esp, hF], e, ?_⟩
  rw [cwW_esp, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  exact Taint.sub_setWidth (by omega_using [hsb])

/-- The slots' region lies apart from the callee's regions. -/
theorem slotsAt_disjoint (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) {s : State} {k : Nat}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (hk : 4 * (K + k) ≤ frameSize K) :
    ∀ a ∈ bodyRegions sig wa s (frameSize K), (slotsAt K k s).Disjoint a.1 := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hE := (s.gpr .esp).isLt
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have := cw_low hl hs a (bufs_mem ha) (frameSize K - 4 * K) (4 * k) (by omega_using [hk])
      (by omega_using [])
    rwa [Offset.sub_ofNat_eq _ (show frameSize K - 4 * K ≤ frameSize K by omega_using []),
      show frameSize K - (frameSize K - 4 * K) = 4 * K by omega_using [hk]] at this
  · split at ha
    · simp at ha
    · simp only [List.mem_singleton] at ha; subst ha
      exact Offset.disjoint_base _ (by omega_using [hK]) (by omega_using [hk, hsb, hE])

/-- The memory of the callee's entry, without the slots' region, differs from
that of the entry without the slots only in the return address and the
slots. -/
theorem entry_frame (hl : Sig.noLists sig.params = true) {fns : List String} {s a : State}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) :
    Frame [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4), 4⟩, slotsAt K fns.length s]
      (cwW sig s (frameSize K)).callEntry.mem a.callEntry.mem := by
  obtain ⟨hP, hR, hR'⟩ := frame_geom (wa := wa) hl hs
  have hf := ha.frame
  rw [hP, hR] at hf
  have hesp : a.gpr .esp = (cwW sig s (frameSize K)).gpr .esp := ha.gpr .esp (by decide) (by decide)
  intro x hx
  have h₁ : ¬ (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4), 4⟩ : Region).Contains x 1 :=
    hx _ (List.mem_cons_self ..)
  have hw : ∀ (m : Mem) (v : BitVec 32), (m.writeW ((s.gpr .esp).setWidth 64 -
      BitVec.ofNat 64 (frameSize K + 4)) v) x = m x := fun m v =>
    Frame.writeW (Frame.refl [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4), 4⟩] m)
      (List.mem_singleton_self _) v (Region.contains_self _ 4) x (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact h₁)
  show (a.mem.writeW ((a.gpr .esp - 4).setWidth 64) _) x =
    ((cwW sig s (frameSize K)).mem.writeW (((cwW sig s (frameSize K)).gpr .esp - 4).setWidth 64) _) x
  rw [hesp, hR', hw, hw]
  exact hf x hx

end

theorem cwCopied_syms (bytes : Nat) (u : State) : ∀ m, (cwCopied bytes u m).syms = u.syms
  | 0 => rfl
  | m + 1 => cwCopied_syms bytes u m

theorem cwW_syms (sig : Sig) (s : State) {F : Nat} : (cwW sig s F).syms = s.syms :=
  cwCopied_syms _ _ _

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs)
open VG.Impl.CallFwd.X86 (storeAddrs)

/-- The addresses' stores, from the state after the copies. -/
theorem cwS_store (hl : Sig.noLists sig.params = true) {fns : List String} {s : State}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (hk : 4 * (K + fns.length) ≤ frameSize K) :
    ∃ a, Exec isa (storeAddrs K fns) (cwW sig s (frameSize K)) (storeTrace ((cwW sig s
      (frameSize K)).gpr .esp) K fns) a ∧
      Stored K fns (cwW sig s (frameSize K)) a := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hB := frameSize_ge K
  have hE := (s.gpr .esp).isLt
  have hEn : ((cwW sig s (frameSize K)).gpr .esp).toNat = (s.gpr .esp).toNat - frameSize K := by
    rw [cwW_esp, sub_toNat (by omega_using [hsb])]
  obtain ⟨hP, -, -⟩ := frame_geom (wa := wa) hl hs
  refine storeAddrs_run fns K (cwW sig s (frameSize K)) (by omega_using [hEn, hsb, hB])
    (by omega_using [hEn, hsb, hk, hE]) fun i hi => ⟨_, by rw [cwW_wr]; exact List.mem_cons_self .., ?_⟩
  rw [hP, ← (cw_esp64 (wa := wa) hl hs).1]
  exact Offset.contains_base _ (by omega_using [hk, hi]) (by omega_using [hk, hi, hsb, hE])

end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs)

/-- The callee's entry, after the addresses' stores (`a`): the permissions of
its contract, and the slots' region read only, last. -/
def entryS (sig : Sig) (wa : Bool) (K k : Nat) (s a : State) : State :=
  a.callEntry.withRegions ((cwEntry sig wa s (frameSize K)).rd ++ [slotsAt K k s]) (cwEntry sig wa s (frameSize K)).wr

/-- `(a.gpr .esp - 4) + (4 + j)`, in 64 bits, is the address `j` bytes above the frame. -/
theorem entry_addr (hl : Sig.noLists sig.params = true) {fns : List String} {s a : State} {j : Nat}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) (hj : j ≤ frameSize K) :
    (a.gpr .esp - 4 + BitVec.ofNat 32 (4 + j)).setWidth 64 =
      (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) + BitVec.ofNat 64 j := by
  obtain ⟨hsb, -⟩ := cw_sp hl hs
  have hE := (s.gpr .esp).isLt
  have hesp : a.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (frameSize K) :=
    (ha.gpr .esp (by decide) (by decide)).trans (cwW_esp sig s)
  rw [BitVec.ofNat_add, show (BitVec.ofNat 32 4 : BitVec 32) = 4 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel,
    hesp, ← (cw_esp64 (wa := wa) hl hs).1]
  exact addr_eq (by rw [sub_toNat (by omega_using [hsb])]; omega_using [hsb, hj, hE])


/-- The entry without the slots' region (`Y`) has the memory of the entry
without the slots (`cwEntry`) but in the return address and the slots, which
lie apart from the callee's regions. -/
theorem entryG (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) {fns : List String} {s a : State}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (hk : 4 * (K + fns.length) ≤ frameSize K)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) :
    ∃ G : List Region,
      Frame G (cwEntry sig wa s (frameSize K)).mem (a.callEntry.withRegions (cwEntry sig wa s (frameSize K)).rd
        (cwEntry sig wa s (frameSize K)).wr).mem ∧
      ∀ g ∈ G, ∀ r ∈ allRegions sig wa (cwEntry sig wa s (frameSize K)), g.Disjoint r.1 := by
  refine ⟨_, entry_frame (wa := wa) hl hs ha, fun g hg r hr => ?_⟩
  rw [cwEntry_regions hl (frameSize_bound_of_le hK) hs] at hr
  rcases mem_pair hg with rfl | rfl
  · exact cw_bodyLow hl (frameSize_bound_of_le hK) hs _ _ (by omega_using []) (by omega_using [])
      (by omega_using []) r hr
  · exact slotsAt_disjoint hl hK hs hk r hr

/-- The callee's entry satisfies the slots' contract. -/
theorem entryS_pre (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) {fns : List String} {s a : State}
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (hk : 4 * (K + fns.length) ≤ frameSize K)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) :
    (slotContract (sig.contract abi pre post wa stack leak) K fns).pre (entryS sig wa K fns.length s a) := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hB := frameSize_ge K
  have hE := (s.gpr .esp).isLt
  obtain ⟨hP, hR, hR'⟩ := frame_geom (wa := wa) hl hs
  have hesp : a.gpr .esp = (cwW sig s (frameSize K)).gpr .esp := ha.gpr .esp (by decide) (by decide)
  have hEn : (a.gpr .esp).toNat = (s.gpr .esp).toNat - frameSize K := by
    rw [hesp, cwW_esp, sub_toNat (by omega_using [hsb])]
  have hEE : ((entryS sig wa K fns.length s a).gpr .esp) = a.gpr .esp - 4 := by
    simp only [entryS, State.withRegions_gpr, State.callEntry_esp]
  have hSR : fnSlotRegion K fns.length (entryS sig wa K fns.length s a) = slotsAt K fns.length s := by
    simp only [fnSlotRegion, slotsAt, addr, hEE]
    rw [show 4 * (K + 1) = 4 + 4 * K by omega_using [],
      entry_addr (wa := wa) hl hs ha (by omega_using [hk])]
  obtain ⟨G, hf, hg⟩ := entryG (wa := wa) hl hK hs hk ha
  refine ⟨?_, ?_, ?_, fun p hp => ?_⟩
  · rw [hSR]; exact List.getLast?_concat
  · have hd : dropSlot (entryS sig wa K fns.length s a) =
        a.callEntry.withRegions (cwEntry sig wa s (frameSize K)).rd (cwEntry sig wa s (frameSize K)).wr := by
      simp only [dropSlot, entryS, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr,
        List.dropLast_concat]
    rw [hd]
    exact pre_congrG hl hpre (cw_bodyPre hl (frameSize_bound_of_le hK) hpre hs)
      (by simp only [State.withRegions_gpr, State.callEntry_esp, hesp, cwEntry]) rfl rfl hf hg
  · have e4 : (a.gpr .esp - 4).toNat = (a.gpr .esp).toNat - 4 := sub_toNat (k := 4) (by omega_using [hEn, hsb, hB])
    rw [hEE, e4]; omega_using [hEn, hsb, hk, hE]
  · obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨-, hil, hn⟩ := List.mem_zipIdx hi
    simp only [Nat.zero_add, Nat.sub_zero] at hil hn
    show (entryS sig wa K fns.length s a).load32 (slotWord _ (4 * (K + 1 + i))).base =
        some ((entryS sig wa K fns.length s a).syms n) ∧
      ∀ r ∈ (entryS sig wa K fns.length s a).wr, (slotWord _ (4 * (K + 1 + i))).Disjoint r
    have hw : slotWord ((entryS sig wa K fns.length s a).gpr .esp) (4 * (K + 1 + i)) =
        ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) + BitVec.ofNat 64 (4 * (K + i)), 4⟩ := by
      show (⟨(_ + BitVec.ofNat 32 _).setWidth 64, 4⟩ : Region) = _
      rw [hEE, show 4 * (K + 1 + i) = 4 + 4 * (K + i) by omega_using [],
        entry_addr (wa := wa) hl hs ha (by omega_using [hk, hil])]
    have hin : (slotsAt K fns.length s).Contains
        ((s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) + BitVec.ofNat 64 (4 * (K + i))) 4 :=
      Offset.contains _ (by omega_using []) (by omega_using [hil]) (by omega_using [hk, hsb, hE])
    rw [hw]
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [State.load32]
      rw [ite_eq_left ⟨_, List.mem_append_left _ (by simp [entryS]), hin⟩]
      congr 1
      -- The return address's word is below the frame.
      have fr : Frame [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K + 4), 4⟩] a.mem
          (entryS sig wa K fns.length s a).mem := by
        show Frame _ a.mem (a.mem.writeW ((a.gpr .esp - 4).setWidth 64) _)
        rw [hesp, hR']
        exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ 4)
      rw [fr.readW (r := ⟨_, 4⟩) (Region.contains_self _ 4) (fun r hr => by
        rw [List.mem_singleton.mp hr, ← hR]
        exact Offset.disjoint_below _ (n := 4) (by omega_using [hk, hsb, hE, hil])) (by decide)]
      have := ha.ld i hil
      rw [hP] at this
      rw [this, hn, ← ha.syms]
      rfl
    · simp only [entryS, State.withRegions_wr] at hr
      have hy : (r, true) ∈ bodyRegions sig wa s (frameSize K) := by simpa [cwEntry] using hr
      exact (slotsAt_disjoint hl hK hs hk _ hy).sub_left (Offset.sub _ (by omega_using []) (by omega_using [hil]))

end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs)

/-- The callee's regions, with the slots', are among those of the state
after the stores. -/
theorem entryS_covers (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) {fns : List String} {s a : State}
    (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (hk : 4 * (K + fns.length) ≤ frameSize K)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) :
    Covers (((cwEntry sig wa s (frameSize K)).rd ++ [slotsAt K fns.length s]) ++ (cwEntry sig wa s (frameSize K)).wr)
      (a.rd ++ a.wr) ∧
      Covers (cwEntry sig wa s (frameSize K)).wr a.wr := by
  obtain ⟨hsb, -⟩ := cw_sp hl hs
  have hE := (s.gpr .esp).isLt
  obtain ⟨hcv, hcw⟩ := cw_bodyCovers (wa := wa) hl (frameSize_bound_of_le hK) hs
  rw [ha.rd, ha.wr]
  refine ⟨fun x n ⟨r, hr, hc⟩ => ?_, hcw⟩
  simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl | hr
  · exact hcv x n ⟨r, List.mem_append_left _ hr, hc⟩
  · refine Covers.right (Covers.of_sub (rs := [slotsAt K fns.length s]) fun r hr => ?_) x n
      ⟨_, List.mem_singleton_self _, hc⟩
    rw [List.mem_singleton.mp hr]
    refine ⟨_, by rw [cwW_wr]; exact List.mem_cons_self .., 4 * K, ?_, by
      simp only [slotsAt]; omega_using [hk]⟩
    simp only [slotsAt, (cw_esp64 (wa := wa) hl hs).1]
  · exact hcv x n ⟨r, List.mem_append_right _ hr, hc⟩

/-- The call of the slots' code, from the state after the stores. -/
theorem cwS_call_wp {fns : List String} {name : String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) K fns)
    (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) (hsp : NoSp body) (hd : stackUse body ≤ stack)
    (hk : 4 * (K + fns.length) ≤ frameSize K)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    {s a : State} (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s)
    (ha : Stored K fns (cwW sig s (frameSize K)) a) :
    WP isa (.call name body) a (AfterBodyF sig post stack (frameSize K) s) := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hB := frameSize_ge K
  have hE := (s.gpr .esp).isLt
  obtain ⟨hF, -⟩ := cw_esp64 (wa := wa) hl hs
  obtain ⟨hP, hR, -⟩ := frame_geom (wa := wa) hl hs
  have hesp : a.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (frameSize K) :=
    (ha.gpr .esp (by decide) (by decide)).trans (cwW_esp sig s)
  have hEn : (a.gpr .esp).toNat = (s.gpr .esp).toNat - frameSize K := by
    rw [hesp, sub_toNat (by omega_using [hsb])]
  obtain ⟨hcv, hcw⟩ := entryS_covers (wa := wa) hl hK hs hk ha
  obtain ⟨G, hGf, hGd⟩ := entryG (wa := wa) hl hK hs hk ha
  have hXpre := cw_bodyPre hl (frameSize_bound_of_le hK) hpre hs (wa := wa)
  have hYe : (a.callEntry.withRegions (cwEntry sig wa s (frameSize K)).rd (cwEntry sig wa s (frameSize K)).wr).gpr .esp =
      (cwEntry sig wa s (frameSize K)).gpr .esp := by
    simp only [State.withRegions_gpr, State.callEntry_esp, cwEntry, ha.gpr .esp (by decide) (by decide)]
  have hsa := stackArgs_congrG hl hXpre hYe hGf hGd
  refine WP.call (k := slotContract (sig.contract abi pre post wa stack leak) K fns) h.1 hsp
    (by omega_using [hEn, hsb, hd]) (entryS_pre (wa := wa) hl hK hpre hs hk ha) hcv hcw ?_
  intro c hrd hwr hcs hfr _ ⟨s₂, hm, hg, hq⟩
  have hcesp : c.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (frameSize K) := by
    rw [hcs .esp (by decide), hesp]
  refine ⟨by rw [hrd, ha.rd, cwW_rd], by rw [hwr, ha.wr, cwW_wr], hcesp, fun q hq' => ?_, ?_, ?_⟩
  · by_cases hq'' : q = .esp
    · exact .inr hq''
    · refine .inl ?_
      have hne : q ≠ .eax ∧ q ≠ .ecx := by
        constructor <;> (intro h; subst h; simp [calleeSaved] at hq')
      rw [hcs q hq', ha.gpr q hne.1 hne.2, cwW_gpr sig s hne.1 hq'']
  · -- Memory changes only within the writable buffers and the stack below `esp`.
    have f₀ := (cwW_mem hl (frameSize_bound_of_le hK) hs).2.1
    rw [hF] at f₀
    have f₁ := ha.frame
    rw [hP, hR] at f₁
    rw [hesp, below_frame64 hl hs (by omega_using [hd])] at hfr
    refine Frame.trans (Frame.trans (Frame.sub f₀ fun r hr => ?_) (Frame.sub f₁ fun r hr => ?_))
      (Frame.sub hfr fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        Offset.sub_below _ (by omega_using []) (by omega_using [hB, hK])⟩
    · rcases mem_pair hr with rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          Offset.sub_below _ (by omega_using []) (by omega_using [])⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        have e : (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K) + BitVec.ofNat 64 (4 * K) =
            (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K - 4 * K) := by
          rw [Offset.sub_ofNat_eq _ (show frameSize K - 4 * K ≤ frameSize K by omega_using []),
            show frameSize K - (frameSize K - 4 * K) = 4 * K by omega_using [hk]]
        rw [e]
        exact Offset.sub_below _ (by omega_using []) (by omega_using [hk])
    · rcases List.mem_append.mp hr with hr | hr
      · have hy : (r, true) ∈ bodyRegions sig wa s (frameSize K) := by simpa [cwEntry] using hr
        rcases List.mem_append.mp hy with hy | hy
        · exact ⟨r, List.mem_append_left _ (List.mem_map.mpr ⟨(r, true), List.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩),
            fun _ h => h⟩
        · split at hy
          · simp at hy
          · simp only [List.mem_singleton, Prod.mk.injEq] at hy
            obtain ⟨rfl, -⟩ := hy
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
              Offset.sub_below _ (by omega_using []) (by omega_using [hB, hK])⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          Offset.sub_below _ (by omega_using [hd]) (by omega_using [hd])⟩
  · -- The postcondition, which reads the memory on entry only within the buffers.
    have hq' : (sig.contract abi pre post wa stack leak).post
        (a.callEntry.withRegions (cwEntry sig wa s (frameSize K)).rd (cwEntry sig wa s (frameSize K)).wr)
          (dropSlot s₂) := by
      have e : dropSlot (a.callEntry.withRegions ((cwEntry sig wa s (frameSize K)).rd ++ [slotsAt K fns.length s])
          (cwEntry sig wa s (frameSize K)).wr) = a.callEntry.withRegions (cwEntry sig wa s (frameSize K)).rd
            (cwEntry sig wa s (frameSize K)).wr := by
        simp only [dropSlot, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr,
          List.dropLast_concat]
      have := hq
      simp only [slotContract] at this
      rwa [e] at this
    rw [post_stack, hsa, cwEntry_args hl (frameSize_bound_of_le hK) hs] at hq'
    simp only [dropSlot_mem, dropSlot_gpr, State.withRegions_mem, hm, hg .edx (by decide), hg .eax (by decide)] at hq'
    refine hpost _ _ _ _ _ (stackArgs_length sig s) (fun b hb x hx => ?_) hq'
    have hb' : b ∈ allRegions sig wa (cwEntry sig wa s (frameSize K)) := by
      rw [cwEntry_regions hl (frameSize_bound_of_le hK) hs]; exact List.mem_append_left _ hb
    rw [← cw_agree (wa := wa) hl (frameSize_bound_of_le hK) hs b hb x hx]
    exact hGf x fun g hg' hc => hGd g hg' b hb' x hc hx

end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs copyArg)
open VG.Impl.CallFwd.X86 (callFwdS storeAddrs storeAddr)

/-- The addresses' stores never write `esp`. -/
theorem storeAddrs_noSp : ∀ (j : Nat) (fns : List String), NoSp (storeAddrs j fns)
  | _, [] => fun i hi => by simp [storeAddrs, instrs] at hi
  | j, n :: ns => fun i hi => by
    rw [storeAddrs, instrs, List.mem_append] at hi
    rcases hi with hi | hi
    · have : i = .symPush .eax n ∨ i = .pop .ecx 1 ∨ i = .store ⟨.esp, 4 * j⟩ .eax := by
        simpa [storeAddr, instrs] using hi
      rcases this with rfl | rfl | rfl <;> rfl
    · exact storeAddrs_noSp (j + 1) ns i hi

/-- `callFwdS`'s frame body writes `esp` only if its callee does. -/
theorem fwdS_main_noSp {m k : Nat} {fns : List String} {name : String} {body : Prog isa} (hsp : NoSp body) :
    NoSp (.seq (.block (copyArgs (frameSize k) m)) (.seq (storeAddrs k fns) (.call name body)) : Prog isa) := by
  intro i hi
  simp only [instrs, List.mem_append] at hi
  rcases hi with hi | hi | hi
  · simp only [copyArgs, copyArg, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨_, -, rfl | rfl⟩ := hi <;> rfl
  · exact storeAddrs_noSp k fns i hi
  · exact hsp i hi

/-- `callFwdS` writes `esp` only in its frame and its call, if its callee
does only in its frames. -/
theorem callFwdS_noSp {m k : Nat} {fns : List String} {name : String} {body : Prog isa} (hsp : NoSp body) :
    NoSp (callFwdS m k fns name body) := by
  intro i hi
  simp only [callFwdS, instrs, List.mem_cons, List.mem_append] at hi
  rcases hi with (rfl | hi) | hi
  · rfl
  · exact fwdS_main_noSp (m := m) (k := k) (fns := fns) (name := name) hsp i
      (by simp only [instrs, List.mem_append]; exact hi)
  · simp only [List.not_mem_nil, or_false] at hi; subst hi; rfl

theorem stackUse_storeAddrs : ∀ (j : Nat) (fns : List String), stackUse (storeAddrs j fns) ≤ 4
  | _, [] => by simp [storeAddrs, stackUse]
  | j, _ :: ns => by
    have := stackUse_storeAddrs (j + 1) ns
    simp only [storeAddrs, storeAddr, stackUse, frameBytes]
    omega_using [this]

/-- The stack `callFwdS` and its callee use: its frame, and the callee's with
its return address (or the four bytes of `symPush`). -/
theorem stackUse_callFwdS {m k : Nat} {fns : List String} {name : String} {body : Prog isa} :
    stackUse (callFwdS m k fns name body) ≤ stackUse body + 4 + frameSize k := by
  have := stackUse_storeAddrs k fns
  simp only [callFwdS, stackUse, frameBytes, Nat.zero_max]
  omega_using [this]

theorem fwdS_wp {fns : List String} {name : String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) K fns)
    (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) (hsp : NoSp body) (hd : stackUse body ≤ stack)
    (hB : frameSize K < 4096) (hk : 4 * (K + fns.length) ≤ frameSize K)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    {s : State} (hs : (sig.contract abi pre post wa (stack + frameSize K + 4) leak).pre s) :
    WP isa (callFwdS (slots sig) K fns name body) s fun G =>
      abiPreserved s G ∧ (sig.contract abi pre post wa (stack + frameSize K + 4) leak).post s G := by
  obtain ⟨hsb, hfit⟩ := cw_sp hl hs
  have hB' := frameSize_ge K
  have hE := (s.gpr .esp).isLt
  have hlow := cw_low hl hs
  have hres := cw_res hl hs
  refine WP.frameAlloc (by omega_using [hB']) hB (by simp only [frameSize]; omega_using []) (by omega_using [hsb])
    (fwdS_main_noSp hsp) ?_
  refine WP.seq (WP.block ⟨_, (cwW_mem hl (frameSize_bound_of_le hK) hs).1, ?_⟩)
  obtain ⟨a, ea, ha⟩ := cwS_store (wa := wa) hl hs hk
  refine WP.seq ⟨_, a, ea, ?_⟩
  refine WP.mono (cwS_call_wp h hl hK hsp hd hk hpre hpost hs ha) fun c hc mm u fl => ?_
  obtain ⟨-, -, hspc, hcsc, hfs, hq⟩ := hc
  -- The `free` loses the frame's bytes, which lie apart from the buffers and
  -- the return address.
  have hF : below (s.gpr .esp) (frameSize K) =
      ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (frameSize K), frameSize K⟩ := by
    simp only [below]; rw [Taint.sub_setWidth (by omega_using [hsb])]
  rw [hF] at fl
  have hfl : ∀ b ∈ Sig.bufs sig.params (stackArgs sig s), ∀ x, b.1.Contains x 1 → mm x = c.mem x :=
    fun b hb x hx => fl x fun R hR hc => by
      simp only [List.mem_singleton] at hR; subst hR
      exact hlow b (bufs_mem hb) _ _ (Nat.le_refl _) (by omega_using []) x hc hx
  show abiPreserved s { freed (frameSize K) c with mem := mm, unknowns := u } ∧
    (sig.contract abi pre post wa (stack + frameSize K + 4) leak).post s
      { freed (frameSize K) c with mem := mm, unknowns := u }
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · -- The callee-saved registers.
    by_cases hq' : q = .esp
    · subst hq'
      show (freed (frameSize K) c).gpr .esp = s.gpr .esp
      rw [freed_esp, hspc, BitVec.sub_add_cancel]
    · show (freed (frameSize K) c).gpr q = s.gpr q
      rw [freed_gpr _ _ hq']
      exact (hcsc q hq).resolve_right hq'
  · -- The return address: memory changes only within the writable buffers and below `esp`.
    show mm.readW _ 32 = _
    rw [fl.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [hsb, hE])) (by decide)]
    refine hfs.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨y, hy, -, rfl⟩ := mem_filter_map hr
      exact (hres y (bufs_mem hy)).1
    · simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [hsb, hE])
  · -- The postcondition, which reads the memory on return only within the buffers.
    rw [post_stack]
    show Curry.apply _ post (stackArgs sig s) s.mem mm
      (((freed (frameSize K) c).gpr .edx ++ (freed (frameSize K) c).gpr .eax).setWidth _)
    rw [freed_gpr _ _ (by decide), freed_gpr _ _ (by decide)]
    exact hpostOut _ _ _ _ _ (stackArgs_length sig s) (fun b hb x hx => (hfl b hb x hx).symm) hq


end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs)
open VG.Impl.CallFwd.X86 (callFwdS storeAddrs)

/-- With the functions' addresses public, the contract's public data is that
of the contract without them, and the addresses. -/
theorem pub_withFns {x : String} {xs : List String} {st : Nat} {s₁ s₂ : State} :
    (sig.contract (abi.withFns (x :: xs)) pre post wa st leak).pub s₁ s₂ ↔
      (sig.contract abi pre post wa st leak).pub s₁ s₂ ∧
        ∀ g ∈ x :: xs, isa.fnAddr s₁ g = isa.fnAddr s₂ g := by
  simp only [Sig.contract, Abi.withFns]
  split
  · exact ⟨False.elim, fun h => h.1.elim⟩
  · cases leak with
    | none =>
      exact ⟨fun ⟨⟨a, fa⟩, b, c⟩ => ⟨⟨a, b, c⟩, fa⟩, fun ⟨⟨a, b, c⟩, fa⟩ => ⟨⟨a, fa⟩, b, c⟩⟩
    | some f =>
      exact ⟨fun ⟨⟨⟨a, fa⟩, l⟩, b, c⟩ => ⟨⟨⟨a, l⟩, b, c⟩, fa⟩,
        fun ⟨⟨⟨a, l⟩, b, c⟩, fa⟩ => ⟨⟨⟨a, fa⟩, l⟩, b, c⟩⟩

theorem syms_of_fnAddr {s₁ s₂ : State} {g : String} (h : isa.fnAddr s₁ g = isa.fnAddr s₂ g) :
    s₁.syms g = s₂.syms g := by
  have h' : ((s₁.syms g).setWidth 64).toNat = ((s₂.syms g).setWidth 64).toNat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h'
  have l₁ := (s₁.syms g).isLt
  have l₂ := (s₂.syms g).isLt
  rw [Nat.mod_eq_of_lt (by omega_using [l₁]), Nat.mod_eq_of_lt (by omega_using [l₂])] at h'
  exact BitVec.eq_of_toNat_eq h'

/-- Two runs of `callFwdS` leak the same. -/
theorem fwdS_ct {x : String} {xs : List String} {name : String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) K (x :: xs))
    (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) (hk : 4 * (K + (x :: xs).length) ≤ frameSize K)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + frameSize K + 4) leak).pre
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + frameSize K + 4) leak).pub
      (callFwdS (slots sig) K (x :: xs) name body) := by
  let K' := sig.contract abi pre post wa (stack + frameSize K + 4) leak
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, (K'.pre σ₁ ∧ K'.pre σ₂ ∧ K'.pub σ₁ σ₂ ∧
      ∀ g ∈ x :: xs, σ₁.syms g = σ₂.syms g) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, ⟨hab.1, hab.2.1, (pub_withFns.mp hab.2.2).1,
      fun g hg => syms_of_fnAddr ((pub_withFns.mp hab.2.2).2 g hg)⟩, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : K'.pre σ₁ ∧ K'.pre σ₂ ∧ K'.pub σ₁ σ₂ ∧ ∀ g ∈ x :: xs, σ₁.syms g = σ₂.syms g
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp, hsy⟩ := hP0
  have hsp12 : σ₁.gpr .esp = σ₂.gpr .esp := ((pubL_stack hl).mp hp).1.1
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => a = allocFrame (frameSize K) σ₁ ∧
    b = allocFrame (frameSize K) σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  -- The arguments are copied.
  refine RelCT.seq (R := fun a b => a = cwW sig σ₁ (frameSize K) ∧ b = cwW sig σ₂ (frameSize K))
    (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, (cwW_mem hl (frameSize_bound_of_le hK) h₁).1,
      by rw [(cwW_mem hl (frameSize_bound_of_le hK) h₂).1, hsp12], rfl, rfl⟩
  -- The addresses are stored.
  refine RelCT.seq (R := fun a b => Stored K (x :: xs) (cwW sig σ₁ (frameSize K)) a ∧
    Stored K (x :: xs) (cwW sig σ₂ (frameSize K)) b) (fun a b t₁ t₂ a' b' hab e₁ e₂ => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨c₁, f₁, g₁⟩ := cwS_store (wa := wa) hl h₁ hk
    obtain ⟨c₂, f₂, g₂⟩ := cwS_store (wa := wa) hl h₂ hk
    obtain ⟨rfl, rfl⟩ := Exec.det e₁ f₁
    obtain ⟨rfl, rfl⟩ := Exec.det e₂ f₂
    rw [cwW_esp, cwW_esp, hsp12]
    exact ⟨rfl, g₁, g₂⟩
  -- The call.
  refine RelCT.callEx (k := slotContract (sig.contract abi pre post wa stack leak) K (x :: xs))
    h.1 h.2 fun a b hab => ?_
  obtain ⟨ha, hb⟩ := hab
  obtain ⟨c₁, w₁⟩ := entryS_covers (wa := wa) hl hK h₁ hk ha
  obtain ⟨c₂, w₂⟩ := entryS_covers (wa := wa) hl hK h₂ hk hb
  obtain ⟨G₁, f₁, g₁⟩ := entryG (wa := wa) hl hK h₁ hk ha
  obtain ⟨G₂, f₂, g₂⟩ := entryG (wa := wa) hl hK h₂ hk hb
  have he : ∀ {σ c : State}, Stored K (x :: xs) (cwW sig σ (frameSize K)) c →
      (c.callEntry.withRegions (cwEntry sig wa σ (frameSize K)).rd (cwEntry sig wa σ (frameSize K)).wr).gpr .esp =
        (cwEntry sig wa σ (frameSize K)).gpr .esp :=
    fun hc => by simp only [State.withRegions_gpr, State.callEntry_esp, cwEntry, hc.gpr .esp (by decide) (by decide)]
  have hd : ∀ {σ c : State}, dropSlot (entryS sig wa K (x :: xs).length σ c) =
      c.callEntry.withRegions (cwEntry sig wa σ (frameSize K)).rd (cwEntry sig wa σ (frameSize K)).wr := by
    intro σ c
    simp only [dropSlot, entryS, State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr,
      List.dropLast_concat]
  refine ⟨_, _, _, _, entryS_pre (wa := wa) hl hK hpre h₁ hk ha, entryS_pre (wa := wa) hl hK hpre h₂ hk hb, ⟨?_, ?_⟩,
    c₁, w₁, c₂, w₂, ?_⟩
  · show (sig.contract abi pre post wa stack leak).pub (dropSlot (entryS sig wa K (x :: xs).length σ₁ a))
      (dropSlot (entryS sig wa K (x :: xs).length σ₂ b))
    rw [hd, hd]
    exact pub_congrG hl hleak (cw_bodyPre hl (frameSize_bound_of_le hK) hpre h₁) (cw_bodyPre hl
      (frameSize_bound_of_le hK) hpre h₂) (cw_bodyPub hl (frameSize_bound_of_le hK) h₁ h₂ hp hleak)
      (he ha) (he hb) f₁ f₂ g₁ g₂
  · intro g hg
    show a.syms g = b.syms g
    rw [ha.syms, hb.syms, cwW_syms, cwW_syms]
    exact hsy g hg
  · rw [ha.gpr .esp (by decide) (by decide), hb.gpr .esp (by decide) (by decide), cwW_esp, cwW_esp, hsp12]

end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize)
open VG.Impl.CallFwd.X86 (callFwdS)

/-- Code `body` verified against the slots' contract of `sig.contract` with
`stack` bytes of stack (`SlotVerified`) with the slots from word `K` up,
whose arguments take `slots sig ≤ K` slots on the stack, is verified against
`sig.contract`, with the addresses of the functions `x :: xs` public, with
`frameSize K + 4` more bytes of stack, when called by `callFwdS`, which
copies its arguments and stores those addresses from word `K` of its frame, if the contract reads the memory on entry only within
the buffers (`hpre`, `hpost`, `hleak`) and the postcondition the memory on
return only within them (`hpostOut`). -/
theorem Verified.callFwdS {x : String} {xs : List String} {name : String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) K (x :: xs))
    (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) (hsp : NoSp body) (hd : stackUse body ≤ stack)
    (hB : frameSize K < 4096) (hk : 4 * (K + (x :: xs).length) ≤ frameSize K)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + frameSize K + 4) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callFwdS (slots sig) K (x :: xs) name body)
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + frameSize K + 4) leak) :=
  ⟨fun _ hs => fwdS_wp h hl hK hsp hd hB hk hpre hpost hpostOut hs, fwdS_ct h hl hK hk hpre hleak, hsat⟩

end

/-! ## Its callers, with their cleanup -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack K : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.CallWipe.X86 (frameSize copyArgs copyArg)
open VG.Impl.CallFwd.X86 (callFwdS storeAddrs storeAddr)

theorem inames_storeAddrs : ∀ (j : Nat) (fns : List String), inames (storeAddrs j fns) = []
  | _, [] => rfl
  | j, _ :: ns => by simp only [storeAddrs, storeAddr, inames, inames_storeAddrs (j + 1) ns]; rfl

theorem inames_callFwdS {m k : Nat} {fns : List String} {name : String} {c : Prog isa} :
    inames (callFwdS m k fns name c) = inames c := by
  simp only [callFwdS, inames, inames_storeAddrs, List.nil_append]

/-- `callFwdS` leaves the frame pointer to frame records where its callee does. -/
theorem callFwdS_fpOk {m k : Nat} {fns : List String} {name : String} {c : Prog isa} (h : fpOk c = true) :
    fpOk (callFwdS m k fns name c) = true := by
  have hs : ∀ j (fns : List String), fpOk (storeAddrs j fns) = true := by
    intro j fns
    induction fns generalizing j with
    | nil => rfl
    | cons n ns ih => rw [storeAddrs, fpOk_seq, ih]; rfl
  exact fpOk_frame (by rw [fpOk_seq, copyArgs_fp, fpOk_seq, hs, fpOk_call, h]; rfl)

/-- `callFwdS` has no MMX instruction where its callee has none. -/
theorem callFwdS_noMmx {m k : Nat} {fns : List String} {name : String} {c : Prog isa}
    (h : ∀ i ∈ instrs c, i.isMmx = false) :
    (callFwdS m k fns name c).allInstrs (fun i => !i.isMmx) = true := by
  have hs : ∀ j (fns : List String), ∀ i ∈ instrs (storeAddrs j fns), i.isMmx = false := by
    intro j fns
    induction fns generalizing j with
    | nil => intro i hi; simp [storeAddrs, instrs] at hi
    | cons n ns ih =>
      intro i hi
      rw [storeAddrs, instrs, List.mem_append] at hi
      rcases hi with hi | hi
      · have : i = .symPush .eax n ∨ i = .pop .ecx 1 ∨ i = .store ⟨.esp, 4 * j⟩ .eax := by
          simpa [storeAddr, instrs] using hi
        rcases this with rfl | rfl | rfl <;> rfl
      · exact ih (j + 1) i hi
  rw [Code.allInstrs_eq]
  refine List.all_eq_true.mpr fun i hi => ?_
  simp only [callFwdS, instrs, List.mem_cons, List.mem_append] at hi
  rcases hi with (rfl | hi | hi | hi) | rfl | hi
  · rfl
  · simp only [copyArgs, copyArg, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨_, -, rfl | rfl⟩ := hi <;> rfl
  · simp [hs _ _ i hi]
  · simp [h i hi]
  · rfl
  · simp at hi

/-- `c'`, which is `c` with the functions `x :: xs` called through slots
(`Slotted`), called by `callFwdS` with their addresses, and the cleanup of
its whole stack after it: what is verified of `c` is verified of it, with the
addresses public, and it returns without secret residue. -/
theorem verifiedScrubbedSlotted {x : String} {xs : List String} {name : String} {c c' : Prog isa} {rb W : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hS : Slotted (slotsOf K (x :: xs)) 0 c c')
    (hl : Sig.noLists sig.params = true) (hK : slots sig ≤ K) (hc : NoSp c) (hn : inames c = [])
      (hd : stackUse c ≤ stack)
    (hm : c.allInstrs (fun i => !i.isMmx) = true) (hfp : fpOk c = true)
    (hB : frameSize K < 4096) (hk : 4 * (K + (x :: xs).length) ≤ frameSize K)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa W leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak)
    (hW : stack + frameSize K + 4 = W) (hF : Scrub.FrameOk W) (hrb : sig.retBits abi.ptrBits = rb) :
    VerifiedScrubbed target (Impl.Scrub.X86.scrubAll rb W (callFwdS (slots sig) K (x :: xs) name c'))
      (sig.contract (abi.withFns (x :: xs)) pre post wa W leak) rb := by
  subst hW
  have hslot : SlotVerified c' (sig.contract abi pre post wa stack leak) K (x :: xs) :=
    SlotVerified.of_slotted hS hc hn hd h.1 h.2.1 (fun _ _ _ _ hp => ((pubL_stack hl).mp hp).1.1)
      (fun _ hs => ((pre_stack hl).mp hs).1.1)
  have hV := Verified.callFwdS (name := name) hslot hl hK (hS.noSp hc)
    (by rw [hS.stackUse_eq]; exact hd) hB hk hpre hpost hpostOut
    hsat hleak
  have hA : Scrub.ScrubAbi (abi.withFns (x :: xs)) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, Scrub.ScrubAbi.plain.wf,
      fun s₁ s₂ h => Scrub.ScrubAbi.plain.pub s₁ s₂ h.1, fun _ _ h => h, Scrub.abi_args_len⟩
  have hsu := stackUse_callFwdS (m := slots sig) (k := K) (fns := x :: xs) (name := name) (body := c')
  rw [hS.stackUse_eq] at hsu
  have hm' : ∀ i ∈ instrs c', i.isMmx = false := fun i hi => by
    rcases hS.instrs_sub i hi with h' | ⟨d, rfl⟩ | rfl
    · rw [Code.allInstrs_eq] at hm
      simpa using List.all_eq_true.mp hm i h'
    · rfl
    · rfl
  have r := Scrub.Verified.scrubAllT hA hV (callFwdS_noSp (hS.noSp hc)) (by omega_using [hsu, hd])
    (fun s₁ s₂ hp n hn' => by
      rw [inames_callFwdS] at hn'
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (hS.inames_sub hn n hn')
      exact hp.2 p.2 (mem_slotsOf hp').2.2)
    (callFwdS_noMmx hm') hF hrb.symm (hrb ▸ Scrub.postOut_of_local hA (pre := pre) (wa := wa)
      (stack := stack + frameSize K + 4) (leak := leak)
      fun vs m m₁ m₂ r hl' hb hp => hpostOut vs m m₁ m₂ r hl' hb hp)
  exact ⟨r.1, r.2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified r.1 (Scrub.scrubAll_fpSafe _ _ (callFwdS_fpOk (hS.fpOk_of hfp)))⟩

end

/-! ## Code made to call through slots -/

open VG.Impl.CallFwd.X86 (slotted pushBytes callsAny) in
/-- `slotted ts rn off c` is `c` with some of its calls made through the
slots `ts`. -/
theorem slotted_slotted (ts : List (String × Nat)) (rn : String → Nat → String) :
    ∀ (c : Prog isa) (off : Nat), Slotted (ts.map fun p => (p.2, p.1)) off c (slotted ts rn off c)
  | .block _, _ => .refl _
  | .seq a b, off => .seq (slotted_slotted ts rn a off) (slotted_slotted ts rn b off)
  | .ite k a b, off => .ite k (slotted_slotted ts rn a off) (slotted_slotted ts rn b off)
  | .loop b k, off => .loop k (slotted_slotted ts rn b off)
  | .call n b, off => by
    simp only [slotted]
    split
    · rename_i n' j h
      have hn := List.find?_some h
      have hm := List.mem_of_find?_eq_some h
      simp only [beq_iff_eq] at hn
      subst hn
      split
      · exact .slot b (List.mem_map.mpr ⟨_, hm, rfl⟩) ‹_›
      · exact .refl _
    · split
      · exact .call n _ (slotted_slotted ts rn b (off + 4))
      · exact .refl _
  | .frame i b k, off => by
    simp only [slotted]
    split
    · rename_i e h
      have hf : fixedFrame i = true ∧ frameBytes i = e := by
        cases i <;> simp only [pushBytes, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
          exact ⟨rfl, rfl⟩
      have := Slotted.frame (slots := ts.map fun p => (p.2, p.1)) (off := off) i k
        (slotted_slotted ts rn b (off + frameBytes i)) hf.1
      rwa [hf.2] at this
    · exact .refl _
  | .icall .., _ => .refl _

end VG.X86
