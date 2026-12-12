module

public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Framework.X86_64.Select
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs

/-!
# Code whose calls are made through selectors of slots instead (x86-64)

`Slotted` (`SlotCalls.lean`) for calls through selectors
(`Impl/Select/X86_64.lean`) in place of indirect calls: code `c'` that is
`c` with some of its calls made by loading the address in a slot into
`r11` and calling a selector of the functions of an interface, which the
caller stores in the slots (`ForwardSlots.lean`). `SelSlotted slots N off c
c' c''` says so, of `c''` too, which is `c'` with the code its selectors
never jump to left out (`codeAtP`): the two have the same runs
(`SelSlotted.execEq`), and `c''`'s instructions are `c`'s, and the
selectors' own (`SelSlotted.instrs`), which is what the checks of its
cleanup need.

The call of `n`, candidate `k` of the selector's candidates `fs`, is in `c`
a call of `prefixed n fs k b`: `n`'s code `b` after what the call through the
selector does before it (`lea r11`, the comparisons), so that a run of `c`
is one of `c''` through the same states (`SelSlotted.run₂`), whose leakage
adds the slots' addresses and the comparisons' branches. That needs the
candidates' names to be distinct (`SelNames`), and their addresses
(`SymsDistinct`). What is verified of `c` is then verified of `c''`, with the
slots (`SlotVerified.of_selSlotted`).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Select.X86_64 Select

/-- The word at `[rsp + d]`. -/
abbrev slotMem (d : Nat) : MemOp := { base := .rsp, disp := (d : Int) }

/-- The candidates' names are distinct, and among `N`. -/
def SelNames (N : List String) (fs : List (String × Prog isa)) : Prop :=
  (fs.map (·.1)).Nodup ∧ ∀ q ∈ fs, q.1 ∈ N

/-- The functions of distinct names of `N` are at distinct addresses. -/
def SymsDistinct (N : List String) (σ : String → BitVec 64) : Prop :=
  ∀ f ∈ N, ∀ g ∈ N, f ≠ g → σ f ≠ σ g

/-- `SymsDistinct` from the statement `Abi.withTables` (and the contracts of
functions that call through selectors) make of the functions they name:
`fns.Pairwise fun f g => f ≠ g → fnAddr s f ≠ fnAddr s g`. -/
theorem symsDistinct_of_pairwise {N : List String} {σ : String → BitVec 64}
    (h : N.Pairwise fun f g => f ≠ g → σ f ≠ σ g) : SymsDistinct N σ := by
  intro f hf g hg hne
  induction N with
  | nil => simp at hf
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hf with e₁ | hf'
    · rcases List.mem_cons.mp hg with e₂ | hg'
      · exact absurd (e₁.trans e₂.symm) hne
      · subst e₁; exact h.1 g hg' hne
    · rcases List.mem_cons.mp hg with e₂ | hg'
      · subst e₂; exact fun e => h.1 f hf' hne.symm e.symm
      · exact ih h.2 hf' hg'

/-- The instructions of a call through a selector that are not its candidates'. -/
def SelInstr (i : Instr) : Prop :=
  (∃ m, i = .mov .r11 (.mem m)) ∨ (∃ f, i = .leaSym .r10 f) ∨ i = .alu .cmp .r11 (.reg .r10) ∨
    ∃ f b, i = .jmpSym f b

/-- `c'` is `c` with some of its calls made through selectors of the slots,
and `c''` is `c'` with the code its selectors never jump to left out. -/
inductive SelSlotted (slots : List (Nat × String)) (N : List String) :
    Nat → Prog isa → Prog isa → Prog isa → Prop
  | refl {off : Nat} (c : Prog isa) : SelSlotted slots N off c c c
  | sel {off j k : Nat} {n sel : String} {fs : List (String × Prog isa)} {b : Prog isa} :
      (j, n) ∈ slots → fs[k]? = some (n, b) → SelNames N fs →
      (∀ q ∈ fs, q.2.all (fun i => !isa.writesSp i) = true) →
      SelSlotted slots N off (.call n (prefixed n fs k b))
        (.seq (.block [.mov .r11 (.mem (slotMem (off + j)))]) (.call sel (codeAt (· == k) 0 fs)))
        (.seq (.block [.mov .r11 (.mem (slotMem (off + j)))]) (.call sel (codeAtP (· == k) 0 fs)))
  | seq {off : Nat} {a b a' b' a'' b'' : Prog isa} :
      SelSlotted slots N off a a' a'' → SelSlotted slots N off b b' b'' →
      SelSlotted slots N off (.seq a b) (.seq a' b') (.seq a'' b'')
  | ite {off : Nat} {t e t' e' t'' e'' : Prog isa} (k : Cond) :
      SelSlotted slots N off t t' t'' → SelSlotted slots N off e e' e'' →
      SelSlotted slots N off (.ite k t e) (.ite k t' e') (.ite k t'' e'')
  | loop {off : Nat} {b b' b'' : Prog isa} (k : Cond) :
      SelSlotted slots N off b b' b'' → SelSlotted slots N off (.loop b k) (.loop b' k) (.loop b'' k)
  | call {off : Nat} {b b' b'' : Prog isa} (n n' : String) :
      SelSlotted slots N (off + 8) b b' b'' → SelSlotted slots N off (.call n b) (.call n' b') (.call n' b'')
  | frame {off : Nat} {b b' b'' : Prog isa} (i j : Instr) :
      SelSlotted slots N (off + i.frameBytes) b b' b'' →
      SelSlotted slots N off (.frame i b j) (.frame i b' j) (.frame i b'' j)

/-! ## The pruned selector's code -/

namespace Select

theorem mem_instrs_codeAtP {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)} {i : Instr},
    i ∈ instrs (codeAtP reach j fs) → SelInstr i ∨ ∃ l p, reach (j + l) = true ∧ fs[l]? = some p ∧ i ∈ instrs p.2
  | _, [], i, h => by simp [codeAtP, instrs] at h
  | j, [(f, b)], i, h => by
    change i ∈ instrs (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) (bif reach j then b else .block [])) at h
    simp only [instrs, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact .inl (.inr (.inr (.inr ⟨_, _, rfl⟩)))
    · cases e : reach j <;> rw [e] at h
      · simp [instrs] at h
      · exact .inr ⟨0, _, by simpa using e, rfl, h⟩
  | j, (f, b) :: g :: gs, i, h => by
    change i ∈ instrs (.seq (.block (cmpAddr f)) (.ite .e (.seq (.block [(Instr.jmpSym f (reach j) : Instr)])
      (bif reach j then b else .block [])) (codeAtP reach (j + 1) (g :: gs)))) at h
    simp only [cmpAddr, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | (rfl | h) | h
    · exact .inl (.inr (.inl ⟨_, rfl⟩))
    · exact .inl (.inr (.inr (.inl rfl)))
    · exact .inl (.inr (.inr (.inr ⟨_, _, rfl⟩)))
    · cases e : reach j <;> rw [e] at h
      · simp [instrs] at h
      · exact .inr ⟨0, _, by simpa using e, rfl, h⟩
    · rcases mem_instrs_codeAtP h with h | ⟨l, p, hr, hp, h⟩
      · exact .inl h
      · exact .inr ⟨l + 1, p, by rw [← hr]; congr 1; omega, by simpa using hp, h⟩

theorem x86_64Depth_codeAtP {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)} {d : Nat},
    (∀ l p, reach (j + l) = true → fs[l]? = some p → p.2.x86_64Depth ≤ d) → (codeAtP reach j fs).x86_64Depth ≤ d
  | _, [], _, _ => Nat.zero_le _
  | j, [(f, b)], d, h => by
    show max 0 (bif reach j then b else .block []).x86_64Depth ≤ d
    cases e : reach j
    · simp [Code.x86_64Depth]
    · have : b.x86_64Depth ≤ d := h 0 (f, b) (by simpa using e) rfl
      simp only [Bool.cond_true]; omega
  | j, (f, b) :: g :: gs, d, h => by
    have h₂ := x86_64Depth_codeAtP (reach := reach) (j := j + 1) (fs := g :: gs) (d := d)
      fun l p hr hp => h (l + 1) p (by rw [← hr]; congr 1; omega) (by simpa using hp)
    have h₁ : (bif reach j then b else .block []).x86_64Depth ≤ d := by
      cases e : reach j
      · simp [Code.x86_64Depth]
      · exact h 0 (f, b) (by simpa using e) rfl
    show max 0 (max (max 0 (bif reach j then b else .block []).x86_64Depth)
      (codeAtP reach (j + 1) (g :: gs)).x86_64Depth) ≤ d
    omega

theorem inames_codeAtP {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)},
    (∀ l p, reach (j + l) = true → fs[l]? = some p → UpperLock.inames p.2 = []) →
      UpperLock.inames (codeAtP reach j fs) = []
  | _, [], _ => rfl
  | j, [(f, b)], h => by
    show UpperLock.inames (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) (bif reach j then b else .block [])) = []
    cases e : reach j
    · rfl
    · simp only [UpperLock.inames, Bool.cond_true, List.nil_append]; exact h 0 (f, b) (by simpa using e) rfl
  | j, (f, b) :: g :: gs, h => by
    have h₂ := inames_codeAtP (reach := reach) (j := j + 1) (fs := g :: gs)
      fun l p hr hp => h (l + 1) p (by rw [← hr]; congr 1; omega) (by simpa using hp)
    have h₁ : UpperLock.inames (bif reach j then b else .block [] : Prog isa) = [] := by
      cases e : reach j
      · rfl
      · exact h 0 (f, b) (by simpa using e) rfl
    show UpperLock.inames (.seq (.block (cmpAddr f)) (.ite .e (.seq (.block [(Instr.jmpSym f (reach j) : Instr)])
      (bif reach j then b else .block [])) (codeAtP reach (j + 1) (g :: gs)))) = []
    simp only [UpperLock.inames, h₁, h₂, List.append_nil]

/-- The candidate a selector of `· == k` may jump to. -/
theorem reach_eq {k l : Nat} {fs : List (String × Prog isa)} {n : String} {b : Prog isa} {p : String × Prog isa}
    (hk : fs[k]? = some (n, b)) (hr : (0 + l == k) = true) (hp : fs[l]? = some p) : p = (n, b) := by
  simp only [Nat.zero_add, beq_iff_eq] at hr
  subst hr
  exact Option.some.inj (hp.symm.trans hk)

end Select

/-! ## What the code keeps -/

namespace SelSlotted

variable {slots : List (Nat × String)} {N : List String} {off : Nat} {c c' c'' : Prog isa}

/-- `c'` and `c''` have the same runs. -/
theorem execEq (h : SelSlotted slots N off c c' c'') : Select.ExecEq c' c'' := by
  induction h with
  | refl => exact .refl _
  | sel => exact .seq (.refl _) (.call _ _ (Select.execEq_codeAt _ 0 _))
  | seq _ _ iha ihb => exact .seq iha ihb
  | ite k _ _ iha ihb => exact .ite k iha ihb
  | loop k _ ih => exact .loop k ih
  | call n n' _ ih => exact .call n' n' ih
  | frame i j _ ih => exact .frame i j ih

theorem depth (h : SelSlotted slots N off c c' c'') : c''.x86_64Depth ≤ c.x86_64Depth := by
  induction h with
  | refl => exact Nat.le_refl _
  | @sel off j k n sel fs b _ hk _ _ =>
    have : (codeAtP (· == k) 0 fs).x86_64Depth ≤ b.x86_64Depth :=
      Select.x86_64Depth_codeAtP fun l p hr hp => by rw [Select.reach_eq hk hr hp]
    simp only [Code.x86_64Depth, x86_64Depth_prefixed]
    omega
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [Code.x86_64Depth]; omega
  | loop _ _ ih => simp only [Code.x86_64Depth]; omega
  | call _ _ _ ih => simp only [Code.x86_64Depth]; omega
  | frame _ _ _ ih => simp only [Code.x86_64Depth]; omega

/-- `c''`'s instructions are `c`'s, and the selectors' own. -/
theorem instrs (h : SelSlotted slots N off c c' c'') : ∀ i ∈ instrs c'', i ∈ instrs c ∨ SelInstr i := by
  induction h with
  | refl => exact fun i hi => .inl hi
  | @sel off j k n sel fs b _ hk _ _ =>
    intro i hi
    simp only [VG.instrs, List.mem_append, List.mem_singleton] at hi
    rcases hi with rfl | hi
    · exact .inr (.inl ⟨_, rfl⟩)
    · rcases Select.mem_instrs_codeAtP hi with h | ⟨l, p, hr, hp, h⟩
      · exact .inr h
      · rw [Select.reach_eq hk hr hp] at h
        exact .inl (by simp only [VG.instrs, prefixed, List.mem_append]; exact .inr h)
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    intro i hi
    simp only [VG.instrs, List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact (iha i hi).imp_left .inl
    · exact (ihb i hi).imp_left .inr
  | loop _ _ ih | call _ _ _ ih => exact ih
  | frame _ _ _ ih =>
    intro x hx
    simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with (rfl | hx) | rfl
    · exact .inl (.inl (.inl rfl))
    · exact (ih x hx).imp_left fun h => .inl (.inr h)
    · exact .inl (.inr rfl)

/-- What holds of `c`'s instructions, and of a selector's own, holds of `c''`'s. -/
theorem allInstrs {p : Instr → Bool} (hp : ∀ i, SelInstr i → p i = true) (h : SelSlotted slots N off c c' c'')
    (hc : c.allInstrs p = true) : c''.allInstrs p = true := by
  rw [Code.allInstrs_eq, List.all_eq_true] at hc ⊢
  intro i hi
  rcases h.instrs i hi with h | h
  · exact hc i h
  · exact hp i h

theorem all {p : Instr → Bool} (hp : ∀ i, SelInstr i → p i = true) (h : SelSlotted slots N off c c' c'')
    (hc : c.all p = true) : c''.all p = true := by
  refine Code.all_of_allInstrs (h.allInstrs hp ?_)
  rw [Code.allInstrs_eq, List.all_eq_true]
  exact Code.all_instrs hc

theorem inames (h : SelSlotted slots N off c c' c'') (hc : UpperLock.inames c = []) : UpperLock.inames c'' = [] := by
  induction h with
  | refl => exact hc
  | @sel off j k n sel fs b _ hk _ _ =>
    simp only [UpperLock.inames, prefixed, List.nil_append] at hc ⊢
    exact Select.inames_codeAtP fun l p hr hp => by rw [Select.reach_eq hk hr hp]; exact hc
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [UpperLock.inames, List.append_eq_nil_iff] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ ih => exact ih hc

/-- The code emitted writes `rsp` nowhere `c` and the selectors' candidates do not. -/
theorem spSafe (h : SelSlotted slots N off c c' c'') (hc : c.all (fun i => !isa.writesSp i) = true) :
    c'.all (fun i => !isa.writesSp i) = true := by
  induction h with
  | refl => exact hc
  | @sel off j k n sel fs b _ hk _ hsp =>
    simp only [Code.all, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨rfl, Code.all_of_allInstrs (allInstrs_codeAt (fun _ => rfl) rfl (fun _ _ => rfl) fun q hq => ?_)⟩
    rw [Code.allInstrs_eq, List.all_eq_true]
    exact Code.all_instrs (hsp q hq)
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | loop _ _ ih | call _ _ _ ih => exact ih hc
  | frame _ _ _ ih =>
    simp only [Code.all, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩

end SelSlotted

/-! ## The runs -/

namespace SelSlotted

variable {slots : List (Nat × String)} {N : List String} {sp : Addr} {D : Nat}

/-- No candidate before candidate `k` has the address of `n`. -/
theorem distinct_before {fs : List (String × Prog isa)} {k : Nat} {n : String} {b : Prog isa}
    {σ : String → BitVec 64} (hn : SelNames N fs) (hd : SymsDistinct N σ) (hk : fs[k]? = some (n, b)) :
    ∀ i < k, ∀ p, fs[i]? = some p → σ p.1 ≠ σ n := by
  intro i hi p hp
  have hik : i < fs.length := (List.getElem?_eq_some_iff.mp hp).1
  have hkk : k < fs.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨_, hp'⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨_, hk'⟩ := List.getElem?_eq_some_iff.mp hk
  refine hd _ (hn.2 _ (hp' ▸ List.getElem_mem hik)) _ (hn.2 _ (hk' ▸ List.getElem_mem hkk)) fun e => ?_
  have hne : (fs.map (·.1))[i]'(by simpa using hik) ≠ (fs.map (·.1))[k]'(by simpa using hkk) :=
    List.pairwise_iff_getElem.mp hn.1 i k (by simpa using hik) (by simpa using hkk) hi
  simp only [List.getElem_map, hp', hk'] at hne
  exact hne e

/-- A run of a call is one of the call through the selector of its slot. -/
theorem sel_run {off j k : Nat} {n sel : String} {fs : List (String × Prog isa)} {b : Prog isa} {s s' : State}
    {t : List Leak} (i : SlotInv slots sp D off s) (hm : (j, n) ∈ slots) (hk : fs[k]? = some (n, b))
    (hn : SelNames N fs) (hd : SymsDistinct N s.syms) (e : Exec isa (.call n (prefixed n fs k b)) s t s') :
    Exec isa (.seq (.block [.mov .r11 (.mem (slotMem (off + j)))]) (.call sel (codeAtP (· == k) 0 fs))) s
      (.addr (sp + BitVec.ofNat 64 j) :: callTrace (selTrace fs.length k) t) s' := by
  have hea : s.ea (slotMem (off + j)) = sp + BitVec.ofNat 64 j := ea_slot i.rsp
  have hl : s.load64 (sp + BitVec.ofNat 64 j) = some (s.syms n) := i.ld (j, n) hm
  have ok : SlotOk (slotMem (off + j)) n fs k s := ⟨hea ▸ hl, distinct_before hn hd hk⟩
  have hr : (0 + k == k) = true := by rw [Nat.zero_add, beq_self_eq_true]
  have e' := exec_slotSel (sel := sel) (reach := (· == k)) (j := 0) ok hk hr e
  rw [hea] at e'
  exact ((Select.ExecEq.seq (.refl (.block [.mov .r11 (.mem (slotMem (off + j)))]))
    (.call sel sel (Select.execEq_codeAt (· == k) 0 fs))) _ _ _).mp e'

/-- Two runs of `c` that leak the same are two runs of `c''` that leak the
same, to the same states. -/
theorem run₂ {off : Nat} {c c' c'' : Prog isa} (h : SelSlotted slots N off c c' c'') (hc : SpSafe c)
    (hn : UpperLock.inames c = []) (hd : c.x86_64Depth + off ≤ D) (hD : D < 2 ^ 64) {s₁ s₂ s₁' s₂' : State}
    {t₁ t₂ r₁ r₂ : List Leak} (i₁ : SlotInv slots sp D off s₁) (i₂ : SlotInv slots sp D off s₂)
    (hs : ∀ p ∈ slots, s₁.syms p.2 = s₂.syms p.2) (d₁ : SymsDistinct N s₁.syms) (d₂ : SymsDistinct N s₂.syms)
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂')
    (ht : t₁ ++ r₁ = t₂ ++ r₂) : t₁ = t₂ ∧ ∃ u, Exec isa c'' s₁ u s₁' ∧ Exec isa c'' s₂ u s₂' := by
  induction h generalizing s₁ s₂ s₁' s₂' t₁ t₂ r₁ r₂ with
  | refl c =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    exact ⟨rfl, _, e₁, e₂⟩
  | sel hm hk hnm _ =>
    obtain rfl := Exec.prefix hn e₁ e₂ ht
    exact ⟨rfl, _, sel_run i₁ hm hk hnm d₁ e₁, sel_run i₂ hm hk hnm d₂ e₂⟩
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
    obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega) i₁ i₂ hs d₁ d₂ f₁ f₂ ht
    obtain ⟨rfl, v, b₁, b₂⟩ := ihb hcb hn.2 (by omega) (i₁.of_exec hca f₁ (by omega) hD)
      (i₂.of_exec hca f₂ (by omega) hD) (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs)
      (by rw [Exec.syms f₁]; exact d₁) (by rw [Exec.syms f₂]; exact d₂) g₁ g₂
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
        obtain ⟨rfl, u, a₁, a₂⟩ := iha hca hn.1 (by omega) i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        exact ⟨rfl, _, .iteT k₁ a₁, .iteT k₂ a₂⟩
      | iteF => simp at ht
    | iteF k₁ f₁ =>
      cases e₂ with
      | iteT => simp at ht
      | iteF k₂ f₂ =>
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ihb hcb hn.2 (by omega) i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        exact ⟨rfl, _, .iteF k₁ a₁, .iteF k₂ a₂⟩
  | @loop off b b' b'' k _ ih =>
    have hcb : SpSafe b := hc
    generalize e : (Code.loop b k : Prog isa) = L at e₁
    induction e₁ generalizing s₂ t₂ r₁ r₂ with
    | block | seq | iteT | iteF | call | frame | icall | icallNext => cases e
    | loopExit f₁ k₁ _ =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hn hd i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        exact ⟨rfl, _, .loopExit a₁ k₁, .loopExit a₂ k₂⟩
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hn hd i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        simp at ht
    | loopNext f₁ k₁ g₁ _ ihn =>
      cases e
      cases e₂ with
      | loopExit f₂ k₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, -⟩ := ih hcb hn hd i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        simp at ht
      | loopNext f₂ k₂ g₂ =>
        simp only [List.append_assoc] at ht
        obtain ⟨rfl, u, a₁, a₂⟩ := ih hcb hn hd i₁ i₂ hs d₁ d₂ f₁ f₂ ht
        have ht := List.append_cancel_left ht
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        obtain ⟨rfl, v, b₁, b₂⟩ := ihn (i₁.of_exec hcb f₁ hd hD) (i₂.of_exec hcb f₂ hd hD)
          (by rw [Exec.syms f₁, Exec.syms f₂]; exact hs) (by rw [Exec.syms f₁]; exact d₁)
          (by rw [Exec.syms f₂]; exact d₂) g₂ ht rfl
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
      (fun h => (ih hc hn (by omega) j₁ j₂ hs d₁ d₂ f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hc hn (by omega) j₁ j₂ hs d₁ d₂ f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .call c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .call c₂ a₂ q₂
  | @frame off b b' b'' i j _ ih =>
    simp only [Code.x86_64Depth] at hd
    have hcb : SpSafe b := fun x hx => hc x (by simp [VG.instrs, hx])
    cases e₁ with
    | frame c₁ f₁ q₁ =>
    cases e₂ with
    | frame c₂ f₂ q₂ =>
    have j₁ := i₁.push c₁ (by omega) hD
    have j₂ := i₂.push c₂ (by omega) hD
    have hs' : ∀ p ∈ slots, _ := fun p hp => (congrFun (push_syms c₁) p.2).trans
      ((hs p hp).trans (congrFun (push_syms c₂) p.2).symm)
    obtain ⟨ea, rfl, er, et⟩ := leak_mid (by simp only [List.length_map]; exact addrs_length _ _ _)
      (by simp only [List.length_map]; exact addrs_length _ _ _)
      (fun h => (ih hcb hn (by omega) j₁ j₂ hs' (by rw [push_syms c₁]; exact d₁)
        (by rw [push_syms c₂]; exact d₂) f₁ f₂ h).1) ht
    obtain ⟨-, u, a₁, a₂⟩ := ih hcb hn (by omega) j₁ j₂ hs' (by rw [push_syms c₁]; exact d₁)
      (by rw [push_syms c₂]; exact d₂) f₁ f₂ (r₁ := []) (r₂ := []) rfl
    refine ⟨et, _, .frame c₁ a₁ q₁, ?_⟩
    rw [ea, er]
    exact .frame c₂ a₂ q₂

end SelSlotted

/-! ## What is verified of it -/

/-- What is verified of `c` is verified, with the slots, of `c''`, which
calls the functions `fns` through selectors of them, where the functions of
`N` are at distinct addresses. -/
theorem SlotVerified.of_selSlotted {c c' c'' : Prog isa} {K : Contract isa} {m : Nat} {fns N : List String}
    {D : Nat} (h : SelSlotted (slotOffs m fns) N 0 c c' c'') (hc : SpSafe c) (hn : UpperLock.inames c = [])
    (hd : c.x86_64Depth ≤ D) (hm : D + 8 * (m + 1 + fns.length) ≤ 2 ^ 64)
    (hcor : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hct : ConstantTime isa K.pre K.pub c)
    (hrsp : ∀ s₁ s₂, K.pre s₁ → K.pre s₂ → K.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp)
    (hdist : ∀ s, (K.withSlots m fns).pre s → SymsDistinct N s.syms) :
    SlotVerified c'' K m fns := by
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
    obtain ⟨-, u, f, -⟩ := h.run₂ hc hn hd hD (inv s hs) (inv s hs) (fun _ _ => rfl) (hdist s hs) (hdist s hs)
      hw hw rfl (r₁ := []) (r₂ := [])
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
      exact List.fst_mem_of_mem_zipIdx hi)) (hdist s₁ h₁) (hdist s₂ h₂) w₁ w₂ (r₁ := []) (r₂ := []) (by rw [hu])
    rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1]


/-! ## The contract of a function that calls through selectors -/

/-- `A` where the functions `N` are at public and, those of distinct names,
distinct addresses: `Abi.withDistinctFns A N` for `N` not empty, written out
so that its fields do not wait on `N`. -/
def withDist (A : Abi isa) (N : List String) : Abi isa :=
  { A with
    wf ws n s := A.wf ws n s ∧ N.Pairwise fun f g => f ≠ g → isa.fnAddr s f ≠ isa.fnAddr s g
    pub s₁ s₂ := A.pub s₁ s₂ ∧ ∀ f ∈ N, isa.fnAddr s₁ f = isa.fnAddr s₂ f }

open Scrub in
theorem scrubAbi_dist (N : List String) : ScrubAbi (withDist abi N) :=
  ⟨rfl, rfl, fun _ => rfl, fun ws n s h => ScrubAbi.plain.wf ws n s h.1, fun _ _ h => ScrubAbi.plain.pub _ _ h.1,
    fun _ => rfl, fun _ => rfl, ScrubAbi.plain.rdSub, abi_args_len, fun _ => rfl, abi_argRo, fun _ _ => rfl,
    fun ws n s h => ScrubAbi.plain.wfAbi ws n s h.1⟩

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem dist_pre {N : List String} {s : State} (h : (sig.contract (withDist abi N) pre post wa stack leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre s ∧ SymsDistinct N s.syms := by
  simp only [Sig.contract, withDist] at h ⊢
  revert h
  split
  · exact False.elim
  · rintro ⟨⟨hw, hd⟩, h⟩
    exact ⟨⟨hw, h⟩, symsDistinct_of_pairwise hd⟩

theorem dist_pub {N : List String} {y : String} {ys : List String} (hN : ∀ f ∈ y :: ys, f ∈ N) {s₁ s₂ : State}
    (h : (sig.contract (withDist abi N) pre post wa stack leak).pub s₁ s₂) :
    (sig.contract (abi.withFns (y :: ys)) pre post wa stack leak).pub s₁ s₂ := by
  simp only [Sig.contract, withDist, Abi.withFns] at h ⊢
  revert h
  split
  · exact False.elim
  · cases leak with
    | none => exact fun ⟨⟨a, a'⟩, b⟩ => ⟨⟨a, fun g hg => a' g (hN g hg)⟩, b⟩
    | some f => exact fun ⟨⟨⟨a, a'⟩, a''⟩, b⟩ => ⟨⟨⟨a, fun g hg => a' g (hN g hg)⟩, a''⟩, b⟩

end

theorem execEq_forwardAt {c c' : Prog isa} (h : ExecEq c c') (bytes j : Nat) (fns : List String) (name : String) :
    ExecEq (Impl.ForwardCall.X86_64.forwardAt bytes j fns name c)
      (Impl.ForwardCall.X86_64.forwardAt bytes j fns name c') :=
  ExecEq.frame _ _ (ExecEq.seq (ExecEq.refl _) (ExecEq.call _ _ h))

open VG.Impl.Scrub.X86_64 in
theorem execEq_scrubAll {c c' : Prog isa} (h : ExecEq c c') (v : VecLevel) (rb n : Nat) :
    ExecEq (scrubAll v rb n c) (scrubAll v rb n c') :=
  ExecEq.seq h (ExecEq.refl _)

open VG.Impl.ForwardCall.X86_64 in
/-- `Verified.forwardSP`, for a body verified (with the slots) on the states
where `Dist` holds of the functions' addresses, as it does of the states of
`K'` (`Verified.forwardRSel`). -/
theorem Verified.forwardSPSel {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack bytes : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {name x : String} {xs : List String} {body : Prog isa}
    {Dist : (String → BitVec 64) → Prop} {K' : Contract isa}
    (h : SlotVerified body ((sig.contract abi pre post wa stack leak).restrict fun s => Dist s.syms)
      (nStack sig) (x :: xs))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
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
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hleak : LeakLocalP pre leak)
    (hK'pre : ∀ s, K'.pre s → (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s ∧ Dist s.syms)
    (hK'post : ∀ s s', (sig.contract abi pre post wa (stack + bytes + 8) leak).post s s' → K'.post s s')
    (hK'pub : ∀ s₁ s₂, K'.pub s₁ s₂ →
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).pub s₁ s₂)
    (hsat : ∃ s, K'.pre s) :
    Verified target (Impl.ForwardCall.X86_64.forwardS bytes (nStack sig) (x :: xs) name body) K' := by
  obtain ⟨hcor, hct⟩ := h
  have hsafe := SpSafe.of_all hsp
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hb0 : 0 < bytes := by simp only [List.length_cons] at hb; omega_using [hb]
  have hE : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s → Dist s.syms →
      (((sig.contract abi pre post wa stack leak).restrict fun s => Dist s.syms).withSlots (nStack sig)
        (x :: xs)).pre (slotEntry sig bytes (x :: xs) s) := fun s hs hD => by
    obtain ⟨a, b, c⟩ := slotEntry_pre hk hb hb1 hpre hs
    obtain ⟨-, -, -, sy, -⟩ := calleeS_facts (fns := x :: xs) hk hb hb1 hs
    exact ⟨a, ⟨b, by show Dist (calleeS sig bytes (x :: xs) s).syms; rw [sy]; exact hD⟩, c⟩
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s → Dist s.syms → ∃ t s₃,
      Exec isa body (slotEntry sig bytes (x :: xs) s) t s₃ ∧
      ((sig.contract abi pre post wa stack leak).withSlots (nStack sig) (x :: xs)).post
        (slotEntry sig bytes (x :: xs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardS bytes (nStack sig) (x :: xs) name body) s
        (fwdTraceS bytes (nStack sig) (x :: xs) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs hD
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (hE s hs hD)
    obtain ⟨hex, ha', hm', hr⟩ := forwardS_run hk ⟨hb, hb0, hb1, hb2⟩ hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs' => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁' h₂' hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨hs, hD⟩ := hK'pre s hs'
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs hD
    refine ⟨_, _, hex, ha, hK'post _ _ ?_⟩
    rw [post_args hk]
    change (sig.contract abi pre post wa stack leak).post (dropSlot (slotEntry sig bytes (x :: xs) s)) (dropSlot s₃) at hq
    rw [dropSlot_slotEntry] at hq
    rw [post_args hk] at hq
    obtain ⟨-, -, -, -, -, -, hargs, -, -⟩ := calleeS_facts (fns := x :: xs) hk hb hb1 hs
    have hargs' : allArgs sig (slotEntryK sig bytes (x :: xs) s) = allArgs sig s := hargs
    rw [hargs'] at hq
    rw [hrax]
    have hag := calleeS_agreeL (fns := x :: xs) hk hb hb1 hs
    have h₄ := hpost _ _ s.mem _ _ (allArgs_length sig s hk) ((pre_args hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => hag b (List.mem_append_left _ hb') a ha')
      (fun r hr a ha' => hag (r, false) (List.mem_append_right _ (List.mem_map.mpr
        ⟨r, (calleeS_lists (fns := x :: xs) hk hb hb1 hs) ▸ hr, rfl⟩)) a ha') hq
    have hF : ∀ a ∈ bufRegions sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_out hk hs a ha (by omega_using []) (by omega_using [])
    refine hpostOut _ _ _ _ _ (allArgs_length sig s hk) ((pre_args hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · obtain ⟨h₁, d₁⟩ := hK'pre s₁ h₁'
    obtain ⟨h₂, d₂⟩ := hK'pre s₂ h₂'
    obtain ⟨hp, hfn⟩ := pub_withFns.mp (hK'pub _ _ hp)
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁ d₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂ d₂
    obtain ⟨-, -, -, sy₁, -⟩ := calleeS_facts (fns := x :: xs) hk hb hb1 h₁
    obtain ⟨-, -, -, sy₂, -⟩ := calleeS_facts (fns := x :: xs) hk hb hb1 h₂
    have hpS : ((sig.contract abi pre post wa stack leak).withSlots (nStack sig) (x :: xs)).pub
        (slotEntry sig bytes (x :: xs) s₁) (slotEntry sig bytes (x :: xs) s₂) := by
      refine ⟨?_, fun n hn => ?_⟩
      · rw [dropSlot_slotEntry, dropSlot_slotEntry]
        exact slotEntryK_pub hk hb hb1 h₁ h₂ hp hleak
      · show (calleeS sig bytes (x :: xs) s₁).syms n = (calleeS sig bytes (x :: xs) s₂).syms n
        rw [sy₁, sy₂]; exact hfn n hn
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_args hk).mp hp).1.1.1,
      hct _ _ _ _ _ _ (hE s₁ h₁ d₁) (hE s₂ h₂ d₂) hpS f₁ f₂]

open Scrub VG.Impl.Scrub.X86_64 in
/-- `verifiedScrubbedAllFns` under `withDist abi N`, for code without
indirect calls. -/
theorem verifiedScrubbedDist {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {N : List String} {c : Prog isa}
    (v : VecLevel)
    (h : Verified target c (sig.contract (withDist abi N) pre post wa st leak))
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ st)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : UpperLock.inames c = [])
    (hl : litSide st (sig.retBits 64) = true) :
    VerifiedScrubbed target (scrubAll v (sig.retBits 64) st c) (sig.contract (withDist abi N) pre post wa st leak)
      (sig.retBits 64) := by
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst', hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA st, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ _).symm.trans hlv) i hi
  let ks := wipeKs (chunksA st)
  have hres : ResOk c (sig.contract (withDist abi N) pre post wa st leak) st ks (chunksA st) := by
    show ResOk _ _ _ (wipeKs (chunksA st)) (chunksA st)
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2)
      hl'.1.1.2
  have ht : TailOk (sig.retBits 64) xregs (psOf ks) (gsAll ks) ks :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks →
      ∀ i ∈ instrs c, Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have key := Verified.scrubM (f := .avx) (scrubAbi_dist N) h (SpSafe.of_all hsp) hd
    hcs hst' hcv' hlv' (fun _ => hmx) hrb (postOut_of_local_pre (scrubAbi_dist N) hpostOut)
    hres ht (.inl mem_xregs) (fun _ => mem_xregs) (fun _ _ e => absurd e (by decide)) hgk
  exact ⟨key.1, key.2 fun _ _ _ n hn => (by rw [hin] at hn; cases hn), fun ty _ h => by cases ty <;> cases h⟩

open Scrub VG.Impl.Scrub.X86_64 in
/-- `verifiedScrubbedSlottedR` for a function whose calls are made through
selectors of the slots (`SelSlotted`): its contract is under `withDist abi N`,
the candidates `N` of the selectors at distinct addresses, among them the
functions `x :: xs` it stores in the slots. -/
theorem verifiedScrubbedSelSlottedR {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack bytes j : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {name x : String} {xs N : List String} {c c' c'' : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : SelSlotted (slotOffs j (x :: xs)) N 0 c c' c'') (hN : ∀ f ∈ x :: xs, f ∈ N)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb (stack + bytes + 8) (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c'))
      (sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak) rb := by
  subst hrb
  refine ExecEq.verifiedScrubbed (execEq_scrubAll (execEq_forwardAt hc.execEq bytes j _ name) v _ _).symm ?_
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c''.all (fun i => !isa.writesSp i) = true := hc.all (fun i hi => by
    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> rfl) hsp
  have hd'' : c''.x86_64Depth ≤ stack := Nat.le_trans hc.depth hd
  have hslot : SlotVerified c'' ((sig.contract abi pre post wa stack leak).restrict fun s => SymsDistinct N s.syms)
      j (x :: xs) :=
    SlotVerified.of_selSlotted hc (SpSafe.of_all hsp) hn hd (by omega) (fun s hs => h.1 s hs.1)
      (fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ => h.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁.1 p₂.1)
      (fun s₁ s₂ _ _ hp => Scrub.contract_pub_rsp (sig := sig) (pre := pre) (post := post) (wa := wa) (stack := stack)
        Scrub.ScrubAbi.plain hp)
      (fun s hs => by have : SymsDistinct N (dropSlot s).syms := hs.2.1.2; rwa [dropSlot_syms] at this)
  have hi' : c''.allInstrs (fun i => decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) = true :=
    hc.allInstrs (fun i hi => by
      rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
        simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]) hi
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (forwardAt_side (bytes := bytes) (j := j)
    (fns := x :: xs) (name := name) hi')
  have hv := Verified.forwardRSel (name := name) (K' := sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak)
    hslot hk hln hb hst hsp' hd'' hpre hpost hpostOut hleak (fun s hs => dist_pre hs) (fun _ _ h => h)
    (fun _ _ h => dist_pub hN h) hsat
  have hin : UpperLock.inames (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c'') = [] := by
    simpa [Impl.ForwardCall.X86_64.forwardAt, UpperLock.inames] using hc.inames hn
  have hdep : (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c'').x86_64Depth ≤ stack + bytes + 8 := by
    simp only [Impl.ForwardCall.X86_64.forwardAt, Code.x86_64Depth, Instr.frameBytes]
    omega
  exact verifiedScrubbedDist v hv hpostOut (forwardAt_spSafe hsp') hdep hlv (mxSame_of_noLoad hmx) hin hl

open Scrub VG.Impl.Scrub.X86_64 VG.Impl.ForwardCall.X86_64 in
/-- `verifiedScrubbedSlotted` for a function whose calls are made through
selectors of the slots (`SelSlotted`), as `verifiedScrubbedSelSlottedR` is
`verifiedScrubbedSlottedR`'s. -/
theorem verifiedScrubbedSelSlotted {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack bytes : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {name x : String} {xs N : List String} {c c' c'' : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : SelSlotted (slotOffs (nStack sig) (x :: xs)) N 0 c c' c'') (hN : ∀ f ∈ x :: xs, f ∈ N)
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
    (hsat : ∃ s, (sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb (stack + bytes + 8) (forwardS bytes (nStack sig) (x :: xs) name c'))
      (sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak) rb := by
  subst hrb
  refine ExecEq.verifiedScrubbed (execEq_scrubAll (ExecEq.frame _ _ (ExecEq.seq (ExecEq.refl _)
    (ExecEq.call name name hc.execEq))) v _ _).symm ?_
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c''.all (fun i => !isa.writesSp i) = true := hc.all (fun i hi => by
    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> rfl) hsp
  have hd'' : c''.x86_64Depth ≤ stack := Nat.le_trans hc.depth hd
  have hslot : SlotVerified c'' ((sig.contract abi pre post wa stack leak).restrict fun s => SymsDistinct N s.syms)
      (nStack sig) (x :: xs) :=
    SlotVerified.of_selSlotted hc (SpSafe.of_all hsp) hn hd (by omega) (fun s hs => h.1 s hs.1)
      (fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ => h.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁.1 p₂.1)
      (fun s₁ s₂ _ _ hp => Scrub.contract_pub_rsp (sig := sig) (pre := pre) (post := post) (wa := wa) (stack := stack)
        Scrub.ScrubAbi.plain hp)
      (fun s hs => by have : SymsDistinct N (dropSlot s).syms := hs.2.1.2; rwa [dropSlot_syms] at this)
  have hi' : c''.allInstrs (fun i => decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) = true :=
    hc.allInstrs (fun i hi => by
      rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
        simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]) hi
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (forwardS_side (bytes := bytes) (m := nStack sig)
    (fns := x :: xs) (name := name) hi')
  have hv := Verified.forwardSPSel (name := name) (K' := sig.contract (withDist abi N) pre post wa (stack + bytes + 8) leak)
    hslot hk hb hst hsp' hd'' hpre hpost (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) hleak
    (fun s hs => dist_pre hs) (fun _ _ h => h) (fun _ _ h => dist_pub hN h) hsat
  have hin : UpperLock.inames (forwardS bytes (nStack sig) (x :: xs) name c'') = [] := by
    simpa [forwardS, UpperLock.inames] using hc.inames hn
  have hdep : (forwardS bytes (nStack sig) (x :: xs) name c'').x86_64Depth ≤ stack + bytes + 8 := by
    simp only [forwardS, Code.x86_64Depth, Instr.frameBytes]
    omega
  exact verifiedScrubbedDist v hv hpostOut (forwardS_spSafe hsp') hdep hlv (mxSame_of_noLoad hmx) hin hl

end VG.X86_64
