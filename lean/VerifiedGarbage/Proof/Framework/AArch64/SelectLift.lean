module

public import VerifiedGarbage.Proof.Framework.AArch64.Select
public import VerifiedGarbage.Proof.Framework.AArch64.Unknowns
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# Code verified with direct calls, made to call through selectors (AArch64)

`Code.viaSelAt L c` is `c` with each call of a function `L` names made a
call of that function's selector, which loads the address from the low half
of a vector register (`Impl/Select/AArch64.lean`). Where those registers
hold the functions' addresses (`SelDL`), and `c` writes none of them, a run
of the code made so is a run of `c` (`Exec.ofSel`) from the same state but
for its unknowns, to the same state: at each call through a selector, the
selector's tail jump takes three unknowns that the call of the function
does not (`Exec.selCall_iff`), and the run of `c` is from the unknowns
without them (`Exec.respliceU`).
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Select.AArch64

/-- Each selector `L` gives finds, in the low half of its register, the
address of the function `L` pairs it with. -/
def SelDL (L : List (String × Sel)) (s : State) : Prop :=
  ∀ p ∈ L, (s.v p.2.v).extractLsb' 0 64 = s.syms p.1

/-- Each function `L` names is one of its selector's, at an address apart
from those of the functions before it. -/
def SelOk (L : List (String × Sel)) (s : State) : Prop :=
  ∀ p ∈ L, ∃ pre post b₀, p.2.cands = pre ++ (p.1, b₀) :: post ∧ ∀ q ∈ pre, q.1 ≠ p.1 ∧ s.syms q.1 ≠ s.syms p.1

/-- Instruction `i` writes none of the registers of `L`'s selectors. -/
def NoSelW (L : List (String × Sel)) (i : Instr) : Prop := ∀ p ∈ L, vclobbers i p.2.v = false

theorem withBody_eq {m : String} {b b₀ : Prog isa} {post : List (String × Prog isa)} :
    ∀ {pre : List (String × Prog isa)}, (∀ q ∈ pre, q.1 ≠ m) →
      withBody m b (pre ++ (m, b₀) :: post) = pre ++ (m, b) :: post
  | [], _ => by simp [withBody]
  | q :: pre, h => by
    obtain ⟨n, c⟩ := q
    have hn : n ≠ m := h _ (List.mem_cons_self ..)
    simp only [List.cons_append, withBody, hn, ↓reduceIte, List.cons.injEq, true_and]
    exact withBody_eq fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lookup_mem' {L : List (String × Sel)} {m : String} {v : Sel} (h : L.lookup m = some v) :
    (m, v) ∈ L := by
  induction L with
  | nil => cases h
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hm
      cases h
      simp only [beq_iff_eq] at hm
      subst hm
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem SelDL.exec {L : List (String × Sel)} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (hv : ∀ i ∈ instrs c, NoSelW L i) (h : SelDL L s) : SelDL L s' := fun p hp => by
  rw [Exec.vec (fun i hi => hv i hi p hp) e, Exec.syms e]; exact h p hp

theorem SelOk.exec {L : List (String × Sel)} {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') (h : SelOk L s) : SelOk L s' := by
  unfold SelOk at h ⊢; rw [Exec.syms e]; exact h

theorem SelDL.withU {L : List (String × Sel)} {s : State} (u : Nat → BitVec 64) (h : SelDL L s) :
    SelDL L (s.withU u) := h

theorem SelOk.withU {L : List (String × Sel)} {s : State} (u : Nat → BitVec 64) (h : SelOk L s) :
    SelOk L (s.withU u) := h

theorem SelDL.call {L : List (String × Sel)} {s s' : State} (hc : isa.call s = some s') (h : SelDL L s) :
    SelDL L s' := fun p hp => by
  rw [call_vec hc]
  obtain rfl : s' = s.callEntry := Option.some.inj (hc.symm.trans (call_callEntry s))
  exact h p hp

theorem SelOk.call {L : List (String × Sel)} {s s' : State} (hc : isa.call s = some s') (h : SelOk L s) :
    SelOk L s' := by
  obtain rfl : s' = s.callEntry := Option.some.inj (hc.symm.trans (call_callEntry s))
  exact h

theorem SelDL.push {L : List (String × Sel)} {i : Instr} {s s' : State} (hc : isa.push i s = some s')
    (h : SelDL L s) : SelDL L s' := fun p hp => by
  rw [push_vec hc, push_syms hc]; exact h p hp

theorem SelOk.push {L : List (String × Sel)} {i : Instr} {s s' : State} (hc : isa.push i s = some s')
    (h : SelOk L s) : SelOk L s' := by
  unfold SelOk at h ⊢; rw [push_syms hc]; exact h

/-- The run of a call from other unknowns, entering the callee in the state
it does with other unknowns. -/
theorem call_withU_entry {s s₁ : State} (hc : isa.call s = some s₁) (w : Nat → BitVec 64) :
    isa.call (s.withU (spliceU 4 s.unknowns w)) = some (s₁.withU w) := by
  have h := call_withU (s := s) (u := spliceU 4 s.unknowns w) fun n hn => by simp [spliceU, hn]
  rw [show isa.call _ = call _ from rfl] at hc ⊢
  rw [h, hc, Option.map_some, shiftU_spliceU]

theorem ret_withU_left {s₁ s₂ s' : State} (hr : isa.ret s₁ s₂ = some s') (w : Nat → BitVec 64) :
    isa.ret (s₁.withU w) s₂ = some s' := by
  have := ret_withU s₁ s₂ w s₂.unknowns
  rw [State.withU_self] at this
  rw [show isa.ret _ _ = ret _ _ from rfl] at hr ⊢
  rw [this, hr, Option.map_some]
  unfold ret at hr
  split at hr <;> cases hr
  rfl

/-- **A run of `c` made to call through selectors is a run of `c`**, from
the same state but for its unknowns, to the same state. -/
theorem Exec.ofSel {L : List (String × Sel)} : ∀ (c : Prog isa), (∀ i ∈ instrs c, NoSelW L i) →
    ∀ {r r' : State} {t' : List Leak}, Exec isa (Code.viaSelAt L c) r t' r' → SelDL L r → SelOk L r →
      ∃ w t, Exec isa c (r.withU w) t r'
  | .block is, _, r, _, _, e, _, _ => ⟨r.unknowns, _, by rw [State.withU_self]; exact e⟩
  | .seq a b, hv, r, _, _, e, hd, ho => by
    cases e with
    | seq e₁ e₂ =>
      have hva : ∀ i ∈ instrs a, NoSelW L i := fun i hi => hv i (List.mem_append_left _ hi)
      have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (List.mem_append_right _ hi)
      obtain ⟨w₁, _, o₁⟩ := Exec.ofSel a hva e₁ hd ho
      obtain ⟨w₂, _, o₂⟩ := Exec.ofSel b hvb e₂ (SelDL.exec o₁ hva (hd.withU w₁)) (SelOk.exec o₁ (ho.withU w₁))
      obtain ⟨w, o₁'⟩ := Exec.respliceU o₁ w₂
      exact ⟨w, _, .seq o₁' o₂⟩
  | .ite cd a b, hv, r, _, _, e, hd, ho => by
    cases e with
    | iteT h e =>
      obtain ⟨w, _, o⟩ := Exec.ofSel a (fun i hi => hv i (List.mem_append_left _ hi)) e hd ho
      exact ⟨w, _, .iteT (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o⟩
    | iteF h e =>
      obtain ⟨w, _, o⟩ := Exec.ofSel b (fun i hi => hv i (List.mem_append_right _ hi)) e hd ho
      exact ⟨w, _, .iteF (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o⟩
  | .loop b cd, hv, r, r', t', e, hd, ho => by
    change Exec isa (.loop (Code.viaSelAt L b) cd) r t' r' at e
    have ihb := fun {r r' : State} {t' : List Leak} (e : Exec isa (Code.viaSelAt L b) r t' r')
      (hd : SelDL L r) (ho : SelOk L r) => Exec.ofSel b hv e hd ho
    generalize hK : (Code.loop (Code.viaSelAt L b) cd : Prog isa) = K at e
    induction e with
    | loopExit f h =>
      cases hK
      obtain ⟨w, _, o⟩ := ihb f hd ho
      exact ⟨w, _, .loopExit o h⟩
    | loopNext f h _ _ ihr =>
      cases hK
      obtain ⟨w₁, _, o⟩ := ihb f hd ho
      obtain ⟨w₂, _, o₂⟩ := ihr (SelDL.exec o hv (hd.withU w₁)) (SelOk.exec o (ho.withU w₁)) rfl
      obtain ⟨w, o'⟩ := Exec.respliceU o w₂
      exact ⟨w, _, .loopNext o' (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o₂⟩
    | _ => cases hK
  | .call m b, hv, r, r', t', e, hd, ho => by
    cases hl : L.lookup m with
    | some sl =>
      have e' : Exec isa (selCall sl.name (.lane sl.v) m (withBody m b sl.cands)) r t' r' := by
        simp only [Code.viaSelAt, hl] at e; exact e
      have hm := lookup_mem' hl
      obtain ⟨pre, post, b₀, hc, hp⟩ := ho _ hm
      rw [hc, withBody_eq fun q hq => (hp q hq).1] at e'
      have hld := execBlock_load_lane (n := m) (s := r.callEntry) (by
        rw [State.callEntry_v]; exact hd _ hm)
      obtain ⟨tb, o, -⟩ := (Exec.selCall_iff hld fun q hq => (hp q hq).2).mp e'
      exact ⟨_, _, o⟩
    | none =>
      have e' : Exec isa (.call m (Code.viaSelAt L b)) r t' r' := by
        simp only [Code.viaSelAt, hl] at e; exact e
      cases e' with
      | call hc fb hr =>
        obtain ⟨w, _, o⟩ := Exec.ofSel b hv fb (SelDL.call hc hd) (SelOk.call hc ho)
        exact ⟨_, _, .call (call_withU_entry hc w) o (ret_withU_left hr w)⟩
  | .frame i b j, hv, r, r', t', e, hd, ho => by
    cases e with
    | @frame _ _ _ _ s₁ s₂ _ _ hp fb hq =>
      obtain ⟨w, _, o⟩ := Exec.ofSel b (fun i hi => hv i (by simp [instrs, hi])) fb (SelDL.push hp hd)
        (SelOk.push hp ho)
      have p' := push_withU i r w
      rw [show isa.push _ _ = push _ _ from rfl] at hp
      rw [hp, Option.map_some] at p'
      have q' := pop_withU (j := j) (s₁ := s₁) (s₂ := s₂) (u₁ := w) (u₂ := s₂.unknowns) fun _ _ => rfl
      rw [show isa.pop _ _ _ = pop _ _ _ from rfl] at hq
      rw [State.withU_self, hq, Option.map_some, ← pop_unknownsU hq, State.withU_self] at q'
      have := Exec.frame (M := isa) (s₁ := s₁.withU w) (s₂ := s₂) p' o q'
      exact ⟨w, _, by simpa only [show isa.addrs = addrs from rfl, addrs_withU] using this⟩
  | .icall .., _, r, _, _, e, _, _ => ⟨r.unknowns, _, by rw [State.withU_self]; exact e⟩

/-! ## Where a run's leaks end -/

/-- Whether code makes no indirect call. -/
def Code.icallFree : Prog isa → Bool
  | .block _ => true
  | .seq a b => icallFree a && icallFree b
  | .ite _ a b => icallFree a && icallFree b
  | .loop b _ => icallFree b
  | .call _ b => icallFree b
  | .frame _ b _ => icallFree b
  | .icall .. => false

/-- How many addresses an instruction leaks does not depend on the state. -/
theorem addrs_length (i : Instr) (s₁ s₂ : State) : (addrs i s₁).length = (addrs i s₂).length := by
  cases i <;> rfl

theorem execBlock_length {is : List Instr} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (h₁ : execBlock isa is s₁ = some (s₁', t₁)) (h₂ : execBlock isa is s₂ = some (s₂', t₂)) :
    t₁.length = t₂.length := by
  induction is generalizing s₁ s₂ s₁' s₂' t₁ t₂ with
  | nil =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    rw [← h₁.2, ← h₂.2]
  | cons i is ih =>
    simp only [execBlock] at h₁ h₂
    split at h₁ <;> rename_i heq₁
    · cases h₁
    split at h₂ <;> rename_i heq₂
    · cases h₂
    obtain ⟨⟨a₁, r₁⟩, ha₁, e₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨⟨a₂, r₂⟩, ha₂, e₂⟩ := Option.map_eq_some_iff.mp h₂
    simp only [Prod.mk.injEq] at e₁ e₂
    rw [← e₁.2, ← e₂.2, List.length_append, List.length_append, List.length_map, List.length_map,
      addrs_length i _ s₂, ih ha₁ ha₂]

/-- **What a run of code without indirect calls leaks tells where it ends**:
of two runs, whose leaks followed by others are the same, the two leak the
same. -/
theorem Exec.prefixA {c : Prog isa} (hc : Code.icallFree c = true) {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') {u₁ u₂ : List Leak} (h : t₁ ++ u₁ = t₂ ++ u₂) :
    t₁ = t₂ := by
  induction e₁ generalizing s₂ s₂' t₂ u₁ u₂ with
  | block h₁ =>
    cases e₂ with
    | block h₂ => exact (List.append_inj h (execBlock_length h₁ h₂)).1
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | seq f₁ f₂ =>
      rw [List.append_assoc, List.append_assoc] at h
      have ha := ih₁ hc.1 f₁ h
      rw [ha] at h
      rw [ha, ih₂ hc.2 f₂ (List.append_cancel_left h)]
  | iteT _ _ ih =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.1 f h]
    | iteF _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
  | iteF _ _ ih =>
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    cases e₂ with
    | iteT _ _ => simp only [List.cons_append, List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF _ f => simp only [List.cons_append, List.cons.injEq, true_and] at h; rw [ih hc.2 f h]
  | loopExit _ _ ih =>
    simp only [Code.icallFree] at hc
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
    simp only [Code.icallFree] at hc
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
    simp only [Code.icallFree] at hc
    cases e₂ with
    | call _ f _ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      exact ih hc f h
  | frame _ _ _ ih =>
    simp only [Code.icallFree] at hc
    cases e₂ with
    | frame _ f _ =>
      simp only [List.append_assoc] at h
      have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
      have hT := ih hc f hA.2
      rw [hT] at hA
      have hB := List.append_inj (List.append_cancel_left hA.2)
        (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [hA.1, hT, hB.1]
  | icall => simp only [Code.icallFree, Bool.false_eq_true] at hc
  | icallNext => simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## Runs of code made to call through selectors, from runs of the code

Where code runs, with the same leaks, from a state with any unknowns (as
constant-time code verified against a contract that says nothing of them
does: `Uni`), the code made to call through selectors runs from that state
(`Exec.toSel`). Each part of the code then runs with the same leaks from
any unknowns too, as what a run leaks tells where each of its parts ends
(`Exec.prefixA`); a loop runs its body as many times from any, so the
induction on the leaks of a loop ends. -/

/-- `c` runs from `r` with any unknowns, leaking `τ`. -/
def Uni (c : Prog isa) (r : State) (τ : List Leak) : Prop := ∀ w, ∃ s', Exec isa c (r.withU w) τ s'

theorem ret_withU_left_iff (s₁ s₂ : State) (w : Nat → BitVec 64) :
    isa.ret (s₁.withU w) s₂ = isa.ret s₁ s₂ := rfl

theorem pop_withU_left {j : Instr} {s₁ s₂ s' : State} {w : Nat → BitVec 64}
    (h : isa.pop j (s₁.withU w) s₂ = some s') : isa.pop j s₁ s₂ = some s' := by
  have q := pop_withU (j := j) (s₁ := s₁) (s₂ := s₂) (u₁ := w) (u₂ := s₂.unknowns) fun _ _ => rfl
  rw [State.withU_self] at q
  rw [show isa.pop _ _ _ = pop _ _ _ from rfl] at h ⊢
  rw [h] at q
  cases hp : pop j s₁ s₂ with
  | none => rw [hp] at q; cases q
  | some x =>
    rw [hp, Option.map_some, Option.some.injEq] at q
    rw [q, ← pop_unknownsU hp, State.withU_self]

theorem push_withU' {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (w : Nat → BitVec 64) :
    isa.push i (s.withU w) = some (s₁.withU w) := by
  have := push_withU i s w
  rw [show isa.push _ _ = push _ _ from rfl] at h ⊢
  rw [this, h, Option.map_some]

/-- The parts of a frame's run. -/
theorem Exec.frame_invA {i j : Instr} {b : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa (.frame i b j) s t s') : ∃ s₁ s₂ tb, isa.push i s = some s₁ ∧ Exec isa b s₁ tb s₂ ∧
      isa.pop j s₁ s₂ = some s' ∧ t = (isa.addrs i s).map .addr ++ tb ++ (isa.addrs j s₂).map .addr := by
  cases h with
  | frame hp hb hq => exact ⟨_, _, _, hp, hb, hq, rfl⟩

theorem Uni.seq {a b : Prog isa} {r : State} {τ : List Leak} (hu : Uni (.seq a b) r τ)
    (ha : Code.icallFree a = true) :
    ∃ τ₁ τ₂, τ = τ₁ ++ τ₂ ∧ Uni a r τ₁ ∧ ∀ w s₂, Exec isa a (r.withU w) τ₁ s₂ → ∃ s', Exec isa b s₂ τ₂ s' := by
  obtain ⟨_, e₀⟩ := hu r.unknowns
  obtain ⟨t₁, t₂, _, f₁, _, rfl⟩ := Exec.seq_invA e₀
  refine ⟨t₁, t₂, rfl, fun w => ?_, fun w s₂ f => ?_⟩
  · obtain ⟨_, e⟩ := hu w
    obtain ⟨t₁', t₂', _, g₁, _, h⟩ := Exec.seq_invA e
    exact ⟨_, (Exec.prefixA ha g₁ f₁ h.symm) ▸ g₁⟩
  · obtain ⟨_, e⟩ := hu w
    obtain ⟨t₁', t₂', _, g₁, g₂, h⟩ := Exec.seq_invA e
    obtain ⟨rfl, rfl⟩ := Exec.det g₁ f
    exact ⟨_, (List.append_cancel_left h.symm) ▸ g₂⟩

theorem Uni.after {a b : Prog isa} {r r₂ : State} {τ₁ τ₂ : List Leak} {w₁ : Nat → BitVec 64}
    (o : Exec isa a (r.withU w₁) τ₁ r₂)
    (h : ∀ w s₂, Exec isa a (r.withU w) τ₁ s₂ → ∃ s', Exec isa b s₂ τ₂ s') : Uni b r₂ τ₂ := fun w => by
  obtain ⟨w', o'⟩ := Exec.respliceU o w
  exact h _ _ o'

/-- **Code made to call through selectors runs where the code runs from any
unknowns**, to the end of a run of the code with some. -/
theorem Exec.toSel {L : List (String × Sel)} : ∀ (c : Prog isa), Code.icallFree c = true →
    (∀ i ∈ instrs c, NoSelW L i) → ∀ {r : State} {τ : List Leak}, Uni c r τ → SelDL L r → SelOk L r →
      ∃ t' r', Exec isa (Code.viaSelAt L c) r t' r' ∧ ∃ w, Exec isa c (r.withU w) τ r'
  | .block is, _, _, r, τ, hu, _, _ => by
    obtain ⟨s', e⟩ := hu r.unknowns
    rw [State.withU_self] at e
    exact ⟨_, _, e, r.unknowns, by rw [State.withU_self]; exact e⟩
  | .seq a b, hc, hv, r, τ, hu, hd, ho => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have hva : ∀ i ∈ instrs a, NoSelW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (List.mem_append_right _ hi)
    obtain ⟨τ₁, τ₂, rfl, ua, hb⟩ := Uni.seq hu hc.1
    obtain ⟨_, r₂, ea, w₁, oa⟩ := Exec.toSel a hc.1 hva ua hd ho
    obtain ⟨_, _, eb, w₂, ob⟩ := Exec.toSel b hc.2 hvb (Uni.after oa hb)
      (SelDL.exec oa hva (hd.withU w₁)) (SelOk.exec oa (ho.withU w₁))
    obtain ⟨w, oa'⟩ := Exec.respliceU oa w₂
    exact ⟨_, _, .seq ea eb, w, .seq oa' ob⟩
  | .ite cd a b, hc, hv, r, τ, hu, hd, ho => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have ev : ∀ w, isa.eval cd (r.withU w) = isa.eval cd r := fun w => eval_withU cd r w
    obtain ⟨_, e₀⟩ := hu r.unknowns
    rw [State.withU_self] at e₀
    cases e₀ with
    | @iteT _ _ _ _ _ t hc₀ _ =>
      have ua : Uni a r t := fun w => by
        obtain ⟨_, e⟩ := hu w
        cases e with
        | iteT _ g => exact ⟨_, g⟩
      obtain ⟨_, _, ea, w, oa⟩ := Exec.toSel a hc.1 (fun i hi => hv i (List.mem_append_left _ hi)) ua hd ho
      exact ⟨_, _, .iteT hc₀ ea, w, .iteT (by rw [ev]; exact hc₀) oa⟩
    | @iteF _ _ _ _ _ t hc₀ _ =>
      have ub : Uni b r t := fun w => by
        obtain ⟨_, e⟩ := hu w
        cases e with
        | iteF _ g => exact ⟨_, g⟩
      obtain ⟨_, _, eb, w, ob⟩ := Exec.toSel b hc.2 (fun i hi => hv i (List.mem_append_right _ hi)) ub hd ho
      exact ⟨_, _, .iteF hc₀ eb, w, .iteF (by rw [ev]; exact hc₀) ob⟩
  | .loop b cd, hc, hv, r, τ, hu, hd, ho => by
    simp only [Code.icallFree] at hc
    have ev : ∀ (x : State) w, isa.eval cd (x.withU w) = isa.eval cd x := fun x w => eval_withU cd x w
    -- The body runs with the same leaks from any unknowns.
    have ub : ∀ {r : State} {τ : List Leak}, Uni (.loop b cd) r τ → ∃ tb, Uni b r tb ∧
        ∀ w s₂, Exec isa b (r.withU w) tb s₂ → ∀ s' t, Exec isa (.loop b cd) (r.withU w) t s' → t = τ →
          (isa.eval cd s₂ = some false ∧ τ = tb ++ [.branch false] ∧ s' = s₂) ∨
          (isa.eval cd s₂ = some true ∧ ∃ τ', τ = tb ++ .branch true :: τ' ∧
            Exec isa (.loop b cd) s₂ τ' s') := by
      intro r τ hu
      obtain ⟨_, e₀⟩ := hu r.unknowns
      have body0 : ∃ tb s₁ u, Exec isa b (r.withU r.unknowns) tb s₁ ∧ τ = tb ++ u := by
        cases e₀ with
        | loopExit f _ => exact ⟨_, _, _, f, rfl⟩
        | loopNext f _ _ => exact ⟨_, _, _, f, rfl⟩
      obtain ⟨tb, s₁, u, f₀, hτ⟩ := body0
      refine ⟨tb, fun w => ?_, fun w s₂ f s' t e ht => ?_⟩
      · obtain ⟨_, e⟩ := hu w
        cases e with
        | loopExit g _ => rename_i t' _; exact ⟨_, (Exec.prefixA hc g f₀ (u₁ := [_]) (u₂ := u) hτ) ▸ g⟩
        | loopNext g _ _ => rename_i t' _ _ _; exact ⟨_, (Exec.prefixA hc g f₀ (u₂ := u) hτ) ▸ g⟩
      · subst ht
        cases e with
        | loopExit g hc' =>
          obtain ⟨rfl, rfl⟩ := Exec.det g f
          exact .inl ⟨hc', rfl, rfl⟩
        | loopNext g hc' rest =>
          obtain ⟨rfl, rfl⟩ := Exec.det g f
          exact .inr ⟨hc', _, rfl, rest⟩
    suffices H : ∀ n (r : State) (τ : List Leak), τ.length = n → Uni (.loop b cd) r τ → SelDL L r → SelOk L r →
        ∃ t' r', Exec isa (Code.viaSelAt L (.loop b cd)) r t' r' ∧ ∃ w, Exec isa (.loop b cd) (r.withU w) τ r' from
      H _ r τ rfl hu hd ho
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
    intro r τ hn hu hd ho
    subst hn
    obtain ⟨tb, ubr, hk⟩ := ub hu
    obtain ⟨_, r₂, eb, w₁, ob⟩ := Exec.toSel b hc hv ubr hd ho
    obtain ⟨_, e₁⟩ := hu w₁
    rcases hk w₁ r₂ ob _ _ e₁ rfl with ⟨hf, hτ, rfl⟩ | ⟨ht, τ', hτ, rest⟩
    · exact ⟨_, _, .loopExit eb hf, w₁, hτ ▸ e₁⟩
    · -- The rest of the loop runs with the same leaks from any unknowns.
      have ul : Uni (.loop b cd) r₂ τ' := fun w => by
        obtain ⟨w', ob'⟩ := Exec.respliceU ob w
        obtain ⟨_, e'⟩ := hu w'
        rcases hk w' _ ob' _ _ e' rfl with ⟨_, hτ', _⟩ | ⟨_, τ'', hτ', rest'⟩
        · rw [hτ] at hτ'
          simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at hτ'
          exact absurd hτ'.1 (by decide)
        · rw [hτ, List.append_cancel_left_eq, List.cons.injEq] at hτ'
          exact ⟨_, hτ'.2 ▸ rest'⟩
      have hlt : τ'.length < τ.length := by rw [hτ]; simp; omega
      obtain ⟨_, _, el, w₂, ol⟩ := ih _ hlt r₂ τ' rfl ul (SelDL.exec ob hv (hd.withU w₁)) (SelOk.exec ob (ho.withU w₁))
      obtain ⟨w, ob'⟩ := Exec.respliceU ob w₂
      exact ⟨_, _, .loopNext eb ht el, w, hτ ▸ .loopNext ob' (by rw [ev]; exact ht) ol⟩
  | .call m b, hc, hv, r, τ, hu, hd, ho => by
    simp only [Code.icallFree] at hc
    cases hl : L.lookup m with
    | some sl =>
      have hm := lookup_mem' hl
      obtain ⟨pre, post, b₀, hcs, hp⟩ := ho _ hm
      have hld := execBlock_load_lane (n := m) (s := r.callEntry) (by
        rw [State.callEntry_v]; exact hd _ hm)
      obtain ⟨r', o⟩ := hu r.dropSel.unknowns
      have e := (Exec.selCall_iff (name := sl.name) (post := post) hld fun q hq => (hp q hq).2).mpr ⟨τ, o, rfl⟩
      rw [← withBody_eq (b₀ := b₀) fun q hq => (hp q hq).1, ← hcs] at e
      exact ⟨_, r', by simp only [Code.viaSelAt, hl]; exact e, _, o⟩
    | none =>
      have hc₀ : isa.call r = some r.callEntry := call_callEntry r
      have ubd : Uni b r.callEntry τ := fun w => by
        obtain ⟨_, e⟩ := hu (spliceU 4 r.unknowns w)
        cases e with
        | call hc' g _ =>
          rw [call_withU_entry hc₀ w, Option.some.injEq] at hc'
          subst hc'
          exact ⟨_, by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using g⟩
      obtain ⟨_, r₂, eb, w_b, ob⟩ := Exec.toSel b hc hv ubd (SelDL.call hc₀ hd) (SelOk.call hc₀ ho)
      obtain ⟨r', e⟩ := hu (spliceU 4 r.unknowns w_b)
      have e' := e
      cases e with
      | call hc' g hr =>
        rw [call_withU_entry hc₀ w_b, Option.some.injEq] at hc'
        subst hc'
        obtain ⟨-, rfl⟩ := Exec.det g ob
        rw [ret_withU_left_iff] at hr
        exact ⟨_, _, by simp only [Code.viaSelAt, hl]; exact .call hc₀ eb hr, _, e'⟩
  | .frame i b j, hc, hv, r, τ, hu, hd, ho => by
    simp only [Code.icallFree] at hc
    have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (by simp [instrs, hi])
    obtain ⟨_, e₀⟩ := hu r.unknowns
    rw [State.withU_self] at e₀
    obtain ⟨r₁, s₂₀, tb, hp, f₀, -, hτ₀⟩ := Exec.frame_invA e₀
    have ubd : Uni b r₁ tb := fun w => by
      obtain ⟨_, e⟩ := hu w
      obtain ⟨r₁', _, t', hp', g, -, h⟩ := Exec.frame_invA e
      rw [push_withU' hp w, Option.some.injEq] at hp'
      subst hp'
      rw [hτ₀] at h
      simp only [List.append_assoc] at h
      rw [show addrs i (r.withU w) = addrs i r from addrs_withU i r w, List.append_cancel_left_eq] at h
      exact ⟨_, (Exec.prefixA hc g f₀ h.symm) ▸ g⟩
    obtain ⟨_, r₂, eb, w_b, ob⟩ := Exec.toSel b hc hvb ubd (SelDL.push hp hd) (SelOk.push hp ho)
    obtain ⟨r', e⟩ := hu w_b
    obtain ⟨r₁', _, _, hp', g, hq, -⟩ := Exec.frame_invA e
    rw [push_withU' hp w_b, Option.some.injEq] at hp'
    subst hp'
    obtain ⟨-, rfl⟩ := Exec.det g ob
    exact ⟨_, _, .frame hp eb (pop_withU_left hq), _, e⟩
  | .icall .., hc, _, _, _, _, _, _ => by simp only [Code.icallFree, Bool.false_eq_true] at hc

end VG.AArch64
