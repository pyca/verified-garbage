module

public import VerifiedGarbage.Proof.Framework.AArch64.Select
public import VerifiedGarbage.Proof.Framework.AArch64.Unknowns
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# Code verified with direct calls, made to call through selectors (AArch64)

`Code.viaSelAt L c` is `c` with each call of a function `L` names made a
call of that function's selector, which loads the address from the low half
of a vector register (`Impl/Select/AArch64.lean`): the selector analogue of
`Code.viaDAt`, whose lift `Verified.viaDAt` this file's `Verified.viaSelAt`
replaces.

Where those registers hold the functions' addresses (`SelDL`), and `c`
writes none of them, a run of the code made so is a run of `c` from the
same state but for its unknowns, to the same state (`Exec.ofSel`): at each
call through a selector, the selector's tail jump takes three unknowns that
the call of the function does not (`Exec.selCall_iff`), and the run of `c`
is from the unknowns without them (`Exec.respliceU`). Two runs of the code
made so leak the same where those runs of `c` do (`Exec.ofSel₂`), and the
code made so runs wherever `c` runs, with the same leaks, from any unknowns
(`Exec.toSel`), as constant-time code verified against a contract that says
nothing of them does. So code verified against such a contract is verified
made so (`Verified.viaSelAt`).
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

/-! ## Two runs leak the same if the runs of the code do

Two runs of the code made to call through selectors are runs of the code
from their states with other unknowns (`Exec.ofSel`), built together here
(`Exec.ofSel₂`), and leak what those do with the selectors' leaks added at
the same places: those of a selector's comparisons, the same at each call
of it, which reaches the same function in both. -/

theorem split_unique {m : String} {b b' : Prog isa} :
    ∀ {pre pre' post post' : List (String × Prog isa)}, pre ++ (m, b) :: post = pre' ++ (m, b') :: post' →
      (∀ q ∈ pre, q.1 ≠ m) → (∀ q ∈ pre', q.1 ≠ m) → pre = pre' ∧ post = post'
  | [], [], _, _, h, _, _ => by simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.2⟩
  | [], q :: _, _, _, h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (congrArg Prod.fst h.1).symm (h' q (List.mem_cons_self ..))
  | q :: _, [], _, _, h, hp, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (congrArg Prod.fst h.1) (hp q (List.mem_cons_self ..))
  | q :: pre, q' :: pre', _, _, h, hp, hp' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := split_unique h.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hp' x (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [h.1, h₁], h₂⟩

/-- **Two runs of code made to call through selectors are runs of the code
from their states with other unknowns, and leak the same if those do.** -/
theorem Exec.ofSel₂ {L : List (String × Sel)} : ∀ (c : Prog isa), Code.icallFree c = true →
    (∀ i ∈ instrs c, NoSelW L i) → ∀ {r₁ r₂ r₁' r₂' : State} {t₁' t₂' : List Leak},
    Exec isa (Code.viaSelAt L c) r₁ t₁' r₁' → Exec isa (Code.viaSelAt L c) r₂ t₂' r₂' →
    SelDL L r₁ → SelOk L r₁ → SelDL L r₂ → SelOk L r₂ →
    ∃ w₁ w₂ t₁ t₂, Exec isa c (r₁.withU w₁) t₁ r₁' ∧ Exec isa c (r₂.withU w₂) t₂ r₂' ∧ (t₁ = t₂ → t₁' = t₂')
  | .block is, _, _, r₁, r₂, _, _, _, _, e₁, e₂, _, _, _, _ =>
    ⟨r₁.unknowns, r₂.unknowns, _, _, by rw [State.withU_self]; exact e₁, by rw [State.withU_self]; exact e₂, id⟩
  | .seq a b, hc, hv, r₁, r₂, _, _, _, _, e₁, e₂, hd₁, ho₁, hd₂, ho₂ => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have hva : ∀ i ∈ instrs a, NoSelW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (List.mem_append_right _ hi)
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    obtain ⟨u₁, u₂, ta₁, ta₂, p₁, p₂, ia⟩ := Exec.ofSel₂ a hc.1 hva f₁ f₂ hd₁ ho₁ hd₂ ho₂
    obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, ib⟩ := Exec.ofSel₂ b hc.2 hvb g₁ g₂
      (SelDL.exec p₁ hva (hd₁.withU u₁)) (SelOk.exec p₁ (ho₁.withU u₁))
      (SelDL.exec p₂ hva (hd₂.withU u₂)) (SelOk.exec p₂ (ho₂.withU u₂))
    obtain ⟨x₁, p₁'⟩ := Exec.respliceU p₁ v₁
    obtain ⟨x₂, p₂'⟩ := Exec.respliceU p₂ v₂
    refine ⟨x₁, x₂, _, _, .seq p₁' q₁, .seq p₂' q₂, fun h => ?_⟩
    have hA := Exec.prefixA hc.1 p₁' p₂' h
    rw [hA] at h
    rw [ia hA, ib (List.append_cancel_left h)]
  | .ite cd a b, hc, hv, r₁, r₂, _, _, _, _, e₁, e₂, hd₁, ho₁, hd₂, ho₂ => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    have hva : ∀ i ∈ instrs a, NoSelW L i := fun i hi => hv i (List.mem_append_left _ hi)
    have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (List.mem_append_right _ hi)
    have ev : ∀ (x : State) w, isa.eval cd (x.withU w) = isa.eval cd x := fun x w => eval_withU cd x w
    -- Each run of the code made so is one of the code.
    have one : ∀ {r r' t'}, Exec isa (Code.viaSelAt L (.ite cd a b)) r t' r' → SelDL L r → SelOk L r →
        ∃ w t, Exec isa (.ite cd a b) (r.withU w) t r' := fun e hd ho => Exec.ofSel (.ite cd a b) hv e hd ho
    cases e₁ with
    | iteT c₁ f₁ =>
      cases e₂ with
      | iteT c₂ f₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := Exec.ofSel₂ a hc.1 hva f₁ f₂ hd₁ ho₁ hd₂ ho₂
        refine ⟨u₁, u₂, _, _, .iteT (by rw [ev]; exact c₁) p₁, .iteT (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, true_and] at h ⊢; exact i h
      | iteF c₂ f₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel a hva f₁ hd₁ ho₁
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel b hvb f₂ hd₂ ho₂
        refine ⟨u₁, u₂, _, _, .iteT (by rw [ev]; exact c₁) p₁, .iteF (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF c₁ f₁ =>
      cases e₂ with
      | iteT c₂ f₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel b hvb f₁ hd₁ ho₁
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel a hva f₂ hd₂ ho₂
        refine ⟨u₁, u₂, _, _, .iteF (by rw [ev]; exact c₁) p₁, .iteT (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
      | iteF c₂ f₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := Exec.ofSel₂ b hc.2 hvb f₁ f₂ hd₁ ho₁ hd₂ ho₂
        refine ⟨u₁, u₂, _, _, .iteF (by rw [ev]; exact c₁) p₁, .iteF (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, true_and] at h ⊢; exact i h
  | .loop b cd, hc, hv, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hd₁, ho₁, hd₂, ho₂ => by
    simp only [Code.icallFree] at hc
    have ev : ∀ (x : State) w, isa.eval cd (x.withU w) = isa.eval cd x := fun x w => eval_withU cd x w
    have ihb := fun {r₁ r₂ r₁' r₂' : State} {t₁' t₂' : List Leak}
      (e₁ : Exec isa (Code.viaSelAt L b) r₁ t₁' r₁') (e₂ : Exec isa (Code.viaSelAt L b) r₂ t₂' r₂')
      (hd₁ : SelDL L r₁) (ho₁ : SelOk L r₁) (hd₂ : SelDL L r₂) (ho₂ : SelOk L r₂) =>
      Exec.ofSel₂ b hc hv e₁ e₂ hd₁ ho₁ hd₂ ho₂
    change Exec isa (.loop (Code.viaSelAt L b) cd) r₁ t₁' r₁' at e₁
    change Exec isa (.loop (Code.viaSelAt L b) cd) r₂ t₂' r₂' at e₂
    have one : ∀ {r r' t'}, Exec isa (.loop (Code.viaSelAt L b) cd) r t' r' → SelDL L r → SelOk L r →
        ∃ w t, Exec isa (.loop b cd) (r.withU w) t r' := fun e hd ho => Exec.ofSel (.loop b cd) hv e hd ho
    generalize hK : (Code.loop (Code.viaSelAt L b) cd : Prog isa) = K at e₁ e₂
    induction e₁ generalizing r₂ r₂' t₂' with
    | loopExit f₁ c₁ =>
      cases hK
      cases e₂ with
      | loopExit f₂ c₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := ihb f₁ f₂ hd₁ ho₁ hd₂ ho₂
        refine ⟨u₁, u₂, _, _, .loopExit p₁ c₁, .loopExit p₂ c₂, fun h => ?_⟩
        rw [i (List.append_cancel_right h)]
      | loopNext f₂ c₂ g₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel b hv f₁ hd₁ ho₁
        obtain ⟨u₂, _, q₂⟩ := Exec.ofSel b hv f₂ hd₂ ho₂
        obtain ⟨v, _, q'⟩ := one g₂ (SelDL.exec q₂ hv (hd₂.withU u₂)) (SelOk.exec q₂ (ho₂.withU u₂))
        obtain ⟨w, q₀⟩ := Exec.respliceU q₂ v
        refine ⟨u₁, w, _, _, .loopExit p₁ c₁, .loopNext q₀ (by rw [ev]; exact c₂) q', fun h => ?_⟩
        have hb := Exec.prefixA hc p₁ q₀ h
        rw [hb] at h
        simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
        exact absurd h.1 (by decide)
      | _ => cases hK
    | loopNext f₁ c₁ g₁ _ ihr =>
      cases hK
      cases e₂ with
      | loopExit f₂ c₂ =>
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel b hv f₂ hd₂ ho₂
        obtain ⟨u₁, _, q₁⟩ := Exec.ofSel b hv f₁ hd₁ ho₁
        obtain ⟨v, _, q'⟩ := one g₁ (SelDL.exec q₁ hv (hd₁.withU u₁)) (SelOk.exec q₁ (ho₁.withU u₁))
        obtain ⟨w, q₀⟩ := Exec.respliceU q₁ v
        refine ⟨w, u₂, _, _, .loopNext q₀ (by rw [ev]; exact c₁) q', .loopExit p₂ c₂, fun h => ?_⟩
        have hb := Exec.prefixA hc q₀ p₂ h
        rw [hb] at h
        simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
        exact absurd h.1 (by decide)
      | loopNext f₂ c₂ g₂ =>
        obtain ⟨u₁, u₂, tb₁, tb₂, q₁, q₂, ib⟩ := ihb f₁ f₂ hd₁ ho₁ hd₂ ho₂
        obtain ⟨v₁, v₂, tr₁, tr₂, p₁, p₂, ir⟩ := ihr _ _ _ (SelDL.exec q₁ hv (hd₁.withU u₁))
          (SelOk.exec q₁ (ho₁.withU u₁)) (SelDL.exec q₂ hv (hd₂.withU u₂)) (SelOk.exec q₂ (ho₂.withU u₂)) rfl g₂
        obtain ⟨w₁, q₁'⟩ := Exec.respliceU q₁ v₁
        obtain ⟨w₂, q₂'⟩ := Exec.respliceU q₂ v₂
        refine ⟨w₁, w₂, _, _, .loopNext q₁' (by rw [ev]; exact c₁) p₁, .loopNext q₂' (by rw [ev]; exact c₂) p₂,
          fun h => ?_⟩
        have hb := Exec.prefixA hc q₁' q₂' h
        rw [hb] at h
        simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
        rw [ib hb, ir h]
      | _ => cases hK
    | _ => cases hK
  | .call m b, hc, hv, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hd₁, ho₁, hd₂, ho₂ => by
    simp only [Code.icallFree] at hc
    cases hl : L.lookup m with
    | some sl =>
      have hm := lookup_mem' hl
      obtain ⟨pre₁, post₁, b₁, hc₁, hp₁⟩ := ho₁ _ hm
      obtain ⟨pre₂, post₂, b₂, hc₂, hp₂⟩ := ho₂ _ hm
      obtain ⟨rfl, rfl⟩ := split_unique (hc₁.symm.trans hc₂) (fun q hq => (hp₁ q hq).1) (fun q hq => (hp₂ q hq).1)
      have run : ∀ {r r' t'}, Exec isa (Code.viaSelAt L (.call m b)) r t' r' → SelDL L r →
          (∀ q ∈ pre₁, r.syms q.1 ≠ r.syms m) →
          ∃ tb, Exec isa (.call m b) r.dropSel tb r' ∧ t' = [] ++ (selTrace pre₁.length (!post₁.isEmpty) ++ tb) := by
        intro r r' t' e hd hp
        have e' : Exec isa (selCall sl.name (.lane sl.v) m (withBody m b sl.cands)) r t' r' := by
          simp only [Code.viaSelAt, hl] at e; exact e
        rw [hc₁, withBody_eq fun q hq => (hp₁ q hq).1] at e'
        exact (Exec.selCall_iff (execBlock_load_lane (by rw [State.callEntry_v]; exact hd _ hm)) hp).mp e'
      obtain ⟨tb₁, o₁, rfl⟩ := run e₁ hd₁ fun q hq => (hp₁ q hq).2
      obtain ⟨tb₂, o₂, rfl⟩ := run e₂ hd₂ fun q hq => (hp₂ q hq).2
      exact ⟨_, _, _, _, o₁, o₂, fun h => by rw [h]⟩
    | none =>
      have ent : ∀ {r r' t'}, Exec isa (Code.viaSelAt L (.call m b)) r t' r' →
          ∃ s₂, Exec isa (Code.viaSelAt L b) r.callEntry t' s₂ ∧ ret r.callEntry s₂ = some r' := by
        intro r r' t' e
        simp only [Code.viaSelAt, hl] at e
        exact Exec.call_iffA.mp e
      obtain ⟨m₁, f₁, hr₁⟩ := ent e₁
      obtain ⟨m₂, f₂, hr₂⟩ := ent e₂
      have hc₀ := fun r => call_callEntry r
      obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, i⟩ := Exec.ofSel₂ b hc hv f₁ f₂ (SelDL.call (hc₀ r₁) hd₁)
        (SelOk.call (hc₀ r₁) ho₁) (SelDL.call (hc₀ r₂) hd₂) (SelOk.call (hc₀ r₂) ho₂)
      have dir : ∀ {r r₂ r' : State} {v tb}, Exec isa b (r.callEntry.withU v) tb r₂ → ret r.callEntry r₂ = some r' →
          Exec isa (.call m b) (r.withU (spliceU 4 r.unknowns v)) tb r' := by
        intro r r₂ r' v tb q hr
        have ce : (r.withU (spliceU 4 r.unknowns v)).callEntry = r.callEntry.withU v :=
          Option.some.inj ((call_callEntry _).symm.trans (call_withU_entry (hc₀ r) v))
        exact Exec.call_iffA.mpr ⟨_, by rw [ce]; exact q, by rw [ce]; exact hr⟩
      exact ⟨_, _, _, _, dir q₁ hr₁, dir q₂ hr₂, i⟩
  | .frame i b j, hc, hv, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hd₁, ho₁, hd₂, ho₂ => by
    simp only [Code.icallFree] at hc
    have hvb : ∀ i ∈ instrs b, NoSelW L i := fun i hi => hv i (by simp [instrs, hi])
    obtain ⟨p₁, m₁, tb₁', hp₁, f₁, hq₁, rfl⟩ := Exec.frame_invA e₁
    obtain ⟨p₂, m₂, tb₂', hp₂, f₂, hq₂, rfl⟩ := Exec.frame_invA e₂
    obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, ib⟩ := Exec.ofSel₂ b hc hvb f₁ f₂ (SelDL.push hp₁ hd₁)
      (SelOk.push hp₁ ho₁) (SelDL.push hp₂ hd₂) (SelOk.push hp₂ ho₂)
    have pop' : ∀ {p m r' : State} (v : Nat → BitVec 64), isa.pop j p m = some r' → isa.pop j (p.withU v) m = some r' := by
      intro p m r' v h
      have q := pop_withU (j := j) (s₁ := p) (s₂ := m) (u₁ := v) (u₂ := m.unknowns) fun _ _ => rfl
      rw [State.withU_self] at q
      rw [show isa.pop _ _ _ = pop _ _ _ from rfl] at h ⊢
      rw [q, h, Option.map_some, ← pop_unknownsU h, State.withU_self]
    refine ⟨v₁, v₂, _, _, .frame (push_withU' hp₁ v₁) q₁ (pop' v₁ hq₁), .frame (push_withU' hp₂ v₂) q₂ (pop' v₂ hq₂),
      fun h => ?_⟩
    rw [show isa.addrs i (r₁.withU v₁) = isa.addrs i r₁ from addrs_withU i r₁ v₁,
      show isa.addrs i (r₂.withU v₂) = isa.addrs i r₂ from addrs_withU i r₂ v₂] at h
    simp only [List.append_assoc] at h ⊢
    have hA := List.append_inj h (by simp only [List.length_map]; exact addrs_length _ _ _)
    have hT := Exec.prefixA hc q₁ q₂ hA.2
    rw [hT, List.append_cancel_left_eq] at hA
    rw [hA.1, ib hT, hA.2]
  | .icall .., hc, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Code.icallFree, Bool.false_eq_true] at hc

/-! ## The lift -/

/-- The contract `k` of code that calls functions through the selectors `L`:
from states where their registers hold the functions' addresses, apart from
those of the functions before them. -/
def Contract.sel (L : List (String × Sel)) (k : Contract isa) : Contract isa :=
  ⟨fun s => k.pre s ∧ SelDL L s ∧ SelOk L s, k.post, k.pub, k.retExt⟩

/-- **Code verified against `k` that writes none of the registers of the
selectors `L` and calls no function by its address is verified made to call
the functions `L` names through their selectors**, against `k` from states
where those registers hold their addresses: for a contract that says nothing
of the unknowns, which every run of the code made so takes more of than the
code does (each selector's tail jump takes three), and under which runs of
the code from states that differ only in them agree on what is public. -/
theorem Verified.viaSelAt {L : List (String × Sel)} {c : Prog isa} {k : Contract isa}
    (h : Verified target c k) (hc : Code.icallFree c = true) (hv : ∀ i ∈ instrs c, NoSelW L i)
    (hpre : ∀ s u, k.pre s → k.pre (s.withU u))
    (hpost : ∀ s u s', k.post (s.withU u) s' → k.post s s')
    (hpub : ∀ s₁ s₂ u₁ u₂, k.pub s₁ s₂ → k.pub (s₁.withU u₁) (s₂.withU u₂))
    (hrefl : ∀ s u, k.pre s → k.pub (s.withU u) s)
    (hsat : ∃ s, (Contract.sel L k).pre s) :
    Verified target (Code.viaSelAt L c) (Contract.sel L k) := by
  obtain ⟨hok, hct, -⟩ := h
  refine ⟨fun s ⟨hp, hd, ho⟩ => ?_, fun s₁ s₂ t₁' t₂' s₁' s₂' ⟨hp₁, hd₁, ho₁⟩ ⟨hp₂, hd₂, ho₂⟩ hpb e₁ e₂ => ?_, hsat⟩
  · obtain ⟨τ, s₀, o₀, -, -⟩ := hok s hp
    have hu : Uni c s τ := fun w => by
      obtain ⟨τ', s', o, -, -⟩ := hok (s.withU w) (hpre s w hp)
      have := hct _ _ _ _ _ _ (hpre s w hp) hp (hrefl s w hp) o o₀
      exact ⟨s', this ▸ o⟩
    obtain ⟨t', r', e, w, o⟩ := Exec.toSel c hc hv hu hd ho
    obtain ⟨_, s'', o', ha, hq⟩ := hok (s.withU w) (hpre s w hp)
    obtain ⟨-, rfl⟩ := Exec.det o' o
    exact ⟨t', _, e, ha, hpost s w _ hq⟩
  · obtain ⟨w₁, w₂, t₁, t₂, o₁, o₂, i⟩ := Exec.ofSel₂ c hc hv e₁ e₂ hd₁ ho₁ hd₂ ho₂
    exact i (hct _ _ _ _ _ _ (hpre s₁ w₁ hp₁) (hpre s₂ w₂ hp₂) (hpub s₁ s₂ w₁ w₂ hpb) o₁ o₂)

end VG.AArch64
