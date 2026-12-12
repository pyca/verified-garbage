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

end VG.AArch64
