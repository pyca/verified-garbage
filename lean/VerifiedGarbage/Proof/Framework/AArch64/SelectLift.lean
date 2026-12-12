module

public import VerifiedGarbage.Proof.Framework.AArch64.SelectGen
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# Calls through selectors by the address in a vector register (AArch64)

`Code.viaSelAt L c` is `c` with each call of a function `L` names made a
call of that function's selector, which loads the address from the low half
of a vector register (`Impl/Select/AArch64.lean`): the selector analogue of
`Code.viaDAt`. It is `Code.viaSel` of `laneSpec L` (`viaSelAt_eq`), whose
invariant is that those registers hold the functions' addresses (`SelDL`),
apart from the other candidates' (`SelOk`), kept by code that writes none of
them (`NoSelW`): so code verified against a contract that says nothing of
the unknowns is verified made so (`Verified.viaSelAt`, from
`Verified.viaSel`), as `Verified.viaDAt` says of `Code.viaDAt`.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Select.AArch64

/-- Each selector `L` gives finds, in the low half of its register, the
address of the function `L` pairs it with. -/
def SelDL (L : List (String × Sel)) (s : State) : Prop :=
  ∀ p ∈ L, (s.v p.2.v).extractLsb' 0 64 = s.syms p.1

/-- Each function `L` names is at an address apart from those of its
selector's other functions (as `Abi.withDistinctFns` says). -/
def SelOk (L : List (String × Sel)) (s : State) : Prop :=
  ∀ p ∈ L, ∀ q ∈ p.2.cands, q.1 ≠ p.1 → s.syms q.1 ≠ s.syms p.1

/-- Each function `L` names is one of its selector's. -/
def SelWf (L : List (String × Sel)) : Prop :=
  ∀ p ∈ L, ∃ pre post b₀, p.2.cands = pre ++ (p.1, b₀) :: post ∧ ∀ q ∈ pre, q.1 ≠ p.1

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

/-- Where code calls through selectors by the addresses in vector registers. -/
def laneSpec (L : List (String × Sel)) : SelSpec where
  site _ m b := (L.lookup m).map fun sl => selCall sl.name (.lane sl.v) m (withBody m b sl.cands)
  push _ := 0
  I _ s := SelDL L s ∧ SelOk L s
  K c := ∀ i ∈ instrs c, NoSelW L i
  leak _ _ := []

theorem viaSelAt_eq (L : List (String × Sel)) :
    ∀ (d : Nat) (c : Prog isa), Code.viaSelAt L c = Code.viaSel (laneSpec L).site (laneSpec L).push d c
  | _, .block _ => rfl
  | d, .seq a b => by simp only [Code.viaSelAt, Code.viaSel, ← viaSelAt_eq L d a, ← viaSelAt_eq L d b]
  | d, .ite _ a b => by simp only [Code.viaSelAt, Code.viaSel, ← viaSelAt_eq L d a, ← viaSelAt_eq L d b]
  | d, .loop b _ => by simp only [Code.viaSelAt, Code.viaSel, ← viaSelAt_eq L d b]
  | d, .call m b => by
    simp only [Code.viaSelAt, Code.viaSel, laneSpec]
    cases L.lookup m with
    | some sl => rfl
    | none => exact congrArg (Code.call m) (viaSelAt_eq L d b)
  | d, .frame _ b _ => by
    simp only [Code.viaSelAt, Code.viaSel, ← viaSelAt_eq L (d + (laneSpec L).push _) b]
  | _, .icall .. => rfl

theorem laneSpec_ok {L : List (String × Sel)} (hw : SelWf L) : (laneSpec L).Ok where
  K_seq h := ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩
  K_ite h := ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩
  K_loop h := h
  K_call h := h
  K_frame h := fun i hi => h i (by simp [instrs, hi])
  I_exec hk e hi := ⟨SelDL.exec e hk hi.1, SelOk.exec e hi.2⟩
  I_withU u hi := hi
  I_call hc hi := ⟨SelDL.call hc hi.1, SelOk.call hc hi.2⟩
  I_push hc hi := ⟨SelDL.push hc hi.1, SelOk.push hc hi.2⟩
  site_ok {d m b c'} hs := by
    simp only [laneSpec, Option.map_eq_some_iff] at hs
    obtain ⟨sl, hl, rfl⟩ := hs
    have hm := lookup_mem' hl
    obtain ⟨pre, post, b₀, hc, hp⟩ := hw _ hm
    refine ⟨sl.name, .lane sl.v, pre, post, by rw [hc, withBody_eq hp], hp, fun s ⟨hd, ho⟩ => ⟨fun q hq =>
      ho _ hm q (by rw [hc]; exact List.mem_append_left _ hq) (hp q hq), ?_⟩⟩
    exact execBlock_load_lane (by rw [State.callEntry_v]; exact hd _ hm)

/-- The contract `k` of code that calls functions through the selectors `L`. -/
abbrev Contract.sel (L : List (String × Sel)) (k : Contract isa) : Contract isa := Contract.selG (laneSpec L) k

/-- **Code verified against `k` that writes none of the registers of the
selectors `L` and calls no function by its address is verified made to call
the functions `L` names through their selectors**, against `k` from states
where those registers hold their addresses: `Verified.viaSel` of
`laneSpec L`. -/
theorem Verified.viaSelAt {L : List (String × Sel)} {c : Prog isa} {k : Contract isa} (hw : SelWf L)
    (h : Verified target c k) (hc : Code.icallFree c = true) (hv : ∀ i ∈ instrs c, NoSelW L i)
    (hpre : ∀ s u, k.pre s → k.pre (s.withU u))
    (hpost : ∀ s u s', k.post (s.withU u) s' → k.post s s')
    (hpub : ∀ s₁ s₂ u₁ u₂, k.pub s₁ s₂ → k.pub (s₁.withU u₁) (s₂.withU u₂))
    (hrefl : ∀ s u, k.pre s → k.pub (s.withU u) s)
    (hsp : ∀ s₁ s₂, k.pub s₁ s₂ → s₁.sp = s₂.sp)
    (hsat : ∃ s, (Contract.sel L k).pre s) :
    Verified target (Code.viaSelAt L c) (Contract.sel L k) := by
  rw [viaSelAt_eq L 0]
  exact Verified.viaSel (laneSpec_ok hw) h hc hv hpre hpost hpub hrefl hsp hsat

end VG.AArch64
