module

public import VerifiedGarbage.Proof.Framework.AArch64.Select
public import VerifiedGarbage.Proof.Framework.AArch64.Unknowns
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-!
# Code verified with direct calls, made to call through selectors (AArch64)

`Code.viaSel site push d c` is `c` with calls of some functions made calls
through their selectors (`Impl/Select/AArch64.lean`), each where it is
(`site`, given the bytes of frames pushed around the call, `push` each):
the selector analogue of `Code.viaDAt` and `Via`, whose lifts
`Verified.viaDAt` and `Verified.via` this file's `Verified.viaSel` replaces.
What a site needs (`SelSpec.Ok`) is an invariant of the states the code
runs through (`SelSpec.I`): that the selector loads the address of the
function called, apart from those of the functions before it.

At each call through a selector, the selector's tail jump takes three
unknowns that the call of the function does not (`Exec.selCall_iff`). So a
run of the code made so is a run of `c` from the same state but for its
unknowns, to the same state (`Exec.ofSel`), with the run of `c` from the
unknowns without the selectors' (`Exec.respliceU`); two runs of the code
made so leak the same where those runs of `c` do (`Exec.ofSel₂`); and the
code made so runs wherever `c` runs, with the same leaks, from any unknowns
(`Exec.toSel`), as constant-time code verified against a contract that
says nothing of them does: what ends the induction on a loop, which then
runs its body as many times from any. So code verified against such a
contract is verified made so (`Verified.viaSel`).
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Select.AArch64

/-- Where code calls through selectors, and what holds where it does. -/
structure SelSpec where
  /-- The call through a selector of the function `m`, whose code is `b`, at
  depth `d`, if any. -/
  site : Nat → String → Prog isa → Option (Prog isa)
  /-- The bytes a frame's push takes. -/
  push : Instr → Nat
  /-- What holds of the states at depth `d`. -/
  I : Nat → State → Prop
  /-- Code whose runs keep `I`. -/
  K : Prog isa → Prop
  /-- What the load of the selector of `m`'s calls leaks at depth `d`, from
  the stack pointer. -/
  leak : Nat → String → Addr → List Leak

/-- What `Verified.viaSel` needs of where code calls through selectors. -/
structure SelSpec.Ok (P : SelSpec) : Prop where
  K_seq : ∀ {a b}, P.K (.seq a b) → P.K a ∧ P.K b
  K_ite : ∀ {cd a b}, P.K (.ite cd a b) → P.K a ∧ P.K b
  K_loop : ∀ {b cd}, P.K (.loop b cd) → P.K b
  K_call : ∀ {m b}, P.K (.call m b) → P.K b
  K_frame : ∀ {i b j}, P.K (.frame i b j) → P.K b
  I_exec : ∀ {d c s t s'}, P.K c → Exec isa c s t s' → P.I d s → P.I d s'
  I_withU : ∀ {d s} (u : Nat → BitVec 64), P.I d s → P.I d (s.withU u)
  I_call : ∀ {d s s'}, isa.call s = some s' → P.I d s → P.I d s'
  I_push : ∀ {d i s s'}, isa.push i s = some s' → P.I d s → P.I (d + P.push i) s'
  site_ok : ∀ {d m b c'}, P.site d m b = some c' → ∃ name loc pre post,
    c' = selCall name loc m (pre ++ (m, b) :: post) ∧ (∀ q ∈ pre, q.1 ≠ m) ∧
    ∀ s, P.I d s → (∀ q ∈ pre, s.syms q.1 ≠ s.syms m) ∧
      execBlock isa [loc.load] s.callEntry = some (s.callEntry.write .x .x16 (s.syms m), P.leak d m s.sp)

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


theorem withBody_eq {m : String} {b b₀ : Prog isa} {post : List (String × Prog isa)} :
    ∀ {pre : List (String × Prog isa)}, (∀ q ∈ pre, q.1 ≠ m) →
      withBody m b (pre ++ (m, b₀) :: post) = pre ++ (m, b) :: post
  | [], _ => by simp [withBody]
  | q :: pre, h => by
    obtain ⟨n, c⟩ := q
    have hn : n ≠ m := h _ (List.mem_cons_self ..)
    simp only [List.cons_append, withBody, hn, ↓reduceIte, List.cons.injEq, true_and]
    exact withBody_eq fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A push from states with the same stack pointer leaves the same. -/
theorem push_sp_same {i : Instr} {s₁ s₂ s₁' s₂' : State} (h₁ : isa.push i s₁ = some s₁') (h₂ : isa.push i s₂ = some s₂')
    (h : s₁.sp = s₂.sp) : s₁'.sp = s₂'.sp := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h₁ h₂
  all_goals (split at h₁ <;> [skip; cases h₁]; split at h₂ <;> [skip; cases h₂]; cases h₁; cases h₂; simp [h])

theorem Exec.sp_eq {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') : s'.sp = s.sp :=
  (Exec.rdwr e).2.2

/-! ## The runs -/

variable {P : SelSpec}

/-- **A run of `c` made to call through selectors is a run of `c`**, from
the same state but for its unknowns, to the same state. -/
theorem Exec.ofSel (hP : P.Ok) : ∀ (d : Nat) (c : Prog isa), P.K c →
    ∀ {r r' : State} {t' : List Leak}, Exec isa (Code.viaSel P.site P.push d c) r t' r' → P.I d r →
      ∃ w t, Exec isa c (r.withU w) t r'
  | _, .block is, _, r, _, _, e, _ => ⟨r.unknowns, _, by rw [State.withU_self]; exact e⟩
  | d, .seq a b, hk, r, _, _, e, hi => by
    obtain ⟨ka, kb⟩ := hP.K_seq hk
    cases e with
    | seq e₁ e₂ =>
      obtain ⟨w₁, _, o₁⟩ := Exec.ofSel hP d a ka e₁ hi
      obtain ⟨w₂, _, o₂⟩ := Exec.ofSel hP d b kb e₂ (hP.I_exec ka o₁ (hP.I_withU w₁ hi))
      obtain ⟨w, o₁'⟩ := Exec.respliceU o₁ w₂
      exact ⟨w, _, .seq o₁' o₂⟩
  | d, .ite cd a b, hk, r, _, _, e, hi => by
    obtain ⟨ka, kb⟩ := hP.K_ite hk
    cases e with
    | iteT h e =>
      obtain ⟨w, _, o⟩ := Exec.ofSel hP d a ka e hi
      exact ⟨w, _, .iteT (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o⟩
    | iteF h e =>
      obtain ⟨w, _, o⟩ := Exec.ofSel hP d b kb e hi
      exact ⟨w, _, .iteF (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o⟩
  | d, .loop b cd, hk, r, r', t', e, hi => by
    have kb := hP.K_loop hk
    change Exec isa (.loop (Code.viaSel P.site P.push d b) cd) r t' r' at e
    have ihb := fun {r r' : State} {t' : List Leak} (e : Exec isa (Code.viaSel P.site P.push d b) r t' r')
      (hi : P.I d r) => Exec.ofSel hP d b kb e hi
    generalize hK : (Code.loop (Code.viaSel P.site P.push d b) cd : Prog isa) = K at e
    induction e with
    | loopExit f h =>
      cases hK
      obtain ⟨w, _, o⟩ := ihb f hi
      exact ⟨w, _, .loopExit o h⟩
    | loopNext f h _ _ ihr =>
      cases hK
      obtain ⟨w₁, _, o⟩ := ihb f hi
      obtain ⟨w₂, _, o₂⟩ := ihr (hP.I_exec kb o (hP.I_withU w₁ hi)) rfl
      obtain ⟨w, o'⟩ := Exec.respliceU o w₂
      exact ⟨w, _, .loopNext o' (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact h) o₂⟩
    | _ => cases hK
  | d, .call m b, hk, r, r', t', e, hi => by
    cases hs : P.site d m b with
    | some c' =>
      have e' : Exec isa c' r t' r' := by simp only [Code.viaSel, hs] at e; exact e
      obtain ⟨name, loc, pre, post, rfl, -, hr⟩ := hP.site_ok hs
      obtain ⟨hp, hld⟩ := hr r hi
      obtain ⟨tb, o, -⟩ := (Exec.selCall_iff hld hp).mp e'
      exact ⟨_, _, o⟩
    | none =>
      have e' : Exec isa (.call m (Code.viaSel P.site P.push d b)) r t' r' := by
        simp only [Code.viaSel, hs] at e; exact e
      cases e' with
      | call hc fb hr =>
        obtain ⟨w, _, o⟩ := Exec.ofSel hP d b (hP.K_call hk) fb (hP.I_call hc hi)
        exact ⟨_, _, .call (call_withU_entry hc w) o (ret_withU_left hr w)⟩
  | d, .frame i b j, hk, r, r', t', e, hi => by
    cases e with
    | @frame _ _ _ _ s₁ s₂ _ _ hp fb hq =>
      obtain ⟨w, _, o⟩ := Exec.ofSel hP (d + P.push i) b (hP.K_frame hk) fb (hP.I_push hp hi)
      have p' := push_withU i r w
      rw [show isa.push _ _ = push _ _ from rfl] at hp
      rw [hp, Option.map_some] at p'
      have q' := pop_withU (j := j) (s₁ := s₁) (s₂ := s₂) (u₁ := w) (u₂ := s₂.unknowns) fun _ _ => rfl
      rw [show isa.pop _ _ _ = pop _ _ _ from rfl] at hq
      rw [State.withU_self, hq, Option.map_some, ← pop_unknownsU hq, State.withU_self] at q'
      have := Exec.frame (M := isa) (s₁ := s₁.withU w) (s₂ := s₂) p' o q'
      exact ⟨w, _, by simpa only [show isa.addrs = addrs from rfl, addrs_withU] using this⟩
  | _, .icall .., _, r, _, _, e, _ => ⟨r.unknowns, _, by rw [State.withU_self]; exact e⟩

/-- **Code made to call through selectors runs where the code runs from any
unknowns**, to the end of a run of the code with some. -/
theorem Exec.toSel (hP : P.Ok) : ∀ (d : Nat) (c : Prog isa), Code.icallFree c = true →
    P.K c → ∀ {r : State} {τ : List Leak}, Uni c r τ → P.I d r →
      ∃ t' r', Exec isa (Code.viaSel P.site P.push d c) r t' r' ∧ ∃ w, Exec isa c (r.withU w) τ r'
  | _, .block is, _, _, r, τ, hu, _ => by
    obtain ⟨s', e⟩ := hu r.unknowns
    rw [State.withU_self] at e
    exact ⟨_, _, e, r.unknowns, by rw [State.withU_self]; exact e⟩
  | d, .seq a b, hc, hk, r, τ, hu, hi => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    obtain ⟨ka, kb⟩ := hP.K_seq hk
    obtain ⟨τ₁, τ₂, rfl, ua, hb⟩ := Uni.seq hu hc.1
    obtain ⟨_, r₂, ea, w₁, oa⟩ := Exec.toSel hP d a hc.1 ka ua hi
    obtain ⟨_, _, eb, w₂, ob⟩ := Exec.toSel hP d b hc.2 kb (Uni.after oa hb)
      (hP.I_exec ka oa (hP.I_withU w₁ hi))
    obtain ⟨w, oa'⟩ := Exec.respliceU oa w₂
    exact ⟨_, _, .seq ea eb, w, .seq oa' ob⟩
  | d, .ite cd a b, hc, hk, r, τ, hu, hi => by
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
      obtain ⟨_, _, ea, w, oa⟩ := Exec.toSel hP d a hc.1 (hP.K_ite hk).1 ua hi
      exact ⟨_, _, .iteT hc₀ ea, w, .iteT (by rw [ev]; exact hc₀) oa⟩
    | @iteF _ _ _ _ _ t hc₀ _ =>
      have ub : Uni b r t := fun w => by
        obtain ⟨_, e⟩ := hu w
        cases e with
        | iteF _ g => exact ⟨_, g⟩
      obtain ⟨_, _, eb, w, ob⟩ := Exec.toSel hP d b hc.2 (hP.K_ite hk).2 ub hi
      exact ⟨_, _, .iteF hc₀ eb, w, .iteF (by rw [ev]; exact hc₀) ob⟩
  | d, .loop b cd, hc, hk, r, τ, hu, hi => by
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
    have kb := hP.K_loop hk
    suffices H : ∀ n (r : State) (τ : List Leak), τ.length = n → Uni (.loop b cd) r τ → P.I d r →
        ∃ t' r', Exec isa (Code.viaSel P.site P.push d (.loop b cd)) r t' r' ∧
          ∃ w, Exec isa (.loop b cd) (r.withU w) τ r' from
      H _ r τ rfl hu hi
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
    intro r τ hn hu hi
    subst hn
    obtain ⟨tb, ubr, hk⟩ := ub hu
    obtain ⟨_, r₂, eb, w₁, ob⟩ := Exec.toSel hP d b hc kb ubr hi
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
      obtain ⟨_, _, el, w₂, ol⟩ := ih _ hlt r₂ τ' rfl ul (hP.I_exec kb ob (hP.I_withU w₁ hi))
      obtain ⟨w, ob'⟩ := Exec.respliceU ob w₂
      exact ⟨_, _, .loopNext eb ht el, w, hτ ▸ .loopNext ob' (by rw [ev]; exact ht) ol⟩
  | d, .call m b, hc, hk, r, τ, hu, hi => by
    simp only [Code.icallFree] at hc
    cases hs : P.site d m b with
    | some c' =>
      obtain ⟨name, loc, pre, post, rfl, -, hr⟩ := hP.site_ok hs
      obtain ⟨hp, hld⟩ := hr r hi
      obtain ⟨r', o⟩ := hu r.dropSel.unknowns
      have e := (Exec.selCall_iff (name := name) (post := post) hld hp).mpr ⟨τ, o, rfl⟩
      exact ⟨_, r', by simp only [Code.viaSel, hs]; exact e, _, o⟩
    | none =>
      have hc₀ : isa.call r = some r.callEntry := call_callEntry r
      have ubd : Uni b r.callEntry τ := fun w => by
        obtain ⟨_, e⟩ := hu (spliceU 4 r.unknowns w)
        cases e with
        | call hc' g _ =>
          rw [call_withU_entry hc₀ w, Option.some.injEq] at hc'
          subst hc'
          exact ⟨_, by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using g⟩
      obtain ⟨_, r₂, eb, w_b, ob⟩ := Exec.toSel hP d b hc (hP.K_call hk) ubd (hP.I_call hc₀ hi)
      obtain ⟨r', e⟩ := hu (spliceU 4 r.unknowns w_b)
      have e' := e
      cases e with
      | call hc' g hr =>
        rw [call_withU_entry hc₀ w_b, Option.some.injEq] at hc'
        subst hc'
        obtain ⟨-, rfl⟩ := Exec.det g ob
        rw [ret_withU_left_iff] at hr
        exact ⟨_, _, by simp only [Code.viaSel, hs]; exact .call hc₀ eb hr, _, e'⟩
  | d, .frame i b j, hc, hk, r, τ, hu, hi => by
    simp only [Code.icallFree] at hc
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
    obtain ⟨_, r₂, eb, w_b, ob⟩ := Exec.toSel hP (d + P.push i) b hc (hP.K_frame hk) ubd (hP.I_push hp hi)
    obtain ⟨r', e⟩ := hu w_b
    obtain ⟨r₁', _, _, hp', g, hq, -⟩ := Exec.frame_invA e
    rw [push_withU' hp w_b, Option.some.injEq] at hp'
    subst hp'
    obtain ⟨-, rfl⟩ := Exec.det g ob
    exact ⟨_, _, .frame hp eb (pop_withU_left hq), _, e⟩
  | _, .icall .., hc, _, _, _, _, _ => by simp only [Code.icallFree, Bool.false_eq_true] at hc


/-- **Two runs of code made to call through selectors are runs of the code
from their states with other unknowns, and leak the same if those do.** -/
theorem Exec.ofSel₂ (hP : P.Ok) : ∀ (d : Nat) (c : Prog isa), Code.icallFree c = true →
    P.K c → ∀ {r₁ r₂ r₁' r₂' : State} {t₁' t₂' : List Leak},
    Exec isa (Code.viaSel P.site P.push d c) r₁ t₁' r₁' → Exec isa (Code.viaSel P.site P.push d c) r₂ t₂' r₂' →
    P.I d r₁ → P.I d r₂ → r₁.sp = r₂.sp →
    ∃ w₁ w₂ t₁ t₂, Exec isa c (r₁.withU w₁) t₁ r₁' ∧ Exec isa c (r₂.withU w₂) t₂ r₂' ∧ (t₁ = t₂ → t₁' = t₂')
  | _, .block is, _, _, r₁, r₂, _, _, _, _, e₁, e₂, _, _, _ =>
    ⟨r₁.unknowns, r₂.unknowns, _, _, by rw [State.withU_self]; exact e₁, by rw [State.withU_self]; exact e₂, id⟩
  | d, .seq a b, hc, hk, r₁, r₂, _, _, _, _, e₁, e₂, hi₁, hi₂, hsp => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    obtain ⟨ka, kb⟩ := hP.K_seq hk
    cases e₁ with
    | seq f₁ g₁ =>
    cases e₂ with
    | seq f₂ g₂ =>
    obtain ⟨u₁, u₂, ta₁, ta₂, p₁, p₂, ia⟩ := Exec.ofSel₂ hP d a hc.1 ka f₁ f₂ hi₁ hi₂ hsp
    obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, ib⟩ := Exec.ofSel₂ hP d b hc.2 kb g₁ g₂
      (hP.I_exec ka p₁ (hP.I_withU u₁ hi₁)) (hP.I_exec ka p₂ (hP.I_withU u₂ hi₂))
      (by rw [Exec.sp_eq p₁, Exec.sp_eq p₂]; exact hsp)
    obtain ⟨x₁, p₁'⟩ := Exec.respliceU p₁ v₁
    obtain ⟨x₂, p₂'⟩ := Exec.respliceU p₂ v₂
    refine ⟨x₁, x₂, _, _, .seq p₁' q₁, .seq p₂' q₂, fun h => ?_⟩
    have hA := Exec.prefixA hc.1 p₁' p₂' h
    rw [hA] at h
    rw [ia hA, ib (List.append_cancel_left h)]
  | d, .ite cd a b, hc, hk, r₁, r₂, _, _, _, _, e₁, e₂, hi₁, hi₂, hsp => by
    simp only [Code.icallFree, Bool.and_eq_true] at hc
    obtain ⟨ka, kb⟩ := hP.K_ite hk
    have ev : ∀ (x : State) w, isa.eval cd (x.withU w) = isa.eval cd x := fun x w => eval_withU cd x w
    cases e₁ with
    | iteT c₁ f₁ =>
      cases e₂ with
      | iteT c₂ f₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := Exec.ofSel₂ hP d a hc.1 ka f₁ f₂ hi₁ hi₂ hsp
        refine ⟨u₁, u₂, _, _, .iteT (by rw [ev]; exact c₁) p₁, .iteT (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, true_and] at h ⊢; exact i h
      | iteF c₂ f₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel hP d a ka f₁ hi₁
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel hP d b kb f₂ hi₂
        refine ⟨u₁, u₂, _, _, .iteT (by rw [ev]; exact c₁) p₁, .iteF (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
    | iteF c₁ f₁ =>
      cases e₂ with
      | iteT c₂ f₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel hP d b kb f₁ hi₁
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel hP d a ka f₂ hi₂
        refine ⟨u₁, u₂, _, _, .iteF (by rw [ev]; exact c₁) p₁, .iteT (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, Leak.branch.injEq] at h; exact absurd h.1 (by decide)
      | iteF c₂ f₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := Exec.ofSel₂ hP d b hc.2 kb f₁ f₂ hi₁ hi₂ hsp
        refine ⟨u₁, u₂, _, _, .iteF (by rw [ev]; exact c₁) p₁, .iteF (by rw [ev]; exact c₂) p₂, fun h => ?_⟩
        simp only [List.cons.injEq, true_and] at h ⊢; exact i h
  | d, .loop b cd, hc, hk, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hi₁, hi₂, hsp => by
    simp only [Code.icallFree] at hc
    have ev : ∀ (x : State) w, isa.eval cd (x.withU w) = isa.eval cd x := fun x w => eval_withU cd x w
    have kb := hP.K_loop hk
    have ihb := fun {r₁ r₂ r₁' r₂' : State} {t₁' t₂' : List Leak}
      (e₁ : Exec isa (Code.viaSel P.site P.push d b) r₁ t₁' r₁')
      (e₂ : Exec isa (Code.viaSel P.site P.push d b) r₂ t₂' r₂')
      (hi₁ : P.I d r₁) (hi₂ : P.I d r₂) (hsp : r₁.sp = r₂.sp) =>
      Exec.ofSel₂ hP d b hc kb e₁ e₂ hi₁ hi₂ hsp
    change Exec isa (.loop (Code.viaSel P.site P.push d b) cd) r₁ t₁' r₁' at e₁
    change Exec isa (.loop (Code.viaSel P.site P.push d b) cd) r₂ t₂' r₂' at e₂
    have one : ∀ {r r' t'}, Exec isa (.loop (Code.viaSel P.site P.push d b) cd) r t' r' → P.I d r →
        ∃ w t, Exec isa (.loop b cd) (r.withU w) t r' := fun e hi => Exec.ofSel hP d (.loop b cd) hk e hi
    generalize hK : (Code.loop (Code.viaSel P.site P.push d b) cd : Prog isa) = K at e₁ e₂
    induction e₁ generalizing r₂ r₂' t₂' with
    | loopExit f₁ c₁ =>
      cases hK
      cases e₂ with
      | loopExit f₂ c₂ =>
        obtain ⟨u₁, u₂, t₁, t₂, p₁, p₂, i⟩ := ihb f₁ f₂ hi₁ hi₂ hsp
        refine ⟨u₁, u₂, _, _, .loopExit p₁ c₁, .loopExit p₂ c₂, fun h => ?_⟩
        rw [i (List.append_cancel_right h)]
      | loopNext f₂ c₂ g₂ =>
        obtain ⟨u₁, _, p₁⟩ := Exec.ofSel hP d b kb f₁ hi₁
        obtain ⟨u₂, _, q₂⟩ := Exec.ofSel hP d b kb f₂ hi₂
        obtain ⟨v, _, q'⟩ := one g₂ (hP.I_exec kb q₂ (hP.I_withU u₂ hi₂))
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
        obtain ⟨u₂, _, p₂⟩ := Exec.ofSel hP d b kb f₂ hi₂
        obtain ⟨u₁, _, q₁⟩ := Exec.ofSel hP d b kb f₁ hi₁
        obtain ⟨v, _, q'⟩ := one g₁ (hP.I_exec kb q₁ (hP.I_withU u₁ hi₁))
        obtain ⟨w, q₀⟩ := Exec.respliceU q₁ v
        refine ⟨w, u₂, _, _, .loopNext q₀ (by rw [ev]; exact c₁) q', .loopExit p₂ c₂, fun h => ?_⟩
        have hb := Exec.prefixA hc q₀ p₂ h
        rw [hb] at h
        simp only [List.append_cancel_left_eq, List.cons.injEq, Leak.branch.injEq] at h
        exact absurd h.1 (by decide)
      | loopNext f₂ c₂ g₂ =>
        obtain ⟨u₁, u₂, tb₁, tb₂, q₁, q₂, ib⟩ := ihb f₁ f₂ hi₁ hi₂ hsp
        obtain ⟨v₁, v₂, tr₁, tr₂, p₁, p₂, ir⟩ := ihr _ _ _ (hP.I_exec kb q₁ (hP.I_withU u₁ hi₁))
          (hP.I_exec kb q₂ (hP.I_withU u₂ hi₂)) (by rw [Exec.sp_eq q₁, Exec.sp_eq q₂]; exact hsp) rfl g₂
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
  | d, .call m b, hc, hk, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hi₁, hi₂, hsp => by
    simp only [Code.icallFree] at hc
    cases hs : P.site d m b with
    | some c' =>
      obtain ⟨name, loc, pre, post, rfl, -, hr⟩ := hP.site_ok hs
      obtain ⟨hp₁, hl₁⟩ := hr r₁ hi₁
      obtain ⟨hp₂, hl₂⟩ := hr r₂ hi₂
      have e₁' : Exec isa (selCall name loc m (pre ++ (m, b) :: post)) r₁ t₁' r₁' := by
        simp only [Code.viaSel, hs] at e₁; exact e₁
      have e₂' : Exec isa (selCall name loc m (pre ++ (m, b) :: post)) r₂ t₂' r₂' := by
        simp only [Code.viaSel, hs] at e₂; exact e₂
      obtain ⟨tb₁, o₁, rfl⟩ := (Exec.selCall_iff hl₁ hp₁).mp e₁'
      obtain ⟨tb₂, o₂, rfl⟩ := (Exec.selCall_iff hl₂ hp₂).mp e₂'
      exact ⟨_, _, _, _, o₁, o₂, fun h => by rw [h, hsp]⟩
    | none =>
      have ent : ∀ {r r' t'}, Exec isa (Code.viaSel P.site P.push d (.call m b)) r t' r' →
          ∃ s₂, Exec isa (Code.viaSel P.site P.push d b) r.callEntry t' s₂ ∧ ret r.callEntry s₂ = some r' := by
        intro r r' t' e
        simp only [Code.viaSel, hs] at e
        exact Exec.call_iffA.mp e
      obtain ⟨m₁, f₁, hr₁⟩ := ent e₁
      obtain ⟨m₂, f₂, hr₂⟩ := ent e₂
      have hc₀ := fun r => call_callEntry r
      obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, i⟩ := Exec.ofSel₂ hP d b hc (hP.K_call hk) f₁ f₂ (hP.I_call (hc₀ r₁) hi₁)
        (hP.I_call (hc₀ r₂) hi₂) hsp
      have dir : ∀ {r r₂ r' : State} {v tb}, Exec isa b (r.callEntry.withU v) tb r₂ → ret r.callEntry r₂ = some r' →
          Exec isa (.call m b) (r.withU (spliceU 4 r.unknowns v)) tb r' := by
        intro r r₂ r' v tb q hr
        have ce : (r.withU (spliceU 4 r.unknowns v)).callEntry = r.callEntry.withU v :=
          Option.some.inj ((call_callEntry _).symm.trans (call_withU_entry (hc₀ r) v))
        exact Exec.call_iffA.mpr ⟨_, by rw [ce]; exact q, by rw [ce]; exact hr⟩
      exact ⟨_, _, _, _, dir q₁ hr₁, dir q₂ hr₂, i⟩
  | d, .frame i b j, hc, hk, r₁, r₂, r₁', r₂', t₁', t₂', e₁, e₂, hi₁, hi₂, hsp => by
    simp only [Code.icallFree] at hc
    obtain ⟨p₁, m₁, tb₁', hp₁, f₁, hq₁, rfl⟩ := Exec.frame_invA e₁
    obtain ⟨p₂, m₂, tb₂', hp₂, f₂, hq₂, rfl⟩ := Exec.frame_invA e₂
    obtain ⟨v₁, v₂, tb₁, tb₂, q₁, q₂, ib⟩ := Exec.ofSel₂ hP (d + P.push i) b hc (hP.K_frame hk) f₁ f₂ (hP.I_push hp₁ hi₁)
      (hP.I_push hp₂ hi₂) (push_sp_same hp₁ hp₂ hsp)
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
  | _, .icall .., hc, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Code.icallFree, Bool.false_eq_true] at hc


/-! ## Two kinds of sites in the same code -/

/-- The sites of `P` for the functions `inP` gives, and those of `Q` for the
others: code that calls some functions through selectors that load their
addresses one way and others another, the same frames counted by both. -/
def SelSpec.both (P Q : SelSpec) (inP : String → Bool) : SelSpec where
  site d m b := if inP m then P.site d m b else Q.site d m b
  push := Q.push
  I d s := P.I d s ∧ Q.I d s
  K c := P.K c ∧ Q.K c
  leak d m sp := if inP m then P.leak d m sp else Q.leak d m sp

theorem SelSpec.both_ok {P Q : SelSpec} {inP : String → Bool} (hP : P.Ok) (hQ : Q.Ok)
    (hpush : P.push = Q.push) : (SelSpec.both P Q inP).Ok where
  K_seq h := ⟨⟨(hP.K_seq h.1).1, (hQ.K_seq h.2).1⟩, ⟨(hP.K_seq h.1).2, (hQ.K_seq h.2).2⟩⟩
  K_ite h := ⟨⟨(hP.K_ite h.1).1, (hQ.K_ite h.2).1⟩, ⟨(hP.K_ite h.1).2, (hQ.K_ite h.2).2⟩⟩
  K_loop h := ⟨hP.K_loop h.1, hQ.K_loop h.2⟩
  K_call h := ⟨hP.K_call h.1, hQ.K_call h.2⟩
  K_frame h := ⟨hP.K_frame h.1, hQ.K_frame h.2⟩
  I_exec hk e hi := ⟨hP.I_exec hk.1 e hi.1, hQ.I_exec hk.2 e hi.2⟩
  I_withU u hi := ⟨hP.I_withU u hi.1, hQ.I_withU u hi.2⟩
  I_call hc hi := ⟨hP.I_call hc hi.1, hQ.I_call hc hi.2⟩
  I_push {d i _ _} hc hi := ⟨by
      have h := hP.I_push hc hi.1
      show P.I (d + Q.push i) _
      rw [← hpush]; exact h, hQ.I_push hc hi.2⟩
  site_ok {d m b c'} hs := by
    simp only [SelSpec.both] at hs ⊢
    cases hm : inP m
    · rw [hm] at hs
      obtain ⟨name, loc, pre, post, h₁, h₂, h₃⟩ := hQ.site_ok hs
      exact ⟨name, loc, pre, post, h₁, h₂, fun s hi => by
        simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact h₃ s hi.2⟩
    · rw [hm] at hs
      obtain ⟨name, loc, pre, post, h₁, h₂, h₃⟩ := hP.site_ok hs
      exact ⟨name, loc, pre, post, h₁, h₂, fun s hi => by
        simp only [hm, ↓reduceIte]; exact h₃ s hi.1⟩

/-! ## The lift -/

/-- The contract `k` of code made to call through selectors where `P` says:
from states where `P`'s invariant holds. -/
def Contract.selG (P : SelSpec) (k : Contract isa) : Contract isa :=
  ⟨fun s => k.pre s ∧ P.I 0 s, k.post, k.pub, k.retExt⟩

/-- **Code verified against `k` is verified made to call through selectors**,
against `k` from states where `P`'s invariant holds: for a contract that
says nothing of the unknowns, which every run of the code made so takes more
of than the code does (each selector's tail jump takes three), under which
runs from states that differ only in them agree on what is public, and two
runs agree on the stack pointer. -/
theorem Verified.viaSel (hP : P.Ok) {c : Prog isa} {k : Contract isa}
    (h : Verified target c k) (hc : Code.icallFree c = true) (hk : P.K c)
    (hpre : ∀ s u, k.pre s → k.pre (s.withU u))
    (hpost : ∀ s u s', k.post (s.withU u) s' → k.post s s')
    (hpub : ∀ s₁ s₂ u₁ u₂, k.pub s₁ s₂ → k.pub (s₁.withU u₁) (s₂.withU u₂))
    (hrefl : ∀ s u, k.pre s → k.pub (s.withU u) s)
    (hsp : ∀ s₁ s₂, k.pub s₁ s₂ → s₁.sp = s₂.sp)
    (hsat : ∃ s, (Contract.selG P k).pre s) :
    Verified target (Code.viaSel P.site P.push 0 c) (Contract.selG P k) := by
  obtain ⟨hok, hct, -⟩ := h
  refine ⟨fun s ⟨hp, hi⟩ => ?_, fun s₁ s₂ t₁' t₂' s₁' s₂' ⟨hp₁, hi₁⟩ ⟨hp₂, hi₂⟩ hpb e₁ e₂ => ?_, hsat⟩
  · obtain ⟨τ, s₀, o₀, -, -⟩ := hok s hp
    have hu : Uni c s τ := fun w => by
      obtain ⟨τ', s', o, -, -⟩ := hok (s.withU w) (hpre s w hp)
      have := hct _ _ _ _ _ _ (hpre s w hp) hp (hrefl s w hp) o o₀
      exact ⟨s', this ▸ o⟩
    obtain ⟨t', r', e, w, o⟩ := Exec.toSel hP 0 c hc hk hu hi
    obtain ⟨_, s'', o', ha, hq⟩ := hok (s.withU w) (hpre s w hp)
    obtain ⟨-, rfl⟩ := Exec.det o' o
    exact ⟨t', _, e, ha, hpost s w _ hq⟩
  · obtain ⟨w₁, w₂, t₁, t₂, o₁, o₂, i⟩ := Exec.ofSel₂ hP 0 c hc hk e₁ e₂ hi₁ hi₂ (hsp _ _ hpb)
    exact i (hct _ _ _ _ _ _ (hpre s₁ w₁ hp₁) (hpre s₂ w₂ hp₂) (hpub s₁ s₂ w₁ w₂ hpb) o₁ o₂)

end VG.AArch64
