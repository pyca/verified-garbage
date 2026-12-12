module

public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint

-- separate module: what a run takes of the unknowns, apart from the selectors' lift, for any proof that
-- compares runs whose unknowns differ

/-!
# What a run takes of the unknowns (AArch64)

The model's values that it does not know (`State.unknowns`) are taken in
order: a call takes four, a tail jump's veneer three (`tailJmp`), a released
frame two for each doubleword (`lose`); nothing else reads them. So a run
takes the first `k` of them, leaving the rest (`Exec.unknowns`), and the
run from the same state with any other unknowns that begin with those `k`
is the same run, leaving the rest of those (`Exec.withU`).
-/

@[expose] public section

namespace VG.AArch64

/-- `s` with the unknowns `u`. -/
def State.withU (s : State) (u : Nat → BitVec 64) : State := { s with unknowns := u }

/-- The unknowns `u` after the first `k`. -/
def shiftU (k : Nat) (u : Nat → BitVec 64) : Nat → BitVec 64 := fun n => u (n + k)

@[simp] theorem State.withU_unknowns (s : State) (u : Nat → BitVec 64) : (s.withU u).unknowns = u := rfl
@[simp] theorem State.withU_self (s : State) : s.withU s.unknowns = s := rfl
@[simp] theorem State.withU_withU (s : State) (u v : Nat → BitVec 64) : (s.withU u).withU v = s.withU v := rfl

theorem shiftU_add (k j : Nat) (u : Nat → BitVec 64) : shiftU j (shiftU k u) = shiftU (k + j) u := by
  funext n; simp only [shiftU, Nat.add_assoc, Nat.add_comm j k]

theorem shiftU_zero (u : Nat → BitVec 64) : shiftU 0 u = u := rfl

/-- How many unknowns an instruction takes. -/
def Instr.takesU : Instr → Nat
  | .bSym .. => 3
  | _ => 0

theorem holds_withU (s : State) (u : Nat → BitVec 64) (c : CondCode) :
    CondCode.holds { s with unknowns := u } c = CondCode.holds s c := by cases c <;> rfl

theorem exec_withU_of_ne (i : Instr) (hi : ∀ n t, i ≠ .bSym n t) (s : State) (u : Nat → BitVec 64) :
    exec i (s.withU u) = (exec i s).map (·.withU u) := by
  cases i
  case bSym n t => exact absurd rfl (hi n t)
  all_goals simp only [reduceExec, State.withU, State.load, State.store, State.write, addr, holds_withU] <;>
    (repeat (first | rfl | split | simp_all))

/-- An instruction's run from other unknowns that begin with those it takes. -/
theorem exec_withU {i : Instr} {s : State} {u : Nat → BitVec 64} (hu : ∀ n < i.takesU, u n = s.unknowns n) :
    exec i (s.withU u) = (exec i s).map (·.withU (shiftU i.takesU u)) := by
  by_cases hb : ∃ n t, i = .bSym n t
  · obtain ⟨n, t, rfl⟩ := hb
    cases t
    · simp [reduceExec]
    · simp only [reduceExec, ↓reduceIte, Option.map_some, Option.some.injEq]
      simp only [Instr.takesU] at hu
      simp only [tailJmp, State.withU, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide)]
      rfl
  · rw [exec_withU_of_ne i (fun n t e => hb ⟨n, t, e⟩)]
    have : i.takesU = 0 := by cases i <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hb
    rw [this, shiftU_zero]

theorem exec_unknownsU {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.unknowns = shiftU i.takesU s.unknowns := by
  by_cases hb : ∃ n t, i = .bSym n t
  · obtain ⟨n, t, rfl⟩ := hb
    cases t <;> simp only [reduceExec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
    subst h; rfl
  · have : i.takesU = 0 := by cases i <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hb
    rw [this, shiftU_zero]
    exact (RTaint.exec_ud (fun n t e => hb ⟨n, t, e⟩) h).1

theorem addrs_withU (i : Instr) (s : State) (u : Nat → BitVec 64) : addrs i (s.withU u) = addrs i s := by
  cases i <;> rfl

theorem eval_withU (c : Cond) (s : State) (u : Nat → BitVec 64) : eval c (s.withU u) = eval c s := by
  cases c <;> rfl

/-! ## Blocks, calls and frames -/

/-- A block's run from other unknowns that begin with those it takes. -/
theorem execBlock_withU : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → ∃ k, s'.unknowns = shiftU k s.unknowns ∧
      ∀ u, (∀ n < k, u n = s.unknowns n) → execBlock isa is (s.withU u) = some (s'.withU (shiftU k u), t)
  | [], s, s', t, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, fun u _ => rfl⟩
  | i :: is, s, s', t, h => by
    simp only [execBlock] at h
    cases e : exec i s with
    | none => simp [e] at h
    | some s₁ =>
      simp only [isa, e, Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h₂, he⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨k, hk, hu⟩ := execBlock_withU h₂
      have u₁ := exec_unknownsU e
      refine ⟨i.takesU + k, by rw [hk, u₁, shiftU_add], fun u hu' => ?_⟩
      have e' := exec_withU (i := i) (s := s) (u := u) fun n hn => hu' n (by omega)
      rw [e, Option.map_some] at e'
      have := hu (shiftU i.takesU u) fun n hn => by
        rw [u₁]; exact hu' _ (by omega)
      simp only [execBlock, isa, e', addrs_withU, this, shiftU_add, Option.map_some]

theorem push_withU (i : Instr) (s : State) (u : Nat → BitVec 64) :
    push i (s.withU u) = (push i s).map (·.withU u) := by
  cases i <;> simp only [push, State.withU]
  all_goals first
    | rfl
    | (split <;> rename_i hc <;> simp [hc] <;> rfl)

theorem push_unknownsU {i : Instr} {s s' : State} (h : push i s = some s') : s'.unknowns = s.unknowns := by
  cases i <;> simp only [push, reduceCtorEq] at h
  all_goals (split at h <;> [cases h; cases h]; rfl)

/-- How many unknowns a frame's pop takes. -/
def popU : Instr → Nat
  | .free bytes | .popPair _ _ bytes => bytes / 4
  | .pop _ => 4
  | _ => 0

theorem lose_congr (m : Mem) (a : Addr) {n : Nat} (hn : n % 8 = 0) {u v : Nat → BitVec 64}
    (h : ∀ k < n / 4, u k = v k) : lose m a n u = lose m a n v := by
  funext x
  simp only [lose]
  split
  · rename_i hd
    rw [h _ (by omega), h _ (by omega)]
  · rfl

theorem pop_withU {j : Instr} {s₁ s₂ : State} {u₁ u₂ : Nat → BitVec 64}
    (hu : ∀ n < popU j, u₂ n = s₂.unknowns n) :
    pop j (s₁.withU u₁) (s₂.withU u₂) = (pop j s₁ s₂).map (·.withU (shiftU (popU j) u₂)) := by
  cases j <;> simp only [pop, State.withU, popU] at hu ⊢
  case free bytes =>
    split <;> rename_i h₁
    · simp only [eq_true h₁, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [lose_congr _ _ (by omega) hu]; rfl
    · simp only [eq_false h₁, ↓reduceIte, Option.map_none]
  case pop r =>
    split <;> rename_i h₁
    · simp only [eq_true h₁, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [lose_congr _ _ (by decide) hu]; rfl
    · simp only [eq_false h₁, ↓reduceIte, Option.map_none]
  case popPair t1 t2 bytes =>
    split <;> rename_i h₁
    · simp only [eq_true h₁, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [lose_congr _ _ (by omega) hu]; rfl
    · simp only [eq_false h₁, ↓reduceIte, Option.map_none]
  all_goals rfl

theorem pop_unknownsU {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') :
    s'.unknowns = shiftU (popU j) s₂.unknowns := by
  cases j <;> simp only [pop, reduceCtorEq] at h
  all_goals (split at h <;> [cases h; cases h]; rfl)

theorem call_withU {s : State} {u : Nat → BitVec 64} (hu : ∀ n < 4, u n = s.unknowns n) :
    call (s.withU u) = (call s).map (·.withU (shiftU 4 u)) := by
  simp only [call, State.withU, Option.map_some, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide),
    hu 3 (by decide)]
  rfl

theorem call_unknownsU {s s' : State} (h : call s = some s') : s'.unknowns = shiftU 4 s.unknowns := by
  simp only [call, Option.some.injEq] at h; subst h; rfl

theorem ret_withU (s₁ s₂ : State) (u₁ u₂ : Nat → BitVec 64) :
    ret (s₁.withU u₁) (s₂.withU u₂) = (ret s₁ s₂).map (·.withU u₂) := by
  simp only [ret, State.withU]
  split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none]

theorem icall_withU (i : Instr) (s : State) (u : Nat → BitVec 64) : icall i (s.withU u) = icall i s := by
  cases i <;> rfl

/-! ## Runs -/

theorem lt_shift {k j : Nat} {u v : Nat → BitVec 64} (h : ∀ n < k + j, u n = v n) :
    ∀ n < j, shiftU k u n = shiftU k v n := fun n hn => h (n + k) (by omega)

/-- **A run takes the first `k` unknowns, and is the same run from any other
unknowns that begin with those**, leaving the rest of them. -/
theorem Exec.withU {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    ∃ k, s'.unknowns = shiftU k s.unknowns ∧
      ∀ u, (∀ n < k, u n = s.unknowns n) → Exec isa c (s.withU u) t (s'.withU (shiftU k u)) := by
  induction e with
  | block h =>
    obtain ⟨k, hk, hu⟩ := execBlock_withU h
    exact ⟨k, hk, fun u h' => .block (hu u h')⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁, hu₁⟩ := ih₁
    obtain ⟨k₂, hk₂, hu₂⟩ := ih₂
    refine ⟨k₁ + k₂, by rw [hk₂, hk₁, shiftU_add], fun u h => ?_⟩
    have e₁ := hu₁ u fun n hn => h n (by omega)
    have e₂ := hu₂ (shiftU k₁ u) (by rw [hk₁]; exact lt_shift h)
    rw [shiftU_add] at e₂
    exact .seq e₁ e₂
  | iteT hc _ ih =>
    obtain ⟨k, hk, hu⟩ := ih
    exact ⟨k, hk, fun u h => .iteT (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact hc) (hu u h)⟩
  | iteF hc _ ih =>
    obtain ⟨k, hk, hu⟩ := ih
    exact ⟨k, hk, fun u h => .iteF (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact hc) (hu u h)⟩
  | loopExit _ hc ih =>
    obtain ⟨k, hk, hu⟩ := ih
    exact ⟨k, hk, fun u h => .loopExit (hu u h) (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact hc)⟩
  | loopNext _ hc _ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁, hu₁⟩ := ih₁
    obtain ⟨k₂, hk₂, hu₂⟩ := ih₂
    refine ⟨k₁ + k₂, by rw [hk₂, hk₁, shiftU_add], fun u h => ?_⟩
    have e₁ := hu₁ u fun n hn => h n (by omega)
    have e₂ := hu₂ (shiftU k₁ u) (by rw [hk₁]; exact lt_shift h)
    rw [shiftU_add] at e₂
    exact .loopNext e₁ (by rw [show isa.eval _ _ = eval _ _ from rfl, eval_withU]; exact hc) e₂
  | @call _ _ _ s₁ s₂ _ _ hc _ hr ih =>
    obtain ⟨k, hk, hu⟩ := ih
    have u₁ := call_unknownsU hc
    refine ⟨4 + k, ?_, fun u h => ?_⟩
    · rw [show isa.ret _ _ = ret _ _ from rfl] at hr
      simp only [ret] at hr; split at hr <;> [cases hr; cases hr]
      rw [hk, u₁, shiftU_add]
    · have c' := call_withU (s := _) (u := u) fun n hn => h n (by omega)
      rw [show isa.call _ = call _ from rfl] at hc
      rw [hc, Option.map_some] at c'
      have e' := hu (shiftU 4 u) (by rw [u₁]; exact lt_shift h)
      rw [shiftU_add] at e'
      have r' := ret_withU s₁ s₂ (shiftU 4 u) (shiftU (4 + k) u)
      rw [show isa.ret _ _ = ret _ _ from rfl] at hr
      rw [hr, Option.map_some] at r'
      exact Exec.call (M := isa) (s₁ := s₁.withU (shiftU 4 u)) (s₂ := s₂.withU (shiftU (4 + k) u)) c' e' r'
  | @frame i j _ s₀ s₁ s₂ _ _ hp _ hq ih =>
    obtain ⟨k, hk, hu⟩ := ih
    have u₁ := push_unknownsU hp
    have u₂ := pop_unknownsU hq
    refine ⟨k + popU _, by rw [u₂, hk, u₁, shiftU_add], fun u h => ?_⟩
    have p' := push_withU i s₀ u
    rw [show isa.push _ _ = push _ _ from rfl] at hp
    rw [hp, Option.map_some] at p'
    have e' := hu u (by rw [u₁]; exact fun n hn => h n (by omega))
    have q' := pop_withU (s₁ := s₁) (s₂ := s₂) (u₁ := u) (u₂ := shiftU k u) (j := j)
      (by rw [hk, u₁]; exact lt_shift h)
    rw [show isa.pop _ _ _ = pop _ _ _ from rfl] at hq
    rw [hq, Option.map_some, shiftU_add] at q'
    have := Exec.frame (M := isa) (s₁ := s₁.withU u) (s₂ := s₂.withU (shiftU k u)) p' e' q'
    simpa only [show isa.addrs = addrs from rfl, addrs_withU] using this
  | @icall ins _ _ nx s₀ s₁ s₂ _ _ hi hc _ hr ih =>
    obtain ⟨k, hk, hu⟩ := ih
    have u₁ := call_unknownsU hc
    refine ⟨4 + k, ?_, fun u h => ?_⟩
    · rw [show isa.ret _ _ = ret _ _ from rfl] at hr
      simp only [ret] at hr; split at hr <;> [cases hr; cases hr]
      rw [hk, u₁, shiftU_add]
    · have c' := call_withU (s := _) (u := u) fun n hn => h n (by omega)
      rw [show isa.call _ = call _ from rfl] at hc
      rw [hc, Option.map_some] at c'
      have e' := hu (shiftU 4 u) (by rw [u₁]; exact lt_shift h)
      rw [shiftU_add] at e'
      have r' := ret_withU s₁ s₂ (shiftU 4 u) (shiftU (4 + k) u)
      rw [show isa.ret _ _ = ret _ _ from rfl] at hr
      rw [hr, Option.map_some] at r'
      have := Exec.icall (M := isa) (next := nx) (s₁ := s₁.withU (shiftU 4 u)) (s₂ := s₂.withU (shiftU (4 + k) u))
        (by rw [show isa.icall _ _ = icall _ _ from rfl, icall_withU]; exact hi) c' e' r'
      rwa [show isa.addrs ins (s₀.withU u) = isa.addrs ins s₀ from addrs_withU _ _ u] at this
  | icallNext hi hne _ ih =>
    obtain ⟨k, hk, hu⟩ := ih
    exact ⟨k, hk, fun u h => .icallNext
      (by rw [show isa.icall _ _ = icall _ _ from rfl, icall_withU]; exact hi) hne (hu u h)⟩

/-- The first `k` of `u`, then `w`. -/
def spliceU (k : Nat) (u w : Nat → BitVec 64) : Nat → BitVec 64 := fun n => if n < k then u n else w (n - k)

theorem shiftU_spliceU (k : Nat) (u w : Nat → BitVec 64) : shiftU k (spliceU k u w) = w := by
  funext n; simp only [shiftU, spliceU]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.add_sub_cancel]

/-- **A run that ends in some unknowns ends in any others from other
unknowns**: the same run, but for the unknowns after those it takes. -/
theorem Exec.respliceU {c : Prog isa} {s s' : State} {t : List Leak} {u : Nat → BitVec 64}
    (e : Exec isa c (s.withU u) t s') (w : Nat → BitVec 64) :
    ∃ u', Exec isa c (s.withU u') t (s'.withU w) := by
  obtain ⟨k, -, h⟩ := Exec.withU e
  have := h (spliceU k u w) fun n hn => by simp [spliceU, hn]
  rw [shiftU_spliceU] at this
  exact ⟨_, this⟩

end VG.AArch64
