module

public import VerifiedGarbage.Impl.Select.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration

/-!
# Calls through a selector (x86-64)

A call of a selector (`Impl/Select/X86_64.lean`) whose caller leaves in
`r11` the address of candidate `k`, a function `n` whose code is `c`, runs as
the call of `n` (`WP.select`, `RelCT.select`), from the state the selector's
comparisons leave (`selState`): the caller's but for `r10` and the flags
(`Scr`, with `r11`), which no calling convention keeps. The comparisons pick candidate
`k` where no candidate before it has its address (`Hyp`, from `Abi.withTables`
or `Abi.withFns`, which say that the addresses of distinct functions differ),
and the jump to it is one the model takes (`reach k`).

So code verified against a contract that does not read `r10` or the flags
(`Insens`, as no `Sig.contract` does: `Insens.sig`) is verified, with the
selector before it, against the same contract with `Hyp` added to its
precondition (`Verified.select`): a call of the selector is then a call of
verified code like any other.

The run of a selector adds to its candidate's leakage only which branches its
comparisons take (`selTrace`), which `Hyp` determines: two runs that reach
the same candidate leak the same.
-/

@[expose] public section

namespace VG.X86_64.Select

open VG.Impl.Select.X86_64

/-! ## The comparisons -/

/-- What `cmpAddr f` leaves (`execBlock_cmpAddr`): the address of `f` in
`r10`, and the flags of `r11 - r10`. -/
def cmpS (s : State) (f : String) : State :=
  arithFlags (s.setReg .r10 (s.syms f)) (s.gpr .r11 - s.syms f)
    ((s.gpr .r11).toNat < (s.syms f).toNat) (subOverflow (s.gpr .r11) (s.syms f) (s.gpr .r11 - s.syms f))

theorem execBlock_cmpAddr (s : State) (f : String) : execBlock isa (cmpAddr f) s = some (cmpS s f, []) := rfl

@[simp] theorem cmpS_r11 (s : State) (f : String) : (cmpS s f).gpr .r11 = s.gpr .r11 := rfl
@[simp] theorem cmpS_syms (s : State) (f : String) : (cmpS s f).syms = s.syms := rfl

theorem sub_beq_zero (a b : BitVec 64) : (a - b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0 := fun e => h (by bv_omega)
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; exact this

theorem eval_cmpS (s : State) (f : String) : isa.eval .e (cmpS s f) = some (decide (s.gpr .r11 = s.syms f)) := by
  show some (s.gpr .r11 - s.syms f == 0) = _
  rw [sub_beq_zero]

/-! ## What the comparisons change -/

/-- `u` is `s` but for `r10`, `r11` and the flags: the scratch registers a
call through a selector writes before its candidate runs, which no calling
convention keeps. -/
def Scr (s u : State) : Prop :=
  ∃ v w cf of zf sf, u = ((s.setReg .r10 v).setReg .r11 w).setFlags cf of zf sf

namespace Scr

theorem refl (s : State) : Scr s s := by
  refine ⟨s.gpr .r10, s.gpr .r11, s.cf, s.of, s.zf, s.sf, ?_⟩
  cases s
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; rfl
    · simp [e, e']

theorem trans {s u w : State} (h₁ : Scr s u) (h₂ : Scr u w) : Scr s w := by
  obtain ⟨v, x, a, b, c, d, rfl⟩ := h₁
  obtain ⟨v', x', a', b', c', d', rfl⟩ := h₂
  refine ⟨v', x', a', b', c', d', ?_⟩
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; simp
    · simp [e, e']

theorem setFlags (s : State) (cf of zf sf : Option Bool) : Scr s (s.setFlags cf of zf sf) :=
  (refl s).trans ⟨s.gpr .r10, s.gpr .r11, cf, of, zf, sf, by
    cases s
    simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
    funext r
    by_cases e : r = .r11
    · subst e; rfl
    · by_cases e' : r = .r10
      · subst e'; rfl
      · simp [e, e']⟩

theorem setReg10 (s : State) (v : BitVec 64) : Scr s (s.setReg .r10 v) := by
  refine ⟨v, s.gpr .r11, s.cf, s.of, s.zf, s.sf, ?_⟩
  cases s
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · simp [e]

theorem setReg11 (s : State) (v : BitVec 64) : Scr s (s.setReg .r11 v) := by
  refine ⟨s.gpr .r10, v, s.cf, s.of, s.zf, s.sf, ?_⟩
  cases s
  simp only [State.setReg, State.setFlags, State.mk.injEq, and_true]
  funext r
  by_cases e : r = .r11
  · subst e; rfl
  · by_cases e' : r = .r10
    · subst e'; rfl
    · simp [e, e']

theorem cmpS (s : State) (f : String) : Scr s (Select.cmpS s f) :=
  (setReg10 s _).trans (setFlags _ _ _ _ _)

variable {s u : State} (h : Scr s u)
include h

theorem gpr {r : Reg} (hr : r ≠ .r10) (hr' : r ≠ .r11) : u.gpr r = s.gpr r := by
  obtain ⟨v, x, a, b, c, d, rfl⟩ := h; simp [State.setFlags, State.setReg, hr, hr']
theorem mem : u.mem = s.mem := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem rd : u.rd = s.rd := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem wr : u.wr = s.wr := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem syms : u.syms = s.syms := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem mxcsr : u.mxcsr = s.mxcsr := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem unknowns : u.unknowns = s.unknowns := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem xmm : u.xmm = s.xmm := by obtain ⟨v, x, a, b, c, d, rfl⟩ := h; rfl
theorem rsp : u.gpr .rsp = s.gpr .rsp := h.gpr (by decide) (by decide)

/-- A call's entry keeps it. -/
theorem callEntry : Scr s.callEntry u.callEntry := by
  obtain ⟨v, x, a, b, c, d, rfl⟩ := h
  refine ⟨v, x, a, b, c, d, ?_⟩
  simp only [State.callEntry, State.setReg, State.setFlags, State.mk.injEq, reduceCtorEq, ↓reduceIte,
    and_true]
  funext r
  by_cases e : r = .rsp
  · subst e; simp
  · by_cases e' : r = .r10
    · subst e'; simp
    · by_cases e'' : r = .r11
      · subst e''; simp
      · simp [e, e', e'']

/-- A return reads nothing it changes. -/
theorem ret (s₂ : State) : isa.ret u s₂ = isa.ret s s₂ := by
  show X86_64.ret u s₂ = X86_64.ret s s₂
  simp only [X86_64.ret, h.rsp, h.mem]

/-- The calling convention's obligations do not read what it changes. -/
theorem abiPreserved {s' : State} (ha : X86_64.abiPreserved u s') : X86_64.abiPreserved s s' := by
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [ha.1 r hr, h.gpr (by intro e; subst e; simp [calleeSaved] at hr) (by intro e; subst e; simp [calleeSaved] at hr)]
  · rw [← h.rsp, ← h.mem]; exact ha.2.1
  · rw [← h.mxcsr]; exact ha.2.2

end Scr

/-! ## The selector's runs -/

/-- The state a selector of the candidates `fs` leaves on its jump to
candidate `k`. -/
def selState (s : State) : List (String × Prog isa) → Nat → State
  | [], _ | [_], _ => s
  | (f, _) :: _ :: _, 0 => cmpS s f
  | (f, _) :: g :: gs, k + 1 => selState (cmpS s f) (g :: gs) k

theorem scr_selState : ∀ (s : State) (fs : List (String × Prog isa)) (k : Nat), Scr s (selState s fs k)
  | s, [], _ | s, [_], _ => Scr.refl s
  | s, (f, _) :: _ :: _, 0 => Scr.cmpS s f
  | s, (f, _) :: g :: gs, k + 1 => (Scr.cmpS s f).trans (scr_selState (cmpS s f) (g :: gs) k)

/-- What a selector's run of `n` candidates leaks, on its jump to candidate `k`. -/
def selTrace (n k : Nat) : List Leak :=
  List.replicate k (.branch false) ++ if k + 1 < n then [.branch true] else []

theorem selTrace_succ (m k : Nat) : selTrace (m + 1) (k + 1) = .branch false :: selTrace m k := by
  simp only [selTrace, List.replicate_succ, List.cons_append, Nat.add_lt_add_iff_right]

/-- `r11` holds the address of candidate `k` of `fs`, and of no candidate before it. -/
def Hyp (fs : List (String × Prog isa)) (k : Nat) (s : State) : Prop :=
  (∀ i < k, ∀ p, fs[i]? = some p → s.syms p.1 ≠ s.gpr .r11) ∧ ∀ p, fs[k]? = some p → s.syms p.1 = s.gpr .r11

theorem Hyp.of_eq {fs : List (String × Prog isa)} {k : Nat} {s u : State} (h : Hyp fs k s)
    (hr : u.gpr .r11 = s.gpr .r11) (hs : u.syms = s.syms) : Hyp fs k u := by
  rw [Hyp, hr, hs]; exact h

/-- The selector runs as candidate `k`, from `selState`. -/
theorem exec_codeAt {reach : Nat → Bool} :
    ∀ {j : Nat} {fs : List (String × Prog isa)} {k : Nat} {n : String} {c : Prog isa} {s s' : State}
      {t : List Leak}, fs[k]? = some (n, c) → reach (j + k) = true → Hyp fs k s →
      Exec isa c (selState s fs k) t s' → Exec isa (codeAt reach j fs) s (selTrace fs.length k ++ t) s'
  | _, [], _, _, _, _, _, _, hk, _, _, _ => by simp at hk
  | j, [(f, b)], k, n, c, s, s', t, hk, hr, _, he => by
    cases k with
    | succ => simp at hk
    | zero =>
      simp only [List.getElem?_cons_zero] at hk
      cases hk
      simp only [Nat.add_zero] at hr
      show Exec isa (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) b) s _ s'
      rw [hr]
      exact .seq (t₁ := []) (.block rfl) he
  | j, (f, b) :: g :: gs, k, n, c, s, s', t, hk, hr, hh, he => by
    show Exec isa (.seq (.block (cmpAddr f)) (.ite .e (Code.tail (.jmpSym f (reach j)) b)
      (codeAt reach (j + 1) (g :: gs)))) s _ s'
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [Nat.add_zero] at hr
      have he' : isa.eval .e (cmpS s f) = some true := by
        rw [eval_cmpS, (hh.2 (f, b) rfl).symm]; simp
      rw [hr]
      exact .seq (t₁ := []) (.block (execBlock_cmpAddr s f)) (.iteT he' (.seq (t₁ := []) (.block rfl) he))
    | succ k =>
      have hne : isa.eval .e (cmpS s f) = some false := by
        rw [eval_cmpS]; simp only [Option.some.injEq, decide_eq_false_iff_not]
        exact fun e => hh.1 0 (by omega) (f, b) rfl e.symm
      have ih := exec_codeAt (reach := reach) (j := j + 1) (fs := g :: gs) (k := k) (s := cmpS s f)
        (by simpa using hk) (by rw [← hr]; congr 1; omega)
        ⟨fun i hi p hp => hh.1 (i + 1) (by omega) p (by simpa using hp),
          fun p hp => hh.2 p (by simpa using hp)⟩ he
      have := Exec.seq (t₁ := []) (.block (execBlock_cmpAddr s f))
        (.iteF (th := Code.tail (Instr.jmpSym f (reach j) : Instr) b) hne ih)
      show Exec isa _ s (selTrace (gs.length + 1 + 1) (k + 1) ++ t) s'
      rw [selTrace_succ, List.cons_append]
      simpa only [List.nil_append, List.length_cons] using this

/-- Every run of the selector from a state with `Hyp` is a run of candidate
`k` from `selState`. -/
theorem exec_codeAt_inv {reach : Nat → Bool} :
    ∀ {j : Nat} {fs : List (String × Prog isa)} {k : Nat} {n : String} {c : Prog isa} {s s' : State}
      {t : List Leak}, fs[k]? = some (n, c) → Hyp fs k s → Exec isa (codeAt reach j fs) s t s' →
      ∃ t', t = selTrace fs.length k ++ t' ∧ Exec isa c (selState s fs k) t' s'
  | _, [], _, _, _, _, _, _, hk, _, _ => by simp at hk
  | j, [(f, b)], k, n, c, s, s', t, hk, _, he => by
    cases k with
    | succ => simp at hk
    | zero =>
      simp only [List.getElem?_cons_zero] at hk
      cases hk
      change Exec isa (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) b) s t s' at he
      cases he with
      | seq h₁ h₂ =>
        rw [Exec.block_iff] at h₁
        cases e : reach j <;> rw [e] at h₁ <;> simp only [execBlock, isa, exec, Bool.false_eq_true,
          ↓reduceIte, reduceCtorEq, addrs, List.map_nil, Option.map_some, List.nil_append,
          Option.some.injEq, Prod.mk.injEq] at h₁
        obtain ⟨rfl, rfl⟩ := h₁
        exact ⟨_, rfl, h₂⟩
  | j, (f, b) :: g :: gs, k, n, c, s, s', t, hk, hh, he => by
    change Exec isa (.seq (.block (cmpAddr f)) (.ite .e (Code.tail (.jmpSym f (reach j)) b)
      (codeAt reach (j + 1) (g :: gs)))) s t s' at he
    cases he with
    | seq h₁ h₂ =>
    rw [Exec.block_iff, execBlock_cmpAddr, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      cases h₂ with
      | iteT _ h₃ =>
        cases h₃ with
        | seq h₄ h₅ =>
          rw [Exec.block_iff] at h₄
          cases e : reach j <;> rw [e] at h₄ <;> simp only [execBlock, isa, exec, Bool.false_eq_true,
            ↓reduceIte, reduceCtorEq, addrs, List.map_nil, Option.map_some, List.nil_append,
            Option.some.injEq, Prod.mk.injEq] at h₄
          obtain ⟨rfl, rfl⟩ := h₄
          exact ⟨_, by simp [selTrace], h₅⟩
      | iteF hc _ =>
        rw [eval_cmpS, (hh.2 (f, b) rfl).symm] at hc; simp at hc
    | succ k =>
      cases h₂ with
      | iteT hc _ =>
        rw [eval_cmpS] at hc
        simp only [Option.some.injEq, decide_eq_true_eq] at hc
        exact absurd hc.symm (hh.1 0 (by omega) (f, b) rfl)
      | iteF _ h₃ =>
        obtain ⟨t', rfl, h⟩ := exec_codeAt_inv (reach := reach) (j := j + 1) (fs := g :: gs) (k := k)
          (s := cmpS s f) (by simpa using hk)
          ⟨fun i hi p hp => hh.1 (i + 1) (by omega) p (by simpa using hp),
            fun p hp => hh.2 p (by simpa using hp)⟩ h₃
        refine ⟨t', ?_, h⟩
        show _ = selTrace (gs.length + 1 + 1) (k + 1) ++ t'
        rw [selTrace_succ]; rfl

/-! ## The selector's code -/

/-- Each instruction of a selector is one of its comparisons or jumps, or
one of a candidate's. -/
theorem mem_instrs_codeAt {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)} {i : Instr},
    i ∈ instrs (codeAt reach j fs) → (∃ f, i = .leaSym .r10 f) ∨ i = .alu .cmp .r11 (.reg .r10) ∨
      (∃ f b, i = .jmpSym f b) ∨ ∃ p ∈ fs, i ∈ instrs p.2
  | _, [], i, h => by simp [codeAt, instrs] at h
  | j, [(f, b)], i, h => by
    change i ∈ instrs (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) b) at h
    simp only [instrs, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, h⟩))
  | j, (f, b) :: g :: gs, i, h => by
    change i ∈ instrs (.seq (.block (cmpAddr f)) (.ite .e (.seq (.block [(Instr.jmpSym f (reach j) : Instr)]) b)
      (codeAt reach (j + 1) (g :: gs)))) at h
    simp only [cmpAddr, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | (rfl | h) | h
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨_, List.mem_cons_self .., h⟩))
    · rcases mem_instrs_codeAt h with h | h | h | ⟨p, hp, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨p, List.mem_cons_of_mem _ hp, h⟩))

/-- What holds of a selector's comparisons and jumps and of every
candidate's instructions holds of every instruction of the selector. -/
theorem allInstrs_codeAt {reach : Nat → Bool} {j : Nat} {fs : List (String × Prog isa)} {p : Instr → Bool}
    (hl : ∀ f, p (.leaSym .r10 f) = true) (hc : p (.alu .cmp .r11 (.reg .r10)) = true)
    (hj : ∀ f b, p (.jmpSym f b) = true) (hf : ∀ q ∈ fs, q.2.allInstrs p = true) :
    (codeAt reach j fs).allInstrs p = true := by
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  rcases mem_instrs_codeAt hi with ⟨f, rfl⟩ | rfl | ⟨f, b, rfl⟩ | ⟨q, hq, h⟩
  · exact hl f
  · exact hc
  · exact hj f b
  · have := hf q hq
    rw [Code.allInstrs_eq, List.all_eq_true] at this
    exact this i h

/-- A selector writes `rsp` nowhere its candidates do not. -/
theorem noSp_codeAt {reach : Nat → Bool} {j : Nat} {fs : List (String × Prog isa)} (h : ∀ q ∈ fs, NoSp q.2) :
    NoSp (codeAt reach j fs) := fun i hi => by
  rcases mem_instrs_codeAt hi with ⟨f, rfl⟩ | rfl | ⟨f, b, rfl⟩ | ⟨q, hq, h'⟩
  · rfl
  · rfl
  · rfl
  · exact h q hq i h'

/-- A selector's calls nest as deeply as its candidates'. -/
theorem depth_codeAt {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)} {d : Nat},
    (∀ q ∈ fs, q.2.depth ≤ d) → (codeAt reach j fs).depth ≤ d
  | _, [], _, _ => Nat.zero_le _
  | _, [(_, b)], _, h => by
    have : b.depth ≤ _ := h _ (List.mem_singleton_self _)
    show max 0 b.depth ≤ _
    omega
  | j, (f, b) :: g :: gs, d, h => by
    have h₁ : b.depth ≤ d := h _ (List.mem_cons_self ..)
    have h₂ := depth_codeAt (reach := reach) (j := j + 1) (fs := g :: gs) fun q hq => h q (List.mem_cons_of_mem _ hq)
    show max 0 (max (max 0 b.depth) (codeAt reach (j + 1) (g :: gs)).depth) ≤ d
    omega

/-- A selector's calls and frames use as much stack as its candidates'. -/
theorem x86_64Depth_codeAt {reach : Nat → Bool} : ∀ {j : Nat} {fs : List (String × Prog isa)} {d : Nat},
    (∀ q ∈ fs, q.2.x86_64Depth ≤ d) → (codeAt reach j fs).x86_64Depth ≤ d
  | _, [], _, _ => Nat.zero_le _
  | _, [(_, b)], _, h => by
    have : b.x86_64Depth ≤ _ := h _ (List.mem_singleton_self _)
    show max 0 b.x86_64Depth ≤ _
    omega
  | j, (f, b) :: g :: gs, d, h => by
    have h₁ : b.x86_64Depth ≤ d := h _ (List.mem_cons_self ..)
    have h₂ := x86_64Depth_codeAt (reach := reach) (j := j + 1) (fs := g :: gs)
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    show max 0 (max (max 0 b.x86_64Depth) (codeAt reach (j + 1) (g :: gs)).x86_64Depth) ≤ d
    omega

/-! ## Calls of a selector -/

/-- `selState` of a call's entry is the call's entry of `selState`. -/
theorem selState_callEntry : ∀ (s : State) (fs : List (String × Prog isa)) (k : Nat),
    selState s.callEntry fs k = (selState s fs k).callEntry
  | s, [], _ | s, [_], _ => rfl
  | s, (f, _) :: _ :: _, 0 => cmpS_callEntry s f
  | s, (f, _) :: g :: gs, k + 1 => by
    show selState (cmpS s.callEntry f) (g :: gs) k = _
    rw [cmpS_callEntry]; exact selState_callEntry (cmpS s f) (g :: gs) k
where
  cmpS_callEntry (s : State) (f : String) : cmpS s.callEntry f = (cmpS s f).callEntry := by
    simp only [cmpS, State.callEntry, arithFlags, State.setFlags, State.setReg, State.mk.injEq,
      reduceCtorEq, ↓reduceIte, and_true]
    funext r
    by_cases e : r = .rsp
    · subst e; simp
    · by_cases e' : r = .r10
      · subst e'; simp
      · simp [e, e']

/-- What the call of a selector leaks, given what the call of its candidate
leaks: its comparisons' branches after the return address's store. -/
def callTrace (S : List Leak) : List Leak → List Leak
  | [] => S
  | x :: xs => x :: (S ++ xs)

/-- A call of the selector runs as the call of candidate `k`. -/
theorem exec_call {sel n : String} {reach : Nat → Bool} {j k : Nat} {fs : List (String × Prog isa)}
    {c : Prog isa} {s s' : State} {t : List Leak} (hk : fs[k]? = some (n, c)) (hr : reach (j + k) = true)
    (hh : Hyp fs k s) (he : Exec isa (.call n c) (selState s fs k) t s') :
    Exec isa (.call sel (codeAt reach j fs)) s (callTrace (selTrace fs.length k) t) s' := by
  cases he with
  | call hc hb hr' =>
    obtain rfl := Option.some.inj ((call_callEntry _).symm.trans hc)
    have hs := scr_selState s fs k
    rw [← selState_callEntry] at hb hr'
    have hb' := exec_codeAt (j := j) hk hr (hh.of_eq (State.callEntry_gpr s (by decide)) rfl) hb
    have := Exec.call (name := sel) (call_callEntry s) hb'
      (by rw [← (scr_selState s.callEntry fs k).ret]; exact hr')
    simp only [isa, hs.rsp, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at this ⊢
    simpa [callTrace] using this

/-- Every run of a call of the selector is a run of the call of candidate `k`. -/
theorem exec_call_inv {sel n : String} {reach : Nat → Bool} {j k : Nat} {fs : List (String × Prog isa)}
    {c : Prog isa} {s s' : State} {T : List Leak} (hk : fs[k]? = some (n, c)) (hh : Hyp fs k s)
    (he : Exec isa (.call sel (codeAt reach j fs)) s T s') :
    ∃ t, T = callTrace (selTrace fs.length k) t ∧ Exec isa (.call n c) (selState s fs k) t s' := by
  cases he with
  | call hc hb hr' =>
    obtain rfl := Option.some.inj ((call_callEntry _).symm.trans hc)
    obtain ⟨t', rfl, hb'⟩ := exec_codeAt_inv hk (hh.of_eq (State.callEntry_gpr s (by decide)) rfl) hb
    rw [selState_callEntry] at hb'
    have hs := scr_selState s fs k
    have := Exec.call (name := n) (call_callEntry _) hb'
      (by rw [← selState_callEntry, (scr_selState s.callEntry fs k).ret]; exact hr')
    refine ⟨_, ?_, this⟩
    simp [isa, hs.rsp, callTrace]

/-- A call of the selector, from a state whose `r11` holds the address of
candidate `k`, `n`, and no earlier candidate's, runs as the call of `n` from
`selState`. -/
theorem _root_.VG.X86_64.WP.select {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {s : State} {Q : State → Prop} (hk : fs[k]? = some (n, c))
    (hr : reach (j + k) = true) (hh : Hyp fs k s) (h : WP isa (.call n c) (selState s fs k) Q) :
    WP isa (.call sel (codeAt reach j fs)) s Q := by
  obtain ⟨t, s', e, hq⟩ := h
  exact ⟨_, _, exec_call hk hr hh e, hq⟩

/-- Two runs of a call of the selector that reach candidate `k` are two runs
of its call from `selState`, with the same branches added to both traces. -/
theorem _root_.VG.X86_64.RelCT.select {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {P P' Q : State → State → Prop} (hk : fs[k]? = some (n, c))
    (hs : ∀ s₁ s₂, P s₁ s₂ → Hyp fs k s₁ ∧ Hyp fs k s₂ ∧ P' (selState s₁ fs k) (selState s₂ fs k))
    (h : RelCT isa P' (.call n c) Q) : RelCT isa P (.call sel (codeAt reach j fs)) Q := by
  intro s₁ s₂ T₁ T₂ s₁' s₂' hp e₁ e₂
  obtain ⟨h₁, h₂, hp'⟩ := hs _ _ hp
  obtain ⟨t₁, rfl, f₁⟩ := exec_call_inv hk h₁ e₁
  obtain ⟨t₂, rfl, f₂⟩ := exec_call_inv hk h₂ e₂
  obtain ⟨rfl, hq⟩ := h _ _ _ _ _ _ hp' f₁ f₂
  exact ⟨rfl, hq⟩

/-! ## Calls through a selector of an address in a word

A call site loads the address into `r11` (`mov r11, [m]`) and calls the
selector. Where `m` holds the address of candidate `k`, `n`, that runs
through the same states as a call of `n` whose code does the same (`prefixed`:
`lea r11, [rip + n]`, the comparisons, then `n`'s code), and leaks what it
leaks with the address of `m` and the comparisons' branches added
(`exec_slotSel`, `exec_slotSel_inv`). -/

theorem execBlock_prefixAt : ∀ (s : State) (fs : List (String × Prog isa)) (k : Nat),
    execBlock isa (prefixAt fs k) s = some (selState s fs k, [])
  | s, [], _ | s, [_], _ => rfl
  | s, (f, _) :: _ :: _, 0 => execBlock_cmpAddr s f
  | s, (f, _) :: g :: gs, k + 1 => by
    show execBlock isa (cmpAddr f ++ prefixAt (g :: gs) k) s = _
    rw [execBlock_append, execBlock_cmpAddr]
    simp only [Option.bind_some, execBlock_prefixAt (cmpS s f) (g :: gs) k, Option.map_some, List.nil_append]
    rfl

theorem execBlock_prefixed (s : State) (n : String) (fs : List (String × Prog isa)) (k : Nat) :
    execBlock isa (.leaSym .r11 n :: prefixAt fs k) s = some (selState (s.setReg .r11 (s.syms n)) fs k, []) := by
  show (execBlock isa (prefixAt fs k) (s.setReg .r11 (s.syms n))).map _ = _
  rw [execBlock_prefixAt]; rfl

theorem callEntry_setReg11 (s : State) (v : BitVec 64) :
    (s.setReg .r11 v).callEntry = s.callEntry.setReg .r11 v := by
  simp only [State.callEntry, State.setReg, State.mk.injEq, reduceCtorEq, ↓reduceIte, and_true]
  funext r
  by_cases e : r = .rsp
  · subst e; simp
  · by_cases e' : r = .r11
    · subst e'; simp
    · simp [e, e']

/-- The word at `m` holds the address of `n`, and no candidate of `fs` before
candidate `k` has that address. -/
def SlotOk (m : MemOp) (n : String) (fs : List (String × Prog isa)) (k : Nat) (s : State) : Prop :=
  s.load64 (s.ea m) = some (s.syms n) ∧ ∀ i < k, ∀ p, fs[i]? = some p → s.syms p.1 ≠ s.syms n

theorem execBlock_mov11 {m : MemOp} {s : State} {v : BitVec 64} (h : s.load64 (s.ea m) = some v) :
    execBlock isa [.mov .r11 (.mem m)] s = some (s.setReg .r11 v, [.addr (s.ea m)]) := by
  have e : exec (.mov .r11 (.mem m)) s = some (s.setReg .r11 v) := by
    show (readSrc s (.mem m)).map _ = _
    simp only [readSrc, h, Option.map_some]
  simp only [execBlock, e, Option.map_some]
  rfl

theorem hyp_slot {m : MemOp} {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa} {s : State}
    (h : SlotOk m n fs k s) (hk : fs[k]? = some (n, c)) : Hyp fs k (s.setReg .r11 (s.syms n)).callEntry := by
  have hr : (s.setReg .r11 (s.syms n)).callEntry.gpr .r11 = s.syms n := by
    rw [State.callEntry_gpr _ (by decide)]; simp [State.setReg]
  refine ⟨fun i hi p hp => ?_, fun p hp => ?_⟩
  · rw [hr]; exact h.2 i hi p hp
  · rw [hk, Option.some.injEq] at hp; subst hp; rw [hr]; rfl

/-- A call through the selector runs as the call of `prefixed`. -/
theorem exec_slotSel {m : MemOp} {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {s s' : State} {t : List Leak} (hm : SlotOk m n fs k s)
    (hk : fs[k]? = some (n, c)) (hr : reach (j + k) = true) (he : Exec isa (.call n (prefixed n fs k c)) s t s') :
    Exec isa (.seq (.block [.mov .r11 (.mem m)]) (.call sel (codeAt reach j fs))) s
      (.addr (s.ea m) :: callTrace (selTrace fs.length k) t) s' := by
  cases he with
  | @call _ _ _ _ s₂ _ _ hc hb hr' =>
    obtain rfl := Option.some.inj ((call_callEntry _).symm.trans hc)
    cases hb with
    | seq hb₁ hb₂ =>
      rw [Exec.block_iff, execBlock_prefixed, Option.some.injEq, Prod.mk.injEq] at hb₁
      obtain ⟨rfl, rfl⟩ := hb₁
      have hs : (s.callEntry).syms = s.syms := rfl
      rw [hs, ← callEntry_setReg11] at hb₂
      have hb' := exec_codeAt (j := j) hk hr (hyp_slot hm hk) hb₂
      have hret : isa.ret (s.setReg .r11 (s.syms n)).callEntry s₂ = some s' := by
        rw [callEntry_setReg11, (Scr.setReg11 _ _).ret]; exact hr'
      have := Exec.seq (.block (execBlock_mov11 hm.1)) (Exec.call (name := sel) (call_callEntry _) hb' hret)
      simpa [isa, callTrace, State.setReg] using this

/-- Every run of a call through the selector is a run of the call of `prefixed`. -/
theorem exec_slotSel_inv {m : MemOp} {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {s s' : State} {T : List Leak} (hm : SlotOk m n fs k s)
    (hk : fs[k]? = some (n, c)) (he : Exec isa (.seq (.block [.mov .r11 (.mem m)]) (.call sel (codeAt reach j fs))) s T s') :
    ∃ t, T = .addr (s.ea m) :: callTrace (selTrace fs.length k) t ∧ Exec isa (.call n (prefixed n fs k c)) s t s' := by
  cases he with
  | seq h₁ h₂ =>
    rw [Exec.block_iff, execBlock_mov11 hm.1, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    cases h₂ with
    | call hc hb hr' =>
      obtain rfl := Option.some.inj ((call_callEntry _).symm.trans hc)
      obtain ⟨t', rfl, hb'⟩ := exec_codeAt_inv hk (hyp_slot hm hk) hb
      rw [callEntry_setReg11] at hb' hr'
      have hs : s.syms = (s.callEntry).syms := rfl
      rw [hs] at hb'
      have := Exec.call (name := n) (call_callEntry s)
        (.seq (t₁ := []) (.block (execBlock_prefixed s.callEntry n fs k)) hb')
        (by rw [← (Scr.setReg11 s.callEntry (s.callEntry.syms n)).ret]; exact hr')
      refine ⟨_, ?_, this⟩
      simp [isa, callTrace, State.setReg]

/-- A call through the selector, of a word that holds the address of
candidate `k`, runs as the call of `prefixed`. -/
theorem _root_.VG.X86_64.WP.slotSel {m : MemOp} {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {s : State} {Q : State → Prop} (hm : SlotOk m n fs k s)
    (hk : fs[k]? = some (n, c)) (hr : reach (j + k) = true) (h : WP isa (.call n (prefixed n fs k c)) s Q) :
    WP isa (.seq (.block [.mov .r11 (.mem m)]) (.call sel (codeAt reach j fs))) s Q := by
  obtain ⟨t, s', e, hq⟩ := h
  exact ⟨_, _, exec_slotSel hm hk hr e, hq⟩

/-- Two runs of a call through the selector, of words at the same address
that hold the address of candidate `k`, are two runs of the call of
`prefixed`, with the same address and branches added to both traces. -/
theorem _root_.VG.X86_64.RelCT.slotSel {m : MemOp} {sel n : String} {reach : Nat → Bool} {j k : Nat}
    {fs : List (String × Prog isa)} {c : Prog isa} {P Q : State → State → Prop} (hk : fs[k]? = some (n, c))
    (hs : ∀ s₁ s₂, P s₁ s₂ → SlotOk m n fs k s₁ ∧ SlotOk m n fs k s₂ ∧ s₁.ea m = s₂.ea m)
    (h : RelCT isa P (.call n (prefixed n fs k c)) Q) :
    RelCT isa P (.seq (.block [.mov .r11 (.mem m)]) (.call sel (codeAt reach j fs))) Q := by
  intro s₁ s₂ T₁ T₂ s₁' s₂' hp e₁ e₂
  obtain ⟨h₁, h₂, he⟩ := hs _ _ hp
  obtain ⟨t₁, rfl, f₁⟩ := exec_slotSel_inv h₁ hk e₁
  obtain ⟨t₂, rfl, f₂⟩ := exec_slotSel_inv h₂ hk e₂
  obtain ⟨rfl, hq⟩ := h _ _ _ _ _ _ hp f₁ f₂
  exact ⟨by rw [he], hq⟩

/-! ## `prefixed`'s code -/

theorem mem_prefixAt : ∀ {fs : List (String × Prog isa)} {k : Nat} {i : Instr},
    i ∈ prefixAt fs k → (∃ f, i = .leaSym .r10 f) ∨ i = .alu .cmp .r11 (.reg .r10)
  | [], _, _, h | [_], _, _, h => by simp [prefixAt] at h
  | (f, _) :: _ :: _, 0, i, h => by
    simp only [prefixAt, cmpAddr, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
  | (f, _) :: g :: gs, k + 1, i, h => by
    simp only [prefixAt, cmpAddr, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
    · exact mem_prefixAt h

theorem mem_instrs_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa} {i : Instr}
    (h : i ∈ instrs (prefixed n fs k c)) :
    i = .leaSym .r11 n ∨ (∃ f, i = .leaSym .r10 f) ∨ i = .alu .cmp .r11 (.reg .r10) ∨ i ∈ instrs c := by
  simp only [prefixed, instrs, List.mem_append, List.mem_cons] at h
  rcases h with (rfl | h) | h
  · exact .inl rfl
  · rcases mem_prefixAt h with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem allInstrs_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa}
    {p : Instr → Bool} (hl : ∀ r f, p (.leaSym r f) = true) (hc : p (.alu .cmp .r11 (.reg .r10)) = true)
    (h : c.allInstrs p = true) : (prefixed n fs k c).allInstrs p = true := by
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  rcases mem_instrs_prefixed hi with rfl | ⟨f, rfl⟩ | rfl | h'
  · exact hl _ _
  · exact hl _ _
  · exact hc
  · rw [Code.allInstrs_eq, List.all_eq_true] at h; exact h i h'

theorem noSp_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa} (h : NoSp c) :
    NoSp (prefixed n fs k c) := fun i hi => by
  rcases mem_instrs_prefixed hi with rfl | ⟨f, rfl⟩ | rfl | h'
  · rfl
  · rfl
  · rfl
  · exact h i h'

theorem depth_prefixed (n : String) (fs : List (String × Prog isa)) (k : Nat) (c : Prog isa) :
    (prefixed n fs k c).depth = c.depth := Nat.zero_max _

theorem x86_64Depth_prefixed (n : String) (fs : List (String × Prog isa)) (k : Nat) (c : Prog isa) :
    (prefixed n fs k c).x86_64Depth = c.x86_64Depth := Nat.zero_max _

/-! ## Selectors without the code they never jump to

A jump the model does not take faults, so the code after it never runs: the
selector with that code left out (`codeAtP`) has the same runs
(`execEq_codeAt`, `ExecEq`), and so does code calling it. Proofs of code
that calls selectors are about that code (`Slotted`), whose instructions are
those of the candidates it may reach: what a run of it is is what a run of
the code emitted is. -/

/-- `c` and `c'` have the same runs. -/
def ExecEq (c c' : Prog isa) : Prop := ∀ s t s', Exec isa c s t s' ↔ Exec isa c' s t s'

namespace ExecEq

theorem refl (c : Prog isa) : ExecEq c c := fun _ _ _ => Iff.rfl

theorem symm {c c' : Prog isa} (h : ExecEq c c') : ExecEq c' c := fun s t s' => (h s t s').symm

theorem seq {a a' b b' : Prog isa} (ha : ExecEq a a') (hb : ExecEq b b') : ExecEq (.seq a b) (.seq a' b') :=
  fun _ _ _ => ⟨fun e => by cases e with | seq e₁ e₂ => exact .seq ((ha _ _ _).mp e₁) ((hb _ _ _).mp e₂),
    fun e => by cases e with | seq e₁ e₂ => exact .seq ((ha _ _ _).mpr e₁) ((hb _ _ _).mpr e₂)⟩

theorem ite {t t' e e' : Prog isa} (k : Cond) (ht : ExecEq t t') (he : ExecEq e e') :
    ExecEq (.ite k t e) (.ite k t' e') :=
  fun _ _ _ => ⟨fun x => by
      cases x with
      | iteT h x => exact .iteT h ((ht _ _ _).mp x)
      | iteF h x => exact .iteF h ((he _ _ _).mp x),
    fun x => by
      cases x with
      | iteT h x => exact .iteT h ((ht _ _ _).mpr x)
      | iteF h x => exact .iteF h ((he _ _ _).mpr x)⟩

theorem call {b b' : Prog isa} (n n' : String) (hb : ExecEq b b') : ExecEq (.call n b) (.call n' b') :=
  fun _ _ _ => ⟨fun e => by cases e with | call h₁ h₂ h₃ => exact .call h₁ ((hb _ _ _).mp h₂) h₃,
    fun e => by cases e with | call h₁ h₂ h₃ => exact .call h₁ ((hb _ _ _).mpr h₂) h₃⟩

theorem frame {b b' : Prog isa} (i j : Instr) (hb : ExecEq b b') : ExecEq (.frame i b j) (.frame i b' j) :=
  fun _ _ _ => ⟨fun e => by cases e with | frame h₁ h₂ h₃ => exact .frame h₁ ((hb _ _ _).mp h₂) h₃,
    fun e => by cases e with | frame h₁ h₂ h₃ => exact .frame h₁ ((hb _ _ _).mpr h₂) h₃⟩

theorem loop_of {b b' : Prog isa} {k : Cond} (hb : ∀ s t s', Exec isa b s t s' → Exec isa b' s t s')
    {s s' : State} {t : List Leak} (e : Exec isa (.loop b k) s t s') : Exec isa (.loop b' k) s t s' := by
  generalize hl : (Code.loop b k : Prog isa) = L at e
  induction e with
  | block | seq | iteT | iteF | call | frame | icall | icallNext => cases hl
  | loopExit h₁ h₂ => cases hl; exact .loopExit (hb _ _ _ h₁) h₂
  | loopNext h₁ h₂ _ _ ih => cases hl; exact .loopNext (hb _ _ _ h₁) h₂ (ih rfl)

theorem loop {b b' : Prog isa} (k : Cond) (hb : ExecEq b b') : ExecEq (.loop b k) (.loop b' k) :=
  fun _ _ _ => ⟨loop_of fun _ _ _ => (hb _ _ _).mp, loop_of fun _ _ _ => (hb _ _ _).mpr⟩

/-- Code that has the same runs is verified as it is, and returns without
residue as it does. -/
theorem verifiedScrubbed {c c' : Prog isa} (h : ExecEq c c') {k : Contract isa} {rb : Nat}
    (hv : VerifiedScrubbed target c k rb) : VerifiedScrubbed target c' k rb := by
  obtain ⟨⟨hc, hct, hsat⟩, hr, ha⟩ := hv
  refine ⟨⟨fun s hp => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ => ?_, hsat⟩, ?_, ?_⟩
  · obtain ⟨t, s', e, h₁, h₂⟩ := hc s hp
    exact ⟨t, s', (h _ _ _).mp e, h₁, h₂⟩
  · exact hct _ _ _ _ _ _ p₁ p₂ hp ((h _ _ _).mpr e₁) ((h _ _ _).mpr e₂)
  · exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp ho hu e₁ e₂ =>
      hr s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp ho hu ((h _ _ _).mpr e₁) ((h _ _ _).mpr e₂)
  · exact fun ty f hf hk s t s' hp e => ha ty f hf hk s t s' hp ((h _ _ _).mpr e)

end ExecEq

/-- `codeAt`, with the code after each tail jump the model does not take left out. -/
def codeAtP (reach : Nat → Bool) (j : Nat) : List (String × Prog isa) → Prog isa
  | [] => .block []
  | [(f, c)] => Code.tail (.jmpSym f (reach j)) (bif reach j then c else .block [])
  | (f, c) :: fs =>
    .seq (.block (cmpAddr f)) (.ite .e (Code.tail (.jmpSym f (reach j)) (bif reach j then c else .block []))
      (codeAtP reach (j + 1) fs))

theorem execEq_tail (f : String) (b : Bool) (c : Prog isa) :
    ExecEq (Code.tail (Instr.jmpSym f b : Instr) c) (Code.tail (Instr.jmpSym f b : Instr) (bif b then c else .block [])) := by
  cases b
  · intro s t s'
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    · cases e with
      | seq e₁ _ =>
        rw [Exec.block_iff] at e₁
        simp [execBlock, isa, exec] at e₁
  · exact ExecEq.refl _

theorem execEq_codeAt (reach : Nat → Bool) : ∀ (j : Nat) (fs : List (String × Prog isa)),
    ExecEq (codeAt reach j fs) (codeAtP reach j fs)
  | _, [] => ExecEq.refl _
  | j, [(f, c)] => execEq_tail f (reach j) c
  | j, (f, c) :: g :: gs =>
    ExecEq.seq (ExecEq.refl _) (ExecEq.ite .e (execEq_tail f (reach j) c) (execEq_codeAt reach (j + 1) (g :: gs)))

/-! ## Verified code, with a selector before it -/

/-- A contract that does not read `r10`, `r11` or the flags. -/
structure Insens (K : Contract isa) : Prop where
  pre : ∀ s u, Scr s u → K.pre s → K.pre u
  post : ∀ s u s', Scr s u → K.post u s' → K.post s s'
  pub : ∀ s₁ s₂ u₁ u₂, Scr s₁ u₁ → Scr s₂ u₂ → K.pub s₁ s₂ → K.pub u₁ u₂

/-- `K`, from states whose `r11` holds the address of candidate `k` of `fs`
and of no candidate before it. -/
def _root_.VG.Contract.sel (K : Contract isa) (fs : List (String × Prog isa)) (k : Nat) : Contract isa :=
  { K with pre := fun s => K.pre s ∧ Hyp fs k s }

/-- Code verified against a contract that does not read `r10` or the flags
is verified, with a selector that jumps to it before it, against the
contract with `Hyp`. -/
theorem _root_.VG.X86_64.Verified.select {reach : Nat → Bool} {j k : Nat} {fs : List (String × Prog isa)}
    {n : String} {c : Prog isa} {K : Contract isa} (h : Verified target c K) (hK : Insens K)
    (hk : fs[k]? = some (n, c)) (hr : reach (j + k) = true) (hsat : ∃ s, (K.sel fs k).pre s) :
    Verified target (codeAt reach j fs) (K.sel fs k) := by
  refine ⟨fun s ⟨hp, hh⟩ => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ hp e₁ e₂ => ?_, hsat⟩
  · have hs := scr_selState s fs k
    obtain ⟨t, s', e, ha, hq⟩ := h.1 _ (hK.pre _ _ hs hp)
    exact ⟨_, _, exec_codeAt hk hr hh e, hs.abiPreserved ha, hK.post _ _ _ hs hq⟩
  · have hs₁ := scr_selState s₁ fs k
    have hs₂ := scr_selState s₂ fs k
    obtain ⟨u₁, rfl, f₁⟩ := exec_codeAt_inv hk h₁ e₁
    obtain ⟨u₂, rfl, f₂⟩ := exec_codeAt_inv hk h₂ e₂
    rw [h.2.1 _ _ _ _ _ _ (hK.pre _ _ hs₁ p₁) (hK.pre _ _ hs₂ p₂) (hK.pub _ _ _ _ hs₁ hs₂ hp) f₁ f₂]

/-- A calling convention that reads nothing `Scr` changes. -/
structure AbiInsens (A : Abi isa) : Prop where
  args : ∀ ws vals, A.args ws = some vals → ∀ s u, Scr s u → vals u = vals s
  argArea : ∀ ws s u, Scr s u → A.argArea ws u = A.argArea ws s
  reserved : ∀ n s u, Scr s u → A.reserved n u = A.reserved n s
  wf : ∀ ws n s u, Scr s u → A.wf ws n u = A.wf ws n s
  pub : ∀ s₁ s₂ u₁ u₂, Scr s₁ u₁ → Scr s₂ u₂ → A.pub u₁ u₂ = A.pub s₁ s₂
  mem : ∀ s u, Scr s u → A.mem u = A.mem s
  rd : ∀ s u, Scr s u → A.rd u = A.rd s
  wr : ∀ s u, Scr s u → A.wr u = A.wr s

/-- The System V convention reads neither `r10` nor the flags. -/
theorem abiInsens : AbiInsens abi where
  args ws vals h s u hs := by
    have hr : ∀ r ∈ argRegs, u.gpr r = s.gpr r := fun r hr =>
      hs.gpr (by intro e; subst e; simp [argRegs] at hr) (by intro e; subst e; simp [argRegs] at hr)
    have hk : ∀ i, stackArg u i = stackArg s i := fun i => by
      simp only [stackArg, stackArgAddr, hs.mem, hs.rsp]
    simp only [abi] at h
    split at h <;> cases h
    · exact List.map_congr_left fun r h => hr r (List.mem_of_mem_take h)
    · show List.map u.gpr argRegs ++ _ = _
      rw [List.map_congr_left fun r h => hr r h, funext hk]
  argArea ws s u hs := by simp only [abi, stackArgAddr, hs.rsp]
  reserved n s u hs := by simp only [abi, hs.rsp]
  wf ws n s u hs := by simp only [abi, hs.rsp]
  pub s₁ s₂ u₁ u₂ h₁ h₂ := by simp only [abi, h₁.rsp, h₂.rsp, h₁.mxcsr, h₂.mxcsr]
  mem s u hs := hs.mem
  rd s u hs := hs.rd
  wr s u hs := hs.wr

/-- A contract of a signature, under a calling convention that reads neither
`r10` nor the flags, reads neither. -/
theorem Insens.sig {A : Abi isa} (hA : AbiInsens A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} :
    Insens (sig.contract A pre post wa stack leak) := by
  refine ⟨fun s u h hp => ?_, fun s u s' h hp => ?_, fun s₁ s₂ u₁ u₂ h₁ h₂ hp => ?_⟩ <;>
    simp only [Sig.contract] at hp ⊢ <;>
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) <;> simp only [e] at hp ⊢
  all_goals rename_i vals
  · rw [hA.args _ _ e s u h, hA.mem s u h, hA.wf _ _ s u h, hA.rd s u h, hA.wr s u h, hA.argArea _ s u h,
      hA.reserved _ s u h]
    exact hp
  · rw [← hA.args _ _ e s u h, ← hA.mem s u h]; exact hp
  · rw [hA.args _ _ e s₁ u₁ h₁, hA.args _ _ e s₂ u₂ h₂, hA.mem s₁ u₁ h₁, hA.mem s₂ u₂ h₂,
      hA.pub s₁ s₂ u₁ u₂ h₁ h₂]
    exact hp

/-- The state `prefixed`'s comparisons leave, from `s`. -/
abbrev preState (n : String) (fs : List (String × Prog isa)) (k : Nat) (s : State) : State :=
  selState (s.setReg .r11 (s.syms n)) fs k

theorem scr_preState (n : String) (fs : List (String × Prog isa)) (k : Nat) (s : State) :
    Scr s (preState n fs k s) :=
  (Scr.setReg11 s _).trans (scr_selState _ fs k)

/-- Every run of `prefixed` is one of its code from `preState`, with the same leakage. -/
theorem exec_prefixed_iff {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa} {s s' : State}
    {t : List Leak} : Exec isa (prefixed n fs k c) s t s' ↔ Exec isa c (preState n fs k s) t s' := by
  refine ⟨fun e => ?_, fun e => .seq (t₁ := []) (.block (execBlock_prefixed s n fs k)) e⟩
  cases e with
  | seq a b =>
    rw [Exec.block_iff, execBlock_prefixed, Option.some.injEq, Prod.mk.injEq] at a
    obtain ⟨rfl, rfl⟩ := a
    exact b

/-- Correctness of `prefixed`, from its code's, against a contract that reads
neither `r10`, `r11` nor the flags. -/
theorem correct_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa}
    {K : Contract isa} (hK : Insens K)
    (h : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s') :
    ∀ s, K.pre s → ∃ t s', Exec isa (prefixed n fs k c) s t s' ∧ abiPreserved s s' ∧ K.post s s' := by
  intro s hp
  have hs := scr_preState n fs k s
  obtain ⟨t, s', e, ha, hq⟩ := h _ (hK.pre _ _ hs hp)
  exact ⟨_, _, exec_prefixed_iff.mpr e, hs.abiPreserved ha, hK.post _ _ _ hs hq⟩

/-- Constant time of `prefixed`, from its code's. -/
theorem ct_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa}
    {K : Contract isa} (hK : Insens K) (h : ConstantTime isa K.pre K.pub c) :
    ConstantTime isa K.pre K.pub (prefixed n fs k c) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂
  have hs₁ := scr_preState n fs k s₁
  have hs₂ := scr_preState n fs k s₂
  exact h _ _ _ _ _ _ (hK.pre _ _ hs₁ p₁) (hK.pre _ _ hs₂ p₂) (hK.pub _ _ _ _ hs₁ hs₂ hp)
    (exec_prefixed_iff.mp e₁) (exec_prefixed_iff.mp e₂)

/-- Two runs of `prefixed` from states of a contract that reads neither `r10`,
`r11` nor the flags are two runs of its code: what holds of the code's holds
of it. -/
theorem relCT_prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa}
    {K : Contract isa} (hK : Insens K) {Q : State → State → Prop}
    (h : RelCT isa (fun s₁ s₂ => K.pre s₁ ∧ K.pre s₂ ∧ K.pub s₁ s₂) c Q) :
    RelCT isa (fun s₁ s₂ => K.pre s₁ ∧ K.pre s₂ ∧ K.pub s₁ s₂) (prefixed n fs k c) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨p₁, p₂, hp⟩ e₁ e₂
  have hs₁ := scr_preState n fs k s₁
  have hs₂ := scr_preState n fs k s₂
  exact h _ _ _ _ _ _ ⟨hK.pre _ _ hs₁ p₁, hK.pre _ _ hs₂ p₂, hK.pub _ _ _ _ hs₁ hs₂ hp⟩
    (exec_prefixed_iff.mp e₁) (exec_prefixed_iff.mp e₂)

/-- Code verified against a contract that does not read `r10`, `r11` or the
flags is verified against it with the comparisons of a selector before it:
`prefixed`, which proofs of its callers run in place of a call through the
selector. -/
theorem _root_.VG.X86_64.Verified.prefixed {n : String} {fs : List (String × Prog isa)} {k : Nat} {c : Prog isa}
    {K : Contract isa} (h : Verified target c K) (hK : Insens K) : Verified target (prefixed n fs k c) K :=
  ⟨correct_prefixed hK h.1, ct_prefixed hK h.2.1, h.2.2⟩

end VG.X86_64.Select
