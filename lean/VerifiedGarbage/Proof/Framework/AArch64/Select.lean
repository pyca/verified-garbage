module

public import VerifiedGarbage.Impl.Select.AArch64
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Calls through selectors (AArch64)

A call of a selector (`Impl.Select.AArch64.selCall`) of the functions
`pre ++ (sel, b) :: post`, from a state where the selector loads `sel`'s
address (`Loc`), apart from those of the functions before it, runs as the
call of `sel` (`Exec.selCall_iff`): it loads the address, compares the address with each of `pre`'s,
leaking a branch not taken for each, takes the branch to `sel`'s tail jump
(if `post` is not empty), and runs `b` from the state the tail jump leaves.
That is the state the call of `sel` itself enters it in, from `s.dropSel`:
`s` with the three unknowns the tail jump's veneer takes (`tailJmp`) dropped
(`call_dropSel`), after the one the call stores as the return address. So
what a proof knows of the call of `sel` from any state (whose unknowns a
contract never constrains) it knows of the call through the selector
(`WP.selCall`, `RelCT.selCall`): the analogue for selectors of
`WP.icalls_of_call` and `RelCT.icalls_of_call`.

The selector loads the address from where its callers leave it, which the
call does not change (`execBlock_load_lane`, `execBlock_load_slot`).
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Select.AArch64

/-- A tail jump's veneer leaves what it leaves whatever `x16` held. -/
theorem tailJmp_write_x16 (s : State) (sz : Size) (v : BitVec sz.bits) :
    tailJmp (s.write sz .x16 v) = tailJmp s := by
  simp only [tailJmp, State.write]
  congr 1
  funext r
  by_cases h : r = .x16 <;> simp [h]

/-- `s` with the three unknowns after the first dropped: the state from
which the call of a function enters it as the call of a selector, then its
tail jump, does (`call_dropSel`). -/
def State.dropSel (s : State) : State :=
  { s with unknowns := fun n => if n = 0 then s.unknowns 0 else s.unknowns (n + 3) }

@[simp] theorem State.dropSel_gpr (s : State) : s.dropSel.gpr = s.gpr := rfl
@[simp] theorem State.dropSel_v (s : State) : s.dropSel.v = s.v := rfl
@[simp] theorem State.dropSel_mem (s : State) : s.dropSel.mem = s.mem := rfl
@[simp] theorem State.dropSel_rd (s : State) : s.dropSel.rd = s.rd := rfl
@[simp] theorem State.dropSel_wr (s : State) : s.dropSel.wr = s.wr := rfl
@[simp] theorem State.dropSel_sp (s : State) : s.dropSel.sp = s.sp := rfl
@[simp] theorem State.dropSel_syms (s : State) : s.dropSel.syms = s.syms := rfl
@[simp] theorem State.dropSel_dit (s : State) : s.dropSel.dit = s.dit := rfl
@[simp] theorem State.dropSel_c (s : State) : s.dropSel.c = s.c := rfl
@[simp] theorem State.dropSel_nf (s : State) : s.dropSel.nf = s.nf := rfl
@[simp] theorem State.dropSel_zf (s : State) : s.dropSel.zf = s.zf := rfl
@[simp] theorem State.dropSel_vf (s : State) : s.dropSel.vf = s.vf := rfl

/-- A tail jump's veneer leaves what it leaves whatever `x17` held. -/
theorem tailJmp_write_x17 (s : State) (sz : Size) (v : BitVec sz.bits) :
    tailJmp (s.write sz .x17 v) = tailJmp s := by
  simp only [tailJmp, State.write]
  congr 1
  funext r
  by_cases h : r = .x17 <;> simp [h]

/-- The call of a function from `s.dropSel` enters it in the state the call
of a selector from `s`, then its tail jump, does. -/
theorem call_dropSel (s : State) : call s.dropSel = (call s).map tailJmp := by
  simp only [call, State.dropSel, tailJmp, Option.map_some, Option.some.injEq]
  congr 1
  funext r
  by_cases h30 : r = .x30 <;> by_cases h16 : r = .x16 <;> by_cases h17 : r = .x17 <;> simp_all

/-- The comparison of the address in `x16` with `n`'s leaves their
difference in `x17`. -/
theorem execBlock_cmpTo (n : String) (s : State) :
    execBlock isa (cmpTo n) s =
      some ((s.write .x .x17 (s.syms n)).write .x .x17 (s.gpr .x16 - s.syms n), []) := by
  simp [cmpTo, execBlock, isa, reduceExec, addrs, State.read, State.write]

/-- The leaks of a selector's run reaching the function after `k` others, of
which there are more iff `more`. -/
def selTrace (k : Nat) (more : Bool) : List Leak :=
  List.replicate k (.branch false) ++ if more then [.branch true] else []

/-- A tail jump the model takes runs the function's code from the state its
veneer leaves. -/
theorem Exec.jumpTo_iff {sel : String} {b : Prog isa} {s s' : State} {t : List Leak} :
    Exec isa (jumpTo sel sel b) s t s' ↔ Exec isa b (tailJmp s) t s' := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      rw [Exec.block_iff] at h₁
      simp [execBlock, isa, reduceExec, addrs] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      exact h₂
  · intro h
    have := Exec.seq (Exec.block (M := isa) (is := [.bSym sel (sel == sel)]) (s := s) (s' := tailJmp s) (t := [])
      (by simp [execBlock, isa, reduceExec, addrs])) h
    simpa [jumpTo, Code.tail] using this

/-- The two parts of a sequence's run. -/
theorem Exec.seq_invA {a b : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa (.seq a b) s t s') :
    ∃ t₁ t₂ m, Exec isa a s t₁ m ∧ Exec isa b m t₂ s' ∧ t = t₁ ++ t₂ := by
  cases h with
  | seq h₁ h₂ => exact ⟨_, _, _, h₁, h₂, rfl⟩

/-- The branch of an `ite`'s run. -/
theorem Exec.ite_invA {k : Cond} {th el : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa (.ite k th el) s t s') :
    (∃ t', isa.eval k s = some true ∧ Exec isa th s t' s' ∧ t = .branch true :: t') ∨
      (∃ t', isa.eval k s = some false ∧ Exec isa el s t' s' ∧ t = .branch false :: t') := by
  cases h with
  | iteT hc h => exact .inl ⟨_, hc, h, rfl⟩
  | iteF hc h => exact .inr ⟨_, hc, h, rfl⟩

/-- **A selector's comparisons**: from a state where `x16` holds `sel`'s address,
apart from each of `pre`'s, the run of `sel`'s code from the state the tail
jump leaves, after a branch not taken for each of `pre` and the branch to
`sel`'s tail jump, if there are functions after it. -/
theorem Exec.selectChain_iff {sel : String} {b : Prog isa}
    {post : List (String × Prog isa)} :
    ∀ (pre : List (String × Prog isa)) {s s' : State} {t : List Leak}, s.gpr .x16 = s.syms sel →
      (∀ p ∈ pre, s.syms p.1 ≠ s.syms sel) →
      (Exec isa (selectChain sel (pre ++ (sel, b) :: post)) s t s' ↔
        ∃ tb, Exec isa b (tailJmp s) tb s' ∧ t = selTrace pre.length (!post.isEmpty) ++ tb)
  | [], s, s', t, hs, _ => by
    cases post with
    | nil =>
      simp only [List.nil_append, selectChain, Exec.jumpTo_iff, selTrace, List.length_nil,
        List.replicate_zero, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.nil_append]
      exact ⟨fun h => ⟨t, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
    | cons c cs =>
      simp only [List.nil_append, selectChain, selTrace, List.length_nil, List.replicate_zero,
        List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.nil_append]
      constructor
      · intro h
        obtain ⟨t₁, t₂, m, h₁, h₂, rfl⟩ := Exec.seq_invA h
        rw [Exec.block_iff, execBlock_cmpTo] at h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
        rcases Exec.ite_invA h₂ with ⟨t', -, hj, rfl⟩ | ⟨t', hc, -, -⟩
        · exact ⟨_, by rwa [Exec.jumpTo_iff, tailJmp_write_x17, tailJmp_write_x17] at hj, rfl⟩
        · simp [eval, State.read, State.write, hs] at hc
      · rintro ⟨tb, h, rfl⟩
        refine Exec.seq (t₁ := []) (Exec.block (execBlock_cmpTo _ _)) (Exec.iteT ?_ ?_)
        · simp [eval, State.read, State.write, hs]
        · rwa [Exec.jumpTo_iff, tailJmp_write_x17, tailJmp_write_x17]
  | p :: pre, s, s', t, hs, hp => by
    obtain ⟨n, bn⟩ := p
    have hne : s.gpr .x16 - s.syms n ≠ 0 := by
      rw [hs]; intro h
      have h' := congrArg (· + s.syms n) h
      simp only [BitVec.sub_add_cancel] at h'
      exact hp _ (List.mem_cons_self ..) (by simpa using h'.symm)
    generalize hs₁ : (s.write .x .x17 (s.syms n)).write .x .x17 (s.gpr .x16 - s.syms n) = s₁
    have g₁ : s₁.gpr .x16 = s₁.syms sel := by
      rw [← hs₁]; simp [State.write, hs]
    have y₁ : s₁.syms = s.syms := by rw [← hs₁]; rfl
    have ih := fun t => Exec.selectChain_iff (b := b) (post := post) pre (s := s₁) (s' := s') (t := t) g₁
      (fun q (hq : q ∈ pre) => by rw [y₁]; exact hp q (List.mem_cons_of_mem _ hq))
    have hl : ∃ c cs, pre ++ (sel, b) :: post = c :: cs := by
      cases pre <;> exact ⟨_, _, rfl⟩
    obtain ⟨c, cs, hl⟩ := hl
    simp only [List.cons_append, hl, selectChain]
    rw [hl] at ih
    constructor
    · intro h
      obtain ⟨t₁, t₂, m, h₁, h₂, rfl⟩ := Exec.seq_invA h
      rw [Exec.block_iff, execBlock_cmpTo, hs₁] at h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
      rcases Exec.ite_invA h₂ with ⟨t', hc, -, -⟩ | ⟨t', -, hj, rfl⟩
      · rw [← hs₁] at hc; simp [eval, State.read, State.write] at hc; exact absurd (by rw [hc]; simp) hne
      · obtain ⟨tb, hb, rfl⟩ := (ih _).mp hj
        refine ⟨tb, ?_, by simp [selTrace, List.replicate_succ]⟩
        rwa [← hs₁, tailJmp_write_x17, tailJmp_write_x17] at hb
    · rintro ⟨tb, h, rfl⟩
      refine Exec.seq (t₁ := []) (Exec.block (by rw [execBlock_cmpTo, hs₁])) ?_
      refine Exec.iteF ?_ ((ih _).mpr ⟨tb, ?_, rfl⟩)
      · rw [← hs₁]; simp only [eval, State.read, State.write]; simpa using hne
      · rwa [← hs₁, tailJmp_write_x17, tailJmp_write_x17]


/-- A call's run: its function's from the state the call enters it in, with
nothing more leaked (AArch64's calls and returns leak no address). -/
theorem Exec.call_iffA {n : String} {b : Prog isa} {s s' : State} {t : List Leak} :
    Exec isa (.call n b) s t s' ↔ ∃ s₂, Exec isa b s.callEntry t s₂ ∧ ret s.callEntry s₂ = some s' := by
  constructor
  · intro h
    cases h with
    | call hc hb hr =>
      have e : some s.callEntry = _ := hc
      cases e
      simpa [isa] using ⟨_, hb, hr⟩
  · rintro ⟨s₂, hb, hr⟩
    simpa [isa] using Exec.call (M := isa) (name := n) (call_callEntry s) hb hr

/-- **A selector's run**: the load of the address, then its comparisons. -/
theorem Exec.selectCode_iff {loc : Loc} {sel : String} {b : Prog isa} {pre post : List (String × Prog isa)}
    {s s' : State} {t tl : List Leak} (hl : execBlock isa [loc.load] s = some (s.write .x .x16 (s.syms sel), tl))
    (hp : ∀ p ∈ pre, s.syms p.1 ≠ s.syms sel) :
    Exec isa (selectCode loc sel (pre ++ (sel, b) :: post)) s t s' ↔
      ∃ tb, Exec isa b (tailJmp s) tb s' ∧ t = tl ++ (selTrace pre.length (!post.isEmpty) ++ tb) := by
  have g : (s.write .x .x16 (s.syms sel)).gpr .x16 = (s.write .x .x16 (s.syms sel)).syms sel := by
    simp [State.write]
  have hc := fun t => Exec.selectChain_iff (b := b) (post := post) pre (s := s.write .x .x16 (s.syms sel))
    (s' := s') (t := t) g hp
  constructor
  · intro h
    obtain ⟨t₁, t₂, m, h₁, h₂, rfl⟩ := Exec.seq_invA h
    rw [Exec.block_iff, hl] at h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
    obtain ⟨tb, hb, rfl⟩ := (hc _).mp h₂
    exact ⟨tb, by rwa [tailJmp_write_x16] at hb, rfl⟩
  · rintro ⟨tb, hb, rfl⟩
    exact .seq (.block hl) ((hc _).mpr ⟨tb, by rwa [tailJmp_write_x16], rfl⟩)

/-- The load of the address from the low half of `v`, which holds `n`'s. -/
theorem execBlock_load_lane {v : VReg} {n : String} {s : State} (h : (s.v v).extractLsb' 0 64 = s.syms n) :
    execBlock isa [(Loc.lane v).load] s = some (s.write .x .x16 (s.syms n), []) := by
  simp [Loc.load, execBlock, isa, reduceExec, addrs, Size.bits, h]

/-- The load of the address from the doubleword at `sp + off`, which holds
`n`'s. -/
theorem execBlock_load_slot {off : Nat} {n : String} {s : State} (ho : off % 8 = 0 ∧ off < 32768)
    (h : s.load (s.sp + BitVec.ofNat 64 off) 8 = some (s.syms n)) :
    execBlock isa [(Loc.slot off).load] s =
      some (s.write .x .x16 (s.syms n), [.addr (s.sp + BitVec.ofNat 64 off)]) := by
  simp [Loc.load, execBlock, isa, reduceExec, addrs, ho, h]

/-- The return from a function a tail jump reached checks the link register,
which the tail jump keeps. -/
theorem ret_tailJmp (s₁ s₂ : State) : ret (tailJmp s₁) s₂ = ret s₁ s₂ := by
  simp [ret, tailJmp]

/-- **A call through a selector runs as the call of the function whose
address it is given**, from `s.dropSel`, after the selector's load and
branches. -/
theorem Exec.selCall_iff {name : String} {loc : Loc} {sel : String} {b : Prog isa}
    {pre post : List (String × Prog isa)} {s s' : State} {t tl : List Leak}
    (hl : execBlock isa [loc.load] s.callEntry = some (s.callEntry.write .x .x16 (s.syms sel), tl))
    (hp : ∀ p ∈ pre, s.syms p.1 ≠ s.syms sel) :
    Exec isa (selCall name loc sel (pre ++ (sel, b) :: post)) s t s' ↔
      ∃ tb, Exec isa (.call sel b) s.dropSel tb s' ∧ t = tl ++ (selTrace pre.length (!post.isEmpty) ++ tb) := by
  obtain ⟨s₁, hc⟩ : ∃ s₁, call s = some s₁ := ⟨_, rfl⟩
  have hd : call s.dropSel = some (tailJmp s₁) := by rw [call_dropSel, hc]; rfl
  have e₁ : s.callEntry = s₁ := Option.some.inj hc
  have e₂ : s.dropSel.callEntry = tailJmp s₁ := Option.some.inj hd
  have hsel := fun t s₂ => Exec.selectCode_iff (s := s.callEntry) (s' := s₂) (t := t) (b := b) (post := post)
    (pre := pre) hl hp
  rw [selCall, Exec.call_iffA]
  rw [e₁] at hsel ⊢
  constructor
  · rintro ⟨s₂, hb, hr⟩
    obtain ⟨tb, hb', rfl⟩ := (hsel _ _).mp hb
    exact ⟨tb, Exec.call_iffA.mpr ⟨s₂, by rw [e₂]; exact hb', by rw [e₂, ret_tailJmp]; exact hr⟩, rfl⟩
  · rintro ⟨tb, h, rfl⟩
    obtain ⟨s₂, hb, hr⟩ := Exec.call_iffA.mp h
    rw [e₂] at hb hr
    exact ⟨s₂, (hsel _ _).mpr ⟨tb, hb, rfl⟩, by rw [← ret_tailJmp]; exact hr⟩

/-- What the call of `sel` from `s.dropSel` reaches, the call through the
selector from `s` does. -/
theorem WP.selCall {name : String} {loc : Loc} {sel : String} {b : Prog isa}
    {pre post : List (String × Prog isa)} {s : State} {tl : List Leak} {Q : State → Prop}
    (hl : execBlock isa [loc.load] s.callEntry = some (s.callEntry.write .x .x16 (s.syms sel), tl))
    (hp : ∀ p ∈ pre, s.syms p.1 ≠ s.syms sel) (h : WP isa (.call sel b) s.dropSel Q) :
    WP isa (selCall name loc sel (pre ++ (sel, b) :: post)) s Q := by
  obtain ⟨t, s', e, hq⟩ := h
  exact ⟨_, s', (Exec.selCall_iff hl hp).mpr ⟨t, e, rfl⟩, hq⟩

/-- Two runs of a call through a selector, from states where it loads
`sel`'s address, apart from each of `pre`'s, with the same leaks, leak the
same, and end related, where two runs of the call of `sel` from the states
with the selector's unknowns dropped do. -/
theorem RelCT.selCall {name : String} {loc : Loc} {sel : String} {b : Prog isa}
    {pre post : List (String × Prog isa)} {P P' Q : State → State → Prop}
    (h : RelCT isa P' (.call sel b) Q) (hP : ∀ s₁ s₂, P s₁ s₂ → P' s₁.dropSel s₂.dropSel)
    (hs : ∀ s₁ s₂, P s₁ s₂ → ∃ tl,
      (execBlock isa [loc.load] s₁.callEntry = some (s₁.callEntry.write .x .x16 (s₁.syms sel), tl) ∧
        ∀ p ∈ pre, s₁.syms p.1 ≠ s₁.syms sel) ∧
      (execBlock isa [loc.load] s₂.callEntry = some (s₂.callEntry.write .x .x16 (s₂.syms sel), tl) ∧
        ∀ p ∈ pre, s₂.syms p.1 ≠ s₂.syms sel)) :
    RelCT isa P (selCall name loc sel (pre ++ (sel, b) :: post)) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨tl, ⟨a₁, b₁⟩, a₂, b₂⟩ := hs _ _ hp
  obtain ⟨u₁, f₁, rfl⟩ := (Exec.selCall_iff a₁ b₁).mp e₁
  obtain ⟨u₂, f₂, rfl⟩ := (Exec.selCall_iff a₂ b₂).mp e₂
  obtain ⟨rfl, hq⟩ := h _ _ _ _ _ _ (hP _ _ hp) f₁ f₂
  exact ⟨rfl, hq⟩

/-! ## Analysing only the functions a call reaches

Every call of a selector has the code of each of its functions, as the
body of a tail jump the model takes only for the one the call reaches. An
analysis of the caller's code would analyse each of them; `Code.dropUntaken`
leaves out the body of every tail jump the model does not take, whose run
faults, so that every run of the code is one of it (`Exec.dropUntaken`), and
what an analysis proves of the runs of `Code.dropUntaken c` holds of those
of `c` (`RelCT.of_dropUntaken`). -/

/-- The tail jump the model does not take, alone in its block. -/
def Code.isUntaken : Prog isa → Bool
  | .block [.bSym _ false] => true
  | _ => false

/-- `c` without the bodies of the tail jumps the model does not take. -/
def Code.dropUntaken : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => bif Code.isUntaken a then a else .seq (Code.dropUntaken a) (Code.dropUntaken b)
  | .ite cd t e => .ite cd (Code.dropUntaken t) (Code.dropUntaken e)
  | .loop b cd => .loop (Code.dropUntaken b) cd
  | .call n b => .call n (Code.dropUntaken b)
  | .frame i b j => .frame i (Code.dropUntaken b) j
  | .icall i n b nx => .icall i n b nx

theorem Code.not_exec_untaken {a : Prog isa} (h : Code.isUntaken a = true) {s s' : State} {t : List Leak} :
    ¬Exec isa a s t s' := by
  intro e
  unfold Code.isUntaken at h
  split at h
  · rw [Exec.block_iff] at e; simp [execBlock, isa, reduceExec] at e
  · cases h

/-- **Every run of code is one of it without the bodies of the tail jumps the
model does not take**, which no run reaches. -/
theorem Exec.dropUntaken {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s') :
    Exec isa (Code.dropUntaken c) s t s' := by
  induction e with
  | block h => exact .block h
  | @seq a b _ _ _ _ _ e₁ e₂ ih₁ ih₂ =>
    cases hu : Code.isUntaken a
    · simp only [Code.dropUntaken, hu]; exact .seq ih₁ ih₂
    · exact absurd e₁ (Code.not_exec_untaken hu)
  | iteT hc _ ih => exact .iteT hc ih
  | iteF hc _ ih => exact .iteF hc ih
  | loopExit _ hc ih => exact .loopExit ih hc
  | loopNext _ hc _ ih₁ ih₂ => exact .loopNext ih₁ hc ih₂
  | call hc _ hr ih => exact .call hc ih hr
  | frame hp _ hq ih => exact .frame hp ih hq
  | icall h₁ h₂ e h₃ _ => exact .icall h₁ h₂ e h₃
  | icallNext h₁ h₂ e _ => exact .icallNext h₁ h₂ e

/-- **Every run of code without the bodies of the tail jumps the model does
not take is one of the code**: a jump left alone in its block faults, so a
run never reaches what was dropped. -/
theorem Exec.of_dropUntaken : ∀ {c : Prog isa} {s s' : State} {t : List Leak},
    Exec isa (Code.dropUntaken c) s t s' → Exec isa c s t s'
  | .block _, _, _, _, e => e
  | .seq a b, _, _, _, e => by
    cases hu : Code.isUntaken a
    · simp only [Code.dropUntaken, hu] at e
      cases e with
      | seq e₁ e₂ => exact .seq (Exec.of_dropUntaken e₁) (Exec.of_dropUntaken e₂)
    · simp only [Code.dropUntaken, hu] at e
      exact absurd e (Code.not_exec_untaken hu)
  | .ite _ _ _, _, _, _, e => by
    cases e with
    | iteT h e => exact .iteT h (Exec.of_dropUntaken e)
    | iteF h e => exact .iteF h (Exec.of_dropUntaken e)
  | .loop b cd, s, s', t, e => by
    change Exec isa (.loop (Code.dropUntaken b) cd) s t s' at e
    generalize hK : (Code.loop (Code.dropUntaken b) cd : Prog isa) = K at e
    induction e with
    | loopExit f h => cases hK; exact .loopExit (Exec.of_dropUntaken f) h
    | loopNext f h _ _ ihr => cases hK; exact .loopNext (Exec.of_dropUntaken f) h (ihr rfl)
    | _ => cases hK
  | .call _ _, _, _, _, e => by
    cases e with
    | call hc e hr => exact .call hc (Exec.of_dropUntaken e) hr
  | .frame _ _ _, _, _, _, e => by
    cases e with
    | frame hp e hq => exact .frame hp (Exec.of_dropUntaken e) hq
  | .icall .., _, _, _, e => e

/-- Code runs as it does without the bodies of the tail jumps the model does
not take: what holds of the runs of one holds of the other's, correctness
(a run exists) as well as constant time. -/
theorem Exec.dropUntaken_iff {c : Prog isa} {s s' : State} {t : List Leak} :
    Exec isa (Code.dropUntaken c) s t s' ↔ Exec isa c s t s' :=
  ⟨Exec.of_dropUntaken, Exec.dropUntaken⟩

/-- What two runs of code without the bodies of the tail jumps the model does
not take leak, and end in, two runs of the code do. -/
theorem RelCT.of_dropUntaken {P Q : State → State → Prop} {c : Prog isa}
    (h : RelCT isa P (Code.dropUntaken c) Q) : RelCT isa P c Q :=
  fun _ _ _ _ _ _ hp e₁ e₂ => h _ _ _ _ _ _ hp (Exec.dropUntaken e₁) (Exec.dropUntaken e₂)

end VG.AArch64
