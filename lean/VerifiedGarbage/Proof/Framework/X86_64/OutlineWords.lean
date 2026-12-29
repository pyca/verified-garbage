module

public import VerifiedGarbage.Impl.Outline.X86_64.Words
public import VerifiedGarbage.Proof.Framework.X86_64.Outline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.EveryInstr

/-!
# Shared copies, selections and fixed code run as what they replace (x86-64)

`copy_ok`, `sel_ok` and `fixed_ok`: the functions of
`Impl/Outline/X86_64/Words.lean` run as the code their `site` recognizes, but
for the registers of their arguments (`Shared.Ok`). The addresses are the same,
with the offsets in index registers (`execBlock_sim`).
-/

@[expose] public section

namespace VG.Proof.Outline.X86_64

open VG VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- `s` with the values of `K` in its registers. -/
def setAll : List (Reg × BitVec 64) → State → State
  | [], s => s
  | (q, x) :: K, s => setAll K (s.setReg q x)

theorem eqv_setAll : ∀ (K : List (Reg × BitVec 64)) (s : State), Eqv (K.map (·.1)) s (setAll K s)
  | [], _ => rfl
  | (_, x) :: K, s => ⟨x, eqv_setAll K (s.setReg _ x)⟩

theorem exec_setAll {i : Instr} : ∀ {K : List (Reg × BitVec 64)},
    (K.all fun p => i.regFree p.1 && !i.implicit p.1) = true → ∀ s : State,
    exec i (setAll K s) = (exec i s).map (setAll K) ∧ addrs i (setAll K s) = addrs i s
  | [], _, s => by simp [setAll]
  | (q, x) :: K, h, s => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h₁, h₂⟩, h⟩ := h
    have := exec_setAll (K := K) (by simpa using h) (s.setReg q x)
    refine ⟨?_, this.2.trans (addrs_setQ h₁)⟩
    simp only [setAll]
    rw [this.1, exec_setFree h₂ h₁, Option.map_map]; rfl

theorem execBlock_cons_eq (i : Instr) (l : List Instr) (s : State) : execBlock isa (i :: l) s =
    (exec i s).bind fun s₁ => (execBlock isa l s₁).map fun p => (p.1, (addrs i s).map Leak.addr ++ p.2) := by
  simp only [execBlock]
  cases exec i s <;> rfl

/-- What relates instruction `j` from `F s` to `i` from `s`. -/
def Sim (F : State → State) (i j : Instr) : Prop := ∀ s, exec j (F s) = (exec i s).map F ∧ addrs j (F s) = addrs i s

/-- Two blocks whose instructions correspond one to one, from states that `F` relates. -/
theorem execBlock_sim {F : State → State} {l l' : List Instr} (h : List.Forall₂ (Sim F) l l') :
    ∀ s, execBlock isa l' (F s) = (execBlock isa l s).map fun p => (F p.1, p.2) := by
  induction h with
  | nil => intro s; rfl
  | cons h _ ih =>
    intro s
    rw [execBlock_cons_eq, execBlock_cons_eq, (h s).1, (h s).2]
    cases exec _ s with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih s₁, Option.map_map, Option.map_map]; rfl

theorem sim_refl {F : State → State} : ∀ {l : List Instr}, (∀ i ∈ l, Sim F i i) → List.Forall₂ (Sim F) l l
  | [], _ => .nil
  | i :: _, h => .cons (h i List.mem_cons_self) (sim_refl fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem execBlock_setAll {K : List (Reg × BitVec 64)} {l : List Instr}
    (h : (l.all fun i => K.all fun p => i.regFree p.1 && !i.implicit p.1) = true) {s s' : State} {t : List Leak}
    (he : execBlock isa l s = some (s', t)) : execBlock isa l (setAll K s) = some (setAll K s', t) := by
  rw [execBlock_sim (F := setAll K) (l := l) (l' := l), he]
  · rfl
  · exact sim_refl fun i hi => exec_setAll (List.all_eq_true.mp h i hi)

theorem execBlock_cons_of {i : Instr} {l : List Instr} {s s₁ s' : State} {t : List Leak} (h : exec i s = some s₁)
    (ha : addrs i s = []) (hl : execBlock isa l s₁ = some (s', t)) : execBlock isa (i :: l) s = some (s', t) := by
  rw [execBlock_cons_eq, h, ha, Option.bind_some, hl]; rfl

/-- An instruction free of the registers `K` corresponds to itself. -/
theorem sim_free {K : List (Reg × BitVec 64)} {i : Instr}
    (h : (K.all fun p => i.regFree p.1 && !i.implicit p.1) = true) : Sim (setAll K) i i := fun s => exec_setAll h s

/-- A load through another operand of the same address. -/
theorem sim_load {K : List (Reg × BitVec 64)} {r : Reg} {m m' : MemOp}
    (hf : (K.all fun p => (Instr.mov r (.mem m)).regFree p.1 && !(Instr.mov r (.mem m)).implicit p.1) = true)
    (h : ∀ s, (setAll K s).ea m' = (setAll K s).ea m) : Sim (setAll K) (.mov r (.mem m)) (.mov r (.mem m')) := fun s => by
  rw [← (exec_setAll hf s).1, ← (exec_setAll hf s).2]
  simp only [reduceExec, readSrc, reduceAddrs, srcAddrs, h, and_self]

/-- A store through another operand of the same address. -/
theorem sim_store {K : List (Reg × BitVec 64)} {r : Reg} {m m' : MemOp}
    (hf : (K.all fun p => (Instr.store m r).regFree p.1 && !(Instr.store m r).implicit p.1) = true)
    (h : ∀ s, (setAll K s).ea m' = (setAll K s).ea m) : Sim (setAll K) (.store m r) (.store m' r) := fun s => by
  rw [← (exec_setAll hf s).1, ← (exec_setAll hf s).2]
  simp only [reduceExec, reduceAddrs, h, and_self]

/-- An offset's register. -/
abbrev off (r : Reg) (a : Nat) : Reg × BitVec 64 := (r, (BitVec.ofNat 32 a).setWidth 64)

theorem ea_ix {s : State} {r : Reg} {a d : Nat} (ha : a < 2 ^ 32) (h : s.gpr r = (off r a).2) :
    s.ea (ix r d) = s.ea (sc (a + d)) := by
  simp only [State.ea, ix, sc, h, BitVec.ofInt_natCast, BitVec.mul_one, BitVec.ofNat_add,
    BitVec.add_assoc]
  rw [show (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a from
    BitVec.eq_of_toNat_eq (by simp; omega)]

theorem exec_arg (r : Reg) (a : Nat) (s : State) : exec (arg r a) s = some (s.setReg r (off r a).2) := rfl

/-- The registers can hold the arguments of `copyFn` and `selFn`: they are distinct, and neither uses them itself. -/
def argsOk : List Reg → Bool
  | [] => true
  | r :: rs => r != .rax && r != .rcx && r != .rdx && r != .rdi && !rs.contains r && argsOk rs

/-- `argsOk` but that a copy may use `rcx` and `rdx`. -/
def copyArgsOk (ro ra : Reg) : Bool := ro != .rax && ro != .rdi && ra != .rax && ra != .rdi && ro != ra

private theorem free_load {r t : Reg} (h : r ≠ t) (h' : r ≠ .rdi) (a : Nat) :
    ((Instr.mov t (.mem (sc a))).regFree r && !(Instr.mov t (.mem (sc a))).implicit r) = true := by
  unfold_step Instr.regFree
  simp only [Instr.implicit, Src.noReg, MemOp.noReg, sc, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne,
    ne_eq]
  exact ⟨Ne.symm h, Ne.symm h', nofun⟩

private theorem free_store {r t : Reg} (h : r ≠ t) (h' : r ≠ .rdi) (a : Nat) :
    ((Instr.store (sc a) t).regFree r && !(Instr.store (sc a) t).implicit r) = true := by
  unfold_step Instr.regFree
  simp only [Instr.implicit, MemOp.noReg, sc, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨Ne.symm h', nofun⟩, Ne.symm h⟩

private theorem free_alu {op : AluOp} {r t u : Reg} (h : r ≠ t) (h' : r ≠ u) :
    ((Instr.alu op t (.reg u)).regFree r && !(Instr.alu op t (.reg u)).implicit r) = true := by
  unfold_step Instr.regFree
  simp only [Instr.implicit, Src.noReg, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨Ne.symm h, Ne.symm h'⟩

theorem copy_sim {ro ra : Reg} (hr : copyArgsOk ro ra = true) {o a : Nat} (ho : o < 2 ^ 32) (ha : a < 2 ^ 32) : ∀ n d,
    List.Forall₂ (Sim (setAll [off ro o, off ra a])) (Impl.Weierstrass.X86_64.copy n (o + d) (a + d)) (copyFn ro ra n d)
  | 0, _ => .nil
  | n + 1, d => by
    have hr' := hr
    simp only [copyArgsOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hr'
    obtain ⟨⟨⟨⟨o₁, o₂⟩, a₁⟩, a₂⟩, oa⟩ := hr'
    refine .cons (sim_load ?_ fun s => ea_ix ha ?_) <| .cons (sim_store ?_ fun s => ea_ix ho ?_) (copy_sim hr ho ha n (d + 8))
    · simp only [List.all_cons, List.all_nil, free_load o₁ o₂, free_load a₁ a₂, Bool.and_true]
    · simp [setAll, State.setReg]
    · simp only [List.all_cons, List.all_nil, free_store o₁ o₂, free_store a₁ a₂, Bool.and_true]
    · simp [setAll, State.setReg, oa]

theorem sel_sim {ro ra rb : Reg} (hr : argsOk [ro, ra, rb] = true) {o a b : Nat} (ho : o < 2 ^ 32) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : ∀ n d, List.Forall₂ (Sim (setAll [off ro o, off ra a, off rb b]))
      (Impl.Weierstrass.X86_64.sel n (o + d) (a + d) (b + d)) (selFn ro ra rb n d)
  | 0, _ => .nil
  | n + 1, d => by
    have hr' := hr
    simp only [argsOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hr'
    obtain ⟨⟨⟨⟨⟨o₁, o₂⟩, o₃⟩, o₄⟩, oa, ob⟩, ⟨⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩, ab⟩, ⟨⟨b₁, b₂⟩, b₃⟩, b₄⟩ := hr'
    refine .cons (sim_load ?_ fun s => ea_ix ha ?_) <| .cons (sim_load ?_ fun s => ea_ix hb ?_) <|
      .cons (sim_free ?_) <| .cons (sim_free ?_) <| .cons (sim_free ?_) <|
      .cons (sim_store ?_ fun s => ea_ix ho ?_) (sel_sim hr ho ha hb n (d + 8))
    · simp only [List.all_cons, List.all_nil, free_load o₁ o₄, free_load a₁ a₄, free_load b₁ b₄, Bool.and_true]
    · simp [setAll, State.setReg, ab]
    · simp only [List.all_cons, List.all_nil, free_load o₃ o₄, free_load a₃ a₄, free_load b₃ b₄, Bool.and_true]
    · simp [setAll, State.setReg]
    · simp only [List.all_cons, List.all_nil, free_alu o₃ o₁, free_alu a₃ a₁, free_alu b₃ b₁, Bool.and_true]
    · simp only [List.all_cons, List.all_nil, free_alu o₃ o₂, free_alu a₃ a₂, free_alu b₃ b₂, Bool.and_true]
    · simp only [List.all_cons, List.all_nil, free_alu o₁ o₃, free_alu a₁ a₃, free_alu b₁ b₃, Bool.and_true]
    · simp only [List.all_cons, List.all_nil, free_store o₁ o₄, free_store a₁ a₄, free_store b₁ b₄, Bool.and_true]
    · simp [setAll, State.setReg, oa, ob]

theorem copy_ok {nm : String} {n : Nat} {ro ra : Reg} (hr : copyArgsOk ro ra = true) : (copyShared nm ro ra n).Ok := by
  intro l k args hs s s' t he
  simp only [copyShared, copySite, Bool.cond_eq_ite] at hs
  split at hs
  case isFalse => cases hs
  rename_i hl; clear hl
  split at hs
  case h_2 => cases hs
  rename_i m m' tl
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨ho, ha⟩, hl⟩ := hc
  cases hs
  rw [startsWith_take hl] at he
  refine ⟨_, ?_, eqv_setAll [off ro m'.disp.toNat, off ra m.disp.toNat] s'⟩
  refine execBlock_cons_of (exec_arg _ _ _) rfl <| execBlock_cons_of (exec_arg _ _ _) rfl ?_
  exact (execBlock_sim (copy_sim hr ho ha n 0) s).trans (by rw [Nat.add_zero, Nat.add_zero, he]; rfl)

theorem sel_ok {nm : String} {n : Nat} {ro ra rb : Reg} (hr : argsOk [ro, ra, rb] = true) : (selShared nm ro ra rb n).Ok := by
  intro l k args hs s s' t he
  simp only [selShared, selSite, Bool.cond_eq_ite] at hs
  split at hs
  case isFalse => cases hs
  rename_i hl; clear hl
  split at hs
  case h_2 => cases hs
  rename_i m m' _ _ _ m'' tl
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ho, ha⟩, hb⟩, hl⟩ := hc
  cases hs
  rw [startsWith_take hl] at he
  refine ⟨_, ?_, eqv_setAll [off ro m''.disp.toNat, off ra m.disp.toNat, off rb m'.disp.toNat] s'⟩
  refine execBlock_cons_of (exec_arg _ _ _) rfl <| execBlock_cons_of (exec_arg _ _ _) rfl <|
    execBlock_cons_of (exec_arg _ _ _) rfl ?_
  exact (execBlock_sim (sel_sim hr ho ha hb n 0) s).trans (by rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, he]; rfl)

theorem fixed_ok {nm : String} {l : List Instr} : (fixed nm l).Ok := by
  intro c k args hs s s' t he
  simp only [fixed] at hs
  split at hs
  case isFalse => cases hs
  rename_i hl
  cases hs
  refine ⟨s', ?_, rfl⟩
  rw [startsWith_take hl] at he
  exact he

end VG.Proof.Outline.X86_64
