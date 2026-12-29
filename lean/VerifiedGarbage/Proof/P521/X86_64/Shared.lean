module

public import VerifiedGarbage.Impl.P521.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# The shared functions of P-521's field operations run as the code they replace (x86-64)

`fns_ok`: each of `Impl.P521.X86_64.Shared.fns` runs as the code its `site`
recognizes, but for the registers of its arguments (`Shared.Ok`). A sum's
function has the same instructions, but moves `rdi` by registers instead of
immediates (`tail_ok`); a copy's and a selection's addresses are the same, with
the offsets in index registers (`execBlock_sim`).
-/

@[expose] public section

namespace VG.Proof.P521.X86_64.Shared

open VG VG.X86_64 VG.Impl.P521.X86_64.Shared VG.Impl.Mont.X86_64 VG.Proof.Outline.X86_64

/-! ## Sums -/

/-- The registers of the second and third arguments. -/
abbrev K (x y : BitVec 64) : List (Reg × BitVec 64) := [(.rcx, x), (.rdx, y)]

theorem gpr_rcx (x y : BitVec 64) (s : State) : (setAll (K x y) s).gpr .rcx = x := by simp [setAll, State.setReg]
theorem gpr_rdx (x y : BitVec 64) (s : State) : (setAll (K x y) s).gpr .rdx = y := by simp [setAll, State.setReg]

/-- `rdi` moved by a register instead of an immediate of its value. -/
theorem exec_moveR {op : AluOp} (hop : op = .add ∨ op = .sub) {q : Reg} {c : BitVec 32} {x y : BitVec 64} {s : State}
    (hq : (setAll (K x y) s).gpr q = c.signExtend 64) :
    exec (.alu op .rdi (.reg q)) (setAll (K x y) s) = (exec (.alu op .rdi (.imm c)) s).map (setAll (K x y)) := by
  rw [← (exec_setAll (K := K x y) (i := .alu op .rdi (.imm c)) (by rcases hop with rfl | rfl <;> rfl) s).1]
  simp only [reduceExec, execAlu, readSrc, hq]

theorem execBlock_one {i : Instr} {s s' : State} (h : exec i s = some s') (ha : addrs i s = []) :
    execBlock isa [i] s = some (s', []) := by
  rw [execBlock_cons_eq, h, ha]; rfl

theorem execBlock_one_inv {i : Instr} {s s' : State} {t : List Leak} (h : execBlock isa [i] s = some (s', t))
    (ha : addrs i s = []) : exec i s = some s' ∧ t = [] := by
  rw [execBlock_cons_eq, ha] at h
  cases hx : exec i s with
  | none => rw [hx] at h; cases h
  | some s₁ => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩

/-- The code from `mid` on, the arguments in `rcx` and `rdx` and another value in `rax`, which
`mid` or `N` writes before anything reads it. -/
theorem tail_ok {mid N : List Instr} {D : List Reg} {a : BitVec 64} {c e : BitVec 32} (hm : deadSteps mid [.rax] = some D)
    (hD : deadStep (.alu .add .rdi (.imm c)) D = some D) (hn : deadSteps N D = some [])
    (fm : (mid.all fun i => i.regFree .rcx && !i.implicit .rcx && (i.regFree .rdx && !i.implicit .rdx)) = true)
    (fn : (N.all fun i => i.regFree .rcx && !i.implicit .rcx && (i.regFree .rdx && !i.implicit .rdx)) = true)
    {s s' : State} {t : List Leak}
    (h : execBlock isa (mid ++ (([move c] : List Instr) ++ (N ++ ([.alu .sub .rdi (.imm e)] : List Instr)))) s = some (s', t)) :
    execBlock isa (mid ++ (([.alu .add .rdi (.reg .rdx)] : List Instr) ++ (N ++ ([.alu .sub .rdi (.reg .rcx)] : List Instr))))
      (setAll (K (e.signExtend 64) (c.signExtend 64)) (s.setReg .rax a)) =
      some (setAll (K (e.signExtend 64) (c.signExtend 64)) s', t) := by
  have free : ∀ {l : List Instr} (x y : BitVec 64), (l.all fun i => i.regFree .rcx && !i.implicit .rcx &&
      (i.regFree .rdx && !i.implicit .rdx)) = true →
      (l.all fun i => (K x y).all fun p => i.regFree p.1 && !i.implicit p.1) = true := by
    intro l x y h; simpa [K] using h
  obtain ⟨s₁, t₁, t', h₁, h', rfl⟩ := execBlock_append_some h
  obtain ⟨s₂, t₂, t'', h₂, h'', rfl⟩ := execBlock_append_some h'
  obtain ⟨s₃, t₃, t₄, h₃, h₄, rfl⟩ := execBlock_append_some h''
  obtain ⟨k₂, rfl⟩ := execBlock_one_inv h₂ rfl
  obtain ⟨k₄, rfl⟩ := execBlock_one_inv h₄ rfl
  obtain ⟨u₁, g₁, e₁⟩ := execBlock_deadSteps hm (show Eqv [.rax] s (s.setReg .rax a) from ⟨a, rfl⟩) h₁
  obtain ⟨u₂, g₂, -, e₂⟩ := exec_deadStep hD e₁ k₂
  obtain ⟨u₃, g₃, e₃⟩ := execBlock_deadSteps hn e₂ h₃
  cases e₃
  refine execBlock_append_of (execBlock_setAll (free _ _ fm) g₁) (execBlock_append_of (execBlock_one ?_ rfl)
    (execBlock_append_of (execBlock_setAll (free (e.signExtend 64) (c.signExtend 64) fn) g₃) (execBlock_one ?_ rfl)))
  · rw [exec_moveR (.inl rfl) (gpr_rdx _ _ _), g₂]; rfl
  · rw [exec_moveR (.inr rfl) (gpr_rcx _ _ _), k₄]; rfl

theorem arg_eq {c : BitVec 32} (h : small c = true) : c.signExtend 64 = c.setWidth 64 := beq_iff_eq.mp h

theorem move_eq {d c c' : BitVec 32} (h : isMove d c c' = true) :
    c'.setWidth 64 - c.setWidth 64 = d.signExtend 64 := (beq_iff_eq.mp h).symm

theorem moveAt_eq {l : List Instr} {k : Nat} {c : BitVec 32} : moveAt l k = some c → l[k]? = some (move c) := by
  unfold moveAt; split
  · intro h; cases h; assumption
  · intro h; cases h

/-- The arguments of `twoFn`, and `rdi` moved to the first. -/
theorem two_args {a b o ab bo : BitVec 32} (ha : small a = true) (hab : isMove ab a b = true) (hbo : isMove bo b o = true)
    {s s₁ : State} (h : exec (move a) s = some s₁) :
    execBlock isa [.mov32 .rax (.imm a), .mov32 .rcx (.imm b), .mov32 .rdx (.imm o), .alu .sub .rdx (.reg .rcx),
      .alu .sub .rcx (.reg .rax), .alu .add .rdi (.reg .rax)] s =
      some (setAll ((.rax, a.signExtend 64) :: K (ab.signExtend 64) (bo.signExtend 64)) s₁, []) := by
  simp only [move, reduceExec, execAlu, readSrc, Option.bind_some, Option.some.injEq] at h
  subst h
  rw [← move_eq hab, ← move_eq hbo, arg_eq ha]
  refine execBlock_cons_of (by simp only [reduceExec, readSrc32]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, readSrc32]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, readSrc32]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl ?_
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq, and_true, setAll, State.setReg32, State.setReg, arithFlags,
    State.setFlags, State.mk.injEq, reduceCtorEq, ↓reduceIte]
  funext r; cases r <;> rfl

/-- `rdi` moved to the second operand, and `rcx` and `rdx` for `tail_ok`. -/
theorem two_mid {a b o ab bo : BitVec 32} (ha : small a = true) (ho : small o = true) (hab : isMove ab a b = true)
    (hbo : isMove bo b o = true) {s s₁ : State} (h : exec (move ab) s = some s₁) :
    execBlock isa [.alu .add .rdi (.reg .rcx), .lea .rcx { base := .rcx, index := some .rdx },
      .lea .rcx { base := .rcx, index := some .rax }]
      (setAll ((.rax, a.signExtend 64) :: K (ab.signExtend 64) (bo.signExtend 64)) s) =
      some (setAll (K (o.signExtend 64) (bo.signExtend 64)) (s₁.setReg .rax (a.signExtend 64)), []) := by
  simp only [move, reduceExec, execAlu, readSrc, Option.bind_some, Option.some.injEq] at h
  subst h
  rw [← move_eq hab, ← move_eq hbo, arg_eq ha, arg_eq ho]
  refine execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec]; rfl) rfl ?_
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq, and_true, setAll, State.setReg, arithFlags,
    State.setFlags, State.mk.injEq, reduceCtorEq, ↓reduceIte, State.ea]
  funext r; cases r <;> simp
  rw [BitVec.add_comm (_ - _) (_ - _), BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]

theorem two_ok {mid : List Instr} {D : List Reg} (hm : deadSteps mid [.rax] = some D)
    (hD : ∀ c, deadStep (.alu .add .rdi (.imm c)) D = some D) (hn : deadSteps (xCanon 0 0) D = some [])
    (fm : (mid.all fun i => i.regFree .rcx && !i.implicit .rcx && (i.regFree .rdx && !i.implicit .rdx)) = true)
    {n : String} : Shared.Ok { name := n, body := twoFn mid, dirty := [.rcx, .rdx], heads := (move 0).headBit, site := twoSite mid } := by
  intro l k args hs s s' t he
  simp only [twoSite] at hs
  split at hs
  case h_2 => cases hs
  rename_i a rest
  simp only [Option.bind_eq_some_iff] at hs
  obtain ⟨ab, -, bo, -, hs⟩ := hs
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ha, ho⟩, hab⟩, hbo⟩, hl⟩ := hc
  cases hs
  rw [startsWith_take hl] at he
  generalize a + ab = b at *
  generalize b + bo = o at *
  simp only [two] at he
  obtain ⟨s₁, t₁, t', h₁, h', rfl⟩ := execBlock_append_some he
  obtain ⟨s₂, t₂, t'', h₂, h'', rfl⟩ := execBlock_append_some h'
  obtain ⟨s₃, t₃, t₄, h₃, h₄, rfl⟩ := execBlock_append_some h''
  obtain ⟨k₁, rfl⟩ := execBlock_one_inv h₁ rfl
  obtain ⟨k₃, rfl⟩ := execBlock_one_inv h₃ rfl
  have g₄ := tail_ok (a := a.signExtend 64) hm (hD _) hn fm (by decide) h₄
  refine ⟨_, ?_, eqv_setAll (K (o.signExtend 64) (bo.signExtend 64)) s'⟩
  rw [twoFn, ← List.append_assoc]
  refine execBlock_append_of (s₁ := setAll ((.rax, a.signExtend 64) :: K (ab.signExtend 64) (bo.signExtend 64)) s₁) ?_
    (execBlock_append_of (execBlock_setAll (by rfl) h₂) (execBlock_append_of ?_ g₄))
  · exact two_args ha hab hbo k₁
  · exact two_mid ha ho hab hbo k₃

/-- The arguments of `oneFn`, and `rdi` moved to the first. -/
theorem one_args {a o ao : BitVec 32} (ha : small a = true) (ho : small o = true) (hao : isMove ao a o = true)
    {s s₁ : State} (h : exec (move a) s = some s₁) :
    execBlock isa [.mov32 .rax (.imm a), .mov32 .rcx (.imm o), .mov .rdx (.reg .rcx), .alu .sub .rdx (.reg .rax),
      .alu .add .rdi (.reg .rax)] s =
      some (setAll (K (o.signExtend 64) (ao.signExtend 64)) (s₁.setReg .rax (a.signExtend 64)), []) := by
  simp only [move, reduceExec, execAlu, readSrc, Option.bind_some, Option.some.injEq] at h
  subst h
  rw [← move_eq hao, arg_eq ha, arg_eq ho]
  refine execBlock_cons_of (by simp only [reduceExec, readSrc32]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, readSrc32]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, readSrc, Option.map_some]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl <|
    execBlock_cons_of (by simp only [reduceExec, execAlu, readSrc, Option.bind_some]; rfl) rfl ?_
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq, and_true, setAll, State.setReg32, State.setReg, arithFlags,
    State.setFlags, State.mk.injEq, reduceCtorEq, ↓reduceIte]
  funext r; cases r <;> rfl

theorem one_ok {n : String} : Shared.Ok { name := n, body := oneFn, dirty := [.rcx, .rdx], heads := (move 0).headBit, site := oneSite } := by
  intro l k args hs s s' t he
  simp only [oneSite] at hs
  split at hs
  case h_2 => cases hs
  rename_i a rest
  simp only [Option.bind_eq_some_iff] at hs
  obtain ⟨ao, -, hs⟩ := hs
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ha, ho⟩, hao⟩, hl⟩ := hc
  cases hs
  rw [startsWith_take hl] at he
  generalize a + ao = o at *
  simp only [one] at he
  obtain ⟨s₁, t₁, t', h₁, h', rfl⟩ := execBlock_append_some he
  obtain ⟨k₁, rfl⟩ := execBlock_one_inv h₁ rfl
  have g := tail_ok (a := a.signExtend 64) (D := []) (by rfl) rfl (by rfl) (by rfl) (by rfl) h'
  refine ⟨_, ?_, eqv_setAll (K (o.signExtend 64) (ao.signExtend 64)) s'⟩
  rw [oneFn, ← List.append_assoc]
  exact execBlock_append_of (one_args ha ho hao k₁) g

theorem addMid_ok {n : String} :
    Shared.Ok { name := n, body := twoFn addMid, dirty := [.rcx, .rdx], heads := (move 0).headBit, site := twoSite addMid } :=
  two_ok (D := []) (by rfl) (fun _ => rfl) (by rfl) (by rfl)

theorem subMid_ok {n : String} :
    Shared.Ok { name := n, body := twoFn subMid, dirty := [.rcx, .rdx], heads := (move 0).headBit, site := twoSite subMid } :=
  two_ok (D := [.rax]) (by rfl) (fun _ => rfl) (by rfl) (by rfl)

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ fns, f.Ok := by
  intro f hf
  simp only [fns, noSel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | rfl
  exacts [addMid_ok, subMid_ok, one_ok, copy_ok rfl, sel_ok rfl]

theorem noSel_ok : ∀ f ∈ noSel, f.Ok := fun f hf => fns_ok f (List.mem_append_left _ hf)

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  unfold fnsOf; split
  · exact fun _ h => absurd h List.not_mem_nil
  split
  · exact noSel_ok
  · exact fns_ok

/-- Nothing reads what `c.shareP521 hot fs` leaves in the registers of the functions' arguments. -/
abbrev Dead (c : Prog isa) (hot : Prog isa → Bool := fun _ => false) (fs : List X86_64.Shared := fns) : Prop :=
  c.dead fnsOf hot fs [] = some []

/-- With its calls inlined, `c.shareP521 hot fs` runs as `c` does. -/
theorem same {c : Prog isa} {hot : Prog isa → Bool} (h : Dead c hot) :
    SameRuns c.inlineAll (c.shareP521 hot).inlineAll :=
  SameRuns.outline fnsOf_ok fns_ok h

/-- `same`, its selections left as they are. -/
theorem same_noSel {c : Prog isa} {hot : Prog isa → Bool} (h : Dead c hot noSel) :
    SameRuns c.inlineAll (c.shareP521 hot noSel).inlineAll :=
  SameRuns.outline fnsOf_ok noSel_ok h

end VG.Proof.P521.X86_64.Shared
