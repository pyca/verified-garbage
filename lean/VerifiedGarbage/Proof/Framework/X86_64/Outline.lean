module

public import VerifiedGarbage.Impl.Outline.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Dead
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Repeated code as calls of shared functions: the same runs (x86-64)

`Code.outlineD F H fs c D` runs through `c` from states that differ only in the
registers of `D`: a call it puts in place of a piece of code adds its
`Shared.dirty` to them, and an instruction that writes one takes it away
(`deadStep`). From states that differ so, its code runs as `c` does, its calls
inlined, leaks the same and returns in states that differ in the registers it
gives (`Follows.outline`). So `c.outline F H fs`, whose code leaves no register
different, runs as `c` (`SameRuns.outline`).
-/

@[expose] public section

namespace VG.X86_64

theorem sameInt_eq {a b : Int} (h : sameInt a b = true) : a = b := by
  unfold sameInt at h
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · cases h

theorem Reg.same_eq {a b : Reg} (h : a.same b = true) : a = b := by
  have h := Nat.eq_of_beq_eq_true h
  cases a <;> cases b <;> first | rfl | cases h

theorem MemOp.same_eq {a b : MemOp} (h : a.same b = true) : a = b := by
  simp only [MemOp.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases a; cases b
  cases sameInt_eq h₁; cases Reg.same_eq h₂; cases h₃; cases Nat.eq_of_beq_eq_true h₄; rfl

theorem Src.same_eq {a b : Src} (h : a.same b = true) : a = b := by
  unfold Src.same at h
  split at h
  · rw [Reg.same_eq h]
  · rw [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
  · rw [MemOp.same_eq h]
  · cases h

theorem Instr.Key.same_eq {p q : Instr.Key} (h : p.same q = true) : p = q := by
  simp only [Instr.Key.same, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  cases p with | mk k a b x op c =>
  cases q with | mk k' a' b' x' op' c' =>
  have e : op = op' := by
    have h := Nat.eq_of_beq_eq_true h₅
    cases op <;> cases op' <;> first | rfl | cases h
  have e' : c = c' := by
    have h := Nat.eq_of_beq_eq_true h₆
    cases c <;> cases c' <;> first | rfl | cases h
  cases Nat.eq_of_beq_eq_true h₁; cases Reg.same_eq h₂; cases Reg.same_eq h₃; cases Src.same_eq h₄; cases e; cases e'
  rfl

/-- The instruction with these fields. -/
def Instr.Key.instr (p : Instr.Key) : Instr :=
  match p.kind with
  | 0 => .mov p.a p.x
  | 1 => match p.x with
    | .mem m => .store m p.a
    | _ => .mul p.a
  | 2 => .alu p.op p.a p.x
  | 3 => .mulx p.a p.b p.x
  | 4 => .adcx p.a p.x
  | 5 => .adox p.a p.x
  | 7 => .cmov p.c p.a p.x
  | _ => .mul p.a

theorem Instr.key_instr {i : Instr} {p : Instr.Key} (h : i.key = some p) : p.instr = i := by
  unfold Instr.key at h
  split at h <;> cases h <;> rfl

theorem Instr.same_eq {i j : Instr} (h : i.same j = true) : i = j := by
  unfold Instr.same at h
  split at h
  · exact beq_iff_eq.mp h
  · rename_i p hp
    split at h
    · cases h
    · rename_i q hq
      rw [← Instr.key_instr hp, ← Instr.key_instr hq, Instr.Key.same_eq h]

theorem startsWith_take : ∀ {p l : List Instr}, startsWith p l = true → l.take p.length = p
  | [], _, _ => rfl
  | _ :: _, [], h => by cases h
  | i :: p, j :: l, h => by
    simp only [startsWith, Bool.and_eq_true] at h
    rw [List.length_cons, List.take_succ_cons, startsWith_take h.2, Instr.same_eq h.1]

/-- The function runs as the pieces of code it is called for, but for the registers `dirty`. -/
def Shared.Ok (f : Shared) : Prop := ∀ l k args, f.site l = some (k, args) → ∀ s s' t,
  execBlock isa (l.take k) s = some (s', t) → ∃ v', execBlock isa (args ++ f.body) s = some (v', t) ∧ Eqv f.dirty s' v'

theorem subset_addRegs_left (D E : List Reg) : D ⊆ addRegs D E := List.subset_append_left _ _

theorem subset_addRegs_right (D E : List Reg) : E ⊆ addRegs D E := by
  intro r hr
  by_cases h : r ∈ D
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr, by simp [h]⟩)

theorem lor_land {a b c : Nat} (h : Nat.land (Nat.lor a b) c = 0) : Nat.land a c = 0 ∧ Nat.land b c = 0 :=
  Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_right a b c).symm.trans h)

theorem land_lor {a b c : Nat} (h : Nat.land a (Nat.lor b c) = 0) : Nat.land a b = 0 ∧ Nat.land a c = 0 :=
  Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_left a b c).symm.trans h)

theorem Reg.ne_of_bits {r q : Reg} (h : Nat.land r.bit q.bit = 0) : (r != q) = true := by
  refine bne_iff_ne.mpr ?_
  rintro rfl
  cases r <;> cases h

theorem MemOp.noReg_of_bits {m : MemOp} {q : Reg} (h : Nat.land m.bits q.bit = 0) : m.noReg q = true := by
  obtain ⟨b, i, c, d⟩ := m
  cases i with
  | none => exact Bool.and_eq_true_iff.mpr ⟨Reg.ne_of_bits h, rfl⟩
  | some r =>
    have h := lor_land h
    exact Bool.and_eq_true_iff.mpr ⟨Reg.ne_of_bits h.1, bne_iff_ne.mpr fun e => bne_iff_ne.mp (Reg.ne_of_bits h.2) (Option.some.inj e)⟩

theorem Src.noReg_of_bits {x : Src} {q : Reg} (h : Nat.land x.bits q.bit = 0) : x.noReg q = true := by
  cases x with
  | reg r => exact Reg.ne_of_bits h
  | imm => rfl
  | mem m => exact MemOp.noReg_of_bits h

theorem VOp.regFree_of_bits {op : VOp} {q : Reg} (h : Nat.land op.bits q.bit = 0) : op.regFree q = true := by
  cases op <;> first | rfl | exact Reg.ne_of_bits h

theorem EOp.regFree_of_bits {op : EOp} {q : Reg} (h : Nat.land op.bits q.bit = 0) : op.regFree q = true := by
  cases op <;> first | rfl | exact Reg.ne_of_bits h

theorem beq_false_of_bne {r q : Reg} (h : (r != q) = true) : (q == r) = false :=
  beq_eq_false_iff_ne.mpr (bne_iff_ne.mp h).symm

theorem Instr.free_of_bits {i : Instr} {q : Reg} (h : Nat.land i.bits q.bit = 0) : i.free q = true := by
  unfold Instr.bits at h
  split at h
  case h_23 => cases q <;> cases h
  case h_8 =>
    have h := lor_land h
    simp only [Instr.free, Instr.regFree, Instr.implicit, MemOp.noReg_of_bits h.1, Reg.ne_of_bits h.2, Bool.not_false, Bool.and_self]
  case h_9 =>
    obtain ⟨h₁, h⟩ := lor_land h
    obtain ⟨h₂, h⟩ := lor_land h
    obtain ⟨h₃, h₄⟩ := lor_land h
    simp only [Instr.free, Instr.regFree, Instr.implicit, beq_false_of_bne (Reg.ne_of_bits h₁), Reg.ne_of_bits h₂,
      Reg.ne_of_bits h₃, Src.noReg_of_bits h₄, Bool.not_false, Bool.and_self]
  case h_10 =>
    obtain ⟨h₁, h⟩ := lor_land h
    obtain ⟨h₂, h₃⟩ := lor_land h
    simp only [Instr.free, Instr.regFree, Instr.implicit, beq_false_of_bne (Reg.ne_of_bits h₁),
      beq_false_of_bne (Reg.ne_of_bits h₂), Reg.ne_of_bits h₃, Bool.not_false, Bool.and_self, Bool.or_self]
  case h_11 =>
    have h := lor_land h
    simp only [Instr.free, Instr.regFree, Instr.implicit, Reg.ne_of_bits h.1, MemOp.noReg_of_bits h.2, Bool.not_false, Bool.and_self]
  case h_12 | h_13 =>
    simp only [Instr.free, Instr.regFree, Instr.implicit, Reg.ne_of_bits h, Bool.not_false, Bool.and_self]
  case h_14 =>
    simp only [Instr.free, Instr.regFree, Instr.implicit, VOp.regFree_of_bits h, Bool.not_false, Bool.and_self]
  case h_15 =>
    simp only [Instr.free, Instr.regFree, Instr.implicit, EOp.regFree_of_bits h, Bool.not_false, Bool.and_self]
  case h_16 | h_17 | h_18 | h_19 =>
    simp only [Instr.free, Instr.regFree, Instr.implicit, MemOp.noReg_of_bits h, Bool.not_false, Bool.and_self]
  case h_20 => exact MemOp.noReg_of_bits h
  case h_21 | h_22 => rfl
  all_goals
    have h := lor_land h
    simp only [Instr.free, Instr.regFree, Instr.implicit, Reg.ne_of_bits h.1, Src.noReg_of_bits h.2, Bool.not_false, Bool.and_self]

theorem deadStep_of_bits {i : Instr} : ∀ {D : List Reg}, Nat.land i.bits (bitsOf D) = 0 → deadStep i D = some D
  | [], _ => rfl
  | q :: D, h => by
    have h := land_lor h
    rw [deadStep, ite_eq_left (Instr.free_of_bits h.1), deadStep_of_bits h.2]; rfl

theorem deadStepF_eq (i : Instr) (D : List Reg) : deadStepF i D = deadStep i D := by
  cases D with
  | nil => rfl
  | cons q D =>
    rw [deadStepF, Bool.cond_eq_ite]
    split
    · rename_i h; exact (deadStep_of_bits (Nat.eq_of_beq_eq_true h)).symm
    · rfl

theorem deadStepsF_eq : ∀ (l : List Instr) (D : List Reg), deadStepsF l D = deadSteps l D
  | [], _ => rfl
  | i :: l, D => by
    rw [deadStepsF, deadSteps, deadStepF_eq]
    exact congrArg _ (funext (deadStepsF_eq l))

theorem deadPlain_eq (l : List Instr) : ∀ D, deadPlain l D = deadSteps l D
  | _ :: _ => deadStepsF_eq l _
  | [] => by
    induction l with
    | nil => rfl
    | cons i l ih => exact ih

theorem findShared_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) {ks : Nat} {l : List Instr} {f : Shared} {k : Nat}
    {args : List Instr} (h : findShared ks l fs = some (f, k, args)) : f.Ok ∧ f.site l = some (k, args) := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    have ih := ih fun f hf => hfs f (List.mem_cons_of_mem _ hf)
    simp only [findShared, Bool.cond_eq_ite] at h
    split at h
    · split at h
      · rename_i he; cases h; exact ⟨hfs _ List.mem_cons_self, he⟩
      · exact ih h
    · exact ih h

theorem execBlock_append_some {l l' : List Instr} {s s' : State} {t : List Leak}
    (h : execBlock isa (l ++ l') s = some (s', t)) :
    ∃ s₁ t₁ t₂, execBlock isa l s = some (s₁, t₁) ∧ execBlock isa l' s₁ = some (s', t₂) ∧ t = t₁ ++ t₂ := by
  obtain ⟨t₁, t₂, s₁, h₁, h₂, e⟩ := Exec.seq_inv (Exec.block_append.mp (Exec.block h))
  cases h₁ with | block h₁ => cases h₂ with | block h₂ => exact ⟨s₁, t₁, t₂, h₁, h₂, e⟩

theorem execBlock_append_of {l l' : List Instr} {s s₁ s' : State} {t₁ t₂ : List Leak}
    (h₁ : execBlock isa l s = some (s₁, t₁)) (h₂ : execBlock isa l' s₁ = some (s', t₂)) :
    execBlock isa (l ++ l') s = some (s', t₁ ++ t₂) := by
  cases Exec.block_append.mpr (.seq (.block h₁) (.block h₂)) with | block h => exact h

theorem outlineBlock_plain {acc l : List Instr} {D D' : List Reg} {c : Prog isa} {v₀ s v s' : State} {t₀ t : List Leak}
    (hd : (deadPlain l D).map (Code.block (acc ++ l), ·) = some (c, D')) (h₀ : execBlock isa acc v₀ = some (v, t₀))
    (h : Eqv D s v) (he : execBlock isa l s = some (s', t)) : ∃ v', Exec isa c.inlineAll v₀ (t₀ ++ t) v' ∧ Eqv D' s' v' := by
  simp only [deadPlain_eq, Option.map_eq_some_iff, Prod.mk.injEq] at hd
  obtain ⟨_, hd, rfl, rfl⟩ := hd
  obtain ⟨v', h₁, h₂⟩ := execBlock_deadSteps hd h he
  exact ⟨v', .block (execBlock_append_of h₀ h₁), h₂⟩

theorem outlineBlock_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) : ∀ {n : List Instr} {m ks : Nat} {acc l : List Instr}
    {D D' : List Reg} {c : Prog isa} {v₀ s v s' : State} {t₀ t : List Leak}, outlineBlock fs n m ks acc l D = some (c, D') →
    execBlock isa acc v₀ = some (v, t₀) → Eqv D s v → execBlock isa l s = some (s', t) →
    ∃ v', Exec isa c.inlineAll v₀ (t₀ ++ t) v' ∧ Eqv D' s' v'
  | [], _, _, acc, l, D, D', c, v₀, s, v, s', t₀, t, hd, h₀, h, he => outlineBlock_plain hd h₀ h he
  | _ :: n, m, ks, acc, l, D, D', c, v₀, s, v, s', t₀, t, hd, h₀, h, he => by
    rw [outlineBlock, Bool.cond_eq_ite] at hd
    split at hd
    · exact outlineBlock_plain hd h₀ h he
    generalize zeros [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] m = p at hd
    dsimp only at hd
    cases hf : findShared (Nat.div ks (Nat.pow 65536 p)) (l.drop p) fs with
    | none =>
      rw [hf] at hd
      simp only [Option.bind_eq_some_iff, deadPlain_eq] at hd
      obtain ⟨D₁, hd₁, hd⟩ := hd
      rw [← List.take_append_drop (p + 1) l] at he
      obtain ⟨s₁, t₁, t₂, e₁, e₂, rfl⟩ := execBlock_append_some he
      obtain ⟨v₁, h₁, h₂⟩ := execBlock_deadSteps hd₁ h e₁
      rw [← List.append_assoc]
      exact outlineBlock_ok hfs hd (execBlock_append_of h₀ h₁) h₂ e₂
    | some q =>
      obtain ⟨f, k, args⟩ := q
      rw [hf] at hd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, deadPlain_eq] at hd
      obtain ⟨D₀, hd₀, D₁, hd₁, ⟨c', _⟩, hd, rfl, rfl⟩ := hd
      obtain ⟨hok, hsite⟩ := findShared_ok hfs hf
      rw [← List.take_append_drop p l, ← List.take_append_drop k (l.drop p)] at he
      obtain ⟨s₀, t₁, t', e₀, e', rfl⟩ := execBlock_append_some he
      obtain ⟨s₁, t₂, t₃, e₁, e₂, rfl⟩ := execBlock_append_some e'
      obtain ⟨w, h₁', h₂'⟩ := execBlock_deadSteps hd₀ h e₀
      obtain ⟨v₁, h₁, h₂⟩ := execBlock_deadSteps hd₁ h₂' e₁
      obtain ⟨v₂, h₃, h₄⟩ := hok _ _ _ hsite _ _ _ h₁
      obtain ⟨u, u₁, u₂, g₁, g₂, rfl⟩ := execBlock_append_some h₃
      obtain ⟨v', h₅, h₆⟩ := outlineBlock_ok hfs (acc := []) hd rfl
        (h₂.trans (subset_addRegs_left _ _) (subset_addRegs_right _ _) h₄) e₂
      refine ⟨v', ?_, h₆⟩
      simp only [Code.inlineAll]
      rw [show t₀ ++ (t₁ ++ (u₁ ++ u₂ ++ t₃)) = (t₀ ++ (t₁ ++ u₁)) ++ (u₂ ++ ([] ++ t₃)) by simp]
      exact .seq (.block (execBlock_append_of h₀ (execBlock_append_of h₁' g₁))) (.seq (.block g₂) h₅)

theorem outlineBlocks_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) {l : List Instr} {D D' : List Reg} {c : Prog isa}
    {s v s' : State} {t : List Leak} (hd : outlineBlocks fs l D = some (c, D')) (h : Eqv D s v)
    (he : execBlock isa l s = some (s', t)) : ∃ v', Exec isa c.inlineAll v t v' ∧ Eqv D' s' v' := by
  cases fs with
  | nil => exact outlineBlock_plain (acc := []) hd rfl h he
  | cons => exact outlineBlock_ok hfs (acc := []) hd rfl h he

/-- From states that differ in `D`, `b` runs as `a` does, to states that differ in `D'`. -/
def Follows (a b : Prog isa) (D D' : List Reg) : Prop :=
  ∀ (s v s' : State) (t : List Leak), Eqv D s v → Exec isa a s t s' → ∃ v', Exec isa b v t v' ∧ Eqv D' s' v'

theorem outlineLoop_spec {c : Cond} {f : List Reg → Option (Prog isa × List Reg)} : ∀ {n : Nat} {D D' : List Reg} {b : Prog isa},
    outlineLoop c f n D = some (b, D') → ∃ I b', D ⊆ I ∧ f I = some (b', D') ∧ D' ⊆ I ∧ b = .loop b' c
  | 0, _, _, _, h => by cases h
  | n + 1, D, D', b, h => by
    simp only [outlineLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b', E⟩, hE, h⟩ := h
    split at h
    · rename_i ha
      cases h
      exact ⟨D, b', List.Subset.refl _, hE, fun r hr => by simpa using List.all_eq_true.mp ha r hr, rfl⟩
    · obtain ⟨I, b', h₁, h₂⟩ := outlineLoop_spec h
      exact ⟨I, b', (subset_addRegs_left _ _).trans h₁, h₂⟩

theorem Follows.loop {a b : Prog isa} {c : Cond} {I D' : List Reg} (h : Follows a b I D') (hI : D' ⊆ I) :
    Follows (.loop a c) (.loop b c) I D' := by
  intro s v s' t hv he
  generalize hp : (Code.loop a c : Prog isa) = p at he
  induction he generalizing v with
  | loopExit e hc =>
    cases hp
    obtain ⟨v', e', hv'⟩ := h _ _ _ _ hv e
    exact ⟨v', .loopExit e' ((hv'.eval c).trans hc), hv'⟩
  | loopNext e hc _ _ ih =>
    cases hp
    obtain ⟨v₁, e', hv₁⟩ := h _ _ _ _ hv e
    obtain ⟨v', e₂, hv'⟩ := ih _ (hv₁.mono hI) rfl
    exact ⟨v', .loopNext e' ((hv₁.eval c).trans hc) e₂, hv'⟩
  | _ => cases hp

theorem Follows.outline {F : String → List Shared} {H : Prog isa → Bool} (hF : ∀ n, ∀ f ∈ F n, f.Ok) : ∀ {fs : List Shared},
    (∀ f ∈ fs, f.Ok) → ∀ (c : Prog isa) {c' : Prog isa} {D D' : List Reg}, c.outlineD F H fs D = some (c', D') →
    Follows c.inlineAll c'.inlineAll D D'
  | fs, hfs, .block l, c', D, D', hd => fun s v s' t hv he => by
    cases he with | block he =>
      simp only [Code.outlineD] at hd
      exact outlineBlocks_ok hfs hd hv he
  | fs, hfs, .seq a b, c', D, D', hd => fun s v s' t hv he => by
    replace hfs : ∀ f ∈ (bif H (.seq a b) then [] else fs), f.Ok := by
      cases H (.seq a b)
      · exact hfs
      · exact fun _ h => absurd h List.not_mem_nil
    simp only [Code.outlineD, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hd
    obtain ⟨⟨a', D₁⟩, hd₁, ⟨b', _⟩, hd₂, rfl, rfl⟩ := hd
    cases he with
    | seq e₁ e₂ =>
      obtain ⟨v₁, g₁, hv₁⟩ := Follows.outline hF hfs a hd₁ _ _ _ _ hv e₁
      obtain ⟨v₂, g₂, hv₂⟩ := Follows.outline hF hfs b hd₂ _ _ _ _ hv₁ e₂
      exact ⟨v₂, .seq g₁ g₂, hv₂⟩
  | _, hfs, .ite c a b, c', D, D', hd => fun s v s' t hv he => by
    simp only [Code.outlineD, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hd
    obtain ⟨⟨a', D₁⟩, hd₁, ⟨b', D₂⟩, hd₂, rfl, rfl⟩ := hd
    cases he with
    | iteT hc e =>
      obtain ⟨v₁, g, hv₁⟩ := Follows.outline hF hfs a hd₁ _ _ _ _ hv e
      exact ⟨v₁, .iteT ((hv.eval c).trans hc) g, hv₁.mono (subset_addRegs_left _ _)⟩
    | iteF hc e =>
      obtain ⟨v₁, g, hv₁⟩ := Follows.outline hF hfs b hd₂ _ _ _ _ hv e
      exact ⟨v₁, .iteF ((hv.eval c).trans hc) g, hv₁.mono (subset_addRegs_right _ _)⟩
  | _, hfs, .loop b _, _, _, _, hd => fun s v s' t hv he => by
    obtain ⟨I, b', h₁, h₂, h₃, rfl⟩ := outlineLoop_spec hd
    exact (Follows.outline hF hfs b h₂).loop h₃ _ _ _ _ (hv.mono h₁) he
  | _, _, .call n b, _, _, _, hd => by
    simp only [Code.outlineD, Option.map_eq_some_iff, Prod.mk.injEq] at hd
    obtain ⟨⟨b', _⟩, hd, rfl, rfl⟩ := hd
    exact (Follows.outline hF (hF n) b hd : Follows b.inlineAll b'.inlineAll _ _)
  | _, _, .frame .., _, D, _, hd => fun s v s' t hv he => by
    cases D with
    | nil => cases hd; cases hv; exact ⟨_, he, rfl⟩
    | cons => cases hd
  | _, _, .icall .., _, D, _, hd => fun s v s' t hv he => by
    cases D with
    | nil => cases hd; cases hv; exact ⟨_, he, rfl⟩
    | cons => cases hd

/-- With its calls inlined, `c.outline F H fs` runs as `c` does. -/
theorem SameRuns.outline {F : String → List Shared} {H : Prog isa → Bool} (hF : ∀ n, ∀ f ∈ F n, f.Ok) {fs : List Shared}
    (hfs : ∀ f ∈ fs, f.Ok) (c : Prog isa) : SameRuns c.inlineAll (c.outline F H fs).inlineAll := by
  intro s t s' he
  unfold Code.outline
  split
  · rename_i h
    obtain ⟨v, hv, e⟩ := Follows.outline hF hfs c h _ _ _ _ (show Eqv [] s s from rfl) he
    cases e
    exact hv
  · exact he

/-! For `materialize_code` of code whose repeated pieces are calls. -/

kernel_fn Code.outline

end VG.X86_64
