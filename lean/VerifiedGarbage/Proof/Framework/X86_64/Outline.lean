module

public import VerifiedGarbage.Impl.Outline.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Dead
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Repeated code as calls of shared functions: the same runs (x86-64)

`Code.dead F H fs c D` runs through `c` from states that differ only in the
registers of `D`: what `Code.outline F H fs` puts in place of a piece of code adds
its `Shared.dirty` to them, and an instruction that writes one takes it away
(`deadStep`). It is none if an instruction reads a register that differs, and
otherwise the registers that still differ after `c`. Where none does at the
end, `c.outline F H fs` runs as `c` does, its calls inlined, and leaks the same
(`SameRuns.outline`).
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

theorem Instr.same_eq {i j : Instr} (h : i.same j = true) : i = j := by
  unfold Instr.same at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h
      rw [Reg.same_eq h.1, Src.same_eq h.2]
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      rw [Reg.same_eq h.1, MemOp.same_eq h.2]
    · cases h
  · split at h
    · rename_i op d x _ op' d' x'
      simp only [Bool.and_eq_true] at h
      have e : op = op' := by
        have h := Nat.eq_of_beq_eq_true h.1
        cases op <;> cases op' <;> first | rfl | cases h
      rw [e, Reg.same_eq h.2.1, Src.same_eq h.2.2]
    · cases h
  · exact beq_iff_eq.mp h

theorem startsWith_take : ∀ {p l : List Instr}, startsWith p l = true → l.take p.length = p
  | [], _, _ => rfl
  | _ :: _, [], h => by cases h
  | i :: p, j :: l, h => by
    simp only [startsWith, Bool.and_eq_true] at h
    rw [List.length_cons, List.take_succ_cons, startsWith_take h.2, Instr.same_eq h.1]

/-- The function runs as the pieces of code it is called for, but for the registers `dirty`. -/
def Shared.Ok (f : Shared) : Prop := ∀ l k args, f.site l = some (k, args) → ∀ s s' t,
  execBlock isa (l.take k) s = some (s', t) → ∃ v', execBlock isa (args ++ f.body) s = some (v', t) ∧ Eqv f.dirty s' v'

/-- `D` and the registers of `E`. -/
def addRegs (D E : List Reg) : List Reg := D ++ E.filter (!D.contains ·)

theorem subset_addRegs_left (D E : List Reg) : D ⊆ addRegs D E := List.subset_append_left _ _

theorem subset_addRegs_right (D E : List Reg) : E ⊆ addRegs D E := by
  intro r hr
  by_cases h : r ∈ D
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr, by simp [h]⟩)

/-- `Code.dead` of the block `l`, in as many steps as `outlineBlock`. -/
def deadBlock (fs : List Shared) : Nat → List Instr → List Reg → Option (List Reg)
  | 0, l, D => deadSteps l D
  | _ + 1, [], D => some D
  | n + 1, i :: l, D => match findShared fs i l with
    | none => (deadStep i D).bind (deadBlock fs n l)
    | some (f, k, _) => (deadSteps ((i :: l).take k) D).bind fun D' =>
        deadBlock fs n ((i :: l).drop k) (addRegs D' f.dirty)

/-- `deadSteps`, which nothing differs before or after. -/
def deadPlain (l : List Instr) : List Reg → Option (List Reg)
  | [] => some []
  | q :: D => deadSteps l (q :: D)

theorem deadPlain_eq (l : List Instr) : ∀ D, deadPlain l D = deadSteps l D
  | _ :: _ => rfl
  | [] => by
    induction l with
    | nil => rfl
    | cons i l ih => exact ih

/-- The registers that differ after a loop whose body is `f`, from those that
do before it, if those before each iteration settle in `n` steps. -/
def deadLoop (f : List Reg → Option (List Reg)) : Nat → List Reg → Option (List Reg)
  | 0, _ => none
  | n + 1, D => (f D).bind fun E => if E.all D.contains then some E else deadLoop f n (addRegs D E)

/-- The registers that differ after `c` and `c.outline F H fs` from states that
differ in `D`; none if `c` reads one. -/
def _root_.VG.Code.dead (F : String → List Shared) (H : Prog isa → Bool) :
    List Shared → Prog isa → List Reg → Option (List Reg)
  | fs, .block l, D => bif noHead (headsOf fs) l then deadPlain l D else deadBlock fs l.length l D
  | fs, .seq a b, D =>
    let fs := bif H (.seq a b) then [] else fs
    (a.dead F H fs D).bind (b.dead F H fs)
  | fs, .ite _ t e, D => (t.dead F H fs D).bind fun E => (e.dead F H fs D).map (addRegs E)
  | fs, .loop b _, D => deadLoop (b.dead F H fs) 8 D
  | _, .call n b, D => b.dead F H (F n) D
  | _, .frame .., [] | _, .icall .., [] => some []
  | _, .frame .., _ :: _ | _, .icall .., _ :: _ => none

theorem findAt_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) {l : List Instr} {f : Shared} {n k : Nat}
    {args : List Instr} (h : findAt n l fs = some (f, k, args)) : f.Ok ∧ f.site l = some (k, args) := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    have ih := ih fun f hf => hfs f (List.mem_cons_of_mem _ hf)
    simp only [findAt, Bool.cond_eq_ite] at h
    split at h
    · split at h
      · rename_i he; cases h; exact ⟨hfs _ List.mem_cons_self, he⟩
      · exact ih h
    · exact ih h

theorem findShared_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) {i : Instr} {l : List Instr} {f : Shared} {k : Nat}
    {args : List Instr} (h : findShared fs i l = some (f, k, args)) : f.Ok ∧ f.site (i :: l) = some (k, args) := by
  simp only [findShared, Bool.cond_eq_ite] at h
  split at h
  · exact findAt_ok hfs h
  · cases h

theorem execBlock_append_some {l l' : List Instr} {s s' : State} {t : List Leak}
    (h : execBlock isa (l ++ l') s = some (s', t)) :
    ∃ s₁ t₁ t₂, execBlock isa l s = some (s₁, t₁) ∧ execBlock isa l' s₁ = some (s', t₂) ∧ t = t₁ ++ t₂ := by
  obtain ⟨t₁, t₂, s₁, h₁, h₂, e⟩ := Exec.seq_inv (Exec.block_append.mp (Exec.block h))
  cases h₁ with | block h₁ => cases h₂ with | block h₂ => exact ⟨s₁, t₁, t₂, h₁, h₂, e⟩

theorem execBlock_append_of {l l' : List Instr} {s s₁ s' : State} {t₁ t₂ : List Leak}
    (h₁ : execBlock isa l s = some (s₁, t₁)) (h₂ : execBlock isa l' s₁ = some (s', t₂)) :
    execBlock isa (l ++ l') s = some (s', t₁ ++ t₂) := by
  cases Exec.block_append.mpr (.seq (.block h₁) (.block h₂)) with | block h => exact h

theorem outlineBlock_ok {fs : List Shared} (hfs : ∀ f ∈ fs, f.Ok) : ∀ {n : Nat} {acc l : List Instr}
    {D D' : List Reg} {v₀ s v s' : State} {t₀ t : List Leak}, deadBlock fs n l D = some D' →
    execBlock isa acc.reverse v₀ = some (v, t₀) → Eqv D s v → execBlock isa l s = some (s', t) →
    ∃ v', Exec isa (outlineBlock fs n acc l).inlineAll v₀ (t₀ ++ t) v' ∧ Eqv D' s' v'
  | 0, acc, l, D, D', v₀, s, v, s', t₀, t, hd, h₀, h, he => by
    obtain ⟨v', h₁, h₂⟩ := execBlock_deadSteps hd h he
    exact ⟨v', .block (execBlock_append_of h₀ h₁), h₂⟩
  | n + 1, acc, [], D, D', v₀, s, v, s', t₀, t, hd, h₀, h, he => by
    cases hd; cases he
    exact ⟨v, by rw [List.append_nil]; exact .block h₀, h⟩
  | n + 1, acc, i :: l, D, D', v₀, s, v, s', t₀, t, hd, h₀, h, he => by
    simp only [deadBlock] at hd
    simp only [outlineBlock]
    cases hf : findShared fs i l with
    | none =>
      rw [hf] at hd
      simp only [Option.bind_eq_some_iff] at hd ⊢
      obtain ⟨D₁, hd₁, hd⟩ := hd
      obtain ⟨s₁, t₁, t₂, e₁, e₂, rfl⟩ := execBlock_append_some (l := [i]) (l' := l) he
      obtain ⟨v₁, h₁, h₂⟩ := execBlock_deadSteps (l := [i]) (D' := D₁) (by simp only [deadSteps, hd₁]; rfl) h e₁
      rw [← List.append_assoc]
      exact outlineBlock_ok hfs hd (by rw [List.reverse_cons]; exact execBlock_append_of h₀ h₁) h₂ e₂
    | some p =>
      obtain ⟨f, k, args⟩ := p
      rw [hf] at hd
      simp only [Option.bind_eq_some_iff] at hd ⊢
      obtain ⟨D₁, hd₁, hd⟩ := hd
      obtain ⟨hok, hsite⟩ := findShared_ok hfs hf
      rw [← List.take_append_drop k (i :: l)] at he
      obtain ⟨s₁, t₁, t₂, e₁, e₂, rfl⟩ := execBlock_append_some he
      obtain ⟨v₁, h₁, h₂⟩ := execBlock_deadSteps hd₁ h e₁
      obtain ⟨v₂, h₃, h₄⟩ := hok _ _ _ hsite _ _ _ h₁
      obtain ⟨u, u₁, u₂, g₁, g₂, rfl⟩ := execBlock_append_some h₃
      obtain ⟨v', h₅, h₆⟩ := outlineBlock_ok hfs (acc := []) hd rfl
        (h₂.trans (subset_addRegs_left _ _) (subset_addRegs_right _ _) h₄) e₂
      refine ⟨v', ?_, h₆⟩
      simp only [Code.inlineAll]
      rw [show t₀ ++ (u₁ ++ u₂ ++ t₂) = (t₀ ++ u₁) ++ (u₂ ++ ([] ++ t₂)) by simp]
      exact .seq (.block (execBlock_append_of h₀ g₁)) (.seq (.block g₂) h₅)

/-- What `Code.dead` says of the runs of a code and another. -/
def Follows (f : List Reg → Option (List Reg)) (a b : Prog isa) : Prop :=
  ∀ (D D' : List Reg) (s v s' : State) (t : List Leak), f D = some D' → Eqv D s v → Exec isa a s t s' →
    ∃ v', Exec isa b v t v' ∧ Eqv D' s' v'

theorem deadLoop_spec {f : List Reg → Option (List Reg)} : ∀ {n : Nat} {D D' : List Reg}, deadLoop f n D = some D' →
    ∃ I, D ⊆ I ∧ f I = some D' ∧ D' ⊆ I
  | 0, _, _, h => by cases h
  | n + 1, D, D', h => by
    simp only [deadLoop, Option.bind_eq_some_iff] at h
    obtain ⟨E, hE, h⟩ := h
    split at h
    · rename_i ha
      cases h
      exact ⟨D, List.Subset.refl _, hE, fun r hr => by simpa using List.all_eq_true.mp ha r hr⟩
    · obtain ⟨I, h₁, h₂, h₃⟩ := deadLoop_spec h
      exact ⟨I, (subset_addRegs_left _ _).trans h₁, h₂, h₃⟩

theorem Follows.loop {f : List Reg → Option (List Reg)} {a b : Prog isa} {c : Cond} {n : Nat} (h : Follows f a b) :
    Follows (deadLoop f n) (.loop a c) (.loop b c) := by
  intro D D' s v s' t hd hv he
  obtain ⟨I, h₁, h₂, h₃⟩ := deadLoop_spec hd
  replace hv := hv.mono h₁
  generalize hp : (Code.loop a c : Prog isa) = p at he
  induction he generalizing v with
  | loopExit e hc =>
    cases hp
    obtain ⟨v', e', hv'⟩ := h _ _ _ _ _ _ h₂ hv e
    exact ⟨v', .loopExit e' ((hv'.eval c).trans hc), hv'⟩
  | loopNext e hc _ _ ih =>
    cases hp
    obtain ⟨v₁, e', hv₁⟩ := h _ _ _ _ _ _ h₂ hv e
    obtain ⟨v', e₂, hv'⟩ := ih _ (hv₁.mono h₃) rfl
    exact ⟨v', .loopNext e' ((hv₁.eval c).trans hc) e₂, hv'⟩
  | _ => cases hp

theorem Follows.outline {F : String → List Shared} {H : Prog isa → Bool} (hF : ∀ n, ∀ f ∈ F n, f.Ok) : ∀ {fs : List Shared},
    (∀ f ∈ fs, f.Ok) → ∀ c : Prog isa, Follows (c.dead F H fs) c.inlineAll (c.outline F H fs).inlineAll
  | fs, hfs, .block l => fun D D' s v s' t hd hv he => by
    cases he with | block he =>
      simp only [Code.dead] at hd
      simp only [Code.outline]
      cases hn : noHead (headsOf fs) l with
      | true =>
        rw [hn, Bool.cond_true, deadPlain_eq] at hd
        obtain ⟨v', h₁, h₂⟩ := execBlock_deadSteps hd hv he
        exact ⟨v', .block h₁, h₂⟩
      | false =>
        rw [hn] at hd
        exact outlineBlock_ok hfs (acc := []) hd rfl hv he
  | fs, hfs, .seq a b => fun D D' s v s' t hd hv he => by
    replace hfs : ∀ f ∈ (bif H (.seq a b) then [] else fs), f.Ok := by
      cases H (.seq a b)
      · exact hfs
      · exact fun _ h => absurd h List.not_mem_nil
    simp only [Code.dead, Option.bind_eq_some_iff] at hd
    obtain ⟨D₁, hd₁, hd₂⟩ := hd
    cases he with
    | seq e₁ e₂ =>
      obtain ⟨v₁, g₁, hv₁⟩ := Follows.outline hF hfs a _ _ _ _ _ _ hd₁ hv e₁
      obtain ⟨v₂, g₂, hv₂⟩ := Follows.outline hF hfs b _ _ _ _ _ _ hd₂ hv₁ e₂
      exact ⟨v₂, .seq g₁ g₂, hv₂⟩
  | _, hfs, .ite c a b => fun D D' s v s' t hd hv he => by
    simp only [Code.dead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨D₁, hd₁, D₂, hd₂, rfl⟩ := hd
    cases he with
    | iteT hc e =>
      obtain ⟨v₁, g, hv₁⟩ := Follows.outline hF hfs a _ _ _ _ _ _ hd₁ hv e
      exact ⟨v₁, .iteT ((hv.eval c).trans hc) g, hv₁.mono (subset_addRegs_left _ _)⟩
    | iteF hc e =>
      obtain ⟨v₁, g, hv₁⟩ := Follows.outline hF hfs b _ _ _ _ _ _ hd₂ hv e
      exact ⟨v₁, .iteF ((hv.eval c).trans hc) g, hv₁.mono (subset_addRegs_right _ _)⟩
  | _, hfs, .loop b _ => (Follows.outline hF hfs b).loop
  | _, _, .call n b => Follows.outline hF (hF n) b
  | _, _, .frame .. => fun D D' s v s' t hd hv he => by
    cases D with
    | nil => cases hd; cases hv; exact ⟨_, he, rfl⟩
    | cons => cases hd
  | _, _, .icall .. => fun D D' s v s' t hd hv he => by
    cases D with
    | nil => cases hd; cases hv; exact ⟨_, he, rfl⟩
    | cons => cases hd

/-- With its calls inlined, `c.outline F H fs` runs as `c` does, if no register it leaves different is read. -/
theorem SameRuns.outline {F : String → List Shared} {H : Prog isa → Bool} (hF : ∀ n, ∀ f ∈ F n, f.Ok) {fs : List Shared}
    (hfs : ∀ f ∈ fs, f.Ok) {c : Prog isa} (h : c.dead F H fs [] = some []) :
    SameRuns c.inlineAll (c.outline F H fs).inlineAll := by
  intro s t s' he
  obtain ⟨v, hv, e⟩ := Follows.outline hF hfs c _ _ _ _ _ _ h (show Eqv [] s s from rfl) he
  cases e
  exact hv

end VG.X86_64
