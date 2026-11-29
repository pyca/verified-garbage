module

public import VerifiedGarbage.Impl.Outline.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.Block

/-! # Code with its repeated code in functions, on x86-64

`Code.outline` (`Impl/Outline/X86_64.lean`) only replaces instructions of a
block by a call of a function that runs them: with the calls inlined, the code
runs as it did (`Exec.outline`), whatever the functions are. -/

@[expose] public section

namespace VG.X86_64

/-- Every run of `a` is one of `b`, but for what it leaks. -/
def Runs (a b : Prog isa) : Prop := ∀ s t s', Exec isa a s t s' → ∃ t', Exec isa b s t' s'

theorem Runs.refl (a : Prog isa) : Runs a a := fun _ t _ h => ⟨t, h⟩

theorem Runs.trans {a b c : Prog isa} (h : Runs a b) (h' : Runs b c) : Runs a c := fun s t s' e =>
  let ⟨t₁, e₁⟩ := h s t s' e
  h' s t₁ s' e₁

theorem Runs.seq {a a' b b' : Prog isa} (ha : Runs a a') (hb : Runs b b') : Runs (.seq a b) (.seq a' b') := by
  intro s t s' h
  cases h with
  | seq h₁ h₂ =>
    obtain ⟨_, e₁⟩ := ha _ _ _ h₁
    obtain ⟨_, e₂⟩ := hb _ _ _ h₂
    exact ⟨_, .seq e₁ e₂⟩

theorem Runs.ite {c : Cond} {a a' b b' : Prog isa} (ha : Runs a a') (hb : Runs b b') :
    Runs (.ite c a b) (.ite c a' b') := by
  intro s t s' h
  cases h with
  | iteT hc h => obtain ⟨_, e⟩ := ha _ _ _ h; exact ⟨_, .iteT hc e⟩
  | iteF hc h => obtain ⟨_, e⟩ := hb _ _ _ h; exact ⟨_, .iteF hc e⟩

theorem Runs.loop {c : Cond} {a a' : Prog isa} (ha : Runs a a') : Runs (.loop a c) (.loop a' c) := by
  intro s t s' h
  generalize hp : (Code.loop a c : Prog isa) = p at h
  induction h with
  | loopExit h hc => cases hp; obtain ⟨_, e⟩ := ha _ _ _ h; exact ⟨_, .loopExit e hc⟩
  | loopNext h hc _ _ ih =>
    cases hp
    obtain ⟨_, e⟩ := ha _ _ _ h
    obtain ⟨_, e'⟩ := ih rfl
    exact ⟨_, .loopNext e hc e'⟩
  | _ => cases hp

theorem Runs.frame {i j : Instr} {a a' : Prog isa} (ha : Runs a a') : Runs (.frame i a j) (.frame i a' j) := by
  intro s t s' h
  cases h with
  | frame h₁ h₂ h₃ => obtain ⟨_, e⟩ := ha _ _ _ h₂; exact ⟨_, .frame h₁ e h₃⟩

/-- A block split in two. -/
theorem Runs.split (l l' : List Instr) : Runs (.block (l ++ l')) (.seq (.block l) (.block l')) := by
  intro s t s' h
  have hw : WP isa (.block (l ++ l')) s (fun u => u = s') := ⟨t, s', h, rfl⟩
  rw [WP.block_append_iff] at hw
  obtain ⟨_, _, e₁, _, _, e₂, rfl⟩ := hw
  exact ⟨_, .seq e₁ e₂⟩

theorem Runs.outlineBlock (F : List OutFn) : ∀ (k : Nat) (acc l : List Instr),
    Runs (.block (acc.reverse ++ l)) (outlineBlock F k acc l).inlineAll
  | 0, _, _ => Runs.refl _
  | _ + 1, acc, [] => by rw [List.append_nil]; exact Runs.refl _
  | k + 1, acc, i :: l => by
    unfold X86_64.outlineBlock
    split
    · have := Runs.outlineBlock F k (i :: acc) l
      rwa [List.reverse_cons, List.append_assoc] at this
    · rename_i f _
      refine (Runs.split _ _).trans (Runs.seq (Runs.refl _) ?_)
      rw [show i :: l = (i :: l.take f.len) ++ l.drop f.len by rw [List.cons_append, List.take_append_drop]]
      exact (Runs.split _ _).trans (Runs.seq (Runs.refl _) (Runs.outlineBlock F k [] _))

/-- `Code.outline` changes only what the code calls. -/
theorem Runs.outline (F : List OutFn) : ∀ c : Prog isa, Runs c.inlineAll (c.outline F).inlineAll
  | .block l => Runs.outlineBlock F l.length [] l
  | .seq a b => (Runs.outline F a).seq (Runs.outline F b)
  | .ite _ t e => (Runs.outline F t).ite (Runs.outline F e)
  | .loop b _ => (Runs.outline F b).loop
  | .call _ b => Runs.outline F b
  | .frame _ b _ => (Runs.outline F b).frame
  | .icall .. => Runs.refl _

/-- `Code.outlineOut` changes only what the code calls. -/
theorem Runs.outlineOut (F : List OutFn) : ∀ c : Prog isa, Runs c.inlineAll (c.outlineOut F).inlineAll
  | .block l => Runs.outlineBlock F l.length [] l
  | .seq a b => (Runs.outlineOut F a).seq (Runs.outlineOut F b)
  | .ite _ t e => (Runs.outlineOut F t).ite (Runs.outlineOut F e)
  | .loop _ _ => Runs.refl _
  | .call _ b => Runs.outlineOut F b
  | .frame _ b _ => (Runs.outlineOut F b).frame
  | .icall .. => Runs.refl _

/-- `Code.outlineBut` changes only what the code calls. -/
theorem Runs.outlineBut (keep : List String) (F : List OutFn) :
    ∀ c : Prog isa, Runs c.inlineAll (c.outlineBut keep F).inlineAll
  | .block l => Runs.outlineBlock F l.length [] l
  | .seq a b => (Runs.outlineBut keep F a).seq (Runs.outlineBut keep F b)
  | .ite _ t e => (Runs.outlineBut keep F t).ite (Runs.outlineBut keep F e)
  | .loop b _ => (Runs.outlineBut keep F b).loop
  | .call n b => by
    show Runs b.inlineAll (if keep.contains n then b else b.outlineBut keep F).inlineAll
    split
    · exact Runs.refl _
    · exact Runs.outlineBut keep F b
  | .frame _ b _ => (Runs.outlineBut keep F b).frame
  | .icall .. => Runs.refl _

/-- `Verified.of_inlineAll_ct` for code that runs as other code does
(`Runs.outline`). -/
theorem Verified.of_runs_ct {b c : Prog isa} (hr : Runs b.inlineAll c.inlineAll) {d : Nat}
    (hc : c.InlineOkN d = true) (hD : 8 * d < 2 ^ 64) {k₀ k : Contract isa}
    (hcor : ∀ s, k₀.pre s → ∃ t s', Exec isa b.inlineAll s t s' ∧ abiPreserved s s' ∧ k₀.post s s')
    (hct : ConstantTime isa k₀.pre k₀.pub c) (himp : k₀.Implies k)
    (hclear : ∀ s, k.pre s → Clear (holeN (s.gpr .rsp) d) s)
    (hpost : ∀ s b hv u, k.pre s → k₀.post s b → k₀.post s (b.patch (holeN (s.gpr .rsp) d) hv u)) :
    Verified target c k :=
  Verified.of_inlineAll_ct hc hD (fun s hs =>
    let ⟨_, s', he, ha, hp⟩ := hcor s hs
    let ⟨t, he'⟩ := hr s _ s' he
    ⟨t, s', he', ha, hp⟩) hct himp hclear hpost

/-- A contract with 16 bytes of stack asks more than the same with none. -/
theorem Sig.pre_stack0_16_abi {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {s : State} (h : (sig.contract abi pre post wa 16 leak).pre s) : (sig.contract abi pre post wa 0 leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨hw, hrd, hwr, hpw, hres, hb, hp⟩ := h
    have hsub : ∀ r ∈ abi.reserved 0 s, r ∈ abi.reserved 16 s := by
      intro r hr; simp only [abi, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inl hr
    exact ⟨abi_wf0_16 _ s hw, hrd, hwr, hpw, fun r hr => hres r (hsub r hr), hb, hp⟩

/-- `Contract.Implies.stack16`, under the calling convention without static tables. -/
theorem _root_.VG.Contract.Implies.stack16_abi {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {k₀ : Contract isa} (h : k₀.Implies (sig.contract abi pre post wa 0 leak))
    (hsat : ∃ s, (sig.contract abi pre post wa 16 leak).pre s) :
    k₀.Implies (sig.contract abi pre post wa 16 leak) :=
  ⟨fun s hs => h.pre s (Sig.pre_stack0_16_abi hs), fun s s' hs hp => h.post s s' (Sig.pre_stack0_16_abi hs) hp,
    fun s₁ s₂ h₁ h₂ hp => h.pub s₁ s₂ (Sig.pre_stack0_16_abi h₁) (Sig.pre_stack0_16_abi h₂) hp, hsat⟩

end VG.X86_64
