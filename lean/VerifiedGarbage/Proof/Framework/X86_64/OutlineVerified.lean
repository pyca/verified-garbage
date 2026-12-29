module

public import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
public import VerifiedGarbage.Proof.Framework.X86_64.Parts

/-!
# Verified code whose calls inlined run as other verified code's (x86-64)

`Verified.outlined`: where `c`, its calls inlined, runs as `b` does
(`SameRuns`, such as `SameRuns.outline` gives), `c` is verified if `b.inlineAll`
is correct and `b` constant time. Neither is checked again of `c`.
-/

@[expose] public section

namespace VG.X86_64

/-- The inlined form of constant-time code is constant time. -/
theorem _root_.VG.ConstantTime.to_inlineAll {b : Prog isa} {d : Nat} (hb : b.InlineOkN d = true) (hD : 8 * d < 2 ^ 64)
    {P : State → Prop} {Pub : State → State → Prop} (hclear : ∀ s, P s → Clear (holeN (s.gpr .rsp) d) s)
    (hpub : ∀ s₁ s₂, P s₁ → P s₂ → Pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp)
    (hct : ConstantTime isa P Pub b) : ConstantTime isa P Pub b.inlineAll := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂
  obtain ⟨_, _, ta₁, a₁, _, l₁⟩ := Exec.of_inlineAll hb hD e₁ (hclear s₁ p₁)
  obtain ⟨_, _, ta₂, a₂, _, l₂⟩ := Exec.of_inlineAll hb hD e₂ (hclear s₂ p₂)
  obtain rfl := hct s₁ s₂ _ _ _ _ p₁ p₂ hp a₁ a₂
  rw [hpub s₁ s₂ p₁ p₂ hp] at l₁
  exact (l₁.congr (slots := []) (fun _ h => absurd h List.not_mem_nil) hb).inj l₂

/-- Code that runs as constant-time code does, both with their calls inlined, is constant time. -/
theorem _root_.VG.ConstantTime.outlined {b c : Prog isa} {d : Nat} (hb : b.InlineOkN d = true) (hc : c.InlineOkN d = true)
    (hr : SameRuns b.inlineAll c.inlineAll) (hD : 8 * d < 2 ^ 64) {P : State → Prop} {Pub : State → State → Prop}
    (hrun : ∀ s, P s → ∃ t s', Exec isa b.inlineAll s t s') (hclear : ∀ s, P s → Clear (holeN (s.gpr .rsp) d) s)
    (hpub : ∀ s₁ s₂, P s₁ → P s₂ → Pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp)
    (hct : ConstantTime isa P Pub b) : ConstantTime isa P Pub c :=
  ConstantTime.of_inlineAll hc hD (fun s hs => let ⟨t, s', he⟩ := hrun s hs; ⟨t, s', hr s _ s' he⟩) hclear hpub
    (ConstantTime.of_same hr hrun (ConstantTime.to_inlineAll hb hD hclear hpub hct))

/-- `Verified.of_inlineAll_ct` of code that runs as `b` does, both with their calls inlined. -/
theorem Verified.outlined {b c : Prog isa} {d : Nat} (hb : b.InlineOkN d = true) (hc : c.InlineOkN d = true)
    (hr : SameRuns b.inlineAll c.inlineAll) (hD : 8 * d < 2 ^ 64) {k₀ k : Contract isa}
    (hcor : ∀ s, k₀.pre s → ∃ t s', Exec isa b.inlineAll s t s' ∧ abiPreserved s s' ∧ k₀.post s s')
    (hct : ConstantTime isa k₀.pre k₀.pub b) (himp : k₀.Implies k)
    (hclear : ∀ s, k.pre s → Clear (holeN (s.gpr .rsp) d) s)
    (hpost : ∀ s b hv u, k.pre s → k₀.post s b → k₀.post s (b.patch (holeN (s.gpr .rsp) d) hv u))
    (hrsp : ∀ s₁ s₂, k.pre s₁ → k.pre s₂ → k.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp) : Verified target c k := by
  refine ⟨fun s hs => ?_, ConstantTime.outlined hb hc hr hD
    (fun s hs => let ⟨t, s', he, _⟩ := hcor s (himp.pre s hs); ⟨t, s', he⟩) hclear hrsp fun s₁ s₂ _ _ _ _ h₁ h₂ hp =>
      hct s₁ s₂ _ _ _ _ (himp.pre _ h₁) (himp.pre _ h₂) (himp.pub _ _ h₁ h₂ hp), himp.sat⟩
  obtain ⟨t, b', he, ha, hp⟩ := hcor s (himp.pre s hs)
  obtain ⟨hv, u, ta, ha', _, _⟩ := Exec.of_inlineAll hc hD (hr _ _ _ he) (hclear s hs)
  exact ⟨ta, _, ha', abiPreserved_patchN hD hv u ha, himp.post s _ hs (hpost s b' hv u hs hp)⟩

/-- Calls nested at most `d` deep are at most `d + 1` deep. -/
theorem _root_.VG.Code.OkN_succ {slots : List (Int × String)} {c : Prog isa} {d : Nat} {inner : Bool}
    (h : c.OkN slots d inner = true) : c.OkN slots (d + 1) inner = true := by
  induction c generalizing d inner with
  | block _ => simpa only [Code.OkN] using h
  | seq a b iha ihb =>
    simp only [Code.OkN, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ t e iht ihe =>
    simp only [Code.OkN, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihe h.2⟩
  | loop b _ ih =>
    simp only [Code.OkN] at h ⊢
    exact ih h
  | call _ b ih =>
    cases d with
    | zero => simp only [Code.OkN, Bool.false_eq_true] at h
    | succ d =>
      simp only [Code.OkN] at h ⊢
      exact ih h
  | frame => simp only [Code.OkN, Bool.false_eq_true] at h
  | icall i n b nx ih _ =>
    obtain ⟨d', m, rfl, rfl, rfl, rfl, hm⟩ := Code.OkN_icall h
    simp only [Code.OkN, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- `Verified.outlined` of code whose calls call nothing, where `c`'s are two deep. -/
theorem Verified.outlined_inline {b c : Prog isa} (hb : b.InlineOk = true) (hc : c.InlineOkN 2 = true)
    (hr : SameRuns b.inlineAll c.inlineAll) {k₀ k : Contract isa}
    (hcor : ∀ s, k₀.pre s → ∃ t s', Exec isa b.inline s t s' ∧ abiPreserved s s' ∧ k₀.post s s')
    (hct : ConstantTime isa k₀.pre k₀.pub b) (himp : k₀.Implies k)
    (hclear : ∀ s, k.pre s → Clear (holeN (s.gpr .rsp) 2) s)
    (hpost : ∀ s b hv u, k.pre s → k₀.post s b → k₀.post s (b.patch (holeN (s.gpr .rsp) 2) hv u))
    (hrsp : ∀ s₁ s₂, k.pre s₁ → k.pre s₂ → k.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp) : Verified target c k :=
  have h := Code.inlineOkN_of_inlineOk hb
  Verified.outlined (Code.OkN_succ h.1) hc hr (by decide) (h.2 ▸ hcor) hct himp hclear hpost hrsp

/-- A contract with bytes of stack asks more than the same with none. -/
theorem Sig.pre_stack0_le {st : Nat} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa st leak).pre s) :
    (sig.contract (abi.withConsts (c :: cs)) pre post wa 0 leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨⟨hw, hdrop, hheld, hct, hal⟩, hrd, hwr, hpw, hres, hb, hp⟩ := h
    have hsub : ∀ r ∈ (abi.withConsts (c :: cs)).reserved 0 s, r ∈ (abi.withConsts (c :: cs)).reserved st s := by
      intro r hr; simp only [abi, Abi.withConsts, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inl hr
    refine ⟨⟨?_, hdrop, hheld, fun t ht => ⟨(hct t ht).1, (hct t ht).2.1, fun r hr => (hct t ht).2.2 r (hsub r hr)⟩, hal⟩,
      hrd, hwr, hpw, fun r hr => hres r (hsub r hr), hb, hp⟩
    exact abi_wf0_S _ _ s hw

/-- `Contract.Implies.stack16` for any number of bytes of stack. -/
theorem _root_.VG.Contract.Implies.stackS {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {st : Nat} {k₀ : Contract isa}
    (h : k₀.Implies (sig.contract (abi.withConsts (c :: cs)) pre post wa 0 leak))
    (hsat : ∃ s, (sig.contract (abi.withConsts (c :: cs)) pre post wa st leak).pre s) :
    k₀.Implies (sig.contract (abi.withConsts (c :: cs)) pre post wa st leak) :=
  ⟨fun s hs => h.pre s (Sig.pre_stack0_le hs), fun s s' hs hp => h.post s s' (Sig.pre_stack0_le hs) hp,
    fun s₁ s₂ h₁ h₂ hp => h.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp, hsat⟩

end VG.X86_64
