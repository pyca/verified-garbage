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

end VG.X86_64
