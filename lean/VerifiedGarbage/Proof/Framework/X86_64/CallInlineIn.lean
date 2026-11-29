module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# Calls as inlined code, within some of the regions

`WP.of_inline` and `RelCT.of_inline` for a state whose regions may overlap
the 8 bytes below `rsp`, but where the code needs only the regions `rs`, which
do not: what the inlined code does from the state narrowed to `rs`, the code
does from the state.
-/

@[expose] public section

namespace VG.X86_64

private theorem clear_in {s : State} {rs : List Region} (hd : ∀ r ∈ rs, r.Disjoint (hole (s.gpr .rsp))) :
    Clear (hole ((s.withRegions [] rs).gpr .rsp)) (s.withRegions [] rs) := fun q hq => hd q (by
  rwa [State.withRegions_rd, State.withRegions_wr, List.nil_append] at hq)

theorem Exec.of_inline_in {c : Prog isa} (hc : c.InlineOk = true) {s b : State} {t : List Leak} {rs : List Region}
    (hr : Covers rs s.wr) (hd : ∀ r ∈ rs, r.Disjoint (hole (s.gpr .rsp)))
    (h : Exec isa c.inline (s.withRegions [] rs) t b) :
    ∃ hv u ta, Exec isa c s ta ((b.patch (hole (s.gpr .rsp)) hv u).withRegions s.rd s.wr) ∧
      b.gpr .rsp = s.gpr .rsp ∧ Lifts (s.gpr .rsp - 8) c ta t := by
  obtain ⟨hv, u, ta, he, hsp, hl⟩ := Exec.of_inline hc h (clear_in hd)
  obtain ⟨he', -⟩ := regionModel.inline he (fun a n h => by
    obtain ⟨q, hq, hc⟩ := hr a n (by simpa using h)
    exact ⟨q, List.mem_append_right _ hq, hc⟩) hr
  exact ⟨hv, u, ta, he', hsp, hl⟩

/-- Code whose calls can be inlined does what its inlined form does from the
state narrowed to `rs`, but for the return address and the unknowns. -/
theorem WP.of_inline_in {c : Prog isa} (hc : c.InlineOk = true) {s : State} {rs : List Region}
    (hr : Covers rs s.wr) (hd : ∀ r ∈ rs, r.Disjoint (hole (s.gpr .rsp))) {Q : State → Prop}
    (h : WP isa c.inline (s.withRegions [] rs) Q) :
    WP isa c s fun t => ∃ b hv u, t = (b.patch (hole (s.gpr .rsp)) hv u).withRegions s.rd s.wr ∧
      b.gpr .rsp = s.gpr .rsp ∧ Q b := by
  obtain ⟨t, b, he, hq⟩ := h
  obtain ⟨hv, u, ta, he', hsp, -⟩ := Exec.of_inline_in hc hr hd he
  exact ⟨ta, _, he', b, hv, u, rfl, hsp, hq⟩

/-- Code whose calls can be inlined leaks what its inlined form leaks from
the states narrowed to `rs₁` and `rs₂`. -/
theorem RelCT.of_inline_in {c : Prog isa} (hc : c.InlineOk = true) {P N : State → State → Prop}
    (hN : ∀ s₁ s₂, P s₁ s₂ → ∃ rs₁ rs₂, Covers rs₁ s₁.wr ∧ Covers rs₂ s₂.wr ∧
      (∀ r ∈ rs₁, r.Disjoint (hole (s₁.gpr .rsp))) ∧ (∀ r ∈ rs₂, r.Disjoint (hole (s₂.gpr .rsp))) ∧
      (∃ t s', Exec isa c.inline (s₁.withRegions [] rs₁) t s') ∧
      (∃ t s', Exec isa c.inline (s₂.withRegions [] rs₂) t s') ∧
      s₁.gpr .rsp = s₂.gpr .rsp ∧ N (s₁.withRegions [] rs₁) (s₂.withRegions [] rs₂))
    (hct : RelCT isa N c.inline fun _ _ => True) : RelCT isa P c fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨rs₁, rs₂, hr₁, hr₂, hd₁, hd₂, ⟨tb₁, b₁, f₁⟩, ⟨tb₂, b₂, f₂⟩, hsp, hn⟩ := hN s₁ s₂ hp
  obtain ⟨_, _, ta₁, a₁, _, l₁⟩ := Exec.of_inline_in hc hr₁ hd₁ f₁
  obtain ⟨_, _, ta₂, a₂, _, l₂⟩ := Exec.of_inline_in hc hr₂ hd₂ f₂
  obtain ⟨rfl, -⟩ := Exec.det e₁ a₁
  obtain ⟨rfl, -⟩ := Exec.det e₂ a₂
  have ht := (hct _ _ tb₁ tb₂ b₁ b₂ hn f₁ f₂).1
  subst ht
  rw [hsp] at l₁
  exact ⟨l₁.unique l₂, trivial⟩

end VG.X86_64
