module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.Offset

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

/-- As `Exec.of_inline_in`, from the state narrowed to the readable regions
`rd` and the writable regions `wr`. -/
theorem Exec.of_inline_rdwr {c : Prog isa} (hc : c.InlineOk = true) {s b : State} {t : List Leak}
    {rd wr : List Region} (hr : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr)
    (hd : ∀ r ∈ rd ++ wr, r.Disjoint (hole (s.gpr .rsp)))
    (h : Exec isa c.inline (s.withRegions rd wr) t b) :
    ∃ hv u ta, Exec isa c s ta ((b.patch (hole (s.gpr .rsp)) hv u).withRegions s.rd s.wr) ∧
      b.gpr .rsp = s.gpr .rsp ∧ Lifts (s.gpr .rsp - 8) c ta t := by
  obtain ⟨hv, u, ta, he, hsp, hl⟩ := Exec.of_inline hc h (fun q hq => hd q hq)
  exact ⟨hv, u, ta, (regionModel.inline he hr hw).1, hsp, hl⟩

/-- The return address of a call that the called code makes. -/
theorem hole_callee {sp x : Addr} (hx : (hole (sp - 8)).Contains x 1) : (below sp 16).Contains x 1 := by
  simp only [hole, Region.Contains] at hx ⊢
  bv_omega

/-- A call of code whose own calls can be inlined does what its inlined form
does from the state narrowed to `rd` and `wr`, which the 16 bytes of the
return addresses are apart from, but for those bytes and `rsp`. -/
theorem WP.call_inline_in {c : Prog isa} (hc : c.InlineOk = true) {name : String} {s : State}
    {rd wr : List Region} (hr : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr)
    (hd : ∀ r ∈ rd ++ wr, (below (s.gpr .rsp) 16).Disjoint r) {Q : State → Prop}
    (h : WP isa c.inline (s.callEntry.withRegions rd wr) fun b =>
      Q b ∧ ∀ x, (below (s.gpr .rsp) 16).Contains x 1 → b.mem x = s.callEntry.mem x) :
    WP isa (.call name c) s fun t => ∃ b, Q b ∧ (∀ r, r ≠ .rsp → t.gpr r = b.gpr r) ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      ∀ x, ¬ (below (s.gpr .rsp) 16).Contains x 1 → t.mem x = b.mem x := by
  obtain ⟨tr, b, he, hq, hm⟩ := h
  have hh : ∀ x, (hole (s.callEntry.gpr .rsp)).Contains x 1 → (below (s.gpr .rsp) 16).Contains x 1 := by
    intro x hx; rw [State.callEntry_rsp] at hx; exact hole_callee hx
  obtain ⟨hv, u, ta, he', hsp, -⟩ := Exec.of_inline_rdwr (s := s.callEntry) hc hr hw
    (fun r h x hx hx' => hd r h x (hh x hx') hx) he
  apply WP.callBody
  refine ⟨ta, _, he', hsp.trans (State.callEntry_rsp s), ?_, b, hq, fun r hr => ?_, ?_, rfl, rfl, fun x hx => ?_⟩
  · have hr : ((b.patch (hole (s.callEntry.gpr .rsp)) hv u).withRegions s.callEntry.rd s.callEntry.wr).mem.readW
        (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
      apply Mem.readW_congr
      intro i hi
      have hi' : i < 8 := hi
      have hn : ¬ (hole (s.callEntry.gpr .rsp)).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 := by
        rw [State.callEntry_rsp]
        simp only [hole, Region.Contains]
        bv_omega
      rw [State.withRegions_mem, State.patch_mem hn]
      apply hm
      simp only [Region.Contains]
      bv_omega
    rw [hr, State.callEntry_mem, Mem.readW_writeW_self64]
  · simp only [State.setReg, hr, ite_false, State.withRegions_gpr, State.patch_gpr]
  · simp [State.setReg]
  · exact State.patch_mem (u := u) fun hx' => hx (hh x hx')

/-- A call of code whose own calls can be inlined leaks what its inlined form
leaks from the narrowed states. -/
theorem RelCT.call_inline_in {c : Prog isa} (hc : c.InlineOk = true) {name : String}
    {P N : State → State → Prop}
    (hN : ∀ s₁ s₂, P s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp ∧ ∃ rd₁ wr₁ rd₂ wr₂,
      N (s₁.callEntry.withRegions rd₁ wr₁) (s₂.callEntry.withRegions rd₂ wr₂) ∧
      (Covers (rd₁ ++ wr₁) (s₁.rd ++ s₁.wr) ∧ Covers wr₁ s₁.wr ∧
        (∀ r ∈ rd₁ ++ wr₁, (below (s₁.gpr .rsp) 16).Disjoint r) ∧
        WP isa c.inline (s₁.callEntry.withRegions rd₁ wr₁) fun _ => True) ∧
      (Covers (rd₂ ++ wr₂) (s₂.rd ++ s₂.wr) ∧ Covers wr₂ s₂.wr ∧
        (∀ r ∈ rd₂ ++ wr₂, (below (s₂.gpr .rsp) 16).Disjoint r) ∧
        WP isa c.inline (s₂.callEntry.withRegions rd₂ wr₂) fun _ => True))
    (hct : RelCT isa N c.inline fun _ _ => True) : RelCT isa P (.call name c) fun _ _ => True := by
  refine RelCT.callBody (R := fun a b => ∃ s₁ s₂, P s₁ s₂ ∧ a = s₁.callEntry ∧ b = s₂.callEntry) ?_
    (fun s₁ s₂ h => ⟨s₁, s₂, h, rfl, rfl⟩) (fun s₁ s₂ h => (hN s₁ s₂ h).1)
  rintro _ _ t₁ t₂ s₁' s₂' ⟨s₁, s₂, hp, rfl, rfl⟩ e₁ e₂
  obtain ⟨hsp, rd₁, wr₁, rd₂, wr₂, hn, ⟨hr₁, hw₁, hd₁, tb₁, b₁, f₁, -⟩, ⟨hr₂, hw₂, hd₂, tb₂, b₂, f₂, -⟩⟩ := hN s₁ s₂ hp
  have hh {s : State} : ∀ x, (hole (s.callEntry.gpr .rsp)).Contains x 1 → (below (s.gpr .rsp) 16).Contains x 1 := by
    intro x hx; rw [State.callEntry_rsp] at hx; exact hole_callee hx
  obtain ⟨_, _, ta₁, a₁, _, l₁⟩ := Exec.of_inline_rdwr (s := s₁.callEntry) hc hr₁ hw₁
    (fun r h x hx hx' => hd₁ r h x (hh x hx') hx) f₁
  obtain ⟨_, _, ta₂, a₂, _, l₂⟩ := Exec.of_inline_rdwr (s := s₂.callEntry) hc hr₂ hw₂
    (fun r h x hx hx' => hd₂ r h x (hh x hx') hx) f₂
  obtain ⟨rfl, -⟩ := Exec.det e₁ a₁
  obtain ⟨rfl, -⟩ := Exec.det e₂ a₂
  have ht := (hct _ _ tb₁ tb₂ b₁ b₂ hn f₁ f₂).1
  subst ht
  rw [State.callEntry_rsp, hsp, ← State.callEntry_rsp] at l₁
  exact ⟨l₁.unique l₂, trivial⟩

/-- A buffer's bytes, each a region. -/
def byteRegions (p : Addr) (n : Nat) : List Region :=
  (List.range n).map fun i => ⟨p + BitVec.ofNat 64 i, 1⟩

theorem mem_byteRegions {p : Addr} {n : Nat} {r : Region} (h : r ∈ byteRegions p n) :
    ∃ i < n, r = ⟨p + BitVec.ofNat 64 i, 1⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem covers_byteRegions {p : Addr} {n : Nat} {rs : List Region}
    (h : ∀ i < n, InRegions rs (p + BitVec.ofNat 64 i) 1) : Covers (byteRegions p n) rs :=
  Covers.of_forall fun r hr => by
    obtain ⟨i, hi, rfl⟩ := mem_byteRegions hr
    exact Covers.one (h i hi)

theorem in_byteRegions {p : Addr} {n i : Nat} (hi : i < n) :
    InRegions (byteRegions p n) (p + BitVec.ofNat 64 i) 1 :=
  ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, Region.contains_self _ _⟩

theorem disjoint_byteRegions {p : Addr} {n : Nat} {R : Region} (h : R.Disjoint ⟨p, n⟩) :
    ∀ r ∈ byteRegions p n, R.Disjoint r := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := mem_byteRegions hr
  exact h.sub_right (Offset.sub_base p hi)

end VG.X86_64
