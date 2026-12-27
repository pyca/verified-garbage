module

public import VerifiedGarbage.Proof.Framework.AArch64.GoFill
public import VerifiedGarbage.Proof.Framework.AArch64.GoFrames
public import VerifiedGarbage.Proof.Framework.AArch64.VerifiedLr
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset

/-! # Functions with Go's frames are verified (AArch64) -/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64

/-! ## Without the memory -/

/-- `Outside`, but for the memory and the link register. -/
structure RegsEq (rb : Nat) (s₁ s₂ : State) : Prop where
  rd : s₁.rd = s₂.rd
  wr : s₁.wr = s₂.wr
  gpr : ∀ r, r ≠ .x0 → r ≠ .x30 → s₁.gpr r = s₂.gpr r
  res : s₁.gpr .x0 >>> rb = s₂.gpr .x0 >>> rb
  sp : s₁.sp = s₂.sp
  flags : s₁.c = s₂.c ∧ s₁.nf = s₂.nf ∧ s₁.zf = s₂.zf ∧ s₁.vf = s₂.vf
  dit : s₁.dit = s₂.dit
  v : s₁.v = s₂.v

/-- `NoResidue`, but for the memory, as the stack may hold secrets, and the link register. -/
def RegsClean (c : Prog isa) (k : Contract isa) (rb : Nat) : Prop :=
  ∀ s₁ s₂ t₁ t₂ s₁' s₂', k.pre s₁ → k.pre s₂ → k.pub s₁ s₂ → RegsEq 0 s₁ s₂ → s₁.gpr .x30 = s₂.gpr .x30 → s₁.unknowns = s₂.unknowns →
    Exec isa c s₁ t₁ s₁' → Exec isa c s₂ t₂ s₂' → RegsEq rb s₁' s₂'

/-- `clearedOf_agree`, for calls that change the link register. -/
theorem clearedOf_agreeLr {cl : Clear} {c : Prog isa} (hwf : cl.WF) (hkp : cl.Keeps c) {s₁ s₂ u₁ u₂ : State}
    {t₁ t₂ : List Leak} (f₁ : Exec isa c s₁ t₁ u₁) (f₂ : Exec isa c s₂ t₂ u₂)
    (ha₁ : abiPreservedLr s₁ u₁) (ha₂ : abiPreservedLr s₂ u₂) (hg : ∀ q, q ≠ .x0 → q ≠ .x30 → s₁.gpr q = s₂.gpr q)
    (hvv : s₁.v = s₂.v) (hdit : recAll (fun i => !i.writesDit) c = true)
    (hr₁ : Room (16 * c.aarch64Depth) s₁) (hr₂ : Room (16 * c.aarch64Depth) s₂) :
    (∀ q, q ≠ .x0 → q ≠ .x30 → (clearedOf false cl u₁).gpr q = (clearedOf false cl u₂).gpr q) ∧
      (clearedOf false cl u₁).v = (clearedOf false cl u₂).v ∧
      (clearedOf false cl u₁).c = (clearedOf false cl u₂).c ∧ (clearedOf false cl u₁).nf = (clearedOf false cl u₂).nf ∧
      (clearedOf false cl u₁).zf = (clearedOf false cl u₂).zf ∧ (clearedOf false cl u₁).vf = (clearedOf false cl u₂).vf := by
  have hpres : ∀ q, q ≠ .x0 → q ≠ .x30 → q ∉ allGprs → u₁.gpr q = u₂.gpr q := fun q h0 h30 hq => by
    by_cases hf : q = .x29
    · subst hf
      rw [Exec.fp_recAll (.of_recAll hdit) f₁ hr₁, Exec.fp_recAll (.of_recAll hdit) f₂ hr₂]; exact hg _ h0 h30
    have := preserved_of h0 hf hq
    rw [ha₁.1 q this h30, ha₂.1 q this h30]; exact hg q h0 h30
  have hlo : ∀ w ∈ hiVecs, (u₁.v w).extractLsb' 0 64 = (u₂.v w).extractLsb' 0 64 := fun w hw => by
    have := preservedV_of hw
    rw [ha₁.2.2 w this, ha₂.2.2 w this, hvv]
  have hX := clearedX1_agree hkp f₁ f₂ (hg .x1 (by decide) (by decide))
  have hvec : ∀ w, w ∉ cl.his → (w ∈ hiVecs ∨ w ∉ cl.vecs) → u₁.v w = u₂.v w := fun w hh hv => by
    have hk : (w ∈ allVecs ∧ w ∉ cl.vecs) ∨ (w ∈ hiVecs ∧ w ∉ cl.his) := by
      by_cases hi : w ∈ hiVecs
      · exact .inr ⟨hi, hh⟩
      · exact .inl ⟨vreg_cover w hi, hv.resolve_left hi⟩
    rw [hkp.vec w hk f₁, hkp.vec w hk f₂, hvv]
  simp only [clearedOf, Bool.false_eq_true, ite_false]
  refine ⟨fun q h0 h30 => ?_, ?_, rfl, ?_, ?_, rfl⟩
  · simp only [cleared]
    by_cases hq : q ∈ cl.gprs
    · simp only [hq, ↓reduceIte]
    · simp only [hq, ↓reduceIte]
      by_cases hga : q ∈ allGprs
      · rw [hkp.gpr q hga hq f₁, hkp.gpr q hga hq f₂]; exact hg q h0 h30
      · exact hpres q h0 h30 hga
  · funext w
    simp only [cleared, hX]
    by_cases hh : w ∈ cl.his
    · simp only [hh, ↓reduceIte]; exact setLane_hi0 (hlo w (hwf.his w hh))
    · by_cases hv : w ∈ cl.vecs
      · simp only [hh, hv, ↓reduceIte]
      · simp only [hh, hv, ↓reduceIte]; exact hvec w hh (.inr hv)
  · simp only [cleared, hX]
  · simp only [cleared, hX]

/-- The cleanup of a function of Go's leaves no secret in the registers. -/
theorem regsClean_goBody {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : VerifiedLr c k) (hrm : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : recAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) : RegsClean (goBody rb cl c) k rb := by
  intro s₁ s₂ t₁ t₂ s₁'' s₂'' h₁ h₂ hp ho _ hu e₁ e₂
  have run : ∀ s t s'', k.pre s → Exec isa (goBody rb cl c) s t s'' →
      ∃ (t' : List Leak) (u : State) (g : Reg → BitVec 64), Exec isa c s t' u ∧ abiPreservedLr s u ∧
        (∀ q, q ≠ .x0 → g q = (clearedOf false cl u).gpr q) ∧ g .x0 >>> rb = (0 : BitVec 64) ∧
        s'' = { clearedOf false cl u with gpr := g } := by
    intro s t s'' hs e
    obtain ⟨t', u, f, ha, -⟩ := hv.1 s hs
    cases e with
    | seq ea eb' =>
    cases ea with
    | seq ec ecl =>
    obtain ⟨-, rfl⟩ := Exec.det f ec
    obtain ⟨-, rfl⟩ := Exec.det (clearCode_run hwf u) ecl
    cases eb' with
    | block hb' =>
    obtain ⟨g, hg, hgq, hg0, -⟩ := retFix_hi hrb (clearedOf false cl u)
    rw [hg] at hb'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨t', u, g, f, ha, hgq, hg0, rfl⟩
  obtain ⟨t₁', u₁, g₁, f₁, ha₁, hgq₁, hg0₁, rfl⟩ := run s₁ t₁ s₁'' h₁ e₁
  obtain ⟨t₂', u₂, g₂, f₂, ha₂, hgq₂, hg0₂, rfl⟩ := run s₂ t₂ s₂'' h₂ e₂
  obtain ⟨hrd₁, hwr₁, hsp₁⟩ := Exec.rdwr f₁
  obtain ⟨hrd₂, hwr₂, hsp₂⟩ := Exec.rdwr f₂
  obtain ⟨fr₁, fw₁, fs₁, -, fd₁⟩ := clearedOf_frame false cl u₁
  obtain ⟨fr₂, fw₂, fs₂, -, fd₂⟩ := clearedOf_frame false cl u₂
  obtain ⟨Ag, Av, Ac, An, Az, Af⟩ := clearedOf_agreeLr hwf hkp f₁ f₂ ha₁ ha₂ ho.gpr ho.v hdit ((hrm s₁ h₁).mono hd) ((hrm s₂ h₂).mono hd)
  exact ⟨fr₁.trans (hrd₁.trans (ho.rd.trans (hrd₂.symm.trans fr₂.symm))), fw₁.trans (hwr₁.trans (ho.wr.trans (hwr₂.symm.trans fw₂.symm))),
    fun q hq0 h30 => (hgq₁ q hq0).trans ((Ag q hq0 h30).trans (hgq₂ q hq0).symm), hg0₁.trans hg0₂.symm,
    fs₁.trans (hsp₁.trans (ho.sp.trans (hsp₂.symm.trans fs₂.symm))), ⟨Ac, An, Az, Af⟩,
    fd₁.trans ((Exec.dit_of_noSet (noSet_of_recAll hdit) f₁).trans (ho.dit.trans ((Exec.dit_of_noSet (noSet_of_recAll hdit) f₂).symm.trans fd₂.symm))), Av⟩

/-- Nor does it in a frame that holds a frame record. -/
theorem RegsClean.framed {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {c : Prog isa} {n rb : Nat} (hA : FrameAbi A)
    (hl : LocalContract A sig K) (hv : VerifiedLr c (K n)) (h : RegsClean c (K n) rb)
    (hk : (sig.words A.ptrBits).length ≤ 8) : RegsClean (framed c) (K (n + 16)) rb := by
  obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
  rw [hK] at hv h
  rw [hK]
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho h30 hu e₁ e₂
  obtain ⟨u₁, v₁, m₁, f₁, -, -, x₁, -⟩ := framed_runsLr hA hv hk h₁
  obtain ⟨u₂, v₂, m₂, f₂, -, -, x₂, -⟩ := framed_runsLr hA hv hk h₂
  obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
  have hi : RegsEq 0 (inner s₁) (inner s₂) :=
    ⟨ho.rd, ho.wr, fun r hr hr' => by simp only [inner]; rw [hsp, ho.gpr r hr hr'], ho.res, by simp only [inner]; rw [hsp], ho.flags, ho.dit, ho.v⟩
  have o := h _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' hi h30 hu f₁ f₂
  rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
  refine ⟨ho.rd, ho.wr, fun r hr hr' => ?_, o.res, hsp, o.flags, o.dit, o.v⟩
  simp only [framedEnd]
  rw [h30, ho.gpr .x29 (by decide) (by decide), o.gpr r hr hr']

/-! ## The function itself -/

/-- What `Verified`'s runs of `b` say of `b'`, a function of Go's: from every state that agrees with `s₀` on
what is public, and on what is left below its stack pointer. -/
theorem go_run {b b' : Prog isa} {k k' : Contract isa} {D : Nat}
    (hsim : ∀ {s s' t}, Exec isa b s t s' → ∀ lo, lo + D ≤ s.sp.toNat → ∃ R, SimX true false false R b b' s t lo s.sp)
    (h : VerifiedLr b k) (hd : 16 * b.aarch64Depth ≤ D) (hk : GhostOk k k' D)
    (hlr : ∀ s u y, k.post s (u.lr y) → k.post s u) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames b, s₁.syms n = s₂.syms n) :
    ∀ s₀, k'.pre s₀ → ∃ t', ∀ (f r : BitVec 64) (m₀ : Mem) W, ∃ (U : Nat → BitVec 64) (α : Ghost) (V : Nat → BitVec 64) (m₁ : Mem), Stk D s₀ α ∧ ∀ s, k'.pre s → k'.pub s₀ s →
      s.gpr .x29 = f → s.gpr .x30 = r → (∀ x, (∀ r ∈ s.rd ++ s.wr, ¬ r.Contains x 1) → s.mem x = m₀ x) → s.unknowns = W →
      ∃ t u y, Exec isa b (s.gh α U) t ((u.gh (fun _ => none) V).lr y) ∧ abiPreserved (s.gh α U) (u.gh (fun _ => none) V) ∧
        k.post (s.gh α U) (u.gh (fun _ => none) V) ∧ Exec isa b' s t' u ∧ u.gpr .x29 = f ∧ u.gpr .x30 = r ∧
        ∀ x, (∀ r ∈ s.rd ++ s.wr, ¬ r.Contains x 1) → u.mem x = if s₀.sp.toNat - D ≤ x.toNat ∧ x.toNat < s₀.sp.toNat then m₁ x else s.mem x := by
  obtain ⟨hcor, hct, -⟩ := h
  have hno : ∀ s, Stk D s fun _ => none := fun s x hx => absurd rfl hx
  intro s₀ h₀
  obtain ⟨t, σ₀', e₀, -, -⟩ := hcor _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀))
  have hroom := hk.room s₀ h₀
  obtain ⟨R, t', n, h⟩ := hsim e₀ (s₀.sp.toNat - D) (by show _ ≤ s₀.sp.toNat; omega_using [hroom])
  refine ⟨t', fun f r m₀ W => ?_⟩
  obtain ⟨m₁, h⟩ := h f r m₀ W
  -- The bytes the other code leaves are Go's.
  obtain ⟨β, hβ⟩ : ∃ β : Ghost, β = fun x => if s₀.sp.toNat - D ≤ x.toNat ∧ x.toNat < s₀.sp.toNat then some (m₁ x) else none := ⟨_, rfl⟩
  obtain ⟨U, α, hα, h⟩ := h f (fun m => W (m + n)) β fun x => by
    rw [hβ]
    show (if _ then _ else _) ≠ none ↔ _
    split
    · rename_i hx; exact ⟨fun _ => hx, fun _ => Option.some_ne_none _⟩
    · rename_i hx; exact ⟨fun h => absurd rfl h, fun h => absurd h hx⟩
  have hαs : Stk D s₀ α := fun x hx => (hα x).mp hx
  refine ⟨U, α, fun m => W (m + n), m₁, hαs, fun s hs hp hx hr hm hu => ?_⟩
  have hsp := hk.sp _ _ hp
  have hα' : Stk D s α := by unfold Stk; rw [← hsp]; exact hαs
  have hs' := hk.pre s α U hs hα'
  obtain ⟨t₂, σ', e, ha, hq⟩ := hcor _ hs'
  obtain rfl := hct _ _ _ _ _ _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀)) hs' (hk.pub _ _ _ _ _ _ h₀ hs hp (hno s₀) hα') e₀ e
  have hclr : Clr (s₀.sp.toNat - D) s₀.sp s := by have := hk.clr s hs; rw [← hsp] at this; exact this
  have hin : s.sr s₀.sp f α U s.wr = s.gh α U := by
    show ({ s.src s₀.sp f α U with wr := s.wr } : State) = _
    rw [hsp, ← hx, src_self]; rfl
  obtain ⟨u, y, e', hσ, h30, he⟩ := h s s.wr σ'
    ⟨hsp.symm, hx, hu, fun x h₁ h₂ => hm x fun q hq hx => hclr q hq x hx ⟨h₁, h₂⟩, nofun, hclr,
      fun q hq x hx hx' => hclr q hq x hx ⟨hx'.1, Nat.lt_of_lt_of_le hx'.2 (Nat.min_le_right _ _)⟩, .refl _⟩ hr (hf _ _ hp)
    (by show Exec isa b (s.sr s₀.sp f α U s.wr) t σ'; rw [hin]; exact e)
  have h30 := h30 rfl
  have hum : ov β u.mem = u.mem := funext fun x => by
    rw [hβ]
    simp only [ov]
    split
    · rename_i hx; exact (he.known x hx.1 hx.2).symm
    · rfl
  have hu' : σ' = (u.gh (fun _ => none) fun m => W (m + n)).lr y := by
    obtain ⟨u1, u2, u3⟩ := Exec.rdwr e'
    rw [hσ]
    refine congrArg (State.lr · y) ?_
    show ({ u.src s₀.sp f β _ with wr := s.wr } : State) = _
    rw [hsp, ← u3, ← he.fp, src_self, ← u2]
    simp only [State.gh, hum, ov_none]
  subst hu'
  refine ⟨t, u, y, e, ⟨fun q hq => ?_, ha.2⟩, hlr _ _ _ hq, e', he.fp, h30, fun x hx => ?_⟩
  · by_cases hq' : q = .x30
    · subst hq'; exact h30.trans hr.symm
    · exact (ite_eq_right hq').symm.trans (ha.1 q hq hq')
  split
  · rename_i h; exact he.known x h.1 h.2
  · rename_i hn
    have hf := Exec.frameSp e (by
      have := s₀.sp.isLt; omega_using [this, hroom, hd]) x fun q hq hc => ?_
    · exact hf.trans (ov_eq (by by_contra h; exact hn ((hα x).mp h)))
    · rcases List.mem_append.mp hq with hq | hq
      · exact hx q (List.mem_append_right _ hq) hc
      · rw [List.mem_singleton.mp hq] at hc
        have hc : (x - (s.sp - BitVec.ofNat 64 (16 * b.aarch64Depth))).toNat + 1 ≤ 16 * b.aarch64Depth := hc
        rw [← hsp] at hc
        have := s₀.sp.isLt
        bv_omega

theorem go_scrubbed {b b' : Prog isa} {k k' : Contract isa} {D rb : Nat}
    (hr : b'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false)
    (hsim : ∀ {s s' t}, Exec isa b s t s' → ∀ lo, lo + D ≤ s.sp.toNat → ∃ R, SimX true false false R b b' s t lo s.sp)
    (h : VerifiedLr b k) (hres : RegsClean b k rb) (hd : 16 * b.aarch64Depth ≤ D) (hk : GhostOk k k' D)
    (hlr : ∀ s u y, k.post s (u.lr y) → k.post s u) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ inames b, s₁.syms n = s₂.syms n) : VerifiedScrubbed target b' k' rb := by
  have hrun := go_run hsim h hd hk hlr hf
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hk.sat⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, (fun ty _ h => by cases ty <;> cases h),
    ⟨hr, fun s t s' hs e => ?_⟩⟩
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨U, α, V, _, hα, h⟩ := h _ _ s.mem _
    obtain ⟨t, u, _, -, ha, hq, e, -⟩ := h s hs (hk.refl s hs) rfl rfl (fun _ _ => rfl) rfl
    exact ⟨t', u, e, ha, hk.post s u α U V hs hα hq⟩
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨_, _, _, _, -, h'⟩ := h (s₁.gpr .x29) (s₁.gpr .x30) s₁.mem s₁.unknowns
    obtain ⟨_, _, _, -, -, -, x₁, -⟩ := h' s₁ h₁ (hk.refl s₁ h₁) rfl rfl (fun _ _ => rfl) rfl
    obtain ⟨_, _, _, _, -, h'⟩ := h (s₂.gpr .x29) (s₂.gpr .x30) s₂.mem s₂.unknowns
    obtain ⟨_, _, _, -, -, -, x₂, -⟩ := h' s₂ h₂ hp rfl rfl (fun _ _ => rfl) rfl
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨U, α, V, m₁, hα, h⟩ := h (s₁.gpr .x29) (s₁.gpr .x30) s₁.mem s₁.unknowns
    have h29 := ho.2.2.1 .x29 (by decide)
    have h30 := ho.2.2.1 .x30 (by decide)
    have hsp := hk.sp _ _ hp
    have hα' : Stk D s₂ α := by unfold Stk; rw [← hsp]; exact hα
    obtain ⟨u₁, v₁, w₁, f₁, -, -, x₁, y₁, l₁, z₁⟩ := h s₁ h₁ (hk.refl s₁ h₁) rfl rfl (fun _ _ => rfl) rfl
    obtain ⟨u₂, v₂, w₂, f₂, -, -, x₂, y₂, l₂, z₂⟩ := h s₂ h₂ hp h29.symm h30.symm
      (fun x hx => (ho.2.2.2.2.2.2.2.2.2.2.2 x (by rw [ho.1, ho.2.1]; exact hx)).symm) hu.symm
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂⟩ := ho
    have o := hres _ _ _ _ _ _ (hk.pre s₁ α U h₁ hα) (hk.pre s₂ α U h₂ hα') (hk.pub _ _ _ _ _ _ h₁ h₂ hp hα hα')
      ⟨r₁, r₂, fun q hq _ => r₃ q hq, r₄, r₅, ⟨r₆, r₇, r₈, r₉⟩, r₁₀, r₁₁⟩ h30 rfl f₁ f₂
    refine ⟨o.rd, o.wr, fun q hq => ?_, o.res, o.sp, o.flags.1, o.flags.2.1, o.flags.2.2.1, o.flags.2.2.2, o.dit, o.v, fun x hx => ?_⟩
    · by_cases hq' : q = .x30
      · subst hq'; exact l₁.trans l₂.symm
      · have := o.gpr q hq hq'
        simp only [State.lr, hq', ite_false] at this; exact this
    rw [(Exec.rdwr x₁).1, (Exec.rdwr x₁).2.1] at hx
    rw [z₁ x hx, z₂ x (by rw [← r₁, ← r₂]; exact hx), r₁₂ x hx]
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨_, _, _, _, -, h'⟩ := h (s.gpr .x29) (s.gpr .x30) s.mem s.unknowns
    obtain ⟨_, _, _, -, -, -, x, y, -⟩ := h' s hs (hk.refl s hs) rfl rfl (fun _ _ => rfl) rfl
    rw [(Exec.det e x).2]; exact y

/-! ## With its cleanup -/

theorem goOk_goBody {k rb : Nat} {cl : Clear} {c : Prog isa} (hwf : cl.WF) (h : goOk k c = true) :
    goOk k (goBody rb cl c) = true := by
  have h₁ : (clearsOf cl).all slotI = true := by
    simp only [clearsOf, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨fun r hr => ?_, fun _ _ => rfl⟩, by decide⟩, fun _ _ => rfl⟩
    exact List.all_eq_true.mp (show (allGprs.all fun r => slotI (.movz .x r 0 0)) = true by decide) r (hwf.gprs r hr)
  have h₂ : (retFix rb).all slotI = true := by unfold retFix; split <;> rfl
  show (goOk k c && (clearsOf cl).all slotI && (dataOf c == 0 || true) && (retFix rb).all slotI && (_ || true)) = true
  rw [h, h₁, h₂, Bool.or_true, Bool.or_true]; rfl

theorem dataOf_goBody (rb : Nat) (cl : Clear) (c : Prog isa) : dataOf (goBody rb cl c) = dataOf c := by
  show max (max (dataOf c) 0) 0 = _
  rw [Nat.max_zero, Nat.max_zero]

/-- Go's code of a function whose data, if it has any, a second frame record is above. -/
theorem goEntry_sim {rb : Nat} {cl : Clear} {c : Prog isa} (hwf : cl.WF) (hg : goable c = true) {N : Nat} (hN : 16 * c.aarch64Depth + (if dataOf c = 0 then 32 else 48) ≤ N) :
    ∀ {s s' t}, Exec isa (if dataOf c = 0 then goBody rb cl c else framed (goBody rb cl c)) s t s' → ∀ lo, lo + N ≤ s.sp.toNat →
      ∃ R, SimX true false false R (if dataOf c = 0 then goBody rb cl c else framed (goBody rb cl c)) (goEntry rb cl c) s t lo s.sp := by
  intro s s' t e lo hlo
  simp only [goable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hg
  have h₃ := goOk_goBody (rb := rb) (cl := cl) hwf h₃
  have hD := dataOf_goBody rb cl c
  have hB : (goBody rb cl c).aarch64Depth = c.aarch64Depth := by
    simp only [goBody, withRet, Code.aarch64Depth, depth_clearCode, Nat.max_zero]
  have hm := dataOf_le h₃
  rw [hD, hB] at hm
  have hsz := s.sp.isLt
  refine ⟨⟨0, 0⟩, ?_⟩
  unfold goEntry
  split at e <;> rename_i h0
  · rw [ite_eq_left h0] at hN
    rw [ite_eq_left h0, ite_eq_left h0]
    rw [h0] at h₃ hD
    have ha₁ : (s.sp - BitVec.ofNat 64 16).toNat = s.sp.toNat - 16 := toNat_sub_ofNat' (by omega_using [hN, hlo])
    generalize s.sp - BitVec.ofNat 64 16 = a₁ at ha₁
    have := goSim (goBody rb cl c) 0 h₃ rfl (Nat.zero_le _) (a := a₁) (lo := lo) (by omega_using [ha₁, hlo, hN])
      (by rw [hB]; omega_using [ha₁, hlo, hN]) (by omega_using [ha₁, hlo, hN]) e
    rw [show (dataOf (goBody rb cl c) != 0) = false by rw [hD]; rfl] at this
    exact .frame (a := a₁) (by omega_using [ha₁, hlo, hN]) (by omega_using [ha₁, hlo, hN]) (Nat.le_refl _) (toGo_tight h₃) this.toX
  · rw [ite_eq_right h0] at hN
    rw [ite_eq_right h0, ite_eq_right h0]
    have ha₁ : (s.sp - BitVec.ofNat 64 (dataOf c + 32)).toNat = s.sp.toNat - (dataOf c + 32) := toNat_sub_ofNat' (by omega_using [hN, hlo, hm])
    generalize s.sp - BitVec.ofNat 64 (dataOf c + 32) = a₁ at ha₁
    refine .frameData h₁ h₂ (a := a₁) (by omega_using [ha₁, hlo, hN, hm]) (by omega_using [ha₁, hlo, hN, hm]) (Nat.le_refl _) (toGo_tight h₃)
      (.peel (by omega_using [ha₁, hlo, hN, hm]) (by omega_using [ha₁, hlo, hN, hm]) (fun _ x hx => ?_) (fun e₂ hs₂ => ?_) e)
    · have hx : (x - (a₁ + BitVec.ofNat 64 16)).toNat + 1 ≤ dataOf c := hx
      bv_omega
    · refine (GoSim.run (goSim _) h₃ (by omega_using [h₁]) (by omega_using [h₂]) ?_ (by rw [hB]; omega_using [ha₁, hlo, hN]) (by omega_using [ha₁, hlo, hN, hm]) e₂).toX
      rw [hs₂, toNat_sub_ofNat' (by omega_using [ha₁, hlo, hN, hm])]
      omega_using [ha₁, hlo, hN, hm]

theorem goFrame_fpSafe (n : Nat) {b : Prog isa} (hb : b.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (goFrame n b).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  ⟨rfl, rfl, fun _ => ⟨keepsFp_strLrPre _, keepsFp_ldrLrPost _⟩, rfl, rfl, fun h => (Bool.noConfusion h),
    ⟨rfl, fun _ h => by cases h⟩, hb⟩

theorem block_fpSafe {is : List Instr} (h : ∀ i ∈ is, i.usesFp = false) :
    (Code.block is : Prog isa).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  cases is with
  | nil => rfl
  | cons i is => exact ⟨keepsFp (h i (List.mem_cons_self ..)), fun j hj => keepsFp (h j (List.mem_cons_of_mem _ hj))⟩

theorem slots_fpSafe {δ : Nat} {is : List Instr} (h : is.all slotI = true) :
    (Code.block (is.map (VG.Impl.Frame.AArch64.slot δ)) : Prog isa).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  block_fpSafe fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := slotI_fp (List.all_eq_true.mp h j hj)
    cases j <;> exact this

theorem zeroAt_fpSafe (o n : Nat) : (Code.block (zeroAt o n) : Prog isa).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  block_fpSafe fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; rfl

/-- A frame of a function of Go's without a frame record. -/
theorem lrFrame_fpSafe (n : Nat) {b : Prog isa} (hb : b.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (Code.frame (.strLrPre n) b (.ldrLrPost n) : Prog isa).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  ⟨rfl, rfl, fun _ => ⟨keepsFp_strLrPre _, keepsFp_ldrLrPost _⟩, hb⟩

theorem goFn_fpSafe {b b' : Prog isa} (h : GoFn b b')
    (ih : ∀ b₁, sizeOf b₁ ≤ sizeOf b → ∀ k, goOk k b₁ = true → (toGo k b₁).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    b'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  cases h with
  | @two b _ _ h₃ =>
    exact goFrame_fpSafe _ ⟨ih b (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) _ h₃, zeroAt_fpSafe _ _⟩
  | @one b _ h₂ => exact goFrame_fpSafe _ (ih b (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) _ h₂)
  | leaf h₁ h₂ => exact lrFrame_fpSafe _ ⟨slots_fpSafe (slotI_of_leaf (by omega_using [h₂]) (List.forall_mem_nil _) h₁), zeroAt_fpSafe _ _⟩
  | plain h₁ h₂ h₃ =>
    split
    · exact lrFrame_fpSafe _ (ih b (Nat.le_refl _) _ (goOk_shift 16 h₃ h₂ h₁))
    · exact ih b (Nat.le_refl _) _ h₃

theorem toGo_fpSafe : ∀ {c : Prog isa} {k : Nat}, goOk k c = true → (toGo k c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false
  | .block _, _, h => slots_fpSafe h
  | .seq a b, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    exact ⟨toGo_fpSafe h.1.1, toGo_fpSafe h.1.2⟩
  | .ite c a b, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    exact ⟨rfl, toGo_fpSafe h.1.2, toGo_fpSafe h.2⟩
  | .loop b c, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    exact ⟨rfl, toGo_fpSafe h.1.2⟩
  | .frame i b j, k, h => by
    unfold goOk at h
    split at h <;> first
      | (rename_i e; cases e; done)
      | skip
    · rename_i n b₁ m e
      cases e
      simp only [Bool.and_eq_true] at h
      simp only [toGo]
      exact toGo_fpSafe h.2
    · cases h
  | .call n b, k, h => by
    rw [goOk_call, Bool.and_eq_true] at h
    rw [toGo_call]
    exact ⟨rfl, goFn_fpSafe (goFnShape h.2) fun b₁ _ _ => toGo_fpSafe (c := b₁)⟩
  | .icall i n b nx, k, h => by
    rw [goOk_icall] at h
    simp only [Bool.and_eq_true] at h
    rw [toGo_icall]
    exact ⟨rfl, goFn_fpSafe (goFnShape h.1.1.2) fun b₁ _ _ => toGo_fpSafe (c := b₁), toGo_fpSafe h.2⟩
termination_by c => sizeOf c

theorem inames_goBody {rb : Nat} {cl : Clear} {c : Prog isa} : inames (goBody rb cl c) = inames c := by
  rw [goBody, inames_withRet, inames, inames_clearCode, List.append_nil]

/-- Code verified for a function is verified as a function of Go's, with its cleanup. Its stack is that of
the code's frames, a frame record of its own (two, if it keeps data), and 16 bytes that hold the frame pointer
the innermost function saves below its stack pointer. -/
theorem goVerified {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {c : Prog isa} {rb stack N : Nat} {cl : Clear}
    (hB : FrameAbi A) (hG : Ghosts A sig) (hl : LocalContract A sig K) (hv : VerifiedLr c (K stack))
    (hwf : cl.WF) (hkp : cl.Keeps c) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hok : ScrubAllOk (K stack) stack rb)
    (hdit : recAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hg : goable c = true) (hN : 16 * c.aarch64Depth + (if dataOf c = 0 then 32 else 48) ≤ N)
    (hsN : stack + 16 ≤ N) (hsat : ∃ s, (K N).pre s) :
    VerifiedScrubbed target (goEntry rb cl c) (K N) rb := by
  have hok₀ : ScrubAllOk (K stack) 0 rb := ⟨fun s hs => (hok.room s hs).mono (Nat.zero_le _),
    fun s u u' hs hq hm hr => hok.post s u u' hs hq (fun a _ => hm a (Nat.not_lt_zero _)) hr, hok.pub⟩
  have hv₁ : VerifiedLr (goBody rb cl c) (K stack) := VerifiedLr.scrubAllG0 hwf hv hrb hok₀
  have hc₁ : RegsClean (goBody rb cl c) (K stack) rb := regsClean_goBody hwf hkp hv hok.room hd hdit hrb
  have hd₁ : 16 * (goBody rb cl c).aarch64Depth ≤ stack := by
    simp only [goBody, withRet, Code.aarch64Depth, depth_clearCode, Nat.max_zero]; exact hd
  have hfp : (goEntry rb cl c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
    simp only [goable, Bool.and_eq_true] at hg
    have h := toGo_fpSafe (goOk_goBody (rb := rb) (cl := cl) hwf hg.2)
    unfold goEntry
    split
    · rename_i h0; rw [h0] at h; exact goFrame_fpSafe _ h
    · exact goFrame_fpSafe _ ⟨h, zeroAt_fpSafe _ _⟩
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  have hy' : ∀ s₁ s₂, (K N).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n := fun s₁ s₂ hp => by
    rw [hK] at hp; exact hy _ _ (contract_pub hp)
  have hlr : ∀ n s u y, (K n).post s (u.lr y) → (K n).post s u := fun n s u y h => by
    rw [hK] at h ⊢; exact contract_post_regs (u := u.lr y) hB rfl rfl h
  by_cases h0 : dataOf c = 0
  · refine go_scrubbed hfp (fun {s s' t} e => by
      have := goEntry_sim (rb := rb) (cl := cl) hwf hg hN (by rw [ite_eq_left h0]; exact e)
      rwa [ite_eq_left h0] at this) hv₁ hc₁ (by omega_using [hd₁, hsN]) ?_ (hlr _) fun s₁ s₂ hp => by rw [inames_goBody]; exact hy' s₁ s₂ hp
    rw [hK, hK]
    exact hG hloc (by omega_using [hsN]) (hK N ▸ hsat)
  · have hsat' : ∃ s, (K (stack + 16)).pre s := by
      rw [hK] at hsat ⊢; exact hB.stackMono hk hsN hsat
    refine go_scrubbed hfp (fun {s s' t} e => by
        have := goEntry_sim (rb := rb) (cl := cl) hwf hg hN (by rw [ite_eq_right h0]; exact e)
        rwa [ite_eq_right h0] at this) (VerifiedLr.framedL hB ⟨pre, post, wa, leak, hK, hloc⟩ hv₁ hk hsat').lr
      (hc₁.framed hB ⟨pre, post, wa, leak, hK, hloc⟩ hv₁ hk) (by rw [depth_framed]; omega_using [hd₁, hsN]) ?_ (hlr _)
      fun s₁ s₂ hp => by rw [show inames (framed (goBody rb cl c)) = inames (goBody rb cl c) from inames_framedAs (fr := .rust) _, inames_goBody]; exact hy' s₁ s₂ hp
    rw [hK, hK]
    exact hG hloc hsN (hK N ▸ hsat)

/-- `goVerified` for code that may keep data in a frame of its own, verified without the frame records
(`recordCalls`) that Go's frames stand for in the functions it calls. -/
theorem goCalls_verified {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {c : Prog isa} {rb stack d N : Nat}
    (hA : RecAbi A) (hB : FrameAbi A) (hl : LocalContract A sig K) (hv : Verified target c (K stack))
    (hok : ScrubAllOk (K (stack + 16 * d)) (stack + 16 * d) rb) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hc : (recAll (fun i => !i.writesDit) c && decide (16 * c.aarch64Depth ≤ stack) && (inames c).isEmpty &&
      goCallsOk d c) = true)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hN : stack + 16 * d + 48 ≤ N) (hsat : ∃ s, (K N).pre s)
    (hd₀ : d ≤ 1022 := by decide) : VerifiedScrubbed target (goCalls rb d c) (K N) rb := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨hn, hd⟩, hi⟩, hg⟩ := hc
  have hg := goable_recordCalls hd₀ hg
  have hd' := recordCalls_depth₁ (skip := []) d c
  have hD : 16 * (recordCalls d c).aarch64Depth ≤ stack + 16 * d := by omega_using [hd, hd']
  have hs : ∀ {n}, n ≤ N → ∃ s, (K n).pre s := fun h => by
    obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
    rw [hK] at hsat ⊢; exact hA.stackMono h hsat
  have hr : ∀ s, (K stack).pre s → Room (16 * c.aarch64Depth) s := fun s h => by
    have hst := hs (n := stack) (by omega_using [hN])
    obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
    rw [hK] at h hst
    have g := hA.ghostOk hloc (Nat.le_refl _) hst
    exact ((g.clr s h).room (by have := g.room s h; omega_using [this])).mono hd
  have hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n := fun _ _ _ n h => by
    rw [hi] at h; cases h
  exact goVerified hB (fun hl hN hs => hA.ghostOk hl hN hs) hl
    (Verified.recordCallsIn hA hl hv (recordsOk_of_recAll hn) (fpSafe_of_recAll hn hr) hd hy (hs (by omega_using [hN]))).lr
    (Clear.of_wf _) (Clear.of_keeps _) hrb hok ((recordCalls_recs d c).recAll.1 hn) hD
    (by rw [recordCalls_inames]; exact hy) hk hg (by split <;> omega_using [hD, hN]) (by omega_using [hN]) hsat

end VG.AArch64
