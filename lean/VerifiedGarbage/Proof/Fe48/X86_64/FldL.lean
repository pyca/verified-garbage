module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoop
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Proof.Weierstrass.Unch

/-!
# Programs of blocks with loops over limbs and products through slots

`FldS.lean`'s programs are straight-line blocks between products whose factors are in registers. Here a block can
also be

* a straight-line block under masks it sets itself in `k6` and `k7` (`kpre`), beside the single-lane masks `k2`–`k5`
  that every block assumes (`kFix`);
* a loop over the eight limbs (`LimbLoop.lean`), which does what its passes written out do;
* a product (or square) whose factors are loaded from slots of the working space, at `r8` and `r9`, and whose result is
  stored to a slot, at `rdx`: the loads and the store are checked as copies, with their addresses rebased to `rdi`.

Blocks may write the scratch registers `rax`, `rcx`, `rdx`, `r8`, `r9`, `r11`, the flags and `k6`, `k7` (`VsL`). What
they compute is what `FldS.lean`'s blocks compute (`BlkL.blk`), so the values of a program are `seqX` of those.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 (LanesK.setK LanesK.ldA LanesK.ldB LanesK.stR)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Weierstrass (Unch)

/-! ## What blocks keep -/

/-- The general registers a block may write. -/
def scr (r : Reg) : Bool := r == .rax || r == .rcx || r == .rdx || r == .r8 || r == .r9 || r == .r11

/-- `s₀` with what blocks may change taken from `s`. -/
def vmL (s₀ s : State) : State :=
  { vm s₀ s with gpr := s.gpr, cf := s.cf, zf := s.zf, sf := s.sf, of := s.of, kreg := s.kreg }

/-- From `s₀` to `s` only the vector registers, the scratch registers, the flags, `k6`, `k7` and the parts `P.zs` of
the working space changed. -/
structure VsL (P : Par) (s₀ s : State) : Prop where
  eq : vmL s₀ s = s
  gpr : ∀ r, scr r = false → s.gpr r = s₀.gpr r
  kreg : ∀ k, k ≠ .k6 → k ≠ .k7 → s.kreg k = s₀.kreg k
  mem : Unch (s₀.gpr .rdi) P.zs s₀.mem s.mem

theorem VsL.rd {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem VsL.wr {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.wr = s₀.wr := by rw [← h.eq]; rfl
theorem VsL.rdi {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.gpr .rdi = s₀.gpr .rdi := h.gpr .rdi rfl

theorem VsL.refl (P : Par) (s : State) : VsL P s s := ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, Unch.refl _ _ _⟩

theorem VsL.trans {P : Par} {s₀ s₁ s₂ : State} (h : VsL P s₀ s₁) (h' : VsL P s₁ s₂) : VsL P s₀ s₂ := by
  refine ⟨?_, fun r hr => (h'.gpr r hr).trans (h.gpr r hr), fun k h6 h7 => (h'.kreg k h6 h7).trans (h.kreg k h6 h7),
    fun x hx => ?_⟩
  · rw [← h'.eq, ← h.eq]; rfl
  · rw [h'.mem x (by rw [h.rdi]; exact hx), h.mem x hx]

theorem Vs.vsL {P : Par} {s₀ s : State} (h : Vs P s₀ s) : VsL P s₀ s := by
  have e := h.eq
  have g : s.gpr = s₀.gpr := h.gpr
  have k : s.kreg = s₀.kreg := by rw [← e]; rfl
  have c : s.cf = s₀.cf := by rw [← e]; rfl
  have z : s.zf = s₀.zf := by rw [← e]; rfl
  have sg : s.sf = s₀.sf := by rw [← e]; rfl
  have o : s.of = s₀.of := by rw [← e]; rfl
  refine ⟨?_, fun r _ => by rw [g], fun _ _ _ => by rw [k], h.mem⟩
  show { vm s₀ s with gpr := s.gpr, cf := s.cf, zf := s.zf, sf := s.sf, of := s.of, kreg := s.kreg } = s
  rw [g, k, c, z, sg, o]
  exact e

/-- A state with other general registers, flags and opmask registers. -/
def Lt (s u : State) : Prop :=
  ∃ g c z sg o kk, u = { s with gpr := g, cf := c, zf := z, sf := sg, of := o, kreg := kk } ∧ g .rdi = s.gpr .rdi

theorem Lt.vsL {P : Par} {s₀ s u : State} (h : VsL P s₀ s) (hl : Lt s u) (hg : ∀ r, scr r = false → u.gpr r = s.gpr r)
    (hk : ∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) : VsL P s₀ u := by
  obtain ⟨g, c, z, sg, o, kk, rfl, _⟩ := hl
  refine h.trans ⟨rfl, hg, hk, ?_⟩
  exact Unch.refl _ _ _

theorem pl_lt {al : Nat} {s u : State} (h : Lt s u) (p k : Nat) : pl al u p k = pl al s p k := by
  obtain ⟨g, c, z, sg, o, kk, rfl, hr⟩ := h
  unfold pl leafP
  cases Nat.blt p 32
  · simp only [Bool.cond_false, T.eval, hr]
  · rfl

theorem HoldsS.lt {m : Nat} [NeZero m] {U al n : Nat} {s u : State} {K : List EntS} {x : Nat → Fin m} (h : HoldsS U al n s K x)
    (hl : Lt s u) : HoldsS U al n u K x := by
  intro i hi
  have H := h i hi
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [pl_lt hl]; exact H.bd j hj
  · rw [← H.val]
    exact congrArg _ (congrArg (numL · n) (funext fun j => pl_lt hl _ _))

theorem ctx_congr {P : Par} {s s' : State} (hc : Ctx P s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem)
    (hg : ∀ b, (b = .rdi ∨ b = P.cb ∨ P.lim b ≠ 0) → s'.gpr b = s.gpr b) : Ctx P s' := by
  have hd := hg .rdi (.inl rfl)
  have hb := hg P.cb (.inr (.inl rfl))
  refine ⟨fun d h => ?_, hc.small, fun b d h1 h2 h3 => ?_, fun b d h1 h2 h3 => ?_, fun d h => ?_, fun d h => ?_,
    fun i h => ?_, hc.cb⟩
  · rw [hwr, hd]; exact hc.win d h
  · rw [hrd, hwr, hg b (.inr (.inr (by omega)))]; exact hc.rd b d h1 h2 h3
  · rw [hg b (.inr (.inr (by omega))), hd]; exact hc.sep b d h1 h2 h3
  · rw [hrd, hwr, hb]; exact hc.crd d h
  · rw [hb, hd]; exact hc.csep d h
  · rw [hm, hb]; exact hc.cst i h

/-- What the parameters must be for blocks that write the scratch registers. -/
structure ParL (P : Par) : Prop where
  cst : 4 ≤ P.cst.length
  cb : scr P.cb = false
  lim : ∀ b, scr b = true → P.lim b = 0

theorem Ctx.vsL {P : Par} (hp : ParL P) {s₀ s : State} (hc : Ctx P s₀) (h : VsL P s₀ s) : Ctx P s := by
  have hc' : Ctx P (vm s₀ s) := hc.vs hp.cst ⟨rfl, h.mem⟩
  refine ctx_congr hc' (by rw [h.rd]; rfl) (by rw [h.wr]; rfl) rfl fun b hb => ?_
  have : scr b = false := by
    rcases hb with rfl | rfl | hb
    · rfl
    · exact hp.cb
    · cases e : scr b
      · rfl
      · exact absurd (hp.lim b e) hb
  exact h.gpr b this

/-! ## Masks -/

/-- The single-lane masks. -/
def kFix : List (KReg × Nat) := [(.k2, 1), (.k3, 2), (.k4, 4), (.k5, 8)]

/-- A block's own masks, in `k6` and `k7` (none where it is 16). -/
def kpre (m6 m7 : Nat) : List Instr :=
  (if m6 < 16 then LanesK.setK .k6 m6 else []) ++ (if m7 < 16 then LanesK.setK .k7 m7 else [])

/-- The masks a block runs under. -/
def kmL (m6 m7 : Nat) : List (KReg × Nat) :=
  (if m7 < 16 then [(.k7, m7)] else []) ++ (if m6 < 16 then [(.k6, m6)] else []) ++ kFix

theorem kmovw_bits : ∀ m < 16, ∀ j < 4,
    (kmovw ((BitVec.ofNat 32 m).setWidth 64)).getLsbD j = m.testBit j := by decide

theorem setK_ok (k : KReg) {m : Nat} (s : State) {Q : State → Prop}
    (h : Q ((s.setReg .rax ((BitVec.ofNat 32 m).setWidth 64)).setK k (kmovw ((BitVec.ofNat 32 m).setWidth 64)))) :
    WP isa (.block (LanesK.setK k m)) s Q :=
  WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil h⟩⟩

theorem Lt.refl (s : State) : Lt s s := ⟨s.gpr, s.cf, s.zf, s.sf, s.of, s.kreg, rfl, rfl⟩

theorem Lt.trans {s u v : State} (h : Lt s u) (h' : Lt u v) : Lt s v := by
  obtain ⟨g, c, z, sg, o, kk, rfl, hr⟩ := h
  obtain ⟨g', c', z', sg', o', kk', rfl, hr'⟩ := h'
  exact ⟨g', c', z', sg', o', kk', rfl, hr'.trans hr⟩

/-- Setting one mask. -/
theorem setK_step {k : KReg} {m : Nat} (hk0 : k ≠ .k0) (hm : m < 16) {l : List (KReg × Nat)} {s : State} (hl : KOk l s)
    {Q : State → Prop}
    (h : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k', k' ≠ k → u.kreg k' = s.kreg k') →
      KOk ((k, m) :: l) u → Q u) :
    WP isa (.block (LanesK.setK k m)) s Q := by
  refine setK_ok k s (h _ ⟨_, s.cf, s.zf, s.sf, s.of, _, rfl, ?_⟩ (fun r hr => ?_) (fun k' hk' => ?_) fun k' m' e => ?_)
  · simp only [State.setReg, show Reg.rdi ≠ Reg.rax by decide, ↓reduceIte]
  · simp only [State.setK, State.setReg, hr, ↓reduceIte]
  · simp only [State.setK, State.setReg, hk', ↓reduceIte]
  · simp only [kmOf] at e
    by_cases e' : k = k'
    · subst e'
      simp only [↓reduceIte, Option.some.injEq] at e
      subst e
      refine ⟨hk0, fun j hj => ?_⟩
      simp only [State.setK, State.setReg, ↓reduceIte]
      exact kmovw_bits _ hm j hj
    · simp only [e', ↓reduceIte] at e
      obtain ⟨a, b⟩ := hl k' m' e
      refine ⟨a, fun j hj => ?_⟩
      simp only [State.setK, State.setReg, Ne.symm e', ↓reduceIte]
      exact b j hj

/-- After `kpre`, the block's masks hold, and only `rax`, `k6` and `k7` changed. -/
theorem kpre_ok {m6 m7 : Nat} {s : State} (hk : KOk kFix s) {Q : State → Prop}
    (h : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) →
      KOk (kmL m6 m7) u → Q u) :
    WP isa (.block (kpre m6 m7)) s Q := by
  unfold kpre
  rw [WP.block_append_iff]
  have step7 : ∀ u, Lt s u → (∀ r, r ≠ .rax → u.gpr r = s.gpr r) → (∀ k, k ≠ .k6 → k ≠ .k7 → u.kreg k = s.kreg k) →
      KOk ((if m6 < 16 then [(.k6, m6)] else []) ++ kFix) u →
      WP isa (.block (if m7 < 16 then LanesK.setK .k7 m7 else [])) u Q := by
    intro u hu hg hkk hl
    by_cases h7 : m7 < 16
    · simp only [h7, ↓reduceIte]
      exact setK_step (by decide) h7 hl fun v hv hg' hk' hl' =>
        h v (hu.trans hv) (fun r hr => (hg' r hr).trans (hg r hr)) (fun k a b => (hk' k b).trans (hkk k a b))
          (by simp only [kmL, h7, ↓reduceIte, List.singleton_append]; exact hl')
    · simp only [h7, ↓reduceIte]
      exact WP.block_nil (h u hu hg hkk (by simp only [kmL, h7, ↓reduceIte, List.nil_append]; exact hl))
  by_cases h6 : m6 < 16
  · simp only [h6, ↓reduceIte]
    exact setK_step (by decide) h6 hk fun v hv hg hk' hl => step7 v hv hg (fun k a _ => hk' k a)
      (by simp only [h6, ↓reduceIte, List.singleton_append]; exact hl)
  · simp only [h6, ↓reduceIte]
    exact WP.block_nil (step7 s (Lt.refl s) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (by simp only [h6, ↓reduceIte, List.nil_append]; exact hk))

end VG.Proof.Fe48.X86_64
