module

public import VerifiedGarbage.Proof.P384.X86_64.Pairs
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep

/-!
# P-384's products two at a time on x86-64: the functions

`vg_p384_mul2` and `vg_p384_sqr2` (`Impl/P384/X86_64/Pairs.lean`) from their
parts (`Proof/P384/X86_64/Pairs.lean`): product 1's columns (`phase1_ok`),
product 2's with product 1's reduction (`phase2_ok`), product 2's reduction
(`phase3_ok`), and the functions (`mul2_ok`, `sqr2_ok`).
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Pairs

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.P384.X86_64.Pairs VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- `k` units of the selection. -/
def stepN (m₀ : Mem) (idx inc : BitVec 128) : Nat → Sel → Sel
  | 0, σ => σ
  | k + 1, σ => stepN m₀ idx inc k (unitStep m₀ idx inc σ)

theorem stepN_succ' (m₀ : Mem) (idx inc : BitVec 128) : ∀ k σ,
    stepN m₀ idx inc (k + 1) σ = unitStep m₀ idx inc (stepN m₀ idx inc k σ)
  | 0, _ => rfl
  | k + 1, σ => by rw [stepN, stepN_succ' m₀ idx inc k, stepN]

theorem hsm_words (m : Mem) (base : Addr) (d : Nat) : ∀ n,
    hsm (fun c => (word m base (d + 8 * c)).toNat) n = wordsVal m base d n
  | 0 => rfl
  | n + 1 => by
    rw [hsm, hsm_words m base d n, wordsVal_succ_top]

/-- The working space's bytes the functions keep their temporaries in: the
products' halves, `o₁` and `o₂`, and the selection's words. -/
def Tmp (y : Nat) : Prop := (P1L ≤ y ∧ y < P2L + 48) ∨ (O1W ≤ y ∧ y < CTR + 16) ∨ (P2H ≤ y ∧ y < P2H + 48)

/-- An operand apart from the temporaries. -/
def Out (a : Nat) : Prop := ∀ y, a ≤ y → y < a + 48 → ¬ Tmp y

/-- The vector registers but the selection's accumulators and its temporaries `xmm12`, `xmm13` kept. -/
def XKeep (s s' : State) : Prop := ∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → s'.xmm x = s.xmm x

theorem XKeep.trans {s₁ s₂ s₃ : State} (h₁ : XKeep s₁ s₂) (h₂ : XKeep s₂ s₃) : XKeep s₁ s₃ :=
  fun x a b c => (h₂ x a b c).trans (h₁ x a b c)

theorem XKeep.of_eq {s s' : State} (h : s'.xmm = s.xmm) : XKeep s s' := fun x _ _ _ => by rw [h]

/-- `[O1W] = rbx`, `[O2W] = r13`. -/
theorem keepO_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size) :
    WP isa (.block [.store (sc O1W) .rbx, .store (sc O2W) .r13]) s fun s' =>
      word s'.mem base O1W = s.gpr .rbx ∧ word s'.mem base O2W = s.gpr .r13 ∧
      Fr [] base (fun y => O1W ≤ y ∧ y < O2W + 8) s s' ∧ s'.xmm = s.xmm := by
  have hn := hs.nowrap
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, exec, store_sc hs (d := O1W) (by unfold O1W; omega_using [hsz]),
    ]
  have hs₁ : Scr { s with mem := s.mem.writeW (off base O1W) (s.gpr .rbx) } base size := ⟨hs.rdi, hs.wr, hn⟩
  simp only [store_sc hs₁ (d := O2W) (by unfold O2W; omega_using [hsz]), runStep_some, runBlock_nil, Option.some.injEq,
    exists_eq_left']
  refine ⟨?_, word_writeW_self _ _ _ _, ⟨fun _ _ => rfl, fun x hx => ?_, rfl, rfl⟩, trivial⟩
  · rw [(writeW_outside _ base (d := O2W) _ (by unfold O2W; omega_using [hsz, hn])).word
      (by unfold O1W O2W; omega_using []) (by unfold O1W; omega_using [hsz, hn]), word_writeW_self]
  · dsimp only
    unfold O1W O2W at hx
    rw [writeW_outside _ base (d := O2W) _ (by unfold O2W; omega_using [hsz, hn]) x (by unfold O2W; omega_using [hx]),
      writeW_outside _ base (d := O1W) _ (by unfold O1W; omega_using [hsz, hn]) x (by unfold O1W; omega_using [hx])]

/-- The accumulator cleared. -/
theorem clearAcc_ok (s : State) :
    WP isa (.block clearAcc) s fun s' => regsVal s' (accs 0) = 0 ∧ Keeps [.rcx, .r8, .r9] s s' ∧ s'.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [clearAcc, runBlock_cons, runStep_some, runBlock_nil, exec, RegUpd.execAlu32_xor_self, State.setReg32,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
  · simp [accs, cAcc, regsVal, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]

theorem tmp_lt {y : Nat} (h : Tmp y) : y < 4096 := by unfold Tmp P1L P2L O1W CTR P2H at h; omega_using [h]

theorem tmp_selW {y : Nat} (h : selW y) : Tmp y := by unfold selW Tmp COLP CTR O1W at *; omega_using [h]

theorem p1At_tmp {c y : Nat} (hc : c < 12) (h : at8 (p1At c) y) : Tmp y ∧ ¬ selW y := by
  unfold at8 p1At P1L at h; unfold Tmp selW P1L P2L COLP CTR; omega_using [h, hc]

theorem p1Lay {size a b : Nat} (hsz : 4096 ≤ size) (hnw : size ≤ 2 ^ 64) (ha : a + 48 ≤ size) (hb : b + 48 ≤ size)
    (hoa : Out a) (hob : Out b) : StepLay size a b p1At selW where
  la := ha
  lb := hb
  nw := hnw
  ldst c hc := by unfold p1At P1L; omega_using [hc, hsz]
  ldA c hc y hy := by
    have ht := (p1At_tmp hc hy).1
    exact ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
      Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht⟩
  ldd c hc c' hc' hne := by unfold p1At; omega_using [hne]
  lW y hy := by
    have ht := tmp_selW hy
    refine ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
      Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht, fun c hc h => ?_⟩
    exact (p1At_tmp hc h).2 hy

/-- Product 1's twelve columns into `P1L`, `P1H`, `o₁` and `o₂` kept, a unit after column `u`. -/
theorem phase1_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra rb : Reg} (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi)
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a b : Nat} {A B : Nat → Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (ha : a + 48 ≤ size) (hb : b + 48 ≤ size) (hoa : Out a) (hob : Out b) (hops : Ops s.mem base a b A B)
    (hsum : hsm (fun c => cs A B (ts c)) 12 < 2 ^ (64 * 12))
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 1) s)
    {u : Nat} (hu : u < 12) :
    WP isa (.block (phase1 ra rb ts u)) s fun s' =>
      wordsVal s'.mem base P1L 12 = hsm (fun c => cs A B (ts c)) 12 ∧
      word s'.mem base O1W = s.gpr .rbx ∧ word s'.mem base O2W = s.gpr .r13 ∧
      SelOk base size m₀ idx inc (unitStep m₀ idx inc σ) n s' ∧
      Fr [.rax, .rdx, .rcx, .r8, .r9] base Tmp s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  have hsz' : CTR + 16 ≤ size := by unfold CTR; omega_using [hsz]
  have hWs : ∀ y, (O1W ≤ y ∧ y < O2W + 8) → y < size ∧ ¬ selW y := fun y hy => by
    unfold O1W O2W selW COLP CTR at *; omega_using [hy, hsz]
  rw [phase1, List.append_assoc, WP.block_append_iff]
  refine WP.mono (keepO_ok hs hsz) fun s₁ ⟨o₁, o₂, f₁, x₁⟩ => ?_
  have hs₁ := f₁.scr hs (by decide)
  have hσ₁ := hσ.of_fr f₁ hWs hn hsz' fun x _ => by rw [x₁]
  have hops₁ : Ops s₁.mem base a b A B := hops.of_fr f₁ (fun y hy => by
    have ht : Tmp y := by unfold Tmp O1W O2W CTR at *; omega_using [hy]
    exact ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
      Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht⟩)
    (by omega_using [ha, hnw]) (by omega_using [hb, hnw])
  rw [WP.block_append_iff]
  refine WP.mono (clearAcc_ok s₁) fun s₂ ⟨z₂, k₂, x₂⟩ => ?_
  have f₂ : Fr [.rcx, .r8, .r9] base (fun _ => False) s₁ s₂ := Fr.of_keeps k₂
  have hs₂ := f₂.scr hs₁ (by decide)
  have hσ₂ := hσ₁.of_fr f₂ (fun _ h => h.elim) hn hsz' fun x _ => by rw [x₂]
  have hops₂ : Ops s₂.mem base a b A B := by rw [k₂.2.1]; exact hops₁
  have nr : ∀ r, r = ra ∨ r = rb → r ∉ [Reg.rcx, .r8, .r9] := fun r h => by
    rcases h with rfl | rfl
    · exact hra'.1
    · exact hrb''.1
  have hra₂ : s₂.gpr ra = BitVec.ofNat 64 a := by rw [k₂.1 _ (nr _ (.inl rfl)), f₁.gpr _ (by simp), hra]
  have hrb₂ : s₂.gpr rb = BitVec.ofNat 64 b := by rw [k₂.1 _ (nr _ (.inr rfl)), f₁.gpr _ (by simp), hrb]
  let Q : Nat → State → Prop := fun c t =>
    SelOk base size m₀ idx inc (if c ≤ u then σ else unitStep m₀ idx inc σ) (if c ≤ u then n + 1 else n) t ∧
      XKeep s₂ t
  refine WP.mono (steps_ok hrb' hra' hrb'' (A := A) (B := B) ts p1At (fun c => unitIf (c == u)) Q [.rax] selW
    hcnt hts (p1Lay hsz hnw ha hb hoa hob)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨by decide, Ne.symm hra'.2.1, Ne.symm hrb', by decide⟩)
    (fun c hc t t' hq hf hx => ⟨hq.1.of_fr hf (fun y hy => ⟨by have := tmp_lt (p1At_tmp hc hy).1; omega_using [this, hsz],
        (p1At_tmp hc hy).2⟩) hn hsz' (fun x _ => by rw [hx]), hq.2.trans (XKeep.of_eq hx)⟩)
    (fun c hc t ht hq => ?_) 12 (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂
    ⟨by simp only [Nat.zero_le, ↓reduceIte]; exact hσ₂, fun _ _ _ _ => rfl⟩) fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the extra code of step `c`
    by_cases hcu : c = u
    · subst hcu
      simp only [unitIf, beq_self_eq_true, ↓reduceIte]
      have hq1 := hq.1
      simp only [Nat.le_refl, ↓reduceIte] at hq1
      refine WP.mono (selUnitOk_ok ht hsz' hq1) fun t' ⟨so, fr, xk⟩ => ⟨⟨?_, hq.2.trans xk⟩, fr⟩
      simp only [show ¬ c + 1 ≤ c by omega_using [], ↓reduceIte]
      exact so
    · simp only [unitIf, beq_iff_eq, hcu, ↓reduceIte]
      have e1 : (c + 1 ≤ u) = (c ≤ u) := propext ⟨fun h => by omega_using [h], fun h => by omega_using [h, hcu]⟩
      refine WP.block_nil ⟨?_, Fr.refl _ _ _ _⟩
      show SelOk _ _ _ _ _ (if c + 1 ≤ u then _ else _) (if c + 1 ≤ u then _ else _) t ∧ _
      simp only [e1]; exact hq
  · have hW : ∀ y, ((∃ c < 12, at8 (p1At c) y) ∨ selW y) → Tmp y := fun y h => by
      rcases h with ⟨c, hc, h⟩ | h
      · exact (p1At_tmp hc h).1
      · exact tmp_selW h
    rw [← hsm_words]
    have e := e₃
    unfold p1At at e
    generalize (2 : Nat) ^ (64 * 12) = Q at e hsum
    rcases Nat.eq_zero_or_pos (regsVal s₃ (accs 12)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e
    · have := Nat.le_mul_of_pos_right Q h0
      omega_using [e, hsum, this]
  · rw [f₃.word (fun i hi hw => by
      rcases hw with ⟨c, hc, h⟩ | h
      · unfold at8 p1At P1L O1W at h; omega_using [h, hc, hi]
      · unfold selW COLP O1W at *; omega_using [h, hi]) (by unfold O1W; omega_using [hsz, hnw]), k₂.2.1, o₁]
  · rw [f₃.word (fun i hi hw => by
      rcases hw with ⟨c, hc, h⟩ | h
      · unfold at8 p1At P1L O2W at h; omega_using [h, hc, hi]
      · unfold selW COLP O2W at *; omega_using [h, hi]) (by unfold O2W; omega_using [hsz, hnw]), k₂.2.1, o₂]
  · have := q₃.1
    simp only [show ¬ 12 ≤ u by omega_using [hu], ↓reduceIte] at this
    exact this
  · refine ((f₁.mono (fun r hr => by simp at hr) fun y hy => ?_).trans (f₂.mono (fun r hr => ?_) fun y hy => hy.elim)).trans
      (f₃.mono (fun r hr => ?_) fun y hy => ?_)
    · unfold Tmp O1W O2W CTR at *; omega_using [hy]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]
    · rcases hy with ⟨c, hc, h⟩ | h
      · exact (p1At_tmp hc h).1
      · exact tmp_selW h
  · exact ((XKeep.of_eq x₁).trans (XKeep.of_eq x₂)).trans q₃.2

end VG.Proof.P384.X86_64.Pairs
