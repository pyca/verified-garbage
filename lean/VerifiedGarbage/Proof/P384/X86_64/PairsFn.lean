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

/-! ## Phase 2 -/

theorem p2At_tmp {c y : Nat} (hc : c < 12) (h : at8 (p2At c) y) : Tmp y ∧ ¬ selW y := by
  unfold at8 p2At P2L P2H at h; unfold Tmp selW P1L P2L P2H COLP CTR O1W
  split at h <;> rename_i h6 <;> omega_using [h, hc, h6]

/-- Units after the steps `c` of `us`, before step `c`. -/
def cnt (us : List Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => cnt us c + if us.contains c then 1 else 0

theorem cnt_mono (us : List Nat) : ∀ {c d : Nat}, c ≤ d → cnt us c ≤ cnt us d
  | _, 0, h => by rw [Nat.le_zero.mp h]
  | c, d + 1, h => by
    rcases Nat.lt_or_ge c (d + 1) with h' | h'
    · have := cnt_mono us (c := c) (d := d) (by omega_using [h']); rw [cnt]; omega_using [this]
    · rw [Nat.le_antisymm h h']

/-- What phase 2 keeps of product 1: its reduction after step `c`. -/
def R1 (base : Addr) (T H o c : Nat) (t : State) : Prop :=
  if c ≤ 6 then RedSt T c t
  else if c = 7 then ∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = T + U * p384) ∧ W ≤ p384 ∧
    regsVal t hiRegs + 2 ^ (64 * 6) * (t.gpr .r12).toNat = W + H
  else ∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = T + U * p384) ∧ W ≤ p384 ∧
    wordsVal t.mem base o 6 = (W + H) % p384

theorem regsVal_fr {rs : List Reg} {base : Addr} {W : Nat → Prop} {t t' : State} (hf : Fr rs base W t t')
    {qs : List Reg} (h : ∀ q ∈ qs, q ∉ rs) : regsVal t' qs = regsVal t qs :=
  regsVal_congr fun q hq => hf.gpr q (h q hq)

theorem wordsVal_fr {rs : List Reg} {base : Addr} {W : Nat → Prop} {t t' : State} (hf : Fr rs base W t t')
    {d : Nat} (hd : ∀ y, d ≤ y → y < d + 48 → ¬ W y) (hn : d + 48 ≤ 2 ^ 64) :
    wordsVal t'.mem base d 6 = wordsVal t.mem base d 6 := by
  have hw : ∀ i < 6, word t'.mem base (d + 8 * i) = word t.mem base (d + 8 * i) := fun i hi =>
    hf.word (fun k hk hw => hd _ (by omega_using []) (by omega_using [hi, hk]) hw) (by omega_using [hi, hn])
  simp only [wordsVal]
  rw [show d + 8 + 8 + 8 + 8 + 8 = d + 8 * 5 by omega_using [], show d + 8 + 8 + 8 + 8 = d + 8 * 4 by omega_using [],
    show d + 8 + 8 + 8 = d + 8 * 3 by omega_using [], show d + 8 + 8 = d + 8 * 2 by omega_using [],
    show d + 8 = d + 8 * 1 by omega_using [], show d = d + 8 * 0 from rfl,
    hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide), hw 5 (by decide)]

theorem hiRegs_win : ∀ q ∈ hiRegs, q ∈ winRegs := by decide

/-- Product 1's reduction survives code that writes neither the window nor `[o]`. -/
theorem R1.of_fr {rs : List Reg} {base : Addr} {W : Nat → Prop} {T H o c : Nat} {t t' : State}
    (h : R1 base T H o c t) (hf : Fr rs base W t t') (hr : ∀ q ∈ winRegs, q ∉ rs)
    (ho : ∀ y, o ≤ y → y < o + 48 → ¬ W y) (hn : o + 48 ≤ 2 ^ 64) : R1 base T H o c t' := by
  unfold R1 at h ⊢
  split
  · rename_i hc
    simp only [hc, ↓reduceIte] at h
    obtain ⟨U, hU, e⟩ := h
    refine ⟨U, hU, ?_⟩
    have hw : ∀ q ∈ wins c, q ∈ winRegs := fun q hq => by
      rw [wins_eq] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact win7_mem _
    rw [regsVal_fr hf fun q hq => hr q (hw q hq)]
    exact e
  · rename_i hc
    simp only [hc, ↓reduceIte] at h
    split
    · rename_i h7
      simp only [h7, ↓reduceIte] at h
      obtain ⟨Wv, hU, hle, e⟩ := h
      refine ⟨Wv, hU, hle, ?_⟩
      rw [regsVal_fr hf fun q hq => hr q (hiRegs_win q hq), hf.gpr _ (hr _ (by decide))]
      exact e
    · rename_i h7
      simp only [h7, ↓reduceIte] at h
      obtain ⟨Wv, hU, hle, e⟩ := h
      exact ⟨Wv, hU, hle, by rw [wordsVal_fr hf ho hn]; exact e⟩

theorem roundW_scal : ∀ c < 6, scalCode (.block (roundW c)) = true := by decide
theorem addHigh_scal : scalCode (.block (addHigh P1H)) = true := by decide
theorem csubO_scal (ow : Nat) : scalCode (.block (csubO ow)) = true := by
  simp only [csubO, scalCode, List.all_append, List.all_cons, List.all_nil, scalarI, storesX, cmovsX, chain, hiRegs]
  rfl

/-- What runs beside product 2's column `c`: product 1's reduction's next part. -/
theorem p1Piece_ok {t : State} {base : Addr} {size : Nat} (hs : Scr t base size) (hsz : 4096 ≤ size) {T H o c : Nat}
    (hT : T < 2 ^ (64 * 6)) (hR : R1 base T H o c t) (hH : wordsVal t.mem base P1H 6 = H) (hHp : H < p384)
    (hw : word t.mem base O1W = BitVec.ofNat 64 o) (ho : o + 48 ≤ size) (hmod : wordsVal t.mem base modOff 6 = p384)
    (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff) :
    WP isa (.block (p1Piece c)) t fun t' => R1 base T H o (c + 1) t' ∧
      Fr (.rax :: .rdx :: winRegs) base (fun y => o ≤ y ∧ y < o + 48) t t' ∧ t'.xmm = t.xmm := by
  have hn := hs.nowrap
  rcases Nat.lt_or_ge c 6 with h6 | h6
  · simp only [p1Piece, h6, ↓reduceIte]
    simp only [R1, show c ≤ 6 by omega_using [h6], ↓reduceIte] at hR
    refine WP.mono (WP.vecKeep (roundW_scal c h6) (redStep_ok t h6 hR)) fun t' ⟨⟨r', k'⟩, x', _⟩ =>
      ⟨?_, Fr.of_keeps k', x'⟩
    simp only [R1, show c + 1 ≤ 6 by omega_using [h6], ↓reduceIte]; exact r'
  rcases Nat.lt_or_ge c 7 with h7 | h7
  · obtain rfl : c = 6 := by omega_using [h6, h7]
    simp only [p1Piece, Nat.lt_irrefl, ↓reduceIte]
    simp only [R1, Nat.le_refl, ↓reduceIte] at hR
    have hle := hR.le hT
    obtain ⟨U, hU, eU⟩ := hR
    rw [wins6] at eU
    refine WP.mono (WP.vecKeep addHigh_scal (addHigh_ok hs (t := P1H) (by unfold P1H; omega_using [hsz])))
      fun t' ⟨⟨e', k'⟩, x', _⟩ => ⟨?_, (Fr.of_keeps k').mono (fun r hr => by revert r; decide) (fun _ h => h), x'⟩
    simp only [R1, show ¬ 6 + 1 ≤ 6 by decide, ↓reduceIte]
    exact ⟨regsVal t hiRegs, ⟨U, hU, eU⟩, hle, by rw [e', hH]⟩
  rcases Nat.lt_or_ge c 8 with h8 | h8
  · obtain rfl : c = 7 := by omega_using [h7, h8]
    simp only [p1Piece, show ¬ 7 < 6 by decide, show ¬ (7 : Nat) = 6 by decide, ↓reduceIte]
    simp only [R1, show ¬ 7 ≤ 6 by decide, ↓reduceIte] at hR
    obtain ⟨Wv, hU, hle, e⟩ := hR
    refine WP.mono (WP.vecKeep (csubO_scal O1W) (csubO_ok hs hw (by unfold O1W; omega_using [hsz]) ho hmod
      (by unfold modOff; omega_using [hsz]) hmo (by rw [e]; omega_using [hle, hHp])))
      fun t' ⟨⟨e', f'⟩, x', _⟩ => ⟨?_, f'.mono (fun r hr => by revert r; decide) (fun _ h => h), x'⟩
    simp only [R1, show ¬ 7 + 1 ≤ 6 by decide, show ¬ (7 + 1 : Nat) = 7 by decide, ↓reduceIte]
    exact ⟨Wv, hU, hle, by rw [e', e]⟩
  · simp only [p1Piece, show ¬ c < 6 by omega_using [h6], show c ≠ 6 by omega_using [h7], show c ≠ 7 by omega_using [h8],
      ↓reduceIte]
    refine WP.block_nil ⟨?_, Fr.refl _ _ _ _, rfl⟩
    simp only [R1, show ¬ c ≤ 6 by omega_using [h7], show c ≠ 7 by omega_using [h8], ↓reduceIte] at hR
    simp only [R1, show ¬ c + 1 ≤ 6 by omega_using [h7], show c + 1 ≠ 7 by omega_using [h8], ↓reduceIte]
    exact hR

theorem hsm_add (f : Nat → Nat) (n : Nat) : ∀ m,
    hsm f (n + m) = hsm f n + 2 ^ (64 * n) * hsm (fun c => f (c + n)) m
  | 0 => by simp [hsm]
  | m + 1 => by
    rw [← Nat.add_assoc, hsm, hsm_add f n m, hsm, Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.mul_assoc,
      Nat.add_comm m n, Nat.add_assoc]

theorem hsm_split (f : Nat → Nat) : hsm f 12 = hsm f 6 + 2 ^ (64 * 6) * hsm (fun c => f (c + 6)) 6 :=
  hsm_add f 6 6

theorem p2_words (m : Mem) (base : Addr) :
    hsm (fun c => (word m base (p2At c)).toNat) 12 = wordsVal m base P2L 6 + 2 ^ (64 * 6) * wordsVal m base P2H 6 := by
  rw [hsm_split, ← hsm_words m base P2L 6, ← hsm_words m base P2H 6,
    hsm_congr (n := 6) (g := fun c => (word m base (P2L + 8 * c)).toNat) fun c hc => by
      simp only [p2At, hc, ↓reduceIte],
    hsm_congr (n := 6) (f := fun c => (word m base (p2At (c + 6))).toNat)
      (g := fun c => (word m base (P2H + 8 * c)).toNat) fun c hc => by
      simp only [p2At, show ¬ c + 6 < 6 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]]

theorem fr6_low : Fr6 lowRegs := ⟨by decide, by decide⟩

/-- Product 1's low half into the window: round 0's state. -/
theorem loadLow_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size) :
    WP isa (.block (loadLow P1L)) s fun s' => RedSt (wordsVal s.mem base P1L 6) 0 s' ∧ Keeps lowRegs s s' ∧
      s'.xmm = s.xmm := by
  refine WP.mono (WP.vecKeep (by decide) (pLoads_ok lowRegs hs (a := P1L)
    (by unfold P1L lowRegs; simp; omega_using [hsz]) fr6_low)) fun s' ⟨⟨e, k⟩, x, _⟩ => ⟨⟨0, by decide, ?_⟩, k, x⟩
  rw [wins0, e]; simp [lowRegs]

/-- Product 2's twelve columns into `P2L`, `P2H`, with product 1's reduction into `[o₁]` and units after the
steps `us`. -/
theorem phase2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra rb : Reg} (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi) (hab : ra ∉ winRegs ∧ rb ∉ winRegs)
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a b : Nat} {A B : Nat → Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (ha : a + 48 ≤ size) (hb : b + 48 ≤ size) (hoa : Out a) (hob : Out b) (hops : Ops s.mem base a b A B)
    (hsum : hsm (fun c => cs A B (ts c)) 12 < 2 ^ (64 * 12))
    {H o : Nat} (hH : wordsVal s.mem base P1H 6 = H) (hHp : H < p384)
    (hw : word s.mem base O1W = BitVec.ofNat 64 o) (ho : o + 48 ≤ size) (hoo : Out o)
    (hoa' : o + 48 ≤ a ∨ a + 48 ≤ o) (hob' : o + 48 ≤ b ∨ b + 48 ≤ o)
    (hmod : wordsVal s.mem base modOff 6 = p384) (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff)
    {us : List Nat} {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat}
    (hσ : SelOk base size m₀ idx inc σ (n + cnt us 12) s) :
    WP isa (.block (phase2 ra rb ts us)) s fun s' =>
      wordsVal s'.mem base P2L 6 + 2 ^ (64 * 6) * wordsVal s'.mem base P2H 6 = hsm (fun c => cs A B (ts c)) 12 ∧
      (∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = wordsVal s.mem base P1L 6 + U * p384) ∧ W ≤ p384 ∧
        wordsVal s'.mem base o 6 = (W + H) % p384) ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc (cnt us 12) σ) n s' ∧
      Fr ([.rax, .rdx, .rcx, .r8, .r9] ++ (.rax :: .rdx :: winRegs)) base (fun y => Tmp y ∨ (o ≤ y ∧ y < o + 48)) s s' ∧
      XKeep s s' := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  have hsz' : CTR + 16 ≤ size := by unfold CTR; omega_using [hsz]
  have notA : ∀ y, Tmp y → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y) := fun y ht =>
    ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
      Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht⟩
  have oT : ∀ y, o ≤ y → y < o + 48 → ¬ Tmp y := hoo
  have oS : ∀ y, o ≤ y → y < o + 48 → y < size ∧ ¬ selW y := fun y h1 h2 =>
    ⟨by omega_using [h1, h2, ho], fun h => oT y h1 h2 (tmp_selW h)⟩
  have p2T : ∀ c < 12, ∀ y, at8 (p2At c) y → Tmp y ∧ ¬ selW y := fun c hc y h => p2At_tmp hc h
  have p2O1 : ∀ c < 12, ∀ i < 8, ¬ at8 (p2At c) (O1W + i) := fun c hc i hi h => by
    unfold at8 p2At P2L P2H O1W at h; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, hi]
  have p2H : ∀ c < 12, ∀ y, P1H ≤ y → y < P1H + 48 → ¬ at8 (p2At c) y := fun c hc y h1 h2 h => by
    unfold at8 p2At P2L P2H P1H at *; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, h1, h2]
  have p2M : ∀ c < 12, ∀ y, modOff ≤ y → y < modOff + 48 → ¬ at8 (p2At c) y := fun c hc y h1 h2 h => by
    unfold at8 p2At P2L P2H modOff at *; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, h1, h2]
  have oO1 : ∀ i < 8, ¬ (o ≤ O1W + i ∧ O1W + i < o + 48) := fun i hi h =>
    oT _ h.1 h.2 (by unfold Tmp O1W CTR; omega_using [hi])
  have oH : ∀ y, P1H ≤ y → y < P1H + 48 → ¬ (o ≤ y ∧ y < o + 48) := fun y h1 h2 h =>
    oT _ h.1 h.2 (by unfold Tmp P1H P1L P2L at *; omega_using [h1, h2])
  have oM : ∀ y, modOff ≤ y → y < modOff + 48 → ¬ (o ≤ y ∧ y < o + 48) := fun y h1 h2 h => by
    unfold modOff at *; omega_using [h1, h2, h, hmo]
  have sO1 : ∀ i < 8, ¬ selW (O1W + i) := fun i hi h => by unfold selW COLP O1W at h; omega_using [h, hi]
  have sH : ∀ y, P1H ≤ y → y < P1H + 48 → ¬ selW y := fun y h1 h2 h => by
    unfold selW COLP CTR P1H at *; omega_using [h, h1, h2]
  have sM : ∀ y, modOff ≤ y → y < modOff + 48 → ¬ selW y := fun y h1 h2 h => by
    unfold selW COLP CTR modOff at *; omega_using [h, h1, h2]
  have sO : ∀ y, o ≤ y → y < o + 48 → ¬ selW y := fun y h1 h2 h => oT y h1 h2 (tmp_selW h)
  have hO1n : O1W + 8 ≤ 2 ^ 64 := by unfold O1W; omega_using [hsz, hnw]
  have hHn : P1H + 48 ≤ 2 ^ 64 := by unfold P1H; omega_using [hsz, hnw]
  have hMn : modOff + 48 ≤ 2 ^ 64 := by unfold modOff; omega_using [hsz, hnw]
  have hon : o + 48 ≤ 2 ^ 64 := by omega_using [ho, hnw]
  have winA : ∀ q ∈ winRegs, q ∉ [Reg.rax, .rdx, .rcx, .r8, .r9] := by decide
  rw [phase2, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loadLow_ok hs hsz) fun s₁ ⟨r₁, k₁, x₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (clearAcc_ok s₁) fun s₂ ⟨z₂, k₂, x₂⟩ => ?_
  have f₁₂ : Fr (lowRegs ++ [.rcx, .r8, .r9]) base (fun _ => False) s s₂ :=
    ((Fr.of_keeps k₁).mono (fun r hr => List.mem_append_left _ hr) fun _ h => h).trans
      ((Fr.of_keeps k₂).mono (fun r hr => List.mem_append_right _ hr) fun _ h => h)
  have hm₂ : s₂.mem = s.mem := k₂.2.1.trans k₁.2.1
  have hs₂ := f₁₂.scr hs (by decide)
  have nr : ra ∉ lowRegs ++ [.rcx, .r8, .r9] ∧ rb ∉ lowRegs ++ [.rcx, .r8, .r9] := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hab.1 (by revert h; generalize ra = r; revert r; decide)
      · exact hra'.1 h
    · rcases List.mem_append.mp h with h | h
      · exact hab.2 (by revert h; generalize rb = r; revert r; decide)
      · exact hrb''.1 h
  have hR₂ : R1 base (wordsVal s.mem base P1L 6) H o 0 s₂ := by
    simp only [R1, Nat.zero_le, ↓reduceIte]
    obtain ⟨U, hU, e⟩ := r₁
    refine ⟨U, hU, ?_⟩
    rw [regsVal_fr (Fr.of_keeps (base := base) (W := fun _ => False) k₂) fun q hq => by
      rw [wins0] at hq; revert hq; generalize q = r; revert r; decide]
    exact e
  let W : Nat → Prop := fun y => selW y ∨ (o ≤ y ∧ y < o + 48)
  let Q : Nat → State → Prop := fun c t =>
    SelOk base size m₀ idx inc (stepN m₀ idx inc (cnt us c) σ) (n + cnt us 12 - cnt us c) t ∧ XKeep s₂ t ∧
      word t.mem base O1W = BitVec.ofNat 64 o ∧ wordsVal t.mem base P1H 6 = H ∧
      wordsVal t.mem base modOff 6 = p384 ∧ R1 base (wordsVal s.mem base P1L 6) H o c t
  have hLay : StepLay size a b p2At W := {
    la := ha, lb := hb, nw := hnw
    ldst := fun c hc => by unfold p2At P2L P2H; split <;> rename_i h6 <;> omega_using [hc, hsz, h6]
    ldA := fun c hc y hy => notA y (p2T c hc y hy).1
    ldd := fun c hc c' hc' hne => by
      unfold p2At P2L P2H; split <;> rename_i h6 <;> split <;> rename_i h6' <;> omega_using [hne, hc, hc', h6, h6']
    lW := fun y hy => by
      rcases hy with h | h
      · exact ⟨(notA y (tmp_selW h)).1, (notA y (tmp_selW h)).2, fun c hc h' => (p2T c hc y h').2 h⟩
      · exact ⟨by omega_using [h, hoa'], by omega_using [h, hob'], fun c hc h' => oT y h.1 h.2 (p2T c hc y h').1⟩ }
  have hxr : ∀ r ∈ (Reg.rax :: .rdx :: winRegs), r ∉ accRegs ∧ r ≠ ra ∧ r ≠ rb ∧ r ≠ .rdi := fun r hr => by
    refine ⟨by revert hr; generalize r = q; revert q; decide, fun h => ?_, fun h => ?_, by revert hr; generalize r = q; revert q; decide⟩
    · subst h
      rcases List.mem_cons.mp hr with h | hr
      · exact hra'.2.1 h
      rcases List.mem_cons.mp hr with h | hr
      · exact hra'.2.2.1 h
      · exact hab.1 hr
    · subst h
      rcases List.mem_cons.mp hr with h | hr
      · exact hrb' h
      rcases List.mem_cons.mp hr with h | hr
      · exact hrb''.2.1 h
      · exact hab.2 hr
  have hQ : ∀ c < 12, ∀ t t', Q c t → Fr [.rax, .rdx, .rcx, .r8, .r9] base (at8 (p2At c)) t t' → t'.xmm = t.xmm →
      Q c t' := fun c hc t t' ⟨q1, q2, q3, q4, q5, q6⟩ hf hx =>
    ⟨q1.of_fr hf (fun y hy => ⟨by have := tmp_lt (p2T c hc y hy).1; omega_using [this, hsz], (p2T c hc y hy).2⟩)
        hn hsz' (fun x _ => by rw [hx]),
      q2.trans (XKeep.of_eq hx), by rw [hf.word (p2O1 c hc) hO1n]; exact q3,
      by rw [wordsVal_fr hf (p2H c hc) hHn]; exact q4, by rw [wordsVal_fr hf (p2M c hc) hMn]; exact q5,
      q6.of_fr hf winA (fun y h1 h2 h => oT y h1 h2 (p2T c hc y h).1) hon⟩
  have hT := wordsVal_lt s.mem base P1L 6
  have hex : ∀ c < 12, ∀ t, Scr t base size → Q c t →
      WP isa (.block (p1Piece c ++ unitIf (us.contains c))) t fun t' =>
        Q (c + 1) t' ∧ Fr (.rax :: .rdx :: winRegs) base W t t' := by
    intro c hc t ht ⟨q1, q2, q3, q4, q5, q6⟩
    rw [WP.block_append_iff]
    refine WP.mono (p1Piece_ok ht hsz hT q6 q4 hHp q3 ho q5 hmo) fun t₁ ⟨R', f', x'⟩ => ?_
    have ht₁ := f'.scr ht (by decide)
    have q1' := q1.of_fr f' (fun y hy => oS y hy.1 hy.2) hn hsz' (fun x _ => by rw [x'])
    have q3' : word t₁.mem base O1W = BitVec.ofNat 64 o := by rw [f'.word (fun i hi h => oO1 i hi h) hO1n]; exact q3
    have q4' := (wordsVal_fr f' (fun y h1 h2 h => oH y h1 h2 h) hHn).trans q4
    have q5' := (wordsVal_fr f' (fun y h1 h2 h => oM y h1 h2 h) hMn).trans q5
    have hc1 : cnt us (c + 1) ≤ cnt us 12 := cnt_mono us (by omega_using [hc])
    by_cases hcu : us.contains c = true
    · simp only [unitIf, hcu, ↓reduceIte]
      have e1 : cnt us (c + 1) = cnt us c + 1 := by simp only [cnt, hcu, ↓reduceIte]
      have q1'' : SelOk base size m₀ idx inc (stepN m₀ idx inc (cnt us c) σ) (n + cnt us 12 - cnt us (c + 1) + 1) t₁ := by
        rw [show n + cnt us 12 - cnt us (c + 1) + 1 = n + cnt us 12 - cnt us c by omega_using [e1, hc1]]; exact q1'
      refine WP.mono (selUnitOk_ok ht₁ hsz' q1'') fun t₂ ⟨so, fu, xu⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show SelOk _ _ _ _ _ (stepN m₀ idx inc (cnt us (c + 1)) σ) _ t₂
        rw [show stepN m₀ idx inc (cnt us (c + 1)) σ = unitStep m₀ idx inc (stepN m₀ idx inc (cnt us c) σ) by
          rw [e1, stepN_succ']]
        exact so
      · exact (q2.trans (XKeep.of_eq x')).trans xu
      · rw [fu.word (fun i hi h => sO1 i hi h) hO1n]; exact q3'
      · rw [wordsVal_fr fu (fun y h1 h2 h => sH y h1 h2 h) hHn]; exact q4'
      · rw [wordsVal_fr fu (fun y h1 h2 h => sM y h1 h2 h) hMn]; exact q5'
      · exact R'.of_fr fu (by decide) (fun y h1 h2 h => sO y h1 h2 h) hon
      · exact (f'.mono (fun r hr => hr) fun y hy => Or.inr hy).trans
          (fu.mono (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..)
            fun y hy => Or.inl hy)
    · simp only [unitIf, hcu, Bool.false_eq_true, ↓reduceIte]
      have e1 : cnt us (c + 1) = cnt us c := by simp only [cnt, hcu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact WP.block_nil ⟨⟨by rw [e1]; exact q1', q2.trans (XKeep.of_eq x'), q3', q4', q5', R'⟩,
        f'.mono (fun r hr => hr) fun y hy => Or.inr hy⟩
  have hra₂ : s₂.gpr ra = BitVec.ofNat 64 a := by rw [f₁₂.gpr _ nr.1, hra]
  have hrb₂ : s₂.gpr rb = BitVec.ofNat 64 b := by rw [f₁₂.gpr _ nr.2, hrb]
  have hops₂ : Ops s₂.mem base a b A B := by rw [hm₂]; exact hops
  have hQ0 : Q 0 s₂ := ⟨by
      simp only [cnt, stepN, Nat.sub_zero]
      exact hσ.of_fr f₁₂ (fun _ h => h.elim) hn hsz' fun x _ => by rw [x₂, x₁],
    fun _ _ _ _ => rfl, by rw [hm₂]; exact hw, by rw [hm₂]; exact hH, by rw [hm₂]; exact hmod, hR₂⟩
  rw [show (List.range 12).flatMap (fun c => col ra rb ts p2At c ++ p1Piece c ++ unitIf (us.contains c)) =
      (List.range 12).flatMap (fun c => col ra rb ts p2At c ++ (p1Piece c ++ unitIf (us.contains c))) by
    simp only [List.append_assoc]]
  refine WP.mono (steps_ok hrb' hra' hrb'' (A := A) (B := B) ts p2At (fun c => p1Piece c ++ unitIf (us.contains c)) Q
    (.rax :: .rdx :: winRegs) W hcnt hts hLay hxr hQ hex 12 (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂ hQ0)
    fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (p2_words s₃.mem base).symm.trans ?_
    have e := e₃
    generalize (2 : Nat) ^ (64 * 12) = Q' at e hsum
    rcases Nat.eq_zero_or_pos (regsVal s₃ (accs 12)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e
    · have := Nat.le_mul_of_pos_right Q' h0
      omega_using [e, hsum, this]
  · have := q₃.2.2.2.2.2
    simp only [R1, show ¬ 12 ≤ 6 by decide, show (12 : Nat) ≠ 7 by decide, ↓reduceIte] at this
    exact this
  · have := q₃.1
    rw [Nat.add_sub_cancel] at this
    exact this
  · refine (f₁₂.mono (fun r hr => ?_) fun y hy => hy.elim).trans (f₃.mono (fun r hr => hr) fun y hy => ?_)
    · rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_right _ (by revert h; generalize r = q; revert q; decide)
      · exact List.mem_append_left _ (by revert h; generalize r = q; revert q; decide)
    · rcases hy with ⟨c, hc, h⟩ | h | h
      · exact .inl (p2T c hc y h).1
      · exact .inl (tmp_selW h)
      · exact .inr h
  · exact ((XKeep.of_eq x₁).trans (XKeep.of_eq x₂)).trans q₃.2.1



end VG.Proof.P384.X86_64.Pairs
