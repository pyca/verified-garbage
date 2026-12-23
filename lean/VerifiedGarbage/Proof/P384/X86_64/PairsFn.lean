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

/-- Product 1's twelve columns into `P1L`, `P1H`, `o₁` and `o₂` kept. -/
theorem phase1_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra rb : Reg} (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi)
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a b : Nat} {A B : Nat → Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (ha : a + 48 ≤ size) (hb : b + 48 ≤ size) (hoa : Out a) (hob : Out b) (hops : Ops s.mem base a b A B)
    (hsum : hsm (fun c => cs A B (ts c)) 12 < 2 ^ (64 * 12))
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ n s) :
    WP isa (.block (phase1 ra rb ts)) s fun s' =>
      wordsVal s'.mem base P1L 12 = hsm (fun c => cs A B (ts c)) 12 ∧
      word s'.mem base O1W = s.gpr .rbx ∧ word s'.mem base O2W = s.gpr .r13 ∧
      SelOk base size m₀ idx inc σ n s' ∧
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
  let Q : Nat → State → Prop := fun _ t => SelOk base size m₀ idx inc σ n t ∧ XKeep s₂ t
  rw [show ((List.range 12).flatMap fun c => col ra rb ts p1At c) =
      (List.range 12).flatMap fun c => col ra rb ts p1At c ++ [] by simp only [List.append_nil]]
  refine WP.mono (steps_ok hrb' hra' hrb'' (A := A) (B := B) ts p1At (fun _ => []) Q [.rax] selW
    hcnt hts (p1Lay hsz hnw ha hb hoa hob)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨Ne.symm hra'.2.1, Ne.symm hrb', by decide⟩)
    (fun c hc t t' hq hf hx => ⟨hq.1.of_fr hf (fun y hy => ⟨by have := tmp_lt (p1At_tmp hc hy).1; omega_using [this, hsz],
        (p1At_tmp hc hy).2⟩) hn hsz' (fun x _ => by rw [hx]), hq.2.trans (XKeep.of_eq hx)⟩)
    (fun _ _ _ _ hq _ => WP.block_nil ⟨hq, Fr.refl _ _ _ _, rfl⟩) 12 (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂
    ⟨hσ₂, fun _ _ _ _ => rfl⟩) fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, q₃.1, ?_, ?_⟩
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
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact win6_mem _
    rw [regsVal_fr hf fun q hq => hr q (hw q hq)]
    exact e
  · rename_i hc
    simp only [hc, ↓reduceIte] at h
    obtain ⟨Wv, hU, hle, e⟩ := h
    exact ⟨Wv, hU, hle, by rw [wordsVal_fr hf ho hn]; exact e⟩

theorem roundW_scal : ∀ c < 6, scalCode (.block (roundW (cAcc c 0) c)) = true := by decide
theorem roundW_scal3 : ∀ c < 6, scalCode (.block (roundW .rcx c)) = true := by decide
theorem addHigh_scal : scalCode (.block (addHigh P1H)) = true := by decide
theorem csubO_scal (ow : Nat) : scalCode (.block (csubO ow)) = true := by
  simp only [csubO, scalCode, List.all_append, List.all_cons, List.all_nil, scalarI, storesX, cmovsX, chain, hiRegs, lowRegs]
  rfl

theorem cAcc0_acc (c : Nat) : cAcc c 0 ∈ accRegs := accs_sub c _ (List.mem_cons_self ..)

theorem cAcc0_ne (c : Nat) : cAcc c 0 ∉ winRegs ∧ cAcc c 0 ≠ .rax ∧ cAcc c 0 ≠ .rdx := by
  have := cAcc0_acc c
  revert this; generalize cAcc c 0 = r; revert r; decide

/-- What runs beside product 2's column `c`, through its cleared register `cAcc c 0`: product 1's
reduction's next part. -/
theorem p1Piece_ok {t : State} {base : Addr} {size : Nat} (hs : Scr t base size) (hsz : 4096 ≤ size) {T H o c : Nat}
    (hT : T < 2 ^ (64 * 6)) (hR : R1 base T H o c t) (hH : wordsVal t.mem base P1H 6 = H) (hHp : H < p384)
    (hw : word t.mem base O1W = BitVec.ofNat 64 o) (ho : o + 48 ≤ size) (hmod : wordsVal t.mem base modOff 6 = p384)
    (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff) (hz : t.gpr (cAcc c 0) = 0) :
    WP isa (.block (p1Piece c)) t fun t' => R1 base T H o (c + 1) t' ∧
      Fr (.rax :: .rdx :: cAcc c 0 :: winRegs) base (fun y => o ≤ y ∧ y < o + 48) t t' ∧ t'.xmm = t.xmm ∧
      t'.gpr (cAcc c 0) = 0 := by
  have hn := hs.nowrap
  rcases Nat.lt_or_ge c 6 with h6 | h6
  · simp only [p1Piece, h6, ↓reduceIte]
    simp only [R1, show c ≤ 6 by omega_using [h6], ↓reduceIte] at hR
    refine WP.mono (WP.vecKeep (roundW_scal c h6) (redStep_ok t h6 (cAcc0_ne c) hR)) fun t' ⟨⟨r', z', k'⟩, x', _⟩ =>
      ⟨?_, Fr.of_keeps k', x', z'⟩
    simp only [R1, show c + 1 ≤ 6 by omega_using [h6], ↓reduceIte]; exact r'
  rcases Nat.lt_or_ge c 7 with h7 | h7
  · obtain rfl : c = 6 := by omega_using [h6, h7]
    have e6 : cAcc 6 0 = .rcx := rfl
    rw [e6]
    simp only [p1Piece, Nat.lt_irrefl, ↓reduceIte]
    simp only [R1, Nat.le_refl, ↓reduceIte] at hR
    have hle := hR.le hT
    obtain ⟨U, hU, eU⟩ := hR
    rw [wins6] at eU
    rw [List.append_assoc, WP.block_append_iff]
    refine WP.mono (WP.vecKeep addHigh_scal (addHigh_ok hs (t := P1H) (by unfold P1H; omega_using [hsz])))
      fun t₁ ⟨⟨e₁, k₁⟩, x₁, _⟩ => ?_
    have ht₁ := hs.of_keeps k₁ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (WP.vecKeep (csubO_scal O1W) (csubO_ok ht₁ (by rw [k₁.2.1]; exact hw)
      (by unfold O1W; omega_using [hsz]) ho (by rw [k₁.2.1]; exact hmod)
      (by unfold modOff; omega_using [hsz]) hmo (by rw [e₁, hH]; omega_using [hle, hHp])))
      fun t₂ ⟨⟨e₂, f₂⟩, x₂, _⟩ => ?_
    refine WP.mono (WP.vecKeep (by decide) (xorSelf_ok t₂ .rcx)) fun t₃ ⟨⟨z₃, k₃⟩, x₃, _⟩ =>
      ⟨?_, (((Fr.of_keeps k₁).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) (fun _ h => h)).trans
        (f₂.mono (fun r hr => by revert hr; generalize r = q; revert q; decide) (fun _ h => h))).trans
        ((Fr.of_keeps k₃).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) (fun _ h => h)),
        by rw [x₃, x₂, x₁], z₃⟩
    simp only [R1, show ¬ 6 + 1 ≤ 6 by decide, ↓reduceIte]
    refine ⟨regsVal t hiRegs, ⟨U, hU, eU⟩, hle, ?_⟩
    rw [k₃.2.1, e₂, e₁, hH]
  · simp only [p1Piece, show ¬ c < 6 by omega_using [h6], show c ≠ 6 by omega_using [h7], ↓reduceIte]
    refine WP.block_nil ⟨?_, Fr.refl _ _ _ _, rfl, hz⟩
    simp only [R1, show ¬ c ≤ 6 by omega_using [h7], ↓reduceIte] at hR
    simp only [R1, show ¬ c + 1 ≤ 6 by omega_using [h7], ↓reduceIte]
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
theorem loadLow_scal (t : Nat) : scalCode (.block (loadLow t)) = true := by
  simp only [loadLow, lowRegs, loads, scalCode, List.all_cons, List.all_nil, scalarI]; rfl

theorem loadLow_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t : Nat} (ht : t + 48 ≤ size) :
    WP isa (.block (loadLow t)) s fun s' => RedSt (wordsVal s.mem base t 6) 0 s' ∧ Keeps lowRegs s s' ∧
      s'.xmm = s.xmm := by
  refine WP.mono (WP.vecKeep (loadLow_scal t) (pLoads_ok lowRegs hs (a := t)
    (by unfold lowRegs; simp; omega_using [ht]) fr6_low)) fun s' ⟨⟨e, k⟩, x, _⟩ => ⟨⟨0, by decide, ?_⟩, k, x⟩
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
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base (fun y => Tmp y ∨ (o ≤ y ∧ y < o + 48)) s s' ∧
      XKeep s s' ∧ word s'.mem base O2W = word s.mem base O2W := by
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
  refine WP.mono (loadLow_ok hs (t := P1L) (by unfold P1L; omega_using [hsz])) fun s₁ ⟨r₁, k₁, x₁⟩ => ?_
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
  have hxr : ∀ r ∈ accRegs ++ (Reg.rax :: .rdx :: winRegs), r ≠ ra ∧ r ≠ rb ∧ r ≠ .rdi := fun r hr' => by
    rcases List.mem_append.mp hr' with ha | hr
    · exact ⟨fun h => hra'.1 (h ▸ ha), fun h => hrb''.1 (h ▸ ha), by revert ha; generalize r = q; revert q; decide⟩
    refine ⟨fun h => ?_, fun h => ?_, by revert hr; generalize r = q; revert q; decide⟩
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
  have hex : ∀ c < 12, ∀ t, Scr t base size → Q c t → t.gpr (cAcc c 0) = 0 →
      WP isa (.block (p1Piece c ++ unitIf (us.contains c))) t fun t' =>
        Q (c + 1) t' ∧ Fr (accRegs ++ (.rax :: .rdx :: winRegs)) base W t t' ∧
        regsVal t' (accs (c + 1)) = regsVal t (accs (c + 1)) := by
    intro c hc t ht ⟨q1, q2, q3, q4, q5, q6⟩ hz
    rw [WP.block_append_iff]
    refine WP.mono (p1Piece_ok ht hsz hT q6 q4 hHp q3 ho q5 hmo hz) fun t₁ ⟨R', f'₀, x', z'⟩ => ?_
    have hacc₁ : regsVal t₁ (accs (c + 1)) = regsVal t (accs (c + 1)) := regsVal_congr fun r hr => by
      by_cases h0 : r = cAcc c 0
      · rw [h0, z', hz]
      · refine f'₀.gpr r fun hm => ?_
        rcases List.mem_cons.mp hm with h | hm
        · exact absurd (h ▸ accs_sub _ r hr) (by decide)
        rcases List.mem_cons.mp hm with h | hm
        · exact absurd (h ▸ accs_sub _ r hr) (by decide)
        rcases List.mem_cons.mp hm with h | hm
        · exact h0 h
        · have := accs_sub _ r hr
          revert this hm; generalize r = q; revert q; decide
    have f' : Fr (accRegs ++ (.rax :: .rdx :: winRegs)) base (fun y => o ≤ y ∧ y < o + 48) t t₁ :=
      f'₀.mono (fun r hr => by
        rcases List.mem_cons.mp hr with h | hr
        · exact List.mem_append_right _ (h ▸ List.mem_cons_self ..)
        rcases List.mem_cons.mp hr with h | hr
        · exact List.mem_append_right _ (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases List.mem_cons.mp hr with h | hr
        · exact List.mem_append_left _ (h ▸ cAcc0_acc c)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) fun _ h => h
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
      refine WP.mono (selUnitOk_ok ht₁ hsz' q1'') fun t₂ ⟨so, fu, xu⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
          (fu.mono (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; decide)
            fun y hy => Or.inl hy)
      · rw [← hacc₁]
        exact regsVal_congr fun r hr => fu.gpr r fun h => by
          simp only [List.mem_singleton] at h; subst h; exact absurd (accs_sub _ _ hr) (by decide)
    · simp only [unitIf, hcu, Bool.false_eq_true, ↓reduceIte]
      have e1 : cnt us (c + 1) = cnt us c := by simp only [cnt, hcu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact WP.block_nil ⟨⟨by rw [e1]; exact q1', q2.trans (XKeep.of_eq x'), q3', q4', q5', R'⟩,
        f'.mono (fun r hr => hr) fun y hy => Or.inr hy, hacc₁⟩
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
    (accRegs ++ (.rax :: .rdx :: winRegs)) W hcnt hts hLay hxr hQ hex 12 (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂ hQ0)
    fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (p2_words s₃.mem base).symm.trans ?_
    have e := e₃
    generalize (2 : Nat) ^ (64 * 12) = Q' at e hsum
    rcases Nat.eq_zero_or_pos (regsVal s₃ (accs 12)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e
    · have := Nat.le_mul_of_pos_right Q' h0
      omega_using [e, hsum, this]
  · have := q₃.2.2.2.2.2
    simp only [R1, show ¬ 12 ≤ 6 by decide, ↓reduceIte] at this
    exact this
  · have := q₃.1
    rw [Nat.add_sub_cancel] at this
    exact this
  · refine (f₁₂.mono (fun r hr => ?_) fun y hy => hy.elim).trans (f₃.mono (fun r hr => by
      revert hr; generalize r = q; revert q; decide) fun y hy => ?_)
    · rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_right _ (by revert h; generalize r = q; revert q; decide)
      · exact List.mem_append_left _ (by revert h; generalize r = q; revert q; decide)
    · rcases hy with ⟨c, hc, h⟩ | h | h
      · exact .inl (p2T c hc y h).1
      · exact .inl (tmp_selW h)
      · exact .inr h
  · exact ((XKeep.of_eq x₁).trans (XKeep.of_eq x₂)).trans q₃.2.1
  · rw [f₃.word (fun i hi hw => by
      rcases hw with ⟨c, hc, h⟩ | h | h
      · unfold at8 p2At P2L P2H O2W at h; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, hi]
      · unfold selW COLP O2W at h; omega_using [h, hi]
      · exact oT _ h.1 h.2 (by unfold Tmp O2W O1W CTR; omega_using [hi]))
      (by unfold O2W; omega_using [hsz, hnw]), hm₂]



/-! ## Phase 3 -/

theorem wins_rax {k : Nat} {q : Reg} (hq : q ∈ wins k) : q ≠ .rax := by
  have hw : ∀ q ∈ wins k, q ∈ winRegs := fun q hq => by
    rw [wins_eq] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact win6_mem _
  have := hw q hq
  revert this; generalize q = r; revert r; decide

theorem addHigh_scal' (t : Nat) : scalCode (.block (addHigh t)) = true := by
  simp only [addHigh, hiRegs, lowRegs, chain, scalCode, List.all_append, List.all_cons, List.all_nil, scalarI]; rfl

/-- The six rounds of product 2's reduction, a unit after round `u`. -/
theorem rounds3_ok {base : Addr} {size : Nat} (hsz : CTR + 16 ≤ size) {T u : Nat} {m₀ : Mem}
    {idx inc : BitVec 128} {σ : Sel} {n : Nat} {t₀ : State} (hn : base.toNat + size ≤ 2 ^ 64) :
    ∀ k ≤ 6, Scr t₀ base size → RedSt T 0 t₀ → SelOk base size m₀ idx inc σ (n + 1) t₀ →
      WP isa (.block ((List.range k).flatMap fun i => Impl.P384.X86_64.Pairs.roundW .rcx i ++ unitIf (i == u))) t₀ fun t =>
        RedSt T k t ∧
        SelOk base size m₀ idx inc (if k ≤ u then σ else unitStep m₀ idx inc σ) (if k ≤ u then n + 1 else n) t ∧
        Fr (.rax :: .rdx :: .rcx :: winRegs) base selW t₀ t ∧ XKeep t₀ t
  | 0, _, _, hR, hσ => WP.block_nil ⟨hR, by simp only [Nat.zero_le, ↓reduceIte]; exact hσ, Fr.refl _ _ _ _,
      fun _ _ _ _ => rfl⟩
  | k + 1, hk, hs, hR, hσ => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (rounds3_ok hsz hn k (by omega_using [hk]) hs hR hσ) fun t₁ ⟨r₁, q₁, f₁, x₁⟩ => ?_
    have ht₁ := f₁.scr hs (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (WP.vecKeep (roundW_scal3 k (by omega_using [hk])) (redStep_ok t₁ (by omega_using [hk])
      (by decide) r₁)) fun t₂ ⟨⟨r₂, _, k₂⟩, x₂, _⟩ => ?_
    have f₂ : Fr (.rax :: .rdx :: .rcx :: winRegs) base (fun _ => False) t₁ t₂ := Fr.of_keeps k₂
    have ht₂ := f₂.scr ht₁ (by decide)
    have q₂ := q₁.of_fr f₂ (fun _ h => h.elim) hn hsz fun x _ => by rw [x₂]
    have fr12 := f₁.trans (f₂.mono (fun r hr => hr) fun _ h => h.elim)
    by_cases hku : k = u
    · subst hku
      simp only [unitIf, beq_self_eq_true, ↓reduceIte]
      simp only [Nat.le_refl, ↓reduceIte] at q₂
      refine WP.mono (selUnitOk_ok ht₂ hsz q₂) fun t₃ ⟨so, fu, xu⟩ => ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨U, hU, e⟩ := r₂
        exact ⟨U, hU, by rw [regsVal_fr fu fun q hq h => by
          simp only [List.mem_singleton] at h; subst h; exact wins_rax hq rfl]; exact e⟩
      · simp only [show ¬ k + 1 ≤ k by omega_using [], ↓reduceIte]; exact so
      · exact fr12.trans (fu.mono (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..)
          fun _ h => h)
      · exact (x₁.trans (XKeep.of_eq x₂)).trans xu
    · simp only [unitIf, beq_iff_eq, hku, ↓reduceIte]
      have e1 : (k + 1 ≤ u) = (k ≤ u) := propext ⟨fun h => by omega_using [h], fun h => by omega_using [h, hku]⟩
      refine WP.block_nil ⟨r₂, ?_, fr12, x₁.trans (XKeep.of_eq x₂)⟩
      simp only [e1]; exact q₂

/-- Product 2's reduction into `[o₂]`, a unit after round `u`. -/
theorem phase3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {H o : Nat} (hH : wordsVal s.mem base P2H 6 = H) (hHp : H < p384)
    (hw : word s.mem base O2W = BitVec.ofNat 64 o) (ho : o + 48 ≤ size) (hoo : Out o)
    (hmod : wordsVal s.mem base modOff 6 = p384) (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff)
    {u : Nat} (hu : u < 6) {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat}
    (hσ : SelOk base size m₀ idx inc σ (n + 1) s) :
    WP isa (.block (phase3 u)) s fun s' =>
      (∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = wordsVal s.mem base P2L 6 + U * p384) ∧ W ≤ p384 ∧
        wordsVal s'.mem base o 6 = (W + H) % p384) ∧
      SelOk base size m₀ idx inc (unitStep m₀ idx inc σ) n s' ∧
      Fr (.rax :: .rdx :: .rcx :: winRegs) base (fun y => selW y ∨ (o ≤ y ∧ y < o + 48)) s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  have hsz' : CTR + 16 ≤ size := by unfold CTR; omega_using [hsz]
  have hT := wordsVal_lt s.mem base P2L 6
  have sH : ∀ y, P2H ≤ y → y < P2H + 48 → ¬ selW y := fun y h1 h2 h => by
    unfold selW COLP CTR P2H at *; omega_using [h, h1, h2]
  have sM : ∀ y, modOff ≤ y → y < modOff + 48 → ¬ selW y := fun y h1 h2 h => by
    unfold selW COLP CTR modOff at *; omega_using [h, h1, h2]
  have sO2 : ∀ i < 8, ¬ selW (O2W + i) := fun i hi h => by unfold selW COLP O2W at h; omega_using [h, hi]
  have hHn : P2H + 48 ≤ 2 ^ 64 := by unfold P2H; omega_using [hsz, hnw]
  have hMn : modOff + 48 ≤ 2 ^ 64 := by unfold modOff; omega_using [hsz, hnw]
  have hO2n : O2W + 8 ≤ 2 ^ 64 := by unfold O2W; omega_using [hsz, hnw]
  rw [phase3, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loadLow_ok hs (t := P2L) (by unfold P2L; omega_using [hsz])) fun s₁ ⟨r₁, k₁, x₁⟩ => ?_
  have f₁ : Fr (.rax :: .rdx :: .rcx :: winRegs) base (fun _ => False) s s₁ :=
    (Fr.of_keeps k₁).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h
  have hs₁ := f₁.scr hs (by decide)
  have hσ₁ := hσ.of_fr f₁ (fun _ h => h.elim) hn hsz' fun x _ => by rw [x₁]
  rw [WP.block_append_iff]
  refine WP.mono (rounds3_ok (u := u) hsz' hn 6 (Nat.le_refl _) hs₁ r₁ hσ₁) fun s₂ ⟨r₂, q₂, f₂, x₂⟩ => ?_
  simp only [show ¬ 6 ≤ u by omega_using [hu], ↓reduceIte] at q₂
  have hs₂ := f₂.scr hs₁ (by decide)
  have hm12 : ∀ d, (∀ y, d ≤ y → y < d + 48 → ¬ selW y) → d + 48 ≤ 2 ^ 64 →
      wordsVal s₂.mem base d 6 = wordsVal s.mem base d 6 := fun d hd hdn => by
    rw [wordsVal_fr f₂ hd hdn, k₁.2.1]
  have hle := r₂.le hT
  obtain ⟨U, hU, eU⟩ := r₂
  rw [wins6] at eU
  rw [WP.block_append_iff]
  refine WP.mono (WP.vecKeep (addHigh_scal' P2H) (addHigh_ok hs₂ (t := P2H) (by unfold P2H; omega_using [hsz])))
    fun s₃ ⟨⟨e₃, k₃⟩, x₃, _⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [hm12 P2H sH hHn, hH] at e₃
  have hw₃ : word s₃.mem base O2W = BitVec.ofNat 64 o := by
    rw [k₃.2.1, f₂.word (fun i hi h => sO2 i hi h) hO2n, k₁.2.1, hw]
  have hmod₃ : wordsVal s₃.mem base modOff 6 = p384 := by rw [k₃.2.1, hm12 modOff sM hMn, hmod]
  refine WP.mono (WP.vecKeep (csubO_scal O2W) (csubO_ok hs₃ hw₃ (by unfold O2W; omega_using [hsz]) ho hmod₃
    (by unfold modOff; omega_using [hsz]) hmo (by rw [e₃]; omega_using [hle, hHp])))
    fun s₄ ⟨⟨e₄, f₄⟩, x₄, _⟩ => ?_
  have f₃₄ : Fr (.rax :: .rdx :: .rcx :: winRegs) base (fun y => o ≤ y ∧ y < o + 48) s₂ s₄ :=
    ((Fr.of_keeps k₃).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h).trans
      (f₄.mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h)
  refine ⟨⟨regsVal s₂ hiRegs, ⟨U, hU, by rw [eU]⟩, hle, by rw [e₄, e₃]⟩, ?_, ?_, ?_⟩
  · exact q₂.of_fr f₃₄ (fun y hy => ⟨by omega_using [hy, ho], fun h => hoo y hy.1 hy.2 (tmp_selW h)⟩)
      hn hsz' fun x _ => by rw [x₄, x₃]
  · exact ((f₁.mono (fun r hr => hr) fun _ h => h.elim).trans (f₂.mono (fun r hr => hr) fun y hy => Or.inl hy)).trans
      (f₃₄.mono (fun r hr => hr) fun y hy => Or.inr hy)
  · exact ((XKeep.of_eq x₁).trans x₂).trans ((XKeep.of_eq x₃).trans (XKeep.of_eq x₄))

/-! ## The functions -/

theorem words12 (m : Mem) (base : Addr) :
    wordsVal m base P1L 12 = wordsVal m base P1L 6 + 2 ^ (64 * 6) * wordsVal m base P1H 6 := by
  rw [← hsm_words m base P1L 12, hsm_split, hsm_words, ← hsm_words m base P1H 6,
    hsm_congr (n := 6) (f := fun c => (word m base (P1L + 8 * (c + 6))).toNat)
      (g := fun c => (word m base (P1H + 8 * c)).toNat) fun c _ => by
      rw [show P1L + 8 * (c + 6) = P1H + 8 * c by unfold P1L P1H; omega_using []]]

theorem mont_final {AB T H W U o p Q : Nat} (h1 : AB = T + Q * H) (h2 : Q * W = T + U * p)
    (h3 : o = (W + H) % p) : o * Q % p = AB % p := by
  rw [h3, Nat.mod_mul_mod, Nat.add_mul, Nat.mul_comm W Q, Nat.mul_comm H Q, h2, h1, Nat.add_right_comm,
    Nat.add_mul_mod_self_right]

theorem high_lt {AB T H Q p : Nat} (h1 : AB = T + Q * H) (h2 : AB < p * Q) : H < p := by
  refine Nat.lt_of_not_le fun h => ?_
  have := Nat.mul_le_mul_left Q h
  rw [Nat.mul_comm Q p] at this
  omega_using [h1, h2, this]

theorem prod_lt {A B : Nat} (hA : A < p384) (hB : B < p384) : A * B < p384 * 2 ^ (64 * 6) :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hA (Nat.le_of_lt hB) (by omega_using [hB]))
    (Nat.mul_le_mul_left _ (by unfold p384; omega_using []))

/-- A word's value, as the columns read it. -/
def wA (m : Mem) (base : Addr) (a : Nat) (i : Nat) : Nat := (word m base (a + 8 * i)).toNat

/-- `test r12, r12`: `ZF` for `r12 = 0`. -/
theorem testR12_ok (s : State) {j : Nat} (hj' : j < 2 ^ 64) (hb : s.gpr .r12 = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .test .r12 (.reg .r12)]) s fun s' =>
      s'.zf = some (decide (j = 0)) ∧ Keeps [] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.zf_arithFlags, hb, BitVec.and_self]
  refine ⟨?_, fun r _ => rfl, rfl, rfl, rfl⟩
  congr 1
  by_cases h : j = 0
  · subst h; rfl
  · have hne : BitVec.ofNat 64 j ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      simpa [Nat.mod_eq_of_lt hj'] using this)
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact hne

/-- The branch of `.ite .e` that `ZF` chooses. -/
theorem ite_e {s : State} {d : Bool} {X Y : Prog isa} {Q : State → Prop} (z : s.zf = some d)
    (h : WP isa (if d then X else Y) s Q) : WP isa (.ite .e X Y) s Q :=
  WP.ite d z (fun e => by rw [e] at h; exact h) (fun e => by rw [e] at h; exact h)

/-- A unit, then `test r12, r12`. -/
theorem unitTest_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {j : Nat} (hj : j < 2 ^ 64) (hb : s.gpr .r12 = BitVec.ofNat 64 j)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 1) s) :
    WP isa (.block (selUnit ++ testSqr)) s fun t =>
      t.zf = some (decide (j = 0)) ∧ SelOk base size m₀ idx inc (unitStep m₀ idx inc σ) n t ∧
      Fr [.rax] base selW s t ∧ XKeep s t := by
  rw [WP.block_append_iff]
  refine WP.mono (selUnitOk_ok hs hsz hσ) fun t ⟨q, f, x⟩ => ?_
  refine WP.mono (WP.vecKeep (by decide) (testR12_ok t hj (by rw [f.gpr _ (by decide), hb])))
    fun t' ⟨⟨z, k⟩, hx, _⟩ => ?_
  have f' : Fr [] base (fun _ => False) t t' := Fr.of_keeps k
  exact ⟨z, q.of_fr f' (fun _ h => h.elim) hs.nowrap hsz (fun _ _ => by rw [hx]),
    f.trans (f'.mono (fun r h => absurd h List.not_mem_nil) fun _ h => h.elim), XKeep.trans x (XKeep.of_eq hx)⟩

/-- The two products, from their parts: phase 1 with `ra₁`, `rb₁`, a unit and the test of `r12 = j`, phase 2
with `ra₂`, `rb₂` (the branch that test chooses), a unit, phase 3. -/
theorem body_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra1 rb1 ra2 rb2 : Reg}
    (r1 : rb1 ≠ .rax ∧ (ra1 ∉ accRegs ∧ ra1 ≠ .rax ∧ ra1 ≠ .rdx ∧ ra1 ≠ .rdi) ∧ (rb1 ∉ accRegs ∧ rb1 ≠ .rdx ∧ rb1 ≠ .rdi))
    (r2 : rb2 ≠ .rax ∧ (ra2 ∉ accRegs ∧ ra2 ≠ .rax ∧ ra2 ≠ .rdx ∧ ra2 ≠ .rdi) ∧ (rb2 ∉ accRegs ∧ rb2 ≠ .rdx ∧ rb2 ≠ .rdi) ∧
      ra2 ∉ winRegs ∧ rb2 ∉ winRegs ∧ ra2 ∉ [Reg.rax, .rdx, .rcx, .r8, .r9] ∧ rb2 ∉ [Reg.rax, .rdx, .rcx, .r8, .r9])
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6) {us : List Nat}
    {j : Nat} (hj : j < 2 ^ 64) (g7 : s.gpr .r12 = BitVec.ofNat 64 j) {X Y : Prog isa}
    (hXY : (if decide (j = 0) then X else Y) = .block (phase2 ra2 rb2 ts us))
    {a1 b1 o1 a2 b2 o2 : Nat}
    (g1 : s.gpr ra1 = BitVec.ofNat 64 a1) (g2 : s.gpr rb1 = BitVec.ofNat 64 b1) (g3 : s.gpr .rbx = BitVec.ofNat 64 o1)
    (g4 : s.gpr ra2 = BitVec.ofNat 64 a2) (g5 : s.gpr rb2 = BitVec.ofNat 64 b2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l2 : b1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l5 : b2 + 48 ≤ size)
    (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t2 : Out b1) (t3 : Out o1) (t4 : Out a2) (t5 : Out b2) (t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p2 : o1 + 48 ≤ b2 ∨ b2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hid1 : hsm (fun c => cs (wA s.mem base a1) (wA s.mem base b1) (ts c)) 12 =
      wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6)
    (hid2 : hsm (fun c => cs (wA s.mem base a2) (wA s.mem base b2) (ts c)) 12 =
      wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hB1 : wordsVal s.mem base b1 6 < p384)
    (hA2 : wordsVal s.mem base a2 6 < p384) (hB2 : wordsVal s.mem base b2 6 < p384)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat}
    (hσ : SelOk base size m₀ idx inc σ (n + (cnt us 12 + 3)) s) :
    WP isa (.seq (.block (phase1 ra1 rb1 ts)) (.seq (.block (selUnit ++ testSqr))
      (.seq (.ite .e X Y) (.block (selUnit ++ phase3 2))))) s fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6 % p384 ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc (cnt us 12 + 3) σ) n s' ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  have hsz' : CTR + 16 ≤ size := by unfold CTR; omega_using [hsz]
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain ⟨rb1a, ra1', rb1'⟩ := r1
  obtain ⟨rb2a, ra2', rb2', ra2w, rb2w, ra2c, rb2c⟩ := r2
  have notT : ∀ {a : Nat}, Out a → ∀ y, Tmp y → y < a ∨ a + 48 ≤ y := fun ha y ht =>
    Classical.byContradiction fun h => ha y (by omega_using [h]) (by omega_using [h]) ht
  have mT : ∀ y, modOff ≤ y → y < modOff + 48 → ¬ Tmp y := fun y h1 h2 h => by
    unfold Tmp modOff P1L P2L O1W CTR P2H at *; omega_using [h, h1, h2]
  have hMn : modOff + 48 ≤ 2 ^ 64 := by unfold modOff; omega_using [hsz, hnw]
  have pp : ∀ {A B : Nat}, A < p384 → B < p384 → A * B < 2 ^ (64 * 12) := fun hA hB =>
    Nat.lt_of_lt_of_le (prod_lt hA hB) (by unfold p384; omega_using [])
  -- phase 1
  apply WP.seq
  refine WP.mono (phase1_ok hs hsz rb1a ra1' rb1' hcnt hts g1 g2 l1 l2 t1 t2 (A := wA s.mem base a1)
    (B := wA s.mem base b1) (fun _ _ => ⟨rfl, rfl⟩) (by rw [hid1]; exact pp hA1 hB1) (m₀ := m₀) (idx := idx) (inc := inc)
    (σ := σ) (n := n + (cnt us 12 + 3)) hσ)
    fun s₁₀ ⟨e₁, w1, w2, q₁₀, f₁₀, x₁₀⟩ => ?_
  have hs₁₀ := f₁₀.scr hs (by decide)
  -- the unit and the test
  apply WP.seq
  refine WP.mono (unitTest_ok hs₁₀ hsz' hj (by rw [f₁₀.gpr _ (by decide), g7]) (m₀ := m₀) (idx := idx) (inc := inc)
    (σ := σ) (n := n + cnt us 12 + 2)
    (by rw [show n + cnt us 12 + 2 + 1 = n + (cnt us 12 + 3) by omega_using []]; exact q₁₀))
    fun s₁ ⟨z₁, q₁, fu, xu⟩ => ?_
  have hs₁ := fu.scr hs₁₀ (by decide)
  have nS : ∀ d, d + 48 ≤ O1W → ∀ y, d ≤ y → y < d + 48 → ¬ selW y := fun d hd y h1 h2 h => by
    unfold selW COLP CTR O1W at *; omega_using [h, h1, h2, hd]
  have eL : wordsVal s₁.mem base P1L 6 = wordsVal s₁₀.mem base P1L 6 :=
    wordsVal_fr fu (nS _ (by decide)) (by unfold P1L; omega_using [hsz, hnw])
  have eH : wordsVal s₁.mem base P1H 6 = wordsVal s₁₀.mem base P1H 6 :=
    wordsVal_fr fu (nS _ (by decide)) (by unfold P1H; omega_using [hsz, hnw])
  rw [← fu.word (fun i hi h => by unfold selW COLP O1W at h; omega_using [h, hi])
    (by unfold O1W; omega_using [hsz, hnw])] at w1
  rw [← fu.word (fun i hi h => by unfold selW COLP O2W at h; omega_using [h, hi])
    (by unfold O2W; omega_using [hsz, hnw])] at w2
  have f₁ : Fr [.rax, .rdx, .rcx, .r8, .r9] base Tmp s s₁ :=
    f₁₀.trans (fu.mono (fun r h => by simp at h; simp [h]) fun y h => tmp_selW h)
  have x₁ : XKeep s s₁ := x₁₀.trans xu
  have hmod₁₀ : wordsVal s₁₀.mem base modOff 6 = p384 := by rw [wordsVal_fr f₁₀ mT hMn, hmod]
  rw [hid1, words12, ← eL, ← eH] at e₁
  have hH1 := high_lt e₁.symm (prod_lt hA1 hB1)
  have g4' : s₁.gpr ra2 = BitVec.ofNat 64 a2 := by rw [f₁.gpr _ ra2c, g4]
  have g5' : s₁.gpr rb2 = BitVec.ofNat 64 b2 := by rw [f₁.gpr _ rb2c, g5]
  have hops2 : Ops s₁.mem base a2 b2 (wA s.mem base a2) (wA s.mem base b2) :=
    Ops.of_fr (fun _ _ => ⟨rfl, rfl⟩) f₁ (fun y hy => ⟨notT t4 y hy, notT t5 y hy⟩) (by omega_using [l4, hnw])
      (by omega_using [l5, hnw])
  have hmod₁ : wordsVal s₁.mem base modOff 6 = p384 := by
    rw [wordsVal_fr fu (fun y h1 h2 h => mT y h1 h2 (tmp_selW h)) hMn, hmod₁₀]
  rw [g3] at w1
  -- phase 2, the branch the test chose
  apply WP.seq
  refine ite_e z₁ ?_
  rw [hXY]
  refine WP.mono (phase2_ok hs₁ hsz rb2a ra2' rb2' ⟨ra2w, rb2w⟩ hcnt hts g4' g5' l4 l5 t4 t5 hops2
    (by rw [hid2]; exact pp hA2 hB2) rfl hH1 w1 l3 t3 p1 p2 hmod₁ m1 (m₀ := m₀) (idx := idx) (inc := inc)
    (σ := unitStep m₀ idx inc σ) (n := n + 2)
    (by rw [show n + 2 + cnt us 12 = n + cnt us 12 + 2 by omega_using []]; exact q₁))
    fun s₂ ⟨e₂, r₂, q₂, f₂, x₂, w₂⟩ => ?_
  have hs₂ := f₂.scr hs₁ (by decide)
  rw [hid2] at e₂
  have hH2 := high_lt e₂.symm (prod_lt hA2 hB2)
  have hmod₂ : wordsVal s₂.mem base modOff 6 = p384 := by
    rw [wordsVal_fr f₂ (fun y h1 h2 h => by
      rcases h with h | h
      · exact mT y h1 h2 h
      · unfold modOff at *; omega_using [h, h1, h2, m1]) hMn, hmod₁]
  rw [w2, g6] at w₂
  -- a unit, then phase 3
  rw [WP.block_append_iff]
  refine WP.mono (selUnitOk_ok hs₂ hsz' (n := n + 1) q₂) fun s₂' ⟨q₂', fu₂, xu₂⟩ => ?_
  have hs₂' := fu₂.scr hs₂ (by decide)
  have e₂' : wordsVal s₂'.mem base P2L 6 = wordsVal s₂.mem base P2L 6 :=
    wordsVal_fr fu₂ (nS _ (by decide)) (by unfold P2L; omega_using [hsz, hnw])
  have eH2 : wordsVal s₂'.mem base P2H 6 = wordsVal s₂.mem base P2H 6 :=
    wordsVal_fr fu₂ (fun y h1 h2 h => by unfold selW COLP CTR P2H at *; omega_using [h, h1, h2])
      (by unfold P2H; omega_using [hsz, hnw])
  rw [← fu₂.word (fun i hi h => by unfold selW COLP O2W at h; omega_using [h, hi])
    (by unfold O2W; omega_using [hsz, hnw])] at w₂
  have hmod₂' : wordsVal s₂'.mem base modOff 6 = p384 := by
    rw [wordsVal_fr fu₂ (fun y h1 h2 h => mT y h1 h2 (tmp_selW h)) hMn, hmod₂]
  refine WP.mono (phase3_ok hs₂' hsz eH2 hH2 w₂ l6 t6 hmod₂' m2 (by decide) q₂') fun s₃ ⟨r₃, q₃, f₃, x₃⟩ => ?_
  rw [e₂'] at r₃
  obtain ⟨W1, ⟨U1, -, eU1⟩, -, eo1⟩ := r₂
  obtain ⟨W2, ⟨U2, -, eU2⟩, -, eo2⟩ := r₃
  have f₃' : Fr (.rax :: .rdx :: .rcx :: winRegs) base (fun y => selW y ∨ (o2 ≤ y ∧ y < o2 + 48)) s₂ s₃ :=
    (fu₂.mono (fun r h => by simp at h; simp [h]) fun y h => .inl h).trans f₃
  have ho1 : wordsVal s₃.mem base o1 6 = wordsVal s₂.mem base o1 6 := wordsVal_fr f₃' (fun y h1 h2 h => by
    rcases h with h | h
    · exact t3 y h1 h2 (tmp_selW h)
    · omega_using [h, h1, h2, p3]) (by omega_using [l3, hnw])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho1, eo1]; exact Nat.mod_lt _ (by unfold p384; omega_using [])
  · rw [ho1]
    generalize (2 : Nat) ^ (64 * 6) = Q at e₁ eU1 ⊢
    exact mont_final e₁.symm eU1 eo1
  · rw [eo2]; exact Nat.mod_lt _ (by unfold p384; omega_using [])
  · generalize (2 : Nat) ^ (64 * 6) = Q at e₂ eU2 ⊢
    exact mont_final e₂.symm eU2 eo2
  · rw [show cnt us 12 + 3 = cnt us 12 + 1 + 1 + 1 from rfl, stepN_succ', stepN_succ', stepN]; exact q₃
  · refine ((f₁.mono (fun r hr => List.mem_append_left _ hr) fun y hy => Or.inl hy).trans
      (f₂.mono (fun r hr => hr) fun y hy => ?_)).trans (f₃'.mono (fun r hr => by
        revert hr; generalize r = q; revert q; decide) fun y hy => ?_)
    · rcases hy with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hy with h | h
      · exact .inl (tmp_selW h)
      · exact .inr (.inr h)
  · exact ((x₁.trans x₂).trans (show XKeep s₂ s₂' from xu₂)).trans x₃


theorem hsm_wA (m : Mem) (base : Addr) (a : Nat) : hsm (wA m base a) 6 = wordsVal m base a 6 := hsm_words m base a 6

/-- What `vg_p384_mul2` runs after phase 1. -/
def mul2Rest : Prog isa :=
  .seq (.block (selUnit ++ testSqr)) <|
  .seq (.ite .e (.block (phase2 .r14 .r14 sqrTerms [3])) (.block (phase2 .r14 .r15 mulTerms []))) <|
  .block (selUnit ++ phase3 2)

/-- `vg_p384_mul2` from the state after its test, which kept everything but the flags: the branch of phase 1,
then the rest. -/
theorem mul2Body_of {s : State} {base : Addr} {j : Nat} (hj : j < 2 ^ 64)
    (hb : s.gpr .r12 = BitVec.ofNat 64 j) {Q : State → Prop}
    (h : ∀ t, Fr [] base (fun _ => False) s t → t.xmm = s.xmm →
      WP isa (.seq (if decide (j = 0) then .block (phase1 .rsi .rsi sqrTerms) else .block (phase1 .rsi .r12 mulTerms))
        mul2Rest) t Q) :
    WP isa mul2Body s Q := by
  refine WP.seq (WP.mono (WP.vecKeep (by decide) (testR12_ok s hj hb)) fun t ⟨⟨z, k⟩, hx, _⟩ => ?_)
  have ht : Fr [] base (fun _ => False) s t := Fr.of_keeps k
  have H := WP.seq_iff.mp (h t ht hx)
  refine WP.seq (WP.ite (decide (j = 0)) z (fun e => ?_) (fun e => ?_))
  · rw [e] at H; exact H
  · rw [e] at H; exact H

/-- `vg_p384_mul2` where `b₁ ≠ 0`: `[o₁] = [a₁] [b₁] R⁻¹` and `[o₂] = [a₂] [b₂] R⁻¹ mod p`, the offsets in `esi`,
`r12d`, `ebx`, `r14d`, `r15d`, `r13d`, and three units of the selection. -/
theorem mul2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {a1 b1 o1 a2 b2 o2 : Nat} (hb0 : b1 ≠ 0)
    (g1 : s.gpr .rsi = BitVec.ofNat 64 a1) (g2 : s.gpr .r12 = BitVec.ofNat 64 b1) (g3 : s.gpr .rbx = BitVec.ofNat 64 o1)
    (g4 : s.gpr .r14 = BitVec.ofNat 64 a2) (g5 : s.gpr .r15 = BitVec.ofNat 64 b2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l2 : b1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l5 : b2 + 48 ≤ size)
    (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t2 : Out b1) (t3 : Out o1) (t4 : Out a2) (t5 : Out b2) (t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p2 : o1 + 48 ≤ b2 ∨ b2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hB1 : wordsVal s.mem base b1 6 < p384)
    (hA2 : wordsVal s.mem base a2 6 < p384) (hB2 : wordsVal s.mem base b2 6 < p384)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 3) s) :
    WP isa mul2Body s fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6 % p384 ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc 3 σ) n s' ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  refine mul2Body_of (base := base) (j := b1) (by omega) g2 fun t ht hx => ?_
  rw [show decide (b1 = 0) = false from decide_eq_false hb0]
  have em : t.mem = s.mem := funext fun x => ht.mem x id
  have kg : ∀ r, t.gpr r = s.gpr r := fun r => ht.gpr r List.not_mem_nil
  have hσt := SelOk.of_fr hσ ht (fun _ h => h.elim) hn (by unfold CTR; omega) fun x _ => by rw [hx]
  have B := body_ok (ra1 := .rsi) (rb1 := .r12) (ra2 := .r14) (rb2 := .r15) (us := []) (ht.scr hs (by decide)) hsz
    (by decide) (by decide) mulTerms_cnt mulTerms_lt (by omega) ((kg _).trans g2)
    (X := .block (phase2 .r14 .r14 sqrTerms [3])) (by rw [decide_eq_false hb0]; rfl) ((kg _).trans g1) ((kg _).trans g2)
    ((kg _).trans g3) ((kg _).trans g4) ((kg _).trans g5) ((kg _).trans g6) l1 l2 l3 l4 l5 l6 t1 t2 t3 t4 t5 t6
    p1 p2 p3 m1 m2 (by rw [em]; exact hmod) (by rw [hsm_mul, hsm_wA, hsm_wA]) (by rw [hsm_mul, hsm_wA, hsm_wA])
    (by rw [em]; exact hA1) (by rw [em]; exact hB1) (by rw [em]; exact hA2) (by rw [em]; exact hB2) hσt
  refine WP.mono B fun s' ⟨r1, e1, r2, e2, σ', f, x'⟩ => ?_
  rw [em] at e1 e2
  exact ⟨r1, e1, r2, e2, σ', (ht.mono (fun r h => absurd h List.not_mem_nil) fun _ h => h.elim).trans f,
    (XKeep.of_eq hx).trans x'⟩

/-- `vg_p384_mul2` where `r12 = 0`: `[o₁] = [a₁]² R⁻¹` and `[o₂] = [a₂]² R⁻¹ mod p`, the offsets in `esi`, `ebx`,
`r14d`, `r13d`, and four units of the selection. -/
theorem sqr2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {a1 o1 a2 o2 : Nat}
    (g1 : s.gpr .rsi = BitVec.ofNat 64 a1) (g2 : s.gpr .r12 = BitVec.ofNat 64 0) (g3 : s.gpr .rbx = BitVec.ofNat 64 o1)
    (g4 : s.gpr .r14 = BitVec.ofNat 64 a2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t3 : Out o1) (t4 : Out a2) (t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hA2 : wordsVal s.mem base a2 6 < p384)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 4) s) :
    WP isa mul2Body s fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base a1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base a2 6 % p384 ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc 4 σ) n s' ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  refine mul2Body_of (base := base) (j := 0) (by decide) g2 fun t ht hx => ?_
  rw [show decide ((0 : Nat) = 0) = true from rfl]
  have em : t.mem = s.mem := funext fun x => ht.mem x id
  have kg : ∀ r, t.gpr r = s.gpr r := fun r => ht.gpr r List.not_mem_nil
  have hσt := SelOk.of_fr hσ ht (fun _ h => h.elim) hn (by unfold CTR; omega) fun x _ => by rw [hx]
  have B := body_ok (ra1 := .rsi) (rb1 := .rsi) (ra2 := .r14) (rb2 := .r14) (us := [3]) (ht.scr hs (by decide)) hsz
    (by decide) (by decide) sqrTerms_cnt sqrTerms_lt (by decide) ((kg _).trans g2)
    (Y := .block (phase2 .r14 .r15 mulTerms [])) rfl ((kg _).trans g1) ((kg _).trans g1)
    ((kg _).trans g3) ((kg _).trans g4) ((kg _).trans g4) ((kg _).trans g6) l1 l1 l3 l4 l4 l6 t1 t1 t3 t4 t4 t6
    p1 p1 p3 m1 m2 (by rw [em]; exact hmod) (by rw [hsm_sqr, hsm_wA]) (by rw [hsm_sqr, hsm_wA])
    (by rw [em]; exact hA1) (by rw [em]; exact hA1) (by rw [em]; exact hA2) (by rw [em]; exact hA2) hσt
  refine WP.mono B fun s' ⟨r1, e1, r2, e2, σ', f, x'⟩ => ?_
  rw [em] at e1 e2
  exact ⟨r1, e1, r2, e2, σ', (ht.mono (fun r h => absurd h List.not_mem_nil) fun _ h => h.elim).trans f,
    (XKeep.of_eq hx).trans x'⟩

end VG.Proof.P384.X86_64.Pairs
