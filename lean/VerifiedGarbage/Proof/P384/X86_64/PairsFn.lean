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

theorem movq_low (v : BitVec 64) : ((0 : BitVec 64) ++ v).extractLsb' 0 64 = v :=
  BitVec.extractLsb'_append_eq_right

/-- `o₁` (`r12`), `o₂` (`r13`), `rbx` and `rsi` into the low quadwords of `xmm0` … `xmm3`. -/
theorem keepIn_ok (s : State) :
    WP isa (.block keepIn) s fun s' =>
      (s'.xmm .xmm0).extractLsb' 0 64 = s.gpr .r12 ∧ (s'.xmm .xmm1).extractLsb' 0 64 = s.gpr .r13 ∧
      (s'.xmm .xmm2).extractLsb' 0 64 = s.gpr .rbx ∧ (s'.xmm .xmm3).extractLsb' 0 64 = s.gpr .rsi ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.cf = s.cf ∧ XKeep s s' := by
  apply WP.of_runBlock
  simp only [keepIn, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun x hx _ _ => ?_⟩
  · simp only [xmm_setXmm', reduceCtorEq, ↓reduceIte, RegUpd.gpr_setXmm]; exact movq_low _
  · simp only [xmm_setXmm', reduceCtorEq, ↓reduceIte, RegUpd.gpr_setXmm]; exact movq_low _
  · simp only [xmm_setXmm', reduceCtorEq, ↓reduceIte, RegUpd.gpr_setXmm]; exact movq_low _
  · simp only [xmm_setXmm', ↓reduceIte, RegUpd.gpr_setXmm]; exact movq_low _
  · have h0 := hx 0 (by decide); have h1 := hx 1 (by decide); have h2 := hx 2 (by decide); have h3 := hx 3 (by decide)
    simp only [selX, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    simp only [xmm_setXmm', h0, h1, h2, h3, ↓reduceIte]

/-- `rbx` and `rsi` from the low quadwords of `xmm2` and `xmm3`. -/
theorem keepOut_ok (s : State) :
    WP isa (.block keepOut) s fun s' =>
      s'.gpr .rbx = (s.xmm .xmm2).extractLsb' 0 64 ∧ s'.gpr .rsi = (s.xmm .xmm3).extractLsb' 0 64 ∧
      Keeps [.rbx, .rsi] s s' ∧ s'.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [keepOut, runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨by simp [RegUpd.gpr_setReg], by simp [RegUpd.gpr_setReg, RegUpd.xmm_setReg], ⟨fun q hq => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [RegUpd.gpr_setReg, hq.1, hq.2]
  all_goals simp [RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.xmm_setReg]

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

theorem tmp_selW {y : Nat} (h : selW y) : Tmp y := by unfold selW Tmp CTR O1W at *; omega_using [h]

theorem p1At_tmp {c y : Nat} (hc : c < 12) (h : at8 (p1At c) y) : Tmp y ∧ ¬ selW y := by
  unfold at8 p1At P1L at h; unfold Tmp selW P1L P2L O1W CTR; omega_using [h, hc]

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

/-- Product 1's twelve columns into `P1L`, `P1H`, `o₁`, `o₂`, `rbx` and `rsi` kept in `xmm0` … `xmm3`. -/
theorem phase1_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra rb : Reg} (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi)
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a b : Nat} {A B : Nat → Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (ha : a + 48 ≤ size) (hb : b + 48 ≤ size) (hoa : Out a) (hob : Out b) (hops : Ops s.mem base a b A B)
    (hsum : hsm (fun c => cs A B (ts c)) 12 < 2 ^ (64 * 12)) :
    WP isa (.block (phase1 ra rb ts)) s fun s' =>
      wordsVal s'.mem base P1L 12 = hsm (fun c => cs A B (ts c)) 12 ∧
      (s'.xmm .xmm0).extractLsb' 0 64 = s.gpr .r12 ∧ (s'.xmm .xmm1).extractLsb' 0 64 = s.gpr .r13 ∧
      (s'.xmm .xmm2).extractLsb' 0 64 = s.gpr .rbx ∧ (s'.xmm .xmm3).extractLsb' 0 64 = s.gpr .rsi ∧
      Fr [.rax, .rdx, .rcx, .r8, .r9] base Tmp s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  rw [phase1, List.append_assoc, WP.block_append_iff]
  refine WP.mono (keepIn_ok s) fun s₁ ⟨x0, x1, x2, x3, g₁, m₁, rd₁, wr₁, _, xk₁⟩ => ?_
  have f₁ : Fr [] base (fun _ => False) s s₁ := ⟨fun r _ => by rw [g₁], fun x _ => by rw [m₁], rd₁, wr₁⟩
  have hs₁ := f₁.scr hs (by decide)
  have hops₁ : Ops s₁.mem base a b A B := by rw [m₁]; exact hops
  rw [WP.block_append_iff]
  refine WP.mono (clearAcc_ok s₁) fun s₂ ⟨z₂, k₂, x₂⟩ => ?_
  have f₂ : Fr [.rcx, .r8, .r9] base (fun _ => False) s₁ s₂ := Fr.of_keeps k₂
  have hs₂ := f₂.scr hs₁ (by decide)
  have hops₂ : Ops s₂.mem base a b A B := by rw [k₂.2.1]; exact hops₁
  have nr : ∀ r, r = ra ∨ r = rb → r ∉ [Reg.rcx, .r8, .r9] := fun r h => by
    rcases h with rfl | rfl
    · exact hra'.1
    · exact hrb''.1
  have hra₂ : s₂.gpr ra = BitVec.ofNat 64 a := by rw [k₂.1 _ (nr _ (.inl rfl)), g₁, hra]
  have hrb₂ : s₂.gpr rb = BitVec.ofNat 64 b := by rw [k₂.1 _ (nr _ (.inr rfl)), g₁, hrb]
  have hLay : StepLay size a b p1At (fun _ => False) := {
    la := ha, lb := hb, nw := hnw
    ldst := fun c hc => by unfold p1At P1L; omega_using [hc, hsz]
    ldA := fun c hc y hy => by
      have ht := (p1At_tmp hc hy).1
      exact ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
        Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht⟩
    ldd := fun c hc c' hc' hne => by unfold p1At; omega_using [hne]
    lW := fun _ hy => hy.elim }
  rw [show (List.range 12).flatMap (fun c => col ra rb ts p1At c) =
      (List.range 12).flatMap (fun c => col ra rb ts p1At c ++ ([] : List Instr)) by simp only [List.append_nil]]
  refine WP.mono (steps_ok hrb' hra' hrb'' (A := A) (B := B) ts p1At (fun _ => []) (fun _ t => t.xmm = s₂.xmm) []
    (fun _ => False) hcnt hts hLay (fun r hr => absurd hr List.not_mem_nil)
    (fun c hc t t' hq hf hx => hx.trans hq) (fun c hc t ht hq => WP.block_nil ⟨hq, Fr.refl _ _ _ _⟩) 12
    (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂ rfl) fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsm_words]
    have e := e₃
    unfold p1At at e
    generalize (2 : Nat) ^ (64 * 12) = Q at e hsum
    rcases Nat.eq_zero_or_pos (regsVal s₃ (accs 12)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e
    · have := Nat.le_mul_of_pos_right Q h0
      omega_using [e, hsum, this]
  · rw [q₃, x₂]; exact x0
  · rw [q₃, x₂]; exact x1
  · rw [q₃, x₂]; exact x2
  · rw [q₃, x₂]; exact x3
  · refine ((f₁.mono (fun r hr => by simp at hr) fun y hy => hy.elim).trans (f₂.mono (fun r hr => ?_) fun y hy => hy.elim)).trans
      (f₃.mono (fun r hr => ?_) fun y hy => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]
    · rcases hy with ⟨c, hc, h⟩ | h
      · exact (p1At_tmp hc h).1
      · exact h.elim
  · exact xk₁.trans (XKeep.of_eq (q₃.trans x₂))

/-! ## Phase 2 -/

theorem p2At_tmp {c y : Nat} (hc : c < 12) (h : at8 (p2At c) y) : Tmp y ∧ ¬ selW y := by
  unfold at8 p2At P2L P2H at h; unfold Tmp selW P1L P2L P2H CTR O1W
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
theorem csubO_scal (x : XReg) : scalCode (.block (csubO x)) = true := by
  simp only [csubO, scalCode, List.all_append, List.all_cons, List.all_nil, scalarI, storesX, cmovsX, chain, hiRegs]
  rfl

/-- What runs beside product 2's column `c`: product 1's reduction's next part. -/
theorem p1Piece_ok {t : State} {base : Addr} {size : Nat} (hs : Scr t base size) (hsz : 4096 ≤ size) {T H o c : Nat}
    (hT : T < 2 ^ (64 * 6)) (hR : R1 base T H o c t) (hH : wordsVal t.mem base P1H 6 = H) (hHp : H < p384)
    (hw : (t.xmm .xmm0).extractLsb' 0 64 = BitVec.ofNat 64 o) (ho : o + 48 ≤ size)
    (hmod : wordsVal t.mem base modOff 6 = p384)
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
    refine WP.mono (WP.vecKeep (csubO_scal .xmm0) (csubO_ok hs hw ho hmod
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
theorem loadLow_scal (t : Nat) : scalCode (.block (loadLow t)) = true := by
  simp only [loadLow, lowRegs, loads, scalCode, List.all_cons, List.all_nil, scalarI]; rfl

theorem loadLow_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t : Nat} (ht : t + 48 ≤ size) :
    WP isa (.block (loadLow t)) s fun s' => RedSt (wordsVal s.mem base t 6) 0 s' ∧ Keeps lowRegs s s' ∧
      s'.xmm = s.xmm := by
  refine WP.mono (WP.vecKeep (loadLow_scal t) (pLoads_ok lowRegs hs (a := t)
    (by unfold lowRegs; simp; omega_using [ht]) fr6_low)) fun s' ⟨⟨e, k⟩, x, _⟩ => ⟨⟨0, by decide, ?_⟩, k, x⟩
  rw [wins0, e]; simp [lowRegs]

/-- Product 2's twelve columns into `P2L`, `P2H`, with product 1's reduction into `[o₁]`, `o₁` in `xmm0`. -/
theorem phase2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra rb : Reg} (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi) (hab : ra ∉ winRegs ∧ rb ∉ winRegs)
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a b : Nat} {A B : Nat → Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (ha : a + 48 ≤ size) (hb : b + 48 ≤ size) (hoa : Out a) (hob : Out b) (hops : Ops s.mem base a b A B)
    (hsum : hsm (fun c => cs A B (ts c)) 12 < 2 ^ (64 * 12))
    {H o : Nat} (hH : wordsVal s.mem base P1H 6 = H) (hHp : H < p384)
    (hw : (s.xmm .xmm0).extractLsb' 0 64 = BitVec.ofNat 64 o) (ho : o + 48 ≤ size) (hoo : Out o)
    (hoa' : o + 48 ≤ a ∨ a + 48 ≤ o) (hob' : o + 48 ≤ b ∨ b + 48 ≤ o)
    (hmod : wordsVal s.mem base modOff 6 = p384) (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff) :
    WP isa (.block (phase2 ra rb ts)) s fun s' =>
      wordsVal s'.mem base P2L 6 + 2 ^ (64 * 6) * wordsVal s'.mem base P2H 6 = hsm (fun c => cs A B (ts c)) 12 ∧
      (∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = wordsVal s.mem base P1L 6 + U * p384) ∧ W ≤ p384 ∧
        wordsVal s'.mem base o 6 = (W + H) % p384) ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base (fun y => Tmp y ∨ (o ≤ y ∧ y < o + 48)) s s' ∧
      s'.xmm = s.xmm := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  have notA : ∀ y, Tmp y → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y) := fun y ht =>
    ⟨Classical.byContradiction fun h => hoa y (by omega_using [h]) (by omega_using [h]) ht,
      Classical.byContradiction fun h => hob y (by omega_using [h]) (by omega_using [h]) ht⟩
  have oT : ∀ y, o ≤ y → y < o + 48 → ¬ Tmp y := hoo
  have p2T : ∀ c < 12, ∀ y, at8 (p2At c) y → Tmp y := fun c hc y h => (p2At_tmp hc h).1
  have p2H : ∀ c < 12, ∀ y, P1H ≤ y → y < P1H + 48 → ¬ at8 (p2At c) y := fun c hc y h1 h2 h => by
    unfold at8 p2At P2L P2H P1H at *; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, h1, h2]
  have p2M : ∀ c < 12, ∀ y, modOff ≤ y → y < modOff + 48 → ¬ at8 (p2At c) y := fun c hc y h1 h2 h => by
    unfold at8 p2At P2L P2H modOff at *; split at h <;> rename_i h6 <;> omega_using [h, hc, h6, h1, h2]
  have oH : ∀ y, P1H ≤ y → y < P1H + 48 → ¬ (o ≤ y ∧ y < o + 48) := fun y h1 h2 h =>
    oT _ h.1 h.2 (by unfold Tmp P1H P1L P2L at *; omega_using [h1, h2])
  have oM : ∀ y, modOff ≤ y → y < modOff + 48 → ¬ (o ≤ y ∧ y < o + 48) := fun y h1 h2 h => by
    unfold modOff at *; omega_using [h1, h2, h, hmo]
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
  have hx₂ : s₂.xmm = s.xmm := x₂.trans x₁
  let W : Nat → Prop := fun y => o ≤ y ∧ y < o + 48
  let Q : Nat → State → Prop := fun c t =>
    t.xmm = s.xmm ∧ wordsVal t.mem base P1H 6 = H ∧
      wordsVal t.mem base modOff 6 = p384 ∧ R1 base (wordsVal s.mem base P1L 6) H o c t
  have hLay : StepLay size a b p2At W := {
    la := ha, lb := hb, nw := hnw
    ldst := fun c hc => by unfold p2At P2L P2H; split <;> rename_i h6 <;> omega_using [hc, hsz, h6]
    ldA := fun c hc y hy => notA y (p2T c hc y hy)
    ldd := fun c hc c' hc' hne => by
      unfold p2At P2L P2H; split <;> rename_i h6 <;> split <;> rename_i h6' <;> omega_using [hne, hc, hc', h6, h6']
    lW := fun y h => ⟨by omega_using [h, hoa'], by omega_using [h, hob'], fun c hc h' => oT y h.1 h.2 (p2T c hc y h')⟩ }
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
      Q c t' := fun c hc t t' ⟨q2, q4, q5, q6⟩ hf hx =>
    ⟨hx.trans q2, by rw [wordsVal_fr hf (p2H c hc) hHn]; exact q4, by rw [wordsVal_fr hf (p2M c hc) hMn]; exact q5,
      q6.of_fr hf winA (fun y h1 h2 h => oT y h1 h2 (p2T c hc y h)) hon⟩
  have hT := wordsVal_lt s.mem base P1L 6
  have hex : ∀ c < 12, ∀ t, Scr t base size → Q c t →
      WP isa (.block (p1Piece c)) t fun t' => Q (c + 1) t' ∧ Fr (.rax :: .rdx :: winRegs) base W t t' := by
    intro c hc t ht ⟨q2, q4, q5, q6⟩
    refine WP.mono (p1Piece_ok ht hsz hT q6 q4 hHp (by rw [q2]; exact hw) ho q5 hmo) fun t₁ ⟨R', f', x'⟩ => ?_
    exact ⟨⟨x'.trans q2, (wordsVal_fr f' (fun y h1 h2 h => oH y h1 h2 h) hHn).trans q4,
      (wordsVal_fr f' (fun y h1 h2 h => oM y h1 h2 h) hMn).trans q5, R'⟩, f'⟩
  have hra₂ : s₂.gpr ra = BitVec.ofNat 64 a := by rw [f₁₂.gpr _ nr.1, hra]
  have hrb₂ : s₂.gpr rb = BitVec.ofNat 64 b := by rw [f₁₂.gpr _ nr.2, hrb]
  have hops₂ : Ops s₂.mem base a b A B := by rw [hm₂]; exact hops
  have hQ0 : Q 0 s₂ := ⟨hx₂, by rw [hm₂]; exact hH, by rw [hm₂]; exact hmod, hR₂⟩
  refine WP.mono (steps_ok hrb' hra' hrb'' (A := A) (B := B) ts p2At p1Piece Q
    (.rax :: .rdx :: winRegs) W hcnt hts hLay hxr hQ hex 12 (Nat.le_refl _) s₂ hs₂ hra₂ hrb₂ hops₂ z₂ hQ0)
    fun s₃ ⟨q₃, f₃, acc₃, e₃⟩ => ⟨?_, ?_, ?_, q₃.1⟩
  · refine (p2_words s₃.mem base).symm.trans ?_
    have e := e₃
    generalize (2 : Nat) ^ (64 * 12) = Q' at e hsum
    rcases Nat.eq_zero_or_pos (regsVal s₃ (accs 12)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e
    · have := Nat.le_mul_of_pos_right Q' h0
      omega_using [e, hsum, this]
  · have := q₃.2.2.2
    simp only [R1, show ¬ 12 ≤ 6 by decide, show (12 : Nat) ≠ 7 by decide, ↓reduceIte] at this
    exact this
  · refine (f₁₂.mono (fun r hr => ?_) fun y hy => hy.elim).trans (f₃.mono (fun r hr => hr) fun y hy => ?_)
    · rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_right _ (by revert h; generalize r = q; revert q; decide)
      · exact List.mem_append_left _ (by revert h; generalize r = q; revert q; decide)
    · rcases hy with ⟨c, hc, h⟩ | h
      · exact .inl (p2T c hc y h)
      · exact .inr h

/-! ## Phase 3 -/

theorem wins_rax {k : Nat} {q : Reg} (hq : q ∈ wins k) : q ≠ .rax := by
  have hw : ∀ q ∈ wins k, q ∈ winRegs := fun q hq => by
    rw [wins_eq] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact win7_mem _
  have := hw q hq
  revert this; generalize q = r; revert r; decide

theorem addHigh_scal' (t : Nat) : scalCode (.block (addHigh t)) = true := by
  simp only [addHigh, hiRegs, chain, scalCode, List.all_append, List.all_cons, List.all_nil, scalarI]; rfl

/-- The six rounds of product 2's reduction. -/
theorem rounds3_ok {base : Addr} {size : Nat} {T : Nat} {t₀ : State} :
    ∀ k ≤ 6, Scr t₀ base size → RedSt T 0 t₀ →
      WP isa (.block ((List.range k).flatMap Impl.P384.X86_64.Pairs.roundW)) t₀ fun t =>
        RedSt T k t ∧ Fr (.rax :: .rdx :: winRegs) base (fun _ => False) t₀ t ∧ t.xmm = t₀.xmm
  | 0, _, _, hR => WP.block_nil ⟨hR, Fr.refl _ _ _ _, rfl⟩
  | k + 1, hk, hs, hR => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (rounds3_ok k (by omega_using [hk]) hs hR) fun t₁ ⟨r₁, f₁, x₁⟩ => ?_
    refine WP.mono (WP.vecKeep (roundW_scal k (by omega_using [hk])) (redStep_ok t₁ (by omega_using [hk]) r₁))
      fun t₂ ⟨⟨r₂, k₂⟩, x₂, _⟩ => ⟨r₂, f₁.trans ((Fr.of_keeps k₂).mono (fun r hr => hr) fun _ h => h), x₂.trans x₁⟩

/-- Product 2's reduction into `[o₂]`, `o₂` in `xmm1`, then `rbx` and `rsi` back from `xmm2` and `xmm3`. -/
theorem phase3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {H o : Nat} (hH : wordsVal s.mem base P2H 6 = H) (hHp : H < p384)
    (hw : (s.xmm .xmm1).extractLsb' 0 64 = BitVec.ofNat 64 o) (ho : o + 48 ≤ size)
    (hmod : wordsVal s.mem base modOff 6 = p384) (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff) :
    WP isa (.block phase3) s fun s' =>
      (∃ W, (∃ U, U < 2 ^ (64 * 6) ∧ 2 ^ (64 * 6) * W = wordsVal s.mem base P2L 6 + U * p384) ∧ W ≤ p384 ∧
        wordsVal s'.mem base o 6 = (W + H) % p384) ∧
      s'.gpr .rbx = (s.xmm .xmm2).extractLsb' 0 64 ∧ s'.gpr .rsi = (s.xmm .xmm3).extractLsb' 0 64 ∧
      Fr (.rax :: .rdx :: winRegs) base (fun y => o ≤ y ∧ y < o + 48) s s' ∧ s'.xmm = s.xmm := by
  have hn := hs.nowrap
  have hnw : size ≤ 2 ^ 64 := by omega_using [hn]
  have hT := wordsVal_lt s.mem base P2L 6
  rw [phase3, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loadLow_ok hs (t := P2L) (by unfold P2L; omega_using [hsz])) fun s₁ ⟨r₁, k₁, x₁⟩ => ?_
  have f₁ : Fr (.rax :: .rdx :: winRegs) base (fun _ => False) s s₁ :=
    (Fr.of_keeps k₁).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h
  have hs₁ := f₁.scr hs (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (rounds3_ok 6 (Nat.le_refl _) hs₁ r₁) fun s₂ ⟨r₂, f₂, x₂⟩ => ?_
  have hs₂ := f₂.scr hs₁ (by decide)
  have hm₂ : s₂.mem = s.mem := by rw [show s₂.mem = s₁.mem from funext fun x => f₂.mem x (fun h => h), k₁.2.1]
  have hle := r₂.le hT
  obtain ⟨U, hU, eU⟩ := r₂
  rw [wins6] at eU
  rw [WP.block_append_iff]
  refine WP.mono (WP.vecKeep (addHigh_scal' P2H) (addHigh_ok hs₂ (t := P2H) (by unfold P2H; omega_using [hsz])))
    fun s₃ ⟨⟨e₃, k₃⟩, x₃, _⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [hm₂, hH] at e₃
  have hx₃ : s₃.xmm = s.xmm := x₃.trans (x₂.trans x₁)
  have hmod₃ : wordsVal s₃.mem base modOff 6 = p384 := by rw [k₃.2.1, hm₂, hmod]
  rw [WP.block_append_iff]
  refine WP.mono (WP.vecKeep (csubO_scal .xmm1) (csubO_ok hs₃ (by rw [hx₃]; exact hw) ho hmod₃
    (by unfold modOff; omega_using [hsz]) hmo (by rw [e₃]; omega_using [hle, hHp])))
    fun s₄ ⟨⟨e₄, f₄⟩, x₄, _⟩ => ?_
  refine WP.mono (keepOut_ok s₄) fun s₅ ⟨b₅, i₅, k₅, x₅⟩ => ?_
  have f₃₄ : Fr (.rax :: .rdx :: winRegs) base (fun y => o ≤ y ∧ y < o + 48) s₂ s₄ :=
    ((Fr.of_keeps k₃).mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h).trans
      (f₄.mono (fun r hr => by revert hr; generalize r = q; revert q; decide) fun _ h => h)
  have hx₄ : s₄.xmm = s.xmm := x₄.trans hx₃
  refine ⟨⟨regsVal s₂ hiRegs, ⟨U, hU, by rw [eU]⟩, hle, by rw [k₅.2.1, e₄, e₃]⟩, by rw [b₅, hx₄],
    by rw [i₅, hx₄], ?_, x₅.trans hx₄⟩
  exact ((f₁.mono (fun r hr => hr) fun _ h => h.elim).trans (f₂.mono (fun r hr => hr) fun y hy => hy.elim)).trans
    (f₃₄.trans ((Fr.of_keeps (W := fun _ => False) k₅).mono (fun r hr => by revert hr; generalize r = q; revert q; decide)
      fun _ h => h.elim))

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

/-- The two products, from their parts: phase 1 with `ra₁`, `rb₁`, phase 2 with `ra₂`, `rb₂`; `rbx` and `rsi`
kept. -/
theorem body_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {ra1 rb1 ra2 rb2 : Reg}
    (r1 : rb1 ≠ .rax ∧ (ra1 ∉ accRegs ∧ ra1 ≠ .rax ∧ ra1 ≠ .rdx ∧ ra1 ≠ .rdi) ∧ (rb1 ∉ accRegs ∧ rb1 ≠ .rdx ∧ rb1 ≠ .rdi))
    (r2 : rb2 ≠ .rax ∧ (ra2 ∉ accRegs ∧ ra2 ≠ .rax ∧ ra2 ≠ .rdx ∧ ra2 ≠ .rdi) ∧ (rb2 ∉ accRegs ∧ rb2 ≠ .rdx ∧ rb2 ≠ .rdi) ∧
      ra2 ∉ winRegs ∧ rb2 ∉ winRegs ∧ ra2 ∉ [Reg.rax, .rdx, .rcx, .r8, .r9] ∧ rb2 ∉ [Reg.rax, .rdx, .rcx, .r8, .r9])
    {ts : Nat → List (Nat × Nat × Bool)} (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6)
    (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    {a1 b1 o1 a2 b2 o2 : Nat}
    (g1 : s.gpr ra1 = BitVec.ofNat 64 a1) (g2 : s.gpr rb1 = BitVec.ofNat 64 b1) (g3 : s.gpr .r12 = BitVec.ofNat 64 o1)
    (g4 : s.gpr ra2 = BitVec.ofNat 64 a2) (g5 : s.gpr rb2 = BitVec.ofNat 64 b2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l2 : b1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l5 : b2 + 48 ≤ size)
    (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t2 : Out b1) (t3 : Out o1) (t4 : Out a2) (t5 : Out b2) (_t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p2 : o1 + 48 ≤ b2 ∨ b2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hid1 : hsm (fun c => cs (wA s.mem base a1) (wA s.mem base b1) (ts c)) 12 =
      wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6)
    (hid2 : hsm (fun c => cs (wA s.mem base a2) (wA s.mem base b2) (ts c)) 12 =
      wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hB1 : wordsVal s.mem base b1 6 < p384)
    (hA2 : wordsVal s.mem base a2 6 < p384) (hB2 : wordsVal s.mem base b2 6 < p384) :
    WP isa (.seq (.block (phase1 ra1 rb1 ts)) (.seq (.block (phase2 ra2 rb2 ts)) (.block phase3))) s
      fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6 % p384 ∧
      s'.gpr .rbx = s.gpr .rbx ∧ s'.gpr .rsi = s.gpr .rsi ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' := by
  have hn := hs.nowrap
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
    (B := wA s.mem base b1) (fun _ _ => ⟨rfl, rfl⟩) (by rw [hid1]; exact pp hA1 hB1))
    fun s₁ ⟨e₁, w0, w1, w2, w3, f₁, x₁⟩ => ?_
  have hs₁ := f₁.scr hs (by decide)
  rw [hid1, words12] at e₁
  have hH1 := high_lt e₁.symm (prod_lt hA1 hB1)
  have g4' : s₁.gpr ra2 = BitVec.ofNat 64 a2 := by rw [f₁.gpr _ ra2c, g4]
  have g5' : s₁.gpr rb2 = BitVec.ofNat 64 b2 := by rw [f₁.gpr _ rb2c, g5]
  have hops2 : Ops s₁.mem base a2 b2 (wA s.mem base a2) (wA s.mem base b2) :=
    Ops.of_fr (fun _ _ => ⟨rfl, rfl⟩) f₁ (fun y hy => ⟨notT t4 y hy, notT t5 y hy⟩) (by omega_using [l4, hnw])
      (by omega_using [l5, hnw])
  have hmod₁ : wordsVal s₁.mem base modOff 6 = p384 := by rw [wordsVal_fr f₁ mT hMn, hmod]
  rw [g3] at w0
  rw [g6] at w1
  -- phase 2
  apply WP.seq
  refine WP.mono (phase2_ok hs₁ hsz rb2a ra2' rb2' ⟨ra2w, rb2w⟩ hcnt hts g4' g5' l4 l5 t4 t5 hops2
    (by rw [hid2]; exact pp hA2 hB2) rfl hH1 w0 l3 t3 p1 p2 hmod₁ m1)
    fun s₂ ⟨e₂, r₂, f₂, x₂⟩ => ?_
  have hs₂ := f₂.scr hs₁ (by decide)
  rw [hid2] at e₂
  have hH2 := high_lt e₂.symm (prod_lt hA2 hB2)
  have hmod₂ : wordsVal s₂.mem base modOff 6 = p384 := by
    rw [wordsVal_fr f₂ (fun y h1 h2 h => by
      rcases h with h | h
      · exact mT y h1 h2 h
      · unfold modOff at *; omega_using [h, h1, h2, m1]) hMn, hmod₁]
  -- phase 3
  refine WP.mono (phase3_ok hs₂ hsz rfl hH2 (by rw [x₂]; exact w1) l6 hmod₂ m2) fun s₃ ⟨r₃, b₃, i₃, f₃, x₃⟩ => ?_
  obtain ⟨W1, ⟨U1, -, eU1⟩, -, eo1⟩ := r₂
  obtain ⟨W2, ⟨U2, -, eU2⟩, -, eo2⟩ := r₃
  have ho1 : wordsVal s₃.mem base o1 6 = wordsVal s₂.mem base o1 6 := wordsVal_fr f₃ (fun y h1 h2 h => by
    omega_using [h, h1, h2, p3]) (by omega_using [l3, hnw])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho1, eo1]; exact Nat.mod_lt _ (by unfold p384; omega_using [])
  · rw [ho1]
    generalize (2 : Nat) ^ (64 * 6) = Q at e₁ eU1 ⊢
    exact mont_final e₁.symm eU1 eo1
  · rw [eo2]; exact Nat.mod_lt _ (by unfold p384; omega_using [])
  · generalize (2 : Nat) ^ (64 * 6) = Q at e₂ eU2 ⊢
    exact mont_final e₂.symm eU2 eo2
  · rw [b₃, x₂, w2]
  · rw [i₃, x₂, w3]
  · refine ((f₁.mono (fun r hr => List.mem_append_left _ hr) fun y hy => Or.inl hy).trans
      (f₂.mono (fun r hr => hr) fun y hy => ?_)).trans (f₃.mono (fun r hr => List.mem_append_right _ hr) fun y hy => ?_)
    · rcases hy with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr hy)
  · exact (x₁.trans (XKeep.of_eq x₂)).trans (XKeep.of_eq x₃)


theorem hsm_wA (m : Mem) (base : Addr) (a : Nat) : hsm (wA m base a) 6 = wordsVal m base a 6 := hsm_words m base a 6

/-- `vg_p384_mul2`: `[o₁] = [a₁] [b₁] R⁻¹` and `[o₂] = [a₂] [b₂] R⁻¹ mod p`, the offsets in `r10d`, `r11d`,
`r12d`, `r14d`, `r15d`, `r13d`; `rbx` and `rsi` kept. -/
theorem mul2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {a1 b1 o1 a2 b2 o2 : Nat}
    (g1 : s.gpr .r10 = BitVec.ofNat 64 a1) (g2 : s.gpr .r11 = BitVec.ofNat 64 b1) (g3 : s.gpr .r12 = BitVec.ofNat 64 o1)
    (g4 : s.gpr .r14 = BitVec.ofNat 64 a2) (g5 : s.gpr .r15 = BitVec.ofNat 64 b2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l2 : b1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l5 : b2 + 48 ≤ size)
    (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t2 : Out b1) (t3 : Out o1) (t4 : Out a2) (t5 : Out b2) (t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p2 : o1 + 48 ≤ b2 ∨ b2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hB1 : wordsVal s.mem base b1 6 < p384)
    (hA2 : wordsVal s.mem base a2 6 < p384) (hB2 : wordsVal s.mem base b2 6 < p384) :
    WP isa mul2Body s fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base b1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base b2 6 % p384 ∧
      s'.gpr .rbx = s.gpr .rbx ∧ s'.gpr .rsi = s.gpr .rsi ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' :=
  body_ok (ra1 := .r10) (rb1 := .r11) (ra2 := .r14) (rb2 := .r15) hs hsz (by decide) (by decide)
    mulTerms_cnt mulTerms_lt g1 g2 g3 g4 g5 g6 l1 l2 l3 l4 l5 l6 t1 t2 t3 t4 t5 t6 p1 p2 p3 m1 m2
    hmod (by rw [hsm_mul, hsm_wA, hsm_wA]) (by rw [hsm_mul, hsm_wA, hsm_wA]) hA1 hB1 hA2 hB2

/-- `vg_p384_sqr2`: `[o₁] = [a₁]² R⁻¹` and `[o₂] = [a₂]² R⁻¹ mod p`, the offsets in `r10d`, `r12d`, `r14d`,
`r13d`; `rbx` and `rsi` kept. -/
theorem sqr2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : 4096 ≤ size)
    {a1 o1 a2 o2 : Nat}
    (g1 : s.gpr .r10 = BitVec.ofNat 64 a1) (g3 : s.gpr .r12 = BitVec.ofNat 64 o1)
    (g4 : s.gpr .r14 = BitVec.ofNat 64 a2) (g6 : s.gpr .r13 = BitVec.ofNat 64 o2)
    (l1 : a1 + 48 ≤ size) (l3 : o1 + 48 ≤ size) (l4 : a2 + 48 ≤ size) (l6 : o2 + 48 ≤ size)
    (t1 : Out a1) (t3 : Out o1) (t4 : Out a2) (t6 : Out o2)
    (p1 : o1 + 48 ≤ a2 ∨ a2 + 48 ≤ o1) (p3 : o1 + 48 ≤ o2 ∨ o2 + 48 ≤ o1)
    (m1 : modOff + 48 ≤ o1 ∨ o1 + 48 ≤ modOff) (m2 : modOff + 48 ≤ o2 ∨ o2 + 48 ≤ modOff)
    (hmod : wordsVal s.mem base modOff 6 = p384)
    (hA1 : wordsVal s.mem base a1 6 < p384) (hA2 : wordsVal s.mem base a2 6 < p384) :
    WP isa sqr2Body s fun s' =>
      wordsVal s'.mem base o1 6 < p384 ∧
      wordsVal s'.mem base o1 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a1 6 * wordsVal s.mem base a1 6 % p384 ∧
      wordsVal s'.mem base o2 6 < p384 ∧
      wordsVal s'.mem base o2 6 * 2 ^ (64 * 6) % p384 = wordsVal s.mem base a2 6 * wordsVal s.mem base a2 6 % p384 ∧
      s'.gpr .rbx = s.gpr .rbx ∧ s'.gpr .rsi = s.gpr .rsi ∧
      Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ (.rax :: .rdx :: winRegs)) base
        (fun y => Tmp y ∨ (o1 ≤ y ∧ y < o1 + 48) ∨ (o2 ≤ y ∧ y < o2 + 48)) s s' ∧ XKeep s s' :=
  body_ok (ra1 := .r10) (rb1 := .r10) (ra2 := .r14) (rb2 := .r14) hs hsz (by decide) (by decide)
    sqrTerms_cnt sqrTerms_lt g1 g1 g3 g4 g4 g6 l1 l1 l3 l4 l4 l6 t1 t1 t3 t4 t4 t6 p1 p1 p3 m1 m2
    hmod (by rw [hsm_sqr, hsm_wA]) (by rw [hsm_sqr, hsm_wA]) hA1 hA1 hA2 hA2

end VG.Proof.P384.X86_64.Pairs
