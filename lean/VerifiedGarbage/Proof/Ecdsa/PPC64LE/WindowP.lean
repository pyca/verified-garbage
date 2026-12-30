module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.WindowP
public import VerifiedGarbage.Impl.Ecdsa.P192.PPC64LE
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.WindowAll
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P192
public import VerifiedGarbage.Proof.Ecdh.PPC64LE.Main
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Loop
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Mont.PPC64LE.Csub
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-!
# `[k]P` by windows over the point functions, on PPC64LE, for P-192

`WindowP.Cfg.body p192` (`Impl/Ecdsa/PPC64LE/WindowP.lean`), the function
`vg_p192_windows`, computes `R = [k]P` for the point `P` the point
functions' `Q` holds and `k`'s bits at `bitsAt 3 0` (`body_ok`):

* `ptOp_ok`: a call of a point function, by `Point.ptCall_ok`
  (`Proof/Weierstrass/PPC64LE/LadderP.lean`), puts in `O` a representative of
  the sum of the points its operands represent (`Rep.add`, the complete
  formulas);
* the table (`build_ok`): `[e]P` in entry `e` (`WAll.TabTo`);
* the scan (`scan_ok`): the entry of the nibble to `Q`, every word selected
  under the mask of the entry's index;
* `R = 16 R` (`quad_ok`) and a window (`step_ok`), as `WAll.step_ok`
  computes it (`Window.wstep`).

The numbers are P-192's: three words, the point functions' `O`, `P`, `Q`,
`a` and `3 b` at `3432`, `3504`, `3576`, `3648` and `3672`, their own working
space from `3696`, the table from `4672`, `72` bytes an entry, and `r30`
kept at `1160`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE.WinP

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Mont
open VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Mont
open VG.Proof.Weierstrass.PPC64LE.Point (tmv ptCall_ok)
open VG.Spec.Weierstrass (Point Fe mul onCurve)
open VG.Proof.Ecdsa.PPC64LE.WAll (PtOk TabTo)

/-- P-192's curve. -/
abbrev C : Spec.Weierstrass.Curve := p192.C

/-- The point functions' `O`, `P` and `Q`, and table entry `e`. -/
theorem oP_eq : WindowP.Cfg.oP p192 = ⟨3432, 3456, 3480⟩ := rfl
theorem pP_eq : WindowP.Cfg.pP p192 = ⟨3504, 3528, 3552⟩ := rfl
theorem qP_eq : WindowP.Cfg.qP p192 = ⟨3576, 3600, 3624⟩ := rfl
theorem ent_eq (e : Nat) : Window.Cfg.entry p192 e = ⟨4672 + 72 * e, 4672 + 72 * e + 24, 4672 + 72 * e + 48⟩ := by
  simp only [Window.Cfg.entry, Window.Cfg.tblAt, Window.Cfg.eb, bitsAt]
  refine Pt.mk.injEq _ _ _ _ _ _ ▸ ⟨?_, ?_, ?_⟩ <;> rfl

/-- What the point functions read of the constants: `a` and `3 b` at
`3648` and `3672`, below `p`, standing for the curve's. -/
structure PF (base : Addr) (s : State) : Prop where
  a : tmv C 3 base s 3648 = Fin.ofNat C.p C.a
  b : tmv C 3 base s 3672 = Fin.ofNat C.p (3 * C.b)
  la : wordsVal s.mem base 3648 3 < C.p
  lb : wordsVal s.mem base 3672 3 < C.p

theorem PF.of_eq {base : Addr} {s s' : State} (h : PF base s)
    (ea : wordsVal s'.mem base 3648 3 = wordsVal s.mem base 3648 3)
    (eb : wordsVal s'.mem base 3672 3 = wordsVal s.mem base 3672 3) : PF base s' :=
  ⟨by simp only [tmv]; rw [ea]; exact h.a, by simp only [tmv]; rw [eb]; exact h.b, by rw [ea]; exact h.la,
    by rw [eb]; exact h.lb⟩

/-- The point functions' slots, for three words. -/
theorem encF (i : Nat) (hi : i < 11) :
    Impl.Weierstrass.PPC64LE.Point.enc 3 false i = [3432, 3456, 3480, 3504, 3528, 3552, 3576, 3600, 3624, 3648, 3672][i]'(by simpa using hi) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega_arith
theorem encT (i : Nat) (hi : i < 11) :
    Impl.Weierstrass.PPC64LE.Point.enc 3 true i = [3432, 3456, 3480, 3504, 3528, 3552, 3504, 3528, 3552, 3648, 3672][i]'(by simpa using hi) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega_arith

theorem spk : p192.SP.k = 3 := rfl

theorem ebv [NeZero p192.SP.m] (dbl : Bool) (t : State) (base : Addr) (x : Nat) :
    Point.Eb p192.SP.k p192.SP.m dbl t.mem base x = tmv C 3 base t (Impl.Weierstrass.PPC64LE.Point.enc 3 dbl x) :=
  rfl
theorem pn : p192.n = 3 := rfl
theorem spm : p192.SP.m = C.p := rfl

/-- What a point function writes: `O` and its own working space. -/
abbrev ptOut : List (Nat × Nat) := [(3432, 72), (3696, 400)]

/-- A call of a point function, `O = P + P` (`dbl`) or `O = P + Q`: `O`
represents the sum. -/
theorem ptOp_ok (hL : Law C) (dbl : Bool) {base : Addr} {s : State} (hw : WsReg s base) (hF : PF base s)
    {P Q : Point C} (hP : PtOk p192 base s (WindowP.Cfg.pP p192) P)
    (hQ : PtOk p192 base s (if dbl then WindowP.Cfg.pP p192 else WindowP.Cfg.qP p192) Q)
    (hPo : onCurve C P = true) (hQo : onCurve C Q = true) :
    WP isa (Point.ptCall p192.SP dbl) s fun s' => Rk fnClob s s' ∧ Outs base ptOut s.mem s'.mem ∧
      PtOk p192 base s' (WindowP.Cfg.oP p192) (Spec.Weierstrass.add P Q) := by
  have hM : ModOk p192.SP.k p192.SP.m := p192_ok.fp
  haveI : NeZero p192.SP.m := ⟨p192_ok.fpm ▸ NeZero.ne _⟩
  obtain ⟨rP, lPx, lPy, lPz⟩ := hP
  obtain ⟨rQ, lQx, lQy, lQz⟩ := hQ
  obtain ⟨fa, fb, la, lb⟩ := hF
  simp only [pP_eq, pn] at lPx lPy lPz
  have hlt : ∀ x ∈ Point.rIds, wordsVal s.mem base (Impl.Weierstrass.PPC64LE.Point.enc p192.SP.k dbl x) p192.SP.k < p192.SP.m := by
    intro x hx
    rw [spk, spm]
    simp only [Point.rIds, List.mem_cons, List.not_mem_nil, or_false] at hx
    cases dbl
    · simp only [Bool.false_eq_true, ↓reduceIte, qP_eq, pn] at lQx lQy lQz
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [encF _ (by decide)]
      exacts [lPx, lPy, lPz, lQx, lQy, lQz, la, lb]
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [encT _ (by decide)]
      exacts [lPx, lPy, lPz, lPx, lPy, lPz, la, lb]
  refine WP.mono (ptCall_ok (S := p192.SP) hM (by decide +kernel) (by decide) (by decide) dbl (a0 := false) hw hlt)
    fun s' ⟨K, O, L, E⟩ => ⟨K, O, ?_, L 0 (by decide), L 1 (by decide), L 2 (by decide)⟩
  simp only [Point.ptVal, Bool.false_eq_true, ↓reduceIte, ebv] at E
  simp only [pP_eq, pn] at rP
  rw [oP_eq, pn]
  cases dbl
  · simp only [Bool.false_eq_true, ↓reduceIte, qP_eq, pn] at rQ
    rw [encF 0 (by decide), encF 1 (by decide), encF 2 (by decide), encF 3 (by decide), encF 4 (by decide),
      encF 5 (by decide), encF 6 (by decide), encF 7 (by decide), encF 8 (by decide), encF 9 (by decide),
      encF 10 (by decide)] at E
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at E
    rw [fa, fb] at E
    exact Rep.add hL hPo hQo rP rQ E.symm
  · simp only [↓reduceIte, pP_eq, pn] at rQ
    rw [encT 0 (by decide), encT 1 (by decide), encT 2 (by decide), encT 3 (by decide), encT 4 (by decide),
      encT 5 (by decide), encT 6 (by decide), encT 7 (by decide), encT 8 (by decide), encT 9 (by decide),
      encT 10 (by decide)] at E
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at E
    rw [fa, fb] at E
    exact Rep.add hL hPo hQo rP rQ E.symm


/-! ## Loops over a counter in any register -/

/-- A loop over the counter `r` from `n` down to 0, each iteration keeping
`Inv` with the counter one less. -/
theorem loopR_ok {r : Reg} {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hr : ∀ j s, Inv j s → s.gpr r = BitVec.ofNat 64 j)
    (hstep : ∀ j s, 1 ≤ j → j ≤ n → Inv j s → WP isa body s fun s' => Inv (j - 1) s')
    (hQ : ∀ s, Inv 0 s → Q s) (hn : 1 ≤ n) (hn64 : n < 2 ^ 64) {s : State} (hs : Inv n s) :
    WP isa (.loop body (.nonzero .d r)) s Q := by
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ n ∧ Inv j s) (fun j s ⟨h1, h2, hi⟩ => ?_) n s
    ⟨hn, Nat.le_refl _, hs⟩
  refine WP.mono (hstep j s h1 h2 hi) fun s' hi' => ?_
  have he := eval_nonzero_ofNat (hr _ _ hi') (x := j - 1) (by omega_using [hn64, h2])
  by_cases hj : j - 1 = 0
  · exact .inl ⟨by rw [he]; simp [hj], hQ s' (by rw [hj] at hi'; exact hi')⟩
  · exact .inr ⟨by rw [he]; simp [hj], j - 1, by omega_using [h1], by omega_using [hj], by omega_using [h2], hi'⟩

/-! ## The scan -/

/-- A word of `[q]` or `[r5 + o]` to `[q]` by the mask `r10`. -/
theorem selRWord_ok {s : State} {base : Addr} (hs : Ws s base 8192) {K q o : Nat}
    (h3 : At s base .r3 0) (h5 : At s base .r5 K) (hq4 : q % 4 = 0) (ho4 : o % 4 = 0) (hq : q + 8 ≤ 8192)
    (ho : K + o + 8 ≤ 8192) :
    WP isa (.block [.load .d .r4 wb q, .load .d .r6 .r5 o, .logic .xor .r6 .r6 .r4, .logic .and .r6 .r6 .r10,
      .logic .xor .r4 .r4 .r6, .store .d .r4 wb q]) s fun u =>
      u.mem = s.mem.writeW (off base q) (word s.mem base q ^^^
        ((word s.mem base (K + o) ^^^ word s.mem base q) &&& s.gpr .r10)) ∧ Kp [.r4, .r6] s u := by
  refine wp_step (ld0_ok hs h3 (by decide) hq4 hq) ?_
  refine wp_step (ld_ok (hs.write _ _) (h5.write _) (by decide) ho4 ho) ?_
  refine wp_step exec_logic ?_
  refine wp_step exec_logic ?_
  refine wp_step exec_logic ?_
  refine wp_step (std0_ok ((((hs.write _ _).write _ _).write _ _).write _ _ |>.write _ _)
    (((((h3.write _).write _).write _).write _).write _) (by decide) hq4 hq) (WP.block_nil ?_)
  simp only [write_gpr, write_mem, reduceCtorEq, ite_false, ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [write_gpr, hr.1, hr.2, ite_false]

/-- `[q] = [r5 + o]` if the mask `r10` is all ones (`b`), else `[q]`, for
`[q]` apart from `[r5 + o]`. -/
theorem selR_ok (b : Bool) : ∀ (k : Nat) {s : State} {base : Addr} {K q o : Nat},
    Ws s base 8192 → At s base .r3 0 → At s base .r5 K → s.gpr .r10 = (if b then BitVec.allOnes 64 else 0) →
    q % 4 = 0 → o % 4 = 0 → q + 8 * k ≤ 8192 → K + o + 8 * k ≤ 8192 → (q + 8 * k ≤ K + o ∨ K + o + 8 * k ≤ q) →
    WP isa (.block (WindowP.Cfg.selR k q o)) s fun s' =>
      wordsVal s'.mem base q k = (if b then wordsVal s.mem base (K + o) k else wordsVal s.mem base q k) ∧
      Kp [.r4, .r6] s s' ∧ Outside base q (8 * k) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨by cases b <;> rfl, Kp.refl _ _, Outside.refl _ _ _ _⟩
  | k + 1, s, base, K, q, o, hs, h3, h5, hc, hq4, ho4, hq, ho, hsep => by
    have hn := hs.nowrap
    rw [WindowP.Cfg.selR, show ∀ (x₁ x₂ x₃ x₄ x₅ x₆ : Instr) (l : List Instr), [x₁, x₂, x₃, x₄, x₅, x₆] ++ l =
      [x₁, x₂, x₃, x₄, x₅, x₆] ++ l from fun _ _ _ _ _ _ _ => rfl]
    refine WP.block_append (WP.mono (selRWord_ok hs h3 h5 hq4 ho4 (by omega_arith) (by omega_arith))
      fun s₁ ⟨m₁, K₁⟩ => ?_)
    have hmk : s.gpr .r10 = 0 ∨ s.gpr .r10 = BitVec.allOnes 64 := by
      cases b
      · exact .inl hc
      · exact .inr hc
    rw [Proof.Mont.PPC64LE.sel_mask _ _ hmk] at m₁
    have O₁ : Outside base q 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    refine WP.mono (selR_ok b k (K₁.ws hs) (K₁.at h3) (K₁.at h5) (by rw [K₁.g]; exact hc) (q := q + 8)
      (o := o + 8) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith))
      fun s₂ ⟨e₂, K₂, O₂⟩ => ⟨?_, K₁.trans K₂,
        (O₁.mono (Nat.le_refl _) (by omega_arith)).trans (O₂.mono (by omega_arith) (by omega_arith))⟩
    have eq : wordsVal s₁.mem base (q + 8) k = wordsVal s.mem base (q + 8) k :=
      O₁.wordsVal (by omega_arith) (by omega_arith)
    have eo : wordsVal s₁.mem base (K + (o + 8)) k = wordsVal s.mem base (K + (o + 8)) k :=
      O₁.wordsVal (by omega_arith) (by omega_arith)
    rw [wordsVal, O₂.word (by omega_arith) (by omega_arith), e₂, eq, eo, m₁, word_writeW_self, hc]
    cases b
    · simp [wordsVal]
    · simp only [↓reduceIte, wordsVal]
      rw [show K + o + 8 = K + (o + 8) by omega_arith]
      simp only [show BitVec.allOnes 64 ≠ 0 from by decide, ↓reduceIte]


theorem eqm_eq : ∀ a < 16, ∀ e < 16, (0 : BitVec 64) - (((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 e) -
    BitVec.ofNat 64 1) >>> 63) = if a = e then BitVec.allOnes 64 else 0 := by decide +kernel

/-- The scan's head, for `r8 = m + 1` and `r9 = a`: `r8 = m`, the mask of
`a = m` in `r10`, and `r5` at entry `m`. -/
theorem scanHead_ok {s : State} {base : Addr} (hw : WsReg s base) {a m : Nat} (ha : a < 16) (hm : m < 16)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 (m + 1)) (h9 : s.gpr .r9 = BitVec.ofNat 64 a) :
    WP isa (.block (WindowP.Cfg.scanHead p192)) s fun s' =>
      s'.gpr .r8 = BitVec.ofNat 64 m ∧ s'.gpr .r10 = (if decide (a = m) then BitVec.allOnes 64 else 0) ∧
      At s' base .r5 (4672 + 72 * m) ∧ Kp [.r5, .r6, .r8, .r10] s s' ∧ s'.mem = s.mem := by
  rw [WindowP.Cfg.scanHead, show Window.Cfg.eb p192 = 72 from rfl, show Window.Cfg.tblAt p192 = 4672 from rfl]
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step exec_logic ?_
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step (exec_lsr_d (by decide)) ?_
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_sub ?_
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_mul ?_
  refine wp_step (exec_addi (by decide) (by decide)) ?_
  refine wp_step exec_add (WP.block_nil ⟨?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩)
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true, h8]
    exact ofNat_pred64 (by omega_arith)
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true, h8, h9, decide_eq_true_eq]
    rw [ofNat_pred64 (by omega_arith)]
    exact eqm_eq a ha m hm
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true, h8, hw.r3]
    rw [ofNat_pred64 (by omega_arith), ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Nat.add_sub_cancel]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]


/-- One entry of the scan, for `r8 = m + 1` and `r9 = a`: `Q = entry m` if
`a = m`, else `Q`. -/
theorem scanBody_ok {s : State} {base : Addr} (hw : WsReg s base) {a m : Nat} (ha : a < 16) (hm : m < 16)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 (m + 1)) (h9 : s.gpr .r9 = BitVec.ofNat 64 a) :
    WP isa (.block (WindowP.Cfg.scanBody p192)) s fun s' =>
      s'.gpr .r8 = BitVec.ofNat 64 m ∧
      (∀ i < 3, wordsVal s'.mem base (3576 + 24 * i) 3 =
        if a = m then wordsVal s.mem base (4672 + 72 * m + 24 * i) 3 else wordsVal s.mem base (3576 + 24 * i) 3) ∧
      Kp [.r4, .r5, .r6, .r8, .r10] s s' ∧ Unch base [(3576, 72)] s.mem s'.mem := by
  have hn := hw.nowrap
  rw [WindowP.Cfg.scanBody]
  refine WP.block_append (WP.mono (scanHead_ok hw ha hm h8 h9) fun s₁ ⟨c₈, c₁₀, a₅, k₁, m₁⟩ => ?_)
  obtain hs₁ := (hw.of_kp k₁).ws
  obtain h3₁ := (hw.of_kp k₁).at3
  have hb : s₁.gpr .r10 = (if decide (a = m) then BitVec.allOnes 64 else 0) := c₁₀
  rw [show (WindowP.Cfg.qP p192).x = 3576 from rfl, show (WindowP.Cfg.qP p192).y = 3600 from rfl,
    show (WindowP.Cfg.qP p192).z = 3624 from rfl, show p192.n = 3 from rfl]
  refine WP.block_append (WP.mono (selR_ok (decide (a = m)) 3 hs₁ h3₁ a₅ hb (q := 3576) (o := 0) (by decide)
    (by decide) (by decide) (by omega_arith) (by omega_arith)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_)
  refine WP.block_append (WP.mono (selR_ok (decide (a = m)) 3 (k₂.ws hs₁) (k₂.at h3₁) (k₂.at a₅)
    (by rw [k₂.g]; exact hb) (q := 3600) (o := 24) (by decide) (by decide) (by decide) (by omega_arith)
    (by omega_arith)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_)
  refine WP.mono (selR_ok (decide (a = m)) 3 (k₃.ws (k₂.ws hs₁)) (k₃.at (k₂.at h3₁)) (k₃.at (k₂.at a₅))
    (by rw [k₃.g, k₂.g]; exact hb) (q := 3624) (o := 48) (by decide) (by decide) (by decide) (by omega_arith)
    (by omega_arith)) fun s₄ ⟨e₄, k₄, O₄⟩ => ⟨?_, fun i hi => ?_, ?_, ?_⟩
  · rw [k₄.g, k₃.g, k₂.g]; exact c₈
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega_arith
    rw [← m₁]
    rcases this with rfl | rfl | rfl
    · rw [O₄.wordsVal (by omega_arith) (by omega_arith), O₃.wordsVal (by omega_arith) (by omega_arith), e₂]
      by_cases h : a = m <;> simp [h]
    · rw [O₄.wordsVal (by omega_arith) (by omega_arith), e₃, O₂.wordsVal (by omega_arith) (by omega_arith),
        O₂.wordsVal (by omega_arith) (by omega_arith)]
      by_cases h : a = m <;> simp [h]
    · rw [e₄, O₃.wordsVal (by omega_arith) (by omega_arith), O₃.wordsVal (by omega_arith) (by omega_arith),
        O₂.wordsVal (by omega_arith) (by omega_arith), O₂.wordsVal (by omega_arith) (by omega_arith)]
      by_cases h : a = m <;> simp [h]
  · exact ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans ((k₃.mono (by decide)).trans (k₄.mono (by decide)))
  · rw [← m₁]
    exact ((O₂.unch.trans O₃.unch).trans O₄.unch).cover (by decide)

/-- The scan: `Q` = entry `a`, for `r9 = a`. -/
theorem scan_ok {s : State} {base : Addr} (hw : WsReg s base) {a : Nat} (ha : a < 16)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 a) :
    WP isa (WindowP.Cfg.scan p192) s fun s' =>
      (∀ i < 3, wordsVal s'.mem base (3576 + 24 * i) 3 = wordsVal s.mem base (4672 + 72 * a + 24 * i) 3) ∧
      Kp [.r4, .r5, .r6, .r8, .r10] s s' ∧ Unch base [(3576, 72)] s.mem s'.mem := by
  have hn := hw.nowrap
  rw [WindowP.Cfg.scan]
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hs₁ : s.write .r8 (BitVec.ofNat 64 16) = s₁
  obtain k₁ : Kp [.r8] s s₁ := hs₁ ▸ Kp.write _ _ (by decide)
  obtain m₁ : s₁.mem = s.mem := by rw [← hs₁]; rfl
  refine loopR_ok (r := .r8) (n := 16)
    (Inv := fun j t => WsReg t base ∧ t.gpr .r8 = BitVec.ofNat 64 j ∧ t.gpr .r9 = BitVec.ofNat 64 a ∧
      Kp [.r4, .r5, .r6, .r8, .r10] s t ∧ Unch base [(3576, 72)] s.mem t.mem ∧
      (j ≤ a → ∀ i < 3, wordsVal t.mem base (3576 + 24 * i) 3 = wordsVal s.mem base (4672 + 72 * a + 24 * i) 3))
    (fun _ _ h => h.2.1) (fun j t h1 h2 ⟨w, c8, c9, K, U, V⟩ => ?_) (fun t ⟨_, _, _, K, U, V⟩ => ⟨V (Nat.zero_le _), K, U⟩)
    (by decide) (by decide) ⟨hw.of_kp k₁, by rw [← hs₁, write_gpr]; simp, by rw [k₁.g]; exact h9, k₁.mono (by decide),
      by rw [m₁]; exact Unch.refl _ _ _, fun h => absurd h (by omega_arith)⟩
  refine WP.mono (scanBody_ok w ha (m := j - 1) (by omega_arith) (by rw [c8]; congr 1; omega_arith) c9)
    fun t' ⟨c8', v', K', U'⟩ => ⟨w.of_kp K', c8', by rw [K'.g]; exact c9, K.trans K', (U.trans U').cover (by decide),
      fun hj i hi => ?_⟩
  rw [v' i hi]
  by_cases h : a = j - 1
  · subst h
    simp only [↓reduceIte]
    rw [U.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith)]
  · simp only [h, ↓reduceIte]
    exact V (by omega_arith) i hi


/-! ## `R = 16 R` -/

/-- `n` doublings. -/
def dn : Nat → Point C → Point C
  | 0, X => X
  | n + 1, X => Window.d2 (dn n X)

theorem dn_on (hL : Law C) {X : Point C} (hX : onCurve C X = true) : ∀ n, onCurve C (dn n X) = true
  | 0 => hX
  | n + 1 => hL.onCurve_add (dn_on hL hX n) (dn_on hL hX n)

/-- The registers a doubling, a copy and the counter write. -/
abbrev qClob : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r30]

/-- `P = O`. -/
theorem cpPO_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block (WindowP.Cfg.cp p192 (WindowP.Cfg.pP p192) (WindowP.Cfg.oP p192))) s fun s' =>
      wordsVal s'.mem base 3504 3 = wordsVal s.mem base 3432 3 ∧
      wordsVal s'.mem base 3528 3 = wordsVal s.mem base 3456 3 ∧
      wordsVal s'.mem base 3552 3 = wordsVal s.mem base 3480 3 ∧ Kp [.r4] s s' ∧
      Unch base [(3504, 72)] s.mem s'.mem := by
  refine WP.mono (WAll.copyPt_ok (c := p192) hw (o := WindowP.Cfg.pP p192) (p := WindowP.Cfg.oP p192)
    (by decide) (by decide) (by decide) (by decide)) fun s' ⟨x, y, z, k, U⟩ => ⟨x, y, z, k, U.cover (by decide)⟩

/-- `R = 16 R` in `P` and `O`: four doublings, `P = O` after each. -/
theorem quad_ok (hL : Law C) {base : Addr} {s : State} (hw : WsReg s base) (hF : PF base s) {X : Point C}
    (hX : onCurve C X = true) (hP : PtOk p192 base s (WindowP.Cfg.pP p192) X)
    (hO : PtOk p192 base s (WindowP.Cfg.oP p192) X) :
    WP isa (WindowP.Cfg.quad p192) s fun s' => WsReg s' base ∧ Rk qClob s s' ∧
      Unch base [(3432, 144), (3696, 400)] s.mem s'.mem ∧ PF base s' ∧
      PtOk p192 base s' (WindowP.Cfg.pP p192) (Window.d16 X) ∧ PtOk p192 base s' (WindowP.Cfg.oP p192) (Window.d16 X) := by
  have hn := hw.nowrap
  rw [WindowP.Cfg.quad]
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hs₁ : s.write .r30 (BitVec.ofNat 64 4) = s₁
  obtain k₁ : Kp [.r30] s s₁ := hs₁ ▸ Kp.write _ _ (by decide)
  obtain m₁ : s₁.mem = s.mem := by rw [← hs₁]; rfl
  refine loopR_ok (r := .r30) (n := 4)
    (Inv := fun j t => WsReg t base ∧ t.gpr .r30 = BitVec.ofNat 64 j ∧ Rk qClob s t ∧
      Unch base [(3432, 144), (3696, 400)] s.mem t.mem ∧ PF base t ∧
      PtOk p192 base t (WindowP.Cfg.pP p192) (dn (4 - j) X) ∧ PtOk p192 base t (WindowP.Cfg.oP p192) (dn (4 - j) X))
    (fun _ _ h => h.2.1) (fun j t h1 h2 ⟨w, c30, K, U, F, pP, pO⟩ => ?_)
    (fun t ⟨w, _, K, U, F, pP, pO⟩ => ⟨w, K, U, F, pP, pO⟩) (by decide) (by decide)
    ⟨hw.of_kp k₁, by rw [← hs₁, write_gpr]; simp, k₁.rk (rs' := qClob), by rw [m₁]; exact Unch.refl _ _ _,
      hF.of_eq (by rw [m₁]) (by rw [m₁]), hP.of_eq (by rw [m₁]) (by rw [m₁]) (by rw [m₁]),
      hO.of_eq (by rw [m₁]) (by rw [m₁]) (by rw [m₁])⟩
  obtain hY := dn_on hL hX (4 - j)
  refine WP.seq (wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_))
  generalize ht₁ : t.write .r30 (t.gpr .r30 - BitVec.ofNat 64 1) = t₁
  obtain kt₁ : Kp [.r30] t t₁ := ht₁ ▸ Kp.write _ _ (by decide)
  obtain mt₁ : t₁.mem = t.mem := by rw [← ht₁]; rfl
  obtain w₁ := w.of_kp kt₁
  refine WP.seq (WP.mono (ptOp_ok hL true w₁ (F.of_eq (by rw [mt₁]) (by rw [mt₁]))
    (pP.of_eq (by rw [mt₁]) (by rw [mt₁]) (by rw [mt₁])) (pP.of_eq (by rw [mt₁]) (by rw [mt₁]) (by rw [mt₁])) hY hY)
    fun t₂ ⟨K₂, O₂, pO₂⟩ => ?_)
  obtain w₂ := w₁.of_rk K₂
  refine WP.mono (cpPO_ok w₂) fun t₃ ⟨x₃, y₃, z₃, k₃, U₃⟩ => ⟨w₂.of_kp k₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₃.g, K₂.g, ← ht₁, write_gpr]; simp [c30, ofNat_pred64 h1]
  · exact ((K.trans (kt₁.rk (rs' := qClob))).trans (K₂.mono (by decide))).trans (k₃.rk (rs' := qClob))
  · have O₂' : Unch base ptOut t.mem t₂.mem := fun x hx => by rw [O₂ x hx, mt₁]
    exact ((U.trans O₂').trans U₃).cover (by decide)
  · refine (F.of_eq (by rw [mt₁]) (by rw [mt₁])).of_eq ?_ ?_
    · rw [U₃.wordsVal (by decide) (by omega_arith), (show Unch base ptOut t₁.mem t₂.mem from fun x hx => O₂ x hx).wordsVal (by decide) (by omega_arith)]
    · rw [U₃.wordsVal (by decide) (by omega_arith), (show Unch base ptOut t₁.mem t₂.mem from fun x hx => O₂ x hx).wordsVal (by decide) (by omega_arith)]
  · rw [show 4 - (j - 1) = (4 - j) + 1 by omega_arith]
    exact pO₂.move x₃ y₃ z₃
  · rw [show 4 - (j - 1) = (4 - j) + 1 by omega_arith]
    exact pO₂.of_eq (by rw [show (WindowP.Cfg.oP p192).x = 3432 from rfl, pn]; exact U₃.wordsVal (by decide) (by omega_arith))
      (by rw [show (WindowP.Cfg.oP p192).y = 3456 from rfl, pn]; exact U₃.wordsVal (by decide) (by omega_arith))
      (by rw [show (WindowP.Cfg.oP p192).z = 3480 from rfl, pn]; exact U₃.wordsVal (by decide) (by omega_arith))


/-! ## The table -/

/-- What the table writes: `O`, `P`, the point functions' own working space
and the table. -/
abbrev bW : List (Nat × Nat) := [(3432, 144), (3696, 400), (4672, 1152)]

/-- What the table reads and keeps: the point functions' constants and `Q`. -/
structure BFix (base : Addr) (s : State) (P : Point C) : Prop where
  ws : WsReg s base
  pf : PF base s
  q : PtOk p192 base s (WindowP.Cfg.qP p192) P
  on : onCurve C P = true

theorem BFix.of_eq {base : Addr} {s s' : State} {P : Point C} (h : BFix base s P) (hw : WsReg s' base)
    (e : ∀ d, 3576 ≤ d → d + 24 ≤ 3696 → wordsVal s'.mem base d 3 = wordsVal s.mem base d 3) : BFix base s' P :=
  ⟨hw, h.pf.of_eq (e _ (by decide) (by decide)) (e _ (by decide) (by decide)),
    h.q.of_eq (e _ (by decide) (by decide)) (e _ (by decide) (by decide)) (e _ (by decide) (by decide)), h.on⟩

/-- One addition of the table, for `r31 = 14 - m`: entry `m + 2` and `P`
hold `[m + 2]P`. -/
theorem buildStep_ok (hL : Law C) {base : Addr} {P : Point C} {m : Nat} (hm : m < 14) {s : State}
    (h31 : s.gpr .r31 = BitVec.ofNat 64 (14 - m)) (hB : BFix base s P)
    (hT : TabTo p192 base s P (m + 1)) (hP : PtOk p192 base s (WindowP.Cfg.pP p192) (mul (m + 1) P)) :
    WP isa (WindowP.Cfg.buildBody p192) s fun s' =>
      s'.gpr .r31 = BitVec.ofNat 64 (14 - m - 1) ∧ Rk powClob s s' ∧ Unch base bW s.mem s'.mem ∧
        BFix base s' P ∧ TabTo p192 base s' P (m + 2) ∧ PtOk p192 base s' (WindowP.Cfg.pP p192) (mul (m + 2) P) := by
  have hn := hB.ws.nowrap
  rw [WindowP.Cfg.buildBody]
  refine WP.seq (wp_decCounter (by omega_arith) h31 (WP.block_nil ?_))
  generalize hs₁ : s.write .r31 (BitVec.ofNat 64 (14 - m - 1)) = s₁
  obtain k₁ : Kp [.r31] s s₁ := hs₁ ▸ Kp.write _ _ (by decide)
  obtain c₁ : s₁.gpr .r31 = BitVec.ofNat 64 (14 - m - 1) := by rw [← hs₁, write_gpr]; simp
  obtain m₁ : s₁.mem = s.mem := by rw [← hs₁]; rfl
  obtain hw₁ := hB.ws.of_kp k₁
  obtain B₁ : BFix base s₁ P := hB.of_eq hw₁ fun d _ _ => by rw [m₁]
  obtain T₁ : TabTo p192 base s₁ P (m + 1) := hT.of_eq (E := 16) (fun d _ _ => by rw [m₁]) (by omega_arith)
  obtain P₁ : PtOk p192 base s₁ (WindowP.Cfg.pP p192) (mul (m + 1) P) := hP.of_eq (by rw [m₁]) (by rw [m₁]) (by rw [m₁])
  -- `O = P + Q`.
  refine WP.seq (WP.mono (ptOp_ok hL false hw₁ B₁.pf P₁ B₁.q (hL.onCurve_mul B₁.on _) B₁.on)
    fun s₂ ⟨k₂, O₂, p₂⟩ => ?_)
  rw [Window.mul_succ' hL B₁.on] at p₂
  obtain hw₂ := hw₁.of_rk k₂
  obtain U₂ : Unch base ptOut s₁.mem s₂.mem := fun x hx => O₂ x hx
  -- Entry `m + 2` (through `r5`), then `P = O`.
  rw [List.append_assoc, WindowP.Cfg.stO]
  refine WP.block_append (WP.mono (WAll.entPtr_ok (c := p192) hw₂ (E := 16) (e := m + 2) (by omega_arith) (by decide)
    (by rw [k₂.g, c₁]; congr 1; omega_arith)) fun s₃ ⟨a₅, k₃, m₃⟩ => ?_)
  obtain hw₃ := hw₂.of_kp k₃
  refine WP.block_append (WP.mono (WAll.copyPtTo_ok (c := p192) hw₃ a₅ (p := WindowP.Cfg.oP p192)
    (by show 4096 + 64 * 3 * 3 + 24 * 3 * (m + 2) + 24 * 3 ≤ 8192; omega_arith) (by decide)
    (by show ∀ a ∈ [3432, 3456, 3480], a + 8 * 3 ≤ 4096 + 64 * 3 * 3 + 24 * 3 * (m + 2) ∨ _
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega_arith))
    fun s₄ ⟨x₄, y₄, z₄, k₄, U₄⟩ => ?_)
  obtain hw₄ := hw₃.of_kp k₄
  refine WP.mono (cpPO_ok hw₄) fun s₅ ⟨x₅, y₅, z₅, k₅, U₅⟩ => ?_
  rw [m₃] at x₄ y₄ z₄ U₄
  simp only [pn, show (WindowP.Cfg.oP p192).x = 3432 from rfl, show (WindowP.Cfg.oP p192).y = 3456 from rfl,
    show (WindowP.Cfg.oP p192).z = 3480 from rfl] at x₄ y₄ z₄ U₄
  obtain hw₅ := hw₄.of_kp k₅
  -- What changed: `O`, the own working space, entry `m + 2` and `P`.
  have ent3 : ∀ d, 3576 ≤ d → d + 24 ≤ 3696 → wordsVal s₅.mem base d 3 = wordsVal s₁.mem base d 3 := fun d h h' => by
    rw [U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith),
      U₄.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
      U₂.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
  refine ⟨by rw [k₅.g, k₄.g, k₃.g, k₂.g]; exact c₁, ?_, ?_, B₁.of_eq hw₅ ent3, fun e he => ?_, ?_⟩
  · exact ((((k₁.rk (rs' := powClob)).trans (k₂.mono (by decide))).trans (k₃.rk (rs' := powClob))).trans
      (k₄.rk (rs' := powClob))).trans (k₅.rk (rs' := powClob))
  · have U₁ : Unch base [] s.mem s₁.mem := fun x _ => by rw [m₁]
    refine ((((U₁.trans U₂).trans U₄).trans U₅)).cover ?_
    intro w hw
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl
    all_goals first
      | exact ⟨(3432, 144), by decide, by omega_arith, by omega_arith⟩
      | exact ⟨(3696, 400), by decide, by omega_arith, by omega_arith⟩
      | exact ⟨(4672, 1152), by decide, by first | omega_arith | simp | (simp; omega_arith),
          by first | omega_arith | simp | (simp; omega_arith)⟩
  · by_cases hme : e = m + 2
    · subst hme
      refine p₂.move ?_ ?_ ?_
      · rw [show (Window.Cfg.entry p192 (m + 2)).x = 4096 + 64 * 3 * 3 + 24 * 3 * (m + 2) from rfl, pn,
          U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith), x₄]; rfl
      · rw [show (Window.Cfg.entry p192 (m + 2)).y = 4096 + 64 * 3 * 3 + 24 * 3 * (m + 2) + 8 * 3 from rfl, pn,
          U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith), y₄]; rfl
      · rw [show (Window.Cfg.entry p192 (m + 2)).z = 4096 + 64 * 3 * 3 + 24 * 3 * (m + 2) + 16 * 3 from rfl, pn,
          U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith), z₄]; rfl
    · obtain pe := T₁ e (by omega_arith)
      have ee : ∀ i < 3, wordsVal s₅.mem base (4672 + 72 * e + 24 * i) 3 = wordsVal s₁.mem base (4672 + 72 * e + 24 * i) 3 :=
        fun i hi => by
          rw [U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith),
            U₄.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
            U₂.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
      exact pe.of_eq (by rw [show (Window.Cfg.entry p192 e).x = 4672 + 72 * e + 24 * 0 by simp [ent_eq], pn]; exact ee 0 (by decide))
        (by rw [show (Window.Cfg.entry p192 e).y = 4672 + 72 * e + 24 * 1 by simp [ent_eq], pn]; exact ee 1 (by decide))
        (by rw [show (Window.Cfg.entry p192 e).z = 4672 + 72 * e + 24 * 2 by simp [ent_eq], pn]; exact ee 2 (by decide))
  · have u4 : ∀ d, 3432 ≤ d → d + 24 ≤ 3504 → wordsVal s₄.mem base d 3 = wordsVal s₂.mem base d 3 := fun d h h' =>
      U₄.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
    refine p₂.move ?_ ?_ ?_ <;>
      simp only [show (WindowP.Cfg.pP p192).x = 3504 from rfl, show (WindowP.Cfg.pP p192).y = 3528 from rfl,
        show (WindowP.Cfg.pP p192).z = 3552 from rfl, show (WindowP.Cfg.oP p192).x = 3432 from rfl,
        show (WindowP.Cfg.oP p192).y = 3456 from rfl, show (WindowP.Cfg.oP p192).z = 3480 from rfl, pn]
    exacts [x₅.trans (u4 _ (by decide) (by decide)), y₅.trans (u4 _ (by decide) (by decide)),
      z₅.trans (u4 _ (by decide) (by decide))]


/-- The table: `[e]P` in entry `e`, for `e < 16`, and `P` too. -/
theorem build_ok (hL : Law C) {base : Addr} {P : Point C} {s : State} (hB : BFix base s P)
    (hz : wordsVal s.mem base 136 3 = 0) (ho : wordsVal s.mem base 184 3 = 2 ^ (64 * 3) % C.p) :
    WP isa (WindowP.Cfg.build p192) s fun s' => Rk powClob s s' ∧ Unch base bW s.mem s'.mem ∧
      BFix base s' P ∧ TabTo p192 base s' P 15 := by
  have hn := hB.ws.nowrap
  have hw := hB.ws
  obtain hp0 : 0 < C.p := WAll.p0 p192
  rw [WindowP.Cfg.build, List.append_assoc, List.append_assoc]
  -- Entry 0, `O = (0 : 1 : 0)`.
  refine WP.seq (WP.block_append (WP.mono (WAll.copyPt_ok (c := p192) hw (o := Window.Cfg.entry p192 0)
    (p := p192.pt ZERO ONEP ZERO) (by decide) (by decide) (by decide) (by decide)) fun s₁ ⟨x₁, y₁, z₁, k₁, U₁⟩ => ?_))
  obtain hw₁ := hw.of_kp k₁
  -- Entry 1 and `P`, from `Q`.
  refine WP.block_append (WP.mono (WAll.copyPt_ok (c := p192) hw₁ (o := Window.Cfg.entry p192 1)
    (p := WindowP.Cfg.qP p192) (by decide) (by decide) (by decide) (by decide)) fun s₂ ⟨x₂, y₂, z₂, k₂, U₂⟩ => ?_)
  obtain hw₂ := hw₁.of_kp k₂
  refine WP.block_append (WP.mono (WAll.copyPt_ok (c := p192) hw₂ (o := WindowP.Cfg.pP p192)
    (p := WindowP.Cfg.qP p192) (by decide) (by decide) (by decide) (by decide)) fun s₃ ⟨x₃, y₃, z₃, k₃, U₃⟩ => ?_)
  obtain hw₃ := hw₂.of_kp k₃
  refine wp_step (exec_li (by decide)) (WP.block_nil ?_)
  generalize hs₄ : s₃.write .r31 (BitVec.ofNat 64 14) = s₄
  obtain k₄ : Kp [.r31] s₃ s₄ := hs₄ ▸ Kp.write _ _ (by decide)
  obtain m₄ : s₄.mem = s₃.mem := by rw [← hs₄]; rfl
  obtain hw₄ := hw₃.of_kp k₄
  simp only [WAll.ent_eq, pn, show (WindowP.Cfg.qP p192).x = 3576 from rfl, show (WindowP.Cfg.qP p192).y = 3600 from rfl,
    show (WindowP.Cfg.qP p192).z = 3624 from rfl, show (WindowP.Cfg.pP p192).x = 3504 from rfl,
    show (WindowP.Cfg.pP p192).y = 3528 from rfl, show (WindowP.Cfg.pP p192).z = 3552 from rfl,
    show (p192.pt ZERO ONEP ZERO).x = 136 from rfl, show (p192.pt ZERO ONEP ZERO).y = 184 from rfl,
    show (p192.pt ZERO ONEP ZERO).z = 136 from rfl] at x₁ y₁ z₁ U₁ x₂ y₂ z₂ U₂ x₃ y₃ z₃ U₃
  obtain U₀ : Unch base [(4672, 144), (3504, 72)] s.mem s₄.mem := by
    rw [m₄]; exact ((U₁.trans U₂).trans U₃).cover (by decide)
  have qk : ∀ d, 3576 ≤ d → d + 24 ≤ 3696 → wordsVal s₄.mem base d 3 = wordsVal s.mem base d 3 := fun d h h' =>
    U₀.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
  obtain B₄ : BFix base s₄ P := hB.of_eq hw₄ qk
  obtain q₀ := hB.q
  obtain T₄ : TabTo p192 base s₄ P 1 := by
    intro e he
    rcases (show e = 0 ∨ e = 1 by omega_arith) with rfl | rfl
    · simp only [WAll.ent_eq, pn]
      rw [Window.mul_zero']
      have ex : wordsVal s₄.mem base 4672 3 = 0 := by
        rw [m₄, U₃.wordsVal (by decide) (by omega_arith), U₂.wordsVal (by decide) (by omega_arith), x₁, hz]
      have ey : wordsVal s₄.mem base (4672 + 24) 3 = 2 ^ (64 * 3) % C.p := by
        rw [m₄, U₃.wordsVal (by decide) (by omega_arith), U₂.wordsVal (by decide) (by omega_arith), y₁, ho]
      have ez : wordsVal s₄.mem base (4672 + 48) 3 = 0 := by
        rw [m₄, U₃.wordsVal (by decide) (by omega_arith), U₂.wordsVal (by decide) (by omega_arith), z₁, hz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Rep C (toM C.p (2 ^ (64 * 3)) (wordsVal s₄.mem base (4096 + 64 * 3 * 3 + 24 * 3 * 0) 3))
          (toM C.p (2 ^ (64 * 3)) (wordsVal s₄.mem base (4096 + 64 * 3 * 3 + 24 * 3 * 0 + 8 * 3) 3))
          (toM C.p (2 ^ (64 * 3)) (wordsVal s₄.mem base (4096 + 64 * 3 * 3 + 24 * 3 * 0 + 16 * 3) 3)) _
        rw [show 4096 + 64 * 3 * 3 + 24 * 3 * 0 = 4672 from rfl, show 4672 + 8 * 3 = 4672 + 24 from rfl,
          show 4672 + 16 * 3 = 4672 + 48 from rfl, ex, ey, ez, toM_zero, toM_one (unitMod_pow_two p192_ok.p_odd (64 * 3))]
        exact rep_infinity' hL
      · show wordsVal s₄.mem base 4672 3 < _; rw [ex]; exact hp0
      · show wordsVal s₄.mem base (4672 + 24) 3 < _; rw [ey]; exact Nat.mod_lt _ hp0
      · show wordsVal s₄.mem base (4672 + 48) 3 < _; rw [ez]; exact hp0
    · rw [Window.mul_one']
      refine q₀.move ?_ ?_ ?_ <;> simp only [WAll.ent_eq, pn, show (WindowP.Cfg.qP p192).x = 3576 from rfl,
        show (WindowP.Cfg.qP p192).y = 3600 from rfl, show (WindowP.Cfg.qP p192).z = 3624 from rfl]
      · rw [show 4096 + 64 * 3 * 3 + 24 * 3 * 1 = 4744 from rfl, m₄, U₃.wordsVal (by decide) (by omega_arith),
          show 4744 = 4672 + 72 * 1 from rfl, x₂, U₁.wordsVal (by decide) (by omega_arith)]
      · rw [show 4096 + 64 * 3 * 3 + 24 * 3 * 1 + 8 * 3 = 4768 from rfl, m₄, U₃.wordsVal (by decide) (by omega_arith),
          show 4768 = 4672 + 72 * 1 + 24 from rfl, y₂, U₁.wordsVal (by decide) (by omega_arith)]
      · rw [show 4096 + 64 * 3 * 3 + 24 * 3 * 1 + 16 * 3 = 4792 from rfl, m₄, U₃.wordsVal (by decide) (by omega_arith),
          show 4792 = 4672 + 72 * 1 + 48 from rfl, z₂, U₁.wordsVal (by decide) (by omega_arith)]
  obtain P₄ : PtOk p192 base s₄ (WindowP.Cfg.pP p192) (mul 1 P) := by
    rw [Window.mul_one']
    refine q₀.move ?_ ?_ ?_ <;>
      simp only [show (WindowP.Cfg.pP p192).x = 3504 from rfl, show (WindowP.Cfg.pP p192).y = 3528 from rfl,
        show (WindowP.Cfg.pP p192).z = 3552 from rfl, pn, show (WindowP.Cfg.qP p192).x = 3576 from rfl,
        show (WindowP.Cfg.qP p192).y = 3600 from rfl, show (WindowP.Cfg.qP p192).z = 3624 from rfl]
    · rw [m₄, x₃, U₂.wordsVal (by decide) (by omega_arith), U₁.wordsVal (by decide) (by omega_arith)]
    · rw [m₄, y₃, U₂.wordsVal (by decide) (by omega_arith), U₁.wordsVal (by decide) (by omega_arith)]
    · rw [m₄, z₃, U₂.wordsVal (by decide) (by omega_arith), U₁.wordsVal (by decide) (by omega_arith)]
  refine countLoop_ok (n := 14)
    (Inv := fun j t => j ≤ 14 ∧ t.gpr .r31 = BitVec.ofNat 64 j ∧ Rk powClob s t ∧ Unch base bW s.mem t.mem ∧
      BFix base t P ∧ TabTo p192 base t P (15 - j) ∧ PtOk p192 base t (WindowP.Cfg.pP p192) (mul (15 - j) P))
    (fun _ _ h => h.2.1) (fun j t h1 h2 ⟨_, c, K, U, B, T, Pp⟩ => ?_) (fun t ⟨_, _, K, U, B, T, _⟩ => ⟨K, U, B, T⟩)
    (by decide) (by decide)
    ⟨Nat.le_refl _, by rw [← hs₄, write_gpr]; simp,
      (((k₁.rk (rs' := powClob)).trans (k₂.rk (rs' := powClob))).trans (k₃.rk (rs' := powClob))).trans (k₄.rk (rs' := powClob)),
      U₀.cover (by decide), B₄, T₄, P₄⟩
  obtain hm := buildStep_ok hL (m := 14 - j) (by omega_arith) (by rw [c]; congr 1; omega_arith) B
    (by rw [show 14 - j + 1 = 15 - j by omega_arith]; exact T) (by rw [show 14 - j + 1 = 15 - j by omega_arith]; exact Pp)
  refine WP.mono hm fun t' ⟨c', K', U', B', T', P'⟩ => ⟨by omega_arith, by rw [c']; congr 1; omega_arith, K.trans K',
    (U.trans U').cover (by decide), B', by rw [show 15 - (j - 1) = 14 - j + 2 by omega_arith]; exact T',
    by rw [show 15 - (j - 1) = 14 - j + 2 by omega_arith]; exact P'⟩


/-! ## The windows -/

/-- The registers the windows write. -/
abbrev wClob : List Reg := .r30 :: powClob

/-- What the windows write: `O`, `P`, `Q` and the point functions' own
working space. -/
abbrev sW : List (Nat × Nat) := [(3432, 216), (3696, 400)]

/-- What the windows read and keep, from `s₀`. -/
structure WFix (base : Addr) (s₀ : State) (P : Point C) (k : Nat) : Prop where
  tab : TabTo p192 base s₀ P 15
  bits : WAll.Bits p192 base s₀ k
  on : onCurve C P = true

/-- The loop's invariant at `r31 = j`: `O` represents `[k >>> 4 j]P`. -/
structure WInv (base : Addr) (s₀ s : State) (P : Point C) (k j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .r31 = BitVec.ofNat 64 j
  keep : Rk wClob s₀ s
  unch : Unch base sW s₀.mem s.mem
  pf : PF base s
  o : PtOk p192 base s (WindowP.Cfg.oP p192) (Window.wpt P k j)

/-- A window. -/
theorem step_ok (hL : Law C) {base : Addr} {s₀ : State} {P : Point C} {k : Nat} (hP : WFix base s₀ P k)
    {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 48) {s : State} (hI : WInv base s₀ s P k j) :
    WP isa (WindowP.Cfg.step p192) s fun s' => WInv base s₀ s' P k (j - 1) := by
  have hn := hI.ws.nowrap
  obtain uS : ∀ d, (d + 24 ≤ 3432 ∨ (3648 ≤ d ∧ d + 24 ≤ 3696) ∨ 4096 ≤ d) → d + 24 ≤ 8192 →
      wordsVal s.mem base d 3 = wordsVal s₀.mem base d 3 := fun d h h' =>
    hI.unch.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
  rw [WindowP.Cfg.step]
  -- `r31 -= 1`, `P = O`.
  refine WP.seq (wp_decCounter hj1 hI.ctr ?_)
  generalize hs₁ : s.write .r31 (BitVec.ofNat 64 (j - 1)) = s₁
  obtain k₁ : Kp [.r31] s s₁ := hs₁ ▸ Kp.write _ _ (by decide)
  obtain c₁ : s₁.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hs₁, write_gpr]; simp
  obtain m₁ : s₁.mem = s.mem := by rw [← hs₁]; rfl
  obtain hw₁ := hI.ws.of_kp k₁
  refine WP.mono (cpPO_ok hw₁) fun s₂ ⟨x₂, y₂, z₂, k₂, U₂⟩ => ?_
  obtain hw₂ := hw₁.of_kp k₂
  rw [m₁] at x₂ y₂ z₂ U₂
  obtain hX := hL.onCurve_mul hP.on (k >>> (4 * j))
  obtain pO₂ : PtOk p192 base s₂ (WindowP.Cfg.oP p192) (Window.wpt P k j) :=
    hI.o.of_eq (by rw [show (WindowP.Cfg.oP p192).x = 3432 from rfl, pn]; exact U₂.wordsVal (by decide) (by omega_arith))
      (by rw [show (WindowP.Cfg.oP p192).y = 3456 from rfl, pn]; exact U₂.wordsVal (by decide) (by omega_arith))
      (by rw [show (WindowP.Cfg.oP p192).z = 3480 from rfl, pn]; exact U₂.wordsVal (by decide) (by omega_arith))
  obtain pP₂ : PtOk p192 base s₂ (WindowP.Cfg.pP p192) (Window.wpt P k j) := hI.o.move x₂ y₂ z₂
  obtain F₂ : PF base s₂ := hI.pf.of_eq (U₂.wordsVal (by decide) (by omega_arith)) (U₂.wordsVal (by decide) (by omega_arith))
  -- `R = 16 R`.
  refine WP.seq (WP.mono (quad_ok hL hw₂ F₂ hX pP₂ pO₂) fun s₃ ⟨hw₃, K₃, U₃, F₃, pP₃, pO₃⟩ => ?_)
  -- The nibble.
  obtain hB₃ : WAll.Bits p192 base s₃ k := fun t ht => by
    have ht' : t < 192 := by simpa only [pn] using ht
    rw [U₃.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
      U₂.byte (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith),
      hI.unch.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
    exact hP.bits t ht
  refine WP.seq (WP.mono (WAll.nibble_ok (c := p192) (by decide) (nw := 48) (by decide) hw₃ (j := j - 1)
    (by omega_arith) (by rw [K₃.g, k₂.g]; exact c₁) hB₃) fun s₄ ⟨v₄, k₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_kp k₄
  -- The entry.
  obtain ha : (k >>> (4 * (j - 1))) % 16 < 16 := Nat.mod_lt _ (by decide)
  refine WP.seq (WP.mono (scan_ok hw₄ ha v₄) fun s₅ ⟨v₅, k₅, U₅⟩ => ?_)
  obtain hw₅ := hw₄.of_kp k₅
  rw [m₄] at v₅ U₅
  have far : ∀ d, (d + 24 ≤ 3432 ∨ (3648 ≤ d ∧ d + 24 ≤ 3696) ∨ 4096 ≤ d) → d + 24 ≤ 8192 →
      wordsVal s₅.mem base d 3 = wordsVal s₀.mem base d 3 := fun d h h' => by
    rw [U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith),
      U₃.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
      U₂.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith)]
    exact uS d h h'
  obtain pE := hP.tab ((k >>> (4 * (j - 1))) % 16) (by omega_arith)
  obtain pQ₅ : PtOk p192 base s₅ (WindowP.Cfg.qP p192) (mul ((k >>> (4 * (j - 1))) % 16) P) := by
    have e3 : ∀ i < 3, wordsVal s₅.mem base (3576 + 24 * i) 3 =
        wordsVal s₀.mem base (4672 + 72 * ((k >>> (4 * (j - 1))) % 16) + 24 * i) 3 := fun i hi => by
      rw [v₅ i hi, U₃.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
        U₂.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith)]
      exact uS _ (by omega_arith) (by omega_arith)
    refine pE.move ?_ ?_ ?_ <;>
      simp only [WAll.ent_eq, pn, show (WindowP.Cfg.qP p192).x = 3576 from rfl,
        show (WindowP.Cfg.qP p192).y = 3600 from rfl, show (WindowP.Cfg.qP p192).z = 3624 from rfl]
    · rw [show 4096 + 64 * 3 * 3 = 4672 from rfl]; exact e3 0 (by decide)
    · rw [show 4096 + 64 * 3 * 3 = 4672 from rfl]; exact e3 1 (by decide)
    · rw [show 4096 + 64 * 3 * 3 = 4672 from rfl]; exact e3 2 (by decide)
  have pk5 : ∀ d, 3432 ≤ d → d + 24 ≤ 3576 → wordsVal s₅.mem base d 3 = wordsVal s₃.mem base d 3 := fun d h h' =>
    U₅.wordsVal (by intro w hw; simp at hw; subst hw; simp; omega_arith) (by omega_arith)
  obtain pP₅ : PtOk p192 base s₅ (WindowP.Cfg.pP p192) (Window.d16 (Window.wpt P k j)) :=
    pP₃.of_eq (pk5 _ (by decide) (by decide)) (pk5 _ (by decide) (by decide)) (pk5 _ (by decide) (by decide))
  obtain F₅ : PF base s₅ := F₃.of_eq (U₅.wordsVal (by decide) (by omega_arith)) (U₅.wordsVal (by decide) (by omega_arith))
  -- `O = P + Q`.
  refine WP.mono (ptOp_ok hL false hw₅ F₅ pP₅ pQ₅ (show onCurve C (dn 4 _) = true from dn_on hL hX 4) (hL.onCurve_mul hP.on _))
    fun s₆ ⟨K₆, O₆, pO₆⟩ => ⟨hw₅.of_rk K₆, ?_, ?_, ?_, ?_, ?_⟩
  · rw [K₆.g, k₅.g, k₄.g, K₃.g, k₂.g]; exact c₁
  · exact ((((hI.keep.trans (k₁.rk (rs' := wClob))).trans (k₂.rk (rs' := wClob))).trans (K₃.mono (by decide))).trans
      ((k₄.rk (rs' := wClob)).trans (k₅.rk (rs' := wClob)))).trans (K₆.mono (by decide))
  · have U₁ : Unch base [] s.mem s₁.mem := fun x _ => by rw [m₁]
    have U₄ : Unch base [] s₃.mem s₄.mem := fun x _ => by rw [m₄]
    have U₆ : Unch base ptOut s₅.mem s₆.mem := fun x hx => O₆ x hx
    exact (((((hI.unch.trans U₂).trans U₃).trans U₅).trans U₆)).cover (by decide)
  · have U₆ : Unch base ptOut s₅.mem s₆.mem := fun x hx => O₆ x hx
    exact F₅.of_eq (U₆.wordsVal (by decide) (by omega_arith)) (U₆.wordsVal (by decide) (by omega_arith))
  · have e := Window.wstep hL hP.on k (j - 1)
    rw [show j - 1 + 1 = j by omega_arith] at e
    rw [← e]
    exact pO₆


/-! ## The function's body -/

/-- What the windows' body reads: the constants `a` and `3 b` (at the
slots `AP` and `B3P`), zero and one, `P` in the point functions' `Q`, and
`k`'s bits. -/
structure BPre (base : Addr) (s : State) (P : Point C) (k : Nat) : Prop where
  ws : WsReg s base
  ap : wordsVal s.mem base 208 3 = C.a * 2 ^ (64 * 3) % C.p
  bp : wordsVal s.mem base 232 3 = 3 * C.b * 2 ^ (64 * 3) % C.p
  zero : wordsVal s.mem base 136 3 = 0
  onep : wordsVal s.mem base 184 3 = 2 ^ (64 * 3) % C.p
  q : PtOk p192 base s (WindowP.Cfg.qP p192) P
  on : onCurve C P = true
  bits : WAll.Bits p192 base s k
  lt : k < 2 ^ 192

/-- What the body writes: where it keeps `r30`, `R`, the point functions'
slots and own working space, and the table. -/
abbrev bodyW : List (Nat × Nat) := [(1160, 8), (400, 24), (424, 24), (448, 24), (3432, 664), (4672, 1152)]

/-- `R = [k]P`, `r30` restored. -/
theorem body_ok (hL : Law C) {base : Addr} {s : State} {P : Point C} {k : Nat} (hp : BPre base s P k) :
    WP isa (WindowP.Cfg.body p192) s fun s' => Rk powClob s s' ∧ Unch base bodyW s.mem s'.mem ∧
      PtOk p192 base s' (p192.pt RX RY RZ) (mul k P) := by
  have hw := hp.ws
  have hn := hw.nowrap
  obtain hp0 : 0 < C.p := WAll.p0 p192
  rw [WindowP.Cfg.body, List.append_assoc, show WindowP.Cfg.at30 p192 = 1160 from rfl, show 16 * p192.n = 48 from rfl]
  -- `a`, `3 b` and `r30`.
  refine WP.seq (WP.block_append (WP.mono (copy_ok 3 hw.ws hw.at3 (o := 3648) (a := 208) (by decide) (by decide)
    (by decide) (by decide) (by decide)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_))
  refine WP.block_append (WP.mono (copy_ok 3 (k₁.ws hw.ws) (k₁.at hw.at3) (o := 3672) (a := 232) (by decide)
    (by decide) (by decide) (by decide) (by decide)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_)
  refine wp_step (std0_ok (k₂.ws (k₁.ws hw.ws)) (k₂.at (k₁.at hw.at3)) (by decide) (by decide) (by decide)) (WP.block_nil ?_)
  generalize hs₃ : ({ s₂ with mem := s₂.mem.writeW (off base 1160) (s₂.gpr .r30) } : State) = s₃
  obtain k₃ : Kp [] s₂ s₃ := hs₃ ▸ Kp.store _ _ _
  obtain m₃ : s₃.mem = s₂.mem.writeW (off base 1160) (s₂.gpr .r30) := by rw [← hs₃]
  obtain O₃ : Outside base 1160 8 s₂.mem s₃.mem := by rw [m₃]; exact writeW_outside _ _ _ (by omega_arith)
  obtain hw₃ : WsReg s₃ base := (hw.of_kp k₁).of_kp k₂ |>.of_kp k₃
  obtain r30₃ : word s₃.mem base 1160 = s.gpr .r30 := by rw [m₃, word_writeW_self, k₂.g, k₁.g]
  obtain U₃ : Unch base [(3648, 48), (1160, 8)] s.mem s₃.mem :=
    ((O₁.unch.trans O₂.unch).trans O₃.unch).cover (by decide)
  have far₃ : ∀ d, (d + 24 ≤ 1160 ∨ (1168 ≤ d ∧ d + 24 ≤ 3648) ∨ 3696 ≤ d) → d + 24 ≤ 8192 →
      wordsVal s₃.mem base d 3 = wordsVal s.mem base d 3 := fun d h h' =>
    U₃.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
  obtain F₃ : PF base s₃ := by
    have ea : wordsVal s₃.mem base 3648 3 = C.a * 2 ^ (64 * 3) % C.p := by
      rw [O₃.wordsVal (by omega_arith) (by omega_arith), O₂.wordsVal (by omega_arith) (by omega_arith), e₁, hp.ap]
    have eb : wordsVal s₃.mem base 3672 3 = 3 * C.b * 2 ^ (64 * 3) % C.p := by
      rw [O₃.wordsVal (by omega_arith) (by omega_arith), e₂,
        O₁.wordsVal (by omega_arith) (by omega_arith), hp.bp]
    refine ⟨?_, ?_, by rw [ea]; exact Nat.mod_lt _ hp0, by rw [eb]; exact Nat.mod_lt _ hp0⟩
    · show toM C.p (2 ^ (64 * 3)) (wordsVal s₃.mem base 3648 3) = _
      rw [ea]; exact toM_mont (unitMod_pow_two p192_ok.p_odd (64 * 3))
    · show toM C.p (2 ^ (64 * 3)) (wordsVal s₃.mem base 3672 3) = _
      rw [eb]; exact toM_mont (unitMod_pow_two p192_ok.p_odd (64 * 3))
  obtain q₃ : PtOk p192 base s₃ (WindowP.Cfg.qP p192) P :=
    hp.q.of_eq (by rw [show (WindowP.Cfg.qP p192).x = 3576 from rfl, pn]; exact far₃ _ (by decide) (by decide))
      (by rw [show (WindowP.Cfg.qP p192).y = 3600 from rfl, pn]; exact far₃ _ (by decide) (by decide))
      (by rw [show (WindowP.Cfg.qP p192).z = 3624 from rfl, pn]; exact far₃ _ (by decide) (by decide))
  -- The table.
  refine WP.seq (WP.mono (build_ok hL ⟨hw₃, F₃, q₃, hp.on⟩ (by rw [far₃ _ (by decide) (by decide)]; exact hp.zero)
    (by rw [far₃ _ (by decide) (by decide)]; exact hp.onep)) fun s₄ ⟨K₄, U₄, B₄, T₄⟩ => ?_)
  obtain hw₄ := B₄.ws
  have far₄ : ∀ d, (d + 24 ≤ 3432 ∨ (3576 ≤ d ∧ d + 24 ≤ 3696) ∨ (4096 ≤ d ∧ d + 24 ≤ 4672)) →
      wordsVal s₄.mem base d 3 = wordsVal s₃.mem base d 3 := fun d h =>
    U₄.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
  -- `O = (0 : 1 : 0)`, `r31 = 48`.
  refine WP.seq (WP.block_append (WP.mono (WAll.copyPt_ok (c := p192) hw₄ (o := WindowP.Cfg.oP p192)
    (p := p192.pt ZERO ONEP ZERO) (by decide) (by decide) (by decide) (by decide)) fun s₅ ⟨x₅, y₅, z₅, k₅, U₅⟩ => ?_))
  refine wp_step (exec_li (by decide)) (WP.block_nil ?_)
  generalize hs₆ : s₅.write .r31 (BitVec.ofNat 64 48) = s₆
  obtain k₆ : Kp [.r31] s₅ s₆ := hs₆ ▸ Kp.write _ _ (by decide)
  obtain m₆ : s₆.mem = s₅.mem := by rw [← hs₆]; rfl
  obtain hw₆ := (hw₄.of_kp k₅).of_kp k₆
  simp only [show (WindowP.Cfg.oP p192).x = 3432 from rfl, show (WindowP.Cfg.oP p192).y = 3456 from rfl,
    show (WindowP.Cfg.oP p192).z = 3480 from rfl, show (p192.pt ZERO ONEP ZERO).x = 136 from rfl,
    show (p192.pt ZERO ONEP ZERO).y = 184 from rfl, show (p192.pt ZERO ONEP ZERO).z = 136 from rfl, pn] at x₅ y₅ z₅ U₅
  have far₆ : ∀ d, (d + 24 ≤ 3432 ∨ 3504 ≤ d) → d + 24 ≤ 8192 → wordsVal s₆.mem base d 3 = wordsVal s₄.mem base d 3 :=
    fun d h h' => by
      rw [m₆]; exact U₅.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith)
  obtain hP : WFix base s₆ P k := by
    refine ⟨fun e he => (T₄ e he).of_eq ?_ ?_ ?_, fun t ht => ?_, hp.on⟩
    · rw [show (Window.Cfg.entry p192 e).x = 4672 + 72 * e by simp only [WAll.ent_eq, pn], pn]
      exact far₆ _ (by omega_arith) (by omega_arith)
    · rw [show (Window.Cfg.entry p192 e).y = 4672 + 72 * e + 24 by simp only [WAll.ent_eq, pn], pn]
      exact far₆ _ (by omega_arith) (by omega_arith)
    · rw [show (Window.Cfg.entry p192 e).z = 4672 + 72 * e + 48 by simp only [WAll.ent_eq, pn], pn]
      exact far₆ _ (by omega_arith) (by omega_arith)
    · have ht' : t < 192 := by simpa only [pn] using ht
      rw [m₆, U₅.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
        U₄.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith),
        U₃.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
      exact hp.bits t ht
  obtain hI : WInv base s₆ s₆ P k 48 := by
    refine ⟨hw₆, by rw [← hs₆, write_gpr]; simp, Rk.refl _ _, Unch.refl _ _ _,
      B₄.pf.of_eq (far₆ _ (by decide) (by decide)) (far₆ _ (by decide) (by decide)), ?_⟩
    have ex : wordsVal s₆.mem base 3432 3 = 0 := by
      rw [m₆, x₅, far₄ _ (by decide), far₃ _ (by decide) (by decide), hp.zero]
    have ey : wordsVal s₆.mem base 3456 3 = 2 ^ (64 * 3) % C.p := by
      rw [m₆, y₅, far₄ _ (by decide), far₃ _ (by decide) (by decide), hp.onep]
    have ez : wordsVal s₆.mem base 3480 3 = 0 := by
      rw [m₆, z₅, far₄ _ (by decide), far₃ _ (by decide) (by decide), hp.zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Rep C (toM C.p (2 ^ (64 * 3)) (wordsVal s₆.mem base 3432 3))
        (toM C.p (2 ^ (64 * 3)) (wordsVal s₆.mem base 3456 3)) (toM C.p (2 ^ (64 * 3)) (wordsVal s₆.mem base 3480 3)) _
      rw [ex, ey, ez, toM_zero, toM_one (unitMod_pow_two p192_ok.p_odd (64 * 3)), Window.wpt, WAll.mul_top _ hp.lt]
      exact rep_infinity' hL
    · show wordsVal s₆.mem base 3432 3 < _; rw [ex]; exact hp0
    · show wordsVal s₆.mem base 3456 3 < _; rw [ey]; exact Nat.mod_lt _ hp0
    · show wordsVal s₆.mem base 3480 3 < _; rw [ez]; exact hp0
  -- The windows.
  refine WP.seq (WP.mono (countLoop_ok (Inv := fun j t => WInv base s₆ t P k j) (n := 48) (fun j t hi => hi.ctr)
    (fun j t h1 h2 hi => step_ok hL hP h1 h2 hi) (fun t hi => hi) (by decide) (by decide) hI) fun s₇ I₇ => ?_)
  -- `R = O`, `r30` restored.
  refine WP.block_append (WP.mono (WAll.copyPt_ok (c := p192) I₇.ws (o := p192.pt RX RY RZ) (p := WindowP.Cfg.oP p192)
    (by decide) (by decide) (by decide) (by decide)) fun s₈ ⟨x₈, y₈, z₈, k₈, U₈⟩ => ?_)
  obtain hw₈ := I₇.ws.of_kp k₈
  simp only [show (p192.pt RX RY RZ).x = 400 from rfl, show (p192.pt RX RY RZ).y = 424 from rfl,
    show (p192.pt RX RY RZ).z = 448 from rfl, pn] at x₈ y₈ z₈ U₈
  -- `r30`'s word, unchanged since it was stored.
  obtain w30 : word s₈.mem base 1160 = s.gpr .r30 := by
    rw [U₈.word (by decide) (by omega_arith), I₇.unch.word (by decide) (by omega_arith), m₆,
      U₅.word (by decide) (by omega_arith), U₄.word (by decide) (by omega_arith), r30₃]
  refine wp_step (ld0_ok hw₈.ws hw₈.at3 (by decide) (by decide) (by decide)) (WP.block_nil ⟨?_, ?_, ?_⟩)
  · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · by_cases h30 : r = .r30
      · subst h30; simp only [write_gpr, ite_true]; exact w30
      · have hr' : r ∉ wClob := by simp only [wClob, List.mem_cons, not_or]; exact ⟨h30, hr⟩
        simp only [write_gpr, h30, ite_false]
        rw [k₈.gpr _ (fun h => hr (by simp at h; subst h; decide)), I₇.keep.gpr _ hr',
          k₆.gpr _ (fun h => hr (by simp at h; subst h; decide)), k₅.gpr _ (fun h => hr (by simp at h; subst h; decide)),
          K₄.gpr _ hr, k₃.gpr _ (by simp), k₂.gpr _ (fun h => hr (by simp at h; subst h; decide)),
          k₁.gpr _ (fun h => hr (by simp at h; subst h; decide))]
    · simp only [write_rd]; rw [k₈.rd, I₇.keep.rd, k₆.rd, k₅.rd, K₄.rd, k₃.rd, k₂.rd, k₁.rd]
    · simp only [write_wr]; rw [k₈.wr, I₇.keep.wr, k₆.wr, k₅.wr, K₄.wr, k₃.wr, k₂.wr, k₁.wr]
    · simp only [write_sp]; rw [k₈.sp, I₇.keep.sp, k₆.sp, k₅.sp, K₄.sp, k₃.sp, k₂.sp, k₁.sp]
  · have U₆ : Unch base [] s₅.mem s₆.mem := fun x _ => by rw [m₆]
    exact (((((U₃.trans U₄).trans U₅).trans U₆).trans I₇.unch).trans U₈).cover (by decide)
  · refine I₇.o.move ?_ ?_ ?_ <;>
      simp only [show (p192.pt RX RY RZ).x = 400 from rfl, show (p192.pt RX RY RZ).y = 424 from rfl,
        show (p192.pt RX RY RZ).z = 448 from rfl, show (WindowP.Cfg.oP p192).x = 3432 from rfl,
        show (WindowP.Cfg.oP p192).y = 3456 from rfl, show (WindowP.Cfg.oP p192).z = 3480 from rfl, pn]
    exacts [x₈, y₈, z₈]



/-! ## The call -/

/-- `R = [k]P` for `P` at the slots `px`, `py` and `ONEP` (the generator's,
or ECDH's peer point's): `P` copied to the point functions' `Q`, then the
call of `vg_p192_windows`; what it writes is what a generator may write. -/
theorem mulAtPost_ok (hL : Law C) {px py : Nat} (hxy : (px = GX ∧ py = GY) ∨ (px = Impl.Ecdh.PPC64LE.PX ∧ py = Impl.Ecdh.PPC64LE.PY))
    {base : Addr} {s : State} (hw : WsReg s base) {g : Reg → BitVec 64} {lr : BitVec 64}
    (hF : Fixed p192 base g lr s.mem) {P : Point C} {k : Nat} (hG : PtOk p192 base s (p192.pt px py ONEP) P)
    (hon : onCurve C P = true) (hb : WAll.Bits p192 base s k) (hk : k < 2 ^ 192) :
    WP isa (WindowP.Cfg.mulAt p192 px py) s (Proof.Ecdsa.PPC64LE.GeneratorPost p192 base k P s) := by
  have hn := hw.nowrap
  rw [WindowP.Cfg.mulAt]
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    -- `Q = P`.
    refine WP.seq (WP.mono (WAll.copyPt_ok (c := p192) hw (o := WindowP.Cfg.qP p192) (p := p192.pt _ _ ONEP)
      (by decide) (by decide) (by decide) (by decide)) fun s₁ ⟨x₁, y₁, z₁, k₁, U₁⟩ => ?_)
    obtain hw₁ := hw.of_kp k₁
    simp only [show (WindowP.Cfg.qP p192).x = 3576 from rfl, show (WindowP.Cfg.qP p192).y = 3600 from rfl,
      show (WindowP.Cfg.qP p192).z = 3624 from rfl, pn] at x₁ y₁ z₁ U₁
    -- The call.
    refine WP.mono (Proof.Ecdh.PPC64LE.winCallL_of (c := p192) (by decide) (L := powClob)
      (fun r hr h => hr (by simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide))
      (by decide) hw₁ (W := bodyW) (by decide)
      (P := fun t => PtOk p192 base t (p192.pt RX RY RZ) (mul k P))
      (fun t t' hm h => h.of_eq (by rw [hm]) (by rw [hm]) (by rw [hm])) fun t ht hU => ?_)
      fun s' ⟨K', U', R'⟩ => ⟨(k₁.rk (rs' := powClob)).trans K', ?_, ?_, R'.rep⟩
    · -- The body, from the state after the saves.
      simp only [show p192.sl 45 = 1144 from rfl] at hU
      have e : ∀ d, d + 24 ≤ 1144 ∨ 3696 ≤ d → d + 24 ≤ 8192 → wordsVal t.mem base d 3 = wordsVal s.mem base d 3 :=
        fun d h h' => by
          rw [hU.wordsVal (by simp only [List.mem_singleton, forall_eq]; show _ ∨ _; omega_arith) (by omega_arith),
            U₁.wordsVal (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
      have e1 : ∀ d, 3576 ≤ d → d + 24 ≤ 3648 → wordsVal t.mem base d 3 = wordsVal s₁.mem base d 3 := fun d h h' =>
        hU.wordsVal (by simp only [List.mem_singleton, forall_eq]; show _ ∨ _; omega_arith) (by omega_arith)
      obtain ⟨gr, gx, gy, gz⟩ := hG
      refine body_ok hL ⟨ht, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hon, fun t' ht' => ?_, hk⟩
      · rw [e _ (by decide) (by decide)]; exact hF.ap
      · rw [e _ (by decide) (by decide)]; exact hF.b3p
      · rw [e _ (by decide) (by decide)]; exact hF.zero
      · rw [e _ (by decide) (by decide)]; exact hF.onep
      · show Rep C (toM C.p (2 ^ (64 * 3)) (wordsVal t.mem base 3576 3)) (toM C.p (2 ^ (64 * 3)) (wordsVal t.mem base 3600 3))
          (toM C.p (2 ^ (64 * 3)) (wordsVal t.mem base 3624 3)) P
        rw [e1 _ (by decide) (by decide), e1 _ (by decide) (by decide), e1 _ (by decide) (by decide), x₁, y₁, z₁]
        exact gr
      · show wordsVal t.mem base 3576 3 < _; rw [e1 _ (by decide) (by decide), x₁]; exact gx
      · show wordsVal t.mem base 3600 3 < _; rw [e1 _ (by decide) (by decide), y₁]; exact gy
      · show wordsVal t.mem base 3624 3 < _; rw [e1 _ (by decide) (by decide), z₁]; exact gz
      · have ht'' : t' < 192 := by simpa only [pn] using ht'
        rw [hU.byte (by simp only [List.mem_singleton, forall_eq]; show _ ∨ _; omega_arith) (by omega_arith),
          U₁.byte (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simp <;> omega_arith) (by omega_arith)]
        exact hb t' ht'
    · exact (U₁.trans U').cover (by decide)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [R'.x, R'.y, R'.z]


open VG.Proof.Ecdsa.PPC64LE (St₁ kv GeneratorPost) in
/-- `R = [k]G` by `vg_p192_windows`, after the setup and the table of `k`'s
bits, meets `GeneratorPost`. -/
theorem winGen_ok (hL : Law C) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64} {s : State}
    (S : St₁ p192 A s₀ base F s) :
    WP isa (WindowP.Cfg.mulAt p192 GX GY) s (GeneratorPost p192 base (kv p192 A s₀) (Spec.Weierstrass.G C) s) := by
  have hp0 : 0 < C.p := WAll.p0 p192
  have F' := S.fixed
  refine mulAtPost_ok hL (.inl ⟨rfl, rfl⟩) S.ws F' ⟨?_, ?_, ?_, ?_⟩ p192_ok.onG (fun t ht => S.t₀ t ht)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))
  · show Rep C (toM C.p (2 ^ (64 * p192.n)) (wordsVal s.mem base (p192.sl GX) p192.n))
      (toM C.p (2 ^ (64 * p192.n)) (wordsVal s.mem base (p192.sl GY) p192.n))
      (toM C.p (2 ^ (64 * p192.n)) (wordsVal s.mem base (p192.sl ONEP) p192.n)) _
    rw [F'.gx, F'.gy, F'.onep, Proof.Ecdsa.PPC64LE.toM_cmont p192_ok, Proof.Ecdsa.PPC64LE.toM_cmont p192_ok,
      toM_one (unitMod_pow_two p192_ok.p_odd (64 * p192.n))]
    exact rep_affine' hL _ _
  · exact lt_of_eq_of_lt F'.gx (Nat.mod_lt _ hp0)
  · exact lt_of_eq_of_lt F'.gy (Nat.mod_lt _ hp0)
  · exact lt_of_eq_of_lt F'.onep (Nat.mod_lt _ hp0)

open VG.Proof.Ecdsa.PPC64LE (St₀ kv GeneratorPost) in
/-- `genP192`: the table of `k`'s bits, then `R = [k]G` by `vg_p192_windows`,
after the setup, meets `GeneratorPost`: for the signature and the public key
(`Cfg.signWith`, `publicKeyWith`). -/
theorem gen_ok (hL : Law C) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64} {s : State}
    (S : St₀ p192 A s₀ base F s) : WP isa genP192 s (GeneratorPost p192 base (kv p192 A s₀) (Spec.Weierstrass.G C) s) :=
  Proof.Ecdsa.PPC64LE.genBits_ok p192_ok S fun _ S' _ _ => winGen_ok hL S'
open VG.Proof.Ecdh.PPC64LE (MulPowOk) in
/-- `[d]P` by `vg_p192_windows`, then `Z^(p-2)`, meet ECDH's `MulPowOk`. -/
theorem mulPowOk (hL : Law C) (hI : Weierstrass.PPC64LE.InvSounds) (s₀ : State) :
    MulPowOk p192 s₀ (WindowP.Cfg.mulAt p192 Impl.Ecdh.PPC64LE.PX Impl.Ecdh.PPC64LE.PY) := by
  intro base s K _ _ _ _ ht₀ _ P hP hG hlx hly rest Q h
  have hp0 : 0 < C.p := WAll.p0 p192
  exact Proof.Ecdsa.PPC64LE.ladPowWith_ok p192_ok hI (by decide) K
    (mulAtPost_ok hL (.inr ⟨rfl, rfl⟩) K.ws K.fixed ⟨hG, hlx, hly, lt_of_eq_of_lt K.fixed.onep (Nat.mod_lt _ hp0)⟩ hP
      (fun t ht => ht₀ t ht) (Nat.lt_of_lt_of_le (ofBytes_bytesAt_lt _ _ _) (by decide))) h

end VG.Proof.Ecdsa.PPC64LE.WinP
