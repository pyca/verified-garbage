module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lanes
public import VerifiedGarbage.Proof.Fe58.AArch64.Steps
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The P-521 kernel's operands

Untrusted: everything here is checked by Lean. `prep f₁ f₂` leaves the operands' limbs, reduced to 58 bits and split
into 29, in `v0`–`v8`: word `e` of vector `t` is limb `2t` of operand `e + 1`, word `2 + e` its limb `2t + 1`.
-/
-- separate module: built in parallel with `Finish` and `Products`, which `Rest` also imports.

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

variable {b : Area}

/-- The constants the kernel keeps: the bias of a difference's limbs in `v29` (and of its limbs 0 and 1 at `SB`), and
the mask of 29 bits in `v31`. -/
structure Cs (m : M) : Prop where
  b29 : ∀ e < 2, lv m 29 e = 2 ^ 60 - 4
  m31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1
  sb : ∀ e < 2, (m.w (SB / 8 + e)).toNat = bi 4 e

theorem Cs.of {m m' : M} (h : Cs m) (hv : ∀ r < 32, 29 ≤ r → m'.v (V r) = m.v (V r)) (hw : ∀ e < 2, m'.w (SB / 8 + e) = m.w (SB / 8 + e)) :
    Cs m' :=
  ⟨fun e he => by rw [lv, hv 29 (by decide) (by decide)]; exact h.b29 e he,
    fun e he => by rw [lv, hv 31 (by decide) (by decide)]; exact h.m31 e he,
    fun e he => by rw [hw e he]; exact h.sb e he⟩

/-- Limbs `2u` and `2u + 1` of slot `n`. -/
theorem ldS_ok {m : M} (h0 : m.g .x0 = b.base) {r t n u : Nat} (hr : r < 32) (ht : t < 32) (hrt : r ≠ t)
    (hn : 9 * n + 2 * u + 3 ≤ b.n) :
    T b (.block (ldS r t n u)) m fun m' =>
      (∀ j < 2, lv m' r j = m.sl n (2 * u + j)) ∧ Fv (fun x => x = r ∨ x = t) (fun _ => False) m m' := by
  unfold ldS
  split
  · rename_i he
    refine T.cons (ex_ldq h0 r (o := 72 * n + 16 * u) (w := 9 * n + 2 * u) (by omega) (by omega) (by omega)) (T.nil ⟨fun j hj => ?_, Fv.setV _ hr (.inl rfl) _⟩)
    rw [lv, v_setV_self, vdword_ofVDwords hj]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · simp only [M.sl, M.l, ite_false, show (1 : Nat) ≠ 0 by decide]; rfl
  · rename_i ho
    have hn1 : 1 ≤ n := by omega
    refine T.cons (ex_ldq h0 r (o := 72 * n - 8 + 16 * u) (w := 9 * n - 1 + 2 * u) (by omega) (by omega) (by omega))
      (T.cons (ex_ldq (m := m.setV (V r) _) h0 t (o := 72 * n + 8 + 16 * u) (w := 9 * n + 1 + 2 * u) (by omega) (by omega) (by omega)) ?_)
    refine T.ex (ex_ext _ r r t) fun z ⟨l0, l1⟩ => T.nil ⟨fun j hj => ?_, ?_⟩
    · rw [lv_self]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [l0, v_setV_ne _ ht hr hrt, v_setV_self, vdword_ofVDwords_1, show 9 * n - 1 + 2 * u + 1 = 9 * n + (2 * u + 0) by omega]
      · rw [l1, v_setV_self, vdword_ofVDwords_0, show 9 * n + 1 + 2 * u = 9 * n + (2 * u + 1) by omega]; rfl
    · exact ((Fv.setV _ hr (.inl rfl) _).trans (Fv.setV _ ht (.inr rfl) _) (fun _ h => h) fun _ h => h).trans
        (Fv.setV _ hr (.inl rfl) _) (fun _ h => h) fun _ h => h

/-- The forms `prep` takes: a slot, twice one, a sum or a difference. -/
def okU : Fo → Bool
  | .sc c _ => c == 1 || c == 2
  | _ => true

/-- What an operand's slots need: limbs below `2⁵⁹`, the words `formU` loads in the area. -/
structure SlotOk (b : Area) (m : M) (f : Fo) : Prop where
  lt : ∀ n ∈ rdF f, ∀ i < 9, m.sl n i < 2 ^ 59
  rg : ∀ n ∈ rdF f, 9 * n + 11 ≤ b.n

theorem limF_lt {l : Nat → Nat → Nat} {f : Fo} (hf : okU f = true) (h : ∀ n ∈ rdF f, ∀ i < 9, l n i < 2 ^ 59) {i : Nat} (hi : i < 9) :
    limF l f i < 2 ^ 61 := by
  cases f with
  | sc c n =>
    have := h n (by simp [rdF]) i hi
    simp only [okU, Bool.or_eq_true, beq_iff_eq] at hf
    simp only [limF]; rcases hf with rfl | rfl <;> omega
  | sum n k =>
    have := h n (by simp [rdF]) i hi; have := h k (by simp [rdF]) i hi
    simp only [limF]; omega
  | diff n k =>
    have := h n (by simp [rdF]) i hi; have := h k (by simp [rdF]) i hi
    simp only [limF, bi]; split <;> omega

/-- Limbs `2u` and `2u + 1` of an operand. -/
theorem formU_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hb : SB / 8 + 2 ≤ b.n) {r t t' u : Nat}
    (hr : r < 29) (ht : t < 29) (ht' : t' < 29) (hrt : r ≠ t) (hrt' : r ≠ t') (htt' : t ≠ t') (hu : u < 5)
    {f : Fo} (hf : okU f = true) (hs : SlotOk b m f) :
    T b (.block (formU r t t' u f)) m fun m' =>
      (∀ j < 2, 2 * u + j < 9 → lv m' r j = limF m.sl f (2 * u + j)) ∧
        Fv (fun x => x = r ∨ x = t ∨ x = t') (fun _ => False) m m' := by
  have fr : ∀ {P : Nat → Prop} {m₁ m₂ : M}, Fv P (fun _ => False) m m₁ → Fv P (fun _ => False) m₁ m₂ →
      Fv P (fun _ => False) m m₂ := fun h k => h.trans k (fun _ h => h) fun _ h => h
  have hrg : ∀ n ∈ rdF f, 9 * n + 2 * u + 3 ≤ b.n := fun n hn => by have := hs.rg n hn; omega
  cases f with
  | sc c n =>
    simp only [okU, Bool.or_eq_true, beq_iff_eq] at hf
    have hn := hrg n (by simp [rdF])
    simp only [formU]
    refine T.app (T.mono (ldS_ok h0 (by omega) (by omega) hrt hn) fun m1 ⟨l1, f1⟩ => ?_)
    have f1' := f1.mono (P' := fun x => x = r ∨ x = t ∨ x = t') (fun _ h => h.elim .inl (.inr ∘ .inl)) fun _ h => h
    rcases hf with rfl | rfl
    · refine T.nil ⟨fun j hj _ => ?_, f1'⟩
      rw [l1 j hj, limF, Nat.one_mul]
    · obtain ⟨z, hz, lz⟩ := ex_shl (b := b) m1 r r (sh := 1) (by decide)
      refine T.cons hz (T.nil ⟨fun j hj hu' => ?_, fr f1' (Fv.setV _ (by omega) (.inl rfl) _)⟩)
      have := hs.lt n (by simp [rdF]) _ hu'
      rw [lv_self, lz j hj, l1 j hj, limF]; omega
  | sum n k =>
    have hn := hrg n (by simp [rdF])
    have hk := hrg k (by simp [rdF])
    simp only [formU]
    refine T.app (T.app (T.mono (ldS_ok h0 (by omega) (by omega) hrt hn) fun m1 ⟨l1, f1⟩ => ?_))
    refine T.mono (ldS_ok (m := m1) (by rw [f1.g]; exact h0) (by omega) (by omega) (Ne.symm htt') hk)
      fun m2 ⟨l2, f2⟩ => ?_
    obtain ⟨z, hz, lz⟩ := ex_add (b := b) m2 r r t'
    refine T.cons hz (T.nil ⟨fun j hj hu' => ?_, ?_⟩)
    · have e1 := hs.lt n (by simp [rdF]) _ hu'
      have e2 := hs.lt k (by simp [rdF]) _ hu'
      have w1 : m1.w = m.w := funext fun i => f1.w i id
      rw [lv_self, lz j hj, lv_eq (f2.v r (by omega) (by omega)), l1 j hj, l2 j hj, limF]
      simp only [M.sl, M.l, w1] at *
      omega
    · exact fr (fr (f1.mono (fun _ h => h.elim .inl (.inr ∘ .inl)) fun _ h => h)
        (f2.mono (fun _ h => h.elim (.inr ∘ .inr) (.inr ∘ .inl)) fun _ h => h)) (Fv.setV _ (by omega) (.inl rfl) _)
  | diff n k =>
    have hn := hrg n (by simp [rdF])
    have hk := hrg k (by simp [rdF])
    simp only [formU]
    refine T.app (T.app (T.app (T.mono (ldS_ok h0 (by omega) (by omega) hrt hn) fun m1 ⟨l1, f1⟩ => ?_)))
    have w1 : m1.w = m.w := funext fun i => f1.w i id
    -- the bias
    have bias : T b (.block (if u = 0 then [ldq t' SB, vo (.add .d2 (V r) (V r) (V t'))] else [vo (.add .d2 (V r) (V r) (V 29))])) m1
        fun m2 => (∀ j < 2, 2 * u + j < 9 → lv m2 r j = m.sl n (2 * u + j) + bi 4 (2 * u + j)) ∧
          Fv (fun x => x = r ∨ x = t ∨ x = t') (fun _ => False) m1 m2 ∧ m2.g = m.g ∧ m2.w = m.w := by
      split
      · rename_i hu0
        subst hu0
        refine T.cons (ex_ldq (by rw [f1.g]; exact h0) t' (w := SB / 8) (by decide) (by decide) (by omega)) ?_
        obtain ⟨z, hz, lz⟩ := ex_add (b := b) (m1.setV (V t') (ofVDwords (m1.w (SB / 8)) (m1.w (SB / 8 + 1)))) r r t'
        refine T.cons hz (T.nil ⟨fun j hj hu' => ?_, (Fv.setV _ (d := t') (by omega) (Or.inr (Or.inr rfl)) _).trans (Fv.setV _ (d := r) (by omega) (Or.inl rfl) _) (fun _ h => h) (fun _ h => h),
          f1.g, w1⟩)
        have e1 := hs.lt n (by simp [rdF]) _ hu'
        have bj := hC.sb j hj
        rw [lv_self, lz j hj, lv_ne _ (d := t') (r := r) (by omega) (by omega) hrt', lv_self, vdword_ofVDwords hj, w1]
        rw [← l1 j hj] at e1 ⊢
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simp only [ite_true, Nat.add_zero] at bj ⊢
          rw [bj, show bi 4 0 = 2 ^ 60 - 8 from rfl]; omega
        · simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at bj ⊢
          rw [bj, show bi 4 1 = 2 ^ 60 - 4 from rfl]; omega
      · rename_i hu0
        obtain ⟨z, hz, lz⟩ := ex_add (b := b) m1 r r 29
        refine T.cons hz (T.nil ⟨fun j hj hu' => ?_, Fv.setV _ (by omega) (.inl rfl) _, f1.g, w1⟩)
        have e1 := hs.lt n (by simp [rdF]) _ hu'
        have b29 := (hC.of (fun r hr h29 => f1.v r hr (by omega)) (fun e _ => by rw [w1])).b29 j hj
        rw [lv_self, lz j hj, b29, l1 j hj]
        simp only [M.sl, M.l] at e1 ⊢
        simp only [bi, show 2 * u + j ≠ 0 by omega, ite_false]
        omega
    refine T.mono bias fun m2 ⟨l2, f2, g2, w2⟩ => ?_
    refine T.mono (ldS_ok (m := m2) (by rw [g2]; exact h0) (by omega) (by omega) (Ne.symm htt') hk)
      fun m3 ⟨l3, f3⟩ => ?_
    obtain ⟨z, hz, lz⟩ := ex_sub (b := b) m3 r r t'
    refine T.cons hz (T.nil ⟨fun j hj hu' => ?_, ?_⟩)
    · have e1 := hs.lt n (by simp [rdF]) _ hu'
      have e2 := hs.lt k (by simp [rdF]) _ hu'
      have bb : 2 ^ 60 - 8 ≤ bi 4 (2 * u + j) ∧ bi 4 (2 * u + j) ≤ 2 ^ 60 := by simp only [bi]; split <;> omega
      rw [lv_self, lz j hj, lv_eq (f3.v r (by omega) (by omega)), l2 j hj hu', l3 j hj, limF]
      simp only [M.sl, M.l, w2] at *
      omega
    · exact fr (fr (fr (f1.mono (fun _ h => h.elim .inl (.inr ∘ .inl)) fun _ h => h) f2)
        (f3.mono (fun _ h => h.elim (.inr ∘ .inr) (.inr ∘ .inl)) fun _ h => h)) (Fv.setV _ (by omega) (.inl rfl) _)

/-- Operand `e + 1` of two. -/
abbrev fe (f₁ f₂ : Fo) (e : Nat) : Fo := if e = 0 then f₁ else f₂

/-- The two operands' limbs, in pairs. -/
theorem pairs_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hb : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) :
    T b (.block (pairs f₁ f₂)) m fun m' =>
      (∀ t < 9, ∀ e < 2, lv m' t e = limF m.sl (fe f₁ f₂ e) t) ∧ Fv (fun x => x < 13) (fun _ => False) m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ t < 9, t < 2 * u → ∀ e < 2, lv m' t e = limF m.sl (fe f₁ f₂ e) t) ∧ Fv (fun x => x < 13) (fun _ => False) m m'
  have key := T.range (b := b) (I := I) (m := m) (code := fun u => formU 9 11 12 u f₁ ++ formU 10 11 12 u f₂ ++
      vo (.perm .trn1 .d2 (V (2 * u)) (V 9) (V 10)) :: (if u < 4 then [vo (.perm .trn2 .d2 (V (2 * u + 1)) (V 9) (V 10))] else []))
    5 ⟨fun _ _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => by
      have w1 : m1.w = m.w := funext fun i => f1.w i id
      have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
      have c1 : Cs m1 := hC.of (fun r hr h => f1.v r hr (by omega)) fun e _ => by rw [w1]
      have sl1 : m1.sl = m.sl := by funext n i; simp only [M.sl, M.l, w1]
      have so : ∀ {f : Fo}, SlotOk b m f → SlotOk b m1 f := fun h => ⟨fun n hn i hi => by rw [sl1]; exact h.lt n hn i hi, h.rg⟩
      refine T.app (T.app (T.mono (formU_ok g1 c1 hb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hu hf₁ (so hs₁))
        fun m2 ⟨l2, f2⟩ => ?_))
      have g2 : m2.g .x0 = b.base := by rw [f2.g]; exact g1
      have w2 : m2.w = m.w := funext fun i => (f2.w i id).trans (congrFun w1 i)
      have c2 : Cs m2 := c1.of (fun r hr h => f2.v r hr (by omega)) fun e _ => by rw [w2, w1]
      have sl2 : m2.sl = m.sl := by funext n i; simp only [M.sl, M.l, w2]
      have so2 : ∀ {f : Fo}, SlotOk b m f → SlotOk b m2 f := fun h => ⟨fun n hn i hi => by rw [sl2]; exact h.lt n hn i hi, h.rg⟩
      refine T.mono (formU_ok g2 c2 hb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hu hf₂ (so2 hs₂))
        fun m3 ⟨l3, f3⟩ => ?_
      rw [sl1] at l2
      rw [sl2] at l3
      have l9 : ∀ j < 2, 2 * u + j < 9 → lv m3 9 j = limF m.sl f₁ (2 * u + j) := fun j hj hu' => by
        rw [lv_eq (f3.v 9 (by decide) (by decide)), l2 j hj hu']
      have f13 : Fv (fun x => x < 13) (fun _ => False) m m3 :=
        (f1.trans f2 (fun _ h => by omega) fun _ h => h).trans f3 (fun _ h => by omega) fun _ h => h
      refine T.ex (ex_trn1 m3 (2 * u) 9 10) fun z ⟨z0, z1⟩ => ?_
      have hu2 : 2 * u < 13 := by omega
      have l10 : ∀ j < 2, 2 * u + j < 9 → lv m3 10 j = limF m.sl f₂ (2 * u + j) := l3
      have fz : Fv (fun x => x < 13) (fun _ => False) m (m3.setV (V (2 * u)) z) :=
        f13.trans (Fv.setV (P := fun x => x < 13) _ (by omega) hu2 _) (fun _ h => h) fun _ h => h
      have e0 : ∀ e < 2, lv (m3.setV (V (2 * u)) z) (2 * u) e = limF m.sl (fe f₁ f₂ e) (2 * u) := fun e he => by
        rw [lv_self]
        rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
        · rw [z0, ← lv, l9 0 (by decide) (by omega)]; rfl
        · rw [z1, ← lv, l10 0 (by decide) (by omega)]; rfl
      have old : ∀ t < 2 * u, ∀ e < 2, lv (m3.setV (V (2 * u)) z) t e = limF m.sl (fe f₁ f₂ e) t := fun t ht e he => by
        rw [lv_ne _ (by omega) (by omega) (by omega), lv_eq (f3.v t (by omega) (by omega)), lv_eq (f2.v t (by omega) (by omega))]
        exact l1 t (by omega) ht e he
      split
      · rename_i h4
        refine T.ex (ex_trn2 _ (2 * u + 1) 9 10) fun z' ⟨z2, z3⟩ => T.nil ⟨fun t ht htu e he => ?_,
          fz.trans (Fv.setV (P := fun x => x < 13) _ (by omega) (by omega) _) (fun _ h => h) fun _ h => h⟩
        by_cases ht1 : t = 2 * u + 1
        · subst ht1
          rw [lv_self]
          rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
          · rw [z2, v_setV_ne _ (by omega) (by decide) (by omega), ← lv, l9 1 (by decide) (by omega)]; rfl
          · rw [z3, v_setV_ne _ (by omega) (by decide) (by omega), ← lv, l10 1 (by decide) (by omega)]; rfl
        · rw [lv_ne _ (by omega) (by omega) ht1]
          by_cases ht0 : t = 2 * u
          · subst ht0; exact e0 e he
          · exact old t (by omega) e he
      · rename_i h4
        refine T.nil ⟨fun t ht htu e he => ?_, fz⟩
        by_cases ht0 : t = 2 * u
        · subst ht0; exact e0 e he
        · exact old t (by omega) e he
  exact T.mono key fun m' ⟨l, f⟩ => ⟨fun t ht e he => l t ht (by omega) e he, f⟩

theorem norm_ok {m : M} (hC : Cs m) :
    T b (.block norm) m fun m' =>
      (∀ k < 9, ∀ e < 2, lv m' k e = cz (fun k => lv m k e) 9 58 k) ∧ Fv (fun x => x < 19) (fun _ => False) m m' := by
  obtain ⟨z, hz, lz⟩ := ex_ushr (b := b) m 9 29 (sh := 2) (by decide)
  refine T.cons hz (T.mono (cpass_ok (R := fun t => t)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide⟩
    fun e he => by rw [lv_self, lz e he, hC.b29 e he]) fun m' ⟨l, f⟩ => ⟨fun k hk e he => ?_, ?_⟩)
  · rw [l k hk e he]
    exact cz_congr (fun i hi => lv_ne _ (by decide) (by omega) (by omega) _ _) hk
  · exact (Fv.setV (P := fun x => x < 19) (W := fun _ => False) m (d := 9) (by decide) (by decide) z).trans f
      (fun r h => by rcases h with h | ⟨k, hk, rfl⟩ <;> omega) fun _ h => h

/-- Each limb of 58 bits split into two of 29. -/
theorem split_ok {m : M} (hC : Cs m) {y : Nat → Nat → Nat} (hl : ∀ t < 9, ∀ e < 2, lv m t e = y e t)
    (hy : ∀ t < 9, ∀ e < 2, y e t < 2 ^ 61) :
    T b (.block split) m fun m' =>
      (∀ t < 9, ∀ e < 2, wv m' t e = y e t % 2 ^ 29 ∧ wv m' t (2 + e) = y e t / 2 ^ 29) ∧
        Fv (fun x => x < 18) (fun _ => False) m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ t < u, ∀ e < 2, wv m' t e = y e t % 2 ^ 29 ∧ wv m' t (2 + e) = y e t / 2 ^ 29) ∧
      (∀ t < 9, u ≤ t → m'.v (V t) = m.v (V t)) ∧ Fv (fun x => x < 18) (fun _ => False) m m'
  have key := T.range (b := b) (I := I) (m := m) (code := fun t =>
      [vo (.shift .ushr .d2 (V (9 + t)) (V t) 29), vo (.logic .and (V t) (V t) (V 31)), vo (.perm .uzp1 .s4 (V t) (V t) (V (9 + t)))])
    9 ⟨fun _ h => absurd h (by omega), fun _ _ _ => rfl, Fv.refl _ _ _⟩ fun u hu m1 ⟨w1, u1, f1⟩ => by
      refine T.ex (ex_ushr m1 (9 + u) u (sh := 29) (by decide)) fun z1 l1 => ?_
      refine T.ex (ex_and _ u u 31) fun z2 l2 => ?_
      refine T.ex (ex_uzp1 _ u u (9 + u)) fun z3 l3 => T.nil ⟨fun t ht e he => ?_, fun t ht hut => ?_, ?_⟩
      · by_cases htu : t = u
        · subst htu
          obtain ⟨a3, b3⟩ := l3 e he
          have ly : lv m1 t e = y e t := by rw [lv_eq (u1 t hu (Nat.le_refl _))]; exact hl t (by omega) e he
          have := hy t (by omega) e he
          have m31 : lv m1 31 e = 2 ^ 29 - 1 := (Cs.of hC (fun r hr h => f1.v r hr (by omega)) fun e _ => f1.w _ id).m31 e he
          have q1 : lv (m1.setV (V (9 + t)) z1) t e = y e t := by rw [lv_ne _ (by omega) (by omega) (by omega)]; exact ly
          have q2 : lv (m1.setV (V (9 + t)) z1) 31 e = 2 ^ 29 - 1 := by rw [lv_ne _ (by omega) (by omega) (by omega)]; exact m31
          have q3 : lv ((m1.setV (V (9 + t)) z1).setV (V t) z2) t e = y e t % 2 ^ 29 := by
            rw [lv_self, l2 e he, q1, q2, and_mask]
          have q4 : lv ((m1.setV (V (9 + t)) z1).setV (V t) z2) (9 + t) e = y e t / 2 ^ 29 := by
            rw [lv_ne _ (by omega) (by omega) (by omega), lv_self, l1 e he, ly]
          simp only [wv, v_setV_self]
          rw [a3, b3, q3, q4]
          omega
        · rw [wv_setV _ (by omega) (by omega), wv_setV _ (by omega) (by omega), wv_setV _ (by omega) (by omega),
            wv_setV _ (by omega) (by omega), wv_setV _ (by omega) (by omega), wv_setV _ (by omega) (by omega)]
          simp only [htu, show t ≠ 9 + u by omega, ite_false]
          exact w1 t (by omega) e he
      · rw [v_setV_ne _ (by omega) (by omega) (by omega), v_setV_ne _ (by omega) (by omega) (by omega),
          v_setV_ne _ (by omega) (by omega) (by omega)]
        exact u1 t ht (by omega)
      · exact ((f1.trans (Fv.setV (P := fun x => x < 18) _ (by omega) (by omega) _) (fun _ h => h) fun _ h => h).trans
          (Fv.setV (P := fun x => x < 18) _ (by omega) (by omega) _) (fun _ h => h) fun _ h => h).trans
          (Fv.setV (P := fun x => x < 18) _ (by omega) (by omega) _) (fun _ h => h) fun _ h => h
  exact T.mono key fun m' ⟨w, _, f⟩ => ⟨w, f⟩

/-- Limb `t` of operand `e + 1`, reduced to 58 bits (`norm`). -/
abbrev pY (l : Nat → Nat → Nat) (f₁ f₂ : Fo) (e t : Nat) : Nat := cz (limF l (fe f₁ f₂ e)) 9 58 t

theorem cz58_lt {x : Nat → Nat} (h : ∀ k < 9, x k < 2 ^ 61) {k : Nat} (hk : k < 9) : cz x 9 58 k < 2 ^ 58 + 16 := by
  unfold cz
  split
  · have := h 8 (by decide); simp only [show (9 : Nat) - 1 = 8 from rfl]; omega
  · have := h (k - 1) (by omega); omega

/-- The two operands, reduced to 58 bits and split into 29. -/
theorem prep_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hb : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) :
    T b (.block (prep f₁ f₂)) m fun m' =>
      (∀ t < 9, ∀ e < 2, wv m' t e = pY m.sl f₁ f₂ e t % 2 ^ 29 ∧ wv m' t (2 + e) = pY m.sl f₁ f₂ e t / 2 ^ 29) ∧
        Fv (fun x => x < 19) (fun _ => False) m m' := by
  refine T.app (T.app (T.mono (pairs_ok h0 hC hb hf₁ hf₂ hs₁ hs₂) fun m1 ⟨l1, f1⟩ => ?_))
  have c1 : Cs m1 := hC.of (fun r hr h => f1.v r hr (by omega)) fun e _ => f1.w _ id
  refine T.mono (norm_ok c1) fun m2 ⟨l2, f2⟩ => ?_
  have c2 : Cs m2 := c1.of (fun r hr h => f2.v r hr (by omega)) fun e _ => f2.w _ id
  have hx : ∀ e < 2, ∀ k < 9, limF m.sl (fe f₁ f₂ e) k < 2 ^ 61 := fun e he k hk => by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact limF_lt hf₁ hs₁.lt hk
    · exact limF_lt hf₂ hs₂.lt hk
  refine T.mono (split_ok (y := pY m.sl f₁ f₂) c2 (fun t ht e he => ?_) fun t ht e he => ?_) fun m3 ⟨l3, f3⟩ => ⟨l3, ?_⟩
  · rw [l2 t ht e he]
    exact cz_congr (fun k hk => l1 k hk e he) ht
  · have := cz58_lt (hx e he) ht; simp only [pY]; omega
  · exact ((f1.mono (P' := fun x => x < 19) (fun _ h => by omega) fun _ h => h).trans f2
      (fun _ h => h) fun _ h => h).trans f3 (fun _ h => by omega) fun _ h => h

end VG.Proof.Fe58.AArch64.Neon
