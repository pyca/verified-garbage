module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Finish
public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Products
public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Prep
import VerifiedGarbage.Proof.Curve448.AArch64.Neon.Lanes
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The P-521 kernel after its operands

Untrusted: everything here is checked by Lean. From operands in limbs of 29 bits in `v0`–`v8` (and, for a product, the
left operand's copies in the scratch), `sqrRest` and `mulRest` leave in the slots the limbs `fin` of the columns of
the square or the product, and the arithmetic of their values.
-/
-- separate module: built in parallel with the scalar proofs (`P521`), which `Dbl` also imports.

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64
open VG.Proof.Curve448.AArch64.Neon (toNat_vword toNat_vdword vdword_words vword_lo)

variable {b : Area}

/-! ## Words and doublewords -/

theorem vword_dw (x : BitVec 128) (j : Nat) :
    (vword x j).toNat = (vdword x (j / 2)).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · rw [vword_lo, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · have h := vdword_words x k
    have := (vword x (2 * k)).isLt
    have := (vword x (2 * k + 1)).isLt
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, h, Nat.mul_one]
    omega

theorem wv_of_dw {m m' : M} {r r' j j' : Nat} (h : vdword (m'.v (V r)) (j / 2) = vdword (m.v (V r')) (j' / 2))
    (hj : j % 2 = j' % 2) : wv m' r j = wv m r' j' := by
  rw [wv, wv, vword_dw, vword_dw, h, hj]

theorem vat_put2 (m : M) (w : Nat) (x y : BitVec 64) : vat ((m.put w x).put (w + 1) y) w = ofVDwords x y := by
  simp only [vat, put_w_other _ (show w ≠ w + 1 by omega), put_w_same _ rfl]

theorem vat_put2_ne (m : M) {w w' : Nat} (x y : BitVec 64) (h : w + 2 ≤ w' ∨ w' + 2 ≤ w) :
    vat ((m.put w' x).put (w' + 1) y) w = vat m w := by
  simp only [vat, put_w_other _ (show w ≠ w' + 1 by omega), put_w_other _ (show w ≠ w' by omega),
    put_w_other _ (show w + 1 ≠ w' + 1 by omega), put_w_other _ (show w + 1 ≠ w' by omega)]

theorem vat_setV (m : M) (d : VReg) (x : BitVec 128) (w : Nat) : vat (m.setV d x) w = vat m w := rfl

theorem Fv.copy {P W : Nat → Prop} (m : M) {d w : Nat} (hd : d < 32) (hP : P d) (hw : W w) (hw' : W (w + 1))
    (z : BitVec 128) (x y : BitVec 64) : Fv P W m (((m.setV (V d) z).put w x).put (w + 1) y) :=
  ((Fv.setV m hd hP z).trans (Fv.put _ hw x) (fun _ h => h) fun _ h => h).trans (Fv.put _ hw' y) (fun _ h => h) fun _ h => h

/-- A copy of vector `i` shifted left by `sh` in each word, stored at word `w`. -/
theorem T.copy {is : List Instr} {Q : M → Prop} {m : M} (h0 : m.g .x0 = b.base) (d i : Nat) {sh o w : Nat} (hs : sh < 32)
    (ho : o = 8 * w) (hw : w % 2 = 0) (hn : w + 1 < b.n)
    (k : ∀ z, (∀ j < 4, (vword z j).toNat = wv m i j * 2 ^ sh % 2 ^ 32) →
      T b (.block is) (((m.setV (V d) z).put w (vdword z 0)).put (w + 1) (vdword z 1)) Q) :
    T b (.block (vo (.shift .shl .s4 (V d) (V i) sh) :: stq d o :: is)) m Q :=
  T.ex (ex_shl4 m d i hs) fun z hz => T.cons (ex_stq (m := m.setV (V d) z) h0 d ho hw hn) (by rw [v_setV_self]; exact k z hz)

/-! ## Operands -/

/-- The operands `A` in `v0`–`v8`: vector `t` holds limb `2t` of operation `e + 1` in word `e`, and limb `2t + 1` in
word `2 + e`. -/
def Ops (A : Nat → Nat → Nat) (m : M) : Prop := ∀ t < 9, ∀ e < 2, wv m t e = A e (2 * t) ∧ wv m t (2 + e) = A e (2 * t + 1)

theorem Ops.of {A : Nat → Nat → Nat} {m m' : M} (h : Ops A m) (hv : ∀ r < 9, m'.v (V r) = m.v (V r)) : Ops A m' :=
  fun t ht e he => by simp only [wv, hv t ht]; exact h t ht e he

theorem Ops.aw_eq {A : Nat → Nat → Nat} {m : M} (h : Ops A m) {i j : Nat} (hi : i < 9) (hj : j < 4) : wv m i j = aw A i j := by
  unfold Neon.aw
  split
  · exact (h i hi j ‹_›).1
  · have := (h i hi (j - 2) (by omega)).2
    rwa [show 2 + (j - 2) = j by omega] at this

theorem aw_le {A : Nat → Nat → Nat} (h : ∀ e < 2, ∀ q < 18, A e q ≤ 2 ^ 29) {i j : Nat} (hi : i < 9) (hj : j < 4) :
    aw A i j ≤ 2 ^ 29 := by
  unfold aw
  split
  · exact h _ (by omega) _ (by omega)
  · exact h _ (by omega) _ (by omega)

/-- The right operand shifted by one limb. -/
theorem shifted_ok {B : Nat → Nat → Nat} {m : M} (hB : Ops B m) :
    T b (.block shifted) m fun m' => RightOk B m' ∧ Ops B m' ∧ Fv (fun x => 9 ≤ x ∧ x < 18) (fun _ => False) m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ j < u, vdword (m'.v (V (9 + j))) 0 = vdword (m.v (V ((j + 8) % 9))) 1 ∧
      vdword (m'.v (V (9 + j))) 1 = vdword (m.v (V j)) 0) ∧ Fv (fun x => 9 ≤ x ∧ x < 18) (fun _ => False) m m'
  refine T.mono (T.rangeMap (b := b) (I := I) (m := m) (code := fun m => vo (.ext (V (9 + m)) (V ((m + 8) % 9)) (V m) 8)) 9
    ⟨fun _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => ?_) fun m' ⟨l, f⟩ => ?_
  · refine T.ex (ex_ext m1 (9 + u) ((u + 8) % 9) u) fun z ⟨p0, p1⟩ => T.nil ⟨fun j hj => ?_,
      f1.trans (Fv.setV (P := fun x => 9 ≤ x ∧ x < 18) _ (d := 9 + u) (by omega) ⟨by omega, by omega⟩ z) (fun _ h => h)
        fun _ h => h⟩
    by_cases hju : j = u
    · subst hju
      rw [v_setV_self, p0, p1, f1.v _ (by omega) (by omega), f1.v _ (by omega) (by omega)]
      exact ⟨rfl, rfl⟩
    · rw [v_setV_ne _ (by omega) (by omega) (by omega)]
      exact l1 j (by omega)
  · have o : Ops B m' := hB.of fun r hr => f.v r (by omega) (by omega)
    refine ⟨fun q hq hi e he => ?_, o, f⟩
    cases hi
    · simp only [rv, hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split
      · have := (o (q / 2) (by omega) e he).1
        rwa [show 2 * (q / 2) = q by omega] at this
      · have hl := l ((q + 1) / 2 % 9) (by omega)
        rw [wv_of_dw (m := m) (r' := ((q + 1) / 2 % 9 + 8) % 9) (j' := 2 + e)
          (by rw [show e / 2 = 0 by omega, show (2 + e) / 2 = 1 by omega]; exact hl.1) (by omega),
          show ((q + 1) / 2 % 9 + 8) % 9 = q / 2 by omega, (hB (q / 2) (by omega) e he).2, show 2 * (q / 2) + 1 = q by omega]
    · simp only [rv, hp, ↓reduceIte]
      split
      · have := (o (q / 2) (by omega) e he).2
        rwa [show 2 * (q / 2) + 1 = q by omega] at this
      · rw [wv_of_dw (m := m) (r' := q / 2) (j' := e)
          (by rw [show (2 + e) / 2 = 1 by omega, show e / 2 = 0 by omega]; exact (l (q / 2) (by omega)).2) (by omega),
          (hB (q / 2) (by omega) e he).1, show 2 * (q / 2) = q by omega]

theorem fin_congr {x x' : Nat → Nat} (h : ∀ k < 18, x k = x' k) {i : Nat} (hi : i < 9) : fin x i = fin x' i := by
  have h1 : ∀ k < 18, cz x 18 29 k = cz x' 18 29 k := fun k hk => cz_congr h hk
  unfold fin
  rw [cz_congr h1 (show 2 * i < 18 by omega), cz_congr h1 (show 2 * i + 1 < 18 by omega)]

/-! ## Squares -/

theorem term_facts {p q c : Nat} (hp : p < 18) (hq : q < 18) (hc : c = 1 ∨ c = 2) :
    (term p q c).p < 18 ∧ (term p q c).q < 18 ∧ ((term p q c).p / 2, (term p q c).c) ∈ keys ∧
      ((term p q c).c = 1 ∨ (term p q c).c = 2 ∨ (term p q c).c = 4) := by
  have hk : ∀ i < 9, ∀ c, c = 1 ∨ c = 2 ∨ c = 4 → (i, c) ∈ keys := fun i hi c hc => by
    simp only [keys, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    exact ⟨i, hi, by omega⟩
  unfold term
  split <;> dsimp only <;> exact ⟨hp, hq, hk _ (by omega) _ (by omega), by omega⟩

theorem sq_facts : ∀ t ∈ sqTerms, t.p < 18 ∧ t.q < 18 ∧ (t.p / 2, t.c) ∈ keys ∧ (t.c = 1 ∨ t.c = 2 ∨ t.c = 4) := by
  intro t ht
  simp only [sqTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, j, hj, rfl⟩ := ht
  exact term_facts hp (by omega) (by split <;> omega)

theorem sq_cov : ∀ k < 18, ∃ t ∈ sqTerms, t.col = k := fun k hk =>
  ⟨term 0 k (if k = 0 then 1 else 2), by
    simp only [sqTerms, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨0, by decide, k, by omega, by rw [Nat.zero_add]⟩, by unfold term; simp only [Nat.zero_add, hk, ↓reduceIte]⟩

/-- The words of the copies of the operands, twice and four times. -/
abbrev cpW : Nat → Prop := fun w => SL / 8 + 18 ≤ w ∧ w < SL / 8 + 54

theorem sqcopy_ok {A : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (hn : SC / 8 ≤ b.n) (hA : Ops A m)
    (hAl : ∀ e < 2, ∀ q < 18, A e q ≤ 2 ^ 29) :
    T b (.block ((List.range 9).flatMap fun i =>
        [vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i), vo (.shift .shl .s4 (V 28) (V i) 2),
          stq 28 (SL + 288 + 16 * i)])) m fun m' =>
      (∀ i < 9, ∀ j < 4, (vword (vat m' (SL / 8 + 18 + 2 * i)) j).toNat = 2 * aw A i j ∧
        (vword (vat m' (SL / 8 + 36 + 2 * i)) j).toNat = 4 * aw A i j) ∧
        Fv (fun r => r = 27 ∨ r = 28) cpW m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ i < u, ∀ j < 4, (vword (vat m' (SL / 8 + 18 + 2 * i)) j).toNat = 2 * aw A i j ∧
        (vword (vat m' (SL / 8 + 36 + 2 * i)) j).toNat = 4 * aw A i j) ∧ Fv (fun r => r = 27 ∨ r = 28) cpW m m'
  refine T.mono (T.range (b := b) (I := I) (m := m) (code := fun i =>
      [vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i), vo (.shift .shl .s4 (V 28) (V i) 2),
        stq 28 (SL + 288 + 16 * i)]) 9 ⟨fun _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => ?_)
    fun m' ⟨l, f⟩ => ⟨l, f⟩
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  have hS : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  have v1 : m1.v (V u) = m.v (V u) := f1.v u (by omega) (by omega)
  refine T.copy g1 27 u (w := SL / 8 + 18 + 2 * u) (by decide) (by unfold SL; omega) (by omega) (by omega) fun z1 h1 => ?_
  refine T.copy (m := ((m1.setV (V 27) z1).put _ _).put _ _) g1 28 u (w := SL / 8 + 36 + 2 * u) (by decide)
    (by unfold SL; omega) (by omega) (by omega) fun z2 h2 => T.nil ⟨fun i hi j hj => ?_, ?_⟩
  · have a := Ops.aw_eq hA (i := i) (by omega) hj
    have al := aw_le hAl (i := i) (by omega) hj
    by_cases hiu : i = u
    · subst hiu
      simp (disch := omega) only [vat_put2_ne, vat_setV, vat_put2, ofVDwords_vdword]
      rw [h1 j hj, h2 j hj]
      simp only [wv, put_v, v_setV_ne _ (by decide : 27 < 32) (show i < 32 by omega) (show i ≠ 27 by omega), v1]
      rw [← wv, a]
      constructor <;> omega
    · simp (disch := omega) only [vat_put2_ne, vat_setV]
      exact l1 i (by omega) j hj
  · exact (f1.trans (Fv.copy (P := fun r => r = 27 ∨ r = 28) (W := cpW) _ (by decide) (Or.inl rfl) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ _ _ _) (fun _ h => h) fun _ h => h).trans
      (Fv.copy (P := fun r => r = 27 ∨ r = 28) (W := cpW) _ (by decide) (Or.inr rfl) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ _ _ _) (fun _ h => h) fun _ h => h

/-- The words the kernel's scratch and results take. -/
abbrev rsW (o₁ o₂ : Nat) : Nat → Prop := fun w => SL / 8 ≤ w ∧ w < SC / 8 + 18 ∨ stW o₁ o₂ w

/-- After `prep`: the square of the operands `A`. -/
theorem sqrRest_ok {A : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1)
    (hn : SC / 8 + 18 ≤ b.n) (hA : Ops A m) (hAl : ∀ e < 2, ∀ q < 18, A e q ≤ 2 ^ 29) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (sqrRest o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => csum A A 0 sqTerms k % 2 ^ 64) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => csum A A 1 sqTerms k % 2 ^ 64) i) ∧
        Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  have hS : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [sqrRest, List.append_assoc, List.append_assoc]
  refine T.app (T.mono (sqcopy_ok h0 (by omega) hA hAl) fun m1 ⟨l1, f1⟩ => ?_)
  have a1 : Ops A m1 := hA.of fun r hr => f1.v r (by omega) (by omega)
  refine T.app (T.mono (shifted_ok a1) fun m2 ⟨r2, a2, f2⟩ => ?_)
  have g2 : m2.g .x0 = b.base := by rw [f2.g, f1.g]; exact h0
  have w2 : ∀ w, vat m2 w = vat m1 w := fun w => by simp only [vat, f2.w w id, f2.w (w + 1) id]
  refine T.app (T.mono (products_ok (A := A) g2 hn r2 (fun t ht => ?_) (fun t ht off hoff => ?_)
    (fun t ht => ⟨(sq_facts t ht).1, (sq_facts t ht).2.1, (sq_facts t ht).2.2.1⟩) sq_cov) fun m3 ⟨l3, f3⟩ => ?_)
  · have ⟨hp, _, _, hc⟩ := sq_facts t ht
    have hi : t.p / 2 < 9 := by omega
    rcases hc with hc | hc | hc <;> simp only [LeftAt, hc, ↓reduceIte, show (2 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide]
    · exact ⟨hi, fun j hj => by rw [a2.aw_eq hi hj, Nat.one_mul]⟩
    · refine ⟨by unfold SL; omega, by unfold SL; omega, fun j hj => ?_⟩
      rw [show (SL + 144 + 16 * (t.p / 2)) / 8 = SL / 8 + 18 + 2 * (t.p / 2) by unfold SL; omega, w2]
      exact (l1 _ hi j hj).1
    · refine ⟨by unfold SL; omega, by unfold SL; omega, fun j hj => ?_⟩
      rw [show (SL + 288 + 16 * (t.p / 2)) / 8 = SL / 8 + 36 + 2 * (t.p / 2) by unfold SL; omega, w2]
      exact (l1 _ hi j hj).2
  · have ⟨hp, _, _, hc⟩ := sq_facts t ht
    rcases hc with hc | hc | hc <;> simp only [hc, ↓reduceIte, show (2 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, reduceCtorEq, Option.some.injEq] at hoff <;>
      (subst hoff; unfold SC SL; omega)
  have g3 : m3.g .x0 = b.base := by rw [f3.g]; exact g2
  have h31' : ∀ e < 2, lv m3 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (f3.v 31 (by decide) (by omega)), lv_eq (f2.v 31 (by decide) (by omega)), lv_eq (f1.v 31 (by decide) (by omega))]
    exact h31 e he
  refine T.mono (finish_ok g3 h31' he₁ he₂ hne hn₁ hn₂) fun m4 ⟨l4, f4⟩ => ⟨fun i hi => ?_, ?_⟩
  · rw [(l4 i hi).1, (l4 i hi).2, fin_congr (fun k hk => l3 k hk 0 (by decide)) hi, fin_congr (fun k hk => l3 k hk 1 (by decide)) hi]
    exact ⟨rfl, rfl⟩
  · exact (((f1.mono (P' := fun r => r ≤ 28) (W' := rsW o₁ o₂) (fun _ h => by omega) fun _ h => Or.inl (by omega)).trans f2
      (fun _ h => by omega) fun _ h => h.elim).trans f3 (fun _ h => by omega) fun _ h => Or.inl (by omega)).trans f4
      (fun _ h => h) fun _ h => Or.inr h

/-! ## Products -/

theorem mul_facts : ∀ t ∈ mulTerms, t.p < 18 ∧ t.q < 18 ∧ (t.p / 2, t.c) ∈ keys ∧ (t.c = 1 ∨ t.c = 2) := by
  intro t ht
  simp only [mulTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  have ⟨a, b, c, _⟩ := term_facts hp hq (Or.inl rfl)
  exact ⟨a, b, c, by unfold term; split <;> dsimp only <;> omega⟩

theorem mul_cov : ∀ k < 18, ∃ t ∈ mulTerms, t.col = k := fun k hk =>
  ⟨term k 0 1, by
    simp only [mulTerms, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, hk, 0, by decide, rfl⟩, by unfold term; simp only [Nat.add_zero, hk, ↓reduceIte]⟩

/-- The left operands `A` at `SL`, and twice them at `SL + 144`. -/
def LCopy (A : Nat → Nat → Nat) (m : M) : Prop :=
  ∀ i < 9, ∀ j < 4, (vword (vat m (SL / 8 + 2 * i)) j).toNat = aw A i j ∧
    (vword (vat m (SL / 8 + 18 + 2 * i)) j).toNat = 2 * aw A i j

/-- The words of the left operands' copies. -/
abbrev lcW : Nat → Prop := fun w => SL / 8 ≤ w ∧ w < SL / 8 + 36

theorem vat_eq {m m' : M} {w : Nat} (h1 : m'.w w = m.w w) (h2 : m'.w (w + 1) = m.w (w + 1)) : vat m' w = vat m w := by
  simp only [vat, h1, h2]

theorem LCopy.of {A : Nat → Nat → Nat} {m m' : M} (h : LCopy A m) (hw : ∀ w, lcW w → m'.w w = m.w w) : LCopy A m' :=
  fun i hi j hj => by
    rw [vat_eq (hw _ ⟨by omega, by omega⟩) (hw _ ⟨by omega, by omega⟩), vat_eq (hw _ ⟨by omega, by omega⟩) (hw _ ⟨by omega, by omega⟩)]
    exact h i hi j hj

theorem mulcopy_ok {A : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (hn : SC / 8 ≤ b.n) (hA : Ops A m)
    (hAl : ∀ e < 2, ∀ q < 18, A e q ≤ 2 ^ 29) :
    T b (.block ((List.range 9).flatMap fun i =>
        [stq i (SL + 16 * i), vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i)])) m fun m' =>
      LCopy A m' ∧ Fv (fun r => r = 27) lcW m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ i < u, ∀ j < 4, (vword (vat m' (SL / 8 + 2 * i)) j).toNat = aw A i j ∧
      (vword (vat m' (SL / 8 + 18 + 2 * i)) j).toNat = 2 * aw A i j) ∧ Fv (fun r => r = 27) lcW m m'
  refine T.mono (T.range (b := b) (I := I) (m := m) (code := fun i =>
      [stq i (SL + 16 * i), vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i)]) 9
    ⟨fun _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => ?_) fun m' ⟨l, f⟩ => ⟨l, f⟩
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  have hS : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  have v1 : m1.v (V u) = m.v (V u) := f1.v u (by omega) (by omega)
  refine T.cons (ex_stq g1 u (w := SL / 8 + 2 * u) (by unfold SL; omega) (by omega) (by omega)) ?_
  refine T.copy (m := (m1.put _ _).put _ _) g1 27 u (w := SL / 8 + 18 + 2 * u) (by decide) (by unfold SL; omega) (by omega)
    (by omega) fun z h1 => T.nil ⟨fun i hi j hj => ?_, ?_⟩
  · have a := Ops.aw_eq hA (i := i) (by omega) hj
    have al := aw_le hAl (i := i) (by omega) hj
    by_cases hiu : i = u
    · subst hiu
      simp (disch := omega) only [vat_put2_ne, vat_setV, vat_put2, ofVDwords_vdword]
      rw [h1 j hj]
      simp only [wv, put_v, v1]
      rw [← wv, a]
      constructor <;> omega
    · simp (disch := omega) only [vat_put2_ne, vat_setV]
      exact l1 i (by omega) j hj
  · exact ((f1.trans (Fv.put (P := fun r => r = 27) (W := lcW) _ ⟨by omega, by omega⟩ _) (fun _ h => h) fun _ h => h).trans
      (Fv.put (P := fun r => r = 27) (W := lcW) _ ⟨by omega, by omega⟩ _) (fun _ h => h) fun _ h => h).trans
      (Fv.copy (P := fun r => r = 27) (W := lcW) _ (by decide) rfl ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ _ _ _)
      (fun _ h => h) fun _ h => h

/-- The scratch words that a product's code writes. -/
abbrev scW : Nat → Prop := fun w => SL / 8 ≤ w ∧ w < SC / 8 + 18

/-- After `mulPrep`: the product of the left operands `A`, copied in the scratch, and the right ones `B`, its limbs in the
registers `C (2 t)`. -/
theorem core_ok {A B : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1)
    (hn : SC / 8 + 18 ≤ b.n) (hB : Ops B m) (hA : LCopy A m) :
    T b (.block mulCore) m fun m' =>
      (∀ i < 9, ∀ e < 2, lv m' (C (2 * i)) e = fin (fun k => csum A B e mulTerms k % 2 ^ 64) i) ∧ Fv (fun r => r ≤ 28) scW m m' := by
  have hS : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [mulCore]
  simp only [List.append_assoc]
  refine T.app (T.mono (shifted_ok hB) fun m2 ⟨r2, _, f2⟩ => ?_)
  have g2 : m2.g .x0 = b.base := by rw [f2.g]; exact h0
  have w2 : ∀ w, vat m2 w = vat m w := fun w => by simp only [vat, f2.w w id, f2.w (w + 1) id]
  refine T.app (T.mono (products_ok (A := A) g2 hn r2 (fun t ht => ?_) (fun t ht off hoff => ?_)
    (fun t ht => ⟨(mul_facts t ht).1, (mul_facts t ht).2.1, (mul_facts t ht).2.2.1⟩) mul_cov) fun m3 ⟨l3, f3⟩ => ?_)
  · have ⟨hp, _, _, hc⟩ := mul_facts t ht
    have hi : t.p / 2 < 9 := by omega
    rcases hc with hc | hc <;> simp only [LeftAt, hc, ↓reduceIte, show (2 : Nat) ≠ 1 by decide]
    · refine ⟨by unfold SL; omega, by unfold SL; omega, fun j hj => ?_⟩
      rw [show (SL + 0 + 16 * (t.p / 2)) / 8 = SL / 8 + 2 * (t.p / 2) by unfold SL; omega, w2, Nat.one_mul]
      exact (hA _ hi j hj).1
    · refine ⟨by unfold SL; omega, by unfold SL; omega, fun j hj => ?_⟩
      rw [show (SL + 144 + 16 * (t.p / 2)) / 8 = SL / 8 + 18 + 2 * (t.p / 2) by unfold SL; omega, w2]
      exact (hA _ hi j hj).2
  · have ⟨hp, _, _, hc⟩ := mul_facts t ht
    rcases hc with hc | hc <;> simp only [hc, ↓reduceIte, show (2 : Nat) ≠ 1 by decide, Option.some.injEq] at hoff <;>
      (subst hoff; unfold SC SL; omega)
  have h31' : ∀ e < 2, lv m3 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (f3.v 31 (by decide) (by omega)), lv_eq (f2.v 31 (by decide) (by omega))]
    exact h31 e he
  refine T.app (T.mono (carry_ok h31') fun m4 ⟨c4, f4⟩ => ?_)
  have h31'' : ∀ e < 2, lv m4 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (f4.v 31 (by decide) fun h => absurd (cW_C h) (by decide))]; exact h31' e he
  refine T.app (T.mono (carry_ok h31'') fun m5 ⟨c5, f5⟩ => ?_)
  refine T.mono pack_ok fun m6 ⟨c6, f6⟩ => ⟨fun i hi e he => ?_, ?_⟩
  · have q : ∀ k < 18, lv m5 (C k) e = cz (cz (fun k => lv m3 (C k) e) 18 29) 18 29 k := fun k hk => by
      rw [c5 k hk e he]; exact cz_congr (fun i hi => c4 i hi e he) hk
    rw [← fin_congr (x := fun k => lv m3 (C k) e) (fun k hk => l3 k hk e he) hi, c6 i hi e he, q _ (by omega), q _ (by omega)]
    rfl
  · exact ((((f2.mono (P' := fun r => r ≤ 28) (W' := scW) (fun _ h => by omega) fun _ h => h.elim).trans f3
      (fun _ h => by omega) fun _ h => by omega).trans f4 (fun _ h => by have := cW_C h; omega) fun _ h => h.elim).trans f5
      (fun _ h => by have := cW_C h; omega) fun _ h => h.elim).trans f6 (fun _ h => by omega) fun _ h => h.elim

/-- After `mulPrep`: the product of the left operands `A`, copied in the scratch, and the right ones `B`. -/
theorem mulRest_ok {A B : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1)
    (hn : SC / 8 + 18 ≤ b.n) (hB : Ops B m) (hA : LCopy A m) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (mulRest o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => csum A B 0 mulTerms k % 2 ^ 64) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => csum A B 1 mulTerms k % 2 ^ 64) i) ∧
        Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  rw [mulRest]
  refine T.app (T.mono (core_ok h0 h31 hn hB hA) fun m1 ⟨l1, f1⟩ => ?_)
  refine T.mono (store_ok (by rw [f1.g]; exact h0) he₁ he₂ hne hn₁ hn₂) fun m2 ⟨c2, f2⟩ =>
    ⟨fun i hi => ⟨(c2 i hi).1.trans (l1 i hi 0 (by decide)), (c2 i hi).2.trans (l1 i hi 1 (by decide))⟩, ?_⟩
  exact (f1.mono (W' := rsW o₁ o₂) (fun _ h => h) fun _ h => .inl h).trans f2 (fun _ h => by omega) fun _ h => .inr h

/-! ## From the slots -/

/-- Limb `q` of an operand in limbs of 29 bits, from its limbs `y` of 58. -/
def hv (y : Nat → Nat → Nat) (e q : Nat) : Nat := if q % 2 = 0 then y e (q / 2) % 2 ^ 29 else y e (q / 2) / 2 ^ 29

theorem Ops.ofPrep {y : Nat → Nat → Nat} {m : M}
    (h : ∀ t < 9, ∀ e < 2, wv m t e = y e t % 2 ^ 29 ∧ wv m t (2 + e) = y e t / 2 ^ 29) : Ops (hv y) m :=
  fun t ht e he => by
    have he' : hv y e (2 * t) = y e t % 2 ^ 29 := by unfold hv; split <;> [rw [show 2 * t / 2 = t by omega]; omega]
    have ho : hv y e (2 * t + 1) = y e t / 2 ^ 29 := by unfold hv; split <;> [omega; rw [show (2 * t + 1) / 2 = t by omega]]
    rw [he', ho]
    exact h t ht e he

theorem hv_le {y : Nat → Nat → Nat} (h : ∀ e < 2, ∀ t < 9, y e t < 2 ^ 58 + 16) : ∀ e < 2, ∀ q < 18, hv y e q ≤ 2 ^ 29 :=
  fun e he q hq => by
    have := h e he (q / 2) (by omega)
    unfold hv
    split <;> omega

theorem SlotOk.of {f : Fo} {m m' : M} (h : SlotOk b m f) (hw : ∀ n ∈ rdF f, ∀ i < 9, m'.w (9 * n + i) = m.w (9 * n + i)) :
    SlotOk b m' f :=
  ⟨fun n hn i hi => by simp only [M.sl, M.l, hw n hn i hi]; exact h.lt n hn i hi, h.rg⟩

theorem pY_lt {l : Nat → Nat → Nat} {f₁ f₂ : Fo} (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true)
    (h₁ : ∀ n ∈ rdF f₁, ∀ i < 9, l n i < 2 ^ 59) (h₂ : ∀ n ∈ rdF f₂, ∀ i < 9, l n i < 2 ^ 59) :
    ∀ e < 2, ∀ t < 9, pY l f₁ f₂ e t < 2 ^ 58 + 16 := fun e he t ht => by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · exact cz58_lt (fun k hk => limF_lt hf₁ h₁ hk) ht
  · exact cz58_lt (fun k hk => limF_lt hf₂ h₂ hk) ht

/-- Two squares: `f₁²` into slot `o₁`, `f₂²` into `o₂`, as `fin` of their columns. -/
theorem sqr2_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (sqr2 f₁ f₂ o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl f₁ f₂)) 0 sqTerms k % 2 ^ 64) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl f₁ f₂)) 1 sqTerms k % 2 ^ 64) i) ∧
        Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  have hS : SB / 8 = 216 := rfl
  have hSC : SC / 8 = 198 := rfl
  refine T.app (T.mono (prep_ok h0 hC (by omega) hf₁ hf₂ hs₁ hs₂) fun m1 ⟨l1, f1⟩ => ?_)
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  have h31 : ∀ e < 2, lv m1 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (f1.v 31 (by decide) (by omega))]; exact hC.m31 e he
  refine T.mono (sqrRest_ok g1 h31 (by omega) (Ops.ofPrep l1) (hv_le (pY_lt hf₁ hf₂ hs₁.lt hs₂.lt)) he₁ he₂ hne hn₁ hn₂)
    fun m2 ⟨l2, f2⟩ => ⟨l2, (f1.mono (P' := fun r => r ≤ 28) (W' := rsW o₁ o₂) (fun _ h => by omega) fun _ h => h.elim).trans f2
      (fun _ h => h) fun _ h => h⟩

/-- The operands of two products: the left ones `f₁` and `f₂`, copied in the scratch, and the right ones `g₁` and `g₂`. -/
theorem mulPrep_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) :
    T b (.block (mulPrep f₁ g₁ f₂ g₂)) m fun m' => m'.g .x0 = b.base ∧ (∀ e < 2, lv m' 31 e = 2 ^ 29 - 1) ∧
      Ops (hv (pY m.sl g₁ g₂)) m' ∧ LCopy (hv (pY m.sl f₁ f₂)) m' ∧ Fv (fun r => r ≤ 28) scW m m' := by
  have hS : SB / 8 = 216 := rfl
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [mulPrep, List.append_assoc]
  refine T.app (T.mono (prep_ok h0 hC (by omega) hf₁ hf₂ hs₁ hs₂) fun m1 ⟨l1, f1⟩ => ?_)
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  refine T.app (T.mono (mulcopy_ok g1 (by omega) (Ops.ofPrep l1) (hv_le (pY_lt hf₁ hf₂ hs₁.lt hs₂.lt))) fun m2 ⟨c2, f2⟩ => ?_)
  have g2 : m2.g .x0 = b.base := by rw [f2.g]; exact g1
  have hC2 : Cs m2 := hC.of (fun r hr h => by rw [f2.v r hr (by omega), f1.v r hr (by omega)])
    fun e he => by rw [f2.w _ (fun h => by obtain ⟨_, _⟩ := h; omega), f1.w _ id]
  have hsl : ∀ n ∈ rdF g₁ ++ rdF g₂, ∀ i < 9, m2.w (9 * n + i) = m.w (9 * n + i) := fun n hn i hi => by
    have := List.mem_append.mp hn
    rw [f2.w _ (by rcases this with h | h <;> [have := hl₁ n h; have := hl₂ n h] <;> omega), f1.w _ id]
  refine T.mono (prep_ok g2 hC2 (by omega) hg₁ hg₂ (ht₁.of fun n h => hsl n (List.mem_append_left _ h))
    (ht₂.of fun n h => hsl n (List.mem_append_right _ h))) fun m3 ⟨l3, f3⟩ => ⟨by rw [f3.g]; exact g2, fun e he => ?_, ?_, c2.of fun w hw => f3.w w id, ?_⟩
  · rw [lv_eq (f3.v 31 (by decide) (by omega)), lv_eq (f2.v 31 (by decide) (by omega)), lv_eq (f1.v 31 (by decide) (by omega))]
    exact hC.m31 e he
  · have eg : ∀ e < 2, ∀ t < 9, pY m2.sl g₁ g₂ e t = pY m.sl g₁ g₂ e t := fun e he t ht => by
      refine cz_congr (fun i hi => limF_congr (fun n hn i hi => ?_) i hi) ht
      have hn' : n ∈ rdF g₁ ++ rdF g₂ := by
        rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
        · exact List.mem_append_left _ hn
        · exact List.mem_append_right _ hn
      simp only [M.sl, M.l, hsl n hn' i hi]
    exact Ops.ofPrep (y := pY m.sl g₁ g₂) fun t ht e he => by rw [← eg e he t ht]; exact l3 t ht e he
  · exact ((f1.mono (P' := fun r => r ≤ 28) (W' := scW) (fun _ h => by omega) fun _ h => h.elim).trans f2
      (fun _ h => by omega) fun _ h => by simp only [scW, lcW] at h ⊢; omega).trans f3 (fun _ h => by omega) fun _ h => h.elim

/-- Two products: `f₁ g₁` into slot `o₁`, `f₂ g₂` into `o₂`, as `fin` of their columns. -/
theorem mul2_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (mul2 f₁ g₁ f₂ g₂ o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 0 mulTerms k % 2 ^ 64) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 1 mulTerms k % 2 ^ 64) i) ∧
        Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  have hS : SB / 8 = 216 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [mul2]
  refine T.app (T.mono (mulPrep_ok h0 hC hn hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hl₁ hl₂) fun m3 ⟨g3, h31, hB3, hA3, f3⟩ => ?_)
  refine T.mono (mulRest_ok g3 h31 (by omega) hB3 hA3 he₁ he₂ hne hn₁ hn₂) fun m4 ⟨l4, f4⟩ => ⟨l4, ?_⟩
  exact (f3.mono (W' := rsW o₁ o₂) (fun _ h => h) fun _ h => .inl h).trans f4 (fun _ h => h) fun _ h => h

/-! ## The kernel's arithmetic

The values of the kernel's limbs: a carry pass keeps a value modulo `2⁵²² - 2`, a limb of 58 bits is two of 29, the
columns of a square or a product sum to it modulo `2⁵²² - 2`, and the limbs `fin` of the columns are under `2⁵⁹`.
-/

/-- The value of the `n` limbs `x` in radix `B`. -/
def pv (B : Nat) (x : Nat → Nat) (n : Nat) : Nat := sumN (fun k => x k * B ^ k) n

/-! ## Sums -/

theorem sumN_congrN {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, f i = g i) → sumN f n = sumN g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumN, sumN, sumN_congrN fun i hi => h i (by omega), h n (by omega)]

theorem sumN_first (f : Nat → Nat) : ∀ n, sumN f (n + 1) = f 0 + sumN (fun i => f (i + 1)) n
  | 0 => by simp only [sumN, Nat.zero_add, Nat.add_zero]
  | n + 1 => by rw [sumN, sumN_first f n, sumN]; omega

theorem sumN_cmul (c : Nat) (f : Nat → Nat) : ∀ n, c * sumN f n = sumN (fun i => c * f i) n
  | 0 => rfl
  | n + 1 => by rw [sumN, sumN, Nat.mul_add, sumN_cmul c f n]

theorem sumN_ex {Z : Nat} {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, ∃ k, f i + Z * k = g i) →
    ∃ K, sumN f n + Z * K = sumN g n
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    obtain ⟨K, hK⟩ := sumN_ex (n := n) fun i hi => h i (by omega)
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨K + k, by rw [sumN, sumN, ← hK, ← hk, Nat.mul_add]; omega⟩

theorem sumN_range (f : Nat → Nat) : ∀ n, ((List.range n).map f).sum = sumN f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sumN_range f n, sumN]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sumN_flat (g : Nat → List Term) (h : Term → Nat) :
    ∀ n, (((List.range n).flatMap g).map h).sum = sumN (fun p => ((g p).map h).sum) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, sumN_flat g h n, sumN]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem sumN_zero (n : Nat) : sumN (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih]

/-! ## Carries -/

theorem cz_part (x : Nat → Nat) {B : Nat} (hB : 0 < B) (j : Nat) (hj : 1 ≤ j) :
    sumN (fun k => (if k = 0 then x 0 % B else x k % B + x (k - 1) / B) * B ^ k) j + x (j - 1) / B * B ^ j =
      sumN (fun k => x k * B ^ k) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · have := Nat.mod_add_div (x 0) B
      simp only [sumN, ↓reduceIte, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.pow_one]
      grind
    have ih := ih hj'
    rw [sumN, sumN, ite_eq_right_of_eq_false _ _ (eq_false (show j ≠ 0 by omega)), Nat.add_sub_cancel, ← ih, Nat.pow_succ]
    have := Nat.mod_add_div (x j) B
    grind

/-- A carry pass keeps the value modulo `B ^ n - 2`. -/
theorem cz_val {x : Nat → Nat} {n s Z : Nat} (hn : 1 ≤ n) (hZ : Z + 2 = (2 ^ s) ^ n)
    (hx : ∀ k < n, x k / 2 ^ s * 2 + 2 ^ s ≤ 2 ^ 64) :
    pv (2 ^ s) (cz x n s) n + x (n - 1) / 2 ^ s * Z = pv (2 ^ s) x n := by
  have hB : 0 < 2 ^ s := Nat.two_pow_pos s
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h0 : cz x (n' + 1) s 0 = x 0 % 2 ^ s + x n' / 2 ^ s * 2 := by
    have := hx n' (by omega)
    have := Nat.mod_lt (x 0) hB
    simp only [cz, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.mod_eq_of_lt (show x n' / 2 ^ s * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hk : ∀ k < n', cz x (n' + 1) s (k + 1) = x (k + 1) % 2 ^ s + x k / 2 ^ s := fun k hk => by
    have := hx k (by omega)
    have := Nat.mod_lt (x (k + 1)) hB
    simp only [cz, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt (by omega)
  have hp := cz_part x hB (n' + 1) (by omega)
  rw [sumN_first, sumN_first (fun k => x k * (2 ^ s) ^ k)] at hp
  unfold pv
  rw [sumN_first, sumN_first (fun k => x k * (2 ^ s) ^ k), ← hp, h0,
    sumN_congrN (f := fun i => cz x (n' + 1) s (i + 1) * (2 ^ s) ^ (i + 1))
      (g := fun i => (if i + 1 = 0 then x 0 % 2 ^ s else x (i + 1) % 2 ^ s + x (i + 1 - 1) / 2 ^ s) * (2 ^ s) ^ (i + 1))
      fun i hi => by rw [hk i hi, ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero i)), Nat.add_sub_cancel],
    Nat.add_sub_cancel, ← hZ]
  simp only [↓reduceIte, Nat.pow_zero, Nat.mul_one]
  grind

theorem cz_le {x : Nat → Nat} {n s k : Nat} (hk : k < n) (hx : ∀ k < n, x k / 2 ^ s * 2 + 2 ^ s ≤ 2 ^ 64) {D : Nat}
    (hD : ∀ k < n, x k / 2 ^ s ≤ D) : cz x n s k < 2 ^ s + 2 * D := by
  have hB : 0 < 2 ^ s := Nat.two_pow_pos s
  unfold cz
  split
  · have := hx (n - 1) (by omega)
    have := hD (n - 1) (by omega)
    have := Nat.mod_lt (x 0) hB
    rw [Nat.mod_eq_of_lt (show x (n - 1) / 2 ^ s * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have := hx (k - 1) (by omega)
    have := hD (k - 1) (by omega)
    have := Nat.mod_lt (x k) hB
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Limbs of 58 bits as pairs of 29 -/

theorem pv_pairs (z : Nat → Nat) (B : Nat) : ∀ n, pv B z (2 * n) = pv (B ^ 2) (fun t => z (2 * t) + z (2 * t + 1) * B) n
  | 0 => rfl
  | n + 1 => by
    have ih := pv_pairs z B n
    unfold pv at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumN, sumN, sumN, ih, ← Nat.pow_mul, Nat.pow_succ]
    grind

theorem hv_even (y : Nat → Nat → Nat) (e t : Nat) : hv y e (2 * t) = y e t % 2 ^ 29 := by
  unfold hv
  split
  · rw [show 2 * t / 2 = t by omega]
  · omega

theorem hv_odd (y : Nat → Nat → Nat) (e t : Nat) : hv y e (2 * t + 1) = y e t / 2 ^ 29 := by
  unfold hv
  split
  · omega
  · rw [show (2 * t + 1) / 2 = t by omega]

theorem pv_hv (y : Nat → Nat → Nat) (e : Nat) : pv (2 ^ 29) (hv y e) 18 = pv (2 ^ 58) (y e) 9 := by
  rw [show (18 : Nat) = 2 * 9 from rfl, pv_pairs, show ((2 : Nat) ^ 29) ^ 2 = 2 ^ 58 by rw [← Nat.pow_mul]]
  unfold pv
  exact sumN_congrN fun t _ => by dsimp only; rw [hv_even, hv_odd, Nat.mod_add_div']

/-! ## Columns -/

theorem sumN_ite (v X c : Nat) : ∀ n, c < n → sumN (fun k => (if c = k then v else 0) * X ^ k) n = v * X ^ c
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rw [sumN]
    by_cases hc : c = n
    · subst hc
      rw [sumN_congrN (g := fun _ => 0) fun k hk => by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.zero_mul],
        sumN_zero, Nat.zero_add]
      simp only [↓reduceIte]
    · rw [sumN_ite v X c n (by omega), ite_eq_right_of_eq_false _ _ (eq_false hc), Nat.zero_mul, Nat.add_zero]

theorem csum_cons (A B : Nat → Nat → Nat) (e : Nat) (t : Term) (ts : List Term) (col : Nat) :
    csum A B e (t :: ts) col = (if t.col = col then tv A B e t else 0) + csum A B e ts col := by
  rw [show t :: ts = [t] ++ ts from rfl, csum_append, csum_single]

/-- The value of the columns: each term at its column. -/
theorem pv_csum (A B : Nat → Nat → Nat) (e X : Nat) :
    ∀ ts : List Term, (∀ t ∈ ts, t.col < 18) → pv X (csum A B e ts) 18 = (ts.map fun t => tv A B e t * X ^ t.col).sum
  | [], _ => by unfold pv; simp only [csum_nil, Nat.zero_mul]; exact sumN_zero 18
  | t :: ts, h => by
    have ih := pv_csum A B e X ts fun t ht => h t (List.mem_cons_of_mem _ ht)
    unfold pv at *
    simp only [csum_cons, Nat.add_mul]
    rw [sumN_add, sumN_ite _ _ _ 18 (h t List.mem_cons_self), ih, List.map_cons, List.sum_cons]

/-- A term's value, at its column, modulo `X ^ 18 - 2`. -/
theorem term_val (A B : Nat → Nat → Nat) (e p q c : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ k, tv A B e (term p q c) * X ^ (term p q c).col + Z * k = c * A e p * B e q * X ^ (p + q) := by
  unfold term
  split
  · exact ⟨0, by simp only [tv, Nat.mul_zero, Nat.add_zero]⟩
  · obtain ⟨s, hs⟩ : ∃ s, p + q = s + 18 := ⟨p + q - 18, by omega⟩
    refine ⟨c * A e p * B e q * X ^ s, ?_⟩
    simp only [tv, hs, Nat.add_sub_cancel, Nat.pow_add, ← hZ]
    grind

/-- The columns of a product. -/
theorem mul_ident (A B : Nat → Nat → Nat) (e : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ K, (mulTerms.map fun t => tv A B e t * X ^ t.col).sum + Z * K = pv X (A e) 18 * pv X (B e) 18 := by
  rw [mulTerms, sumN_flat]
  simp only [List.map_map, Function.comp_def, sumN_range]
  have r : pv X (A e) 18 * pv X (B e) 18 = sumN (fun p => sumN (fun q => A e p * X ^ p * (B e q * X ^ q)) 18) 18 := by
    unfold pv
    rw [Nat.mul_comm, sumN_cmul]
    exact sumN_congrN fun p _ => by rw [Nat.mul_comm, sumN_cmul]
  rw [r]
  refine sumN_ex fun p _ => sumN_ex fun q _ => ?_
  obtain ⟨k, hk⟩ := term_val A B e p q 1 hZ
  exact ⟨k, by rw [hk, Nat.one_mul, Nat.pow_add]; ac_rfl⟩

/-- The tail of an operand, from limb `p`. -/
abbrev tl (a : Nat → Nat) (X p : Nat) : Nat := sumN (fun j => a (p + j) * X ^ (p + j)) (18 - p)

theorem tl_succ (a : Nat → Nat) (X : Nat) {p : Nat} (hp : p < 18) : tl a X p = a p * X ^ p + tl a X (p + 1) := by
  simp only [tl]
  rw [show 18 - p = 18 - (p + 1) + 1 by omega, sumN_first, Nat.add_zero]
  exact congrArg _ (sumN_congrN fun i _ => by rw [show p + (i + 1) = p + 1 + i by omega])

/-- Row `p` of a square: its terms of limb `p` and limbs from `p`. -/
abbrev row (a : Nat → Nat) (X p : Nat) : Nat :=
  sumN (fun j => (if j = 0 then 1 else 2) * a p * a (p + j) * X ^ (p + (p + j))) (18 - p)

theorem row_eq (a : Nat → Nat) (X : Nat) {p : Nat} (hp : p < 18) :
    row a X p = a p * a p * X ^ (p + p) + 2 * (a p * X ^ p) * tl a X (p + 1) := by
  simp only [row, tl]
  rw [show 18 - p = 18 - (p + 1) + 1 by omega, sumN_first]
  simp only [↓reduceIte, Nat.add_zero, Nat.one_mul]
  rw [sumN_cmul]
  exact congrArg _ (sumN_congrN fun i _ => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero i)), show p + (i + 1) = p + 1 + i by omega, Nat.pow_add]
    ac_rfl)

theorem rows_sum (a : Nat → Nat) (X : Nat) : ∀ n ≤ 18, sumN (row a X) n + tl a X n * tl a X n = tl a X 0 * tl a X 0
  | 0, _ => by rw [sumN, Nat.zero_add]
  | n + 1, h => by
    have ih := rows_sum a X n (by omega)
    have e1 := tl_succ a X (show n < 18 by omega)
    have e2 := row_eq a X (show n < 18 by omega)
    rw [sumN, ← ih, e1, e2, Nat.pow_add]
    grind

/-- The columns of a square. -/
theorem sq_ident (A : Nat → Nat → Nat) (e : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ K, (sqTerms.map fun t => tv A A e t * X ^ t.col).sum + Z * K = pv X (A e) 18 * pv X (A e) 18 := by
  rw [sqTerms, sumN_flat]
  simp only [List.map_map, Function.comp_def, sumN_range]
  have r : pv X (A e) 18 * pv X (A e) 18 = sumN (row (A e) X) 18 := by
    have := rows_sum (A e) X 18 (Nat.le_refl _)
    have t18 : tl (A e) X 18 = 0 := rfl
    have t0 : tl (A e) X 0 = pv X (A e) 18 := by simp only [tl, pv, Nat.zero_add, Nat.sub_zero]
    rw [t18, Nat.mul_zero, Nat.add_zero, t0] at this
    exact this.symm
  rw [r]
  refine sumN_ex fun p _ => sumN_ex fun j _ => ?_
  exact term_val A A e p (p + j) _ hZ

/-! ## Bounds of the columns -/

/-- The weight of column `col`: the multiples of its terms. -/
def wt (ts : List Term) (col : Nat) : Nat := ((ts.filter fun t => t.col == col).map Term.c).sum

theorem csum_le {A B : Nat → Nat → Nat} {e : Nat} (col : Nat) : ∀ {ts : List Term},
    (∀ t ∈ ts, A e t.p ≤ 2 ^ 29 ∧ B e t.q ≤ 2 ^ 29) → csum A B e ts col ≤ wt ts col * 2 ^ 58
  | [], _ => Nat.zero_le _
  | t :: ts, h => by
    have ih := csum_le col (ts := ts) fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ⟨ha, hb⟩ := h t List.mem_cons_self
    have hab : A e t.p * B e t.q ≤ 2 ^ 58 := Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
    rw [csum_cons]
    simp only [wt, List.filter_cons] at ih ⊢
    by_cases hc : t.col = col
    · simp only [hc, ↓reduceIte, BEq.rfl, List.map_cons, List.sum_cons, Nat.add_mul, tv, Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hab) ih
    · simp only [hc, ↓reduceIte, beq_iff_eq, Nat.zero_add]
      exact ih

theorem sq_wt : ∀ k < 18, wt sqTerms k ≤ 35 := by lit_decide

theorem mul_wt : ∀ k < 18, wt mulTerms k ≤ 35 := by lit_decide

theorem term_col {p q c : Nat} (hp : p < 18) (hq : q < 18) : (term p q c).col < 18 := by
  unfold term; split <;> dsimp only <;> omega

theorem sq_col : ∀ t ∈ sqTerms, t.col < 18 := by
  intro t ht
  simp only [sqTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, j, hj, rfl⟩ := ht
  exact term_col hp (by omega)

theorem mul_col : ∀ t ∈ mulTerms, t.col < 18 := by
  intro t ht
  simp only [mulTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  exact term_col hp hq

/-! ## The results -/

theorem pow522 : ((2 : Nat) ^ 58) ^ 9 = (2 ^ 29) ^ 18 := by rw [← Nat.pow_mul]

/-- The limbs of columns under `2⁶⁴`: under `2⁵⁹`, and of their value modulo `2⁵²² - 2`. -/
theorem fin_res {x : Nat → Nat} (hx : ∀ k < 18, x k < 2 ^ 64) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin x i < 2 ^ 59) ∧ ∃ K, num (fin x) + Z * K = pv (2 ^ 29) x 18 := by
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  have hbx : ∀ k < 18, x k / 2 ^ 29 * 2 + 2 ^ 29 ≤ 2 ^ 64 := fun k hk => by have := hx k hk; omega
  have hy : ∀ k < 18, cz x 18 29 k < 2 ^ 29 + 2 * 2 ^ 35 :=
    fun k hk => cz_le hk hbx fun k hk => by have := hx k hk; omega
  have hby : ∀ k < 18, cz x 18 29 k / 2 ^ 29 * 2 + 2 ^ 29 ≤ 2 ^ 64 := fun k hk => by have := hy k hk; omega
  have hz : ∀ k < 18, cz (cz x 18 29) 18 29 k < 2 ^ 29 + 2 * 129 :=
    fun k hk => cz_le hk hby fun k hk => by have := hy k hk; omega
  have hf : ∀ i < 9, fin x i = cz (cz x 18 29) 18 29 (2 * i) + cz (cz x 18 29) 18 29 (2 * i + 1) * 2 ^ 29 := fun i hi => by
    have := hz (2 * i) (by omega)
    have := hz (2 * i + 1) (by omega)
    unfold fin
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hz (2 * i) (by omega)
    have := hz (2 * i + 1) (by omega)
    rw [hf i hi]
    omega
  · have v1 := cz_val (x := x) (by decide) hZ' hbx
    have v2 := cz_val (x := cz x 18 29) (by decide) hZ' hby
    have e : num (fin x) = pv (2 ^ 29) (cz (cz x 18 29) 18 29) 18 := by
      rw [show (18 : Nat) = 2 * 9 from rfl, pv_pairs, show ((2 : Nat) ^ 29) ^ 2 = 2 ^ 58 by rw [← Nat.pow_mul]]
      exact sumN_congrN fun i hi => by rw [hf i hi]
    refine ⟨cz x 18 29 (18 - 1) / 2 ^ 29 + x (18 - 1) / 2 ^ 29, ?_⟩
    rw [e, ← v1, ← v2, Nat.mul_add, Nat.mul_comm Z, Nat.mul_comm Z]
    omega

theorem hv_le' {y : Nat → Nat → Nat} {e : Nat} {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hy : ∀ t < 9, y e t = cz L 9 58 t) {q : Nat} (hq : q < 18) : hv y e q ≤ 2 ^ 29 := by
  have := cz58_lt hL (k := q / 2) (by omega)
  rw [← hy _ (by omega)] at this
  unfold hv
  split <;> omega

theorem lim_val {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {y : Nat → Nat → Nat}
    {e : Nat} (hy : ∀ t < 9, y e t = cz L 9 58 t) : pv (2 ^ 29) (hv y e) 18 + L 8 / 2 ^ 58 * Z = num L := by
  rw [pv_hv, show pv (2 ^ 58) (y e) 9 = pv (2 ^ 58) (cz L 9 58) 9 from sumN_congrN fun t ht => by rw [hy t ht]]
  exact cz_val (by decide) hZ fun k hk => by have := hL k hk; omega

/-- A square's limbs: under `2⁵⁹`, and `L²` modulo `2⁵²² - 2`. -/
theorem sq_res {y : Nat → Nat → Nat} {e : Nat} {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hy : ∀ t < 9, y e t = cz L 9 58 t) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) i < 2 ^ 59) ∧
      ∃ K K', num (fin (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64)) + Z * K = num L * num L + Z * K' := by
  have hcs : ∀ k < 18, csum (hv y) (hv y) e sqTerms k < 2 ^ 64 := fun k hk => by
    have := csum_le (A := hv y) (B := hv y) (e := e) k (ts := sqTerms) fun t ht =>
      ⟨hv_le' hL hy (sq_facts t ht).1, hv_le' hL hy (sq_facts t ht).2.1⟩
    have := sq_wt k hk
    have : wt sqTerms k * 2 ^ 58 ≤ 35 * 2 ^ 58 := Nat.mul_le_mul_right _ this
    omega
  obtain ⟨hlt, K1, h1⟩ := fin_res (x := fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) (fun k _ => Nat.mod_lt _ (by decide)) hZ
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  obtain ⟨K2, h2⟩ := sq_ident (hv y) e hZ'
  have h3 : pv (2 ^ 29) (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) 18 =
      (sqTerms.map fun t => tv (hv y) (hv y) e t * (2 ^ 29) ^ t.col).sum := by
    rw [← pv_csum _ _ _ _ _ sq_col]
    exact sumN_congrN fun k hk => by dsimp only; rw [Nat.mod_eq_of_lt (hcs k hk)]
  have h4 := lim_val hL hZ hy
  rw [h3] at h1
  refine ⟨hlt, ?_⟩
  rw [← h4]
  generalize num (fin _) = F at h1 ⊢
  generalize (sqTerms.map fun t => tv (hv y) (hv y) e t * (2 ^ 29) ^ t.col).sum = S at h1 h2
  generalize pv (2 ^ 29) (hv y e) 18 = P at h2 ⊢
  generalize L 8 / 2 ^ 58 = d
  exact ⟨K1 + K2 + 2 * d * P + d * d * Z, 0, by grind⟩

/-- A product's limbs: under `2⁵⁹`, and `L L'` modulo `2⁵²² - 2`. -/
theorem mul_res {y y' : Nat → Nat → Nat} {e : Nat} {L L' : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hL' : ∀ k < 9, L' k < 2 ^ 61) (hy : ∀ t < 9, y e t = cz L 9 58 t) (hy' : ∀ t < 9, y' e t = cz L' 9 58 t) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) i < 2 ^ 59) ∧
      ∃ K K', num (fin (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64)) + Z * K = num L * num L' + Z * K' := by
  have hcs : ∀ k < 18, csum (hv y) (hv y') e mulTerms k < 2 ^ 64 := fun k hk => by
    have := csum_le (A := hv y) (B := hv y') (e := e) k (ts := mulTerms) fun t ht =>
      ⟨hv_le' hL hy (mul_facts t ht).1, hv_le' hL' hy' (mul_facts t ht).2.1⟩
    have := mul_wt k hk
    have : wt mulTerms k * 2 ^ 58 ≤ 35 * 2 ^ 58 := Nat.mul_le_mul_right _ this
    omega
  obtain ⟨hlt, K1, h1⟩ := fin_res (x := fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) (fun k _ => Nat.mod_lt _ (by decide)) hZ
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  obtain ⟨K2, h2⟩ := mul_ident (hv y) (hv y') e hZ'
  have h3 : pv (2 ^ 29) (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) 18 =
      (mulTerms.map fun t => tv (hv y) (hv y') e t * (2 ^ 29) ^ t.col).sum := by
    rw [← pv_csum _ _ _ _ _ mul_col]
    exact sumN_congrN fun k hk => by dsimp only; rw [Nat.mod_eq_of_lt (hcs k hk)]
  have h4 := lim_val hL hZ hy
  have h4' := lim_val hL' hZ hy'
  rw [h3] at h1
  refine ⟨hlt, ?_⟩
  rw [← h4, ← h4']
  generalize num (fin _) = F at h1 ⊢
  generalize (mulTerms.map fun t => tv (hv y) (hv y') e t * (2 ^ 29) ^ t.col).sum = S at h1 h2
  generalize pv (2 ^ 29) (hv y e) 18 = P at h2 ⊢
  generalize pv (2 ^ 29) (hv y' e) 18 = P' at h2 ⊢
  generalize L 8 / 2 ^ 58 = d
  generalize L' 8 / 2 ^ 58 = d'
  exact ⟨K1 + K2 + d * P' + d' * P + d * d' * Z, 0, by grind⟩

/-- Two squares, as `Res`: `f₁²` into slot `o₁`, `f₂²` into `o₂`. -/
theorem sqr2_res {b : Area} {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (sqr2 f₁ f₂ o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl f₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl f₂)) m' ∧ Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  refine T.mono (sqr2_ok h0 hC hn hf₁ hf₂ hs₁ hs₂ he₁ he₂ hne hn₁ hn₂) fun m' ⟨l, f⟩ => ⟨?_, ?_, f⟩
  · obtain ⟨lt, K, K', h⟩ := sq_res (y := pY m.sl f₁ f₂) (e := 0) (fun k hk => limF_lt hf₁ hs₁.lt hk) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₁ + i)).toNat < _
      rw [(l i hi).1]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).1]; exact h
  · obtain ⟨lt, K, K', h⟩ := sq_res (y := pY m.sl f₁ f₂) (e := 1) (fun k hk => limF_lt hf₂ hs₂.lt hk) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₂ + i)).toNat < _
      rw [(l i hi).2]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).2]; exact h

/-- Two products' results, from the `fin` of their columns. -/
theorem mul2_res_of {b : Area} {m m' : M} {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂) {o₁ o₂ : Nat} {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9)
    (l : ∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 0 mulTerms k % 2 ^ 64) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 1 mulTerms k % 2 ^ 64) i) :
    Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧ Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨lt, K, K', h⟩ := mul_res (y := pY m.sl f₁ f₂) (y' := pY m.sl g₁ g₂) (e := 0) (fun k hk => limF_lt hf₁ hs₁.lt hk) (fun k hk => limF_lt hg₁ ht₁.lt hk)
      (fun t _ => rfl) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₁ + i)).toNat < _
      rw [(l i hi).1]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).1]; exact h
  · obtain ⟨lt, K, K', h⟩ := mul_res (y := pY m.sl f₁ f₂) (y' := pY m.sl g₁ g₂) (e := 1) (fun k hk => limF_lt hf₂ hs₂.lt hk) (fun k hk => limF_lt hg₂ ht₂.lt hk)
      (fun t _ => rfl) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₂ + i)).toNat < _
      rw [(l i hi).2]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).2]; exact h

/-- Two products, as `Res`: `f₁ g₁` into slot `o₁`, `f₂ g₂` into `o₂`. -/
theorem mul2_res {b : Area} {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (mul2 f₁ g₁ f₂ g₂ o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' ∧ Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' :=
  T.mono (mul2_ok h0 hC hn hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hl₁ hl₂ he₁ he₂ hne hn₁ hn₂) fun _ ⟨l, f⟩ =>
    ⟨(mul2_res_of hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hZ l).1, (mul2_res_of hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hZ l).2, f⟩

end VG.Proof.Fe58.AArch64.Neon
