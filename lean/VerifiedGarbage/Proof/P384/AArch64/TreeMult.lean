module

public import VerifiedGarbage.Proof.P384.AArch64.TreeLook
public import VerifiedGarbage.Proof.P384.AArch64.TreeSteps
public import VerifiedGarbage.Proof.Weierstrass.AArch64.HambDigits
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore

/-!
# The AArch64 P-384 tree comb's multiplication

The digits (`HambDigits.prog_ok`), the table's entries looked up six columns at a time (`TreeLook.look_ok`), each
column's entries moved into the slots with their signs (`TreeLook.moveSigned_ok`) and summed by the column's function
(`TreeSteps.colFn_ok`), as `TreeCol.combF` does over the field, and the last steps: `[k]G` (`TreeCol.comb_mul`).
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.TreeMult

open VG VG.AArch64
open VG.Proof.Fe58.AArch64 (T M Kp)
open VG.Proof.Fe58.AArch64.Comb (Tn)
open VG.Proof.P384.AArch64 (wv)
open VG.Proof.P384.AArch64.TreeLook (iw ent LW Ix mvX mvY mvS mvR moveSigned_ok set_g set_v set_w set_e set_c setV_g setV_c setV_w setV_e
  setV_v movz_ex subImm_ex addImm_ex)
open VG.Impl.P384.AArch64.Tree (setJ next)

variable {b : Addr}

/-! ## The table's entries -/

/-- Word `w < 12` of `x / 2 ‖ y / 2`, for an entry's halves `e = (x / 2, y / 2)`. -/
def entW (e : Nat × Nat) (w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (if w < 6 then e.1 / 2 ^ (64 * w) else e.2 / 2 ^ (64 * (w - 6)))

/-- The table at `τ`: comb `c`'s entry `x` has the halves `hxy c x`, sixteen bytes of which `ent` reads. -/
structure TT (b : Addr) (E : VG.Proof.Fe58.AArch64.Env) (τ : Addr) (hxy : Nat → Nat → Nat × Nat) : Prop where
  tn : Tn (2048 * 24) b E τ
  ent : ∀ c < 4, ∀ g < 6, ∀ I : BitVec 128, ∀ i < 16, (vbyte I i).toNat < 128 → ∀ h < 2,
    vdword (ent E τ (2048 * (6 * c + g)) I i) h = entW (hxy c (vbyte I i).toNat) (2 * g + h)

theorem wv_words (f : Nat → BitVec 64) : ∀ (k u v : Nat), (∀ i < k, f (u + i) = BitVec.ofNat 64 (v / 2 ^ (64 * i))) →
    wv f u k = v % 2 ^ (64 * k)
  | 0, _, v, _ => by simp [wv, Nat.mod_one]
  | k + 1, u, v, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [wv, wv_words f k (u + 1) (v / 2 ^ 64) fun i hi => by
        rw [show u + 1 + i = u + (i + 1) by omega, h (i + 1) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show 64 + 64 * i = 64 * (i + 1) by omega],
      h0, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add, Nat.mod_mul]

/-- The words of comb `c`'s entry of column offset `i`, from the lookups. -/
theorem buf_ent {E : VG.Proof.Fe58.AArch64.Env} {τ : Addr} {hxy : Nat → Nat → Nat × Nat} (H : TT b E τ hxy)
    {m0 m : M} (L : LW τ m0 24 m) (hE : m0.e = E) (hI : ∀ c < 4, ∀ i < 16, (vbyte (Ix m0 c) i).toNat < 128)
    {i c w : Nat} (hi : i < 6) (hc : c < 4) (hw : w < 12) :
    m.w (178 + 48 * i + 12 * c + w) = entW (hxy c (vbyte (Ix m0 c) i).toNat) w := by
  have e := L.dn (6 * c + w / 2) (by omega) i hi (w % 2) (Nat.mod_lt _ (by decide))
  rw [show 178 + 48 * i + 2 * (6 * c + w / 2) + w % 2 = 178 + 48 * i + 12 * c + w by omega,
    show (6 * c + w / 2) / 6 = c by omega, hE, H.ent c hc (w / 2) (by omega) _ i (by omega) (hI c hc i (by omega)) (w % 2)
      (Nat.mod_lt _ (by decide)), show 2 * (w / 2) + w % 2 = w by omega] at e
  exact e

/-- The halves of the entry whose words are at `u`. -/
theorem wv_ent {w : Nat → BitVec 64} {e : Nat × Nat} {u : Nat} (h : ∀ k < 12, w (u + k) = entW e k)
    (h1 : e.1 < 2 ^ 384) (h2 : e.2 < 2 ^ 384) : wv w u 6 = e.1 ∧ wv w (u + 6) 6 = e.2 := by
  refine ⟨(wv_words w 6 u e.1 fun i hi => by rw [h i (by omega)]; simp only [entW, hi, ↓reduceIte]).trans (Nat.mod_eq_of_lt h1),
    (wv_words w 6 (u + 6) e.2 fun i hi => by
      rw [Nat.add_assoc, h (6 + i) (by omega)]
      simp only [entW, show ¬ (6 + i < 6) by omega, ↓reduceIte, Nat.add_sub_cancel_left]).trans (Nat.mod_eq_of_lt h2)⟩

/-! ## The indices' bytes -/

theorem b127 {j : Nat} (hj : j < 64) : (127#64).getLsbD j = decide (j < 7) := by
  rw [show (127#64) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem iw_bit (f : Nat → BitVec 64) : ∀ n k, n ≤ 8 → k < 64 →
    (iw f n).getLsbD k = (decide (k < 8 * n) && decide (k % 8 < 7) && (f (k / 8)).getLsbD (k % 8))
  | 0, k, _, _ => by simp [iw]
  | n + 1, k, hn, hk => by
    rw [iw, BitVec.getLsbD_or, iw_bit f n k (by omega) hk, BitVec.getLsbD_shiftLeft]
    by_cases h1 : k < 8 * n
    · simp only [h1, decide_true, Bool.true_and, show k < 8 * (n + 1) by omega,
        Bool.not_true, Bool.false_and, Bool.or_false, show k < 64 by omega]
    · by_cases h2 : k < 8 * (n + 1)
      · have e1 : k / 8 = n := by omega
        have e2 : k - 8 * n = k % 8 := by omega
        simp only [h1, h2, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.true_and, hk, Bool.not_false,
          BitVec.getLsbD_and, e1, e2, b127 (show k % 8 < 64 by omega)]
        cases (f n).getLsbD (k % 8) <;> cases decide (k % 8 < 7) <;> rfl
      · have e2 : ¬ (k - 8 * n < 7) := by omega
        simp only [h1, h2, decide_false, Bool.false_and, Bool.false_or, hk, decide_true, Bool.true_and, Bool.not_false,
          BitVec.getLsbD_and, b127 (show k - 8 * n < 64 by omega), e2, Bool.and_false]

theorem vbyte_ix (f : Nat → BitVec 64) {e : Nat} (he : e < 16) :
    vbyte (ofVDwords (iw f 6) 0) e = if e < 6 then (f e &&& 127#64).setWidth 8 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [vbyte, ofVDwords, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h : e < 6
  · simp only [h, ite_true, show 8 * e + t < 64 by omega, decide_true, Bool.true_and,
      iw_bit f 6 (8 * e + t) (by decide) (by omega), show 8 * e + t < 8 * 6 by omega,
      show (8 * e + t) / 8 = e by omega, show (8 * e + t) % 8 = t by omega, BitVec.getLsbD_setWidth, ht,
      BitVec.getLsbD_and, b127 (show t < 64 by omega)]
    cases (f e).getLsbD t <;> cases decide (t < 7) <;> rfl
  · simp only [h, ite_false]
    by_cases h8 : e < 8
    · simp only [show 8 * e + t < 64 by omega, ite_true, iw_bit f 6 (8 * e + t) (by decide) (by omega),
        show ¬ (8 * e + t < 8 * 6) by omega, decide_false, Bool.false_and]
      simp
    · simp only [show ¬ (8 * e + t < 64) by omega, ite_false]
      simp

theorem ix_lt (f : Nat → BitVec 64) {e : Nat} (he : e < 16) : (vbyte (ofVDwords (iw f 6) 0) e).toNat < 128 := by
  rw [vbyte_ix f he]
  split
  · rw [BitVec.toNat_setWidth, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  · simp

theorem ix_val (f : Nat → BitVec 64) {e : Nat} (he : e < 6) : (vbyte (ofVDwords (iw f 6) 0) e).toNat = (f e).toNat % 128 := by
  rw [vbyte_ix f (by omega)]
  simp only [he, ↓reduceIte]
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (127#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-! ## The entries' points -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms VG.Proof.P384.AArch64.TreeTerms
open VG.Proof.Mont.AArch64.P384Field (p)

variable {C : Curve}

/-- The table's halves: comb `c`'s entry `x` is `[hVal c x]P`, its coordinates twice `hxy c x`. -/
structure HT (C : Curve) (P : Point C) (hxy : Nat → Nat → Nat × Nat) : Prop where
  lt : ∀ c < 4, ∀ x < 128, (hxy c x).1 < p ∧ (hxy c x).2 < p
  pt : ∀ c < 4, ∀ x < 128,
    zmul (hVal 8 12 c x) P = .affine (2 * Fin.ofNat C.p (hxy c x).1) (2 * Fin.ofNat C.p (hxy c x).2)

/-- Half the abscissa of comb `c`'s entry in round `r`. -/
def exs (C : Curve) (B : Nat) (hxy : Nat → Nat → Nat × Nat) (r c : Nat) : Fe C :=
  Fin.ofNat C.p (hxy c (hIdx B 8 12 c r)).1

/-- Half its ordinate, negated for a clear top tooth, and again in every round but the first's (`colSgn`). -/
def eys (C : Curve) (B : Nat) (hxy : Nat → Nat → Nat × Nat) (r c : Nat) : Fe C :=
  if (!hTop B 8 12 c r) != decide (r ≠ 11) then -Fin.ofNat C.p (hxy c (hIdx B 8 12 c r)).2
  else Fin.ofNat C.p (hxy c (hIdx B 8 12 c r)).2

theorem two_neg (y : Fe C) : 2 * -y = -(2 * y) := by grind

theorem ent_pt {P : Point C} {hxy : Nat → Nat → Nat × Nat} (h : HT C P hxy) (B : Nat) {r c : Nat} (hc : c < 4) :
    Point.affine (2 * exs C B hxy r c) (2 * eys C B hxy r c) = zmul (wsum B (leaf c r (colSgn r))) P := by
  have hi := hIdx_lt B 8 12 c r
  rw [wsum_leaf, hDig_eq (by decide)]
  have e := h.pt c hc _ hi
  unfold exs eys colSgn
  generalize hIdx B 8 12 c r = x at e
  rcases (by omega : r = 11 ∨ r ≠ 11) with rfl | h11
  · cases hTop B 8 12 c 11 <;> simp <;> first | exact e.symm | (rw [zmul_neg, e]; simp [negPt, two_neg])
  · cases hTop B 8 12 c r <;> simp [h11] <;> first | exact e.symm | (rw [zmul_neg, e]; simp [negPt, two_neg])

/-- A slot's `y` negated, or not. -/
theorem neg_fe (hp : C.p = p) {y : Nat} {c : Bool} (hy : y ≤ p) :
    Fin.ofNat C.p (if c then p - y else y) = if c then -Fin.ofNat C.p y else Fin.ofNat C.p y := by
  cases c
  · rfl
  · have e : Fin.ofNat C.p (p - y) + Fin.ofNat C.p y = 0 := by
      rw [← VG.Proof.P384.AArch64.fa, Nat.sub_add_cancel hy, ← hp]
      exact Fin.ext (Nat.mod_self _)
    simp only [↓reduceIte]
    grind

end Pts

/-! ## Small blocks -/

theorem T.iteNZ {r : Reg} {c d : Prog isa} {m : M} {Q : M → Prop} (hc : m.g r ≠ 0 → T b c m Q)
    (hd : m.g r = 0 → T b d m Q) : T b (.ite (.nonzero .x r) c d) m Q := fun s hs hm => by
  have hv : isa.eval (.nonzero .x r) s = some (s.gpr r != 0) :=
    congrArg (fun x : BitVec 64 => some (x != 0)) (BitVec.setWidth_eq _)
  have e : m.g r = s.gpr r := by rw [← hm]; rfl
  refine WP.ite _ hv (fun h => hc (fun h' => ?_) s hs hm) (fun h => hd ?_ s hs hm)
  · rw [e] at h'
    rw [h'] at h
    exact absurd h (by decide)
  · rw [e]
    simpa using h

theorem w16 {j : Nat} (hj : j < 2 ^ 16) : (BitVec.ofNat 16 j).setWidth 64 = BitVec.ofNat 64 j :=
  VG.Proof.Weierstrass.AArch64.HambDigits.setW16 hj

theorem ln_set (m : M) (d : Reg) (x : BitVec 64) : (m.set d x).ln 1 = m.ln 1 := rfl

theorem lane0 (x : BitVec 128) (y : BitVec 64) : (setLane x 64 0 y).extractLsb' (64 * 0) 64 = y :=
  (VG.AArch64.extract_setLane64 x y (by decide) (by decide)).trans (ite_eq_left rfl)

theorem lane1 (x : BitVec 128) (y : BitVec 64) : (setLane x 64 0 y).extractLsb' (64 * 1) 64 = x.extractLsb' (64 * 1) 64 :=
  (VG.AArch64.extract_setLane64 x y (by decide) (by decide)).trans (ite_eq_right (by decide))

/-- Column `j` into lane 0 of `v30`. -/
theorem setJ_ok {m : M} {j : Nat} {is : List Instr} {Q : M → Prop} (hj : j < 2 ^ 16)
    (k : ∀ m', (∀ r, r ≠ .x1 → m'.g r = m.g r) → (m'.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j →
      m'.ln 1 = m.ln 1 → (∀ z, z ≠ .v30 → m'.v z = m.v z) → m'.w = m.w → m'.e = m.e → T b (.block is) m' Q) :
    T b (.block (setJ j ++ is)) m Q := by
  simp only [setJ, List.cons_append, List.nil_append]
  refine T.cons (movz_ex _ _ _) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (k _ (fun r hr => ?_) ?_ ?_ (fun z hz => ?_) rfl rfl))
  · simp only [setV_g, set_g, hr, ↓reduceIte]
  · simp only [setV_v, ↓reduceIte, set_g, w16 hj, lane0]
  · show (setLane _ 64 0 _).extractLsb' (64 * 1) 64 = _
    exact lane1 _ _
  · simp only [setV_v, hz, ↓reduceIte, set_v]

/-- The next column, and how many are left. -/
theorem next_ok {m : M} {j : Nat} (hj : j < 12) (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j) :
    T b (.block next) m fun m' => (m'.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 (j + 1) ∧
      (m'.g .x16 = 0 ↔ j = 11) ∧ m'.ln 1 = m.ln 1 ∧ (∀ r, r ≠ .x2 → r ≠ .x16 → m'.g r = m.g r) ∧
      (∀ z, z ≠ .v30 → m'.v z = m.v z) ∧ m'.w = m.w ∧ m'.e = m.e := by
  simp only [next]
  refine T.cons rfl (T.cons (addImm_ex _ _ (by decide) _) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide))
    (T.cons (movz_ex _ _ _) (T.cons rfl (T.nil ⟨?_, ?_, ?_, fun r h2 h16 => ?_, fun z hz => ?_, rfl, rfl⟩)))))
  · simp only [set_v, setV_v, ↓reduceIte, set_g, setV_g, lane0, h30]
    exact (BitVec.ofNat_add _ _).symm
  · simp only [set_g, setV_g, ↓reduceIte, reduceCtorEq, h30]
    have key : ∀ j < 12, (BitVec.setWidth 64 (12 : BitVec 16) - (BitVec.ofNat 64 j + 1#64) = 0 ↔ j = 11) := by decide
    exact key j hj
  · show (setLane _ 64 0 _).extractLsb' (64 * 1) 64 = _
    exact lane1 _ _
  · simp only [set_g, setV_g, h2, h16, ↓reduceIte]
  · simp only [set_v, setV_v, hz, ↓reduceIte]

/-! ## A column's entries in the slots -/

section Moves
open Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.P384.AArch64 (sl sl6)
open VG.Proof.Weierstrass.AArch64.HambDigits (hW hW_lt)
open VG.Impl.P384.AArch64.Tree (moveSigned)

variable {C : Curve}

/-- The digits' words. -/
def Dg (B : Nat) (m : M) : Prop := ∀ d < 48, m.w (120 + d) = BitVec.ofNat 64 (hW B 8 12 4 [0, 1, 2, 3] d)

/-- Column `j`'s entries, in the lookups' place `j % 6`. -/
def WinJ (B : Nat) (hxy : Nat → Nat → Nat × Nat) (m : M) (j : Nat) : Prop :=
  ∀ c < 4, ∀ w < 12, m.w (178 + 48 * (j % 6) + 12 * c + w) = entW (hxy c (hIdx B 8 12 c (11 - j))) w

theorem ord4 : ∀ c < 4, [0, 1, 2, 3].getD c 0 = c := by decide

theorem dg_word (B : Nat) {j c : Nat} (hj : j < 12) (hc : c < 4) :
    hW B 8 12 4 [0, 1, 2, 3] (4 * j + c) = hIdx B 8 12 c (11 - j) + 128 * (if hTop B 8 12 c (11 - j) then 0 else 1) := by
  unfold hW
  rw [show (4 * j + c) % 4 = c by omega, show (4 * j + c) / 4 = j by omega, ord4 c hc, show 12 - 1 - j = 11 - j by omega]

theorem p_lt : p < 2 ^ 384 := by decide

theorem mv_ok (hp : C.p = p) {B : Nat} {hxy : Nat → Nat → Nat × Nat} (hT : ∀ c < 4, ∀ x < 128, (hxy c x).1 < p ∧ (hxy c x).2 < p)
    {m : M} {j : Nat} {flip : Bool} (hj : j < 12) (hf : flip = decide (j ≠ 0)) (h0 : m.g .x0 = b)
    (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j) (D : Dg B m) (W : WinJ B hxy m j) :
    T b (.block (moveSigned flip)) m fun m' => (∀ c < 4, Fin.ofNat C.p (sl m' c) = exs C B hxy (11 - j) c ∧
      Fin.ofNat C.p (sl m' (4 + c)) = eys C B hxy (11 - j) c ∧ sl m' c ≤ p ∧ sl m' (4 + c) ≤ p) ∧
      Kp (.x3 :: .x4 :: mvR) (fun i => i < 48) m m' := by
  have dw (c : Nat) (hc : c < 4) : m.w (4 * j + 120 + c) = BitVec.ofNat 64 (hW B 8 12 4 [0, 1, 2, 3] (4 * j + c)) := by
    rw [← D (4 * j + c) (by omega), show 120 + (4 * j + c) = 4 * j + 120 + c by omega]
  have ent (c : Nat) (hc : c < 4) := wv_ent (W c hc) (Nat.lt_trans (hT c hc _ (hIdx_lt B 8 12 c (11 - j))).1 p_lt)
    (Nat.lt_trans (hT c hc _ (hIdx_lt B 8 12 c (11 - j))).2 p_lt)
  have hd : ∀ c < 4, (m.w (4 * j + 120 + c)).toNat < 256 := fun c hc => by
    rw [dw c hc, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hW_lt _ _ _ _ _ _ (by decide))
  have hy : ∀ c < 4, mvY m j c ≤ p := fun c hc => by
    rw [mvY, (ent c hc).2]; exact Nat.le_of_lt (hT c hc _ (hIdx_lt B 8 12 c (11 - j))).2
  refine T.mono (moveSigned_ok (by omega) h0 h30 hd hy) fun m' ⟨hv, k⟩ => ⟨fun c hc => ?_, k⟩
  have lt := hT c hc _ (hIdx_lt B 8 12 c (11 - j))
  obtain ⟨vx, vy⟩ := hv c hc
  rw [mvX, (ent c hc).1] at vx
  rw [mvY, (ent c hc).2] at vy
  have h128 : decide (128 ≤ (m.w (4 * j + 120 + c)).toNat) = !hTop B 8 12 c (11 - j) := by
    have hi : hIdx B 8 12 c (11 - j) < 128 := hIdx_lt B 8 12 c (11 - j)
    rw [dw c hc, BitVec.toNat_ofNat, dg_word B hj hc]
    cases hTop B 8 12 c (11 - j)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact decide_eq_true (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · simp only [↓reduceIte, Bool.not_true]
      exact decide_eq_false (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hS : mvS m flip j c = ((!hTop B 8 12 c (11 - j)) != decide (11 - j ≠ 11)) := by
    rw [mvS, h128, hf, show decide (j ≠ 0) = decide (11 - j ≠ 11) by simp only [decide_eq_decide]; omega]
  rw [hS] at vy
  rw [sl6 _ (by omega), sl6 _ (by omega), show 6 * (4 + c) = 6 * (4 + c) from rfl, vx, vy]
  refine ⟨rfl, ?_, Nat.le_of_lt lt.1, ?_⟩
  · rw [neg_fe hp (Nat.le_of_lt lt.2)]
    rfl
  · split
    · exact Nat.sub_le _ _
    · exact Nat.le_of_lt lt.2

end Moves

end VG.Proof.P384.AArch64.TreeMult
