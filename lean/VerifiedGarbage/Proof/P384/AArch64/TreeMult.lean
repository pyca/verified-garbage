module

-- separate module: the multiplication's proof takes minutes, which no change to the signature's proof should repeat

public import VerifiedGarbage.Proof.P384.AArch64.TreeLook
public import VerifiedGarbage.Proof.P384.AArch64.TreeSteps
public import VerifiedGarbage.Proof.Weierstrass.AArch64.HambDigits
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Simd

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
open VG.Proof.Fe58.AArch64 (Area T M Kp)
open VG.Proof.Fe58.AArch64.Comb (Tn)
open VG.Proof.P384.AArch64 (wv)
open VG.Proof.P384.AArch64.TreeLook (Room tb iw iw_congr ent LW LP Ix mvX mvY mvS mvR moveSigned_ok look_ok idxs_ok ixW wg set_g set_v set_w set_e set_c setV_g setV_c setV_w setV_e
  setV_v movz_ex subImm_ex addImm_ex)
open VG.Impl.P384.AArch64.Tree (setJ next)

variable {b : Room}

/-! ## The table's entries -/

/-- Word `w < 12` of `x / 2 ‖ y / 2`, for an entry's halves `e = (x / 2, y / 2)`. -/
def entW (e : Nat × Nat) (w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (if w < 6 then e.1 / 2 ^ (64 * w) else e.2 / 2 ^ (64 * (w - 6)))

/-- The table at `τ`: comb `c`'s entry `x` has the halves `hxy c x`, sixteen bytes of which `ent` reads. -/
structure TT (b : Room) (E : VG.Proof.Fe58.AArch64.Env) (τ : Addr) (hxy : Nat → Nat → Nat × Nat) : Prop where
  tn : Tn (2048 * 24) b E τ
  ent : ∀ c < 4, ∀ g < 6, ∀ I : BitVec 128, ∀ i < 16, (vbyte I i).toNat < 128 → ∀ h < 2,
    vdword (ent E τ (2048 * (6 * c + g)) I i) h = entW (hxy c (vbyte I i).toNat) (2 * g + h)

theorem vdword_bytes (F : Nat → BitVec 8) (W : Nat → BitVec 64) (hF : ∀ k < 16, F k = (W (k / 8)).extractLsb' (8 * (k % 8)) 8)
    {h : Nat} (hh : h < 2) : vdword (ofVBytes F) h = W h := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [vdword, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  rw [show 64 * h + r = 8 * (8 * h + r / 8) + r % 8 by omega, VG.AArch64.getLsbD_ofVBytes _ (by omega) (Nat.mod_lt _ (by omega)),
    hF _ (by omega), BitVec.getLsbD_extractLsb', show (8 * h + r / 8) / 8 = h by omega, show (8 * h + r / 8) % 8 = r / 8 by omega,
    show 8 * (r / 8) + r % 8 = r from Nat.div_add_mod r 8]
  simp [Nat.mod_lt r (by omega : 0 < 8)]

/-- The table from its bytes: byte `128 (96 c + k) + x` is byte `k` of comb `c`'s entry `x`. -/
theorem TT.of_bytes {E : VG.Proof.Fe58.AArch64.Env} {τ : Addr} {hxy : Nat → Nat → Nat × Nat} (tn : Tn (2048 * 24) b E τ)
    (hb : ∀ c < 4, ∀ k < 96, ∀ x < 128, tb E τ (128 * (96 * c + k) + x) = (entW (hxy c x) (k / 8)).extractLsb' (8 * (k % 8)) 8) :
    TT b E τ hxy := by
  refine ⟨tn, fun c hc g hg I i hi hx h hh => vdword_bytes _ (fun k => entW (hxy c (vbyte I i).toNat) (2 * g + k)) (fun k hk => ?_) hh⟩
  rw [show 2048 * (6 * c + g) + 128 * k + (vbyte I i).toNat = 128 * (96 * c + (16 * g + k)) + (vbyte I i).toNat by omega,
    hb c hc _ (by omega) _ hx, show (16 * g + k) / 8 = 2 * g + k / 8 by omega, show (16 * g + k) % 8 = k % 8 by omega]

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

/-- The lookups of six columns from `j + off`, their indices in place: each column's entries in its place. -/
theorem look_win {B : Nat} {hxy : Nat → Nat → Nat × Nat} {m : M} {j off : Nat} (hj : j + off + 5 ≤ 11) (hjo : (j + off) % 6 = 0)
    (h0 : m.g .x0 = b) (H : TT b m.e (m.e.sy "VG_P384_TREE") hxy) (D : Dg B m)
    (hI : ∀ c < 4, m.w (170 + 2 * c) = ixW m j off c ∧ m.w (171 + 2 * c) = 0) :
    T b VG.Impl.P384.AArch64.Tree.look m fun m' => LP m m' ∧ (∀ i < 6, WinJ B hxy m' (j + off + i)) := by
  have ix : ∀ c < 4, Ix m c = ofVDwords (ixW m j off c) 0 := fun c hc => by
    rw [Ix, (hI c hc).1, (hI c hc).2]
  have lt : ∀ c < 4, ∀ i < 16, (vbyte (Ix m c) i).toNat < 128 := fun c hc i hi => by
    rw [ix c hc]; exact ix_lt _ hi
  refine look_ok h0 H.tn lt fun m' L => ⟨L, fun i hi c hc w hw => ?_⟩
  have e := buf_ent H L.L rfl lt hi hc hw
  rw [show (j + off + i) % 6 = i by omega, e, ix c hc, ixW, ix_val _ hi,
    show 4 * j + (120 + 4 * (off + i) + c) = 120 + (4 * (j + off + i) + c) by omega, D _ (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (hW_lt _ _ _ _ _ _ (by decide)) (by decide)), dg_word B (by omega) hc]
  have hi' : hIdx B 8 12 c (11 - (j + off + i)) < 128 := hIdx_lt B 8 12 c _
  congr 3
  split <;> omega

end Moves

/-! ## A column -/

section Col
open VG.Proof.P384.AArch64.TreeCol (colF leavesF combF)

theorem colF_congr {F : Type _} [Lean.Grind.CommRing F] {first : Bool} {ex ey ex' ey' : Nat → F} {X Y W : F}
    (hx : ∀ i < 4, ex i = ex' i) (hy : ∀ i < 4, ey i = ey' i) : colF first ex ey X Y W = colF first ex' ey' X Y W := by
  simp only [colF, leavesF, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), hy 0 (by decide),
    hy 1 (by decide), hy 2 (by decide), hy 3 (by decide)]

open Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.P384.AArch64 (sl Sv okN okSs outV wrSs evs stepR half_ok hf Crv)
open VG.Proof.P384.AArch64.TreeSteps (colFn_ok first_ev col_ev)
open VG.Impl.P384.AArch64.Tree (col colSteps first firstSteps)

variable {C : Curve}

/-- The vector registers the multiplication may change. -/
def vOk (z : VReg) : Bool := wg z || [VReg.v20, .v21, .v22, .v29, .v30].contains z

theorem col_w (i : Nat) (h : wrSs colSteps i) : i < 120 := by
  obtain ⟨s, hs, h1, h2⟩ := h
  have : s.o < 20 := (by decide : ∀ s ∈ colSteps, s.o < 20) s hs
  split at h2 <;> omega

theorem first_w (i : Nat) (h : wrSs firstSteps i) : i < 120 := by
  obtain ⟨s, hs, h1, h2⟩ := h
  have : s.o < 20 := (by decide : ∀ s ∈ firstSteps, s.o < 20) s hs
  split at h2 <;> omega

/-- The state before column `j`'s function: its entries in the slots `0` to `7`, the result so far in `10` to `12`. -/
structure Mid (C : Curve) (B : Nat) (hxy : Nat → Nat → Nat × Nat) (m₀ : M) (j : Nat) (m : M) : Prop where
  x0 : m.g .x0 = b
  e : m.e = m₀.e
  j30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j
  l1 : m.ln 1 = m₀.ln 1
  dg : Dg B m
  win : ∀ j', j + 1 ≤ j' → j' < 12 → (j' < 6 ∨ 6 ≤ j + 1) → WinJ B hxy m j'
  ent : ∀ c < 4, Fin.ofNat C.p (sl m c) = exs C B hxy (11 - j) c ∧ Fin.ofNat C.p (sl m (4 + c)) = eys C B hxy (11 - j) c ∧
    sl m c ≤ p ∧ sl m (4 + c) ≤ p
  le : ∀ n, 10 ≤ n → n < 13 → sl m n ≤ p
  r : Fin.ofNat C.p (sl m 10) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).1 ∧
    Fin.ofNat C.p (sl m 11) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).2.1 ∧
    Fin.ofNat C.p (sl m 12) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).2.2
  fg : ∀ r, r ∉ stepR → m.g r = m₀.g r
  fv : ∀ z, vOk z = false → m.v z = m₀.v z
  fw : ∀ i, 466 ≤ i → m.w i = m₀.w i

/-- The state before column `j` (`1 ≤ j`), and after the last for `j = 12`. -/
structure LS (C : Curve) (B : Nat) (hxy : Nat → Nat → Nat × Nat) (m₀ : M) (j : Nat) (m : M) : Prop where
  j1 : 1 ≤ j ∧ j ≤ 12
  x0 : m.g .x0 = b
  e : m.e = m₀.e
  j30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j
  l1 : m.ln 1 = m₀.ln 1
  dg : Dg B m
  win : ∀ j', j ≤ j' → j' < 12 → (j' < 6 ∨ 6 ≤ j) → WinJ B hxy m j'
  le : ∀ n, 10 ≤ n → n < 13 → sl m n ≤ p
  r : Fin.ofNat C.p (sl m 10) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).1 ∧
    Fin.ofNat C.p (sl m 11) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).2.1 ∧
    Fin.ofNat C.p (sl m 12) = (combF (exs C B hxy) (eys C B hxy) (j - 1)).2.2
  fg : ∀ r, r ∉ stepR → m.g r = m₀.g r
  fv : ∀ z, vOk z = false → m.v z = m₀.v z
  fw : ∀ i, 466 ≤ i → m.w i = m₀.w i

theorem sl_eq {m m' : M} (h : ∀ i, 120 ≤ i ∨ i < 120 → m'.w i = m.w i) (n : Nat) : sl m' n = sl m n := by
  unfold sl; exact VG.Proof.P384.AArch64.wv_congr fun i _ _ => h i (by omega)

/-- A column's function and the next column. -/
theorem tail_ok (H : Crv C) {B : Nat} {hxy : Nat → Nat → Nat × Nat} {m₀ m : M} {j : Nat} (hj1 : 1 ≤ j) (hj : j < 12)
    (I : Mid (b := b) C B hxy m₀ j m) :
    T b (.seq col (.block VG.Impl.P384.AArch64.Tree.next)) m fun m' => LS (b := b) C B hxy m₀ (j + 1) m' ∧ (m'.g .x16 = 0 ↔ j = 11) := by
  have hle : ∀ n ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], n ≠ 8 → sl m n ≤ p := by
    intro n hn _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (I.ent 0 (by decide)).2.2.1
    · exact (I.ent 1 (by decide)).2.2.1
    · exact (I.ent 2 (by decide)).2.2.1
    · exact (I.ent 3 (by decide)).2.2.1
    · exact (I.ent 0 (by decide)).2.2.2
    · exact (I.ent 1 (by decide)).2.2.2
    · exact (I.ent 2 (by decide)).2.2.2
    · exact (I.ent 3 (by decide)).2.2.2
    · exact I.le 10 (by decide) (by decide)
    · exact I.le 11 (by decide) (by decide)
    · exact I.le 12 (by decide) (by decide)
  refine T.seq (T.mono (colFn_ok H.p (half_ok H) (E := fun n => Fin.ofNat C.p (sl m n))
    (V := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12]) (L := []) I.x0 ⟨by decide, hle, fun _ _ => rfl⟩
    (fun n hn => absurd hn List.not_mem_nil) (by decide)) fun m4 ⟨S4, _, K4, e4⟩ => ?_)
  have v30 : m4.v .v30 = m.v .v30 := K4.v _ (by decide)
  refine T.mono (next_ok hj (by rw [v30]; exact I.j30)) fun m5 ⟨j5, z5, l5, g5, v5, w5, e5⟩ => ⟨?_, z5⟩
  have w4 : ∀ i, 120 ≤ i → m4.w i = m.w i := fun i hi => K4.w i fun h => absurd (col_w i h) (by omega)
  have s5 (n : Nat) : sl m5 n = sl m4 n := by unfold sl; rw [w5]
  have ev := col_ev (h := hf C) (fun n => Fin.ofNat C.p (sl m n))
  obtain ⟨i', rfl⟩ : ∃ i', j = i' + 1 := ⟨j - 1, by omega⟩
  have hx : ∀ c < 4, (fun n => Fin.ofNat C.p (sl m n)) c = exs C B hxy (10 - i') c := fun c hc => by
    rw [show 10 - i' = 11 - (i' + 1) by omega]; exact (I.ent c hc).1
  have hy : ∀ c < 4, (fun n => Fin.ofNat C.p (sl m n)) (4 + c) = eys C B hxy (10 - i') c := fun c hc => by
    rw [show 10 - i' = 11 - (i' + 1) by omega]; exact (I.ent c hc).2.1
  have hR : colF false (fun i => Fin.ofNat C.p (sl m i)) (fun i => Fin.ofNat C.p (sl m (4 + i))) (Fin.ofNat C.p (sl m 10))
      (Fin.ofNat C.p (sl m 11)) (Fin.ofNat C.p (sl m 12)) = combF (exs C B hxy) (eys C B hxy) (i' + 1) := by
    rw [colF_congr hx hy, I.r.1, I.r.2.1, I.r.2.2, show i' + 1 - 1 = i' from rfl]
    rfl
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, j5, ?_, fun d hd => ?_, fun j' h1 h2 h3 => ?_, fun n h1 h2 => ?_, ?_, fun r hr => ?_,
    fun z hz => ?_, fun i hi => ?_⟩
  · rw [g5 _ (by decide) (by decide), K4.g _ (by decide)]; exact I.x0
  · rw [e5, e4]; exact I.e
  · rw [l5]; show (m4.v .v30).extractLsb' _ _ = _; rw [v30]; exact I.l1
  · rw [w5, w4 _ (by omega)]; exact I.dg d hd
  · intro c hc w hw
    rw [w5, w4 _ (by omega)]; exact I.win j' h1 h2 h3 c hc w hw
  · rw [s5]
    have hm : ∀ n < 13, 10 ≤ n → n ∈ outV [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12] colSteps := by decide
    exact S4.le n (hm n h2 h1) (by omega)
  · rw [s5, s5, s5, S4.el 10 (by decide), S4.el 11 (by decide), S4.el 12 (by decide), ev.1, ev.2.1, ev.2.2, hR,
      show i' + 1 + 1 - 1 = i' + 1 from rfl]
    exact ⟨rfl, rfl, rfl⟩
  · rw [g5 r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)), K4.g r hr]; exact I.fg r hr
  · have h30 : z ≠ .v30 := fun e => by rw [e] at hz; exact absurd hz (by decide)
    rw [v5 z h30, K4.v z (by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact absurd hz (by decide))]
    exact I.fv z hz
  · rw [w5, w4 _ (by omega)]; exact I.fw i hi

theorem un_lo {τ : Addr} {m0 m : M} {n : Nat} (L : LW τ m0 n m) (hn : n ≤ 24) {i : Nat} (hi : i < 178 ∨ 466 ≤ i) :
    m.w i = m0.w i :=
  L.un i fun n' hn' i' hi' h hh => by omega

theorem x16_eq : ∀ j < 12, (BitVec.ofNat 64 j - BitVec.ofNat 64 5 = 0 ↔ j = 5) := by decide

theorem sub_not {l1 l2 : List Reg} (h : ∀ r ∈ l1, r ∈ l2) {r : Reg} (hr : r ∉ l2) : r ∉ l1 := fun h' => hr (h r h')

theorem slw {m m' : M} {n : Nat} (h : ∀ i, 6 * n ≤ i → i < 6 * n + 12 → m'.w i = m.w i) : sl m' n = sl m n := by
  unfold sl; exact VG.Proof.P384.AArch64.wv_congr fun i h1 h2 => h i h1 (by split at h2 <;> omega)

/-- A column after the first. -/
theorem body_ok (H : Crv C) {B : Nat} {hxy : Nat → Nat → Nat × Nat}
    (hT : ∀ c < 4, ∀ x < 128, (hxy c x).1 < p ∧ (hxy c x).2 < p) {m₀ : M} (Tt : TT b m₀.e (m₀.e.sy "VG_P384_TREE") hxy)
    {m : M} {j : Nat} (hj : j < 12) (I : LS (b := b) C B hxy m₀ j m) :
    T b (.seq (.block (VG.Impl.P384.AArch64.Tree.moveSigned true ++ [.umov .x .x2 .v30 0, .subImm .x .x16 .x2 5])) <|
      .seq (.ite (.nonzero .x .x16) (.block []) (.seq (.block (VG.Impl.P384.AArch64.Tree.idxs 1)) VG.Impl.P384.AArch64.Tree.look)) <|
      .seq col (.block VG.Impl.P384.AArch64.Tree.next)) m
      fun m' => LS (b := b) C B hxy m₀ (j + 1) m' ∧ (m'.g .x16 = 0 ↔ j = 11) := by
  have hj1 := I.j1.1
  refine T.seq (T.app (T.mono (T.env' (mv_ok (C := C) H.p hT hj (decide_eq_true (by omega)).symm I.x0 I.j30 I.dg
    (I.win j (Nat.le_refl _) hj (by omega)))) fun m1 ⟨⟨S1, k1⟩, e1⟩ => ?_))
  refine T.cons (m' := m1.set .x2 ((m1.v .v30).extractLsb' (64 * 0) 64)) rfl (T.cons (subImm_ex _ _ (by decide) _) (T.nil ?_))
  obtain ⟨m2, hm2⟩ : ∃ m2, (m1.set .x2 ((m1.v .v30).extractLsb' (64 * 0) 64)).set .x16
      ((m1.set .x2 ((m1.v .v30).extractLsb' (64 * 0) 64)).g .x2 - BitVec.ofNat 64 5) = m2 := ⟨_, rfl⟩
  rw [hm2]
  have v2 : m2.v = m.v := by rw [← hm2, set_v, set_v, k1.v]
  have w2 : ∀ i, 48 ≤ i → m2.w i = m.w i := fun i hi => by rw [← hm2, set_w, set_w, k1.w i (by omega)]
  have g2 : ∀ r, r ∉ stepR → m2.g r = m₀.g r := fun r hr => by
    have n16 : r ≠ .x16 := fun e => hr (by rw [e]; decide)
    have n2 : r ≠ .x2 := fun e => hr (by rw [e]; decide)
    rw [← hm2]
    simp only [set_g, n16, n2, ↓reduceIte]
    rw [k1.g r (sub_not (by decide) hr)]
    exact I.fg r hr
  have x02 : m2.g .x0 = b := (g2 .x0 (by decide)).trans ((I.fg .x0 (by decide)).symm.trans I.x0)
  have e2 : m2.e = m₀.e := by rw [← hm2, set_e, set_e, e1]; exact I.e
  have j2 : (m2.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j := by rw [v2]; exact I.j30
  have x16 : m2.g .x16 = 0 ↔ j = 5 := by
    rw [← hm2]
    simp only [set_g, ↓reduceIte, k1.v, I.j30]
    exact x16_eq j hj
  have ent2 : ∀ c < 4, Fin.ofNat C.p (sl m2 c) = exs C B hxy (11 - j) c ∧ Fin.ofNat C.p (sl m2 (4 + c)) = eys C B hxy (11 - j) c ∧
      sl m2 c ≤ p ∧ sl m2 (4 + c) ≤ p := fun c hc => by
    have e : ∀ n, sl m2 n = sl m1 n := fun n => by unfold sl; rw [← hm2, set_w, set_w]
    rw [e, e]; exact S1 c hc
  have r2 : ∀ n, 10 ≤ n → n < 13 → sl m2 n = sl m n := fun n h1 h2 => slw fun i hi _ => w2 i (by omega)
  refine T.seq (T.iteNZ (fun hz => T.nil ?_) fun hz => ?_)
  · -- no lookups
    have h5 : j ≠ 5 := fun h => hz (x16.2 h)
    refine tail_ok H hj1 hj ⟨x02, e2, j2, ?_, fun d hd => ?_, fun j' h1 h2 h3 c hc w hw => ?_, ent2, fun n h1 h2 => ?_, ?_, g2,
      fun z _ => by rw [v2]; exact I.fv z ‹_›, fun i hi => by rw [w2 i (by omega)]; exact I.fw i hi⟩
    · show (m2.v .v30).extractLsb' _ _ = _; rw [v2]; exact I.l1
    · rw [w2 _ (by omega)]; exact I.dg d hd
    · rw [w2 _ (by omega)]; exact I.win j' (by omega) h2 (by omega) c hc w hw
    · rw [r2 n h1 h2]; exact I.le n h1 h2
    · rw [r2 10 (by decide) (by decide), r2 11 (by decide) (by decide), r2 12 (by decide) (by decide)]; exact I.r
  · -- the lookups of columns 6 to 11
    have h5 : j = 5 := x16.1 hz
    subst h5
    refine T.seq (idxs_ok (j := 5) (off := 1) (by decide) x02 j2 fun m3 hI w3 g3 v3 e3 _ => ?_)
    have w3' : ∀ i, (i < 170 ∨ 178 ≤ i) → m3.w i = m2.w i := fun i hi => w3 i fun c hc => ⟨by omega, by omega⟩
    have hI' : ∀ c < 4, m3.w (170 + 2 * c) = ixW m3 5 1 c ∧ m3.w (171 + 2 * c) = 0 := fun c hc => by
      rw [(hI c hc).1, (hI c hc).2, ixW, ixW, iw_congr fun i hi => w3' _ (by omega)]
      exact ⟨rfl, rfl⟩
    have Dg3 : Dg B m3 := fun d hd => by rw [w3' _ (by omega), w2 _ (by omega)]; exact I.dg d hd
    refine T.mono (look_win (hxy := hxy) (j := 5) (off := 1) (by decide) (by decide) ((g3 _ (by decide) (by decide) (by decide)).trans x02)
      (by rw [e3, e2]; exact Tt) Dg3 hI') fun m4 ⟨L, W⟩ => ?_
    have w4 : ∀ i, (i < 170 ∨ 466 ≤ i) → m4.w i = m2.w i := fun i hi => by
      rw [un_lo L.L (Nat.le_refl _) (by omega), w3' i (by omega)]
    have v4 : ∀ z, wg z = false → z ≠ .v20 → z ≠ .v21 → m4.v z = m.v z := fun z h1 h2 h3 => by
      rw [L.v z h1 h2 h3, v3, v2]
    have g4 : ∀ r, r ∉ stepR → m4.g r = m₀.g r := fun r hr => by
      have n1 : ∀ x : Reg, x ∈ stepR → r ≠ x := fun x hx e => hr (e ▸ hx)
      rw [L.g r (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide))
        (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)), g3 r (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide))]
      exact g2 r hr
    have r4 : ∀ n, n < 13 → sl m4 n = sl m2 n := fun n hn => slw fun i _ _ => w4 i (by omega)
    refine tail_ok H hj1 hj ⟨(g4 .x0 (by decide)).trans ((I.fg .x0 (by decide)).symm.trans I.x0), by rw [L.e, e3, e2],
      by rw [v4 _ (by decide) (by decide) (by decide)]; exact I.j30, ?_, fun d hd => ?_, fun j' h1 h2 _ => ?_,
      fun c hc => by rw [r4 c (by omega), r4 (4 + c) (by omega)]; exact ent2 c hc, fun n h1 h2 => ?_, ?_, g4, fun z hz => ?_,
      fun i hi => by rw [w4 i (by omega), w2 i (by omega)]; exact I.fw i hi⟩
    · show (m4.v .v30).extractLsb' _ _ = _; rw [v4 _ (by decide) (by decide) (by decide)]; exact I.l1
    · rw [w4 _ (by omega), w2 _ (by omega)]; exact I.dg d hd
    · have := W (j' - 6) (by omega)
      rwa [show 5 + 1 + (j' - 6) = j' by omega] at this
    · rw [r4 n h2, r2 n h1 h2]; exact I.le n h1 h2
    · rw [r4 10 (by decide), r4 11 (by decide), r4 12 (by decide), r2 10 (by decide) (by decide), r2 11 (by decide) (by decide),
        r2 12 (by decide) (by decide)]
      exact I.r
    · simp only [vOk, Bool.or_eq_false_iff] at hz
      have hc : ∀ x ∈ [VReg.v20, .v21, .v22, .v29, .v30], z ≠ x := fun x hx e => by
        rw [e] at hz
        have hc : ∀ y ∈ [VReg.v20, .v21, .v22, .v29, .v30], [VReg.v20, .v21, .v22, .v29, .v30].contains y = true := by decide
        rw [hc x hx] at hz
        exact absurd hz.2 (by decide)
      rw [v4 z hz.1 (hc _ (by decide)) (hc _ (by decide))]
      exact I.fv z (by simp only [vOk, Bool.or_eq_false_iff]; exact hz)

end Col

/-! ## The multiplication -/

section Mult
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms VG.Proof.P384.AArch64.TreeTerms
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.P384.AArch64 (sl sl6 Sv okN okSs outV ltV wrSs evs ev stepR half_ok hf Crv Bd steps_lt st2_ok rv wv6)
open VG.Proof.P384.AArch64.TreeCol (colF combF Scl3 comb_mul)
open VG.Proof.P384.AArch64.TreeSteps (colFn_ok first_ev)
open VG.Impl.P384.AArch64.Tree (first firstSteps finalSteps moveSigned idxs digits one c0 mult)
open VG.Impl.P384.AArch64 (PA st2)

variable {C : Curve}

/-- What the multiplication needs of the curve, of `P = G / 2` and of the table's halves `hxy`. -/
structure Hyp (C : Curve) (P : Point C) (hxy : Nat → Nat → Nat × Nat) : Prop where
  half : Half C P
  ordP : mul C.n P = .infinity
  n : C.n = Spec.P384.n
  t : HT C P hxy

/-- What the multiplication leaves: the result's projective coordinates in slots `0` to `2`. -/
structure MuT (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  lt : ∀ n < 3, sl m' n < p
  r : 1 ≤ K → K < C.n → Rep C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) (mul K (G C))
  fg : ∀ r, r ∉ stepR → m'.g r = m.g r
  fv : ∀ z, vOk z = false → m'.v z = m.v z
  fw : ∀ i, 466 ≤ i → m'.w i = m.w i

theorem one_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block one) m fun m' => sl m' 14 = 1 ∧ Kp [PA, .x1, .x2] (fun j => 84 ≤ j ∧ j < 90) m m' := by
  let rs : List Reg := [.x1, .x2, .x2, .x2, .x2, .x2]
  rw [show one = .movz .x .x1 1 0 :: .movz .x .x2 0 0 :: VG.Impl.P384.AArch64.at_ PA 14 :: st2 PA rs 0 from rfl]
  let m1 := ((m.set .x1 1#64).set .x2 0#64).set PA (m.g .x0 + BitVec.ofNat 64 672)
  refine T.cons rfl (T.cons rfl (T.cons (m' := m1) rfl (T.mono (st2_ok (b := b) (u := 84) rs (o := 0) (k := 0) (by decide) ?_ rfl
    (Nat.le_trans (by decide) b.room) (by decide)) fun m' ⟨e, k⟩ => ?_)))
  · exact congrArg (· + _) h0
  · have e' : wv m'.w 84 6 = 1 := e.trans (by
      have g1 : m1.g .x1 = 1#64 := rfl
      have g2 : m1.g .x2 = 0#64 := rfl
      simp only [rs, rv, g1, g2]
      decide)
    rw [sl6 _ (by decide)]
    refine ⟨e', fun r hr => ?_, k.v, fun i hi => k.w i hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k.g r (by simp)).trans (by simp only [m1, VG.Proof.Fe58.AArch64.M.set, hr, ite_false])

theorem wvl_wv (w : Nat → BitVec 64) : ∀ u k, VG.Proof.Weierstrass.AArch64.HambDigits.wvl w u k = wv w u k
  | _, 0 => rfl
  | u, k + 1 => by rw [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, VG.Proof.P384.AArch64.wv, wvl_wv w (u + 1) k]

theorem wv_lt (w : Nat → BitVec 64) : ∀ u k, wv w u k < 2 ^ (64 * k)
  | _, 0 => by simp [VG.Proof.P384.AArch64.wv]
  | u, k + 1 => by
    have := wv_lt w (u + 1) k
    have := (w u).isLt
    rw [VG.Proof.P384.AArch64.wv, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    omega

theorem c0_lt : c0 < 2 ^ 447 := by decide

/-- The digits of `B = k + c₀`. -/
theorem digits_ok {m : M} (h0 : m.g .x0 = b) :
    T b digits m fun m' => Dg (sl m 10 + c0) m' ∧ Kp (VG.Proof.Weierstrass.AArch64.HambDigits.regsOf
      [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14) (fun j => 120 ≤ j ∧ j ≤ 168) m m' := by
  have hk := wv_lt m.w 60 6
  refine T.mono (VG.Proof.Weierstrass.AArch64.HambDigits.prog_ok (b := b) (m := m) (n := 6) (kat := 480) (c0 := c0)
    (DW := VG.Impl.P384.AArch64.Tree.DW) (by decide) ⟨by decide⟩ (by decide)
    (by unfold VG.Proof.Weierstrass.AArch64.HambDigits.Fits; decide) h0 (by decide) (by decide)
    (Nat.le_trans (by decide) b.room)
    (by rw [show 480 / 8 = 60 from rfl, wvl_wv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add hk c0_lt) (by decide))
    (by decide) (Nat.lt_of_lt_of_le (by decide) b.room) (by decide) (by decide) (by decide) (by decide)) fun m' ⟨d, _, k⟩ => ⟨fun i hi => ?_, k⟩
  have := d i (by decide +revert)
  rw [show 480 / 8 = 60 from rfl, wvl_wv, show wv m.w 60 6 = sl m 10 from (sl6 m (n := 10) (by decide)).symm] at this
  exact this

theorem ofNat_one (n : Nat) [NeZero n] : Fin.ofNat n 1 = 1 := rfl

/-- What is before the loop: the digits, the first six columns' lookups, the first column. -/
theorem init_ok (H : Crv C) {hxy : Nat → Nat → Nat × Nat} (hT : ∀ c < 4, ∀ x < 128, (hxy c x).1 < p ∧ (hxy c x).2 < p)
    {m : M} (h0 : m.g .x0 = b) (Tt : TT b m.e (m.e.sy "VG_P384_TREE") hxy) {c : Prog isa} {Q : M → Prop}
    (hQ : ∀ m', LS (b := b) C (sl m 10 + c0) hxy m 1 m' → T b c m' Q) :
    T b (.seq digits <| .seq (.block (VG.Impl.P384.AArch64.Tree.setJ 0 ++ idxs 0)) <| .seq VG.Impl.P384.AArch64.Tree.look <|
      .seq (.block (moveSigned false)) <| .seq first <| .seq (.block (VG.Impl.P384.AArch64.Tree.setJ 1)) c) m Q := by
  generalize hB : sl m 10 + c0 = B at hQ
  refine T.seq (T.mono (T.env' (digits_ok h0)) fun m1 ⟨⟨D1, k1⟩, e1⟩ => ?_)
  rw [hB] at D1
  have g1 : ∀ r, r ∉ stepR → m1.g r = m.g r := fun r hr => k1.g r (sub_not (by decide) hr)
  have x01 : m1.g .x0 = b := (g1 .x0 (by decide)).trans h0
  refine T.seq (setJ_ok (j := 0) (by decide) fun m2 g2 j2 l2 v2 w2 e2 =>
    idxs_ok (j := 0) (off := 0) (by decide) ((g2 _ (by decide)).trans x01) j2 fun m3 hI w3 g3 v3 e3 _ => ?_)
  have w3' : ∀ i, (i < 170 ∨ 178 ≤ i) → m3.w i = m1.w i := fun i hi => by
    rw [w3 i fun c hc => ⟨by omega, by omega⟩, w2]
  have hI' : ∀ c < 4, m3.w (170 + 2 * c) = ixW m3 0 0 c ∧ m3.w (171 + 2 * c) = 0 := fun c hc => by
    refine ⟨(hI c hc).1.trans (iw_congr fun i hi => (w3 _ fun c' hc' => ⟨by omega, by omega⟩).symm), (hI c hc).2⟩
  have D3 : Dg B m3 := fun d hd => by rw [w3' _ (by omega)]; exact D1 d hd
  have x03 : m3.g .x0 = b := (g3 _ (by decide) (by decide) (by decide)).trans ((g2 _ (by decide)).trans x01)
  have em3 : m3.e = m.e := by rw [e3, e2, e1]
  refine T.seq (T.mono (look_win (hxy := hxy) (j := 0) (off := 0) (by decide) (by decide) x03 (by rw [em3]; exact Tt) D3 hI')
    fun m4 ⟨L, W⟩ => ?_)
  have w4 : ∀ i, (i < 170 ∨ 466 ≤ i) → m4.w i = m1.w i := fun i hi => by
    rw [un_lo L.L (Nat.le_refl _) (by omega), w3' i (by omega)]
  have x04 : m4.g .x0 = b := (L.g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans x03
  have v4 : ∀ z, wg z = false → z ≠ .v20 → z ≠ .v21 → m4.v z = m2.v z := fun z h1 h2 h3 => by rw [L.v z h1 h2 h3, v3]
  have j4 : (m4.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 0 := by rw [v4 _ (by decide) (by decide) (by decide)]; exact j2
  have D4 : Dg B m4 := fun d hd => by rw [w4 _ (by omega)]; exact D1 d hd
  refine T.seq (T.mono (T.env' (mv_ok (C := C) H.p hT (j := 0) (by decide) rfl x04 j4 D4 (W 0 (by decide))))
    fun m5 ⟨⟨S5, k5⟩, e5⟩ => ?_)
  have x05 : m5.g .x0 = b := (k5.g _ (by decide)).trans x04
  have hle : ∀ n ∈ [0, 1, 2, 3, 4, 5, 6, 7], n ≠ 8 → sl m5 n ≤ p := by
    intro n hn _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (S5 0 (by decide)).2.2.1
    · exact (S5 1 (by decide)).2.2.1
    · exact (S5 2 (by decide)).2.2.1
    · exact (S5 3 (by decide)).2.2.1
    · exact (S5 0 (by decide)).2.2.2
    · exact (S5 1 (by decide)).2.2.2
    · exact (S5 2 (by decide)).2.2.2
    · exact (S5 3 (by decide)).2.2.2
  refine T.seq (T.mono (colFn_ok H.p (half_ok H) (E := fun n => Fin.ofNat C.p (sl m5 n)) (V := [0, 1, 2, 3, 4, 5, 6, 7]) (L := [])
    x05 ⟨by decide, hle, fun _ _ => rfl⟩ (fun n hn => absurd hn List.not_mem_nil) (by decide)) fun m6 ⟨S6, _, K6, e6⟩ => ?_)
  rw [← List.append_nil (VG.Impl.P384.AArch64.Tree.setJ 1)]
  refine T.seq (setJ_ok (j := 1) (by decide) fun m7 g7 j7 l7 v7 w7 e7 => T.nil (hQ m7 ?_))
  have w6 : ∀ i, 120 ≤ i → m6.w i = m5.w i := fun i hi => K6.w i fun h => absurd (first_w i h) (by omega)
  have w7' : ∀ i, 120 ≤ i → m7.w i = m4.w i := fun i hi => by rw [w7, w6 i hi, k5.w i (by omega)]
  have s7 (n : Nat) : sl m7 n = sl m6 n := by unfold sl; rw [w7]
  have ev := first_ev (h := hf C) (fun n => Fin.ofNat C.p (sl m5 n)) 0 0 0
  have hx : ∀ c < 4, (fun n => Fin.ofNat C.p (sl m5 n)) c = exs C B hxy 11 c := fun c hc => (S5 c hc).1
  have hy : ∀ c < 4, (fun n => Fin.ofNat C.p (sl m5 n)) (4 + c) = eys C B hxy 11 c := fun c hc => (S5 c hc).2.1
  have hR : colF true (fun i => Fin.ofNat C.p (sl m5 i)) (fun i => Fin.ofNat C.p (sl m5 (4 + i))) 0 0 0 =
      combF (exs C B hxy) (eys C B hxy) 0 := by
    rw [colF_congr hx hy]; rfl
  have v7' : ∀ z, vOk z = false → m7.v z = m.v z := fun z hz => by
    simp only [vOk, Bool.or_eq_false_iff] at hz
    have hc : ∀ x ∈ [VReg.v20, .v21, .v22, .v29, .v30], z ≠ x := fun x hx e => by
      rw [e] at hz
      have hc : ∀ y ∈ [VReg.v20, .v21, .v22, .v29, .v30], [VReg.v20, .v21, .v22, .v29, .v30].contains y = true := by decide
      rw [hc x hx] at hz
      exact absurd hz.2 (by decide)
    rw [v7 z (hc _ (by decide)), K6.v z (by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hc _ (by decide) rfl
      · exact hc _ (by decide) rfl), k5.v, v4 z hz.1 (hc _ (by decide)) (hc _ (by decide)), v2 z (hc _ (by decide)), k1.v]
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, j7, ?_, fun d hd => ?_, fun j' h1 h2 h3 => ?_, fun n h1 h2 => ?_, ?_, fun r hr => ?_,
    v7', fun i hi => ?_⟩
  · rw [g7 _ (by decide), K6.g _ (by decide)]; exact x05
  · rw [e7, e6, e5, L.e, em3]
  · rw [l7]
    show (m6.v .v30).extractLsb' _ _ = (m.v .v30).extractLsb' _ _
    rw [K6.v .v30 (by decide), k5.v, v4 _ (by decide) (by decide) (by decide)]
    show m2.ln 1 = _
    rw [l2]; show (m1.v .v30).extractLsb' _ _ = _; rw [k1.v]
  · rw [w7' _ (by omega)]; exact D4 d hd
  · intro c hc w hw
    rw [w7' _ (by omega)]
    have := W j' (by omega) c hc w hw
    rwa [show 0 + 0 + j' = j' by omega] at this
  · rw [s7]
    have hm : ∀ n < 13, 10 ≤ n → n ∈ outV [0, 1, 2, 3, 4, 5, 6, 7] firstSteps := by decide
    exact S6.le n (hm n h2 h1) (by omega)
  · rw [s7, s7, s7, S6.el 10 (by decide), S6.el 11 (by decide), S6.el 12 (by decide), ev.1, ev.2.1, ev.2.2, hR]
    exact ⟨rfl, rfl, rfl⟩
  · rw [g7 r (fun e => hr (by rw [e]; decide)), K6.g r hr, k5.g r (sub_not (by decide) hr)]
    have n1 : ∀ x : Reg, x ∈ stepR → r ≠ x := fun x hx e => hr (e ▸ hx)
    rw [L.g r (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide))
      (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)), g3 r (n1 _ (by decide)) (n1 _ (by decide)) (n1 _ (by decide)),
      g2 r (n1 _ (by decide))]
    exact g1 r hr
  · rw [w7' i (by omega), w4 i (by omega)]
    exact k1.w i (by omega)

theorem sl_kp {rs : List Reg} {m m' : M} (k : Kp rs (fun j => 84 ≤ j ∧ j < 90) m m') {n : Nat} (hn : n < 14) :
    sl m' n = sl m n := by
  unfold sl; exact VG.Proof.P384.AArch64.wv_congr fun i h1 h2 => k.w i (by revert h2; split <;> omega)

theorem fin_rep (hC : Law C) (h : Fe C) (E : Nat → Fe C) {a b : Fe C} (hW : E 12 ≠ 0) (hX : E 10 = a * (E 12 * E 12))
    (hY : E 11 = b * (E 12 * E 12 * E 12)) (h14 : E 14 = 1) :
    Rep C (evs h E finalSteps 0) (evs h E finalSteps 1) (evs h E finalSteps 2) (.affine a b) := by
  simp only [finalSteps, evs, upd, evS, ↓reduceIte, Nat.reduceEqDiff]
  refine ⟨hC.mul_ne_zero (hC.mul_ne_zero hW hW) hW, ?_, ?_⟩
  · rw [hX]; grind
  · rw [hY, h14]; grind

/-- `[k]G` for the scalar `k` in slot 10: projective coordinates in slots 0 to 2. -/
theorem mult_ok (H : Crv C) {P : Point C} {hxy : Nat → Nat → Nat × Nat} (hy : Hyp C P hxy) {m : M} (h0 : m.g .x0 = b)
    (Tt : TT b m.e (m.e.sy "VG_P384_TREE") hxy) : T b mult m (MuT C (sl m 10) m) := by
  unfold mult
  refine init_ok H hy.t.lt h0 Tt fun m1 I1 => ?_
  refine T.seq (T.mono (T.loop (fun k => LS (b := b) C (sl m 10 + c0) hxy m (12 - k)) (fun i m' I => ?_) (fun _ h => h)
    (n := 10) I1) fun m5 I5 => ?_)
  · have hi : i ≤ 10 := by have := I.j1.1; omega
    refine T.mono (body_ok H hy.t.lt Tt (j := 12 - (i + 1)) (by omega) I) fun m' ⟨L, z⟩ => ⟨?_, ?_⟩
    · rwa [show 12 - (i + 1) + 1 = 12 - i by omega] at L
    · rw [z]; omega
  refine T.seq (T.mono (one_ok I5.x0) fun m6 ⟨s14, k6⟩ => ?_)
  have x06 : m6.g .x0 = b := (k6.g _ (by decide)).trans I5.x0
  have s6 : ∀ n < 14, sl m6 n = sl m5 n := fun n hn => sl_kp k6 hn
  refine T.mono (steps_lt H.p (half_ok H) b.six48 finalSteps (V := [10, 11, 12, 14]) x06 (fun n hn _ => ?_) (by decide))
    fun m9 ⟨_, e9, l9, k9⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · rw [s6 _ (by decide)]; exact I5.le 10 (by decide) (by decide)
    · rw [s6 _ (by decide)]; exact I5.le 11 (by decide) (by decide)
    · rw [s6 _ (by decide)]; exact I5.le 12 (by decide) (by decide)
    · rw [s14]; decide
  refine ⟨?_, fun n hn => l9 n (by revert n; decide), fun h1 h2 => ?_, fun r hr => ?_, fun z hz => ?_, fun i hi => ?_⟩
  · show (m9.v .v30).extractLsb' _ _ = (m.v .v30).extractLsb' _ _
    rw [k9.v _ (by decide), k6.v]; exact I5.l1
  · rw [e9 0 (by decide), e9 1 (by decide), e9 2 (by decide)]
    have hS := comb_mul hy.half (fun e => H.law.one_ne_zero (by rw [← half_ok H, e]; grind)) (sl m 10 + c0)
      (fun r _ c hc => ent_pt hy.t _ hc) hy.ordP (by rw [hy.n]; decide) (by rw [hy.n]; exact combOk_p384) h1 h2
      (by rw [hy.n]; rfl)
    obtain ⟨hW, a, b', hQ, hX, hY⟩ := hS
    obtain ⟨r10, r11, r12⟩ := I5.r
    have q10 : VG.Proof.P384.AArch64.ev C.p m6 10 = (combF (exs C (sl m 10 + c0) hxy) (eys C (sl m 10 + c0) hxy) 11).1 := by
      unfold VG.Proof.P384.AArch64.ev; rw [s6 _ (by decide)]; exact r10
    have q11 : VG.Proof.P384.AArch64.ev C.p m6 11 = (combF (exs C (sl m 10 + c0) hxy) (eys C (sl m 10 + c0) hxy) 11).2.1 := by
      unfold VG.Proof.P384.AArch64.ev; rw [s6 _ (by decide)]; exact r11
    have q12 : VG.Proof.P384.AArch64.ev C.p m6 12 = (combF (exs C (sl m 10 + c0) hxy) (eys C (sl m 10 + c0) hxy) 11).2.2 := by
      unfold VG.Proof.P384.AArch64.ev; rw [s6 _ (by decide)]; exact r12
    have q14 : VG.Proof.P384.AArch64.ev C.p m6 14 = 1 := by
      unfold VG.Proof.P384.AArch64.ev; rw [s14]; rfl
    rw [← q12] at hW
    rw [← q10, ← q12] at hX
    rw [← q11, ← q12] at hY
    have R := fin_rep H.law (hf C) (VG.Proof.P384.AArch64.ev C.p m6) hW hX hY q14
    rw [hQ]
    exact R
  · rw [k9.g r hr, k6.g r (sub_not (by decide) hr), I5.fg r hr]
  · rw [k9.v z (by intro h; simp only [List.mem_singleton] at h; subst h; exact absurd hz (by decide)), k6.v, I5.fv z hz]
  · rw [k9.w i (fun h => absurd (VG.Proof.P384.AArch64.wrSs_blw (n := 14) (by decide) i h) (by omega)), k6.w i (by omega), I5.fw i hi]

end Mult

end VG.Proof.P384.AArch64.TreeMult
