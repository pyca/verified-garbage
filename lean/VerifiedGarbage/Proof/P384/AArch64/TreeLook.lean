module

public import VerifiedGarbage.Impl.P384.AArch64.Tree
public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem

/-!
# The AArch64 P-384 tree comb's lookups

A group of sixteen planes (`Impl/P384/AArch64/Tree.lean`'s `grp`): each `tbl`/`tbx` pair reads byte `I_i` of a plane
of `128` bytes into lane `i`, two planes' lanes are zipped, and four rounds of zips (bytes, halfwords, words,
doublewords) turn the eight zipped vectors into six of sixteen consecutive bytes of one entry each.
-/

@[expose] public section

namespace VG.Proof.P384.AArch64.TreeLook

open VG VG.AArch64
open VG.Proof.Fe58.AArch64 (T M ex)
open VG.Proof.Fe58.AArch64.Comb (Tn ldq_ok)
open VG.Impl.P384.AArch64.Tree (plane)

variable {b : Addr}

/-! ## Bytes of zips -/

theorem getD_pairs {α : Type} (f g : Nat → α) (d : α) :
    ∀ (k e : Nat), e < 2 * k →
      ((List.range k).flatMap fun p => [f p, g p]).getD e d = if e % 2 = 0 then f (e / 2) else g (e / 2)
  | 0, _, h => absurd h (by omega)
  | k + 1, e, h => by
    have hl : ∀ k, ((List.range k).flatMap fun p => [f p, g p]).length = 2 * k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD]
    by_cases he : e < 2 * k
    · rw [List.getElem?_append_left (by rw [hl]; exact he), ← List.getD_eq_getElem?_getD, getD_pairs f g d k e he]
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases (by omega : e = 2 * k ∨ e = 2 * k + 1) with rfl | rfl
      · simp
      · simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

theorem vbyte_ext {x y : BitVec 128} (h : ∀ e < 16, vbyte x e = vbyte y e) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [vbyte, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
  rwa [show 8 * (i / 8) + i % 8 = i by omega] at this

/-- Byte `e` of a vector from its element of `w` bytes. -/
theorem vbyte_of_el {w : Nat} (x : BitVec 128) (e : Nat) (hw : 0 < w) :
    vbyte x e = (x.extractLsb' (8 * w * (e / w)) (8 * w)).extractLsb' (8 * (e % w)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [vbyte, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
  have h1 : 8 * (e % w) + r < 8 * w := by have := Nat.mod_lt e hw; omega
  simp only [h1, decide_true, Bool.true_and]
  congr 1
  have := Nat.div_add_mod e w
  rw [Nat.mul_assoc]
  generalize w * (e / w) = A at *
  generalize e % w = B at *
  omega

/-- Bytes in a lane of the arrangement. -/
def aw : VArr → Nat
  | .b16 => 1 | .h8 => 2 | .s4 => 4 | .d2 => 8

theorem getLsbD_ofLanes (a : VArr) (ls : List (BitVec 128)) {i : Nat} (hi : i < 128) :
    (a.ofLanes ls).getLsbD i = (ls.getD (i / (8 * aw a)) 0).getLsbD (i % (8 * aw a)) := by
  have hd := Nat.div_add_mod i (8 * aw a)
  have hm := Nat.mod_lt i (show 0 < 8 * aw a by cases a <;> decide)
  generalize i / (8 * aw a) = k at hd
  generalize i % (8 * aw a) = r at hd hm
  subst hd
  cases a <;> simp only [aw] at hm ⊢ <;> simp only [VArr.ofLanes, ofVBytes, ofVHalves, ofVWords, ofVDwords,
    getLsbD_append_block _ _ _ hm, BitVec.getLsbD_setWidth, hm, decide_true, Bool.true_and]
  all_goals
    simp only [aw] at hi
    iterate 16 (try (rcases k with _ | k; · simp [hm]))
    try omega

theorem lanes_length (a : VArr) (x : BitVec 128) : (a.lanes x).length = 16 / aw a := by
  cases a <;> simp [VArr.lanes, aw]

theorem getLsbD_lanes (a : VArr) (x : BitVec 128) {l r : Nat} (hl : l < 16 / aw a) (hr : r < 8 * aw a) :
    ((a.lanes x).getD l 0).getLsbD r = x.getLsbD (8 * aw a * l + r) := by
  cases a <;> simp only [aw] at hl hr ⊢
  · have : r < 128 := by omega
    iterate 4 (try (rcases l with _ | l; · simp [VArr.lanes, vword, hr, this]))
    omega
  · have : r < 128 := by omega
    iterate 2 (try (rcases l with _ | l; · simp [VArr.lanes, vdword, hr, this]))
    omega
  · simp [VArr.lanes, List.getD_eq_getElem?_getD, hl, vbyte, hr, show r < 128 by omega]
  · simp [VArr.lanes, List.getD_eq_getElem?_getD, hl, vhalf, hr, show r < 128 by omega]

theorem vbyte_zip (z : Bool) (a : VArr) (x y : BitVec 128) {e : Nat} (he : e < 16) :
    vbyte (VPermOp.eval (if z then .zip2 else .zip1) a x y) e =
      if e / aw a % 2 = 0 then vbyte x ((if z then 8 else 0) + aw a * (e / aw a / 2) + e % aw a)
      else vbyte y ((if z then 8 else 0) + aw a * (e / aw a / 2) + e % aw a) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [vbyte, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
  have hl := lanes_length a x
  have hl' := lanes_length a y
  have haw : aw a = 1 ∨ aw a = 2 ∨ aw a = 4 ∨ aw a = 8 := by cases a <;> simp [aw]
  have hL : (8 * e + r) / (8 * aw a) < 2 * (16 / aw a / 2) := by
    rcases haw with h | h | h | h <;> rw [h] <;> omega
  have h1 : (8 * e + r) / (8 * aw a) = e / aw a := by rcases haw with hh | hh | hh | hh <;> rw [hh] <;> omega
  have h2 : (8 * e + r) % (8 * aw a) = 8 * (e % aw a) + r := by
    rcases haw with hh | hh | hh | hh <;> rw [hh] <;> omega
  have hb : ∀ q < 2, (if z then 16 / aw a / 2 else 0) + e / aw a / 2 < 16 / aw a := by
    intro _ _; rcases haw with hh | hh | hh | hh <;> rw [hh] <;> cases z <;> simp <;> omega
  have hm : 8 * (e % aw a) + r < 8 * aw a := by rcases haw with hh | hh | hh | hh <;> rw [hh] <;> omega
  have hz : ∀ v : BitVec 128, ((a.lanes v).getD ((if z then 16 / aw a / 2 else 0) + e / aw a / 2) 0).getLsbD
      (8 * (e % aw a) + r) = (v.extractLsb' (8 * ((if z then 8 else 0) + aw a * (e / aw a / 2) + e % aw a)) 8).getLsbD r := by
    intro v
    rw [getLsbD_lanes _ _ (hb 0 (by omega)) hm]
    simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    congr 1
    rcases haw with hh | hh | hh | hh <;> rw [hh] <;> cases z <;> simp <;> omega
  have hz0 := hz x
  have hz1 := hz y
  cases z <;> simp only [VPermOp.eval, getLsbD_ofLanes _ _ (show 8 * e + r < 128 by omega), hl,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz0 hz1 ⊢ <;>
    rw [getD_pairs _ _ _ _ _ hL, h1, h2] <;>
    by_cases hc : e / aw a % 2 = 0 <;> simp only [hc, ↓reduceIte] <;> assumption

theorem el_of_vbyte {w : Nat} (x : BitVec 128) (j r : Nat) (hr : r < w) :
    (x.extractLsb' (8 * w * j) (8 * w)).extractLsb' (8 * r) 8 = vbyte x (w * j + r) := by
  rw [vbyte_of_el x _ (show 0 < w by omega), show (w * j + r) / w = j by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add],
    show (w * j + r) % w = r by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]]

theorem setWidth_setWidth {n : Nat} (x : BitVec n) (h : n ≤ 128) : (x.setWidth 128).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega]

theorem h8_lanes_getD (x : BitVec 128) {i : Nat} (hi : i < 8) : (VArr.h8.lanes x).getD i 0 = (vhalf x i).setWidth 128 := by
  simp [VArr.lanes, List.getD_eq_getElem?_getD, hi]

theorem h8_lanes_length (x : BitVec 128) : (VArr.h8.lanes x).length = 8 := by simp [VArr.lanes]

/-! ## A plane -/

theorem vbyte_read16 (m : Mem) (a : Addr) {e : Nat} (he : e < 16) :
    vbyte (m.read a 16) e = m (a + BitVec.ofNat 64 e) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  rw [getLsbD_read m 16 a (8 * e + r) (by omega), show (8 * e + r) / 8 = e by omega,
    show (8 * e + r) % 8 = r by omega]

/-- A table of four registers, read from memory. -/
theorem tableByte_mem {v : VReg → BitVec 128} {n : VReg} {mem : Mem} {τ : Addr} {B : Nat}
    (h : ∀ j < 4, v (Nat.repeat VReg.succ j n) = mem.read (τ + BitVec.ofNat 64 (B + 16 * j)) 16)
    {idx : Nat} (hi : idx < 64) : tableByte v n idx = mem (τ + BitVec.ofNat 64 (B + idx)) := by
  rw [tableByte, h _ (by omega), vbyte_read16 _ _ (Nat.mod_lt _ (by omega)), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 3
  omega

/-- Byte `o` of the table at `τ`. -/
def tb (E : VG.Proof.Fe58.AArch64.Env) (τ : Addr) (o : Nat) : BitVec 8 := E.o (τ + BitVec.ofNat 64 o)

/-- What `plane r q` leaves: `r`'s bytes the table's, at the indices in `v20`, from `u + q`. -/
structure PlP (τ : Addr) (u : Nat) (r : VReg) (q : Nat) (m m' : M) : Prop where
  g : m'.g = m.g
  c : m'.c = m.c
  w : m'.w = m.w
  e : m'.e = m.e
  byt : ∀ i < 16, vbyte (m'.v r) i = tb m.e τ (u + q + (vbyte (m.v .v20) i).toNat)
  kept : ∀ z, z ≠ r → z ≠ .v16 → z ≠ .v17 → z ≠ .v18 → z ≠ .v19 → z ≠ .v23 → z ≠ .v24 → z ≠ .v25 → z ≠ .v26 →
    m'.v z = m.v z

theorem setV_g (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).g = m.g := rfl
theorem setV_c (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).c = m.c := rfl
theorem setV_w (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).w = m.w := rfl
theorem setV_e (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).e = m.e := rfl
theorem setV_v (m : M) (d : VReg) (x : BitVec 128) (z : VReg) :
    (m.setV d x).v z = if z = d then x else m.v z := rfl

theorem tbl_ex (x : Bool) (d n t : VReg) (m : M) :
    ex b (.vop (.tblN x 4 d n t)) m = some (m.setV d (ofVBytes fun i =>
      if (vbyte (m.v t) i).toNat < 16 * 4 then tableByte m.v n (vbyte (m.v t) i).toNat
      else if x then vbyte (m.v d) i else 0)) := by
  rfl

theorem plane_ok {N u q : Nat} {τ : Addr} {r : VReg} {is : List Instr} {m : M} {Q : M → Prop}
    (hr : r ≠ .v16 ∧ r ≠ .v17 ∧ r ≠ .v18 ∧ r ≠ .v19 ∧ r ≠ .v20 ∧ r ≠ .v21 ∧ r ≠ .v23 ∧ r ≠ .v24 ∧ r ≠ .v25 ∧ r ≠ .v26)
    (H : Tn N b m.e τ) (h9 : m.g .x9 = τ + BitVec.ofNat 64 u) (hq : q % 32 = 0 ∧ q ≤ 896) (hN : u + q + 128 ≤ N)
    (hI : ∀ i < 16, (vbyte (m.v .v20) i).toNat < 128)
    (h21 : ∀ i < 16, vbyte (m.v .v21) i = vbyte (m.v .v20) i - 64#8)
    (k : ∀ m', PlP τ u r q m m' → T b (.block is) m' Q) : T b (.block (plane r q ++ is)) m Q := by
  simp only [plane, List.cons_append, List.nil_append]
  refine T.ldpq ⟨by decide, by omega, by omega⟩ ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 16) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.ldpq ⟨by decide, by omega, by omega⟩ ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 32) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 32 + 16) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.ldpq ⟨by decide, by omega, by omega⟩ ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 64) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 64 + 16) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.ldpq ⟨by decide, by omega, by omega⟩ ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 96) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.cons (ldq_ok (by exact H) (by exact h9) (o := q + 96 + 16) (by omega) ⟨by omega, by omega⟩ _) ?_
  refine T.cons (tbl_ex _ _ _ _ _) ?_
  refine T.cons (tbl_ex _ _ _ _ _) ?_
  refine k _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [setV_g]
  · simp only [setV_c]
  · simp only [setV_w]
  · simp only [setV_e]
  · intro i hi
    obtain ⟨n16, n17, n18, n19, n20, n21, n23, n24, n25, n26⟩ := hr
    simp only [setV_v, setV_e, ↓reduceIte, vbyte_ofVBytes _ hi, reduceCtorEq, Ne.symm n21]
    have hI20 := hI i hi
    rw [h21 i hi]
    generalize vbyte (m.v .v20) i = I at hI20 ⊢
    have hs := BitVec.toNat_sub I 64#8
    simp only [BitVec.toNat_ofNat] at hs
    unfold tb
    by_cases c : I.toNat < 64
    · simp only [show ¬ (I - 64#8).toNat < 16 * 4 by omega, show I.toNat < 16 * 4 by omega, ↓reduceIte]
      rw [tableByte_mem (B := u + q) ?_ c]
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Nat.repeat, VReg.succ, setV_v, reduceCtorEq, ↓reduceIte] <;> congr 3 <;> omega
    · simp only [show (I - 64#8).toNat < 16 * 4 by omega, ↓reduceIte]
      rw [tableByte_mem (B := u + q + 64) ?_ (by omega), show u + q + 64 + (I - 64#8).toNat = u + q + I.toNat by omega]
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Nat.repeat, VReg.succ, setV_v, reduceCtorEq, ↓reduceIte, Ne.symm n23, Ne.symm n24,
          Ne.symm n25, Ne.symm n26] <;> congr 3 <;> omega
  · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8
    simp only [setV_v, h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

end VG.Proof.P384.AArch64.TreeLook
