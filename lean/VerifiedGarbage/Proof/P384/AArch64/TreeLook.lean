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
open VG.Proof.Fe58.AArch64 (T M ex ix_at)
open VG.Proof.Fe58.AArch64.Comb (Tn ldq_ok)
open VG.Impl.P384.AArch64.Tree (plane Q8 grp)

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

/-! ## A group of planes -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem iteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by simp [h]

theorem perm_ex (op : VPermOp) (a : VArr) (d n t : VReg) (m : M) :
    ex b (.vop (.perm op a d n t)) m = some (m.setV d (op.eval a (m.v n) (m.v t))) := rfl

theorem addImm_ex (d n : Reg) {i : Nat} (hi : i < 4096) (m : M) :
    ex b (.addImm .x d n i) m = some (m.set d (m.g n + BitVec.ofNat 64 i)) := by
  simp only [VG.Proof.Fe58.AArch64.ex, hi, ↓reduceIte]

/-- The vector registers a group writes. -/
def wg (z : VReg) : Bool :=
  [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v23, .v24, .v25, .v26, .v28, .v31].contains z

/-- The code of plane pair `t` of a group. -/
def pairC (t : Nat) : List Instr :=
  plane .v28 (256 * (t % 4)) ++ plane .v31 (256 * (t % 4) + 128) ++ [.vop (.perm .zip1 .b16 (Q8 t) .v28 .v31)] ++
    (if t % 4 = 3 then [.addImm .x .x9 .x9 1024] else [])

/-- After `k` pairs of planes of a group. -/
structure GI (τ : Addr) (u0 : Nat) (m0 : M) (k : Nat) (m : M) : Prop where
  x9 : m.g .x9 = τ + BitVec.ofNat 64 (u0 + 1024 * (k / 4))
  g : ∀ r, r ≠ .x9 → m.g r = m0.g r
  c : m.c = m0.c
  w : m.w = m0.w
  e : m.e = m0.e
  q : ∀ t < k, ∀ e < 16, vbyte (m.v (Q8 t)) e =
    tb m0.e τ (u0 + 256 * t + 128 * (e % 2) + (vbyte (m0.v .v20) (e / 2)).toNat)
  v : ∀ z, wg z = false → m.v z = m0.v z

theorem Q8_wg {t : Nat} (ht : t < 8) : wg (Q8 t) = true := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Q8_ne {t t' : Nat} (ht : t < 8) (ht' : t' < 8) (h : t' ≠ t) : Q8 t' ≠ Q8 t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show t' = 0 ∨ t' = 1 ∨ t' = 2 ∨ t' = 3 ∨ t' = 4 ∨ t' = 5 ∨ t' = 6 ∨ t' = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h | decide

theorem Q8_far {t : Nat} (ht : t < 8) : Q8 t ≠ .v16 ∧ Q8 t ≠ .v17 ∧ Q8 t ≠ .v18 ∧ Q8 t ≠ .v19 ∧ Q8 t ≠ .v20 ∧
    Q8 t ≠ .v21 ∧ Q8 t ≠ .v23 ∧ Q8 t ≠ .v24 ∧ Q8 t ≠ .v25 ∧ Q8 t ≠ .v26 ∧ Q8 t ≠ .v28 ∧ Q8 t ≠ .v31 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_ok {N u0 t : Nat} {τ : Addr} {is : List Instr} {m0 m : M} {Q : M → Prop}
    (ht : t < 8) (H : Tn N b m0.e τ) (hN : u0 + 2048 ≤ N)
    (hI : ∀ i < 16, (vbyte (m0.v .v20) i).toNat < 128)
    (h21 : ∀ i < 16, vbyte (m0.v .v21) i = vbyte (m0.v .v20) i - 64#8) (G : GI τ u0 m0 t m)
    (k : ∀ m', GI τ u0 m0 (t + 1) m' → T b (.block is) m' Q) : T b (.block (pairC t ++ is)) m Q := by
  have e20 : m.v .v20 = m0.v .v20 := G.v _ rfl
  have e21 : m.v .v21 = m0.v .v21 := G.v _ rfl
  simp only [pairC, List.append_assoc]
  refine plane_ok (N := N) (u := u0 + 1024 * (t / 4)) (by decide) (G.e ▸ H) G.x9 ⟨by omega, by omega⟩ (by omega)
    (e20 ▸ hI) (e20 ▸ e21 ▸ h21) fun m1 P1 => ?_
  have f20 : m1.v .v20 = m0.v .v20 := (P1.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans e20
  have f21 : m1.v .v21 = m0.v .v21 := (P1.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans e21
  refine plane_ok (N := N) (u := u0 + 1024 * (t / 4)) (by decide) (P1.e ▸ G.e ▸ H) (P1.g ▸ G.x9)
    ⟨by omega, by omega⟩ (by omega) (f20 ▸ hI) (f20 ▸ f21 ▸ h21) fun m2 P2 => ?_
  refine T.cons (perm_ex _ _ _ _ _ _) ?_
  obtain ⟨q16, q17, q18, q19, q20, q21, q23, q24, q25, q26, q28, q31⟩ := Q8_far ht
  generalize hm3 : m2.setV (Q8 t) (VPermOp.zip1.eval .b16 (m2.v .v28) (m2.v .v31)) = m3
  have g3 : m3.g = m.g := by rw [← hm3, setV_g, P2.g, P1.g]
  have c3 : m3.c = m0.c := by rw [← hm3, setV_c, P2.c, P1.c, G.c]
  have w3 : m3.w = m0.w := by rw [← hm3, setV_w, P2.w, P1.w, G.w]
  have e3 : m3.e = m0.e := by rw [← hm3, setV_e, P2.e, P1.e, G.e]
  have v3 : ∀ z, wg z = false → m3.v z = m0.v z := fun z hz => by
    have hne : ∀ y, wg y = true → z ≠ y := fun y hy e => by rw [e, hy] at hz; exact Bool.noConfusion hz
    rw [← hm3, setV_v, iteF (hne _ (Q8_wg ht)), P2.kept _ (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl)
      (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl), P1.kept _ (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl)
      (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl) (hne _ rfl), G.v _ hz]
  have q3 : ∀ t' < t + 1, ∀ e < 16, vbyte (m3.v (Q8 t')) e =
      tb m0.e τ (u0 + 256 * t' + 128 * (e % 2) + (vbyte (m0.v .v20) (e / 2)).toNat) := by
    intro t' ht' e he
    by_cases htt : t' = t
    · subst htt
      rw [← hm3, setV_v, iteT rfl]
      have z := vbyte_zip false .b16 (m2.v .v28) (m2.v .v31) he
      simp only [Bool.false_eq_true, ↓reduceIte, aw, Nat.div_one, Nat.mod_one, Nat.one_mul, Nat.zero_add,
        Nat.add_zero] at z
      rw [z]
      have h8 : e / 2 < 16 := by omega
      by_cases c : e % 2 = 0
      · rw [iteT c, P2.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), P1.byt _ h8, G.e, e20, c]
        congr 1; omega
      · rw [iteF c, P2.byt _ h8, P1.e, G.e, f20, show e % 2 = 1 by omega]
        congr 1; omega
    · rw [← hm3, setV_v, iteF (Q8_ne ht (by omega) htt)]
      have hz := Q8_far (show t' < 8 by omega)
      rw [P2.kept _ hz.2.2.2.2.2.2.2.2.2.2.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.1
        hz.2.2.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.2.2.1, P1.kept _ hz.2.2.2.2.2.2.2.2.2.2.1 hz.1 hz.2.1 hz.2.2.1
        hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.2.2.1]
      exact G.q t' (by omega) e he
  by_cases h3 : t % 4 = 3
  · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
    refine T.cons (addImm_ex _ _ (by decide) _) ?_
    refine k _ ⟨?_, fun r hr => ?_, c3, w3, e3, q3, v3⟩
    · simp only [M.set, ↓reduceIte]
      rw [g3, G.x9, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    · simp only [M.set, hr, ↓reduceIte, g3, G.g r hr]
  · simp only [h3, ↓reduceIte, List.nil_append]
    refine k _ ⟨?_, fun r hr => ?_, c3, w3, e3, q3, v3⟩
    · rw [g3, G.x9, show (t + 1) / 4 = t / 4 by omega]
    · rw [g3, G.g r hr]

/-! ## The transposition -/

theorem vbyte_zip1 (a : VArr) (x y : BitVec 128) {e : Nat} (he : e < 16) :
    vbyte (VPermOp.zip1.eval a x y) e =
      if e / aw a % 2 = 0 then vbyte x (aw a * (e / aw a / 2) + e % aw a)
      else vbyte y (aw a * (e / aw a / 2) + e % aw a) := by
  have := vbyte_zip false a x y he
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at this
  exact this

theorem vbyte_zip2 (a : VArr) (x y : BitVec 128) {e : Nat} (he : e < 16) :
    vbyte (VPermOp.zip2.eval a x y) e =
      if e / aw a % 2 = 0 then vbyte x (8 + aw a * (e / aw a / 2) + e % aw a)
      else vbyte y (8 + aw a * (e / aw a / 2) + e % aw a) := by
  have := vbyte_zip true a x y he
  simp only [↓reduceIte] at this
  exact this

/-- Entry `i` of the eight zipped planes `q`: zips of halfwords, words and doublewords. -/
def trOut (q : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  let z1 := VPermOp.zip1.eval
  let z2 := VPermOp.zip2.eval
  let a16 := z1 .h8 (q 0) (q 1); let a17 := z1 .h8 (q 2) (q 3)
  let a18 := z1 .h8 (q 4) (q 5); let a19 := z1 .h8 (q 6) (q 7)
  let a23 := z2 .h8 (q 0) (q 1); let a24 := z2 .h8 (q 2) (q 3)
  let a25 := z2 .h8 (q 4) (q 5); let a26 := z2 .h8 (q 6) (q 7)
  let b0 := z1 .s4 a16 a17; let b1 := z2 .s4 a16 a17; let b2 := z1 .s4 a18 a19
  let b3 := z2 .s4 a18 a19; let b4 := z1 .s4 a23 a24; let b5 := z1 .s4 a25 a26
  match i with
  | 0 => z1 .d2 b0 b2 | 1 => z2 .d2 b0 b2 | 2 => z1 .d2 b1 b3 | 3 => z2 .d2 b1 b3 | 4 => z1 .d2 b4 b5
  | _ => z2 .d2 b4 b5

theorem trOut_byte (q : Nat → BitVec 128) (F : Nat → Nat → BitVec 8)
    (hq : ∀ t < 8, ∀ e < 16, vbyte (q t) e = F (2 * t + e % 2) (e / 2)) {i k : Nat} (hi : i < 6) (hk : k < 16) :
    vbyte (trOut q i) k = F k i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
    k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [trOut, vbyte_zip1, vbyte_zip2, aw,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, hq, Nat.reduceLT, Nat.reduceEqDiff]

/-! ## A group -/

theorem strq_ex (t : VReg) (n : Reg) {u j o : Nat} (m : M) (h : m.g n = b + BitVec.ofNat 64 (8 * u)) (ho : o = 8 * j)
    (h16 : o % 16 = 0) (hj : u + j + 1 < 512) :
    ex b (.strq t n o) m = some ((m.put (u + j) (vdword (m.v t) 0)).put (u + j + 1) (vdword (m.v t) 1)) := by
  simp only [VG.Proof.Fe58.AArch64.ex, h16, ↓reduceIte, ix_at h j ho (by omega),
    ix_at h (j + 1) (show o + 8 = 8 * (j + 1) by omega) hj, Nat.add_assoc]

/-- The transposition and stores that end a group. -/
def trC : List Instr :=
  [.vop (.perm .zip1 .h8 .v16 .v0 .v1), .vop (.perm .zip1 .h8 .v17 .v2 .v3), .vop (.perm .zip1 .h8 .v18 .v4 .v5),
   .vop (.perm .zip1 .h8 .v19 .v6 .v7), .vop (.perm .zip2 .h8 .v23 .v0 .v1), .vop (.perm .zip2 .h8 .v24 .v2 .v3),
   .vop (.perm .zip2 .h8 .v25 .v4 .v5), .vop (.perm .zip2 .h8 .v26 .v6 .v7),
   .vop (.perm .zip1 .s4 .v0 .v16 .v17), .vop (.perm .zip2 .s4 .v1 .v16 .v17), .vop (.perm .zip1 .s4 .v2 .v18 .v19),
   .vop (.perm .zip2 .s4 .v3 .v18 .v19), .vop (.perm .zip1 .s4 .v4 .v23 .v24), .vop (.perm .zip1 .s4 .v5 .v25 .v26),
   .vop (.perm .zip1 .d2 .v16 .v0 .v2), .vop (.perm .zip2 .d2 .v17 .v0 .v2), .vop (.perm .zip1 .d2 .v18 .v1 .v3),
   .vop (.perm .zip2 .d2 .v19 .v1 .v3), .vop (.perm .zip1 .d2 .v23 .v4 .v5), .vop (.perm .zip2 .d2 .v24 .v4 .v5),
   .strq .v16 .x6 0, .strq .v17 .x6 384, .strq .v18 .x6 768, .strq .v19 .x6 1152, .strq .v23 .x6 1536,
   .strq .v24 .x6 1920]

theorem grp_eq : grp = pairC 0 ++ pairC 1 ++ pairC 2 ++ pairC 3 ++ pairC 4 ++ pairC 5 ++ pairC 6 ++ pairC 7 ++ trC := by
  simp only [grp, pairC, trC, List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]

/-- Entry `i`'s sixteen bytes of a group: byte `k` from plane `k`, at the entry's index. -/
def ent (E : VG.Proof.Fe58.AArch64.Env) (τ : Addr) (u0 : Nat) (I : BitVec 128) (i : Nat) : BitVec 128 :=
  ofVBytes fun k => tb E τ (u0 + 128 * k + (vbyte I i).toNat)

/-- What a group leaves: the six entries' bytes at words `w6 + 48 i`, `x9` on by `2048`. -/
structure GP (τ : Addr) (u0 : Nat) (m0 : M) (w6 : Nat) (m : M) : Prop where
  x9 : m.g .x9 = τ + BitVec.ofNat 64 (u0 + 2048)
  g : ∀ r, r ≠ .x9 → m.g r = m0.g r
  c : m.c = m0.c
  e : m.e = m0.e
  lo : ∀ i < 6, m.w (w6 + 48 * i) = vdword (ent m0.e τ u0 (m0.v .v20) i) 0
  hi : ∀ i < 6, m.w (w6 + 48 * i + 1) = vdword (ent m0.e τ u0 (m0.v .v20) i) 1
  w : ∀ j, (∀ i < 6, j ≠ w6 + 48 * i ∧ j ≠ w6 + 48 * i + 1) → m.w j = m0.w j
  v : ∀ z, wg z = false → m.v z = m0.v z

theorem trOut_ent {τ : Addr} {u0 : Nat} {m0 m : M} (G : GI τ u0 m0 8 m) {i : Nat} (hi : i < 6) :
    trOut (fun t => m.v (Q8 t)) i = ent m0.e τ u0 (m0.v .v20) i := by
  apply vbyte_ext; intro k hk
  rw [trOut_byte (fun t => m.v (Q8 t)) (fun k i => tb m0.e τ (u0 + 128 * k + (vbyte (m0.v .v20) i).toNat))
    (fun t ht e he => by rw [G.q t ht e he]; congr 2; omega) hi hk, ent, vbyte_ofVBytes _ hk]

theorem put_v (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).v = m.v := rfl
theorem put_g (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).g = m.g := rfl
theorem put_c (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).c = m.c := rfl
theorem put_e (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).e = m.e := rfl
theorem put_w (m : M) (i : Nat) (x : BitVec 64) (j : Nat) : (m.put i x).w j = if j = i then x else m.w j := rfl

theorem tr_ok {τ : Addr} {u0 w6 : Nat} {is : List Instr} {m0 m : M} {Q : M → Prop} (G : GI τ u0 m0 8 m)
    (h6 : m0.g .x6 = b + BitVec.ofNat 64 (8 * w6)) (hw : w6 + 48 * 5 + 1 < 512)
    (k : ∀ m', GP τ u0 m0 w6 m' → T b (.block is) m' Q) : T b (.block (trC ++ is)) m Q := by
  have h6' : m.g .x6 = b + BitVec.ofNat 64 (8 * w6) := (G.g _ (by decide)).trans h6
  have o0 := trOut_ent G (i := 0) (by decide)
  have o1 := trOut_ent G (i := 1) (by decide)
  have o2 := trOut_ent G (i := 2) (by decide)
  have o3 := trOut_ent G (i := 3) (by decide)
  have o4 := trOut_ent G (i := 4) (by decide)
  have o5 := trOut_ent G (i := 5) (by decide)
  simp only [trOut, Q8, List.getD_cons_succ, List.getD_cons_zero] at o0 o1 o2 o3 o4 o5
  simp only [trC, List.cons_append, List.nil_append]
  iterate 20 refine T.cons (perm_ex _ _ _ _ _ _) ?_
  refine T.cons (strq_ex _ _ (j := 0) _ h6' rfl (by decide) (by omega)) ?_
  refine T.cons (strq_ex _ _ (j := 48) _ h6' rfl (by decide) (by omega)) ?_
  refine T.cons (strq_ex _ _ (j := 96) _ h6' rfl (by decide) (by omega)) ?_
  refine T.cons (strq_ex _ _ (j := 144) _ h6' rfl (by decide) (by omega)) ?_
  refine T.cons (strq_ex _ _ (j := 192) _ h6' rfl (by decide) (by omega)) ?_
  refine T.cons (strq_ex _ _ (j := 240) _ h6' rfl (by decide) (by omega)) ?_
  refine k _ ⟨?_, fun r hr => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun z hz => ?_⟩
  · simp only [put_g, setV_g]; exact G.x9
  · simp only [put_g, setV_g]; exact G.g r hr
  · simp only [put_c, setV_c]; exact G.c
  · simp only [put_e, setV_e]; exact G.e
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [put_w, put_v, setV_v, reduceCtorEq, ↓reduceIte, Nat.add_left_cancel_iff, Nat.add_assoc,
        Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, Nat.add_zero, Nat.mul_zero, Nat.left_eq_add, o0, o1, o2, o3, o4, o5]
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [put_w, put_v, setV_v, reduceCtorEq, ↓reduceIte, Nat.add_left_cancel_iff, Nat.add_assoc,
        Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, Nat.add_zero, Nat.mul_zero, o0, o1, o2, o3, o4, o5]
  · have a0 := hj 0 (by decide); have a1 := hj 1 (by decide); have a2 := hj 2 (by decide)
    have a3 := hj 3 (by decide); have a4 := hj 4 (by decide); have a5 := hj 5 (by decide)
    simp only [Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.mul_zero] at a0 a1 a2 a3 a4 a5
    simp only [put_w, put_v, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1,
      a3.2, a4.1, a4.2, a5.1, a5.2, ↓reduceIte]
    exact congrFun G.w j
  · have hne : ∀ y, wg y = true → z ≠ y := fun y hy e => by rw [e, hy] at hz; exact Bool.noConfusion hz
    simp only [put_v, setV_v, hne .v0 rfl, hne .v1 rfl, hne .v2 rfl, hne .v3 rfl, hne .v4 rfl, hne .v5 rfl,
      hne .v16 rfl, hne .v17 rfl, hne .v18 rfl, hne .v19 rfl, hne .v23 rfl, hne .v24 rfl, hne .v25 rfl, hne .v26 rfl,
      ↓reduceIte]
    exact G.v z hz

theorem grp_ok {N u0 w6 : Nat} {τ : Addr} {is : List Instr} {m : M} {Q : M → Prop}
    (H : Tn N b m.e τ) (hN : u0 + 2048 ≤ N) (hI : ∀ i < 16, (vbyte (m.v .v20) i).toNat < 128)
    (h21 : ∀ i < 16, vbyte (m.v .v21) i = vbyte (m.v .v20) i - 64#8)
    (h9 : m.g .x9 = τ + BitVec.ofNat 64 u0) (h6 : m.g .x6 = b + BitVec.ofNat 64 (8 * w6)) (hw : w6 + 48 * 5 + 1 < 512)
    (k : ∀ m', GP τ u0 m w6 m' → T b (.block is) m' Q) : T b (.block (grp ++ is)) m Q := by
  rw [grp_eq]
  simp only [List.append_assoc]
  have G0 : GI τ u0 m 0 m := ⟨by rw [h9]; rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ h => absurd h (by omega),
    fun _ _ => rfl⟩
  exact pair_ok (by decide) H hN hI h21 G0 fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G => tr_ok G h6 hw k

end VG.Proof.P384.AArch64.TreeLook
