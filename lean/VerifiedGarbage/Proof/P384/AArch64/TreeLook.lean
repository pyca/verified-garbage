module

-- separate module: the table lookups and the columns' steps (`TreeSteps`) are independent proofs that build in parallel

public import VerifiedGarbage.Impl.P384.AArch64.Tree
public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Proof.P384.AArch64.Window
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

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.TreeLook

open VG VG.AArch64
open VG.Proof.Fe58.AArch64 (Area T M ex ix_atN)
open VG.Proof.Fe58.AArch64.Comb (Tn ldq_ok)
open VG.Impl.P384.AArch64.Tree (plane Q8 grp look BUF TGT colPtr moveSigned DW idxs)
open VG.Impl.P384.AArch64 (ld2 sto prime d6 ps pick PA)
open VG.Impl.Mont.AArch64.P384Field (tl subs)
open VG.Proof.Mont.AArch64.P384Field (p regsVal_keep)
open VG.Proof.Mont.AArch64 (regsVal)
open VG.Proof.Ed25519.AArch64 (Keeps)
open VG.Proof.Fe58.AArch64 (Kp)

/-- An area with room for the comb's six columns, up to word 466. -/
structure Room extends Area where
  room : 466 ≤ n

instance : CoeOut Room Area := ⟨Room.toArea⟩

variable {b : Room}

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
    by_cases hc : e / aw a % 2 = 0 <;> simp only [hc, ↓reduceIte] <;> with_reducible assumption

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

theorem strq_ex (t : VReg) (n : Reg) {u j o : Nat} (m : M) (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o = 8 * j)
    (h16 : o % 16 = 0) (hj : u + j + 1 < b.n) :
    ex b (.strq t n o) m = some ((m.put (u + j) (vdword (m.v t) 0)).put (u + j + 1) (vdword (m.v t) 1)) := by
  simp only [VG.Proof.Fe58.AArch64.ex, h16, ↓reduceIte, ix_atN h j ho (by omega),
    ix_atN h (j + 1) (show o + 8 = 8 * (j + 1) by omega) hj, Nat.add_assoc]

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
    (h6 : m0.g .x6 = b.base + BitVec.ofNat 64 (8 * w6)) (hw : w6 + 48 * 5 + 1 < b.n)
    (k : ∀ m', GP τ u0 m0 w6 m' → T b (.block is) m' Q) : T b (.block (trC ++ is)) m Q := by
  have h6' : m.g .x6 = b.base + BitVec.ofNat 64 (8 * w6) := (G.g _ (by decide)).trans h6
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
    (h9 : m.g .x9 = τ + BitVec.ofNat 64 u0) (h6 : m.g .x6 = b.base + BitVec.ofNat 64 (8 * w6)) (hw : w6 + 48 * 5 + 1 < b.n)
    (k : ∀ m', GP τ u0 m w6 m' → T b (.block is) m' Q) : T b (.block (grp ++ is)) m Q := by
  rw [grp_eq]
  simp only [List.append_assoc]
  have G0 : GI τ u0 m 0 m := ⟨by rw [h9]; rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ h => absurd h (by omega),
    fun _ _ => rfl⟩
  exact pair_ok (by decide) H hN hI h21 G0 fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G =>
    pair_ok (by decide) H hN hI h21 G fun _ G => pair_ok (by decide) H hN hI h21 G fun _ G => tr_ok G h6 hw k

/-! ## The lookup loops -/

/-- Comb `c`'s indices, from `TGT + 16 c`. -/
def Ix (m0 : M) (c : Nat) : BitVec 128 := ofVDwords (m0.w (170 + 2 * c)) (m0.w (171 + 2 * c))

/-- The words of the first `n` groups (`6 c + g` for group `g` of comb `c`): entry `i`'s at `178 + 48 i + 2 n'`. -/
structure LW (τ : Addr) (m0 : M) (n : Nat) (m : M) : Prop where
  dn : ∀ n' < n, ∀ i < 6, ∀ h < 2, m.w (178 + 48 * i + 2 * n' + h) = vdword (ent m0.e τ (2048 * n') (Ix m0 (n' / 6)) i) h
  un : ∀ j, (∀ n' < n, ∀ i < 6, ∀ h < 2, j ≠ 178 + 48 * i + 2 * n' + h) → m.w j = m0.w j

theorem set_g (m : M) (d : Reg) (x : BitVec 64) (r : Reg) : (m.set d x).g r = if r = d then x else m.g r := rfl
theorem set_v (m : M) (d : Reg) (x : BitVec 64) : (m.set d x).v = m.v := rfl
theorem set_w (m : M) (d : Reg) (x : BitVec 64) : (m.set d x).w = m.w := rfl
theorem set_e (m : M) (d : Reg) (x : BitVec 64) : (m.set d x).e = m.e := rfl
theorem set_c (m : M) (d : Reg) (x : BitVec 64) : (m.set d x).c = m.c := rfl

theorem subImm_ex (d n : Reg) {i : Nat} (hi : i < 4096) (m : M) :
    ex b (.subImm .x d n i) m = some (m.set d (m.g n - BitVec.ofNat 64 i)) := by
  simp only [VG.Proof.Fe58.AArch64.ex, hi, ↓reduceIte]

/-- One group of the inner loop. -/
theorem body_ok {n : Nat} {τ : Addr} {m0 m : M} (hn : n < 24) (H : Tn (2048 * 24) b m0.e τ) (he : m.e = m0.e)
    (hv20 : m.v .v20 = Ix m0 (n / 6)) (hI : ∀ i < 16, (vbyte (Ix m0 (n / 6)) i).toNat < 128)
    (h21 : ∀ i < 16, vbyte (m.v .v21) i = vbyte (m.v .v20) i - 64#8)
    (h9 : m.g .x9 = τ + BitVec.ofNat 64 (2048 * n)) (h6 : m.g .x6 = b.base + BitVec.ofNat 64 (8 * (178 + 2 * n)))
    (L : LW τ m0 n m) :
    T b (.block (grp ++ ([.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1] : List Instr))) m fun m' =>
      m'.g .x9 = τ + BitVec.ofNat 64 (2048 * (n + 1)) ∧
      m'.g .x6 = b.base + BitVec.ofNat 64 (8 * (178 + 2 * (n + 1))) ∧
      m'.g .x5 = m.g .x5 - 1 ∧
      (∀ r, r ≠ .x9 → r ≠ .x6 → r ≠ .x5 → m'.g r = m.g r) ∧
      m'.c = m.c ∧ m'.e = m.e ∧ (∀ z, wg z = false → m'.v z = m.v z) ∧ LW τ m0 (n + 1) m' := by
  refine grp_ok (N := 2048 * 24) (u0 := 2048 * n) (w6 := 178 + 2 * n) (he ▸ H) (by omega) (hv20 ▸ hI) h21 h9 h6
    (by have := b.room; omega) fun m1 P => ?_
  refine T.cons (addImm_ex _ _ (by decide) _) (T.cons (subImm_ex _ _ (by decide) _) (T.nil ?_))
  have g1 : ∀ r, r ≠ .x9 → m1.g r = m.g r := P.g
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => ?_, P.c, P.e, P.v, ⟨fun n' hn' i hi h hh => ?_, fun j hj => ?_⟩⟩
  · simp only [set_g, reduceCtorEq, ↓reduceIte, P.x9, Nat.mul_succ]
  · simp only [set_g, reduceCtorEq, ↓reduceIte]
    rw [g1 .x6 (by decide), h6, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · simp only [set_g, reduceCtorEq, ↓reduceIte]
    rw [g1 .x5 (by decide)]; rfl
  · simp only [set_g, h2, h3, ↓reduceIte, g1 r h1]
  · simp only [set_w]
    by_cases hnn : n' = n
    · subst hnn
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, show 178 + 48 * i + 2 * n' = 178 + 2 * n' + 48 * i by omega, P.lo i hi, he, hv20]
      · rw [show 178 + 48 * i + 2 * n' + 1 = 178 + 2 * n' + 48 * i + 1 by omega, P.hi i hi, he, hv20]
    · rw [P.w _ fun i' _ => ⟨by omega, by omega⟩]
      exact L.dn n' (by omega) i hi h hh
  · simp only [set_w]
    rw [P.w _ fun i' hi' => ⟨by have := hj n (by omega) i' hi' 0 (by decide); omega,
      by have := hj n (by omega) i' hi' 1 (by decide); omega⟩]
    exact L.un j fun n' hn' i hi h hh => hj n' (by omega) i hi h hh

/-- The inner loop of comb `c`, `k` groups left. -/
structure II (τ : Addr) (m0 mB : M) (c k : Nat) (m : M) : Prop where
  x5 : m.g .x5 = BitVec.ofNat 64 k
  le : k ≤ 6
  x9 : m.g .x9 = τ + BitVec.ofNat 64 (2048 * (6 * c + (6 - k)))
  x6 : m.g .x6 = b.base + BitVec.ofNat 64 (8 * (178 + 2 * (6 * c + (6 - k))))
  g : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x9 → m.g r = mB.g r
  cy : m.c = mB.c
  e : m.e = m0.e
  v : ∀ z, wg z = false → m.v z = mB.v z
  L : LW τ m0 (6 * c + (6 - k)) m

theorem ofNat_eq_zero_iff {i : Nat} (hi : i < 6) : BitVec.ofNat 64 i = 0 ↔ i = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem inner_ok {τ : Addr} {m0 mB : M} {c : Nat} (hc : c < 4) (H : Tn (2048 * 24) b m0.e τ)
    (hI : ∀ i < 16, (vbyte (Ix m0 c) i).toNat < 128) (hv20 : mB.v .v20 = Ix m0 c)
    (h21 : ∀ i < 16, vbyte (mB.v .v21) i = vbyte (mB.v .v20) i - 64#8) (I6 : II (b := b) τ m0 mB c 6 mB) :
    T b (.loop (.block (grp ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5)) mB
      fun m' => II (b := b) τ m0 mB c 0 m' := by
  refine T.loop (n := 5) (fun k m => II (b := b) τ m0 mB c k m) (fun i m J => ?_) (fun _ h => h) I6
  have g6 : (6 * c + (6 - (i + 1))) / 6 = c := by have := J.le; omega
  have e20 : m.v .v20 = mB.v .v20 := J.v _ rfl
  have e21 : m.v .v21 = mB.v .v21 := J.v _ rfl
  refine T.mono (body_ok (n := 6 * c + (6 - (i + 1))) (by have := J.le; omega) H J.e (by rw [e20, hv20, g6])
    (by rw [g6]; exact hI) (by rw [e20, e21]; exact h21) J.x9 J.x6 J.L) fun m' ⟨q9, q6, q5, qg, qc, qe, qv, qL⟩ => ?_
  have hi6 : i < 6 := by have := J.le; omega
  have q5' : m'.g .x5 = BitVec.ofNat 64 i := by
    rw [q5, J.x5, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  refine ⟨⟨q5', by omega, ?_, ?_, fun r h1 h2 h3 => ?_, qc.trans J.cy, qe.trans J.e, fun z hz => (qv z hz).trans (J.v z hz),
    ?_⟩, ?_⟩
  · rw [q9]; congr 3; omega
  · rw [q6]; congr 4; omega
  · rw [qg r h3 h2 h1, J.g r h1 h2 h3]
  · rw [show 6 * c + (6 - i) = 6 * c + (6 - (i + 1)) + 1 by omega]; exact qL
  · rw [q5']; exact ofNat_eq_zero_iff hi6

theorem ldrqA_ex (t : VReg) (n : Reg) {u j o : Nat} (m : M) (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o = 8 * j)
    (h16 : o % 16 = 0) (hj : u + j + 1 < b.n) :
    ex b (.ldrq t n o) m = some (m.setV t (ofVDwords (m.w (u + j)) (m.w (u + j + 1)))) := by
  simp only [VG.Proof.Fe58.AArch64.ex, h16, ↓reduceIte, ix_atN h j ho (by omega),
    ix_atN h (j + 1) (show o + 8 = 8 * (j + 1) by omega) hj, Nat.add_assoc]

theorem moviB_ex (d : VReg) (m : M) :
    ex b (.vop (.moviB d 64)) m = some (m.setV d (ofVBytes fun _ => BitVec.ofNat 8 64)) := rfl

theorem subB_ex (d n t : VReg) (m : M) :
    ex b (.vop (.sub .b16 d n t)) m = some (m.setV d (ofVBytes fun e => vbyte (m.v n) e - vbyte (m.v t) e)) := rfl

theorem movz_ex (d : Reg) (i : BitVec 16) (m : M) : ex b (.movz .x d i 0) m = some (m.set d (i.setWidth 64)) := rfl

theorem adrSym_ex (d : Reg) (s : String) (m : M) : ex b (.adrSym d s) m = some (m.set d (m.e.sy s)) := rfl

/-- The outer loop, `k` combs left. -/
structure OI (τ : Addr) (m0 : M) (k : Nat) (m : M) : Prop where
  x7 : m.g .x7 = BitVec.ofNat 64 k
  le : k ≤ 4
  x8 : m.g .x8 = b.base + BitVec.ofNat 64 (8 * (170 + 2 * (4 - k)))
  x9 : m.g .x9 = τ + BitVec.ofNat 64 (2048 * (6 * (4 - k)))
  x6 : m.g .x6 = b.base + BitVec.ofNat 64 (8 * (178 + 2 * (6 * (4 - k))))
  g : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → m.g r = m0.g r
  cy : m.c = m0.c
  e : m.e = m0.e
  v : ∀ z, wg z = false → z ≠ .v20 → z ≠ .v21 → m.v z = m0.v z
  L : LW τ m0 (6 * (4 - k)) m

theorem outer_rest {τ : Addr} {m0 m mB : M} {i : Nat} (hi4 : i < 4) (H : Tn (2048 * 24) b m0.e τ)
    (hI : ∀ c < 4, ∀ i < 16, (vbyte (Ix m0 c) i).toNat < 128) (J : OI (b := b) τ m0 (i + 1) m)
    (b5 : mB.g .x5 = 6) (b8 : mB.g .x8 = b.base + BitVec.ofNat 64 (8 * (170 + 2 * (4 - i))))
    (bg : ∀ r, r ≠ .x5 → r ≠ .x8 → mB.g r = m.g r) (bc : mB.c = m.c) (be : mB.e = m.e) (bw : mB.w = m.w)
    (b20 : mB.v .v20 = Ix m0 (3 - i)) (b21 : ∀ e < 16, vbyte (mB.v .v21) e = vbyte (mB.v .v20) e - 64#8)
    (bv : ∀ z, z ≠ .v20 → z ≠ .v21 → mB.v z = m.v z) :
    T b (.seq (.loop (.block (grp ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5))
        (.block [.subImm .x .x7 .x7 1])) mB
      fun m' => OI (b := b) τ m0 i m' ∧ (m'.g .x7 = 0 ↔ i = 0) := by
  have I6 : II (b := b) τ m0 mB (3 - i) 6 mB := by
    refine ⟨b5, Nat.le_refl _, ?_, ?_, fun _ _ _ _ => rfl, rfl, be.trans J.e, fun _ _ => rfl, ?_⟩
    · rw [bg _ (by decide) (by decide), J.x9]; congr 3; omega
    · rw [bg _ (by decide) (by decide), J.x6]; congr 3; omega
    · rw [show 6 * (3 - i) + (6 - 6) = 6 * (4 - (i + 1)) by omega]
      exact ⟨fun n' hn' i' hi' h hh => by rw [bw]; exact J.L.dn n' hn' i' hi' h hh,
        fun j hj => by rw [bw]; exact J.L.un j hj⟩
  refine T.seq (T.mono (inner_ok (by omega) H (hI _ (by omega)) b20 b21 I6) fun m1 K => ?_)
  refine T.cons (subImm_ex _ _ (by decide) _) (T.nil ⟨⟨?_, by omega, ?_, ?_, ?_, fun r h5 h6 h7 h8 h9 => ?_,
    K.cy.trans (bc.trans J.cy), K.e, fun z hz h20 h21 => ?_, ?_⟩, ?_⟩)
  · simp only [set_g, ↓reduceIte]
    rw [K.g _ (by decide) (by decide) (by decide), bg _ (by decide) (by decide), J.x7, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · simp only [set_g, reduceCtorEq, ↓reduceIte]
    rw [K.g _ (by decide) (by decide) (by decide), b8]
  · simp only [set_g, reduceCtorEq, ↓reduceIte]
    rw [K.x9]; congr 3; omega
  · simp only [set_g, reduceCtorEq, ↓reduceIte]
    rw [K.x6]; congr 4; omega
  · simp only [set_g, h7, ↓reduceIte]
    rw [K.g r h5 h6 h9, bg r h5 h8, J.g r h5 h6 h7 h8 h9]
  · simp only [set_v]
    rw [K.v z hz, bv z h20 h21, J.v z hz h20 h21]
  · rw [show 6 * (4 - i) = 6 * (3 - i) + (6 - 0) by omega]
    exact ⟨fun n' hn' i' hi' h hh => K.L.dn n' hn' i' hi' h hh, fun j hj => K.L.un j hj⟩
  · simp only [set_g, ↓reduceIte]
    rw [K.g _ (by decide) (by decide) (by decide), bg _ (by decide) (by decide), J.x7, BitVec.ofNat_add,
      BitVec.add_sub_cancel]
    exact ofNat_eq_zero_iff (by omega)

theorem outer_body {τ : Addr} {m0 m : M} {i : Nat} (H : Tn (2048 * 24) b m0.e τ)
    (hI : ∀ c < 4, ∀ i < 16, (vbyte (Ix m0 c) i).toNat < 128) (J : OI (b := b) τ m0 (i + 1) m) :
    T b (.seq (.block [.ldrq .v20 .x8 0, .addImm .x .x8 .x8 16, .vop (.moviB .v21 64), .vop (.sub .b16 .v21 .v20 .v21),
        .movz .x .x5 6 0])
      (.seq (.loop (.block (grp ++ [.addImm .x .x6 .x6 16, .subImm .x .x5 .x5 1])) (.nonzero .x .x5))
        (.block [.subImm .x .x7 .x7 1]))) m
      fun m' => OI (b := b) τ m0 i m' ∧ (m'.g .x7 = 0 ↔ i = 0) := by
  have hi4 : i < 4 := by have := J.le; omega
  refine T.seq (T.cons (ldrqA_ex _ _ (j := 0) _ J.x8 rfl (by decide) (by have := b.room; omega)) ?_)
  refine T.cons (addImm_ex _ _ (by decide) _) (T.cons (moviB_ex _ _) (T.cons (subB_ex _ _ _ _)
    (T.cons (movz_ex _ _ _) (T.nil ?_))))
  have w0 : ∀ j, j < 178 → m.w j = m0.w j := fun j hj => J.L.un j fun _ _ _ _ _ _ => by omega
  refine outer_rest hi4 H hI J ?_ ?_ (fun r h5 h8 => ?_) rfl rfl rfl ?_ (fun e he => ?_) (fun z h20 h21 => ?_)
  · simp only [set_g, ↓reduceIte]; rfl
  · simp only [set_g, reduceCtorEq, ↓reduceIte, setV_g]
    rw [J.x8, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  · simp only [set_g, h5, h8, ↓reduceIte, setV_g]
  · simp only [set_v, setV_v, reduceCtorEq, ↓reduceIte, Ix]
    rw [w0 _ (by omega), w0 _ (by omega), show 170 + 2 * (4 - (i + 1)) + 0 = 170 + 2 * (3 - i) by omega,
      show 170 + 2 * (3 - i) + 1 = 171 + 2 * (3 - i) by omega]
  · simp only [set_v, setV_v, reduceCtorEq, ↓reduceIte, vbyte_ofVBytes _ he]
  · simp only [set_v, setV_v, h20, h21, ↓reduceIte]

theorem LW.congr {τ : Addr} {n m m' : M} {k : Nat} (he : n.e = m.e) (hw : n.w = m.w) (L : LW τ n k m') :
    LW τ m k m' := by
  obtain ⟨dn, un⟩ := L
  exact ⟨fun n' hn' i hi h hh => by rw [dn n' hn' i hi h hh, he, Ix, Ix, hw],
    fun j hj => by rw [un j hj, hw]⟩

/-- What the lookups leave: every entry's words, and the registers they use. -/
structure LP (m m' : M) : Prop where
  L : LW (m.e.sy "VG_P384_TREE") m 24 m'
  e : m'.e = m.e
  g : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x16 → r ≠ .x17 → r ≠ .x30 → m'.g r = m.g r
  v : ∀ z, wg z = false → z ≠ .v20 → z ≠ .v21 → m'.v z = m.v z

theorem look_ok {m : M} {Q : M → Prop} (hx0 : m.g .x0 = b) (H : Tn (2048 * 24) b m.e (m.e.sy "VG_P384_TREE"))
    (hI : ∀ c < 4, ∀ i < 16, (vbyte (Ix m c) i).toNat < 128) (k : ∀ m', LP m m' → Q m') : T b look m Q := by
  refine T.callE fun n ng nv nw ne => ?_
  have hIn : ∀ c < 4, ∀ i < 16, (vbyte (Ix n c) i).toNat < 128 := by
    intro c hc i hi; rw [Ix, nw]; exact hI c hc i hi
  have Hn : Tn (2048 * 24) b n.e (n.e.sy "VG_P384_TREE") := ne ▸ H
  refine T.seq (T.cons (adrSym_ex _ _ _) (T.cons (addImm_ex _ _ (by decide) _) (T.cons (addImm_ex _ _ (by decide) _)
    (T.cons (movz_ex _ _ _) (T.nil ?_)))))
  have hQ : ∀ m', OI (b := b) (n.e.sy "VG_P384_TREE") n 0 m' → m'.g .x30 = n.g .x30 ∧ Q m' := by
    intro m' J
    refine ⟨J.g _ (by decide) (by decide) (by decide) (by decide) (by decide),
      k m' ⟨LW.congr ne nw (by rw [← ne]; exact J.L), J.e.trans ne, fun r h5 h6 h7 h8 h9 h16 h17 h30 => ?_,
        fun z hz h20 h21 => ?_⟩⟩
    · rw [J.g r h5 h6 h7 h8 h9]; exact ng r h30 h16 h17
    · rw [J.v z hz h20 h21, nv]
  refine T.loop (n := 3) (fun k m' => OI (b := b) (n.e.sy "VG_P384_TREE") n k m') (fun i m' J => outer_body Hn hIn J)
    hQ ?_
  have h0 : n.g .x0 = b := (ng _ (by decide) (by decide) (by decide)).trans hx0
  refine ⟨?_, by omega, ?_, ?_, ?_, fun r h5 h6 h7 h8 h9 => ?_, rfl, rfl, fun _ _ _ _ => rfl,
    ⟨fun _ h => absurd h (by omega), fun _ _ => rfl⟩⟩
  · simp only [set_g, ↓reduceIte]; rfl
  · simp only [set_g, reduceCtorEq, ↓reduceIte, h0]; rfl
  · simp only [set_g, reduceCtorEq, ↓reduceIte, BitVec.ofNat_eq_ofNat]; exact (BitVec.add_zero _).symm
  · simp only [set_g, reduceCtorEq, ↓reduceIte, h0]; rfl
  · simp only [set_g, h6, h7, h8, h9, ↓reduceIte]

/-! ## Moving a column's entries to slots -/

theorem jArith : ∀ j < 13, ((BitVec.ofNat 64 j - ((BitVec.ofNat 64 j * 43#64) >>> 8) * 6#64) <<< 8) +
    ((BitVec.ofNat 64 j - ((BitVec.ofNat 64 j * 43#64) >>> 8) * 6#64) <<< 7) = BitVec.ofNat 64 (384 * (j % 6)) := by
  decide

theorem jShl : ∀ j < 13, BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (8 * (4 * j)) := by decide

/-- The code before the combs' moves: `x3` to the column's entries, `x4` to its digits. -/
def mvPre : List Instr :=
  colPtr ++ [.movz .x .x3 43 0, .mul .x .x3 .x2 .x3, .lsr .x .x3 .x3 8, .movz .x .x5 6 0, .mul .x .x3 .x3 .x5,
    .sub .x .x2 .x2 .x3, .lsl .x .x3 .x2 8, .lsl .x .x2 .x2 7, .add .x .x3 .x3 .x2, .add .x .x3 .x3 .x0,
    .addImm .x .x3 .x3 BUF]

theorem mvPre_ok {m : M} {j : Nat} {is : List Instr} {Q : M → Prop} (hj : j < 13) (h0 : m.g .x0 = b)
    (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j)
    (k : ∀ m', m'.g .x3 = b.base + BitVec.ofNat 64 (8 * (178 + 48 * (j % 6))) → m'.g .x4 = b.base + BitVec.ofNat 64 (8 * (4 * j)) →
      (∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → m'.g r = m.g r) → m'.v = m.v → m'.w = m.w → m'.e = m.e →
      m'.c = m.c → T b (.block is) m' Q) :
    T b (.block (mvPre ++ is)) m Q := by
  simp only [mvPre, colPtr, List.cons_append, List.nil_append]
  iterate 14 refine T.cons rfl ?_
  refine k _ ?_ ?_ (fun r h2 h3 h4 h5 => ?_) rfl rfl rfl rfl
  · simp only [set_g, ↓reduceIte, reduceCtorEq, h30, h0]
    rw [show BitVec.setWidth 64 (43 : BitVec 16) = 43#64 from rfl, show BitVec.setWidth 64 (6 : BitVec 16) = 6#64 from rfl,
      jArith j hj, BitVec.add_comm _ b.base, BitVec.add_assoc, ← BitVec.ofNat_add, BUF]
    congr 2; omega
  · simp only [set_g, ↓reduceIte, reduceCtorEq, h30, h0, jShl j hj, BitVec.add_comm]
  · simp only [set_g, h2, h3, h4, h5, ↓reduceIte]

/-- Comb `c`'s move. -/
def mvT (c : Nat) : List Instr :=
  ld2 .x3 tl (96 * c + 48) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x5 tl d6 ++
    sto tl (4 + c)

def mv1 (flip : Bool) (c : Nat) : List Instr :=
  ld2 .x3 tl (96 * c) ++ (sto tl c ++ ([.ldr .x .x5 .x4 (DW + 8 * c), .lsr .x .x5 .x5 7] ++
    ((if flip then [.movz .x .x6 1 0, .sub .x .x5 .x6 .x5] else []) ++ mvT c)))

theorem moveSigned_eq (flip : Bool) : moveSigned flip = mvPre ++ (mv1 flip 0 ++ mv1 flip 1 ++ mv1 flip 2 ++ mv1 flip 3) := by
  simp only [moveSigned, mvPre, mv1, mvT, List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]

/-- What a comb's move may change. -/
abbrev mvR : List Reg := [.x17, .x22, .x23, .x11, .x12, .x13, .x1, .x2, .x8, .x9, .x10, .x16, .x5, .x6, .x24, .x14, .x15,
  .x21, .x20, .x26]

theorem ld2_nv (o : Nat) : ∀ i ∈ ld2 .x3 tl o, (vdstOf i).isNone = true := by
  intro i hi
  simp only [ld2, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

theorem mvTail_ok {m : M} {c u3 : Nat} (hc : c < 4) (h0 : m.g .x0 = b)
    (h3 : m.g .x3 = b.base + BitVec.ofNat 64 (8 * u3)) (hu3 : 48 ≤ u3 ∧ u3 + 48 ≤ b.n) (hy : wv m.w (u3 + 12 * c + 6) 6 ≤ p) :
    T b (.block (mvT c)) m fun m' =>
      wv m'.w (6 * (4 + c)) 6 = (if 1 ≤ (m.g .x5).toNat then p - wv m.w (u3 + 12 * c + 6) 6 else wv m.w (u3 + 12 * c + 6) 6) ∧
      Kp mvR (fun i => 6 * (4 + c) ≤ i ∧ i < 6 * (4 + c) + 6) m m' := by
  have hv : ∀ i ∈ ld2 .x3 tl (96 * c + 48) ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++
      pick .x5 tl d6, (vdstOf i).isNone = true := by
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (((h | h) | h) | h) | h
    · exact ld2_nv _ i h
    all_goals revert i; decide
  unfold mvT
  refine T.app (T.mono (T.keep (W := mvR) (P := fun g => rv g tl = (if 1 ≤ (m.g .x5).toNat then
      p - wv m.w (u3 + 12 * c + 6) 6 else wv m.w (u3 + 12 * c + 6) 6)) hv fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ =>
    T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl (n := 4 + c) (sl48 (by omega))) fun m2 ⟨e2, k2⟩ =>
      ⟨e2.trans e1, (k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => h⟩)
  subst hm
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ld2_ok tl (a := 96 * c + 48) (by decide) (ptr_at hs (r := .x3) (u := u3) (n := 384) h3 (by omega))
      (by simp only [List.length]; omega) (by omega) (by simp only [List.length]; omega) (by decide) (by decide))
      fun s1 ⟨e1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (m1_ok s1) fun s2 ⟨e2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e2) fun s3 ⟨e3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 d6 ps tl) fun s4 ⟨e4, k4⟩ => ?_
  refine WP.mono (pick_ok .x5 tl d6) fun s5 ⟨e5, k5⟩ => ⟨?_, ?_⟩
  · have a1 : regsVal s1 tl = wv (VG.Proof.Fe58.AArch64.look b s).w (u3 + 12 * c + 6) 6 := by
      rw [e1, show tl.length = 6 from rfl, words_wv rfl 6 (96 * c + 48) (by omega) (by omega),
        show u3 + (96 * c + 48) / 8 = u3 + 12 * c + 6 by omega]
    have a3 : regsVal s3 tl = wv (VG.Proof.Fe58.AArch64.look b s).w (u3 + 12 * c + 6) 6 := by
      rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), a1]
    have c4 : (s4.gpr .x5) = s.gpr .x5 := by
      rw [k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
    have l4 := rlt 384 s4 d6
    have hp : p < 2 ^ 384 := by decide +kernel
    rw [e3, a3] at e4
    rw [← regsVal_rv, e5, c4, regsVal_keep k4 (rs := tl) (by decide), a3]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have e4 : regsVal s4 d6 + wv (VG.Proof.Fe58.AArch64.look b s).w (u3 + 12 * c + 6) 6 = p + 2 ^ 384 * (!s4.c).toNat := e4
    generalize (!s4.c).toNat = c at e4
    omega_using [e4, l4, hp, hy]
  · exact ((((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans
      (k4.mono (by decide))).trans (k5.mono (by decide))

theorem ldr_ex (t n : Reg) {u j o : Nat} (m : M) (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o = 8 * j)
    (hj : u + j < b.n) : ex b (.ldr .x t n o) m = some (m.set t (m.w (u + j))) := by
  simp only [VG.Proof.Fe58.AArch64.ex, ix_atN h j ho hj, Option.map_some]

theorem sgn_le {w : BitVec 64} (hw : w.toNat < 256) : (1 ≤ (w >>> 7).toNat) = (128 ≤ w.toNat) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; apply propext; constructor <;> intro h <;> omega

theorem sgn_flip {w : BitVec 64} (hw : w.toNat < 256) : (1 ≤ (1#64 - w >>> 7).toNat) = ¬ (128 ≤ w.toNat) := by
  have : (w >>> 7).toNat = w.toNat / 128 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_sub, this]; apply propext; constructor <;> intro h <;> simp at * <;> omega

theorem mv1_ok {m : M} {c u3 u4 : Nat} {flip : Bool} (hc : c < 4) (h0 : m.g .x0 = b)
    (h3 : m.g .x3 = b.base + BitVec.ofNat 64 (8 * u3)) (h4 : m.g .x4 = b.base + BitVec.ofNat 64 (8 * u4))
    (hu3 : 48 ≤ u3 ∧ u3 + 48 ≤ b.n) (hu4 : u4 + 124 ≤ b.n)
    (hd : (m.w (u4 + 120 + c)).toNat < 256) (hy : wv m.w (u3 + 12 * c + 6) 6 ≤ p) :
    T b (.block (mv1 flip c)) m fun m' => wv m'.w (6 * c) 6 = wv m.w (u3 + 12 * c) 6 ∧
      wv m'.w (6 * (4 + c)) 6 = (if (decide (128 ≤ (m.w (u4 + 120 + c)).toNat) != flip) then p - wv m.w (u3 + 12 * c + 6) 6
        else wv m.w (u3 + 12 * c + 6) 6) ∧
      Kp mvR (fun i => 6 * c ≤ i ∧ i < 6 * c + 6 ∨ 6 * (4 + c) ≤ i ∧ i < 6 * (4 + c) + 6) m m' := by
  unfold mv1
  refine T.app (T.mono (T.keep (W := tl) (P := fun g => rv g tl = wv m.w (u3 + 12 * c) 6) (ld2_nv _) fun s hs hm => ?_)
    fun m1 ⟨e1, k1⟩ => ?_)
  · subst hm
    refine WP.mono (ld2_ok tl (a := 96 * c) (by decide) (ptr_at hs (r := .x3) (u := u3) (n := 384) h3 (by omega))
      (by simp only [List.length]; omega) (by omega) (by simp only [List.length]; omega) (by decide) (by decide))
      fun t ⟨e, k⟩ => ⟨?_, k⟩
    rw [← regsVal_rv, e, show tl.length = 6 from rfl, words_wv rfl 6 (96 * c) (by omega) (by omega),
      show u3 + 96 * c / 8 = u3 + 12 * c by omega]
  refine T.app (T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl (n := c) (sl48 (by omega))) fun m2 ⟨e2, k2⟩ => ?_)
  have g2 : ∀ r, r ∉ mvR → m2.g r = m.g r := fun r hr =>
    (k2.g r fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; subst h; simp)).trans
      (k1.g r fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h | h | h | h <;> simp [h]))
  have w2 : ∀ i, 48 ≤ i → m2.w i = m.w i := fun i hi => (k2.w i (by omega)).trans (k1.w i id)
  refine T.cons (ldr_ex .x5 .x4 (j := 120 + c) m2 ((g2 _ (by decide)).trans h4) (by simp only [DW]; omega) (by omega)) ?_
  refine T.cons rfl ?_
  have wy : wv (m2.w) (u3 + 12 * c + 6) 6 = wv m.w (u3 + 12 * c + 6) 6 := wv_congr fun i h1 _ => w2 i (by omega)
  have wd : m2.w (u4 + (120 + c)) = m.w (u4 + 120 + c) := by rw [← Nat.add_assoc]; exact w2 _ (by omega)
  have kk : ∀ {m' m4 : M}, Kp mvR (fun i => 6 * (4 + c) ≤ i ∧ i < 6 * (4 + c) + 6) m4 m' → m4.w = m2.w →
      (∀ r, r ∉ mvR → m4.g r = m2.g r) → m4.v = m2.v →
      wv m'.w (6 * c) 6 = wv m.w (u3 + 12 * c) 6 ∧
      Kp mvR (fun i => 6 * c ≤ i ∧ i < 6 * c + 6 ∨ 6 * (4 + c) ≤ i ∧ i < 6 * (4 + c) + 6) m m' := by
    intro m' m4 k h4w h4g h4v
    refine ⟨?_, ⟨fun r hr => (k.g r hr).trans ((h4g r hr).trans (g2 r hr)), k.v.trans (h4v.trans (k2.v.trans k1.v)),
      fun i hi => ?_⟩⟩
    · rw [wv_congr (w := m2.w) fun i h1 h2 => by rw [k.w i (by omega), h4w], e2, e1]
    · rw [k.w i (by omega), h4w, k2.w i (by omega), k1.w i id]
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    refine T.mono (mvTail_ok hc ((g2 _ (by decide)).trans h0) ((g2 _ (by decide)).trans h3) hu3 (wy ▸ hy))
      fun m' ⟨e, k⟩ => ?_
    obtain ⟨q1, q2⟩ := kk k rfl (fun r hr => by
      have h5 : r ≠ .x5 := by intro h; subst h; simp at hr
      simp only [set_g, h5, ↓reduceIte]) rfl
    refine ⟨q1, ?_, q2⟩
    rw [e]
    simp only [set_g, ↓reduceIte, set_w, wy, wd, sgn_le hd, Bool.bne_false, decide_eq_true_eq]
  · simp only [↓reduceIte]
    refine T.cons rfl (T.cons rfl ?_)
    refine T.mono (mvTail_ok hc ((g2 _ (by decide)).trans h0) ((g2 _ (by decide)).trans h3) hu3 (wy ▸ hy))
      fun m' ⟨e, k⟩ => ?_
    obtain ⟨q1, q2⟩ := kk k rfl (fun r hr => by
      have h5 : r ≠ .x5 := by intro h; subst h; simp at hr
      have h6 : r ≠ .x6 := by intro h; subst h; simp at hr
      simp only [set_g, h5, h6, ↓reduceIte]) rfl
    refine ⟨q1, ?_, q2⟩
    rw [e]
    simp only [set_g, ↓reduceIte, reduceCtorEq, set_w, wy, wd, Bool.bne_true, Bool.not_eq_true', decide_eq_false_iff_not,
      show BitVec.setWidth 64 (1 : BitVec 16) = 1#64 from rfl, sgn_flip hd]

/-- Column `j`'s `x` of comb `c`, halved, from the entries looked up. -/
abbrev mvX (m : M) (j c : Nat) : Nat := wv m.w (178 + 48 * (j % 6) + 12 * c) 6

/-- Column `j`'s `y` of comb `c`, halved. -/
abbrev mvY (m : M) (j c : Nat) : Nat := wv m.w (178 + 48 * (j % 6) + 12 * c + 6) 6

/-- Its sign: whether `y` is negated. -/
abbrev mvS (m : M) (flip : Bool) (j c : Nat) : Bool := decide (128 ≤ (m.w (4 * j + 120 + c)).toNat) != flip

/-- After the moves of the first `c` combs. -/
structure MI (m : M) (j : Nat) (flip : Bool) (c : Nat) (mc : M) : Prop where
  K : Kp (.x3 :: .x4 :: mvR) (fun i => i < 48) m mc
  x3 : mc.g .x3 = b.base + BitVec.ofNat 64 (8 * (178 + 48 * (j % 6)))
  x4 : mc.g .x4 = b.base + BitVec.ofNat 64 (8 * (4 * j))
  sl : ∀ c' < c, wv mc.w (6 * c') 6 = mvX m j c' ∧
    wv mc.w (6 * (4 + c')) 6 = (if mvS m flip j c' then p - mvY m j c' else mvY m j c')

theorem mvStep {m mc : M} {j c : Nat} {flip : Bool} {is : List Instr} {Q : M → Prop} (hj : j < 13) (hc : c < 4)
    (h0 : m.g .x0 = b) (hd : ∀ c < 4, (m.w (4 * j + 120 + c)).toNat < 256) (hy : ∀ c < 4, mvY m j c ≤ p)
    (I : MI (b := b) m j flip c mc) (k : ∀ m', MI (b := b) m j flip (c + 1) m' → T b (.block is) m' Q) :
    T b (.block (mv1 flip c ++ is)) mc Q := by
  have wk : ∀ i, 48 ≤ i → mc.w i = m.w i := fun i hi => I.K.w i (by omega)
  have ey : wv mc.w (178 + 48 * (j % 6) + 12 * c + 6) 6 = mvY m j c := wv_congr fun i h1 _ => wk i (by omega)
  have ex' : wv mc.w (178 + 48 * (j % 6) + 12 * c) 6 = mvX m j c := wv_congr fun i h1 _ => wk i (by omega)
  have ed : mc.w (4 * j + 120 + c) = m.w (4 * j + 120 + c) := wk _ (by omega)
  refine T.app (T.mono (mv1_ok (u3 := 178 + 48 * (j % 6)) (u4 := 4 * j) hc ((I.K.g _ (by decide)).trans h0) I.x3 I.x4
    (by have := b.room; omega) (by have := b.room; omega) (ed ▸ hd c hc) (ey ▸ hy c hc)) fun m' ⟨a1, a2, K'⟩ => k m' ⟨?_, ?_, ?_, fun c' hc' => ?_⟩)
  · exact I.K.trans K' (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) fun i hi => by omega
  · rw [K'.g _ (by decide)]; exact I.x3
  · rw [K'.g _ (by decide)]; exact I.x4
  · by_cases hcc : c' = c
    · subst hcc
      rw [a1, a2, ex', ey, ed]
      exact ⟨rfl, rfl⟩
    · have hcc' : c' < c := by omega
      rw [wv_congr (w := mc.w) fun i h1 h2 => K'.w i (by omega), wv_congr (k := 6) (u := 6 * (4 + c')) (w := mc.w)
        fun i h1 h2 => K'.w i (by omega)]
      exact I.sl c' hcc'

theorem moveSigned_ok {m : M} {j : Nat} {flip : Bool} (hj : j < 13) (h0 : m.g .x0 = b)
    (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j)
    (hd : ∀ c < 4, (m.w (4 * j + 120 + c)).toNat < 256) (hy : ∀ c < 4, mvY m j c ≤ p) :
    T b (.block (moveSigned flip)) m fun m' => (∀ c < 4, wv m'.w (6 * c) 6 = mvX m j c ∧
      wv m'.w (6 * (4 + c)) 6 = (if mvS m flip j c then p - mvY m j c else mvY m j c)) ∧
      Kp (.x3 :: .x4 :: mvR) (fun i => i < 48) m m' := by
  rw [moveSigned_eq]
  simp only [List.append_assoc]
  refine mvPre_ok hj h0 h30 fun m0 g3 g4 gg gv gw ge gc => ?_
  have hu3 : 48 ≤ 178 + 48 * (j % 6) ∧ 178 + 48 * (j % 6) + 48 ≤ b.n := by have := b.room; omega
  have K0 : Kp (.x3 :: .x4 :: mvR) (fun i => i < 48) m m0 :=
    ⟨fun r hr => gg r (fun h => hr (by subst h; simp)) (fun h => hr (by subst h; simp)) (fun h => hr (by subst h; simp))
      (fun h => hr (by subst h; simp)), gv, fun i _ => congrFun gw i⟩
  have I0 : MI (b := b) m j flip 0 m0 := ⟨K0, g3, g4, fun _ h => absurd h (by omega)⟩
  rw [← List.append_nil (mv1 flip 3)]
  exact mvStep hj (by decide) h0 hd hy I0 fun _ I1 => mvStep hj (by decide) h0 hd hy I1 fun _ I2 =>
    mvStep hj (by decide) h0 hd hy I2 fun _ I3 => mvStep hj (by decide) h0 hd hy I3 fun m' I4 =>
    T.nil ⟨fun c hc => I4.sl c hc, I4.K⟩

/-! ## The indices -/

/-- The word of six bytes, each the low seven bits of `f i`. -/
def iw (f : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | i + 1 => iw f i ||| ((f i &&& 127#64) <<< (8 * i))

theorem iw_congr {f g : Nat → BitVec 64} : ∀ {n : Nat}, (∀ i < n, f i = g i) → iw f n = iw g n
  | 0, _ => rfl
  | n + 1, h => by rw [iw, iw, iw_congr fun i hi => h i (by omega), h n (by omega)]

theorem ldr_ex2 (t n : Reg) {u o : Nat} (m : M) (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o % 8 = 0)
    (hj : u + o / 8 < b.n) : ex b (.ldr .x t n o) m = some (m.set t (m.w (u + o / 8))) :=
  ldr_ex t n (j := o / 8) m h (by omega) hj

theorem str_ex2 (t n : Reg) {u o : Nat} (m : M) (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (ho : o % 8 = 0)
    (hj : u + o / 8 < b.n) : ex b (.str .x t n o) m = some (m.put (u + o / 8) (m.g t)) := by
  have e : o = 8 * (o / 8) := by omega
  simp only [VG.Proof.Fe58.AArch64.ex, ix_atN h (o / 8) e hj, Option.map_some]

/-- Comb `c`'s indices. -/
def ix1 (off c : Nat) : List Instr :=
  [.movz .x .x1 0 0] ++ (List.range 6).flatMap (fun i =>
    [.ldr .x .x2 .x4 (DW + 32 * (off + i) + 8 * c), .andImm .x2 .x2 1 0 6, .lsl .x .x2 .x2 (8 * i),
     .logic .orr .x .x1 .x1 .x2]) ++
  [.str .x .x1 .x0 (TGT + 16 * c), .movz .x .x2 0 0, .str .x .x2 .x0 (TGT + 16 * c + 8)]

theorem ix1_ok {m : M} {off c u : Nat} {is : List Instr} {Q : M → Prop} (hc : c < 4) (h0 : m.g .x0 = b)
    (h4 : m.g .x4 = b.base + BitVec.ofNat 64 (8 * u)) (hu : u + 120 + 4 * (off + 5) + c < b.n)
    (k : ∀ m', m'.w (170 + 2 * c) = iw (fun i => m.w (u + (120 + 4 * (off + i) + c))) 6 → m'.w (171 + 2 * c) = 0 →
      (∀ i, i ≠ 170 + 2 * c → i ≠ 171 + 2 * c → m'.w i = m.w i) → (∀ r, r ≠ .x1 → r ≠ .x2 → m'.g r = m.g r) →
      m'.v = m.v → m'.e = m.e → m'.c = m.c → T b (.block is) m' Q) :
    T b (.block (ix1 off c ++ is)) m Q := by
  simp only [ix1, List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, List.cons_append]
  have h0' : m.g .x0 = b.base + BitVec.ofNat 64 (8 * 0) := h0.trans (BitVec.add_zero _).symm
  refine T.cons rfl ?_
  iterate 6
    refine T.cons (ldr_ex2 _ _ (u := u) _ (by exact h4) (by unfold DW; omega) (by unfold DW; omega)) ?_
    iterate 3 refine T.cons rfl ?_
  refine T.cons (str_ex2 _ _ (u := 0) _ (by exact h0') (by unfold TGT; omega) (by unfold TGT; have := b.room; omega)) ?_
  refine T.cons rfl ?_
  refine T.cons (str_ex2 _ _ (u := 0) _ (by exact h0') (by unfold TGT; omega) (by unfold TGT; have := b.room; omega)) ?_
  have t0 : 0 + (TGT + 16 * c) / 8 = 170 + 2 * c := by unfold TGT; omega
  have t1 : 0 + (TGT + 16 * c + 8) / 8 = 171 + 2 * c := by unfold TGT; omega
  have dw : ∀ i, (DW + 32 * (off + i) + 8 * c) / 8 = 120 + 4 * (off + i) + c := by intro i; unfold DW; omega
  simp only [t0, t1, dw]
  refine k _ ?_ ?_ (fun i h1 h2 => ?_) (fun r h1 h2 => ?_) rfl rfl rfl
  · simp only [put_w, set_w, iteF (show 170 + 2 * c ≠ 171 + 2 * c by omega), set_g, ↓reduceIte, reduceCtorEq]
    rw [show decodeBitMask 1 0 6 = 127#64 by decide]
    rfl
  · simp only [put_w, set_g, ↓reduceIte]; rfl
  · simp only [put_w, set_w, h1, h2, ↓reduceIte]
  · simp only [put_g, set_g, h1, h2, ↓reduceIte]

theorem idxs_eq (off : Nat) : idxs off = colPtr ++ (ix1 off 0 ++ (ix1 off 1 ++ (ix1 off 2 ++ (ix1 off 3 ++ [])))) := by
  simp only [idxs, ix1, List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, List.append_assoc]

/-- Comb `c`'s index word for the column `j + off`, from the digits. -/
abbrev ixW (m : M) (j off c : Nat) : BitVec 64 := iw (fun i => m.w (4 * j + (120 + 4 * (off + i) + c))) 6

theorem colPtr_ok {m : M} {j : Nat} {is : List Instr} {Q : M → Prop} (hj : j < 13) (h0 : m.g .x0 = b)
    (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j)
    (k : ∀ m', m'.g .x4 = b.base + BitVec.ofNat 64 (8 * (4 * j)) → (∀ r, r ≠ .x2 → r ≠ .x4 → m'.g r = m.g r) →
      m'.v = m.v → m'.w = m.w → m'.e = m.e → m'.c = m.c → T b (.block is) m' Q) :
    T b (.block (colPtr ++ is)) m Q := by
  simp only [colPtr, List.cons_append, List.nil_append]
  refine T.cons rfl (T.cons rfl (T.cons rfl ?_))
  refine k _ ?_ (fun r h2 h4 => ?_) rfl rfl rfl rfl
  · simp only [set_g, ↓reduceIte, reduceCtorEq, h30, h0, jShl j hj, BitVec.add_comm]
  · simp only [set_g, h2, h4, ↓reduceIte]

theorem idxs_ok {m : M} {j off : Nat} {Q : M → Prop} (hj : j + off + 5 ≤ 11) (h0 : m.g .x0 = b)
    (h30 : (m.v .v30).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 j)
    (k : ∀ m', (∀ c < 4, m'.w (170 + 2 * c) = ixW m j off c ∧ m'.w (171 + 2 * c) = 0) →
      (∀ i, (∀ c < 4, i ≠ 170 + 2 * c ∧ i ≠ 171 + 2 * c) → m'.w i = m.w i) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → m'.g r = m.g r) → m'.v = m.v → m'.e = m.e → m'.c = m.c → Q m') :
    T b (.block (idxs off)) m Q := by
  rw [idxs_eq]
  refine colPtr_ok (by omega) h0 h30 fun m0 g4 gg gv gw ge gc => ?_
  have x0 : ∀ {m' : M}, (∀ r, r ≠ .x1 → r ≠ .x2 → m'.g r = m0.g r) → m'.g .x0 = b := fun h =>
    (h _ (by decide) (by decide)).trans ((gg _ (by decide) (by decide)).trans h0)
  have x4 : ∀ {m' : M}, (∀ r, r ≠ .x1 → r ≠ .x2 → m'.g r = m0.g r) → m'.g .x4 = b.base + BitVec.ofNat 64 (8 * (4 * j)) :=
    fun h => (h _ (by decide) (by decide)).trans g4
  have h0' : m0.g .x0 = b := (gg _ (by decide) (by decide)).trans h0
  refine ix1_ok (c := 0) (by decide) h0' g4 (by have := b.room; omega) fun m1 a1 b1 w1 g1 v1 e1 c1 => ?_
  refine ix1_ok (c := 1) (by decide) (x0 g1) (x4 g1) (by have := b.room; omega) fun m2 a2 b2 w2 g2 v2 e2 c2 => ?_
  have g2' : ∀ r, r ≠ .x1 → r ≠ .x2 → m2.g r = m0.g r := fun r h1 h2 => (g2 r h1 h2).trans (g1 r h1 h2)
  refine ix1_ok (c := 2) (by decide) (x0 g2') (x4 g2') (by have := b.room; omega) fun m3 a3 b3 w3 g3 v3 e3 c3 => ?_
  have g3' : ∀ r, r ≠ .x1 → r ≠ .x2 → m3.g r = m0.g r := fun r h1 h2 => (g3 r h1 h2).trans (g2' r h1 h2)
  refine ix1_ok (c := 3) (by decide) (x0 g3') (x4 g3') (by have := b.room; omega) fun m4 a4 b4 w4 g4' v4 e4 c4 => ?_
  have g4'' : ∀ r, r ≠ .x1 → r ≠ .x2 → m4.g r = m0.g r := fun r h1 h2 => (g4' r h1 h2).trans (g3' r h1 h2)
  have lo : ∀ i, i < 170 → m4.w i = m.w i := fun i hi => by
    rw [w4 i (by omega) (by omega), w3 i (by omega) (by omega), w2 i (by omega) (by omega), w1 i (by omega) (by omega), gw]
  refine T.nil (k m4 (fun c hc => ?_) (fun i hi => ?_) (fun r h1 h2 h4 => ?_) (v4.trans (v3.trans (v2.trans (v1.trans gv))))
    (e4.trans (e3.trans (e2.trans (e1.trans ge)))) (c4.trans (c3.trans (c2.trans (c1.trans gc)))))
  · have ix : ∀ (m' : M), (∀ i, i < 170 → m'.w i = m.w i) → iw (fun i => m'.w (4 * j + (120 + 4 * (off + i) + c))) 6 = ixW m j off c :=
      fun m' h => iw_congr fun i hi => h _ (by omega)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [w4 _ (by omega) (by omega), w3 _ (by omega) (by omega), w2 _ (by omega) (by omega), a1, ix m0 fun i h => by rw [gw]]
      · rw [w4 _ (by omega) (by omega), w3 _ (by omega) (by omega), w2 _ (by omega) (by omega), b1]
    · refine ⟨?_, ?_⟩
      · rw [w4 _ (by omega) (by omega), w3 _ (by omega) (by omega), a2, ix m1 fun i h => by rw [w1 i (by omega) (by omega), gw]]
      · rw [w4 _ (by omega) (by omega), w3 _ (by omega) (by omega), b2]
    · refine ⟨?_, ?_⟩
      · rw [w4 _ (by omega) (by omega), a3, ix m2 fun i h => by rw [w2 i (by omega) (by omega), w1 i (by omega) (by omega), gw]]
      · rw [w4 _ (by omega) (by omega), b3]
    · exact ⟨by rw [a4, ix m3 fun i h => by rw [w3 i (by omega) (by omega), w2 i (by omega) (by omega),
        w1 i (by omega) (by omega), gw]], b4⟩
  · obtain ⟨h0, h1⟩ := hi 0 (by decide); obtain ⟨h2, h3⟩ := hi 1 (by decide)
    obtain ⟨h4, h5⟩ := hi 2 (by decide); obtain ⟨h6, h7⟩ := hi 3 (by decide)
    rw [w4 i h6 h7, w3 i h4 h5, w2 i h2 h3, w1 i h0 h1, gw]
  · rw [g4'' r h1 h2, gg r h2 h4]

end VG.Proof.P384.AArch64.TreeLook
