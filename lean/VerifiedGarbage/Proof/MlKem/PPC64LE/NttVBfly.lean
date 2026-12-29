module

-- separate module: its proofs (about 10 s) build in parallel with `Reduce`'s, which `Ntt` also imports

public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Ntt
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlKem.Ntt
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.NttLayer
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on PPC64LE: the vector NTT, word by word

What `Proof/MlKem/PPC64LE/Ntt.lean` needs of the vector NTT's code
(`Impl/MlKem/PPC64LE/Ntt.lean`) but its loops, on the words of vectors of
`Proof/Framework/PPC64LE/VWords.lean`:

* the butterflies of `vbfly` on each word (`vbfly_ok`): from coefficients
  `x`, `y` below `q` and a zeta `z` below `q` with `z' = ⌊z · 2³² / q⌋`
  (`zetaPrime`), the words of `v6` and `v7` become `(x + z·y) mod q` and
  `(x - z·y) mod q`. The product by the zeta is Shoup's (`shoup_bounds`):
  `y·z - ⌊y·z' / 2³²⌋·q` is less than `2q`, and `min(v, v - q)` of a word
  below `2q` is its remainder (`minq`);
* rows of four coefficients loaded and stored (`row_lane`, `coeffAt_row`,
  `polyIs_rows`);
* the bodies of the inner loop (`body_ok`), four butterflies of a block
  (`group_poly`), and of the last layer (`body2_ok`), two blocks of
  `len = 2` (`pair_poly`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.VBfly

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE

/-! ## Arithmetic -/

theorem shoup_bounds {a z q D : Nat} (hq : 0 < q) (hD : 0 < D) (ha : a < D) :
    a * (z * D / q) / D * q ≤ a * z ∧ a * z < a * (z * D / q) / D * q + 2 * q := by
  generalize hz' : z * D / q = z' at *
  generalize ht : a * z' / D = t
  have e1 : z' * q ≤ z * D := hz' ▸ Nat.div_mul_le_self _ _
  have e2 : z * D < (z' + 1) * q := by
    rw [← hz', Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hq
  have e3 : t * D ≤ a * z' := ht ▸ Nat.div_mul_le_self _ _
  have e4 : a * z' < (t + 1) * D := by
    rw [← ht, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hD
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := D) _ hD
    calc t * q * D = t * D * q := by rw [Nat.mul_right_comm]
      _ ≤ a * z' * q := Nat.mul_le_mul_right _ e3
      _ = a * (z' * q) := by rw [Nat.mul_assoc]
      _ ≤ a * (z * D) := Nat.mul_le_mul_left _ e1
      _ = a * z * D := by rw [Nat.mul_assoc]
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc a * z * D = a * (z * D) := by rw [Nat.mul_assoc]
      _ ≤ a * ((z' + 1) * q) := Nat.mul_le_mul_left _ (Nat.le_of_lt e2)
      _ = a * z' * q + a * q := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      _ < (t + 1) * D * q + D * q :=
          Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right e4 hq) (Nat.mul_lt_mul_of_pos_right ha hq)
      _ = (t * q + 2 * q) * D := by grind

abbrev Q32 : BitVec 32 := 3329

theorem toNat_sub_q (v : BitVec 32) : (v - Q32).toNat = (v.toNat + (2 ^ 32 - 3329)) % 2 ^ 32 := by
  rw [BitVec.toNat_sub, show Q32.toNat = 3329 from rfl]; omega_using []

/-- `min(v, v - q)` of a word below `2q` is its remainder mod `q`. -/
theorem minq {v : BitVec 32} (hv : v.toNat < 2 * 3329) :
    (if v.toNat < (v - Q32).toNat then v else v - Q32) = BitVec.ofNat 32 (v.toNat % 3329) := by
  have hs := toNat_sub_q v
  split
  · rename_i h
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; rw [hs] at h; omega_using [h]
  · rename_i h
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hs]; rw [hs] at h; omega_using [hv, h]

/-- The high word of a product below `2⁶⁴`. -/
theorem hi_word {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x).extractLsb' 32 32 = BitVec.ofNat 32 (x / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega_using [hx]))]

/-- Shoup's product of `y` by `w`, not reduced: `y·w - ⌊y·w' / 2³²⌋·q`. -/
def shT (y w : Nat) : Nat := y * w - y * (w * 2 ^ 32 / 3329) / 2 ^ 32 * 3329

theorem shT_lt {y : Nat} (w : Nat) (hy : y < 2 ^ 32) : shT y w < 2 * 3329 := by
  obtain ⟨b1, b2⟩ := shoup_bounds (a := y) (z := w) (q := 3329) (D := 2 ^ 32) (by decide) (by decide) hy
  unfold shT; omega_using [b1, b2]

theorem shT_mod {y : Nat} (w : Nat) (hy : y < 2 ^ 32) : shT y w % 3329 = y * w % 3329 := by
  obtain ⟨b1, -⟩ := shoup_bounds (a := y) (z := w) (q := 3329) (D := 2 ^ 32) (by decide) (by decide) hy
  unfold shT
  rw [Nat.mul_comm (y * (w * 2 ^ 32 / 3329) / 2 ^ 32), Nat.sub_mul_mod (by rw [Nat.mul_comm]; exact b1)]

/-- Shoup's product of a word `y` by `w`, with `w' = ⌊w · 2³² / q⌋` and
`y·w < 2³²`, as the words compute it. -/
theorem mulZL_word (y w w' : BitVec 32) (hyw : y.toNat * w.toNat < 2 ^ 32)
    (hw' : w'.toNat = w.toNat * 2 ^ 32 / 3329) :
    let t : BitVec 32 := (BitVec.ofNat 64 (y.toNat * w'.toNat)).extractLsb' 32 32
    (y * w - t * Q32).toNat = shT y.toNat w.toNat := by
  intro t
  obtain ⟨b1, -⟩ := shoup_bounds (a := y.toNat) (z := w.toNat) (q := 3329) (D := 2 ^ 32) (by decide)
    (by decide) y.isLt
  have hw'lt : w'.toNat < 2 ^ 32 := w'.isLt
  have hp : y.toNat * w'.toNat < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_lt_of_le y.isLt (Nat.le_of_lt hw'lt) (by decide)
    simpa using this
  have ht : t.toNat = y.toNat * (w.toNat * 2 ^ 32 / 3329) / 2 ^ 32 := by
    simp only [t, hi_word hp, BitVec.toNat_ofNat, hw']
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← hw']; omega_using [hp]))
  generalize hT : y.toNat * (w.toNat * 2 ^ 32 / 3329) / 2 ^ 32 = T at b1 ht
  have hyw' : (y * w).toNat = y.toNat * w.toNat := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt hyw
  have htq : (t * Q32).toNat = T * 3329 := by
    rw [BitVec.toNat_mul, ht, show Q32.toNat = 3329 from rfl]; apply Nat.mod_eq_of_lt; omega_using [b1, hyw]
  rw [BitVec.toNat_sub, hyw', htq, shT, hT]; omega_using [b1, hyw]

/-- Shoup's product of a word `y` by `w < q`, with `w' = ⌊w · 2³² / q⌋` and
`y·w < 2³²`, reduced. -/
theorem mulZ_word (y w w' : BitVec 32) (hyw : y.toNat * w.toNat < 2 ^ 32)
    (hw' : w'.toNat = w.toNat * 2 ^ 32 / 3329) :
    let t : BitVec 32 := (BitVec.ofNat 64 (y.toNat * w'.toNat)).extractLsb' 32 32
    let r := y * w - t * Q32
    (if r.toNat < (r - Q32).toNat then r else r - Q32) = BitVec.ofNat 32 (y.toNat * w.toNat % 3329) := by
  intro t r
  have hr : r.toNat = shT y.toNat w.toNat := mulZL_word y w w' hyw hw'
  rw [minq (by rw [hr]; exact shT_lt _ y.isLt), hr, shT_mod _ y.isLt]

/-- `min(v, v - k)` of a word `v < 2k`. -/
theorem minK {v k : BitVec 32} (hv : v.toNat < 2 * k.toNat) (hk : 0 < k.toNat) :
    (if v.toNat < (v - k).toNat then v else v - k).toNat = if v.toNat < k.toNat then v.toNat else v.toNat - k.toNat := by
  have hs : (v - k).toNat = (v.toNat + (2 ^ 32 - k.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega_using []
  have := v.isLt; have := k.isLt
  split <;> rename_i h <;> rw [hs] at h <;> split <;> rename_i h' <;> (try rw [BitVec.toNat_sub]) <;> omega_using [h, h', hv, hk]

/-! ## The instructions, word by word -/

theorem exec_vadd (d n m : VReg) (s : State) :
    exec (.vop (.add false d n m)) s = some (s.writeV d (ofVWords fun i => vword (s.vpr n) i + vword (s.vpr m) i)) :=
  rfl

theorem exec_vsub (d n m : VReg) (s : State) :
    exec (.vop (.sub true d n m)) s = some (s.writeV d (ofVWords fun i => vword (s.vpr n) i - vword (s.vpr m) i)) :=
  rfl

theorem exec_vminu (d n m : VReg) (s : State) :
    exec (.vop (.minu true d n m)) s = some (s.writeV d (ofVWords fun i =>
      if (vword (s.vpr n) i).toNat < (vword (s.vpr m) i).toNat then vword (s.vpr n) i else vword (s.vpr m) i)) :=
  rfl

theorem exec_vmuluwm (d n m : VReg) (s : State) :
    exec (.vop (.muluwm d n m)) s = some (s.writeV d (ofVWords fun i => vword (s.vpr n) i * vword (s.vpr m) i)) :=
  rfl

/-- The doubleword products of the even (`o = 0`) or odd (`o = 1`) words. -/
def mulD (o : Nat) (n m : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 64 ((vword n o).toNat * (vword m o).toNat) ++
    BitVec.ofNat 64 ((vword n (2 + o)).toNat * (vword m (2 + o)).toNat)

theorem exec_vmulE (d n m : VReg) (s : State) :
    exec (.vop (.mulu false true d n m)) s = some (s.writeV d (mulD 0 (s.vpr n) (s.vpr m))) := rfl

theorem exec_vmulO (d n m : VReg) (s : State) :
    exec (.vop (.mulu true true d n m)) s = some (s.writeV d (mulD 1 (s.vpr n) (s.vpr m))) := rfl

theorem exec_perm (d n m c : VReg) (s : State) :
    exec (.vop (.perm d n m c)) s = some (s.writeV d (permV (s.vpr n) (s.vpr m) (s.vpr c))) := rfl

theorem vword_qVec {i : Nat} (hi : i < 4) : vword qVec i = Q32 := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Evaluates the conditions of a word's index, a literal. -/
local macro "which_word" : tactic => `(tactic| simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte])

/-- The high words of the products gathered in word order. -/
theorem vword_hi (n m : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV (mulD 0 n m) (mulD 1 n m) ctlHi) i =
      (BitVec.ofNat 64 ((vword n i).toNat * (vword m i).toNat)).extractLsb' 32 32 := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide), mulD, vword_dwords _ _ (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 4) (by decide) (by decide) (by decide)]
    simp only [show ¬ (4 : Nat) < 4 by decide, ↓reduceIte, Nat.sub_self, mulD]
    rw [vword_dwords _ _ (by decide)]; rfl
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide), mulD, vword_dwords _ _ (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 6) (by decide) (by decide) (by decide)]
    simp only [show ¬ (6 : Nat) < 4 by decide, ↓reduceIte, Nat.reduceSub, mulD]
    rw [vword_dwords _ _ (by decide)]; rfl

/-! ## The butterflies -/

/-- `2q`, `4q`, `8q` and `64q` in every word, as `vconsts` builds them. -/
def q2Vec : BitVec 128 := addV qVec qVec
def q4Vec : BitVec 128 := addV q2Vec q2Vec
def q8Vec : BitVec 128 := addV q4Vec q4Vec
def q64Vec : BitVec 128 := addV (addV (addV q8Vec q8Vec) (addV q8Vec q8Vec)) (addV (addV q8Vec q8Vec) (addV q8Vec q8Vec))

theorem vword_qk {i : Nat} (hi : i < 4) :
    (vword q2Vec i).toNat = 2 * 3329 ∧ (vword q4Vec i).toNat = 4 * 3329 ∧ (vword q8Vec i).toNat = 8 * 3329 ∧
      (vword q64Vec i).toNat = 64 * 3329 := by
  simp only [q64Vec, q8Vec, q4Vec, q2Vec, vword_addV _ _ hi, vword_qVec hi]
  decide

/-- What `vbfly` and `vibfly` need: words of `v6` and `v7` below `X`, the
zeta `v4` below `q`, `ζ'` in `v5`, `q` in `v0`, `2q` in `v14`, `64q` in
`v18` and the gathering control in `v1`. -/
structure BIn (X : Nat) (s : State) : Prop where
  x : ∀ i < 4, (vword (s.vpr .v6) i).toNat < X
  y : ∀ i < 4, (vword (s.vpr .v7) i).toNat < X
  w : ∀ i < 4, (vword (s.vpr .v4) i).toNat < 3329
  w' : ∀ i < 4, (vword (s.vpr .v5) i).toNat = (vword (s.vpr .v4) i).toNat * 2 ^ 32 / 3329
  q : s.vpr .v0 = qVec
  q2 : s.vpr .v14 = q2Vec
  q64 : s.vpr .v18 = q64Vec
  c : s.vpr .v1 = ctlHi

/-- The butterfly's results, word by word, not reduced. -/
def bx (x y w : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (x.toNat + shT y.toNat w.toNat)
def by' (x y w : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (x.toNat + 2 * 3329 - shT y.toNat w.toNat)

theorem prod_small {y w : BitVec 32} (hy : y.toNat < 128 * 3329) (hw : w.toNat < 3329) :
    y.toNat * w.toNat < 2 ^ 32 := by
  have := Nat.mul_lt_mul_of_lt_of_le hy (Nat.le_of_lt hw) (by decide); omega_using [this]

theorem vbfly_ok {X : Nat} (hX : X ≤ 64 * 3329) {s : State} (h : BIn X s) :
    WP isa (.block vbfly) s fun s' =>
      (∀ i < 4, vword (s'.vpr .v6) i = bx (vword (s.vpr .v6) i) (vword (s.vpr .v7) i) (vword (s.vpr .v4) i)) ∧
      (∀ i < 4, vword (s'.vpr .v7) i = by' (vword (s.vpr .v6) i) (vword (s.vpr .v7) i) (vword (s.vpr .v4) i)) ∧
      VOnly [.v6, .v7, .v8, .v9, .v10] s s' := by
  apply WP.of_runBlock
  simp only [vbfly, mulZL, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec_vmulE, exec_vmulO, exec_perm, exec_vmuluwm, exec_vsub, exec_vadd, vpr_writeV,
    Option.some.injEq, exists_eq_left', reduceCtorEq, ite_true, ite_false, h.q, h.c, h.q2]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  rotate_right
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n6, n7, n8, n9, -⟩ := hr
    simp only [vpr_writeV, n6, n7, n8, n9, ite_false]
  all_goals
    have hx := h.x i hi
    have hy := h.y i hi
    have mz := mulZL_word (vword (s.vpr .v7) i) (vword (s.vpr .v4) i) (vword (s.vpr .v5) i)
      (prod_small (by omega_using [hy, hX]) (h.w i hi)) (h.w' i hi)
    have ht := shT_lt (vword (s.vpr .v4) i).toNat (vword (s.vpr .v7) i).isLt
    obtain ⟨q2, -⟩ := vword_qk hi
    simp only [vword_ofVWords _ hi, vword_hi _ _ hi, vword_qVec hi] at mz ⊢
    apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_add, mz, bx, BitVec.toNat_ofNat]
  · rw [BitVec.toNat_sub, BitVec.toNat_add, mz, q2, by', BitVec.toNat_ofNat]
    omega_using [hx, hX, ht]

/-- `vred`'s steps on a word below `16q`: its remainder. -/
theorem red_word (x a b c d : BitVec 32) (ha : a.toNat = 8 * 3329) (hb : b.toNat = 4 * 3329)
    (hc : c.toNat = 2 * 3329) (hd : d.toNat = 3329) (hx : x.toNat < 16 * 3329) :
    let x1 := if x.toNat < (x - a).toNat then x else x - a
    let x2 := if x1.toNat < (x1 - b).toNat then x1 else x1 - b
    let x3 := if x2.toNat < (x2 - c).toNat then x2 else x2 - c
    (if x3.toNat < (x3 - d).toNat then x3 else x3 - d) = BitVec.ofNat 32 (x.toNat % 3329) := by
  intro x1 x2 x3
  have e1 : x1.toNat = if x.toNat < 8 * 3329 then x.toNat else x.toNat - 8 * 3329 := by
    rw [← ha]; exact minK (by rw [ha]; omega_using [hx]) (by rw [ha]; decide)
  have e2 : x2.toNat = if x1.toNat < 4 * 3329 then x1.toNat else x1.toNat - 4 * 3329 := by
    rw [← hb]; exact minK (by rw [hb, e1]; split <;> omega) (by rw [hb]; decide)
  have e3 : x3.toNat = if x2.toNat < 2 * 3329 then x2.toNat else x2.toNat - 2 * 3329 := by
    rw [← hc]; exact minK (by rw [hc, e2, e1]; split <;> split <;> omega) (by rw [hc]; decide)
  apply BitVec.eq_of_toNat_eq
  rw [minK (by rw [hd, e3, e2, e1]; split <;> split <;> split <;> omega) (by rw [hd]; decide), hd,
    BitVec.toNat_ofNat, e3, e2, e1]
  split <;> split <;> split <;> split <;> omega

/-- The butterfly's results, reduced. -/
def bxR (x y w : BitVec 32) : BitVec 32 := BitVec.ofNat 32 ((x.toNat + shT y.toNat w.toNat) % 3329)
def byR (x y w : BitVec 32) : BitVec 32 := BitVec.ofNat 32 ((x.toNat + 2 * 3329 - shT y.toNat w.toNat) % 3329)

theorem vred_ok (x : VReg) (hx0 : x ≠ .v0) (hx10 : x ≠ .v10) (hx14 : x ≠ .v14) (hx16 : x ≠ .v16)
    {s : State} (h0 : s.vpr .v0 = qVec) (h14 : s.vpr .v14 = q2Vec)
    (h16 : s.vpr .v16 = q4Vec) (h17 : s.vpr .v17 = q8Vec) (hlt : ∀ i < 4, (vword (s.vpr x) i).toNat < 16 * 3329) :
    WP isa (.block (vred x)) s fun s' =>
      (∀ i < 4, vword (s'.vpr x) i = BitVec.ofNat 32 ((vword (s.vpr x) i).toNat % 3329)) ∧
      VOnly [x, .v10] s s' := by
  apply WP.of_runBlock
  simp only [vred, runBlock_cons, runStep_some, runBlock_nil, exec_vsub, exec_vminu, vpr_writeV,
    Option.some.injEq, exists_eq_left', ite_true, Ne.symm hx10, hx10, Ne.symm hx0, Ne.symm hx14, Ne.symm hx16, reduceCtorEq, ite_false, h0, h14,
    h16, h17]
  refine ⟨fun i hi => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  · obtain ⟨q2, q4, q8, -⟩ := vword_qk hi
    simp only [vword_ofVWords _ hi]
    exact red_word _ _ _ _ _ q8 q4 q2 (by rw [vword_qVec hi]; rfl) (hlt i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨nx, n10⟩ := hr
    simp only [vpr_writeV, nx, n10, ite_false]

/-- The butterflies of the last layer, reduced. -/
theorem vbflyR_ok {s : State} (h : BIn (13 * 3329) s) (h16 : s.vpr .v16 = q4Vec) (h17 : s.vpr .v17 = q8Vec) :
    WP isa (.block vbflyR) s fun s' =>
      (∀ i < 4, vword (s'.vpr .v6) i = bxR (vword (s.vpr .v6) i) (vword (s.vpr .v7) i) (vword (s.vpr .v4) i)) ∧
      (∀ i < 4, vword (s'.vpr .v7) i = byR (vword (s.vpr .v6) i) (vword (s.vpr .v7) i) (vword (s.vpr .v4) i)) ∧
      VOnly [.v6, .v7, .v8, .v9, .v10] s s' := by
  rw [vbflyR, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (vbfly_ok (by decide) h) fun s₁ ⟨e6, e7, o₁⟩ => ?_
  have k : ∀ r, r ≠ .v6 → r ≠ .v7 → r ≠ .v8 → r ≠ .v9 → r ≠ .v10 → s₁.vpr r = s.vpr r :=
    fun r n6 n7 n8 n9 n10 => o₁.v r (by simp [n6, n7, n8, n9, n10])
  have b6 : ∀ i < 4, (vword (s₁.vpr .v6) i).toNat < 16 * 3329 := fun i hi => by
    rw [e6 i hi, bx, BitVec.toNat_ofNat]
    have := shT_lt (vword (s.vpr .v4) i).toNat (vword (s.vpr .v7) i).isLt
    have := h.x i hi; omega
  have b7 : ∀ i < 4, (vword (s₁.vpr .v7) i).toNat < 16 * 3329 := fun i hi => by
    rw [e7 i hi, by', BitVec.toNat_ofNat]
    have := h.x i hi; omega
  refine WP.mono (vred_ok .v6 (by decide) (by decide) (by decide) (by decide)
    (by rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.q)
    (by rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.q2)
    (by rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16)
    (by rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17) b6)
    fun s₂ ⟨f6, o₂⟩ => ?_
  have k2 : ∀ r, r ≠ .v6 → r ≠ .v10 → s₂.vpr r = s₁.vpr r := fun r n6 n10 => o₂.v r (by simp [n6, n10])
  refine WP.mono (vred_ok .v7 (by decide) (by decide) (by decide) (by decide)
    (by rw [k2 _ (by decide) (by decide), k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.q)
    (by rw [k2 _ (by decide) (by decide), k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.q2)
    (by rw [k2 _ (by decide) (by decide), k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16)
    (by rw [k2 _ (by decide) (by decide), k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17)
    (fun i hi => by rw [k2 _ (by decide) (by decide)]; exact b7 i hi))
    fun s₃ ⟨f7, o₃⟩ => ⟨fun i hi => ?_, fun i hi => ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [o₃.v .v6 (by decide), f6 i hi, e6 i hi, bx, BitVec.toNat_ofNat, bxR]
    have := shT_lt (vword (s.vpr .v4) i).toNat (vword (s.vpr .v7) i).isLt
    have := h.x i hi
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)]
  · rw [f7 i hi, k2 _ (by decide) (by decide), e7 i hi, by', BitVec.toNat_ofNat, byR]
    have := h.x i hi
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n6, n7, n8, n9, n10⟩ := hr
    rw [o₃.v r (by simp [n7, n10]), k2 r n6 n10, k r n6 n7 n8 n9 n10]
  · rw [o₃.gpr, o₂.gpr, o₁.gpr]
  · rw [o₃.mem, o₂.mem, o₁.mem]
  · rw [o₃.rd, o₂.rd, o₁.rd]
  · rw [o₃.wr, o₂.wr, o₁.wr]
  · rw [o₃.sp, o₂.sp, o₁.sp]
  · rw [o₃.lr, o₂.lr, o₁.lr]

/-- The inverse butterfly's results, word by word, not reduced. -/
def ix (x y : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (x.toNat + y.toNat)
def iy (x y w : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (shT (y.toNat + 64 * 3329 - x.toNat) w.toNat)

theorem vibfly_ok {X : Nat} (hX : X ≤ 64 * 3329) {s : State} (h : BIn X s) :
    WP isa (.block vibfly) s fun s' =>
      (∀ i < 4, vword (s'.vpr .v10) i = ix (vword (s.vpr .v6) i) (vword (s.vpr .v7) i)) ∧
      (∀ i < 4, vword (s'.vpr .v8) i = iy (vword (s.vpr .v6) i) (vword (s.vpr .v7) i) (vword (s.vpr .v4) i)) ∧
      VOnly [.v6, .v7, .v8, .v9, .v10] s s' := by
  apply WP.of_runBlock
  simp only [vibfly, mulZL, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec_vmulE, exec_vmulO, exec_perm, exec_vmuluwm, exec_vsub, exec_vadd, vpr_writeV,
    Option.some.injEq, exists_eq_left', reduceCtorEq, ite_true, ite_false, h.q, h.c, h.q64]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  · have hx := h.x i hi
    have hy := h.y i hi
    simp only [vword_ofVWords _ hi]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ix, BitVec.toNat_ofNat]
  · have hx := h.x i hi
    have hy := h.y i hi
    obtain ⟨-, -, -, q64⟩ := vword_qk hi
    have hY : (vword (s.vpr .v7) i + vword q64Vec i - vword (s.vpr .v6) i).toNat =
        (vword (s.vpr .v7) i).toNat + 64 * 3329 - (vword (s.vpr .v6) i).toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, q64]; omega_using [hx, hy, hX]
    have mz := mulZL_word (vword (s.vpr .v7) i + vword q64Vec i - vword (s.vpr .v6) i) (vword (s.vpr .v4) i)
      (vword (s.vpr .v5) i) (prod_small (by rw [hY]; omega_using [hx, hy, hX]) (h.w i hi)) (h.w' i hi)
    simp only [vword_ofVWords _ hi, vword_hi _ _ hi, vword_qVec hi] at mz ⊢
    apply BitVec.eq_of_toNat_eq
    rw [mz, iy, hY, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := shT_lt (vword (s.vpr .v4) i).toNat (show (vword (s.vpr .v7) i).toNat + 64 * 3329 -
        (vword (s.vpr .v6) i).toNat < 2 ^ 32 by omega_using [hx, hy, hX]); omega_using [this])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨-, n7, n8, n9, n10⟩ := hr
    simp only [vpr_writeV, n7, n8, n9, n10, ite_false]

/-! ## Rows of four coefficients -/

section
open VG.Proof.MlKem VG.Spec.MlKem

theorem coeffAddr_add (F : Addr) (j q : Nat) :
    coeffAddr F j + BitVec.ofNat 64 (4 * q) = coeffAddr F (j + q) := by
  rw [coeffAddr, coeffAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem row_lane {m : Mem} {F : Addr} {f : Poly} (h : PolyIs m F f) {j : Nat} (hj : j + 4 ≤ 256) {p : Nat}
    (hp : p < 4) : vword (swapDwords (m.read (coeffAddr F j) 16)) p = BitVec.ofNat 32 (f[j + (p ^^^ 1)]!).val := by
  rw [vword_load _ _ hp, coeffAddr_add, ← coeffAt_eq]
  exact polyIs_coeffAt h (by have := xor1_lt hp; rw [n_eq]; omega_using [hj, this])

/-- A coefficient after `stxvd2x` of a row from `j`. -/
theorem coeffAt_row (m : Mem) (F : Addr) (j : Nat) (v : BitVec 128) {i : Nat} (hi : i < 256)
    (hj : j + 4 ≤ 256) :
    coeffAt (m.write (coeffAddr F j) 16 (swapDwords v)) F i =
      if j ≤ i ∧ i < j + 4 then vword v ((i - j) ^^^ 1) else coeffAt m F i := by
  split
  · rename_i h
    rw [coeffAt_eq, show coeffAddr F i = coeffAddr F j + BitVec.ofNat 64 (4 * (i - j)) by
      rw [coeffAddr_add, show j + (i - j) = i by omega_using [h]]]
    exact readW_store _ _ _ (by omega_using [h])
  · have hw : m.write (coeffAddr F j) 16 (swapDwords v) = m.writeW (coeffAddr F j) (swapDwords v) := by
      simp only [Mem.writeW, BitVec.setWidth_eq]
    rw [hw]
    exact Mem.readW_writeW_sep (Offset.sep F (by omega_arith) (by omega_using [hi]) (by omega_using [hj])) (by decide)

theorem toNat_val32 (a : Zq) : (BitVec.ofNat 32 a.val).toNat = a.val := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := val_lt a; omega_using [this])

/-- A stored polynomial whose coefficient `i` is congruent to `P`'s and below `b i`. -/
structure PolyLz (m : Mem) (F : Addr) (P : Poly) (b : Nat → Nat) : Prop where
  cong : ∀ i < 256, (coeffAt m F i).toNat % 3329 = (P[i]!).val
  lt : ∀ i < 256, (coeffAt m F i).toNat < b i

theorem PolyLz.of_both {m : Mem} {F : Addr} {P : Poly} {b : Nat → Nat}
    (h : ∀ i < 256, (coeffAt m F i).toNat % 3329 = (P[i]!).val ∧ (coeffAt m F i).toNat < b i) : PolyLz m F P b :=
  ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩

theorem PolyLz.of_polyIs {m : Mem} {F : Addr} {P : Poly} (h : PolyIs m F P) : PolyLz m F P fun _ => 3329 :=
  ⟨fun i hi => by rw [polyIs_toNat h (by rw [n_eq]; exact hi)]; exact Nat.mod_eq_of_lt (P[i]!).isLt,
   fun i hi => by rw [polyIs_toNat h (by rw [n_eq]; exact hi)]; exact (P[i]!).isLt⟩

theorem PolyLz.polyIs {m : Mem} {F : Addr} {P : Poly} {b : Nat → Nat} (h : PolyLz m F P b)
    (hb : ∀ i < 256, b i ≤ 3329) : PolyIs m F P :=
  polyIs_of_toNat fun i hi => by
    rw [n_eq] at hi
    rw [← h.cong i hi, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (h.lt i hi) (hb i hi))]

theorem PolyLz.mono {m : Mem} {F : Addr} {P : Poly} {b b' : Nat → Nat} (h : PolyLz m F P b)
    (hb : ∀ i < 256, b i ≤ b' i) : PolyLz m F P b' :=
  ⟨h.cong, fun i hi => Nat.lt_of_lt_of_le (h.lt i hi) (hb i hi)⟩

/-- A lane of a row loaded from a stored polynomial. -/
theorem lz_row {m : Mem} {F : Addr} {P : Poly} {b : Nat → Nat} (h : PolyLz m F P b) {j : Nat} (hj : j + 4 ≤ 256)
    {p : Nat} (hp : p < 4) :
    (vword (swapDwords (m.read (coeffAddr F j) 16)) p).toNat % 3329 = (P[j + (p ^^^ 1)]!).val ∧
    (vword (swapDwords (m.read (coeffAddr F j) 16)) p).toNat < b (j + (p ^^^ 1)) := by
  rw [vword_load _ _ hp, coeffAddr_add, ← coeffAt_eq]
  have := xor1_lt hp
  exact ⟨h.cong _ (by omega), h.lt _ (by omega)⟩

/-- Two rows stored over a polynomial. -/
theorem polyLz_rows {m : Mem} {F : Addr} {f g : Poly} {b b' : Nat → Nat} (h : PolyLz m F f b) {j₁ j₂ : Nat}
    (h1 : j₁ + 4 ≤ 256) (h2 : j₂ + 4 ≤ 256) {A B : BitVec 128}
    (hA : ∀ p < 4, (vword A p).toNat % 3329 = (g[j₁ + (p ^^^ 1)]!).val ∧ (vword A p).toNat < b' (j₁ + (p ^^^ 1)))
    (hB : ∀ p < 4, (vword B p).toNat % 3329 = (g[j₂ + (p ^^^ 1)]!).val ∧ (vword B p).toNat < b' (j₂ + (p ^^^ 1)))
    (hf : ∀ i < 256, ¬ (j₁ ≤ i ∧ i < j₁ + 4) → ¬ (j₂ ≤ i ∧ i < j₂ + 4) → g[i]! = f[i]! ∧ b i ≤ b' i) :
    PolyLz ((m.write (coeffAddr F j₁) 16 (swapDwords A)).write (coeffAddr F j₂) 16 (swapDwords B)) F g b' := by
  refine PolyLz.of_both fun i hi => ?_
  rw [coeffAt_row _ _ _ _ hi h2, coeffAt_row _ _ _ _ hi h1]
  by_cases r2 : j₂ ≤ i ∧ i < j₂ + 4
  · have l := xor1_lt (e := i - j₂) (by omega_using [r2]); have e := xor1_xor1 (i - j₂)
    rw [ite_eq_left r2]; have := hB _ l; rwa [e, Nat.add_sub_cancel' r2.1] at this
  rw [ite_eq_right r2]
  by_cases r1 : j₁ ≤ i ∧ i < j₁ + 4
  · have l := xor1_lt (e := i - j₁) (by omega_using [r1]); have e := xor1_xor1 (i - j₁)
    rw [ite_eq_left r1]; have := hA _ l; rwa [e, Nat.add_sub_cancel' r1.1] at this
  rw [ite_eq_right r1]
  obtain ⟨e1, e2⟩ := hf i hi r1 r2
  rw [e1]; exact ⟨h.cong i hi, Nat.lt_of_lt_of_le (h.lt i hi) e2⟩

/-! ### The butterflies' lanes, congruent to the spec's -/

theorem mod_shT {y : BitVec 32} {b : Zq} (w : Zq) (hy : y.toNat % 3329 = b.val) :
    shT y.toNat w.val % 3329 = (w * b).val := by
  rw [shT_mod _ y.isLt, val_mul, Nat.mul_mod, hy, Nat.mod_eq_of_lt (val_lt w), Nat.mul_comm]

theorem bx_lz {x y : BitVec 32} {a b w : Zq} {X : Nat} (hx : x.toNat % 3329 = a.val)
    (hy : y.toNat % 3329 = b.val) (hxX : x.toNat < X) (hX : X + 2 * 3329 ≤ 2 ^ 32) :
    (bx x y (BitVec.ofNat 32 w.val)).toNat % 3329 = (a + w * b).val ∧
    (bx x y (BitVec.ofNat 32 w.val)).toNat < X + 2 * 3329 := by
  have hm := mod_shT w hy
  have hs := shT_lt w.val y.isLt
  have hk := val_lt (w * b)
  rw [bx, toNat_val32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega), val_add']
  generalize (w * b).val = K at hm hk ⊢
  simp only [q]; constructor <;> omega

theorem by_lz {x y : BitVec 32} {a b w : Zq} {X : Nat} (hx : x.toNat % 3329 = a.val)
    (hy : y.toNat % 3329 = b.val) (hxX : x.toNat < X) (hX : X + 2 * 3329 ≤ 2 ^ 32) :
    (by' x y (BitVec.ofNat 32 w.val)).toNat % 3329 = (a - w * b).val ∧
    (by' x y (BitVec.ofNat 32 w.val)).toNat < X + 2 * 3329 := by
  have hm := mod_shT w hy
  have hs := shT_lt w.val y.isLt
  have hk := val_lt (w * b)
  rw [by', toNat_val32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega), val_sub']
  generalize (w * b).val = K at hm hk ⊢
  simp only [q]; constructor <;> omega

theorem bxR_lz {x y : BitVec 32} {a b w : Zq} (hx : x.toNat % 3329 = a.val) (hy : y.toNat % 3329 = b.val) :
    (bxR x y (BitVec.ofNat 32 w.val)).toNat % 3329 = (a + w * b).val ∧
    (bxR x y (BitVec.ofNat 32 w.val)).toNat < 3329 := by
  have hm := mod_shT w hy
  have hk := val_lt (w * b)
  rw [bxR, toNat_val32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega), val_add']
  generalize (w * b).val = K at hm hk ⊢
  simp only [q]; constructor <;> omega

theorem byR_lz {x y : BitVec 32} {a b w : Zq} (hx : x.toNat % 3329 = a.val) (hy : y.toNat % 3329 = b.val) :
    (byR x y (BitVec.ofNat 32 w.val)).toNat % 3329 = (a - w * b).val ∧
    (byR x y (BitVec.ofNat 32 w.val)).toNat < 3329 := by
  have hm := mod_shT w hy
  have hs := shT_lt w.val y.isLt
  have hk := val_lt (w * b)
  rw [byR, toNat_val32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega), val_sub']
  generalize (w * b).val = K at hm hk ⊢
  simp only [q]; constructor <;> omega

theorem ix_lz {x y : BitVec 32} {a b : Zq} {X : Nat} (hx : x.toNat % 3329 = a.val)
    (hy : y.toNat % 3329 = b.val) (hxX : x.toNat < X) (hyX : y.toNat < X) (hX : 2 * X ≤ 2 ^ 32) :
    (ix x y).toNat % 3329 = (a + b).val ∧ (ix x y).toNat < 2 * X := by
  rw [ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega), val_add']
  simp only [q]; constructor <;> omega

theorem iy_lz {x y : BitVec 32} {a b w : Zq} {X : Nat} (hx : x.toNat % 3329 = a.val)
    (hy : y.toNat % 3329 = b.val) (hxX : x.toNat < X) (hyX : y.toNat < X) (hX : X ≤ 64 * 3329) :
    (iy x y (BitVec.ofNat 32 w.val)).toNat % 3329 = (w * (b - a)).val ∧
    (iy x y (BitVec.ofNat 32 w.val)).toNat < 2 * 3329 := by
  have hD : y.toNat + 64 * 3329 - x.toNat < 2 ^ 32 := by omega
  have hs := shT_lt w.val hD
  have ha := val_lt a
  have hDE : (y.toNat + 64 * 3329 - x.toNat) % 3329 = (b.val + (q - a.val)) % q := by simp only [q]; omega
  rw [iy, toNat_val32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)]
  refine ⟨?_, hs⟩
  rw [shT_mod _ hD, val_mul, val_sub', ← Nat.mod_mul_mod, hDE, Nat.mul_comm]

end

/-! ## The body of the inner loop -/

/-- What a step of the inner loop keeps. -/
structure Kept (s s' : State) : Prop where
  g : ∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r10 → s'.gpr r = s.gpr r
  v : ∀ v, v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → v ≠ .v10 → s'.vpr v = s.vpr v
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem body_ok {X : Nat} (hX : X ≤ 64 * 3329) {s : State}
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
    (ib : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16)
    (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16) (ob : InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16)
    (hx : ∀ i < 4, (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i).toNat < X)
    (hy : ∀ i < 4, (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i).toNat < X)
    (hw : ∀ i < 4, (vword (s.vpr .v4) i).toNat < 3329)
    (hw' : ∀ i < 4, (vword (s.vpr .v5) i).toNat = (vword (s.vpr .v4) i).toNat * 2 ^ 32 / 3329)
    (hq : s.vpr .v0 = qVec) (hc : s.vpr .v1 = ctlHi) (hq2 : s.vpr .v14 = q2Vec) (hq64 : s.vpr .v18 = q64Vec) :
    WP isa (.block vbflyBody) s fun s' => ∃ A B : BitVec 128,
      (∀ i < 4, vword A i = bx (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i)
        (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i) (vword (s.vpr .v4) i)) ∧
      (∀ i < 4, vword B i = by' (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i)
        (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i) (vword (s.vpr .v4) i)) ∧
      s'.mem = (s.mem.write (s.gpr .r3 + s.gpr .r5) 16 (swapDwords A)).write (s.gpr .r3 + s.gpr .r6) 16
        (swapDwords B) ∧
      s'.gpr .r5 = s.gpr .r5 + 16 ∧ s'.gpr .r6 = s.gpr .r6 + 16 ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧
      Kept s s' := by
  rw [vbflyBody, WP.block_append_iff, WP.block_append_iff]
  apply WP.of_runBlock
  rw [runBlock_cons, exec_lxvd2x .v6 .r3 .r5 s (by decide) ia, runStep_some, runBlock_cons,
    exec_lxvd2x .v7 .r3 .r6 _ (by decide) (by exact ib), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_⟩
  refine WP.mono (vbfly_ok hX ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩)
    fun s₂ ⟨h6, h7, hv⟩ => ?_
  · simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]; exact hx i hi
  · simp only [vpr_writeV, ite_true]; exact hy i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw' i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq2
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq64
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hc
  have g₂ : s₂.gpr = s.gpr := hv.gpr
  have oa' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r5) 16 := by rw [hv.wr, g₂]; exact oa
  have ob' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r6) 16 := by rw [hv.wr, g₂]; exact ob
  apply WP.of_runBlock
  rw [runBlock_cons, exec_stxvd2x .v6 .r3 .r5 s₂ (by decide) oa', runStep_some, runBlock_cons,
    exec_stxvd2x .v7 .r3 .r6 _ (by decide) (by exact ob'), runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, s₂.vpr .v6, s₂.vpr .v7, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ⟨fun r h5 h6' h10 => ?_,
    fun v n6 n7 n8 n9 n10 => ?_, hv.rd, hv.wr, hv.sp, hv.lr⟩⟩
  · rw [h6 i hi]; simp only [vpr_writeV, mem_writeV, gpr_writeV, reduceCtorEq, ite_true, ite_false]
  · rw [h7 i hi]; simp only [vpr_writeV, mem_writeV, gpr_writeV, reduceCtorEq, ite_true, ite_false]
  · simp only [State.write, hv.mem, g₂, mem_writeV]
  · simp only [RegUpd.gpr_write, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, g₂, ite_true]; rfl
  · simp only [RegUpd.gpr_write, g₂, h5, h6', h10, ite_false]
  · show s₂.vpr v = s.vpr v
    rw [hv.v v (by simp [n6, n7, n8, n9, n10])]
    simp only [vpr_writeV, n6, n7, ite_false]

/-! ## The last layer: two blocks of `len = 2` per step -/

theorem vword_lo (n m : BitVec 128) {p : Nat} (hp : p < 4) :
    vword (permV n m ctlLo) p = if p < 2 then vword n p else vword m (p - 2) := by
  rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 1) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 4) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 5) (by decide) (by decide) (by decide)]; which_word

theorem vword_hi2 (n m : BitVec 128) {p : Nat} (hp : p < 4) :
    vword (permV n m ctlHi2) p = if p < 2 then vword n (p + 2) else vword m p := by
  rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 3) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 6) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 7) (by decide) (by decide) (by decide)]; which_word

theorem vword_pw (n : BitVec 128) {p : Nat} (hp : p < 4) :
    vword (permV n n ctlPw) p = vword n (if p < 2 then 1 else 3) := by
  rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 1) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 1) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 3) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 3) (by decide) (by decide) (by decide)]; which_word

theorem vword_pwp (n : BitVec 128) {p : Nat} (hp : p < 4) :
    vword (permV n n ctlPwp) p = vword n (if p < 2 then 0 else 2) := by
  rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide)]; which_word
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide)]; which_word

/-- What a step of the last layer keeps. -/
structure Kept2 (s s' : State) : Prop where
  g : ∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r10 → s'.gpr r = s.gpr r
  v : ∀ v, v ≠ .v4 → v ≠ .v5 → v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → v ≠ .v10 → v ≠ .v11 →
    s'.vpr v = s.vpr v
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

/-- A step of the last layer: the rows `R` and `T` of four coefficients and
the zetas `Z` (`ζ'ₖ, ζₖ, ζ'ₖ₊₁, ζₖ₊₁`). -/
theorem body2_ok {s : State} {R T Z : BitVec 128}
    (iz : exec zload s = some (s.writeV .v11 Z))
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
    (ib : InRegions (s.rd ++ s.wr) (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16)
    (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16)
    (ob : InRegions s.wr (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16)
    (eR : swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16) = R)
    (eT : swapDwords (s.mem.read (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16) = T)
    (hR : ∀ i < 4, (vword R i).toNat < 13 * 3329) (hT : ∀ i < 4, (vword T i).toNat < 13 * 3329)
    (hz1 : (vword Z 1).toNat < 3329) (hz3 : (vword Z 3).toNat < 3329)
    (hz0 : (vword Z 0).toNat = (vword Z 1).toNat * 2 ^ 32 / 3329)
    (hz2 : (vword Z 2).toNat = (vword Z 3).toNat * 2 ^ 32 / 3329)
    (h0 : s.vpr .v0 = qVec) (h1 : s.vpr .v1 = ctlHi) (h2 : s.vpr .v2 = ctlLo) (h3 : s.vpr .v3 = ctlHi2)
    (h12 : s.vpr .v12 = ctlPw) (h13 : s.vpr .v13 = ctlPwp) (h14 : s.vpr .v14 = q2Vec) (h16 : s.vpr .v16 = q4Vec)
    (h17 : s.vpr .v17 = q8Vec) (h18 : s.vpr .v18 = q64Vec) :
    WP isa (.block vbfly2Body) s fun s' => ∃ A B : BitVec 128,
      (∀ p < 4, vword A p = if p < 2 then bxR (vword R p) (vword R (p + 2)) (vword Z 1)
        else byR (vword R (p - 2)) (vword R p) (vword Z 1)) ∧
      (∀ p < 4, vword B p = if p < 2 then bxR (vword T p) (vword T (p + 2)) (vword Z 3)
        else byR (vword T (p - 2)) (vword T p) (vword Z 3)) ∧
      s'.mem = (s.mem.write (s.gpr .r3 + s.gpr .r5) 16 (swapDwords A)).write
        (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16 (swapDwords B) ∧
      s'.gpr .r5 = s.gpr .r5 + BitVec.ofNat 64 32 ∧ s'.gpr .r7 = s.gpr .r7 + BitVec.ofNat 64 16 ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ Kept2 s s' := by
  rw [vbfly2Body, WP.block_append_iff, WP.block_append_iff]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, exec_perm, iz,
    exec_addi (show Reg.r5 ≠ .r0 by decide) (show 16 < 2 ^ 15 by decide)]
  rw [exec_lxvd2x .v8 .r3 .r5 _ (by decide) (by exact ia), runStep_some, runBlock_cons,
    exec_lxvd2x .v9 .r3 .r6 _ (by decide) (by exact ib), runStep_some, runBlock_cons, exec_perm, runStep_some,
    runBlock_cons, exec_perm, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_⟩
  simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_true, ite_false, h2, h3, h12, h13]
  refine WP.mono (vbflyR_ok ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
      (by simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h16)
      (by simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h17))
    fun s₂ ⟨h6, h7, hv⟩ => ?_
  · simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write, RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false]
    rw [vword_lo _ _ hi]; split
    · exact hR _ hi
    · exact hT _ (by omega_using [hi])
  · simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write, RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false]
    rw [vword_hi2 _ _ hi]; split
    · exact hR _ (by omega_arith)
    · exact hT _ hi
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false, ite_true]
    rw [vword_pw _ hi]; split
    · exact hz1
    · exact hz3
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false, ite_true]
    rw [vword_pw _ hi, vword_pwp _ hi]; split
    · exact hz0
    · exact hz2
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h0
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h14
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h18
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h1
  have g₂ : ∀ r, s₂.gpr r = if r = .r6 then s.gpr .r5 + BitVec.ofNat 64 16 else s.gpr r := fun r => by
    rw [hv.gpr]; rfl
  have m₂ : s₂.mem = s.mem := hv.mem
  have v₂ : ∀ v, v ≠ .v4 → v ≠ .v5 → v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → v ≠ .v10 → v ≠ .v11 →
      s₂.vpr v = s.vpr v := fun v n4 n5 n6 n7 n8 n9 n10 n11 => by
    rw [hv.v v (by simp [n6, n7, n8, n9, n10])]
    simp only [vpr_writeV, vpr_write, n4, n5, n6, n7, n8, n9, n11, ite_false]
  have oa' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r5) 16 := by
    rw [hv.wr, g₂, g₂]; simpa only [wr_writeV, RegUpd.wr_write, reduceCtorEq, ite_false] using oa
  have ob' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r6) 16 := by
    rw [hv.wr, g₂, g₂]; simpa only [wr_writeV, RegUpd.wr_write, reduceCtorEq, ite_false, ite_true] using ob
  apply WP.of_runBlock
  rw [runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_cons,
    exec_stxvd2x .v8 .r3 .r5 _ (by decide) (by exact oa'), runStep_some, runBlock_cons,
    exec_stxvd2x .v9 .r3 .r6 _ (by decide) (by exact ob'), runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  have e2 := v₂ .v2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := v₂ .v3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, rfl, permV (s₂.vpr .v6) (s₂.vpr .v7) ctlLo, permV (s₂.vpr .v6) (s₂.vpr .v7) ctlHi2,
    fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, ⟨fun r h5 h6' h7' h10 => ?_,
    fun v n4 n5 n6 n7 n8 n9 n10 n11 => ?_, hv.rd, hv.wr, hv.sp, hv.lr⟩⟩
  · rw [vword_lo _ _ hp]
    split
    · rename_i lt
      rw [h6 p hp]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ hp, vword_hi2 _ _ hp,
        vword_pw _ hp, lt]
    · rename_i ge
      have h4 : p - 2 < 4 := by omega_using [hp]
      have lt : p - 2 < 2 := by omega_using [hp]
      have e : p - 2 + 2 = p := by omega_using [ge]
      rw [h7 (p - 2) h4]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ h4, vword_hi2 _ _ h4,
        vword_pw _ h4, lt, e]
  · rw [vword_hi2 _ _ hp]
    split
    · rename_i lt
      have h4 : p + 2 < 4 := by omega_using [lt]
      have ge : ¬ p + 2 < 2 := by omega_arith
      rw [h6 (p + 2) h4]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ h4, vword_hi2 _ _ h4,
        vword_pw _ h4, ge, Nat.add_sub_cancel]
    · rename_i ge
      rw [h7 p hp]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ hp, vword_hi2 _ _ hp,
        vword_pw _ hp, ge]
  · show (s₂.mem.write _ 16 _).write _ 16 _ = _
    simp only [m₂, gpr_writeV, vpr_writeV, g₂, e2, e3, h2, h3, reduceCtorEq, ite_false, ite_true]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, h5, h6', h7', h10, ite_false]
  · simp only [vpr_writeV, vpr_write, n8, n9, ite_false]
    exact v₂ v n4 n5 n6 n7 n8 n9 n10 n11

/-! ## The inverse NTT's bodies -/

theorem ibody_ok {X : Nat} (hX : X ≤ 64 * 3329) {s : State}
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
    (ib : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16)
    (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16) (ob : InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16)
    (hx : ∀ i < 4, (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i).toNat < X)
    (hy : ∀ i < 4, (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i).toNat < X)
    (hw : ∀ i < 4, (vword (s.vpr .v4) i).toNat < 3329)
    (hw' : ∀ i < 4, (vword (s.vpr .v5) i).toNat = (vword (s.vpr .v4) i).toNat * 2 ^ 32 / 3329)
    (hq : s.vpr .v0 = qVec) (hc : s.vpr .v1 = ctlHi) (hq2 : s.vpr .v14 = q2Vec) (hq64 : s.vpr .v18 = q64Vec) :
    WP isa (.block vibflyBody) s fun s' => ∃ A B : BitVec 128,
      (∀ i < 4, vword A i = ix (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i)
        (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i)) ∧
      (∀ i < 4, vword B i = iy (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i)
        (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) i) (vword (s.vpr .v4) i)) ∧
      s'.mem = (s.mem.write (s.gpr .r3 + s.gpr .r5) 16 (swapDwords A)).write (s.gpr .r3 + s.gpr .r6) 16
        (swapDwords B) ∧
      s'.gpr .r5 = s.gpr .r5 + 16 ∧ s'.gpr .r6 = s.gpr .r6 + 16 ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧
      Kept s s' := by
  rw [vibflyBody, WP.block_append_iff, WP.block_append_iff]
  apply WP.of_runBlock
  rw [runBlock_cons, exec_lxvd2x .v6 .r3 .r5 s (by decide) ia, runStep_some, runBlock_cons,
    exec_lxvd2x .v7 .r3 .r6 _ (by decide) (by exact ib), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_⟩
  refine WP.mono (vibfly_ok hX ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩)
    fun s₂ ⟨h6, h7, hv⟩ => ?_
  · simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]; exact hx i hi
  · simp only [vpr_writeV, ite_true]; exact hy i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw' i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq2
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq64
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hc
  have g₂ : s₂.gpr = s.gpr := hv.gpr
  have oa' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r5) 16 := by rw [hv.wr, g₂]; exact oa
  have ob' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r6) 16 := by rw [hv.wr, g₂]; exact ob
  apply WP.of_runBlock
  rw [runBlock_cons, exec_stxvd2x .v10 .r3 .r5 s₂ (by decide) oa', runStep_some, runBlock_cons,
    exec_stxvd2x .v8 .r3 .r6 _ (by decide) (by exact ob'), runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, s₂.vpr .v10, s₂.vpr .v8, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ⟨fun r h5 h6' h10 => ?_,
    fun v n6 n7 n8 n9 n10 => ?_, hv.rd, hv.wr, hv.sp, hv.lr⟩⟩
  · rw [h6 i hi]; simp only [vpr_writeV, mem_writeV, gpr_writeV, reduceCtorEq, ite_true, ite_false]
  · rw [h7 i hi]; simp only [vpr_writeV, mem_writeV, gpr_writeV, reduceCtorEq, ite_true, ite_false]
  · simp only [State.write, hv.mem, g₂, mem_writeV]
  · simp only [RegUpd.gpr_write, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, g₂, ite_true]; rfl
  · simp only [RegUpd.gpr_write, g₂, h5, h6', h10, ite_false]
  · show s₂.vpr v = s.vpr v
    rw [hv.v v (by simp [n6, n7, n8, n9, n10])]
    simp only [vpr_writeV, n6, n7, ite_false]

/-- A step of the inverse NTT's first layer: the rows `R` and `T` of four
coefficients and the zetas `Z` (`ζ'ₖ, ζₖ, ζ'ₖ₊₁, ζₖ₊₁`), `ζₖ` that of `T`'s
block and `ζₖ₊₁` that of `R`'s. -/
theorem ibody2_ok {s : State} {R T Z : BitVec 128}
    (iz : exec zload s = some (s.writeV .v11 Z))
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
    (ib : InRegions (s.rd ++ s.wr) (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16)
    (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16)
    (ob : InRegions s.wr (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16)
    (eR : swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16) = R)
    (eT : swapDwords (s.mem.read (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16) = T)
    (hR : ∀ i < 4, (vword R i).toNat < 3329) (hT : ∀ i < 4, (vword T i).toNat < 3329)
    (hz1 : (vword Z 1).toNat < 3329) (hz3 : (vword Z 3).toNat < 3329)
    (hz0 : (vword Z 0).toNat = (vword Z 1).toNat * 2 ^ 32 / 3329)
    (hz2 : (vword Z 2).toNat = (vword Z 3).toNat * 2 ^ 32 / 3329)
    (h0 : s.vpr .v0 = qVec) (h1 : s.vpr .v1 = ctlHi) (h2 : s.vpr .v2 = ctlLo) (h3 : s.vpr .v3 = ctlHi2)
    (h12 : s.vpr .v12 = ctlPw) (h13 : s.vpr .v13 = ctlPwp) (h14 : s.vpr .v14 = q2Vec) (h18 : s.vpr .v18 = q64Vec) :
    WP isa (.block vibfly2Body) s fun s' => ∃ A B : BitVec 128,
      (∀ p < 4, vword A p = if p < 2 then ix (vword T p) (vword T (p + 2))
        else iy (vword T (p - 2)) (vword T p) (vword Z 1)) ∧
      (∀ p < 4, vword B p = if p < 2 then ix (vword R p) (vword R (p + 2))
        else iy (vword R (p - 2)) (vword R p) (vword Z 3)) ∧
      s'.mem = (s.mem.write (s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16)) 16 (swapDwords A)).write
        (s.gpr .r3 + s.gpr .r5) 16 (swapDwords B) ∧
      s'.gpr .r5 = s.gpr .r5 + BitVec.ofNat 64 32 ∧ s'.gpr .r7 = s.gpr .r7 - BitVec.ofNat 64 16 ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ Kept2 s s' := by
  rw [vibfly2Body, WP.block_append_iff, WP.block_append_iff]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, exec_perm, iz,
    exec_addi (show Reg.r5 ≠ .r0 by decide) (show 16 < 2 ^ 15 by decide)]
  rw [exec_lxvd2x .v8 .r3 .r5 _ (by decide) (by exact ia), runStep_some, runBlock_cons,
    exec_lxvd2x .v9 .r3 .r6 _ (by decide) (by exact ib), runStep_some, runBlock_cons, exec_perm, runStep_some,
    runBlock_cons, exec_perm, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_⟩
  simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_true, ite_false, h2, h3, h12, h13]
  refine WP.mono (vibfly_ok (X := 3329) (by decide) ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩)
    fun s₂ ⟨h6, h7, hv⟩ => ?_
  · simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write, RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false]
    rw [vword_lo _ _ hi]; split
    · exact hT _ hi
    · exact hR _ (by omega_using [hi])
  · simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write, RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false]
    rw [vword_hi2 _ _ hi]; split
    · exact hT _ (by omega_arith)
    · exact hR _ hi
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false, ite_true]
    rw [vword_pw _ hi]; split
    · exact hz1
    · exact hz3
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false, ite_true]
    rw [vword_pw _ hi, vword_pwp _ hi]; split
    · exact hz0
    · exact hz2
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h0
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h14
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h18
  · simp only [vpr_writeV, vpr_write, reduceCtorEq, ite_false]; exact h1
  have g₂ : ∀ r, s₂.gpr r = if r = .r6 then s.gpr .r5 + BitVec.ofNat 64 16 else s.gpr r := fun r => by
    rw [hv.gpr]; rfl
  have m₂ : s₂.mem = s.mem := hv.mem
  have v₂ : ∀ v, v ≠ .v4 → v ≠ .v5 → v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → v ≠ .v10 → v ≠ .v11 →
      s₂.vpr v = s.vpr v := fun v n4 n5 n6 n7 n8 n9 n10 n11 => by
    rw [hv.v v (by simp [n6, n7, n8, n9, n10])]
    simp only [vpr_writeV, vpr_write, n4, n5, n6, n7, n8, n9, n11, ite_false]
  have oa' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r5) 16 := by
    rw [hv.wr, g₂, g₂]; simpa only [wr_writeV, RegUpd.wr_write, reduceCtorEq, ite_false] using oa
  have ob' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r6) 16 := by
    rw [hv.wr, g₂, g₂]; simpa only [wr_writeV, RegUpd.wr_write, reduceCtorEq, ite_false, ite_true] using ob
  apply WP.of_runBlock
  rw [runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_cons,
    exec_stxvd2x .v9 .r3 .r6 _ (by decide) (by exact ob'), runStep_some, runBlock_cons,
    exec_stxvd2x .v10 .r3 .r5 _ (by decide) (by exact oa'), runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  have e2 := v₂ .v2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := v₂ .v3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, rfl, permV (s₂.vpr .v10) (s₂.vpr .v8) ctlLo, permV (s₂.vpr .v10) (s₂.vpr .v8) ctlHi2,
    fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, ⟨fun r h5 h6' h7' h10 => ?_,
    fun v n4 n5 n6 n7 n8 n9 n10 n11 => ?_, hv.rd, hv.wr, hv.sp, hv.lr⟩⟩
  · rw [vword_lo _ _ hp]
    split
    · rename_i lt
      rw [h6 p hp]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ hp, vword_hi2 _ _ hp, lt]
    · rename_i ge
      have h4 : p - 2 < 4 := by omega_using [hp]
      have lt : p - 2 < 2 := by omega_using [hp]
      have e : p - 2 + 2 = p := by omega_using [ge]
      rw [h7 (p - 2) h4]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ h4, vword_hi2 _ _ h4,
        vword_pw _ h4, lt, e]
  · rw [vword_hi2 _ _ hp]
    split
    · rename_i lt
      have h4 : p + 2 < 4 := by omega_using [lt]
      have ge : ¬ p + 2 < 2 := by omega_arith
      rw [h6 (p + 2) h4]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ h4, vword_hi2 _ _ h4, ge,
        Nat.add_sub_cancel]
    · rename_i ge
      rw [h7 p hp]
      simp only [vpr_writeV, vpr_write, mem_writeV, gpr_writeV, RegUpd.mem_write,
        RegUpd.gpr_write, eR, eT, reduceCtorEq, ite_true, ite_false, vword_lo _ _ hp, vword_hi2 _ _ hp,
        vword_pw _ hp, ge]
  · show (s₂.mem.write _ 16 _).write _ 16 _ = _
    simp only [m₂, gpr_writeV, vpr_writeV, g₂, e2, e3, h2, h3, reduceCtorEq, ite_false, ite_true]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, g₂, h5, h6', h7', h10, ite_false]
  · simp only [vpr_writeV, vpr_write, n9, n10, ite_false]
    exact v₂ v n4 n5 n6 n7 n8 n9 n10 n11

/-- `mulZ` alone, on words of `v7` below `128q`. -/
theorem mulZ_ok {s : State} (hy : ∀ i < 4, (vword (s.vpr .v7) i).toNat < 128 * 3329)
    (hw : ∀ i < 4, (vword (s.vpr .v4) i).toNat < 3329)
    (hw' : ∀ i < 4, (vword (s.vpr .v5) i).toNat = (vword (s.vpr .v4) i).toNat * 2 ^ 32 / 3329)
    (hq : s.vpr .v0 = qVec) (hc : s.vpr .v1 = ctlHi) :
    WP isa (.block mulZ) s fun s' =>
      (∀ i < 4, vword (s'.vpr .v8) i =
        BitVec.ofNat 32 ((vword (s.vpr .v7) i).toNat * (vword (s.vpr .v4) i).toNat % 3329)) ∧
      VOnly [.v8, .v9] s s' := by
  apply WP.of_runBlock
  simp only [mulZ, mulZL, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec_vmulE, exec_vmulO, exec_perm, exec_vmuluwm, exec_vsub, exec_vminu, vpr_writeV,
    Option.some.injEq, exists_eq_left', reduceCtorEq, ite_true, ite_false, hq, hc]
  refine ⟨fun i hi => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  · have mz := mulZ_word (vword (s.vpr .v7) i) (vword (s.vpr .v4) i) (vword (s.vpr .v5) i)
      (prod_small (hy i hi) (hw i hi)) (hw' i hi)
    simp only [vword_ofVWords _ hi, vword_hi _ _ hi, vword_qVec hi] at mz ⊢
    exact mz
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n8, n9⟩ := hr
    simp only [vpr_writeV, n8, n9, ite_false]

/-- A step of the scaling by `3303`: the row at `[r3 + r5]` times the words of `v4`. -/
theorem sbody_ok {s : State} (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
    (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16)
    (hx : ∀ i < 4, (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i).toNat < 128 * 3329)
    (hw : ∀ i < 4, (vword (s.vpr .v4) i).toNat < 3329)
    (hw' : ∀ i < 4, (vword (s.vpr .v5) i).toNat = (vword (s.vpr .v4) i).toNat * 2 ^ 32 / 3329)
    (hq : s.vpr .v0 = qVec) (hc : s.vpr .v1 = ctlHi) :
    WP isa (.block vscaleBody) s fun s' => ∃ A : BitVec 128,
      (∀ i < 4, vword A i = BitVec.ofNat 32
        ((vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)) i).toNat * (vword (s.vpr .v4) i).toNat % 3329)) ∧
      s'.mem = s.mem.write (s.gpr .r3 + s.gpr .r5) 16 (swapDwords A) ∧
      s'.gpr .r5 = s.gpr .r5 + 16 ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ Kept s s' := by
  rw [vscaleBody, WP.block_append_iff, WP.block_append_iff]
  apply WP.of_runBlock
  rw [runBlock_cons, exec_lxvd2x .v7 .r3 .r5 s (by decide) ia, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_⟩
  refine WP.mono (mulZ_ok (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_) fun s₂ ⟨h8, hv⟩ => ?_
  · simp only [vpr_writeV, ite_true]; exact hx i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hw' i hi
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hq
  · simp only [vpr_writeV, reduceCtorEq, ite_false]; exact hc
  have g₂ : s₂.gpr = s.gpr := hv.gpr
  have oa' : InRegions s₂.wr (s₂.gpr .r3 + s₂.gpr .r5) 16 := by rw [hv.wr, g₂]; exact oa
  apply WP.of_runBlock
  rw [runBlock_cons, exec_stxvd2x .v8 .r3 .r5 s₂ (by decide) oa', runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some,
    runBlock_nil]
  refine ⟨_, rfl, s₂.vpr .v8, fun i hi => ?_, ?_, ?_, ?_, ⟨fun r h5 h6' h10 => ?_,
    fun v n6 n7 n8 n9 n10 => ?_, hv.rd, hv.wr, hv.sp, hv.lr⟩⟩
  · rw [h8 i hi]; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  · simp only [State.write, hv.mem, g₂, mem_writeV]
  · simp only [RegUpd.gpr_write, g₂, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, g₂, ite_true]; rfl
  · simp only [RegUpd.gpr_write, g₂, h5, h10, ite_false]
  · show s₂.vpr v = s.vpr v
    rw [hv.v v (by simp [n8, n9])]
    simp only [vpr_writeV, n7, ite_false]

/-! ## The polynomials -/

section
open VG.Proof.MlKem VG.Spec.MlKem

/-- The bound of coefficient `i` in a layer of blocks of `len`, after `t`
butterflies of the block from `st`: `B'` for the coefficients written,
`B` for the others. -/
def bndG (B B' len st t i : Nat) : Nat := if i < st + t ∨ (st + len ≤ i ∧ i < st + len + t) then B' else B

/-- The bound of coefficient `i` after the coefficients below `e` are written. -/
def bndP (B B' e i : Nat) : Nat := if i < e then B' else B

/-- Four butterflies of a block of the layer with `len`, from `st + t`. -/
theorem group_lz {m : Mem} {F : Addr} {Q : Poly} {len k st t B : Nat} (ht : t + 4 ≤ len)
    (hs : st + 2 * len ≤ 256) (hB : B + 2 * 3329 ≤ 2 ^ 32)
    (h : PolyLz m F (nttBlockN Q len k st t) (bndG B (B + 2 * 3329) len st t)) {A Bv : BitVec 128}
    (hA : ∀ p < 4, vword A p = bx (vword (swapDwords (m.read (coeffAddr F (st + t)) 16)) p)
      (vword (swapDwords (m.read (coeffAddr F (st + t + len)) 16)) p) (BitVec.ofNat 32 (zeta k).val))
    (hBv : ∀ p < 4, vword Bv p = by' (vword (swapDwords (m.read (coeffAddr F (st + t)) 16)) p)
      (vword (swapDwords (m.read (coeffAddr F (st + t + len)) 16)) p) (BitVec.ofNat 32 (zeta k).val)) :
    PolyLz ((m.write (coeffAddr F (st + t)) 16 (swapDwords A)).write (coeffAddr F (st + t + len)) 16
      (swapDwords Bv)) F (nttBlockN Q len k st (t + 4)) (bndG B (B + 2 * 3329) len st (t + 4)) := by
  have hl : 0 < len := by omega_using [ht]
  have hs' : st + 2 * len ≤ n := by rw [n_eq]; exact hs
  have g4 := fun i (hi : i < 256) => nttBlockN_get Q (k := k) (t := t + 4) hl ht hs' (i := i) (by rw [n_eq]; exact hi)
  have g0 := fun i (hi : i < 256) => nttBlockN_get Q (k := k) (t := t) hl (by omega_using [ht]) hs' (i := i) (by rw [n_eq]; exact hi)
  refine polyLz_rows h (j₁ := st + t) (j₂ := st + t + len) (by omega_using [ht, hs]) (by omega_using [ht, hs])
    (fun p hp => ?_) (fun p hp => ?_) (fun i hi r1 r2 => ⟨?_, ?_⟩)
  · have l := xor1_lt hp
    obtain ⟨cx, lx⟩ := lz_row h (j := st + t) (by omega_using [ht, hs]) hp
    obtain ⟨cy, -⟩ := lz_row h (j := st + t + len) (by omega_using [ht, hs]) hp
    simp (disch := omega) only [g0, bndG, ↓ite_eq_right] at cx cy lx
    simp (disch := omega) only [hA p hp, g4, bndG, ↓ite_eq_left]
    rw [Nat.add_right_comm (st + t) len] at cy; exact bx_lz cx cy lx hB
  · have l := xor1_lt hp
    obtain ⟨cx, lx⟩ := lz_row h (j := st + t) (by omega_using [ht, hs]) hp
    obtain ⟨cy, -⟩ := lz_row h (j := st + t + len) (by omega_using [ht, hs]) hp
    simp (disch := omega) only [g0, bndG, ↓ite_eq_right] at cx cy lx
    simp (disch := omega) only [hBv p hp, g4, bndG, ↓ite_eq_left, ↓ite_eq_right]
    rw [show st + t + len + (p ^^^ 1) - len = st + t + (p ^^^ 1) by omega_using []]
    exact by_lz cx cy lx hB
  · rw [g4 i hi, g0 i hi]
    have c1 : (st ≤ i ∧ i < st + (t + 4)) ↔ (st ≤ i ∧ i < st + t) := by omega_using [r1]
    have c2 : (st + len ≤ i ∧ i < st + len + (t + 4)) ↔ (st + len ≤ i ∧ i < st + len + t) := by omega_using [r2]
    simp only [c1, c2]
  · unfold bndG; split <;> split <;> omega

/-- Four inverse butterflies of a block of the layer with `len`, from `st + t`. -/
theorem igroup_lz {m : Mem} {F : Addr} {Q : Poly} {len k st t B : Nat} (ht : t + 4 ≤ len)
    (hs : st + 2 * len ≤ 256) (hB : B ≤ 64 * 3329) (hB1 : 3329 ≤ B)
    (h : PolyLz m F (nttInvBlockN Q len k st t) (bndG B (2 * B) len st t)) {A Bv : BitVec 128}
    (hA : ∀ p < 4, vword A p = ix (vword (swapDwords (m.read (coeffAddr F (st + t)) 16)) p)
      (vword (swapDwords (m.read (coeffAddr F (st + t + len)) 16)) p))
    (hBv : ∀ p < 4, vword Bv p = iy (vword (swapDwords (m.read (coeffAddr F (st + t)) 16)) p)
      (vword (swapDwords (m.read (coeffAddr F (st + t + len)) 16)) p) (BitVec.ofNat 32 (zeta k).val)) :
    PolyLz ((m.write (coeffAddr F (st + t)) 16 (swapDwords A)).write (coeffAddr F (st + t + len)) 16
      (swapDwords Bv)) F (nttInvBlockN Q len k st (t + 4)) (bndG B (2 * B) len st (t + 4)) := by
  have hl : 0 < len := by omega_using [ht]
  have hs' : st + 2 * len ≤ n := by rw [n_eq]; exact hs
  have g4 := fun i (hi : i < 256) => nttInvBlockN_get Q (k := k) (t := t + 4) hl ht hs' (i := i) (by rw [n_eq]; exact hi)
  have g0 := fun i (hi : i < 256) => nttInvBlockN_get Q (k := k) (t := t) hl (by omega_using [ht]) hs' (i := i) (by rw [n_eq]; exact hi)
  refine polyLz_rows h (j₁ := st + t) (j₂ := st + t + len) (by omega_using [ht, hs]) (by omega_using [ht, hs])
    (fun p hp => ?_) (fun p hp => ?_) (fun i hi r1 r2 => ⟨?_, ?_⟩)
  · have l := xor1_lt hp
    obtain ⟨cx, lx⟩ := lz_row h (j := st + t) (by omega_using [ht, hs]) hp
    obtain ⟨cy, ly⟩ := lz_row h (j := st + t + len) (by omega_using [ht, hs]) hp
    simp (disch := omega) only [g0, bndG, ↓ite_eq_right] at cx cy lx ly
    simp (disch := omega) only [hA p hp, g4, bndG, ↓ite_eq_left]
    rw [Nat.add_right_comm (st + t) len] at cy; exact ix_lz cx cy lx ly (by omega_using [hB])
  · have l := xor1_lt hp
    obtain ⟨cx, lx⟩ := lz_row h (j := st + t) (by omega_using [ht, hs]) hp
    obtain ⟨cy, ly⟩ := lz_row h (j := st + t + len) (by omega_using [ht, hs]) hp
    simp (disch := omega) only [g0, bndG, ↓ite_eq_right] at cx cy lx ly
    simp (disch := omega) only [hBv p hp, g4, bndG, ↓ite_eq_left, ↓ite_eq_right]
    rw [show st + t + len + (p ^^^ 1) - len = st + t + (p ^^^ 1) by omega_using []]
    obtain ⟨e1, e2⟩ := iy_lz (w := zeta k) cx cy lx ly hB
    exact ⟨e1, by omega_using [e2, hB1]⟩
  · rw [g4 i hi, g0 i hi]
    have c1 : (st ≤ i ∧ i < st + (t + 4)) ↔ (st ≤ i ∧ i < st + t) := by omega_using [r1]
    have c2 : (st + len ≤ i ∧ i < st + len + (t + 4)) ↔ (st + len ≤ i ∧ i < st + len + t) := by omega_using [r2]
    simp only [c1, c2]
  · unfold bndG; split <;> split <;> omega

/-- The coefficients of the layer with `len = 2` before block `c`. -/
theorem layer2_old (Q : Poly) {c i : Nat} (hc : c ≤ 64) (h1 : 4 * c ≤ i) (h2 : i < 256) :
    (nttLayerN Q 2 c)[i]! = Q[i]! := by
  rw [nttLayerN_get Q (by decide) (by omega_using [hc]) h2, ite_eq_right (by omega_using [h1])]

/-- The coefficients of blocks `c` and `c + 1` of the layer with `len = 2`. -/
theorem layer2_new (Q : Poly) {c d : Nat} (hc : c + 2 ≤ 64) (hd : d < 8) :
    (nttLayerN Q 2 (c + 2))[4 * c + d]! =
      if d % 4 < 2 then Q[4 * c + d]! + zeta (64 + c + d / 4) * Q[4 * c + (d + 2)]!
      else Q[4 * c + (d - 2)]! - zeta (64 + c + d / 4) * Q[4 * c + d]! := by
  rw [nttLayerN_get Q (by decide) (by omega_using [hc]) (by omega_using [hc, hd]), ite_eq_left (by omega_using [hd]),
    show (4 * c + d) % (2 * 2) = d % 4 by omega_using [], show 128 / 2 + (4 * c + d) / (2 * 2) = 64 + c + d / 4 by omega_using []]
  split
  · rfl
  · rw [show 4 * c + d - 2 = 4 * c + (d - 2) by omega_arith]

theorem layer2_new0 (Q : Poly) {c : Nat} (hc : c + 2 ≤ 64) :
    (nttLayerN Q 2 (c + 2))[4 * c]! = Q[4 * c]! + zeta (64 + c) * Q[4 * c + 2]! := by
  have := layer2_new Q hc (d := 0) (by decide)
  simpa only [Nat.add_zero, Nat.zero_mod, Nat.zero_div, Nat.zero_add, ite_true, show 0 < 2 by decide] using this

/-- Two blocks of the layer with `len = 2`, reduced. -/
theorem pair_lz {m : Mem} {F : Addr} {Q : Poly} {c : Nat} (hc : c + 2 ≤ 64)
    (h : PolyLz m F (nttLayerN Q 2 c) (bndP (13 * 3329) 3329 (4 * c))) {Z A B : BitVec 128}
    (hz1 : vword Z 1 = BitVec.ofNat 32 (zeta (64 + c)).val)
    (hz3 : vword Z 3 = BitVec.ofNat 32 (zeta (64 + c + 1)).val)
    (hA : ∀ p < 4, vword A p = if p < 2 then
        bxR (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) p)
          (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) (p + 2)) (vword Z 1)
      else byR (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) (p - 2))
          (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) p) (vword Z 1))
    (hB : ∀ p < 4, vword B p = if p < 2 then
        bxR (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) p)
          (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) (p + 2)) (vword Z 3)
      else byR (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) (p - 2))
          (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) p) (vword Z 3)) :
    PolyLz ((m.write (coeffAddr F (4 * c)) 16 (swapDwords A)).write (coeffAddr F (4 * c + 4)) 16
      (swapDwords B)) F (nttLayerN Q 2 (c + 2)) (bndP (13 * 3329) 3329 (4 * c + 8)) := by
  obtain ⟨a0, -⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 0) (by decide)
  obtain ⟨a1, -⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 1) (by decide)
  obtain ⟨a2, -⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 2) (by decide)
  obtain ⟨a3, -⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 3) (by decide)
  obtain ⟨b0, -⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 0) (by decide)
  obtain ⟨b1, -⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 1) (by decide)
  obtain ⟨b2, -⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 2) (by decide)
  obtain ⟨b3, -⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 3) (by decide)
  simp (disch := omega) only [layer2_old, Nat.reduceXor, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
    at a0 a1 a2 a3 b0 b1 b2 b3
  refine polyLz_rows h (j₁ := 4 * c) (j₂ := 4 * c + 4) (by omega_using [hc]) (by omega_using [hc])
    (fun p hp => ?_) (fun p hp => ?_) (fun i hi r1 r2 => ⟨?_, ?_⟩)
  · rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [hA, hz1, layer2_new, layer2_new0, bndP, ↓ite_eq_left, ↓ite_eq_right,
      Nat.reduceXor, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.add_zero]
    exacts [bxR_lz a0 a2, bxR_lz a1 a3, byR_lz a0 a2, byR_lz a1 a3]
  · rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [hB, hz3, layer2_new, bndP, ↓ite_eq_left, ↓ite_eq_right, Nat.reduceXor,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.add_zero, Nat.add_assoc]
    exacts [bxR_lz b0 b2, bxR_lz b1 b3, byR_lz b0 b2, byR_lz b1 b3]
  · rw [nttLayerN_get Q (by decide) (by omega_using [hc]) hi, nttLayerN_get Q (by decide) (by omega_using [hc]) hi]
    have c1 : i < 2 * 2 * (c + 2) ↔ i < 2 * 2 * c := by omega_using [r1, r2]
    simp only [c1]
  · unfold bndP; split <;> split <;> omega

end

/-! ## The inverse NTT's polynomials -/

section
open VG.Proof.MlKem VG.Spec.MlKem

theorem ilayer2_old (Q : Poly) {c i : Nat} (hc : c ≤ 64) (h1 : 4 * c ≤ i) (h2 : i < 256) :
    (nttInvLayerN Q 2 c)[i]! = Q[i]! := by
  rw [nttInvLayerN_get Q (by decide) (by omega_using [hc]) h2, ite_eq_right (by omega_using [h1])]

theorem ilayer2_new (Q : Poly) {c d : Nat} (hc : c + 2 ≤ 64) (hd : d < 8) :
    (nttInvLayerN Q 2 (c + 2))[4 * c + d]! =
      if d % 4 < 2 then Q[4 * c + d]! + Q[4 * c + (d + 2)]!
      else zeta (127 - c - d / 4) * (Q[4 * c + d]! - Q[4 * c + (d - 2)]!) := by
  rw [nttInvLayerN_get Q (by decide) (by omega_using [hc]) (by omega_using [hc, hd]), ite_eq_left (by omega_using [hd]),
    show (4 * c + d) % (2 * 2) = d % 4 by omega_using [], show 256 / 2 - 1 - (4 * c + d) / (2 * 2) = 127 - c - d / 4 by omega_using []]
  split
  · rfl
  · rw [show 4 * c + d - 2 = 4 * c + (d - 2) by omega_arith]

theorem ilayer2_new0 (Q : Poly) {c : Nat} (hc : c + 2 ≤ 64) :
    (nttInvLayerN Q 2 (c + 2))[4 * c]! = Q[4 * c]! + Q[4 * c + 2]! := by
  have := ilayer2_new Q hc (d := 0) (by decide)
  simpa only [Nat.add_zero, Nat.zero_mod, Nat.zero_div, Nat.zero_add, ite_true, show 0 < 2 by decide] using this

/-- The inverse NTT's first layer (`len = 2`) on blocks `c` and `c + 1`: `A`
is block `c + 1`'s row, `B` block `c`'s. -/
theorem ipair_lz {m : Mem} {F : Addr} {Q : Poly} {c : Nat} (hc : c + 2 ≤ 64)
    (h : PolyLz m F (nttInvLayerN Q 2 c) (bndP 3329 (2 * 3329) (4 * c))) {Z A B : BitVec 128}
    (hz1 : vword Z 1 = BitVec.ofNat 32 (zeta (127 - c - 1)).val)
    (hz3 : vword Z 3 = BitVec.ofNat 32 (zeta (127 - c)).val)
    (hA : ∀ p < 4, vword A p = if p < 2 then
        ix (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) p)
          (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) (p + 2))
      else iy (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) (p - 2))
          (vword (swapDwords (m.read (coeffAddr F (4 * c + 4)) 16)) p) (vword Z 1))
    (hB : ∀ p < 4, vword B p = if p < 2 then
        ix (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) p)
          (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) (p + 2))
      else iy (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) (p - 2))
          (vword (swapDwords (m.read (coeffAddr F (4 * c)) 16)) p) (vword Z 3)) :
    PolyLz ((m.write (coeffAddr F (4 * c + 4)) 16 (swapDwords A)).write (coeffAddr F (4 * c)) 16
      (swapDwords B)) F (nttInvLayerN Q 2 (c + 2)) (bndP 3329 (2 * 3329) (4 * c + 8)) := by
  obtain ⟨a0, la0⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 0) (by decide)
  obtain ⟨a1, la1⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 1) (by decide)
  obtain ⟨a2, la2⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 2) (by decide)
  obtain ⟨a3, la3⟩ := lz_row h (j := 4 * c + 4) (by omega_using [hc]) (p := 3) (by decide)
  obtain ⟨b0, lb0⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 0) (by decide)
  obtain ⟨b1, lb1⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 1) (by decide)
  obtain ⟨b2, lb2⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 2) (by decide)
  obtain ⟨b3, lb3⟩ := lz_row h (j := 4 * c) (by omega_using [hc]) (p := 3) (by decide)
  simp (disch := omega) only [ilayer2_old, bndP, ↓ite_eq_right, Nat.reduceXor, Nat.add_assoc,
    Nat.reduceAdd, Nat.add_zero] at a0 a1 a2 a3 b0 b1 b2 b3 la0 la1 la2 la3 lb0 lb1 lb2 lb3
  refine polyLz_rows h (j₁ := 4 * c + 4) (j₂ := 4 * c) (by omega_using [hc]) (by omega_using [hc])
    (fun p hp => ?_) (fun p hp => ?_) (fun i hi r1 r2 => ⟨?_, ?_⟩)
  · rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [hA, hz1, ilayer2_new, bndP, ↓ite_eq_left, ↓ite_eq_right, Nat.reduceXor,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.add_zero, Nat.add_assoc, Nat.sub_sub]
    exacts [ix_lz a0 a2 la0 la2 (by decide), ix_lz a1 a3 la1 la3 (by decide), iy_lz a0 a2 la0 la2 (by decide),
      iy_lz a1 a3 la1 la3 (by decide)]
  · rcases (by omega_using [hp] : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [hB, hz3, ilayer2_new, ilayer2_new0, bndP, ↓ite_eq_left, ↓ite_eq_right,
      Nat.reduceXor, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.add_zero, Nat.sub_zero]
    exacts [ix_lz b0 b2 lb0 lb2 (by decide), ix_lz b1 b3 lb1 lb3 (by decide), iy_lz b0 b2 lb0 lb2 (by decide),
      iy_lz b1 b3 lb1 lb3 (by decide)]
  · rw [nttInvLayerN_get Q (by decide) (by omega_using [hc]) hi, nttInvLayerN_get Q (by decide) (by omega_using [hc]) hi]
    have c1 : i < 2 * 2 * (c + 2) ↔ i < 2 * 2 * c := by omega_using [r1, r2]
    simp only [c1]
  · unfold bndP; split <;> split <;> omega

/-- A row of the scaling by `3303`, from coefficients below `128q`. -/
theorem scale_coeff {m m₂ : Mem} {F : Addr} {R : Poly} {g : Nat} (hg : g < 64)
    (h : ∀ j < 256, coeffAt m F j =
      if j < 4 * g then BitVec.ofNat 32 ((R.map (· * 3303))[j]!).val else coeffAt m₂ F j)
    (hR : PolyLz m₂ F R fun _ => 128 * 3329) {A : BitVec 128}
    (hA : ∀ p < 4, vword A p = BitVec.ofNat 32
      ((vword (swapDwords (m.read (coeffAddr F (4 * g)) 16)) p).toNat * 3303 % 3329)) :
    ∀ j < 256, coeffAt (m.write (coeffAddr F (4 * g)) 16 (swapDwords A)) F j =
      if j < 4 * (g + 1) then BitVec.ofNat 32 ((R.map (· * 3303))[j]!).val else coeffAt m₂ F j := by
  intro j hj
  rw [coeffAt_row _ _ _ _ hj (by omega_using [hg])]
  by_cases r : 4 * g ≤ j ∧ j < 4 * g + 4
  · have l := xor1_lt (e := j - 4 * g) (by omega_using [r])
    rw [ite_eq_left r, ite_eq_left (by omega_using [r]), hA _ l, vword_load _ _ l, coeffAddr_add, xor1_xor1,
      Nat.add_sub_cancel' r.1, ← coeffAt_eq, h j hj, ite_eq_right (by omega_using [r]),
      map_mul_get _ (by rw [n_eq]; exact hj), val_mul, ← Nat.mod_mul_mod, hR.cong j hj]
    rfl
  · rw [ite_eq_right r, h j hj]
    by_cases r' : j < 4 * g
    · rw [ite_eq_left r', ite_eq_left (by omega_using [r'])]
    · rw [ite_eq_right r', ite_eq_right (by omega_using [r, r'])]

end

end VG.Proof.MlKem.PPC64LE.VBfly
