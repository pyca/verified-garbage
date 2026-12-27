module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521Neon
public import VerifiedGarbage.Proof.Fe58.AArch64.Model
import VerifiedGarbage.Proof.Curve448.AArch64.Neon.Lanes
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# The AdvSIMD operations of the P-521 kernel, in the model of the 58-bit code

Untrusted: everything here is checked by Lean. What each vector operation of `Impl/Fe58/AArch64/P521Neon.lean` does to
the model's vector registers, lane by lane, as numbers; the frame of such code; and a carry pass (`cpass`), which both
the operands' reduction and the products' carries are.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64
open VG.Proof.Curve448.AArch64.Neon (toNat_vword toNat_vdword vdword_and vdword_words vword_lo umull_lane umlal_lane
  trn1_0 trn1_1 trn2_0 trn2_1 uzp1_0 uzp1_1 uzp1_2 uzp1_3 extv ext8_0 ext8_1 ext8_2 ext8_3)

variable {b : Area}

/-! ## Registers -/

theorem V_idx : ∀ a < 32, (V a).ctorIdx = a := by decide

theorem V_inj {a c : Nat} (ha : a < 32) (hc : c < 32) (h : V a = V c) : a = c := by
  rw [← V_idx a ha, ← V_idx c hc, h]

theorem V_ne {a c : Nat} (ha : a < 32) (hc : c < 32) (h : a ≠ c) : V a ≠ V c := fun e => h (V_inj ha hc e)

theorem V_all (r : VReg) : ∃ a < 32, r = V a :=
  ⟨r.ctorIdx, by cases r <;> decide, (VReg.ofNat_ctorIdx r).symm⟩

/-- Lane `e` (64 bits) of vector register `r`. -/
abbrev lv (m : M) (r e : Nat) : Nat := (vdword (m.v (V r)) e).toNat
/-- Word `j` (32 bits) of vector register `r`. -/
abbrev wv (m : M) (r j : Nat) : Nat := (vword (m.v (V r)) j).toNat

theorem v_setV (m : M) {d r : Nat} (hd : d < 32) (hr : r < 32) (x : BitVec 128) :
    (m.setV (V d) x).v (V r) = if r = d then x else m.v (V r) := by
  by_cases h : r = d
  · subst h; simp [M.setV]
  · simp only [M.setV, h, ite_false, V_ne hr hd h]

theorem v_setV_self (m : M) (d : Nat) (x : BitVec 128) : (m.setV (V d) x).v (V d) = x := by simp [M.setV]

theorem v_setV_ne (m : M) {d r : Nat} (hd : d < 32) (hr : r < 32) (h : r ≠ d) (x : BitVec 128) :
    (m.setV (V d) x).v (V r) = m.v (V r) := by
  rw [v_setV m hd hr, ite_eq_right_iff.mpr fun e => absurd e h]

/-! ## Frames -/

/-- What code leaves as it was: the general-purpose registers, the carry, the environment, the vector registers but
those `P` holds of, and the words but those `W` holds of. -/
structure Fv (P W : Nat → Prop) (m m' : M) : Prop where
  g : m'.g = m.g
  c : m'.c = m.c
  e : m'.e = m.e
  v : ∀ r < 32, ¬ P r → m'.v (V r) = m.v (V r)
  w : ∀ i, ¬ W i → m'.w i = m.w i

theorem Fv.refl (P W : Nat → Prop) (m : M) : Fv P W m m := ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Fv.trans {P W P' W' : Nat → Prop} {m m' m'' : M} (h : Fv P W m m') (k : Fv P' W' m' m'')
    (hP : ∀ r, P' r → P r) (hW : ∀ i, W' i → W i) : Fv P W m m'' :=
  ⟨k.g.trans h.g, k.c.trans h.c, k.e.trans h.e, fun r hr hp => (k.v r hr fun c => hp (hP r c)).trans (h.v r hr hp),
    fun i hi => (k.w i fun c => hi (hW i c)).trans (h.w i hi)⟩

theorem Fv.mono {P W P' W' : Nat → Prop} {m m' : M} (h : Fv P W m m') (hP : ∀ r, P r → P' r) (hW : ∀ i, W i → W' i) :
    Fv P' W' m m' :=
  ⟨h.g, h.c, h.e, fun r hr hp => h.v r hr fun c => hp (hP r c), fun i hi => h.w i fun c => hi (hW i c)⟩

theorem Fv.setV {P W : Nat → Prop} (m : M) {d : Nat} (hd : d < 32) (hP : P d) (x : BitVec 128) : Fv P W m (m.setV (V d) x) :=
  ⟨rfl, rfl, rfl, fun _ hr hp => v_setV_ne m hd hr (fun e => hp (e ▸ hP)) x, fun _ _ => rfl⟩

theorem Fv.put {P W : Nat → Prop} (m : M) {i : Nat} (hi : W i) (x : BitVec 64) : Fv P W m (m.put i x) :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ hj => ite_eq_right_iff.mpr fun e => absurd (e ▸ hi) hj⟩

/-! ## Lanes -/

theorem d2_lane (f : (w : Nat) → BitVec w → BitVec w → BitVec w) (x y : BitVec 128) {e : Nat} (he : e < 2) :
    vdword (VArr.d2.map2 f x y) e = f 64 (vdword x e) (vdword y e) := by
  rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl
  · exact vdword_ofVDwords_0 _ _
  · exact vdword_ofVDwords_1 _ _

theorem vdword_ofVDwords {a c : BitVec 64} {e : Nat} (he : e < 2) : vdword (ofVDwords a c) e = if e = 0 then a else c := by
  rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl
  · exact vdword_ofVDwords_0 _ _
  · exact vdword_ofVDwords_1 _ _

theorem ofVDwords_vdword (x : BitVec 128) : ofVDwords (vdword x 0) (vdword x 1) = x :=
  vec64_ext (vdword_ofVDwords_0 _ _) (vdword_ofVDwords_1 _ _)

/-! ## Execution of a vector operation -/

theorem ex_vop (op : VOp) (m : M) : ex b (.vop op) m = (op.eval m.st).map fun x => m.setV x.1 x.2 := rfl

/-- A lane-wise operation of 64 bits. -/
theorem ex_d2 {op : VOp} {m : M} {d : Nat} {F : Nat → Nat}
    {f : (w : Nat) → BitVec w → BitVec w → BitVec w} {x y : BitVec 128}
    (h : op.eval m.st = some (V d, VArr.d2.map2 f x y)) (hF : ∀ e < 2, (f 64 (vdword x e) (vdword y e)).toNat = F e) :
    ∃ z, ex b (.vop op) m = some (m.setV (V d) z) ∧ ∀ e < 2, (vdword z e).toNat = F e :=
  ⟨_, by rw [ex_vop, h]; rfl, fun e he => by rw [d2_lane _ _ _ he, hF e he]⟩

theorem ex_and (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.logic .and (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = lv m n e &&& lv m k e :=
  ⟨_, rfl, fun e _ => by simp only [vdword_and, BitVec.toNat_and, M.st]⟩

theorem ex_ushr (m : M) (d n : Nat) {sh : Nat} (hs : 1 ≤ sh ∧ sh ≤ 64) :
    ∃ z, ex b (vo (.shift .ushr .d2 (V d) (V n) sh)) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = lv m n e / 2 ^ sh :=
  ex_d2 (by simp only [reduceVOpEval, VShiftOp.ok, hs.1, hs.2, decide_true, Bool.and_self, ite_true]; rfl)
    fun e _ => by simp only [VShiftOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, M.st]

theorem ex_shl (m : M) (d n : Nat) {sh : Nat} (hs : sh < 64) :
    ∃ z, ex b (vo (.shift .shl .d2 (V d) (V n) sh)) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = lv m n e * 2 ^ sh % 2 ^ 64 :=
  ex_d2 (by simp only [reduceVOpEval, VShiftOp.ok, hs, decide_true, ite_true]; rfl)
    fun e _ => by simp only [VShiftOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, M.st]

theorem ex_usra (m : M) (d n : Nat) {sh : Nat} (hs : 1 ≤ sh ∧ sh ≤ 64) :
    ∃ z, ex b (vo (.shift .usra .d2 (V d) (V n) sh)) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = (lv m d e + lv m n e / 2 ^ sh) % 2 ^ 64 :=
  ex_d2 (by simp only [reduceVOpEval, VShiftOp.ok, hs.1, hs.2, decide_true, Bool.and_self, ite_true]; rfl)
    fun e _ => by simp only [VShiftOp.eval, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, M.st]

theorem ex_add (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.add .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = (lv m n e + lv m k e) % 2 ^ 64 :=
  ex_d2 rfl fun e _ => by simp only [BitVec.toNat_add, M.st]

theorem ex_sub (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.sub .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = (lv m n e + (2 ^ 64 - lv m k e)) % 2 ^ 64 :=
  ex_d2 rfl fun e _ => by simp only [BitVec.toNat_sub, M.st, Nat.add_comm]

theorem ex_shl4 (m : M) (d n : Nat) {sh : Nat} (hs : sh < 32) :
    ∃ z, ex b (vo (.shift .shl .s4 (V d) (V n) sh)) m = some (m.setV (V d) z) ∧
      ∀ j < 4, (vword z j).toNat = wv m n j * 2 ^ sh % 2 ^ 32 :=
  ⟨_, by simp only [vo, ex_vop, reduceVOpEval, VShiftOp.ok, VArr.esize, hs, decide_true, ite_true]; rfl, fun j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega_using [hj]) with rfl | rfl | rfl | rfl <;>
      simp only [VArr.map2, vword_ofVWords_0, vword_ofVWords_1, vword_ofVWords_2, vword_ofVWords_3, VShiftOp.eval, M.st,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]⟩

theorem zip1_0 (x y : BitVec 128) : vdword (VPermOp.eval .zip1 .d2 x y) 0 = vdword x 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_0]

theorem zip1_1 (x y : BitVec 128) : vdword (VPermOp.eval .zip1 .d2 x y) 1 = vdword y 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_1]

theorem zip2_0 (x y : BitVec 128) : vdword (VPermOp.eval .zip2 .d2 x y) 0 = vdword x 1 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_0]

theorem zip2_1 (x y : BitVec 128) : vdword (VPermOp.eval .zip2 .d2 x y) 1 = vdword y 1 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_1]

/-- A permutation. -/
theorem ex_perm (m : M) (op : VPermOp) (a : VArr) (d n k : Nat) :
    ex b (vo (.perm op a (V d) (V n) (V k))) m = some (m.setV (V d) (op.eval a (m.v (V n)) (m.v (V k)))) := rfl

theorem ex_ext (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.ext (V d) (V n) (V k) 8)) m = some (m.setV (V d) z) ∧
      vdword z 0 = vdword (m.v (V n)) 1 ∧ vdword z 1 = vdword (m.v (V k)) 0 := by
  refine ⟨((m.v (V k) ++ m.v (V n)) >>> (8 * 8)).extractLsb' 0 128, rfl, ?_⟩
  rw [← ofVDwords_vdword (m.v (V n)), ← ofVDwords_vdword (m.v (V k))]
  rw [show (8 * 8 : Nat) = 8 * 8 from rfl, ext8_pair, vdword_ofVDwords_0, vdword_ofVDwords_1, vdword_ofVDwords_0,
    vdword_ofVDwords_1]
  exact ⟨rfl, rfl⟩

theorem ex_trn1 (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.perm .trn1 .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      vdword z 0 = vdword (m.v (V n)) 0 ∧ vdword z 1 = vdword (m.v (V k)) 0 :=
  ⟨_, ex_perm m .trn1 .d2 d n k, trn1_0 _ _, trn1_1 _ _⟩

theorem ex_trn2 (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.perm .trn2 .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      vdword z 0 = vdword (m.v (V n)) 1 ∧ vdword z 1 = vdword (m.v (V k)) 1 :=
  ⟨_, ex_perm m .trn2 .d2 d n k, trn2_0 _ _, trn2_1 _ _⟩

theorem ex_zip1 (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.perm .zip1 .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      vdword z 0 = vdword (m.v (V n)) 0 ∧ vdword z 1 = vdword (m.v (V k)) 0 :=
  ⟨_, ex_perm m .zip1 .d2 d n k, zip1_0 _ _, zip1_1 _ _⟩

theorem ex_zip2 (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.perm .zip2 .d2 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      vdword z 0 = vdword (m.v (V n)) 1 ∧ vdword z 1 = vdword (m.v (V k)) 1 :=
  ⟨_, ex_perm m .zip2 .d2 d n k, zip2_0 _ _, zip2_1 _ _⟩

theorem ex_uzp1 (m : M) (d n k : Nat) :
    ∃ z, ex b (vo (.perm .uzp1 .s4 (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vword z e).toNat = lv m n e % 2 ^ 32 ∧ (vword z (2 + e)).toNat = lv m k e % 2 ^ 32 := by
  refine ⟨_, ex_perm m .uzp1 .s4 d n k, fun e he => ?_⟩
  rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl
  · rw [uzp1_0, uzp1_2, show (0 : Nat) = 2 * 0 from rfl, vword_lo, vword_lo]; exact ⟨rfl, rfl⟩
  · rw [uzp1_1, uzp1_3, show (2 : Nat) = 2 * 1 from rfl, vword_lo, vword_lo]; exact ⟨rfl, rfl⟩

/-- `umull` or `umlal`, of the low or high words. -/
theorem ex_umul (m : M) (acc hi : Bool) (d n k : Nat) :
    ∃ z, ex b (vo (if acc then .umlal hi (V d) (V n) (V k) else .umull hi (V d) (V n) (V k))) m = some (m.setV (V d) z) ∧
      ∀ e < 2, (vdword z e).toNat = ((if acc then lv m d e else 0) +
        wv m n ((if hi then 2 else 0) + e) * wv m k ((if hi then 2 else 0) + e)) % 2 ^ 64 := by
  cases acc
  · refine ⟨_, rfl, fun e he => ?_⟩
    rw [vdword_ofVDwords he]
    rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl <;>
      simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false, umull_lane, M.st, Bool.false_eq_true, Nat.zero_add] <;>
      exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (vword _ _).isLt (vword _ _).isLt) (by decide))).symm
  · refine ⟨_, rfl, fun e he => ?_⟩
    rw [vdword_ofVDwords he]
    rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl <;>
      simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false, umlal_lane, M.st]

theorem lv_setV (m : M) {d r : Nat} (hd : d < 32) (hr : r < 32) (x : BitVec 128) (e : Nat) :
    lv (m.setV (V d) x) r e = if r = d then (vdword x e).toNat else lv m r e := by
  simp only [lv, v_setV m hd hr]; split <;> rfl

theorem wv_setV (m : M) {d r : Nat} (hd : d < 32) (hr : r < 32) (x : BitVec 128) (j : Nat) :
    wv (m.setV (V d) x) r j = if r = d then (vword x j).toNat else wv m r j := by
  simp only [wv, v_setV m hd hr]; split <;> rfl

theorem lv_self (m : M) (d : Nat) (x : BitVec 128) (e : Nat) : lv (m.setV (V d) x) d e = (vdword x e).toNat := by
  simp only [lv, v_setV_self]

theorem lv_eq {m m' : M} {r : Nat} (h : m'.v (V r) = m.v (V r)) (e : Nat) : lv m' r e = lv m r e := by
  simp only [lv, h]

theorem lv_ne (m : M) {d r : Nat} (hd : d < 32) (hr : r < 32) (h : r ≠ d) (x : BitVec 128) (e : Nat) :
    lv (m.setV (V d) x) r e = lv m r e := lv_eq (v_setV_ne m hd hr h x) e

/-- A step that sets a vector register. -/
theorem T.ex {i : Instr} {is : List Instr} {m : M} {Q : M → Prop} {d : Nat} {P : BitVec 128 → Prop}
    (h : ∃ z, ex b i m = some (m.setV (V d) z) ∧ P z) (k : ∀ z, P z → T b (.block is) (m.setV (V d) z) Q) :
    T b (.block (i :: is)) m Q := by
  obtain ⟨z, hz, pz⟩ := h
  exact T.cons hz (k z pz)

/-- Code for each of `n` indices, one after the other, by an invariant. -/
theorem T.range {I : Nat → M → Prop} {code : Nat → List Instr} {m : M} (n : Nat) (h0 : I 0 m)
    (step : ∀ u < n, ∀ m', I u m' → T b (.block (code u)) m' (I (u + 1))) : T b (.block ((List.range n).flatMap code)) m (I n) := by
  induction n with
  | zero => exact T.nil h0
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact T.app (T.mono (ih fun u hu => step u (by omega)) fun m' hi => step n (by omega) m' hi)

/-- One instruction for each of `n` indices. -/
theorem T.rangeMap {I : Nat → M → Prop} {code : Nat → Instr} {m : M} (n : Nat) (h0 : I 0 m)
    (step : ∀ u < n, ∀ m', I u m' → T b (.block [code u]) m' (I (u + 1))) : T b (.block ((List.range n).map code)) m (I n) := by
  have e : (List.range n).map code = (List.range n).flatMap fun u => [code u] := by
    induction (List.range n) with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  rw [e]
  exact T.range n h0 step

/-! ## A carry pass -/

/-- Limb `k` after a carry pass over the `n` limbs `x` in radix `2 ^ s`. -/
def cz (x : Nat → Nat) (n s k : Nat) : Nat :=
  if k = 0 then (x 0 % 2 ^ s + x (n - 1) / 2 ^ s * 2 % 2 ^ 64) % 2 ^ 64 else (x k % 2 ^ s + x (k - 1) / 2 ^ s) % 2 ^ 64

theorem cz_congr {x x' : Nat → Nat} {n s k : Nat} (h : ∀ i < n, x i = x' i) (hk : k < n) : cz x n s k = cz x' n s k := by
  unfold cz
  split
  · rw [h 0 (by omega), h (n - 1) (by omega)]
  · rw [h k hk, h (k - 1) (by omega)]

/-- The registers of a carry pass. -/
structure CRegs (R : Nat → Nat) (n tmp mask : Nat) : Prop where
  two : 2 ≤ n
  lt : ∀ k < n, R k < 32
  inj : ∀ i < n, ∀ j < n, R i = R j → i = j
  t : tmp < 32
  mlt : mask < 32
  tR : ∀ k < n, R k ≠ tmp
  mR : ∀ k < n, R k ≠ mask
  tm : tmp ≠ mask

/-- What a carry pass writes. -/
abbrev cW (R : Nat → Nat) (n tmp : Nat) : Nat → Prop := fun r => r = tmp ∨ ∃ k < n, r = R k

/-- The state after `j` steps of a carry pass's middle. -/
structure CInv (R : Nat → Nat) (n s tmp mask : Nat) (m₀ : M) (j : Nat) (m : M) : Prop where
  l : ∀ k < n, ∀ e < 2, lv m (R k) e = if n - 1 - j < k then cz (fun k => lv m₀ (R k) e) n s k else lv m₀ (R k) e
  t : ∀ e < 2, lv m tmp e = lv m₀ (R (n - 1)) e / 2 ^ s * 2 % 2 ^ 64
  ms : ∀ e < 2, lv m mask e = 2 ^ s - 1
  f : Fv (cW R n tmp) (fun _ => False) m₀ m

theorem and_mask (x s : Nat) : x &&& (2 ^ s - 1) = x % 2 ^ s := Nat.and_two_pow_sub_one_eq_mod x s

theorem cpass_ok {R : Nat → Nat} {n s tmp mask : Nat} (hc : CRegs R n tmp mask) (hs : 1 ≤ s ∧ s < 64)
    {m : M} (hmask : ∀ e < 2, lv m mask e = 2 ^ s - 1) :
    T b (.block (cpass R n s tmp mask)) m fun m' =>
      (∀ k < n, ∀ e < 2, lv m' (R k) e = cz (fun k => lv m (R k) e) n s k) ∧ Fv (cW R n tmp) (fun _ => False) m m' := by
  have hn1 : n - 1 < n := by have := hc.two; omega
  have hRt := hc.tR
  -- the top limb's carry, doubled, into `tmp`
  obtain ⟨z1, h1, l1⟩ := ex_ushr (b := b) m tmp (R (n - 1)) (sh := s) ⟨hs.1, by omega⟩
  obtain ⟨z2, h2, l2⟩ := ex_shl (b := b) (m.setV (V tmp) z1) tmp tmp (sh := 1) (by decide)
  have i0 : CInv R n s tmp mask m 0 ((m.setV (V tmp) z1).setV (V tmp) z2) := {
    l := fun k hk e he => by
      rw [lv_setV _ hc.t (hc.lt k hk), lv_setV _ hc.t (hc.lt k hk), ite_eq_right_iff.mpr fun h => absurd h (hRt k hk),
        ite_eq_right_iff.mpr fun h => absurd h (hRt k hk), ite_eq_right_iff.mpr fun h => absurd h (by omega)]
    t := fun e he => by
      rw [lv_setV _ hc.t hc.t, ite_eq_left_iff.mpr fun h => absurd rfl h, l2 e he, lv_setV _ hc.t hc.t,
        ite_eq_left_iff.mpr fun h => absurd rfl h, l1 e he, Nat.pow_one]
    ms := fun e he => by
      rw [lv_setV _ hc.t hc.mlt, lv_setV _ hc.t hc.mlt, ite_eq_right_iff.mpr fun h => absurd h.symm hc.tm,
        ite_eq_right_iff.mpr fun h => absurd h.symm hc.tm, hmask e he]
    f := ((Fv.setV m hc.t (Or.inl rfl) z1).trans (Fv.setV _ hc.t (Or.inl rfl) z2) (fun _ h => h) fun _ h => h) }
  -- one step of the middle
  have step : ∀ j, j + 1 < n → ∀ m', CInv R n s tmp mask m j m' →
      T b (.block [vo (.logic .and (V (R (n - 1 - j))) (V (R (n - 1 - j))) (V mask)),
        vo (.shift .usra .d2 (V (R (n - 1 - j))) (V (R (n - 2 - j))) s)]) m' (CInv R n s tmp mask m (j + 1)) := by
    intro j hj m' hi
    have hk : n - 1 - j < n := by omega
    have hk' : n - 2 - j < n := by omega
    have hrk := hc.lt _ hk
    have hrk' := hc.lt _ hk'
    obtain ⟨z3, h3, l3⟩ := ex_and (b := b) m' (R (n - 1 - j)) (R (n - 1 - j)) mask
    obtain ⟨z4, h4, l4⟩ := ex_usra (b := b) (m'.setV (V (R (n - 1 - j))) z3) (R (n - 1 - j)) (R (n - 2 - j)) (sh := s) ⟨hs.1, by omega⟩
    refine T.cons h3 (T.cons h4 (T.nil ?_))
    have ne : R (n - 2 - j) ≠ R (n - 1 - j) := fun e => absurd (hc.inj _ hk' _ hk e) (by omega)
    exact {
      l := fun k hk2 e he => by
        rw [lv_setV _ hrk (hc.lt k hk2), lv_setV _ hrk (hc.lt k hk2)]
        by_cases hkk : k = n - 1 - j
        · subst hkk
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h, l4 e he, lv_setV _ hrk hrk, ite_eq_left_iff.mpr fun h => absurd rfl h,
            l3 e he, lv_setV _ hrk hrk', ite_eq_right_iff.mpr fun h => absurd h ne, hi.l _ hk e he, hi.l _ hk' e he,
            hi.ms e he, ite_eq_right_iff.mpr fun h => absurd h (by omega), ite_eq_right_iff.mpr fun h => absurd h (by omega),
            ite_eq_left_iff.mpr fun h => absurd (by omega) h, and_mask, cz, ite_eq_right_iff.mpr fun h => absurd h (by omega),
            show n - 1 - j - 1 = n - 2 - j by omega]
        · have hne : R k ≠ R (n - 1 - j) := fun e => hkk (hc.inj _ hk2 _ hk e)
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, ite_eq_right_iff.mpr fun h => absurd h hne, hi.l k hk2 e he]
          by_cases hlt : n - 1 - j < k
          · rw [ite_eq_left_iff.mpr fun h => absurd hlt h, ite_eq_left_iff.mpr fun h => absurd (by omega) h]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hlt, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
      t := fun e he => by
        rw [lv_setV _ hrk hc.t, lv_setV _ hrk hc.t, ite_eq_right_iff.mpr fun h => absurd h.symm (hRt _ hk),
          ite_eq_right_iff.mpr fun h => absurd h.symm (hRt _ hk), hi.t e he]
      ms := fun e he => by
        rw [lv_setV _ hrk hc.mlt, lv_setV _ hrk hc.mlt, ite_eq_right_iff.mpr fun h => absurd h.symm (hc.mR _ hk),
          ite_eq_right_iff.mpr fun h => absurd h.symm (hc.mR _ hk), hi.ms e he]
      f := (hi.f.trans (Fv.setV _ hrk (Or.inr ⟨_, hk, rfl⟩) z3) (fun _ h => h) fun _ h => h).trans
        (Fv.setV _ hrk (Or.inr ⟨_, hk, rfl⟩) z4) (fun _ h => h) fun _ h => h }
  have mid : ∀ j, j + 1 ≤ n → T b (.block ((List.range j).flatMap fun k =>
      [vo (.logic .and (V (R (n - 1 - k))) (V (R (n - 1 - k))) (V mask)),
        vo (.shift .usra .d2 (V (R (n - 1 - k))) (V (R (n - 2 - k))) s)])) ((m.setV (V tmp) z1).setV (V tmp) z2)
      (CInv R n s tmp mask m j) := by
    intro j
    induction j with
    | zero => exact fun _ => T.nil i0
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact T.app (T.mono (ih (by omega)) fun m' hi => step j (by omega) m' hi)
  refine T.app (T.app (T.cons h1 (T.cons h2 (T.nil (T.mono (mid (n - 1) (by omega)) fun m' hi => ?_)))))
  have h0 : 0 < n := by omega
  have hr0 := hc.lt 0 h0
  obtain ⟨z5, h5, l5⟩ := ex_and (b := b) m' (R 0) (R 0) mask
  obtain ⟨z6, h6, l6⟩ := ex_add (b := b) (m'.setV (V (R 0)) z5) (R 0) (R 0) tmp
  refine T.cons h5 (T.cons h6 (T.nil ⟨fun k hk e he => ?_, ?_⟩))
  · rw [lv_setV _ hr0 (hc.lt k hk), lv_setV _ hr0 (hc.lt k hk)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h, l6 e he, lv_setV _ hr0 hr0, ite_eq_left_iff.mpr fun h => absurd rfl h,
        l5 e he, lv_setV _ hr0 hc.t, ite_eq_right_iff.mpr fun h => absurd h.symm (hc.tR 0 h0), hi.l 0 h0 e he, hi.ms e he,
        hi.t e he, ite_eq_right_iff.mpr fun h => absurd h (by omega), and_mask, cz, ite_eq_left_iff.mpr fun h => absurd rfl h]
    · have hne : R k ≠ R 0 := fun e => hk0 (hc.inj _ hk _ h0 e)
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, ite_eq_right_iff.mpr fun h => absurd h hne, hi.l k hk e he,
        ite_eq_left_iff.mpr fun h => absurd (by omega) h]
  · exact (hi.f.trans (Fv.setV _ hr0 (Or.inr ⟨0, h0, rfl⟩) z5) (fun _ h => h) fun _ h => h).trans
      (Fv.setV _ hr0 (Or.inr ⟨0, h0, rfl⟩) z6) (fun _ h => h) fun _ h => h


/-! ## Loads and stores at `x0` -/

theorem ix0 {m : M} (h0 : m.g .x0 = b.base) {o w : Nat} (ho : o = 8 * w) (hw : w < b.n) : m.ix b .x0 o = some w := by
  have := ix_atN (b := b) (m := m) (n := .x0) (u := 0) (by rw [h0, Nat.mul_zero]; exact (BitVec.add_zero _).symm) w ho
    (by omega)
  rwa [Nat.zero_add] at this

theorem ex_ldq {m : M} (h0 : m.g .x0 = b.base) (t : Nat) {o w : Nat} (ho : o = 8 * w) (hw : w % 2 = 0) (hn : w + 1 < b.n) :
    ex b (ldq t o) m = some (m.setV (V t) (ofVDwords (m.w w) (m.w (w + 1)))) := by
  simp only [ldq, ex, ix0 h0 ho (by omega), ix0 h0 (show o + 8 = 8 * (w + 1) by omega) hn,
    show o % 16 = 0 by omega, ite_true]

theorem ex_stq {m : M} (h0 : m.g .x0 = b.base) (t : Nat) {o w : Nat} (ho : o = 8 * w) (hw : w % 2 = 0) (hn : w + 1 < b.n) :
    ex b (stq t o) m = some ((m.put w (vdword (m.v (V t)) 0)).put (w + 1) (vdword (m.v (V t)) 1)) := by
  simp only [stq, ex, ix0 h0 ho (by omega), ix0 h0 (show o + 8 = 8 * (w + 1) by omega) hn,
    show o % 16 = 0 by omega, ite_true]

theorem put_w (m : M) (i : Nat) (x : BitVec 64) (j : Nat) : (m.put i x).w j = if j = i then x else m.w j := rfl
theorem put_v (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).v = m.v := rfl
theorem put_g (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).g = m.g := rfl
theorem setV_w (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).w = m.w := rfl
theorem setV_g (m : M) (d : VReg) (x : BitVec 128) : (m.setV d x).g = m.g := rfl

/-- The vector at words `w` and `w + 1`. -/
abbrev vat (m : M) (w : Nat) : BitVec 128 := ofVDwords (m.w w) (m.w (w + 1))

theorem vat_stq (m : M) (t w : Nat) : vat ((m.put w (vdword (m.v (V t)) 0)).put (w + 1) (vdword (m.v (V t)) 1)) w = m.v (V t) := by
  simp only [vat, put_w, ite_true, show w ≠ w + 1 by omega, ite_false]
  exact ofVDwords_vdword _

end VG.Proof.Fe58.AArch64.Neon
