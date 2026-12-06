module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Reduce
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.MlKem.PPC64LE.Ntt
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Reduce
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Ntt
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
public import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-!
# ML-KEM on PPC64LE: `vg_mlkem_multiply_add_ntts`

`h ← h + f ∘ g`. The table of the `γᵢ` stored and the constant vectors made
(`setup_ok`); then four pairs of coefficients per iteration. Each part of
the loop body is symbolically executed once for any state: the rows of `f`,
`g` and `h` loaded and split into even and odd coefficients (`mLoad_ok`,
`mAcc_ok`), the odd and even results (`mOdd_ok`, `mEven_ok`) and the rows
merged and stored (`mStore_ok`). Their
words are the results of the pairs by `even_word` and `odd_word`: Barrett's
reduction by `m = ⌊2³² / q⌋` of any word leaves less than `2q` (`bar_toNat`,
from `shoup_bounds` with a zeta of one), and `min(x, x - q)` finishes it
(`minq`). Which lane holds which pair is `fe_lane`, `fo_lane`, `gam_lane`
and `merge_lanes`. The invariant says which coefficients of `h` are written,
and that `h` is the only memory written since the setup (`Inv`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Mul

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Proof.MlKem.PPC64LE.VBfly (Q32 shoup_bounds hi_word minq exec_vadd exec_vsub exec_vminu exec_vmuluwm
  exec_vmulE exec_vmulO exec_perm vword_qVec row_lane coeffAt_row toNat_val32)

/-! ## Words -/

abbrev M32 : BitVec 32 := 1290167

/-- Barrett's reduction of a word: `c - ⌊c · m / 2³²⌋ · q`. -/
def bar (c : BitVec 32) : BitVec 32 := c - (BitVec.ofNat 64 (c.toNat * M32.toNat)).extractLsb' 32 32 * Q32

/-- `min(r, r - q)`. -/
def fix (r : BitVec 32) : BitVec 32 := if r.toNat < (r - Q32).toNat then r else r - Q32

theorem bar_toNat (c : BitVec 32) : (bar c).toNat < 2 * 3329 ∧ (bar c).toNat % 3329 = c.toNat % 3329 := by
  have hc := c.isLt
  have hM : M32.toNat = 1290167 := rfl
  obtain ⟨b1, b2⟩ := shoup_bounds (a := c.toNat) (z := 1) (q := 3329) (D := 2 ^ 32) (by decide) (by decide) hc
  rw [show 1 * 2 ^ 32 / 3329 = M32.toNat by rw [hM]] at b1 b2
  have hp : c.toNat * M32.toNat < 2 ^ 64 := by rw [hM]; omega
  generalize hT : c.toNat * M32.toNat / 2 ^ 32 = T at b1 b2
  have ht : ((BitVec.ofNat 64 (c.toNat * M32.toNat)).extractLsb' 32 32).toNat = T := by
    rw [hi_word hp, BitVec.toNat_ofNat, ← hT]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  have htq : ((BitVec.ofNat 64 (c.toNat * M32.toNat)).extractLsb' 32 32 * Q32).toNat = T * 3329 := by
    rw [BitVec.toNat_mul, ht, show Q32.toNat = 3329 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hr : (bar c).toNat = c.toNat - T * 3329 := by
    rw [bar, BitVec.toNat_sub, htq]; omega
  rw [hr]
  exact ⟨by omega, by rw [Nat.mul_comm T]; exact Nat.sub_mul_mod (by omega)⟩

theorem fix_bar (c : BitVec 32) : fix (bar c) = BitVec.ofNat 32 (c.toNat % 3329) := by
  obtain ⟨h1, h2⟩ := bar_toNat c
  rw [fix, minq h1, h2]

/-- An even result: `(f₁g₁ mod q)·γ + f₀g₀ + h₀`, reduced. -/
theorem even_word {fe ge fo go γ h : BitVec 32} (hfe : fe.toNat < 3329) (hge : ge.toNat < 3329)
    (hfo : fo.toNat < 3329) (hgo : go.toNat < 3329) (hγ : γ.toNat < 3329) (hh : h.toNat < 3329) :
    fix (bar (bar (fo * go) * γ + fe * ge + h)) =
      BitVec.ofNat 32 ((fo.toNat * go.toNat * γ.toNat + fe.toNat * ge.toNat + h.toNat) % 3329) := by
  have p1 : fo.toNat * go.toNat < 3329 * 3329 := Nat.mul_lt_mul_of_lt_of_lt hfo hgo
  have p2 : fe.toNat * ge.toNat < 3329 * 3329 := Nat.mul_lt_mul_of_lt_of_lt hfe hge
  have e1 : (fo * go).toNat = fo.toNat * go.toNat := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (fe * ge).toNat = fe.toNat * ge.toNat := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨b1, b2⟩ := bar_toNat (fo * go)
  have p3 : (bar (fo * go)).toNat * γ.toNat < 2 * 3329 * 3329 := Nat.mul_lt_mul_of_lt_of_lt b1 hγ
  have e3 : (bar (fo * go) * γ).toNat = (bar (fo * go)).toNat * γ.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have e4 : (bar (fo * go) * γ + fe * ge).toNat = (bar (fo * go)).toNat * γ.toNat + fe.toNat * ge.toNat := by
    rw [BitVec.toNat_add, e3, e2]; exact Nat.mod_eq_of_lt (by omega)
  have e5 : (bar (fo * go) * γ + fe * ge + h).toNat =
      (bar (fo * go)).toNat * γ.toNat + fe.toNat * ge.toNat + h.toNat := by
    rw [BitVec.toNat_add, e4]; exact Nat.mod_eq_of_lt (by omega)
  have eγ : (bar (fo * go)).toNat * γ.toNat % 3329 = fo.toNat * go.toNat * γ.toNat % 3329 := by
    rw [Nat.mul_mod, b2, e1, ← Nat.mul_mod]
  rw [fix_bar, e5, Nat.add_assoc, Nat.add_assoc, Nat.add_mod ((bar (fo * go)).toNat * γ.toNat), eγ, ← Nat.add_mod]

/-- An odd result: `f₀g₁ + f₁g₀ + h₁`, reduced. -/
theorem odd_word {fe ge fo go h : BitVec 32} (hfe : fe.toNat < 3329) (hge : ge.toNat < 3329)
    (hfo : fo.toNat < 3329) (hgo : go.toNat < 3329) (hh : h.toNat < 3329) :
    fix (bar (fe * go + fo * ge + h)) =
      BitVec.ofNat 32 ((fe.toNat * go.toNat + fo.toNat * ge.toNat + h.toNat) % 3329) := by
  have p1 : fe.toNat * go.toNat < 3329 * 3329 := Nat.mul_lt_mul_of_lt_of_lt hfe hgo
  have p2 : fo.toNat * ge.toNat < 3329 * 3329 := Nat.mul_lt_mul_of_lt_of_lt hfo hge
  have e : (fe * go + fo * ge).toNat = fe.toNat * go.toNat + fo.toNat * ge.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_eq_of_lt (a := fe.toNat * go.toNat) (by omega),
      Nat.mod_eq_of_lt (a := fo.toNat * ge.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e' : (fe * go + fo * ge + h).toNat = fe.toNat * go.toNat + fo.toNat * ge.toNat + h.toNat := by
    rw [BitVec.toNat_add, e]; exact Nat.mod_eq_of_lt (by omega)
  rw [fix_bar, e']

theorem even_val (a b c d γ h : Zq) :
    (h + (a * b + c * d * γ)).val = (c.val * d.val * γ.val + a.val * b.val + h.val) % 3329 := by
  rw [val_add', val_add', val_mul, val_mul, val_mul, Nat.mod_mul_mod]
  generalize a.val * b.val = X
  generalize c.val * d.val * γ.val = Y
  generalize h.val = Z
  simp only [q]
  omega

theorem odd_val (a b c d h : Zq) : (h + (a * b + c * d)).val = (a.val * b.val + c.val * d.val + h.val) % 3329 := by
  rw [val_add', val_add', val_mul, val_mul]
  generalize a.val * b.val = X
  generalize c.val * d.val = Y
  generalize h.val = Z
  simp only [q]
  omega

/-! ## Lanes -/

theorem coef_congr (f : Poly) {a b : Nat} (h : a = b) :
    BitVec.ofNat 32 (f[a]!).val = BitVec.ofNat 32 (f[b]!).val := by rw [h]

theorem vword_mVec {i : Nat} (hi : i < 4) : vword mVec i = M32 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

/-- The coefficients `j … j + 7` of `f` at `F`. -/
abbrev Rows (m : Mem) (F : Addr) (f : Poly) (j : Nat) : Prop :=
  ∀ k, j ≤ k → k < j + 8 → coeffAt m F k = BitVec.ofNat 32 (f[k]!).val

theorem Rows.of_polyIs {m : Mem} {F : Addr} {f : Poly} (h : PolyIs m F f) {j : Nat} (hj : j + 8 ≤ 256) :
    Rows m F f j := fun _ _ hk => polyIs_coeffAt h (by rw [n_eq]; omega)

/-- Lane `p` of the row at `j + o`, for `o` 0 or 4. -/
theorem rows_lane {m : Mem} {F : Addr} {f : Poly} {j : Nat} (h : Rows m F f j) {o : Nat} (ho : o ≤ 4) {p : Nat}
    (hp : p < 4) :
    vword (swapDwords (m.read (coeffAddr F (j + o)) 16)) p = BitVec.ofNat 32 (f[j + o + (p ^^^ 1)]!).val := by
  have := xor1_lt hp
  rw [vword_load _ _ hp, VBfly.coeffAddr_add, ← coeffAt_eq]
  exact h _ (by omega) (by omega)

theorem rows_lane0 {m : Mem} {F : Addr} {f : Poly} {j : Nat} (h : Rows m F f j) {p : Nat} (hp : p < 4) :
    vword (swapDwords (m.read (coeffAddr F j) 16)) p = BitVec.ofNat 32 (f[j + (p ^^^ 1)]!).val := by
  have e := rows_lane h (o := 0) (by decide) hp
  rwa [Nat.add_zero] at e

/-- Lane `l` of `f`'s even coefficients from the rows at `j` and `j + 4`: pair `j/2 + (l XOR 1)`. -/
theorem fe_lane {m : Mem} {F : Addr} {f : Poly} {j : Nat} (h : Rows m F f j) {l : Nat} (hl : l < 4) :
    vword (permV (swapDwords (m.read (coeffAddr F j) 16)) (swapDwords (m.read (coeffAddr F (j + 4)) 16)) ctlE) l =
      BitVec.ofNat 32 (f[j + 2 * (l ^^^ 1)]!).val := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 3) (by decide) (by decide) (by decide), ite_eq_left (by decide),
      rows_lane0 h (by decide)]
    exact coef_congr f (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 1) (by decide) (by decide) (by decide), ite_eq_left (by decide),
      rows_lane0 h (by decide)]
    exact coef_congr f (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 7) (by decide) (by decide) (by decide), ite_eq_right (by decide),
      rows_lane h (o := 4) (by decide) (by decide)]
    exact coef_congr f (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 5) (by decide) (by decide) (by decide), ite_eq_right (by decide),
      rows_lane h (o := 4) (by decide) (by decide)]
    exact coef_congr f (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)

/-- Lane `l` of `f`'s odd coefficients. -/
theorem fo_lane {m : Mem} {F : Addr} {f : Poly} {j : Nat} (h : Rows m F f j) {l : Nat} (hl : l < 4) :
    vword (permV (swapDwords (m.read (coeffAddr F j) 16)) (swapDwords (m.read (coeffAddr F (j + 4)) 16)) ctlO) l =
      BitVec.ofNat 32 (f[j + 2 * (l ^^^ 1) + 1]!).val := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide), ite_eq_left (by decide),
      rows_lane0 h (by decide)]
    exact coef_congr f (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide), ite_eq_left (by decide),
      rows_lane0 h (by decide)]
    exact coef_congr f (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 6) (by decide) (by decide) (by decide), ite_eq_right (by decide),
      rows_lane h (o := 4) (by decide) (by decide)]
    exact coef_congr f (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 4) (by decide) (by decide) (by decide), ite_eq_right (by decide),
      rows_lane h (o := 4) (by decide) (by decide)]
    exact coef_congr f (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)

/-- The even and odd results merged into the rows at `j` and `j + 4`. -/
theorem merge_lanes {E O : BitVec 128} {o : Nat → BitVec 32} {j : Nat}
    (hE : ∀ l < 4, vword E l = o (j + 2 * (l ^^^ 1))) (hO : ∀ l < 4, vword O l = o (j + 2 * (l ^^^ 1) + 1)) :
    (∀ w < 4, vword (permV E O ctlI0) w = o (j + (w ^^^ 1))) ∧
      (∀ w < 4, vword (permV E O ctlI1) w = o (j + 4 + (w ^^^ 1))) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
  · rw [vword_permV _ _ _ (k := 5) (by decide) (by decide) (by decide), ite_eq_right (by decide), hO _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 1) (by decide) (by decide) (by decide), ite_eq_left (by decide), hE _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 4) (by decide) (by decide) (by decide), ite_eq_right (by decide), hO _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 0) (by decide) (by decide) (by decide), ite_eq_left (by decide), hE _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 7) (by decide) (by decide) (by decide), ite_eq_right (by decide), hO _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 3) (by decide) (by decide) (by decide), ite_eq_left (by decide), hE _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 6) (by decide) (by decide) (by decide), ite_eq_right (by decide), hO _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceSub, Nat.reduceXor] <;> omega)
  · rw [vword_permV _ _ _ (k := 2) (by decide) (by decide) (by decide), ite_eq_left (by decide), hE _ (by decide)]
    exact congrArg o (by simp only [Nat.reduceXor] <;> omega)

/-! ## The loop body -/

/-- The row `lxvd2x` loads from `[a + b]`. -/
abbrev ld (s : State) (a b : Reg) : BitVec 128 := swapDwords (s.mem.read (s.gpr a + s.gpr b) 16)

theorem mLoad_ok {s : State} (c3 : s.vpr .v3 = ctlE) (c4 : s.vpr .v4 = ctlO)
    (a0 : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r7) 16) (a1 : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r8) 16)
    (b0 : InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r7) 16) (b1 : InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r8) 16)
    (c : InRegions (s.rd ++ s.wr) (s.gpr .r6 + s.gpr .r9) 16) :
    WP isa (.block mLoad) s fun s' =>
      s'.vpr .v12 = permV (ld s .r4 .r7) (ld s .r4 .r8) ctlE ∧ s'.vpr .v13 = permV (ld s .r4 .r7) (ld s .r4 .r8) ctlO ∧
      s'.vpr .v7 = permV (ld s .r5 .r7) (ld s .r5 .r8) ctlE ∧ s'.vpr .v8 = permV (ld s .r5 .r7) (ld s .r5 .r8) ctlO ∧
      s'.vpr .v11 = ld s .r6 .r9 ∧ VOnly [.v7, .v8, .v9, .v10, .v11, .v12, .v13] s s' := by
  apply WP.of_runBlock
  simp only [mLoad]
  rw [runBlock_cons, exec_lxvd2x .v7 .r4 .r7 s (by decide) a0, runStep_some,
    runBlock_cons, exec_lxvd2x .v8 .r4 .r8 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using a1),
    runStep_some, runBlock_cons,
    exec_lxvd2x .v9 .r5 .r7 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using b0), runStep_some,
    runBlock_cons, exec_lxvd2x .v10 .r5 .r8 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using b1),
    runStep_some, runBlock_cons,
    exec_lxvd2x .v11 .r6 .r9 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using c), runStep_some,
    runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm,
    runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  rotate_left 5
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n7, n8, n9, n10, n11, n12, n13⟩ := hr
    simp only [vpr_writeV, n7, n8, n9, n10, n11, n12, n13, ite_false]
  all_goals simp only [vpr_writeV, gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, c3, c4,
    reduceCtorEq, ite_true, ite_false]

/-- The constant vectors of the loop. -/
structure MConsts (s : State) : Prop where
  v0 : s.vpr .v0 = qVec
  v1 : s.vpr .v1 = ctlHi
  v2 : s.vpr .v2 = mVec
  v3 : s.vpr .v3 = ctlE
  v4 : s.vpr .v4 = ctlO
  v5 : s.vpr .v5 = ctlI0
  v6 : s.vpr .v6 = ctlI1

theorem mAcc_ok {s : State} (c3 : s.vpr .v3 = ctlE) (c4 : s.vpr .v4 = ctlO)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r7) 16) (h1 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r8) 16) :
    WP isa (.block mAcc) s fun s' =>
      s'.vpr .v14 = permV (ld s .r3 .r7) (ld s .r3 .r8) ctlE ∧ s'.vpr .v15 = permV (ld s .r3 .r7) (ld s .r3 .r8) ctlO ∧
      VOnly [.v9, .v10, .v14, .v15] s s' := by
  apply WP.of_runBlock
  simp only [mAcc]
  rw [runBlock_cons, exec_lxvd2x .v9 .r3 .r7 s (by decide) h0, runStep_some,
    runBlock_cons, exec_lxvd2x .v10 .r3 .r8 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using h1),
    runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  rotate_left 2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n9, n10, n14, n15⟩ := hr
    simp only [vpr_writeV, n9, n10, n14, n15, ite_false]
  all_goals simp only [vpr_writeV, gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, c3, c4,
    reduceCtorEq, ite_true, ite_false]

theorem mOdd_ok {s : State} (c0 : s.vpr .v0 = qVec) (c1 : s.vpr .v1 = ctlHi) (c2 : s.vpr .v2 = mVec) :
    WP isa (.block mOdd) s fun s' =>
      (∀ l < 4, vword (s'.vpr .v9) l = fix (bar (vword (s.vpr .v12) l * vword (s.vpr .v8) l +
        vword (s.vpr .v13) l * vword (s.vpr .v7) l + vword (s.vpr .v15) l))) ∧
      VOnly [.v9, .v10, .v15] s s' := by
  apply WP.of_runBlock
  simp only [mOdd, vbarrett, vfix, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec_vmulE, exec_vmulO, exec_perm, exec_vmuluwm, exec_vsub, exec_vminu, exec_vadd, vpr_writeV,
    Option.some.injEq, exists_eq_left', reduceCtorEq, ite_true, ite_false, c0, c1, c2]
  refine ⟨fun l hl => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  · simp only [vword_ofVWords _ hl, VBfly.vword_hi _ _ hl, vword_qVec hl, vword_mVec hl]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n9, n10, n15⟩ := hr
    simp only [vpr_writeV, n9, n10, n15, ite_false]

theorem mEven_ok {s : State} (c0 : s.vpr .v0 = qVec) (c1 : s.vpr .v1 = ctlHi) (c2 : s.vpr .v2 = mVec) :
    WP isa (.block mEven) s fun s' =>
      (∀ l < 4, vword (s'.vpr .v10) l = fix (bar (bar (vword (s.vpr .v13) l * vword (s.vpr .v8) l) *
        vword (s.vpr .v11) l + vword (s.vpr .v12) l * vword (s.vpr .v7) l + vword (s.vpr .v14) l))) ∧
      VOnly [.v10, .v13, .v14, .v15] s s' := by
  apply WP.of_runBlock
  simp only [mEven, vbarrett, vfix, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec_vmulE, exec_vmulO, exec_perm, exec_vmuluwm, exec_vsub, exec_vminu, exec_vadd, vpr_writeV,
    Option.some.injEq, exists_eq_left', reduceCtorEq, ite_true, ite_false, c0, c1, c2]
  refine ⟨fun l hl => ?_, ⟨fun r hr => ?_, by simp only [gpr_writeV], by simp only [mem_writeV],
    by simp only [rd_writeV], by simp only [wr_writeV], by simp only [sp_writeV], by simp only [lr_writeV]⟩⟩
  · simp only [vword_ofVWords _ hl, VBfly.vword_hi _ _ hl, vword_qVec hl, vword_mVec hl]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n10, n13, n14, n15⟩ := hr
    simp only [vpr_writeV, n10, n13, n14, n15, ite_false]

theorem mStore_ok {s : State} (o0 : InRegions s.wr (s.gpr .r3 + s.gpr .r7) 16)
    (o1 : InRegions s.wr (s.gpr .r3 + s.gpr .r8) 16) :
    WP isa (.block mStore) s fun s' =>
      s'.mem = (s.mem.write (s.gpr .r3 + s.gpr .r7) 16 (swapDwords (permV (s.vpr .v10) (s.vpr .v9) (s.vpr .v5)))).write
        (s.gpr .r3 + s.gpr .r8) 16 (swapDwords (permV (s.vpr .v10) (s.vpr .v9) (s.vpr .v6))) ∧
      s'.gpr .r7 = s.gpr .r7 + 32 ∧ s'.gpr .r8 = s.gpr .r8 + 32 ∧ s'.gpr .r9 = s.gpr .r9 + 16 ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ (∀ r, r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → s'.gpr r = s.gpr r) ∧
      (∀ v, v ≠ .v11 → v ≠ .v12 → s'.vpr v = s.vpr v) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.lr = s.lr := by
  apply WP.of_runBlock
  simp only [mStore]
  rw [runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_perm, runStep_some, runBlock_cons,
    exec_stxvd2x .v11 .r3 .r7 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using o0), runStep_some,
    runBlock_cons, exec_stxvd2x .v12 .r3 .r8 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using o1),
    runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
    exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, fun r h7 h8 h9 h10 => ?_, fun v h11 h12 => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.write, mem_writeV, gpr_writeV, vpr_writeV, reduceCtorEq, ite_true, ite_false]
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h7, h8, h9, h10, ite_false]
  · simp only [State.write, vpr_writeV, h11, h12, ite_false]
  · simp only [State.write, rd_writeV]
  · simp only [State.write, wr_writeV]
  · simp only [State.write, sp_writeV]
  · simp only [State.write, lr_writeV]

/-! ## The loop -/

section
variable (s₀ : State)

abbrev H : Addr := s₀.gpr .r3
abbrev F : Addr := s₀.gpr .r4
abbrev G : Addr := s₀.gpr .r5
abbrev S : Addr := s₀.gpr .r6
abbrev fp : Poly := polyAt s₀.mem (F s₀)
abbrev gp : Poly := polyAt s₀.mem (G s₀)
abbrev ap : Poly := polyAt s₀.mem (H s₀)

/-- Coefficient `j` of the output. -/
def out (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((Spec.MlKem.add (ap s₀) (multiplyNTTs (fp s₀) (gp s₀)))[j]!).val

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (F s₀), polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (H s₀), polyRegion (S s₀)]
  hf : (polyRegion (H s₀)).Disjoint (polyRegion (F s₀))
  hg : (polyRegion (H s₀)).Disjoint (polyRegion (G s₀))
  hs : (polyRegion (H s₀)).Disjoint (polyRegion (S s₀))
  fs : (polyRegion (F s₀)).Disjoint (polyRegion (S s₀))
  gs : (polyRegion (G s₀)).Disjoint (polyRegion (S s₀))
  fitH : (H s₀).toNat + 1024 ≤ 2 ^ 64
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64
  fitS : (S s₀).toNat + 1024 ≤ 2 ^ 64
  redF : Reduced s₀.mem (F s₀)
  redG : Reduced s₀.mem (G s₀)
  redH : Reduced s₀.mem (H s₀)

/-- What the setup leaves in memory `m₁`. -/
structure Setup (s₀ : State) (m₁ : Mem) : Prop where
  tab : ∀ j < 128, m₁.readW (S s₀ + BitVec.ofNat 64 (4 * j)) 32 = BitVec.ofNat 32 (gammaTable.getD j 0)
  f : ∀ j < 256, coeffAt m₁ (F s₀) j = coeffAt s₀.mem (F s₀) j
  g : ∀ j < 256, coeffAt m₁ (G s₀) j = coeffAt s₀.mem (G s₀) j
  h : ∀ j < 256, coeffAt m₁ (H s₀) j = coeffAt s₀.mem (H s₀) j

/-- After `i` iterations, from the memory `m₁` the setup left. -/
structure Inv (s₀ : State) (m₁ : Mem) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = H s₀
  r4 : s.gpr .r4 = F s₀
  r5 : s.gpr .r5 = G s₀
  r6 : s.gpr .r6 = S s₀
  r7 : s.gpr .r7 = BitVec.ofNat 64 (32 * i)
  r8 : s.gpr .r8 = BitVec.ofNat 64 (32 * i + 16)
  r9 : s.gpr .r9 = BitVec.ofNat 64 (16 * i)
  r10 : s.gpr .r10 = BitVec.ofNat 64 (32 - i)
  c : MConsts s
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  lr : s.lr = s₀.lr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [polyRegion (H s₀)] m₁ s.mem
  coeff : ∀ j < 256, coeffAt s.mem (H s₀) j = if j < 8 * i then out s₀ j else coeffAt m₁ (H s₀) j

theorem out_even (s₀ : State) {i : Nat} (hi : i < 128) :
    out s₀ (2 * i) = BitVec.ofNat 32 ((ap s₀)[2 * i]! + ((fp s₀)[2 * i]! * (gp s₀)[2 * i]! +
      (fp s₀)[2 * i + 1]! * (gp s₀)[2 * i + 1]! * gamma i)).val := by
  rw [out, add_get _ _ (by rw [n_eq]; omega), multiplyNTTs_even _ _ hi]

theorem out_odd (s₀ : State) {i : Nat} (hi : i < 128) :
    out s₀ (2 * i + 1) = BitVec.ofNat 32 ((ap s₀)[2 * i + 1]! + ((fp s₀)[2 * i]! * (gp s₀)[2 * i + 1]! +
      (fp s₀)[2 * i + 1]! * (gp s₀)[2 * i]!)).val := by
  rw [out, add_get _ _ (by rw [n_eq]; omega), multiplyNTTs_odd _ _ hi]

theorem val_lt32 (a : Zq) : (BitVec.ofNat 32 a.val).toNat < 3329 := by
  rw [toNat_val32]; exact val_lt a

/-- The even result of pair `k`. -/
theorem even_lane (s₀ : State) {k : Nat} (hk : k < 128) :
    fix (bar (bar (BitVec.ofNat 32 ((fp s₀)[2 * k + 1]!).val * BitVec.ofNat 32 ((gp s₀)[2 * k + 1]!).val) *
      BitVec.ofNat 32 (gamma k).val + BitVec.ofNat 32 ((fp s₀)[2 * k]!).val * BitVec.ofNat 32 ((gp s₀)[2 * k]!).val +
      BitVec.ofNat 32 ((ap s₀)[2 * k]!).val)) = out s₀ (2 * k) := by
  rw [even_word (val_lt32 _) (val_lt32 _) (val_lt32 _) (val_lt32 _) (val_lt32 _) (val_lt32 _), toNat_val32,
    toNat_val32, toNat_val32, toNat_val32, toNat_val32, toNat_val32, ← even_val, out_even s₀ hk]

/-- The odd result of pair `k`. -/
theorem odd_lane (s₀ : State) {k : Nat} (hk : k < 128) :
    fix (bar (BitVec.ofNat 32 ((fp s₀)[2 * k]!).val * BitVec.ofNat 32 ((gp s₀)[2 * k + 1]!).val +
      BitVec.ofNat 32 ((fp s₀)[2 * k + 1]!).val * BitVec.ofNat 32 ((gp s₀)[2 * k]!).val +
      BitVec.ofNat 32 ((ap s₀)[2 * k + 1]!).val)) = out s₀ (2 * k + 1) := by
  rw [odd_word (val_lt32 _) (val_lt32 _) (val_lt32 _) (val_lt32 _) (val_lt32 _), toNat_val32, toNat_val32,
    toNat_val32, toNat_val32, toNat_val32, ← odd_val, out_odd s₀ hk]

theorem step {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {i : Nat} (hi : i < 32) {s : State}
    (h : Inv s₀ m₁ i s) :
    WP isa (.block mulBody) s fun s' => Inv s₀ m₁ (i + 1) s' ∧ (s'.gpr .r10 != 0) = decide (i + 1 ≠ 32) := by
  have fH := hp.fitH
  have fF := hp.fitF
  have fG := hp.fitG
  have fS := hp.fitS
  have eA : ∀ (p : Addr) (r : Reg), s.gpr r = p → s.gpr r + s.gpr .r7 = coeffAddr p (8 * i) := fun p r e => by
    rw [e, h.r7, coeffAddr, show 4 * (8 * i) = 32 * i by omega]
  have eB : ∀ (p : Addr) (r : Reg), s.gpr r = p → s.gpr r + s.gpr .r8 = coeffAddr p (8 * i + 4) := fun p r e => by
    rw [e, h.r8, coeffAddr, show 4 * (8 * i + 4) = 32 * i + 16 by omega]
  have eΓ : s.gpr .r6 + s.gpr .r9 = S s₀ + BitVec.ofNat 64 (16 * i) := by rw [h.r6, h.r9]
  have cr : ∀ (p : Addr), p.toNat + 1024 ≤ 2 ^ 64 → ∀ {o : Nat}, o + 16 ≤ 1024 →
      (polyRegion p).Contains (p + BitVec.ofNat 64 o) 16 := fun _ _ _ ho => Offset.contains_base _ ho (by omega)
  have iR : ∀ {R : Region} {a : Addr} {n : Nat}, R ∈ s₀.rd ++ s₀.wr → R.Contains a n →
      InRegions (s.rd ++ s.wr) a n := fun hR hc => by rw [h.rd, h.wr]; exact ⟨_, hR, hc⟩
  have iW : ∀ {R : Region} {a : Addr} {n : Nat}, R ∈ s₀.wr → R.Contains a n → InRegions s.wr a n :=
    fun hR hc => by rw [h.wr]; exact ⟨_, hR, hc⟩
  -- The rows read.
  have pF : Rows s.mem (F s₀) (fp s₀) (8 * i) := fun j _ hj => by
    have hj' : j < n := by rw [n_eq]; omega
    rw [coeffAt_congr (bytes_frame h.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hf.symm) (by decide)) hj', hm.f j (by omega)]
    exact ofNat_val_eq (polyAt_val hp.redF hj').symm
  have pG : Rows s.mem (G s₀) (gp s₀) (8 * i) := fun j _ hj => by
    have hj' : j < n := by rw [n_eq]; omega
    rw [coeffAt_congr (bytes_frame h.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hg.symm) (by decide)) hj', hm.g j (by omega)]
    exact ofNat_val_eq (polyAt_val hp.redG hj').symm
  have pH : Rows s.mem (H s₀) (ap s₀) (8 * i) := fun j hl hj => by
    have hj' : j < n := by rw [n_eq]; omega
    rw [h.coeff j (by omega), ite_eq_right (by omega), hm.h j (by omega)]
    exact ofNat_val_eq (polyAt_val hp.redH hj').symm
  have vΓ : ∀ l < 4, vword (ld s .r6 .r9) l = BitVec.ofNat 32 (gamma (4 * i + (l ^^^ 1))).val := fun l hl => by
    have hk := xor1_lt hl
    rw [ld, eΓ, vword_load _ _ hl, ptr_add, show 16 * i + 4 * (l ^^^ 1) = 4 * (4 * i + (l ^^^ 1)) by omega,
      h.frame.readW (Offset.contains_base (n := 4) (k := 1024) _ (by omega) (by omega)) (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact hp.hs.symm) (by decide),
      hm.tab _ (by omega), gammaTable_eq, gammas_getD (by omega)]
  have eF7 : ld s .r4 .r7 = swapDwords (s.mem.read (coeffAddr (F s₀) (8 * i)) 16) := by rw [ld, eA _ _ h.r4]
  have eF8 : ld s .r4 .r8 = swapDwords (s.mem.read (coeffAddr (F s₀) (8 * i + 4)) 16) := by rw [ld, eB _ _ h.r4]
  have eG7 : ld s .r5 .r7 = swapDwords (s.mem.read (coeffAddr (G s₀) (8 * i)) 16) := by rw [ld, eA _ _ h.r5]
  have eG8 : ld s .r5 .r8 = swapDwords (s.mem.read (coeffAddr (G s₀) (8 * i + 4)) 16) := by rw [ld, eB _ _ h.r5]
  rw [mulBody, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (mLoad_ok h.c.v3 h.c.v4 (by rw [eA _ _ h.r4]; exact iR (by simp [hp.rd]) (cr _ fF (by omega)))
    (by rw [eB _ _ h.r4]; exact iR (by simp [hp.rd]) (cr _ fF (by omega)))
    (by rw [eA _ _ h.r5]; exact iR (by simp [hp.rd]) (cr _ fG (by omega)))
    (by rw [eB _ _ h.r5]; exact iR (by simp [hp.rd]) (cr _ fG (by omega)))
    (by rw [eΓ]; exact iR (by simp [hp.wr]) (cr _ fS (by omega))))
    fun s₁ ⟨l12, l13, l7, l8, l11, vo₁⟩ => ?_
  have k₁ : ∀ v : VReg, v ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6] → s₁.vpr v = s.vpr v := fun v hv =>
    vo₁.v v (by revert v; decide)
  have eh7 : ld s₁ .r3 .r7 = swapDwords (s.mem.read (coeffAddr (H s₀) (8 * i)) 16) := by
    rw [ld, vo₁.mem, vo₁.gpr, eA _ _ h.r3]
  have eh8 : ld s₁ .r3 .r8 = swapDwords (s.mem.read (coeffAddr (H s₀) (8 * i + 4)) 16) := by
    rw [ld, vo₁.mem, vo₁.gpr, eB _ _ h.r3]
  refine WP.mono (mAcc_ok ((k₁ .v3 (by simp)).trans h.c.v3) ((k₁ .v4 (by simp)).trans h.c.v4)
    (by rw [vo₁.gpr, vo₁.rd, vo₁.wr, eA _ _ h.r3]; exact iR (by simp [hp.wr]) (cr _ fH (by omega)))
    (by rw [vo₁.gpr, vo₁.rd, vo₁.wr, eB _ _ h.r3]; exact iR (by simp [hp.wr]) (cr _ fH (by omega))))
    fun sA ⟨a14, a15, voA⟩ => ?_
  have kA : ∀ v : VReg, v ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6] → sA.vpr v = s.vpr v := fun v hv => by
    rw [voA.v v (by revert v; decide), k₁ v hv]
  refine WP.mono (mOdd_ok ((kA .v0 (by simp)).trans h.c.v0) ((kA .v1 (by simp)).trans h.c.v1)
    ((kA .v2 (by simp)).trans h.c.v2)) fun s₂ ⟨o9, vo₂⟩ => ?_
  have k₂ : ∀ v : VReg, v ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6] → s₂.vpr v = s.vpr v := fun v hv => by
    rw [vo₂.v v (by revert v; decide), kA v hv]
  refine WP.mono (mEven_ok ((k₂ .v0 (by simp)).trans h.c.v0) ((k₂ .v1 (by simp)).trans h.c.v1)
    ((k₂ .v2 (by simp)).trans h.c.v2)) fun s₃ ⟨e10, vo₃⟩ => ?_
  have g₃ : s₃.gpr = s.gpr := by rw [vo₃.gpr, vo₂.gpr, voA.gpr, vo₁.gpr]
  have m₃ : s₃.mem = s.mem := by rw [vo₃.mem, vo₂.mem, voA.mem, vo₁.mem]
  have w₃ : s₃.wr = s.wr := by rw [vo₃.wr, vo₂.wr, voA.wr, vo₁.wr]
  have kc : ∀ v : VReg, v ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6] → s₃.vpr v = s.vpr v := fun v hv => by
    rw [vo₃.v v (by revert v; decide), k₂ v hv]
  -- The words of the results.
  have hE : ∀ l < 4, vword (s₃.vpr .v10) l = out s₀ (8 * i + 2 * (l ^^^ 1)) := fun l hl => by
    have hk := xor1_lt hl
    rw [e10 l hl, vo₂.v .v13 (by decide), vo₂.v .v8 (by decide), vo₂.v .v11 (by decide), vo₂.v .v12 (by decide),
      vo₂.v .v7 (by decide), vo₂.v .v14 (by decide), voA.v .v13 (by decide), voA.v .v8 (by decide),
      voA.v .v11 (by decide), voA.v .v12 (by decide), voA.v .v7 (by decide), a14, l13, l8, l11, l12, l7, vΓ l hl,
      eF7, eF8, eG7, eG8, eh7, eh8, fo_lane pF hl, fo_lane pG hl, fe_lane pF hl, fe_lane pG hl, fe_lane pH hl,
      show 8 * i + 2 * (l ^^^ 1) = 2 * (4 * i + (l ^^^ 1)) by omega]
    exact even_lane s₀ (by omega)
  have hO : ∀ l < 4, vword (s₃.vpr .v9) l = out s₀ (8 * i + 2 * (l ^^^ 1) + 1) := fun l hl => by
    have hk := xor1_lt hl
    rw [vo₃.v .v9 (by decide), o9 l hl, voA.v .v12 (by decide), voA.v .v8 (by decide), voA.v .v13 (by decide),
      voA.v .v7 (by decide), a15, l12, l8, l13, l7, eF7, eF8, eG7, eG8, eh7, eh8, fe_lane pF hl, fo_lane pG hl,
      fo_lane pF hl, fe_lane pG hl, fo_lane pH hl, show 8 * i + 2 * (l ^^^ 1) = 2 * (4 * i + (l ^^^ 1)) by omega]
    exact odd_lane s₀ (by omega)
  obtain ⟨hH0, hH1⟩ := merge_lanes hE hO
  have cH0 : (polyRegion (H s₀)).Contains (coeffAddr (H s₀) (8 * i)) 16 := cr _ fH (by omega)
  have cH1 : (polyRegion (H s₀)).Contains (coeffAddr (H s₀) (8 * i + 4)) 16 := cr _ fH (by omega)
  have a0 : s₃.gpr .r3 + s₃.gpr .r7 = coeffAddr (H s₀) (8 * i) := by rw [g₃]; exact eA _ _ h.r3
  have a1 : s₃.gpr .r3 + s₃.gpr .r8 = coeffAddr (H s₀) (8 * i + 4) := by rw [g₃]; exact eB _ _ h.r3
  refine WP.mono (mStore_ok (by rw [a0, w₃]; exact iW (by simp [hp.wr]) cH0)
    (by rw [a1, w₃]; exact iW (by simp [hp.wr]) cH1))
    fun s' ⟨m, r7, r8, r9, r10, g, v, rd, wr, sp, lr⟩ => ?_
  have gk : ∀ r, r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → s'.gpr r = s.gpr r := fun r a b c d => by
    rw [g r a b c d, g₃]
  have vk : ∀ u : VReg, u ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6] → s'.vpr u = s.vpr u := fun u hu => by
    rw [v u (by revert u; decide) (by revert u; decide), kc u hu]
  refine ⟨⟨by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.r3],
    by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.r4],
    by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.r5],
    by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.r6], ?_, ?_, ?_, ?_,
    ⟨by rw [vk .v0 (by simp), h.c.v0], by rw [vk .v1 (by simp), h.c.v1], by rw [vk .v2 (by simp), h.c.v2],
      by rw [vk .v3 (by simp), h.c.v3], by rw [vk .v4 (by simp), h.c.v4], by rw [vk .v5 (by simp), h.c.v5],
      by rw [vk .v6 (by simp), h.c.v6]⟩,
    fun r hr => by rw [gk r (by revert r hr; decide) (by revert r hr; decide) (by revert r hr; decide)
      (by revert r hr; decide), h.pres r hr],
    by rw [lr, vo₃.lr, vo₂.lr, voA.lr, vo₁.lr, h.lr], by rw [rd, vo₃.rd, vo₂.rd, voA.rd, vo₁.rd, h.rd],
    by rw [wr, w₃, h.wr], by rw [sp, vo₃.sp, vo₂.sp, voA.sp, vo₁.sp, h.sp], ?_, fun j hj => ?_⟩, ?_⟩
  · rw [r7, g₃, h.r7, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [r8, g₃, h.r8, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [r9, g₃, h.r9, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [r10, g₃, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · rw [m, a0, a1, m₃]
    exact (h.frame.write (List.mem_singleton_self _) _ cH0).write (List.mem_singleton_self _) _ cH1
  · rw [m, a0, a1, m₃, coeffAt_row _ _ _ _ hj (by omega), coeffAt_row _ _ _ _ hj (by omega), h.coeff j hj,
      (kc .v5 (by simp)).trans h.c.v5, (kc .v6 (by simp)).trans h.c.v6]
    by_cases r1 : 8 * i + 4 ≤ j ∧ j < 8 * i + 4 + 4
    · have l := xor1_lt (e := j - (8 * i + 4)) (by omega)
      rw [ite_eq_left r1, hH1 _ l, xor1_xor1, ite_eq_left (by omega)]
      exact congrArg (out s₀) (by omega)
    rw [ite_eq_right r1]
    by_cases r0 : 8 * i ≤ j ∧ j < 8 * i + 4
    · have l := xor1_lt (e := j - 8 * i) (by omega)
      rw [ite_eq_left r0, hH0 _ l, xor1_xor1, ite_eq_left (by omega), Nat.add_sub_cancel' r0.1]
    rw [ite_eq_right r0]
    by_cases hj' : j < 8 * i
    · rw [ite_eq_left hj', ite_eq_left (by omega)]
    · rw [ite_eq_right hj', ite_eq_right (by omega)]
  · rw [r10, g₃, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-! ## Setup -/

theorem mconsts_ok {s : State} :
    WP isa (.block mconsts) s fun s' => MConsts s' ∧ (∀ r, r ≠ .r11 → r ≠ .r12 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.lr = s.lr := by
  rw [mconsts]
  iterate 7 rw [WP.block_append_iff]
  refine WP.cons (Ntt.exec_splat0 s) (wp_nil ?_)
  have z₀ : (s.writeV .v14 0).vpr .v14 = 0 := by rw [vpr_writeV]; rfl
  refine WP.mono (Ntt.vconst_ok .v0 qVec (z := .v14) (by decide) (by decide) (by decide) z₀) fun s₁ ⟨e₁, c₁⟩ => ?_
  have z₁ := (c₁.v .v14 (by decide)).trans z₀
  refine WP.mono (Ntt.vconst_ok .v1 ctlHi (z := .v14) (by decide) (by decide) (by decide) z₁) fun s₂ ⟨e₂, c₂⟩ => ?_
  have z₂ := (c₂.v .v14 (by decide)).trans z₁
  refine WP.mono (Ntt.vconst_ok .v2 mVec (z := .v14) (by decide) (by decide) (by decide) z₂) fun s₃ ⟨e₃, c₃⟩ => ?_
  have z₃ := (c₃.v .v14 (by decide)).trans z₂
  refine WP.mono (Ntt.vconst_ok .v3 ctlE (z := .v14) (by decide) (by decide) (by decide) z₃) fun s₄ ⟨e₄, c₄⟩ => ?_
  have z₄ := (c₄.v .v14 (by decide)).trans z₃
  refine WP.mono (Ntt.vconst_ok .v4 ctlO (z := .v14) (by decide) (by decide) (by decide) z₄) fun s₅ ⟨e₅, c₅⟩ => ?_
  have z₅ := (c₅.v .v14 (by decide)).trans z₄
  refine WP.mono (Ntt.vconst_ok .v5 ctlI0 (z := .v14) (by decide) (by decide) (by decide) z₅) fun s₆ ⟨e₆, c₆⟩ => ?_
  have z₆ := (c₆.v .v14 (by decide)).trans z₅
  refine WP.mono (Ntt.vconst_ok .v6 ctlI1 (z := .v14) (by decide) (by decide) (by decide) z₆) fun s₇ ⟨e₇, c₇⟩ => ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, e₇⟩, fun r h11 h12 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c₇.v _ (by decide), c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), c₃.v _ (by decide),
      c₂.v _ (by decide), e₁]
  · rw [c₇.v _ (by decide), c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), c₃.v _ (by decide), e₂]
  · rw [c₇.v _ (by decide), c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), e₃]
  · rw [c₇.v _ (by decide), c₆.v _ (by decide), c₅.v _ (by decide), e₄]
  · rw [c₇.v _ (by decide), c₆.v _ (by decide), e₅]
  · rw [c₇.v _ (by decide), e₆]
  · rw [c₇.g r h11 h12, c₆.g r h11 h12, c₅.g r h11 h12, c₄.g r h11 h12, c₃.g r h11 h12, c₂.g r h11 h12,
      c₁.g r h11 h12]; rfl
  · rw [c₇.mem, c₆.mem, c₅.mem, c₄.mem, c₃.mem, c₂.mem, c₁.mem]; rfl
  · rw [c₇.rd, c₆.rd, c₅.rd, c₄.rd, c₃.rd, c₂.rd, c₁.rd]; rfl
  · rw [c₇.wr, c₆.wr, c₅.wr, c₄.wr, c₃.wr, c₂.wr, c₁.wr]; rfl
  · rw [c₇.sp, c₆.sp, c₅.sp, c₄.sp, c₃.sp, c₂.sp, c₁.sp]; rfl
  · rw [c₇.lr, c₆.lr, c₅.lr, c₄.lr, c₃.lr, c₂.lr, c₁.lr]; rfl

/-- The table stored. -/
theorem table_setup {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table gammaTable .r6)) s₀ fun s =>
      Setup s₀ s.mem ∧ (∀ r, r ≠ .r12 → s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
        s.sp = s₀.sp ∧ s.lr = s₀.lr := by
  have fS := hp.fitS
  refine WP.mono (table_ok gammaTable (by decide) (b := .r6) (by decide) (by decide) rfl
    fun k hk => by rw [hp.wr]; exact ⟨polyRegion (S s₀), by simp, Offset.contains_base (k := 1024) _ (by omega) (by omega)⟩) fun s₂ h₂ => ?_
  have fr : Frame [polyRegion (S s₀)] s₀.mem s₂.mem := h₂.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton] at hr; subst hr; exact Ntt.sub_low _ (by omega)⟩
  refine ⟨⟨fun j hj => h₂.tab j hj, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, h₂.gpr, h₂.rd, h₂.wr, h₂.sp,
    h₂.lr⟩
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.fs) (by decide)) (by rw [n_eq]; exact hj)
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.gs) (by decide)) (by rw [n_eq]; exact hj)
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hs) (by decide)) (by rw [n_eq]; exact hj)

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table gammaTable .r6 ++ mconsts ++ ([.li .r7 0, .li .r8 16, .li .r9 0, .li .r10 32] : List Instr)))
      s₀ fun s => Setup s₀ s.mem ∧ Inv s₀ s.mem 0 s := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (table_setup hp) fun s₁ ⟨hm, e₁, rd₁, wr₁, sp₁, lr₁⟩ => ?_
  refine WP.mono mconsts_ok fun s₂ ⟨c, e₂, m₂, rd₂, wr₂, sp₂, lr₂⟩ => ?_
  refine WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide))
    (WP.cons (exec_li (by decide)) (wp_nil ?_))))
  have ge : ∀ r, r ≠ .r11 → r ≠ .r12 → s₂.gpr r = s₀.gpr r := fun r a b => by
    rw [e₂ r a b, e₁ r b]
  have n : ∀ r ∈ preserved, r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r12 := by decide
  show Setup s₀ s₂.mem ∧ Inv s₀ s₂.mem 0 _
  rw [m₂]
  refine ⟨hm, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨c.v0, c.v1, c.v2, c.v3, c.v4, c.v5, c.v6⟩, fun r hr => ?_,
    by simp [State.write, lr₂, lr₁], by simp [State.write, rd₂, rd₁], by simp [State.write, wr₂, wr₁],
    by simp [State.write, sp₂, sp₁], by show Frame _ _ s₂.mem; rw [m₂]; exact Frame.refl _ _, fun j _ => ?_⟩⟩
  iterate 4 (· simp [State.write]; exact ge _ (by decide) (by decide))
  iterate 4 (· simp [State.write])
  · obtain ⟨n7, n8, n9, n10, n11, n12⟩ := n r hr
    simp [State.write, n7, n8, n9, n10, ge r n11 n12]
  · simp [State.write, m₂]

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa multiplyAddNTTs s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr ∧
      PolyIs s.mem (H s₀) (Spec.MlKem.add (ap s₀) (Spec.MlKem.multiplyNTTs (fp s₀) (gp s₀))) := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₁ ⟨hm, h₁⟩ => ?_)
  refine WP.mono (wp_loop_nz (Inv s₀ s₁.mem) (N := 32) (by decide) (fun i hi s h => step hp hm hi h)
    (fun _ h => h) h₁) fun s h => ⟨h.pres, h.sp, h.lr, polyIs_of_coeffAt fun j hj => ?_⟩
  rw [n_eq] at hj
  rw [h.coeff j hj, ite_eq_left (by omega)]; rfl

end VG.Proof.MlKem.PPC64LE.Mul
