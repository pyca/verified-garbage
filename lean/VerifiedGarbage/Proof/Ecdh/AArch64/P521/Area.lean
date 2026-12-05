module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Area
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! # P-521's 58-bit limbs in the second half of the working space (AArch64)

What ECDH and ECDSA verification share: the numbers copied to it and from it,
and the table's sums. -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- A slot's number. -/
theorem look_sl (base : Addr) (s : State) {n : Nat} (hn : n < 56) : wnum ((look (base + 4096#64) s).sl n) = wordsVal s.mem base (at_ n) 9 := by
  have h (i : Nat) (hi : i < 9) : (look (base + 4096#64) s).sl n i = (word s.mem base (at_ n + 8 * i)).toNat :=
    congrArg BitVec.toNat ((look_w base s (by omega)).trans (by rw [at_]; congr 1; omega))
  rw [wnum_congr h]
  simp only [wnum, sumN, wordsVal, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

/-! ## Values -/

theorem r576 {C : Curve} (H : Crv C) : Fin.ofNat C.p (2 ^ (64 * 9)) = R55 C := by
  have h : 2 ^ (64 * 9) = 2 ^ 55 + 2 ^ 55 * C.p := by have := H.p; omega
  rw [h, fa, fp, add_0]

theorem toM_wv {C : Curve} (H : Crv C) {v : Nat} {x : Fe C} (h : Fin.ofNat C.p v = x * R55 C) : toM C.p (2 ^ (64 * 9)) v = x := by
  have := mul_rinv (unitMod_pow_two (m := C.p) (by have := H.p; omega) (64 * 9))
  rw [r576 H] at this
  rw [toM, h]
  generalize rinv C.p (2 ^ (64 * 9)) = r at *
  grind

theorem wv_toM {C : Curve} (H : Crv C) (v : Nat) : Fin.ofNat C.p v = toM C.p (2 ^ (64 * 9)) v * R55 C := by
  have := mul_rinv (unitMod_pow_two (m := C.p) (by have := H.p; omega) (64 * 9))
  rw [r576 H] at this
  rw [toM]
  generalize rinv C.p (2 ^ (64 * 9)) = r at *
  grind

/-- The result's `x`, for a valid scalar. -/
theorem odd_rep {C : Curve} (H : Crv C) (hK : KilledByN C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {X Y Z : Fe C} {k : Nat} (h1 : 1 ≤ k) (hk : k < C.n)
    (h : InvJ C X Y Z (mul (OddWin.oddK C.n k) P)) : ∃ y, Rep C X y (Z * Z) (mul k P) := by
  have h0 : mul k P ≠ .infinity := fun e => absurd (Nat.le_of_dvd h1 (H.ord P hP hP0 k e)) (by omega)
  rw [OddWin.mul_oddK H.law hP (hK P hP) h1 (Nat.le_of_lt hk)] at h
  split at h
  · exact rep_x H.law h h0
  · refine (rep_x H.law h fun e => h0 ?_).elim fun _ h => rep_neg h
    revert e
    cases mul k P with
    | infinity => exact fun _ => rfl
    | affine => exact fun e => nomatch e

/-! ## The multiplication -/

/-- A number copied to slot `n`. -/
theorem cp_ok {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 56) (hi : i < 45) (ht : i ≠ TMP) (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 9 (at_ n) (c.sl i))) s fun t => wnum ((look (base + 4096#64) t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < 512, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := by
  have h := (sl9 (Nat.le_of_eq h9) hi ht).2
  refine WP.mono (Weierstrass.AArch64.copy_ok 9 hs (o := at_ n) (a := c.sl i) (by simp only [at_, size]; omega) (by simp only [size]; omega) (by simp only [at_]; omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp o.unch fun w hw => ⟨_, hW, ?_⟩, fun j hj h => look_keep o.unch hj fun w hw => ?_⟩
  · rw [look_sl _ _ hn, v, sv, h9]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

theorem sl_w {m m' : M} {n o : Nat} (h : Sm m' n m o) : wnum (m'.sl n) = wnum (m.sl o) := wnum_congr fun i hi => congrArg BitVec.toNat (h i hi)

/-- The sum of two slots' numbers. -/
theorem two_ok {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n + 1 < 56) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
    (h : Two c.C (look (base + 4096#64) s) n x) (hW : (c.sl i, 8 * c.n) ∈ W := by simp [mulW]) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n) (at_ (n + 1)))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hi' := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
  have hb := (sl9 (Nat.le_of_eq h9) hi'.1 hi'.2).2
  have e1 := look_sl base s (n := n) (by omega)
  have e2 := look_sl base s hn
  have hl := h.l
  have hr := h.r
  have he := h.e
  rw [wv, wv] at he
  rw [e1] at hl he
  rw [e2] at hr he
  refine WP.mono (VG.Proof.Mont.AArch64.P521.add_ok hs (by simp only [size]; omega) (by simp only [at_, size]; omega) (by simp only [at_, size]; omega) (sl_mod8 c i) (by simp only [at_]; omega) (by simp only [at_]; omega)
    (by rw [hp]; exact hl) (by rw [hp]; exact hr)) fun t ⟨k, v⟩ => ?_
  rw [hp] at v
  have u : Unch base (slW c [i]) s.mem t.mem := k.mem.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; simp [h9]
  refine ⟨⟨?_, ?_⟩, Part.of k.gpr (by decide) k.rd k.wr k.sp u fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩, u⟩
  · show wordsVal _ _ _ c.n < _
    rw [h9, v]; exact Nat.mod_lt _ (by have := H.p; omega)
  · show toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n) = _
    rw [h9, v]
    refine toM_wv H ?_
    rw [ofNat_mod, fa]; exact he
  · rw [List.mem_singleton.mp hw]; exact hW

/-- What the table's first half leaves. -/
structure Half {C : Curve} (P : Point C) (f : Fe C) (m : M) : Prop where
  c : Chain P (ev C.p m) 7 f
  tb : Tb m 7
  e : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P

theorem Half.sm {C : Curve} {P : Point C} {f : Fe C} {m m' : M} (h : Half P f m) (k : ∀ n, 26 ≤ n → n < 50 → Sm m' n m n) : Half P f m' :=
  ⟨h.c.congr fun n h1 h2 => (k n (by omega) (by omega)).ev, fun n h1 h2 h3 => (k n h1 (by omega)).lt (h.tb n h1 h2 h3), by
    rw [(k 26 (by decide) (by decide)).ev, (k 27 (by decide) (by decide)).ev]; exact h.e⟩

/-- The table's sums, from a point, and the inverse of the last one. -/
theorem table_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (table c) s fun t => Part (mulW c) base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look (base + 4096#64) t) 16 = w * R55 c.C ∧ Half P f (look (base + 4096#64) t) := by
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  rw [table]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_ok (W := mulW c) h9 hs (n := 16) (i := PX) (by decide) (by decide) (by decide)) fun s1 ⟨v1, k1, w1⟩ =>
    WP.mono (cp_ok (W := mulW c) h9 (k1.scr hs) (n := 17) (i := PY) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_))
  have v1 := (sl_w (n := 16) (o := 16) fun i hi => w2 _ (by omega) (by omega)).trans v1
  rw [k1.sv hc (Nat.le_of_eq h9) hs (by decide) (by decide)] at v2
  have q2 := k1.trans k2
  refine WP.seq (WP.mono (near_st (W := mulW c) (V := lpV) (Q := fun m => ∃ f, f ≠ 0 ∧ Two c.C m 16 f ∧ Half P f m) (q2.scr hs) fun m hx hm _ =>
    T.mono (tfwd_ok H hP hP0 hx
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 16) (o := 16) fun i hi => hm _ (by omega)).trans v1)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PX)))
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 17) (o := 17) fun i hi => hm _ (by omega)).trans v2)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PY))) hj) fun m' h => ⟨?_, h.ln1, ?_⟩)
    fun s3 ⟨⟨m, ⟨f, hf, f3, t3⟩, g3⟩, k3⟩ => ?_)
  · obtain ⟨f, h1, h2, h3⟩ := h.f
    exact ⟨f, h1, h2, h3, h.tb, h.e0⟩
  · exact (Kv.refl _ _ _ _).trans h.fr (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega
  have f3 := f3.sm (fun i hi => g3 _ (by omega)) (fun i hi => g3 _ (by omega))
  have t3 := t3.sm fun n h1 h2 i hi => g3 _ (by omega)
  have q3 := q2.trans k3
  -- Its inversion.
  refine WP.seq (WP.mono (two_ok (W := mulW c) h9 H hp (q3.scr hs) (by decide) (by simp) f3) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  have q4 := q3.trans k4
  have F4 := F.unch hc.n10 hs.nowrap (mulW_fixed hc (Nat.le_of_eq h9)) q4.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q4.scr hs) (modP_of hc.toBaseCfgOk F4.mp) l4) fun s5 ⟨K5, U5, l5, v5⟩ => ?_)
  have q5 := q4.trans (Part.of K5.gpr (by rw [h9]; decide) K5.rd K5.wr K5.sp U5 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have F5 := F.unch hc.n10 hs.nowrap (mulW_fixed hc (Nat.le_of_eq h9)) q5.mem
  have hi : tmv c.C c.n base s5 (c.sl ACC) * f = 1 := by
    rw [← v4]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s4 (c.sl RZ) ≠ 0 from v4 ▸ hf)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v5).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  refine WP.mono (cp_ok (W := mulW c) h9 (q5.scr hs) (n := 16) (i := ACC) (by decide) (by decide) (by decide)) fun s6 ⟨v6, k6, w6⟩ => ⟨q5.trans k6, _, f, hi, ?_, t3.sm fun n h1 h2 i hi => ?_⟩
  · exact ((congrArg (Fin.ofNat c.C.p) v6).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s5 ACC))
  · refine (w6 _ (by omega) (by omega)).trans ((look_keep U5 (by omega) fun w h => ?_).trans (look_keep u4 (by omega) fun w h => ?_))
    · have := hw w h; omega
    · rw [List.mem_singleton.mp h]
      have := (sl9 (Nat.le_of_eq h9) (i := RZ) (by decide) (by decide)).2
      exact .inr (by dsimp only; omega)

end VG.Proof.Ecdh.AArch64.P521.Window

/-- The curve meets what the limbs' proofs need. -/
theorem VG.Proof.Ecdh.AArch64.P521.crv (hL : VG.Proof.Weierstrass.Law VG.Spec.P521.curve) (hO : VG.Proof.Weierstrass.PrimeOrder VG.Spec.P521.curve)
    (h3 : VG.Proof.Weierstrass.AM3 VG.Spec.P521.curve) : VG.Proof.Fe58.AArch64.Crv VG.Spec.P521.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
