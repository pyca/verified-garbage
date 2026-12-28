module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Ecdh.AArch64.Area
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! # P-521's 58-bit limbs in the end of the working space (AArch64)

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

/-- An area at byte `o` of P-521's working space: past the numbered slots, to the end. -/
structure InWork (o : Nat) (A : Area) : Prop where
  lo : 3304 ≤ o
  al : o % 8 = 0
  hi : o + 8 * A.n = 8192

theorem InWork.scr {c : Cfg} (h9 : c.n = 9) {o : Nat} {A : Area} (h : InWork o A) {base : Addr} {s : State} (hs : Scr s base (size c)) :
    Scr s base (o + 8 * A.n) := by
  rw [h.hi, ← size_of (c := c) (by omega)]; exact hs

theorem inWork_half (base : Addr) : InWork 4096 (base + 4096#64 : Addr) := ⟨by decide, by decide, rfl⟩

/-- A slot's number. -/
theorem look_slA (base : Addr) (s : State) {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) {n : Nat} (hn : 9 * n + 9 ≤ A.n) :
    wnum ((look A s).sl n) = wordsVal s.mem base (at_ n o) 9 := by
  have := A.le
  have h (i : Nat) (hi : i < 9) : (look A s).sl n i = (word s.mem base (at_ n o + 8 * i)).toNat :=
    congrArg BitVec.toNat ((look_wA base s hA (by omega)).trans (by rw [at_]; congr 1; omega))
  rw [wnum_congr h]
  simp only [wnum, sumN, wordsVal, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

theorem look_sl (base : Addr) (s : State) {n : Nat} (hn : n < 56) : wnum ((look (base + 4096#64) s).sl n) = wordsVal s.mem base (at_ n) 9 :=
  look_slA base s (A := base + 4096#64) rfl (by show _ ≤ 512; omega)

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
theorem cp_okA {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base (size c)) {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (ho : InWork o A)
    {n i : Nat} (hn : 9 * n + 9 ≤ A.n) (hi : i < 45) (ht : i ≠ TMP) (hW : (o, 8 * A.n) ∈ W) :
    WP isa (.block (copy 9 (at_ n o) (c.sl i))) s fun t => wnum ((look A t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < A.n, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look A t).w j = (look A s).w j := by
  have h := sl_last (c := c) hi ht
  have h1 := ho.lo
  have h2 := ho.al
  have h3 := ho.hi
  have h4 := size_of (c := c) (by omega)
  rw [h9] at h
  have := A.le
  refine WP.mono (Weierstrass.AArch64.copy_ok 9 hs (o := at_ n o) (a := c.sl i) (by simp only [at_]; omega) (by omega) (by simp only [at_]; omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega))) fun t ⟨v, k, u⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp u.unch fun w hw => ⟨_, hW, ?_⟩, fun j hj h => look_keepA hA u.unch hj (fun w hw => ?_) (by omega)⟩
  · rw [look_slA _ _ hA hn, v, sv, h9]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

theorem cp_ok {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base (size c)) {n i : Nat} (hn : n < 56) (hi : i < 45) (ht : i ≠ TMP) (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 9 (at_ n) (c.sl i))) s fun t => wnum ((look (base + 4096#64) t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < 512, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j :=
  cp_okA h9 hs (A := base + 4096#64) rfl (inWork_half base) (by show _ ≤ 512; omega) hi ht hW

theorem sl_w {m m' : M} {n o : Nat} (h : Sm m' n m o) : wnum (m'.sl n) = wnum (m.sl o) := wnum_congr fun i hi => congrArg BitVec.toNat (h i hi)

/-- The sum of two slots' numbers. -/
theorem two_okA {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base (size c))
    {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (ho : InWork o A) {n i : Nat} (hn : 9 * n + 18 ≤ A.n) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
    (h : Two c.C (look A s) n x) (hW : (c.sl i, 8 * c.n) ∈ W) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n o) (at_ (n + 1) o))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hi' := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
  have hb := sl_last (c := c) hi'.1 hi'.2
  have h1 := ho.lo
  have h2 := ho.al
  have h3 := ho.hi
  have h4 := size_of (c := c) (by omega)
  rw [h9] at hb
  have e1 := look_slA base s hA (n := n) (by omega)
  have e2 := look_slA base s hA (n := n + 1) (by omega)
  have hl := h.l
  have hr := h.r
  have he := h.e
  rw [wv, wv] at he
  rw [e1] at hl he
  rw [e2] at hr he
  refine WP.mono (VG.Proof.Mont.AArch64.P521.add_ok hs (by omega) (by simp only [at_]; omega) (by simp only [at_]; omega) (sl_mod8 c i) (by simp only [at_]; omega) (by simp only [at_]; omega)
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

theorem two_ok {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base (size c)) {n i : Nat} (hn : n + 1 < 56) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
    (h : Two c.C (look (base + 4096#64) s) n x) (hW : (c.sl i, 8 * c.n) ∈ W := by simp [mulW]) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n) (at_ (n + 1)))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem :=
  two_okA h9 H hp hs (A := base + 4096#64) rfl (inWork_half base) (by show _ ≤ 512; omega) hi h hW

/-- What the table's first half leaves, for a table of `L` entries. -/
structure Half {C : Curve} (L : Nat) (P : Point C) (f : Fe C) (m : M) : Prop where
  c : Chain P (ev C.p m) (L - 1) f
  tb : Tb m (L - 1)
  e : InvJ C (ev C.p m 35) (ev C.p m 36) 1 P

theorem Half.sm {C : Curve} {L : Nat} (hL : 1 ≤ L ∧ L ≤ 16) {P : Point C} {f : Fe C} {m m' : M} (h : Half L P f m) (k : ∀ n, 20 ≤ n → n < 35 + 2 * L → Sm m' n m n) : Half L P f m' :=
  ⟨h.c.congr (by omega) fun n h1 => (k n (by omega) (by omega)).ev, fun n h1 => (k n (by omega) (by omega)).lt (h.tb n h1), by
    rw [(k 35 (by decide) (by omega)).ev, (k 36 (by decide) (by omega)).ev]; exact h.e⟩

/-- The table's `L` sums, from a point, and the inverse of the last one, on an area of `A.n` words whose registers are
kept at word `w`. -/
theorem tableA_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {o : Nat} (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ o + 8 * 180)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {A : Wide} (hA : A.base = base + BitVec.ofNat 64 o) (ho : InWork o A)
    {L w : Nat} (hL : 2 ≤ L ∧ L ≤ 16) (hLn : 9 * (35 + 2 * L) ≤ A.n) (hw2 : w + 2 < A.n) (hB : 315 + 18 * L ≤ w)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (table c L w o) s fun t => Part (mulWN c A.n o) base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look A t) 16 = w * R55 c.C ∧ Half L P f (look A t) := by
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  have hW : (o, 8 * A.n) ∈ mulWN c A.n o := List.mem_append_left _ (List.mem_cons_self ..)
  have := A.le
  have h1 := ho.lo
  have h3 := ho.hi
  rw [table]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_okA (W := mulWN c A.n o) h9 hs hA ho (n := 16) (i := PX) (by omega) (by decide) (by decide) hW) fun s1 ⟨v1, k1, w1⟩ =>
    WP.mono (cp_okA (W := mulWN c A.n o) h9 (k1.scr hs) hA ho (n := 17) (i := PY) (by omega) (by decide) (by decide) hW) fun s2 ⟨v2, k2, w2⟩ => ?_))
  have v1 := (sl_w (n := 16) (o := 16) fun i hi => w2 _ (by omega) (by omega)).trans v1
  rw [k1.svN hc (Nat.le_of_eq h9) hs (by decide) (by decide)] at v2
  have q2 := k1.trans k2
  have z2 := ho.scr h9 (q2.scr hs)
  refine WP.seq (WP.mono (near_stA (W := mulWN c A.n o) (V := lpV) (Q := fun m => ∃ f, f ≠ 0 ∧ Two c.C m 16 f ∧ Half L P f m) hA z2 (Nat.lt_of_succ_lt hw2) hB (fun m hx hm _ =>
    T.mono (tfwdL_ok H hP hP0 hL hLn hx
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 16) (o := 16) fun i hi => hm _ (by omega)).trans v1)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PX)))
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 17) (o := 17) fun i hi => hm _ (by omega)).trans v2)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PY))) hj) fun m' h => ⟨?_, h.ln1, ?_⟩) hW (by omega))
    fun s3 ⟨⟨m, ⟨f, hf, f3, t3⟩, g3⟩, k3⟩ => ?_)
  · obtain ⟨f, h1, h2, h3⟩ := h.f
    exact ⟨f, h1, h2, h3, h.tb, h.e0⟩
  · exact (Kv.refl _ _ _ _).trans h.fr (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega
  have f3 := f3.sm (fun i hi => g3 _ (by omega)) (fun i hi => g3 _ (by omega))
  have t3 := t3.sm (by omega) fun n h1 h2 i hi => g3 _ (by omega)
  have q3 := q2.trans k3
  -- Its inversion.
  refine WP.seq (WP.mono (two_okA (W := mulWN c A.n o) h9 H hp (q3.scr hs) hA ho (by omega) (by simp) f3 (by simp [mulWN])) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  have q4 := q3.trans k4
  have F4 := F.unch hc.n10 hs.nowrap (mulWN_fixed hc A.n) q4.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q4.scr hs) (modP_of hc.toBaseCfgOk F4.mp) l4) fun s5 ⟨K5, U5, l5, v5⟩ => ?_)
  have q5 := q4.trans (Part.of K5.gpr (by rw [h9]; decide) K5.rd K5.wr K5.sp U5 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have hi : tmv c.C c.n base s5 (c.sl ACC) * f = 1 := by
    rw [← v4]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s4 (c.sl RZ) ≠ 0 from v4 ▸ hf)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v5).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  refine WP.mono (cp_okA (W := mulWN c A.n o) h9 (q5.scr hs) hA ho (n := 16) (i := ACC) (by omega) (by decide) (by decide) hW) fun s6 ⟨v6, k6, w6⟩ => ⟨q5.trans k6, _, f, hi, ?_, t3.sm (by omega) fun n h1 h2 i hi => ?_⟩
  · exact ((congrArg (Fin.ofNat c.C.p) v6).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s5 ACC))
  · refine (w6 _ (by omega) (by omega)).trans ((look_keepA hA U5 (by omega) (fun w h => ?_) (by omega)).trans (look_keepA hA u4 (by omega) (fun w h => ?_) (by omega)))
    · have := hw w h; omega
    · rw [List.mem_singleton.mp h]
      have := sl_last (c := c) (i := RZ) (by decide) (by decide)
      exact .inr (by dsimp only; omega)

/-- Code as a function that keeps its return address in lane 0 of `v`, which neither it nor what it calls writes. -/
theorem wp_callVec {name : String} {v : VReg} {c : Prog isa} (hk : (instrs c).all (fun i => !vclobbers i v) = true)
    {s : State} {Q : State → Prop}
    (h : WP isa c (s.callEntry.setV v (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30)))
      fun u => Q (u.write .x .x30 (s.callEntry.gpr .x30))) :
    WP isa (.call name (.seq (.block [.vop (.dup .d2 v .x30)]) (.seq c (.block [.umov .x .x30 v 0])))) s Q := by
  obtain ⟨t, u, e, q⟩ := h
  have hv : u.v v = ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30) := by
    rw [Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hk i hi) e, RegUpd.v_setV_self]
  obtain ⟨t', u', e', rfl⟩ : WP isa (.seq (.block [.vop (.dup .d2 v .x30)]) (.seq c (.block [.umov .x .x30 v 0]))) s.callEntry
      (fun x => x = u.write .x .x30 (s.callEntry.gpr .x30)) := by
    refine WP.seq (WP.of_runBlock ⟨_, CallLink.run_dup _ v .x30, WP.seq (WP.mono ⟨t, u, e, rfl⟩ fun x hx => ?_)⟩)
    subst hx
    refine WP.of_runBlock ⟨_, CallLink.run_umov u .x30 v, ?_⟩
    rw [hv, CallLink.ofVDwords_low]
  have ret : isa.ret s.callEntry (u.write .x .x30 (s.callEntry.gpr .x30)) = some (u.write .x .x30 (s.callEntry.gpr .x30)) := by
    simp only [isa, VG.AArch64.ret, RegUpd.gpr_write_self, BitVec.setWidth_eq, ↓reduceIte]
  exact ⟨_, _, Exec.call (call_callEntry s) e' ret, q⟩

theorem table_v25 : (instrs (table Impl.Ecdsa.AArch64.p521 16 603 3304)).all (fun i => !vclobbers i .v25) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

/-- `tableA_ok` of sixteen sums, as the function `tableF`. -/
theorem tableF_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p)
    (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 3304 + 8 * 180)
    (hk : (instrs (table c 16 603 3304)).all (fun i => !vclobbers i .v25) = true)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {A : Wide} (hA : A.base = base + BitVec.ofNat 64 3304) (ho : InWork 3304 A)
    (hLn : 9 * (35 + 2 * 16) ≤ A.n) (hw2 : 603 + 2 < A.n)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (tableF c) s fun t => Part (mulWN c A.n 3304) base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look A t) 16 = w * R55 c.C ∧ Half 16 P f (look A t) := by
  have lk : ∀ r ∈ linkRegs, r ∈ tcombClob 9 := by decide
  have k0 : Part (mulWN c A.n 3304) base s (s.callEntry.setV .v25 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) :=
    ⟨fun r hr => State.callEntry_gpr s fun h => hr (lk r h), rfl, rfl, rfl, Unch.refl _ _ _⟩
  refine wp_callVec hk (WP.mono (tableA_ok hc h9 hp hw H (k0.scr hs) hA ho
    (show 2 ≤ 16 ∧ 16 ≤ 16 by decide) hLn hw2 (show 315 + 18 * 16 ≤ 603 by decide)
    F hP hP0 hj) fun u ⟨q, w, f, hi, v, t⟩ => ?_)
  have k1 : Part (mulWN c A.n 3304) base u (u.write .x .x30 (s.callEntry.gpr .x30)) :=
    ⟨fun r hr => RegUpd.gpr_write_of_ne u .x _ fun h => hr (h ▸ by decide), rfl, rfl, rfl, Unch.refl _ _ _⟩
  have sm (n : Nat) : Sm (look A (u.write .x .x30 (s.callEntry.gpr .x30))) n (look A u) n := fun _ _ => rfl
  exact ⟨(k0.trans q).trans k1, w, f, hi, (sm 16).wv.trans v, t.sm (by decide) fun n _ _ => sm n⟩

/-- `tableA_ok`, for a table of eight sums in the second half of the working space. -/
theorem table_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 + 8 * 180)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (table c) s fun t => Part (mulW c) base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look (base + 4096#64) t) 16 = w * R55 c.C ∧ Half 8 P f (look (base + 4096#64) t) :=
  tableA_ok hc h9 hp hw H hs (A := base + 4096#64) rfl (inWork_half base) (show 2 ≤ 8 ∧ 8 ≤ 16 by decide) (show 9 * (35 + 2 * 8) ≤ 512 by decide)
    (show 495 + 2 < 512 by decide) (show 315 + 18 * 8 ≤ 495 by decide) F hP hP0 hj

end VG.Proof.Ecdh.AArch64.P521.Window

/-- The curve meets what the limbs' proofs need. -/
theorem VG.Proof.Ecdh.AArch64.P521.crv (hL : VG.Proof.Weierstrass.Law VG.Spec.P521.curve) (hO : VG.Proof.Weierstrass.PrimeOrder VG.Spec.P521.curve)
    (h3 : VG.Proof.Weierstrass.AM3 VG.Spec.P521.curve) : VG.Proof.Fe58.AArch64.Crv VG.Spec.P521.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
