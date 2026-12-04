module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulJ4
import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Contract
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P521

/-! # `[k]P` in 58-bit limbs -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Ecdh.AArch64.P521Window (near)

/-- The registers that the code on the area changes. -/
def nearR : List Reg := tR.filter fun r => ![Reg.x20, .x26, .x27, .x28].contains r

theorem near_ok {b : Addr} {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = b)
    (h : ∀ m1 : M, m1.g .x0 = b → (∀ i < 495, m1.w i = m.w i) → T b c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR lpV (fun j => j < 450) m1 m2) :
    T b (near c) m fun m' => (∃ m2, Q m2 ∧ ∀ i < 495, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r := by
  have hx : m.g .x0 + 2048#64 + 2048#64 = b := by rw [← h0, BitVec.add_assoc]; rfl
  have ix (i : Nat) (hi : i < 512) {m' : M} (hm : m'.g .x0 = b) : m'.ix b .x0 (8 * i) = some i :=
    (ix_at (u := 0) (hm.trans (by simp)) i rfl (by omega)).trans (congrArg some (Nat.zero_add _))
  let m1 := (m.set .x0 (m.g .x0 + 2048#64)).set .x0 (m.g .x0 + 2048#64 + 2048#64)
  have x1 : m1.g .x0 = b := hx
  let m2 := ((m1.put 495 (m.g .x26)).put 496 (m.g .x27)).put 497 (m.g .x28)
  have x2 : m2.g .x0 = b := hx
  refine T.seq (T.cons (m' := m.set .x0 (m.g .x0 + 2048#64)) rfl (T.cons (m' := m1) rfl (T.cons (m' := m1.put 495 (m.g .x26)) ?_ (T.cons (m' := (m1.put 495 (m.g .x26)).put 496 (m.g .x27)) ?_ (T.cons (m' := m2) ?_ (T.cons (ins_ex (by decide)) (T.nil ?_)))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 495 (by decide) x1]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 496 (by decide) (m' := m1.put 495 _) x1]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 497 (by decide) (m' := (m1.put 495 _).put 496 _) x1]; rfl
  have l3 : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).ln 1 = m.g .x20 := (ln_set _ (by decide) (by decide) _).trans rfl
  have w3 (i : Nat) : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).w i = if i = 497 then m.g .x28 else if i = 496 then m.g .x27 else if i = 495 then m.g .x26 else m.w i := rfl
  have g3 (r : Reg) (hr : r ≠ .x0) : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).g r = m.g r := (ite_eq_right hr).trans (ite_eq_right hr)
  have x3 : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).g .x0 = b := hx
  generalize m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20)) = m3 at *
  refine T.seq (T.mono (h m3 x3 fun i hi => by rw [w3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) fun m4 ⟨q4, l4, k4⟩ => ?_)
  have x4 : m4.g .x0 = b := (k4.g _ (by decide)).trans x3
  let a1 := m4.set .x20 (m4.ln 1)
  let a2 := a1.set .x26 (m4.w 495)
  let a3 := a2.set .x27 (m4.w 496)
  let a4 := a3.set .x28 (m4.w 497)
  have w (i : Nat) (hi : 450 ≤ i) : m4.w i = m3.w i := k4.w i (by omega)
  refine T.cons (m' := a1) rfl (T.cons (m' := a2) ?_ (T.cons (m' := a3) ?_ (T.cons (m' := a4) ?_ (T.cons (m' := a4.set .x0 (b - 2048#64)) ?_ (T.cons (m' := (a4.set .x0 (b - 2048#64)).set .x0 (b - 2048#64 - 2048#64)) rfl (T.nil ⟨⟨m4, q4, fun _ _ => rfl⟩, fun r hr => ?_⟩))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 495 (by decide) (m' := a1) x4]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 496 (by decide) (m' := a2) x4]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix 497 (by decide) (m' := a3) x4]; rfl
  · rw [← show a4.g .x0 = b from x4]; rfl
  by_cases r0 : r = .x0
  · subst r0
    show b - 2048#64 - 2048#64 = _
    rw [← hx]; grind
  refine (ite_eq_right r0).trans ((ite_eq_right r0).trans ?_)
  show (if r = .x28 then m4.w 497 else if r = .x27 then m4.w 496 else if r = .x26 then m4.w 495 else if r = .x20 then m4.ln 1 else m4.g r) = _
  by_cases r8 : r = .x28
  · subst r8; rw [ite_eq_left rfl, w _ (by decide), w3]; rfl
  by_cases r7 : r = .x27
  · subst r7; rw [ite_eq_right r8, ite_eq_left rfl, w _ (by decide), w3]; rfl
  by_cases r6 : r = .x26
  · subst r6; rw [ite_eq_right r8, ite_eq_right r7, ite_eq_left rfl, w _ (by decide), w3]; rfl
  by_cases r2 : r = .x20
  · subst r2; rw [ite_eq_right r8, ite_eq_right r7, ite_eq_right r6, ite_eq_left rfl, l4, l3]
  rw [ite_eq_right r8, ite_eq_right r7, ite_eq_right r6, ite_eq_right r2, k4.g r fun hm => hr (List.mem_filter.mpr ⟨hm, by simp [r8, r7, r6, r2]⟩), g3 r r0]

/-! ## The state -/

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- What the multiplication writes. -/
def mulW (c : Cfg) : List (Nat × Nat) := (4096, 4096) :: slW c [RX, RZ] ++ chainWc c

/-- What each of its parts keeps. -/
structure Part (c : Cfg) (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∈ [Reg.x0, .x20, .x26, .x27, .x28], t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : Unch base (mulW c) s.mem t.mem

theorem Part.trans {c : Cfg} {base : Addr} {s t u : State} (h : Part c base s t) (k : Part c base t u) : Part c base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

theorem Part.scr {c : Cfg} {base : Addr} {s t : State} (h : Part c base s t) (hs : Scr s base size) : Scr t base size :=
  ⟨(h.gpr _ (by simp)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

theorem off_at (base : Addr) (d : Nat) : off (base + 4096#64) d = off base (4096 + d) := by
  show base + 4096#64 + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (4096 + d)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem look_w (base : Addr) (s : State) {i : Nat} (hi : i < 512) : (look (base + 4096#64) s).w i = word s.mem base (4096 + 8 * i) :=
  (ite_eq_left hi).trans (by rw [word, off_at])

/-- A slot's number. -/
theorem look_sl (base : Addr) (s : State) {n : Nat} (hn : n < 56) : wnum ((look (base + 4096#64) s).sl n) = wordsVal s.mem base (at_ n) 9 := by
  have h (i : Nat) (hi : i < 9) : (look (base + 4096#64) s).sl n i = (word s.mem base (at_ n + 8 * i)).toNat :=
    congrArg BitVec.toNat ((look_w base s (by omega)).trans (by rw [at_]; congr 1; omega))
  rw [wnum_congr h]
  simp only [wnum, sumN, wordsVal, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

theorem sub_sub (x y z : BitVec 64) : x - (y + z) = x - y - z := by grind

theorem near_st {c : Cfg} {base : Addr} {s : State} (hs : Scr s base size) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = base + 4096#64 → (∀ i < 495, m.w i = (look (base + 4096#64) s).w i) → T (base + 4096#64) q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR lpV (fun j => j < 450) m m') :
    WP isa (near q) s fun t => (∃ m, Q m ∧ ∀ i < 495, (look (base + 4096#64) t).w i = m.w i) ∧ Part c base s t := by
  have hn := hs.nowrap
  have hb : (base + 4096#64).toNat = base.toNat + 4096 := by
    show (base.toNat + 4096) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by simp only [size] at hn; omega)
  have a : Ar (base + 4096#64) s := ⟨fun d n hd hn => ⟨_, hs.wr, by rw [off_at]; exact hs.contains (by simp only [size]; omega) hn⟩, by simp only [size] at hn; omega⟩
  refine WP.mono (near_ok (m := look (base + 4096#64) s) (congrArg (· + 4096#64) hs.x0) h s a rfl) fun t ⟨⟨q, g⟩, f⟩ => ⟨q, ⟨fun r hr => g r ?_, f.rd, f.wr, ?_⟩⟩
  · revert r; decide +kernel
  · refine fun x hx => f.mem x fun w hw => ?_
    rw [List.mem_singleton.mp hw]
    have h1 := hx _ (List.mem_cons_self ..)
    simp only [ofs] at h1 ⊢
    rw [sub_sub]
    generalize x - base = y at *
    bv_omega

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

/-- A point from the code's `X` and `Z²`. -/
theorem rep_x {C : Curve} (hC : Law C) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) : ∃ y, Rep C X y (Z * Z) Q := by
  rcases h with h | h
  · exact absurd h.1 hQ
  cases Q with
  | infinity => exact absurd rfl hQ
  | affine x y =>
    obtain ⟨h1, h2, h3⟩ := h
    have hz : Z ≠ 0 := fun h => h1 (by rw [h]; grind)
    refine ⟨y * (Z * Z), hC.mul_ne_zero hz hz, ?_, rfl⟩
    have h4 : (X - x * (Z * Z)) * Z = 0 := by grind
    by_cases h5 : X - x * (Z * Z) = 0
    · grind
    · exact absurd h4 (hC.mul_ne_zero h5 hz)

theorem rep_neg {C : Curve} {X y Z : Fe C} {Q : Point C} (h : Rep C X y Z (negPt Q)) : ∃ y, Rep C X y Z Q := by
  cases Q with
  | infinity => exact ⟨y, h⟩
  | affine a b => exact ⟨b * Z, h.1, h.2.1, rfl⟩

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

theorem Part.of {c : Cfg} {base : Addr} {rs : List Reg} {W : List (Nat × Nat)} {s t : State} (g : ∀ r, r ∉ rs → t.gpr r = s.gpr r) (hr : ∀ r ∈ [Reg.x0, .x20, .x26, .x27, .x28], r ∉ rs)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, ∃ w' ∈ mulW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Part c base s t :=
  ⟨fun r h => g r (hr r h), rd, wr, u.cover hW⟩

theorem mulW_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RZ, ACC, TMP]) :
    ∀ w ∈ mulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by rw [sl_eq c i hl.2.2.2, h9]; show _ ≤ 4096; omega)
  · exact apart_slW (i := i) (l := [RX, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem Part.sv {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) {base : Addr} {s t : State} (h : Part c base s t) (hs : Scr s base size) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RZ, ACC, TMP]) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulW_apart hc h9 hi hl)

/-- The area's words that a part keeps. -/
theorem look_keep {base : Addr} {W : List (Nat × Nat)} {s t : State} (u : Unch base W s.mem t.mem) {i : Nat} (hi : i < 512) (hW : ∀ w ∈ W, 4096 + 8 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 4096 + 8 * i) :
    (look (base + 4096#64) t).w i = (look (base + 4096#64) s).w i := by
  rw [look_w _ _ hi, look_w _ _ hi]; exact u.word hW (by omega)

theorem sl9 {c : Cfg} (h9 : c.n = 9) {i : Nat} (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 72 ≤ 4024 := by
  rw [sl_eq c i ht, h9]; omega

/-- A number copied to slot `n`. -/
theorem cp_ok {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 56) (hi : i < 45) (ht : i ≠ TMP) :
    WP isa (.block (copy 9 (at_ n) (c.sl i))) s fun t => wnum ((look (base + 4096#64) t).sl n) = sv c base s i ∧ Part c base s t ∧
      ∀ j < 512, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := by
  have h := sl9 h9 hi ht
  refine WP.mono (Weierstrass.AArch64.copy_ok 9 hs (o := at_ n) (a := c.sl i) (by simp only [at_, size]; omega) (by simp only [size]; omega) (by simp only [at_]; omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr o.unch fun w hw => ⟨_, List.mem_cons_self .., ?_⟩, fun j hj h => look_keep o.unch hj fun w hw => ?_⟩
  · rw [look_sl _ _ hn, v, sv, h9]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

theorem sl_w {m m' : M} {n o : Nat} (h : Sm m' n m o) : wnum (m'.sl n) = wnum (m.sl o) := wnum_congr fun i hi => congrArg BitVec.toNat (h i hi)

/-- The sum of two slots' numbers. -/
theorem two_ok {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n + 1 < 56) (hi : i = RX ∨ i = RZ) {x : Fe c.C}
    (h : Two c.C (look (base + 4096#64) s) n x) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n) (at_ (n + 1)))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part c base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hb := sl9 h9 (i := i) (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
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
  refine ⟨⟨?_, ?_⟩, Part.of k.gpr (by decide) k.rd k.wr u fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩, u⟩
  · show wordsVal _ _ _ c.n < _
    rw [h9, v]; exact Nat.mod_lt _ (by have := H.p; omega)
  · show toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n) = _
    rw [h9, v]
    refine toM_wv H ?_
    rw [ofNat_mod, fa]; exact he
  · rw [List.mem_singleton.mp hw]
    refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
    rcases hi with rfl | rfl <;> simp

/-- What the table's first half leaves. -/
structure Half {C : Curve} (P : Point C) (f : Fe C) (m : M) : Prop where
  c : Chain P (ev C.p m) 7 f
  tb : Tb m 7
  e : InvJ C (ev C.p m 26) (ev C.p m 27) 1 P

theorem Half.sm {C : Curve} {P : Point C} {f : Fe C} {m m' : M} (h : Half P f m) (k : ∀ n, 26 ≤ n → n < 50 → Sm m' n m n) : Half P f m' :=
  ⟨h.c.congr fun n h1 h2 => (k n (by omega) (by omega)).ev, fun n h1 h2 h3 => (k n h1 (by omega)).lt (h.tb n h1 h2 h3), by
    rw [(k 26 (by decide) (by decide)).ev, (k 27 (by decide) (by decide)).ev]; exact h.e⟩

theorem mulW_fixed {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) : FixedOk c (mulW c) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (by rw [sl_eq c 12 (by decide), h9]; decide)
  · exact ((fixedOk_slW (l := [RX, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

theorem main_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c) s fun t => Part c base s t ∧ sv c base t RZ < c.C.p ∧ ∃ X Y Z, tmv c.C c.n base t (c.sl RX) = X ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → P ≠ .infinity ∧ InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P)) := by
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hj := InvJ.of_rep01 hrep (.inl rfl)
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  rw [multiply]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_ok h9 hs (n := 16) (i := PX) (by decide) (by decide) (by decide)) fun s1 ⟨v1, k1, w1⟩ =>
    WP.mono (cp_ok h9 (k1.scr hs) (n := 17) (i := PY) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_))
  have v1 := (sl_w (n := 16) (o := 16) fun i hi => w2 _ (by omega) (by omega)).trans v1
  rw [k1.sv hc h9 hs (by decide) (by decide)] at v2
  have q2 := k1.trans k2
  refine WP.seq (WP.mono (near_st (c := c) (Q := fun m => ∃ f, f ≠ 0 ∧ Two c.C m 16 f ∧ Half P f m) (q2.scr hs) fun m hx hm =>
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
  refine WP.seq (WP.mono (two_ok h9 H hp (q3.scr hs) (by decide) (.inr rfl) f3) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  have q4 := q3.trans k4
  have F4 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q4.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q4.scr hs) (modP_of hc.toBaseCfgOk F4.mp) l4) fun s5 ⟨K5, U5, l5, v5⟩ => ?_)
  have q5 := q4.trans (Part.of K5.gpr (by rw [h9]; decide) K5.rd K5.wr U5 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have F5 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q5.mem
  have hi : tmv c.C c.n base s5 (c.sl ACC) * f = 1 := by
    rw [← v4]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s4 (c.sl RZ) ≠ 0 from v4 ▸ hf)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v5).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  -- The inverse, the scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (cp_ok h9 (q5.scr hs) (n := 16) (i := ACC) (by decide) (by decide) (by decide)) fun s6 ⟨v6, k6, w6⟩ =>
    WP.mono (cp_ok h9 ((q5.trans k6).scr hs) (n := 18) (i := K) (by decide) (by decide) (by decide)) fun s7 ⟨v7, k7, w7⟩ => ?_)))
  refine WP.mono (cp_ok h9 (((q5.trans k6).trans k7).scr hs) (n := 19) (i := MN) (by decide) (by decide) (by decide)) fun s8 ⟨v8, k8, w8⟩ => ?_
  have v6 := ((sl_w (n := 16) (o := 16) fun i hi => w8 _ (by omega) (by omega)).trans (sl_w (n := 16) (o := 16) fun i hi => w7 _ (by omega) (by omega))).trans v6
  have v7 := (sl_w (n := 18) (o := 18) fun i hi => w8 _ (by omega) (by omega)).trans v7
  rw [(q5.trans k6).sv hc h9 hs (by decide) (by decide)] at v7
  rw [((q5.trans k6).trans k7).sv hc h9 hs (by decide) (by decide), show sv c base s MN = c.C.n from F.mn] at v8
  have q8 := ((q5.trans k6).trans k7).trans k8
  have t8 : Half P f (look (base + 4096#64) s8) := t3.sm fun n h1 h2 i hi => by
    refine (w8 _ (by omega) (by omega)).trans ((w7 _ (by omega) (by omega)).trans ((w6 _ (by omega) (by omega)).trans ((look_keep U5 (by omega) fun w h => ?_).trans (look_keep u4 (by omega) fun w h => ?_))))
    · have := hw w h; omega
    · rw [List.mem_singleton.mp h]
      have := sl9 h9 (i := RZ) (by decide) (by decide)
      exact .inr (by dsimp only; omega)
  -- The multiplication.
  refine WP.seq (WP.mono (near_st (c := c) (Q := fun m => ∃ X Y Z, Two c.C m 16 X ∧ Two c.C m 18 (Z * Z) ∧ (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))) (q8.scr hs) fun m hx hm => ?_)
    fun s9 ⟨⟨m, ⟨X, Y, Z, x9, z9, r9⟩, g9⟩, k9⟩ => ?_)
  · have s8 (n : Nat) (h : n < 50) : Sm m n (look (base + 4096#64) s8) n := fun i hi => hm _ (by omega)
    have t8 := t8.sm fun n _ h => s8 n h
    refine T.seq (T.mono (tback_ok H hx (w := tmv c.C c.n base s5 (c.sl ACC)) ?_ hi t8.c t8.tb t8.e) fun m1 ⟨t1, l1, k1⟩ => T.mono (mult_ok H hP hP0 t1 ?_) fun m2 h2 => ⟨?_, h2.ln1.trans l1, ?_⟩)
    · exact ((congrArg (Fin.ofNat c.C.p) ((sl_w (s8 16 (by decide))).trans v6)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s5 ACC))
    · exact ((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 19 (by decide)))).trans v8
    · have h := h2.r
      rw [((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 18 (by decide)))).trans v7] at h
      exact h
    · exact ((Kv.refl _ _ _ _).trans k1 (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega).trans h2.fr (fun _ h => h) (fun _ h => h) fun j hj => by simp only [mlW] at hj; omega
  have x9 := x9.sm (m' := look (base + 4096#64) s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have z9 := z9.sm (m' := look (base + 4096#64) s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have q9 := q8.trans k9
  refine WP.block_append_iff.2 (WP.mono (two_ok h9 H hp (q9.scr hs) (by decide) (.inl rfl) x9) fun s10 ⟨⟨_, v10⟩, k10, u10⟩ => ?_)
  have hR := sl9 h9 (i := RX) (by decide) (by decide)
  have g10 (n : Nat) (h : n < 56) : Sm (look (base + 4096#64) s10) n (look (base + 4096#64) s9) n := fun i hi => look_keep u10 (by omega) fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega)
  refine WP.mono (two_ok h9 H hp ((q9.trans k10).scr hs) (by decide) (.inr rfl) (z9.sm (g10 _ (by decide)) (g10 _ (by decide)))) fun t ⟨⟨lt, vt⟩, kt, ut⟩ =>
    ⟨(q9.trans k10).trans kt, lt, X, Y, Z, ?_, vt, fun h1 h2 => ⟨hP0, r9 h1 h2⟩⟩
  refine Eq.trans ?_ v10
  show toM _ _ (sv c base t RX) = toM _ _ (sv c base s10 RX)
  have e : sv c base t RX = sv c base s10 RX := sv_unch ut hc.n10 hs.nowrap (by decide) (apart_slW (by decide))
  rw [e]

theorem multiply_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (H : Crv c.C) (hK : KilledByN c.C) : MulOk c (multiply c) := by
  intro base s hs g F P hP _ _ hrep rest R h
  refine WP.seq (WP.mono (main_ok hc h9 hp hw H hs F hP hrep) fun s1 ⟨k1, l1, X, Y, Z, x1, z1, r1⟩ => ?_)
  have F1 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) k1.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (k1.scr hs) (modP_of hc.toBaseCfgOk F1.mp) l1) fun t ⟨K, U, l, v⟩ => h t ?_)
  have k := k1.trans (Part.of K.gpr (by rw [h9]; decide) K.rd K.wr U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc.toBaseCfgOk hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) k.mem, fun r hr => k.gpr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)), k.gpr _ (by decide), k.rd, k.wr, ?_,
    k.sv hc h9 hs (by decide) (by decide), ?_, l, ?_, ?_⟩
  · refine k.mem.word (fun w hw => ?_) (by have := sl9 h9 (i := FLAG) (by decide) (by decide); omega)
    have := mulW_apart hc h9 (i := FLAG) (by decide) (by decide) w hw
    omega
  · by_cases hk : 1 ≤ sv c base s Impl.Ecdsa.AArch64.K ∧ sv c base s Impl.Ecdsa.AArch64.K < c.C.n
    · obtain ⟨hP0, h1⟩ := r1 hk.1 hk.2
      obtain ⟨y, h2⟩ := odd_rep H hK hP hP0 hk.1 hk.2 h1
      rw [← x1, ← z1] at h2
      refine ⟨y, fun _ _ => ?_⟩
      show Rep _ (toM _ _ (Ecdsa.AArch64.sv c base t RX)) _ (toM _ _ (Ecdsa.AArch64.sv c base t RZ)) _
      rw [e (by decide) (by decide), e (by decide) (by decide)]
      exact h2
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  · refine v.trans (congrArg (toM _ _ · ^ _) (e (i := RZ) (by decide) (by decide)).symm)
  · exact lt_of_eq_of_lt (e (i := RZ) (by decide) (by decide)) l1

end VG.Proof.Ecdh.AArch64.P521.Window

/-!
# ECDH over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `exchangeWith_ok'`
gives the contract's postcondition and that the callee-saved registers are
restored; no instruction writes `sp` or a callee-saved SIMD register. Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter,
so not even the peer's key (which the contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521

attribute [local instance high] instPowNat

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P521

theorem pre_of {s : State} (h : ecdhAArch64.pre s) : EPre p521 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem post_of {s s' : State} (h : EPost p521 s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange p521.C (dk p521 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * p521.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem crv (hc : CfgOk p521) (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve) : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve :=
  ⟨hL, hO, hc.am3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ecdh_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    (s : State) (hs : ecdhAArch64.pre s) : ∃ t s', Exec isa exchangeP521 s t s' ∧ abiPreserved s s' ∧ ecdhAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : exchangeP521.allInstrs keepsV = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hc := p521_ok hI
  have hm : Ecdh.AArch64.MulOk p521 (P521Window.multiply p521) := Window.multiply_ok hc rfl (by decide +kernel) (by decide +kernel) (crv hc hL hO) hK
  obtain ⟨t, s', he, hsv, hun, hpost⟩ := exchangeWith_ok' (c := p521) hc hL hm (by decide +kernel) hmc hmu (pre_of hs)
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV he hv⟩, post_of hpost⟩
  by_cases h : r ∈ untouched
  · exact hun r h
  · exact hsv r (by revert h; revert r; decide)

theorem ecdh_ct : ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub exchangeP521 :=
  LaneTaint.constantTime (Taint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩) (by taint_decide)

theorem ecdh_verified (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified AArch64.target exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi) :=
  Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct implies

/-- ECDH over P-521 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP521`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi)
    { code := exchangeP521, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _) (by dsimp only; lit_decide)

end VG.Proof.Ecdh.AArch64.P521
