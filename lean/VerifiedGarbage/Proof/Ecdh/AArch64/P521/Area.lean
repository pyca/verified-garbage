module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulJ4
import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! # P-521's 58-bit limbs in the second half of the working space (AArch64)

What ECDH and ECDSA verification share: entering and leaving the code on the
area (`near`), the numbers copied to it and from it, and the table's sums. -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Fe58.AArch64.Area (near enter leave)

/-- The registers that the code on the area changes. -/
def nearR : List Reg := tR.filter fun r => ![Reg.x20, .x26, .x27, .x28].contains r

/-- The code on the area, entered with registers `v`. -/
structure Sv (b : Addr) (v : Reg → BitVec 64) (m : M) : Prop where
  x0 : m.g .x0 = b
  l1 : m.ln 1 = v .x20
  w26 : m.w 495 = v .x26
  w27 : m.w 496 = v .x27
  w28 : m.w 497 = v .x28

theorem Sv.kv {V : List VReg} {b : Addr} {v : Reg → BitVec 64} {m m' : M} (h : Sv b v m) (l : m'.ln 1 = m.ln 1) (k : Kv tR V (fun j => j < 450) m m') : Sv b v m' :=
  ⟨(k.g _ (by decide)).trans h.x0, l.trans h.l1, (k.w _ (by decide)).trans h.w26, (k.w _ (by decide)).trans h.w27, (k.w _ (by decide)).trans h.w28⟩

theorem ix0 {b : Addr} {m : M} (hm : m.g .x0 = b) (i : Nat) (hi : i < 512) : m.ix b .x0 (8 * i) = some i :=
  (ix_at (u := 0) (hm.trans (by simp)) i rfl (by omega)).trans (congrArg some (Nat.zero_add _))

theorem enter_ok {b : Addr} {m : M} (h0 : m.g .x0 + 4096#64 = b) :
    T b (.block enter) m fun m' => Sv b m.g m' ∧ (∀ i < 495, m'.w i = m.w i) ∧ (∀ r, r ≠ .x0 → m'.g r = m.g r) ∧ m'.e = m.e := by
  have hx : m.g .x0 + 2048#64 + 2048#64 = b := by rw [← h0, BitVec.add_assoc]; rfl
  let m1 := (m.set .x0 (m.g .x0 + 2048#64)).set .x0 (m.g .x0 + 2048#64 + 2048#64)
  have x1 : m1.g .x0 = b := hx
  let m2 := ((m1.put 495 (m.g .x26)).put 496 (m.g .x27)).put 497 (m.g .x28)
  refine T.cons (m' := m.set .x0 (m.g .x0 + 2048#64)) rfl (T.cons (m' := m1) rfl (T.cons (m' := m1.put 495 (m.g .x26)) ?_ (T.cons (m' := (m1.put 495 (m.g .x26)).put 496 (m.g .x27)) ?_ (T.cons (m' := m2) ?_ (T.cons (ins_ex (by decide)) (T.nil ?_))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 x1 495 (by decide)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 (m := m1.put 495 _) x1 496 (by decide)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 (m := (m1.put 495 _).put 496 _) x1 497 (by decide)]; rfl
  have l3 : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).ln 1 = m.g .x20 := (ln_set _ (by decide) (by decide) _).trans rfl
  have w3 (i : Nat) : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).w i = if i = 497 then m.g .x28 else if i = 496 then m.g .x27 else if i = 495 then m.g .x26 else m.w i := rfl
  exact ⟨⟨hx, l3, w3 495, w3 496, w3 497⟩, fun i hi => by rw [w3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], fun r hr => (ite_eq_right hr).trans (ite_eq_right hr), rfl⟩

theorem leave_ok {b : Addr} {v : Reg → BitVec 64} {m : M} (h : Sv b v m) :
    T b (.block leave) m fun m' => m'.g .x0 + 4096#64 = b ∧ (∀ r ∈ [Reg.x20, .x26, .x27, .x28], m'.g r = v r) ∧ (∀ r ∉ [Reg.x0, .x20, .x26, .x27, .x28], m'.g r = m.g r) ∧ m'.w = m.w := by
  have x4 := h.x0
  let a1 := m.set .x20 (m.ln 1)
  let a2 := a1.set .x26 (m.w 495)
  let a3 := a2.set .x27 (m.w 496)
  let a4 := a3.set .x28 (m.w 497)
  refine T.cons (m' := a1) rfl (T.cons (m' := a2) ?_ (T.cons (m' := a3) ?_ (T.cons (m' := a4) ?_ (T.cons (m' := a4.set .x0 (b - 2048#64)) ?_ (T.cons (m' := (a4.set .x0 (b - 2048#64)).set .x0 (b - 2048#64 - 2048#64)) rfl (T.nil ⟨?_, fun r hr => ?_, fun r hr => ?_, rfl⟩))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 (m := a1) x4 495 (by decide)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 (m := a2) x4 496 (by decide)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0 (m := a3) x4 497 (by decide)]; rfl
  · rw [← show a4.g .x0 = b from x4]; rfl
  · show b - 2048#64 - 2048#64 + 4096#64 = b
    grind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.l1
    · exact h.w26
    · exact h.w27
    · exact h.w28
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false, a4, a3, a2, a1]

theorem near_ok {V : List VReg} {b : Addr} {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = b)
    (h : ∀ m1 : M, m1.g .x0 = b → (∀ i < 495, m1.w i = m.w i) → m1.e = m.e → T b c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V (fun j => j < 450) m1 m2) :
    T b (near c) m fun m' => (∃ m2, Q m2 ∧ ∀ i < 495, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r := by
  refine T.seq (T.mono (enter_ok h0) fun m3 ⟨v3, w3, g3, e3⟩ => T.seq (T.mono (h m3 v3.x0 w3 e3) fun m4 ⟨q4, l4, k4⟩ => T.mono (leave_ok (v3.kv l4 k4)) fun m5 ⟨x5, r5, g5, w5⟩ => ⟨⟨m4, q4, fun _ _ => by rw [w5]⟩, fun r hr => ?_⟩))
  by_cases r0 : r = .x0
  · subst r0
    have := x5.trans h0.symm
    grind
  by_cases r1 : r ∈ [Reg.x20, .x26, .x27, .x28]
  · exact r5 r r1
  · exact (g5 r fun h => (List.mem_cons.mp h).elim r0 r1).trans ((k4.g r fun hm => hr (List.mem_filter.mpr ⟨hm, by simpa using r1⟩)).trans (g3 r r0))

/-! ## The state -/

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- What the multiplication writes. -/
def mulW (c : Cfg) : List (Nat × Nat) := (4096, 4096) :: slW c [RX, RY, RZ] ++ chainWc c

/-- What each part of a multiplication that writes `W` keeps. -/
structure Part (W : List (Nat × Nat)) (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∉ tcombClob 9, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  mem : Unch base W s.mem t.mem

theorem Part.trans {W : List (Nat × Nat)} {base : Addr} {s t u : State} (h : Part W base s t) (k : Part W base t u) : Part W base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

theorem Part.mono {W W' : List (Nat × Nat)} {base : Addr} {s t : State} (h : Part W base s t) (hW : ∀ w ∈ W, w ∈ W') : Part W' base s t :=
  ⟨h.gpr, h.rd, h.wr, h.sp, h.mem.mono hW⟩

theorem Part.scr {W : List (Nat × Nat)} {base : Addr} {s t : State} (h : Part W base s t) (hs : Scr s base size) : Scr t base size :=
  ⟨(h.gpr _ (by decide)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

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

/-- The area is writable. -/
theorem ar_at {base : Addr} {s : State} (hs : Scr s base size) : Ar (base + 4096#64) s := by
  have hn := hs.nowrap
  have hb : (base + 4096#64).toNat = base.toNat + 4096 := by
    show (base.toNat + 4096) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by simp only [size] at hn; omega)
  exact ⟨fun d n hd hn => ⟨_, hs.wr, by rw [off_at]; exact hs.contains (by simp only [size]; omega) hn⟩, by simp only [size] at hn; omega⟩

theorem fr_mem {base : Addr} {s t : State} (f : Fr (base + 4096#64) s t) : Unch base [(4096, 4096)] s.mem t.mem := by
  refine fun x hx => f.mem x fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  have h1 := hx _ (List.mem_cons_self ..)
  simp only [ofs] at h1 ⊢
  rw [sub_sub]
  generalize x - base = y at *
  bv_omega

theorem clob9 : ∀ r ∈ nearR, r ∈ tcombClob 9 := by decide +kernel

theorem near_st {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} (hs : Scr s base size) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = base + 4096#64 → (∀ i < 495, m.w i = (look (base + 4096#64) s).w i) → m.e = (look (base + 4096#64) s).e → T (base + 4096#64) q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V (fun j => j < 450) m m') (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (near q) s fun t => (∃ m, Q m ∧ ∀ i < 495, (look (base + 4096#64) t).w i = m.w i) ∧ Part W base s t := by
  refine WP.mono (near_ok (m := look (base + 4096#64) s) (congrArg (· + 4096#64) hs.x0) h s (ar_at hs) rfl) fun t ⟨⟨q, g⟩, f⟩ =>
    ⟨q, ⟨fun r hr => g r fun h => hr (clob9 r h), f.rd, f.wr, f.sp, (fr_mem f).mono fun _ hw => List.mem_singleton.mp hw ▸ hW⟩⟩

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

theorem Part.of {W' : List (Nat × Nat)} {base : Addr} {rs : List Reg} {W : List (Nat × Nat)} {s t : State} (g : ∀ r, r ∉ rs → t.gpr r = s.gpr r) (hr : ∀ r ∈ rs, r ∈ tcombClob 9)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.sp = s.sp) (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, ∃ w' ∈ W', w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Part W' base s t :=
  ⟨fun r h => g r fun h' => h (hr r h'), rd, wr, sp, u.cover hW⟩

theorem mulW_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    ∀ w ∈ mulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by rw [sl_eq c i hl.2.2.2.2, h9]; show _ ≤ 4096; omega)
  · exact apart_slW (i := i) (l := [RX, RY, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem Part.sv {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) {base : Addr} {s t : State} (h : Part (mulW c) base s t) (hs : Scr s base size) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulW_apart hc h9 hi hl)

/-- The area's words that a part keeps. -/
theorem look_keep {base : Addr} {W : List (Nat × Nat)} {s t : State} (u : Unch base W s.mem t.mem) {i : Nat} (hi : i < 512) (hW : ∀ w ∈ W, 4096 + 8 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 4096 + 8 * i) :
    (look (base + 4096#64) t).w i = (look (base + 4096#64) s).w i := by
  rw [look_w _ _ hi, look_w _ _ hi]; exact u.word hW (by omega)

theorem sl9 {c : Cfg} (h9 : c.n = 9) {i : Nat} (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 72 ≤ 4024 := by
  rw [sl_eq c i ht, h9]; omega

/-- A number copied to slot `n`. -/
theorem cp_ok {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 56) (hi : i < 45) (ht : i ≠ TMP) (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 9 (at_ n) (c.sl i))) s fun t => wnum ((look (base + 4096#64) t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < 512, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := by
  have h := sl9 h9 hi ht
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
  have hb := sl9 h9 hi'.1 hi'.2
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

theorem mulW_fixed {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) : FixedOk c (mulW c) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (by rw [sl_eq c 12 (by decide), h9]; decide)
  · exact ((fixedOk_slW (l := [RX, RY, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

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
  rw [k1.sv hc h9 hs (by decide) (by decide)] at v2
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
  have F4 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q4.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q4.scr hs) (modP_of hc.toBaseCfgOk F4.mp) l4) fun s5 ⟨K5, U5, l5, v5⟩ => ?_)
  have q5 := q4.trans (Part.of K5.gpr (by rw [h9]; decide) K5.rd K5.wr K5.sp U5 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have F5 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q5.mem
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
      have := sl9 h9 (i := RZ) (by decide) (by decide)
      exact .inr (by dsimp only; omega)

end VG.Proof.Ecdh.AArch64.P521.Window

/-- The curve meets what the limbs' proofs need. -/
theorem VG.Proof.Ecdh.AArch64.P521.crv (hL : VG.Proof.Weierstrass.Law VG.Spec.P521.curve) (hO : VG.Proof.Weierstrass.PrimeOrder VG.Spec.P521.curve)
    (h3 : VG.Proof.Weierstrass.AM3 VG.Spec.P521.curve) : VG.Proof.Fe58.AArch64.Crv VG.Spec.P521.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
