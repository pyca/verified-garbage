module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulOk
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! # Code on the second half of the working space (AArch64)

What the scalar multiplications of P-384 and P-521 that run there share:
entering and leaving the code (`near`), and what it keeps. -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.Area

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Fe58.AArch64.Area (near enter leave up down)

/-- The registers that the code on the area changes. -/
def nearR : List Reg := tR.filter fun r => ![Reg.x20, .x26, .x27, .x28].contains r

/-- The code on the area `A`, entered with registers `v`, which it keeps in words `w` and `w + 1`, but `x28`, which no
code writes. -/
structure SvA (A : Area) (w : Nat) (v : Reg → BitVec 64) (m : M) : Prop where
  x0 : m.g .x0 = A.base
  l1 : m.ln 1 = v .x20
  w26 : m.w w = v .x26
  w27 : m.w (w + 1) = v .x27
  g28 : m.g .x28 = v .x28

theorem SvA.kvW {V : List VReg} {A : Area} {w : Nat} {W : Nat → Prop} {v : Reg → BitVec 64} {m m' : M} (h : SvA A w v m)
    (hB : ∀ j, W j → j < w ∨ w + 3 ≤ j) (l : m'.ln 1 = m.ln 1) (k : Kv tR V W m m') : SvA A w v m' :=
  ⟨(k.g _ (by decide)).trans h.x0, l.trans h.l1, (k.w _ fun c => by have := hB _ c; omega).trans h.w26,
    (k.w _ fun c => by have := hB _ c; omega).trans h.w27, (k.g _ (by decide)).trans h.g28⟩

theorem SvA.kv {V : List VReg} {A : Area} {w B : Nat} {v : Reg → BitVec 64} {m m' : M} (h : SvA A w v m) (hB : B ≤ w) (l : m'.ln 1 = m.ln 1)
    (k : Kv tR V (fun j => j < B) m m') : SvA A w v m' :=
  h.kvW (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) l k

/-- The code on the area of 512 words at `b`. -/
abbrev Sv (b : Addr) : (Reg → BitVec 64) → M → Prop := SvA b 495

theorem Sv.kv {V : List VReg} {b : Addr} {v : Reg → BitVec 64} {m m' : M} (h : Sv b v m) (l : m'.ln 1 = m.ln 1) (k : Kv tR V (fun j => j < 450) m m') : Sv b v m' :=
  SvA.kv h (by decide) l k

theorem ix0A {A : Area} {m : M} (hm : m.g .x0 = A.base) {o : Nat} (i : Nat) (ho : o = 8 * i) (hi : i < A.n) : m.ix A .x0 o = some i :=
  (ix_atN (u := 0) (hm.trans (by simp)) i ho (by omega)).trans (congrArg some (Nat.zero_add _))

theorem ix0 {b : Addr} {m : M} (hm : m.g .x0 = b) (i : Nat) (hi : i < 512) : m.ix b .x0 (8 * i) = some i := ix0A hm i rfl hi

theorem sub_sub (x y z : BitVec 64) : x - (y + z) = x - y - z := by grind

theorem set_set (m : M) (d : Reg) (x y : BitVec 64) : (m.set d x).set d y = m.set d y := by
  simp only [M.set, M.mk.injEq, and_true]
  funext r
  split <;> rfl

theorem up_ok {A : Area} {o : Nat} (ho : o < 6144) {m : M} {Q : M → Prop} (h : Q (m.set .x0 (m.g .x0 + BitVec.ofNat 64 o))) :
    T A (.block (up o)) m Q := by
  unfold up
  split
  · exact T.cons (ite_eq_left ‹_›) (T.nil h)
  · refine T.cons (ite_eq_left (by decide)) (T.cons (ite_eq_left (by omega)) (T.nil ?_))
    rw [set_set, show (m.set .x0 (m.g .x0 + 2048#64)).g .x0 = m.g .x0 + 2048#64 from rfl, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 2048 + (o - 2048) = o by omega]
    exact h

theorem down_ok {A : Area} {o : Nat} (ho : o < 6144) {m : M} {Q : M → Prop} (h : Q (m.set .x0 (m.g .x0 - BitVec.ofNat 64 o))) :
    T A (.block (down o)) m Q := by
  unfold down
  split
  · exact T.cons (ite_eq_left ‹_›) (T.nil h)
  · refine T.cons (ite_eq_left (by decide)) (T.cons (ite_eq_left (by omega)) (T.nil ?_))
    rw [set_set, show (m.set .x0 (m.g .x0 - 2048#64)).g .x0 = m.g .x0 - 2048#64 from rfl, ← sub_sub, BitVec.ofNat_add_ofNat, show 2048 + (o - 2048) = o by omega]
    exact h

theorem enterA_ok (A : Area) (w : Nat) (hw : w + 1 < A.n) {o : Nat} (ho : o < 6144) {m : M} (h0 : m.g .x0 + BitVec.ofNat 64 o = A.base) :
    T A (.block (enter w o)) m fun m' => SvA A w m.g m' ∧ (∀ i < w, m'.w i = m.w i) ∧ (∀ r, r ≠ .x0 → m'.g r = m.g r) ∧ m'.e = m.e ∧
      ∀ r, r ≠ .v30 → m'.v r = m.v r := by
  have hx : m.g .x0 + BitVec.ofNat 64 o = A.base := h0
  let m1 := m.set .x0 (m.g .x0 + BitVec.ofNat 64 o)
  have x1 : m1.g .x0 = A.base := hx
  let m2 := (m1.put w (m.g .x26)).put (w + 1) (m.g .x27)
  refine T.app (up_ok ho (show T A _ m1 _ from T.cons (m' := m1.put w (m.g .x26)) ?_ (T.cons (m' := m2) ?_ (T.cons (ins_ex (by decide)) (T.nil ?_)))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A x1 w rfl (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := m1.put w _) (o := 8 * w + 8) x1 (w + 1) (by omega) (by omega)]; rfl
  have l3 : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).ln 1 = m.g .x20 := (ln_set _ (by decide) (by decide) _).trans rfl
  have w3 (i : Nat) : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).w i = if i = w + 1 then m.g .x27 else if i = w then m.g .x26 else m.w i := rfl
  have g3 : ∀ r, r ≠ .x0 → (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).g r = m.g r :=
    fun r hr => ite_eq_right hr
  exact ⟨⟨hx, l3, by rw [w3, ite_eq_right (by omega), ite_eq_left rfl], by rw [w3, ite_eq_left rfl], g3 .x28 (by decide)⟩,
    fun i hi => by rw [w3, ite_eq_right (by omega), ite_eq_right (by omega)], g3, rfl, fun r hr => ite_eq_right hr⟩

theorem enter_ok {b : Addr} {m : M} (h0 : m.g .x0 + 4096#64 = b) :
    T b (.block enter) m fun m' => Sv b m.g m' ∧ (∀ i < 495, m'.w i = m.w i) ∧ (∀ r, r ≠ .x0 → m'.g r = m.g r) ∧ m'.e = m.e :=
  T.mono (enterA_ok b 495 (show 495 + 1 < 512 by decide) (by decide) h0) fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

theorem leaveA_ok (A : Area) (w : Nat) (hw : w + 1 < A.n) {o : Nat} (ho : o < 6144) {v : Reg → BitVec 64} {m : M} (h : SvA A w v m) :
    T A (.block (leave w o)) m fun m' => m'.g .x0 + BitVec.ofNat 64 o = A.base ∧ (∀ r ∈ [Reg.x20, .x26, .x27, .x28], m'.g r = v r) ∧ (∀ r ∉ [Reg.x0, .x20, .x26, .x27, .x28], m'.g r = m.g r) ∧ m'.w = m.w ∧ m'.v = m.v := by
  have x4 := h.x0
  let a1 := m.set .x20 (m.ln 1)
  let a2 := a1.set .x26 (m.w w)
  let a3 := a2.set .x27 (m.w (w + 1))
  refine T.app (T.cons (m' := a1) rfl (T.cons (m' := a2) ?_ (T.cons (m' := a3) ?_ (T.nil (down_ok ho ⟨?_, fun r hr => ?_, fun r hr => ?_, rfl, rfl⟩)))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := a1) x4 w rfl (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := a2) (o := 8 * w + 8) x4 (w + 1) (by omega) (by omega)]; rfl
  · show a3.g .x0 - BitVec.ofNat 64 o + BitVec.ofNat 64 o = A.base
    rw [show a3.g .x0 = A.base from x4]
    grind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.l1
    · exact h.w26
    · exact h.w27
    · have : Reg.x28 ≠ .x0 ∧ Reg.x28 ≠ .x20 ∧ Reg.x28 ≠ .x26 ∧ Reg.x28 ≠ .x27 := by decide
      simp only [M.set, this, ite_false, a3, a2, a1]
      exact h.g28
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false, a3, a2, a1]

theorem leave_ok {b : Addr} {v : Reg → BitVec 64} {m : M} (h : Sv b v m) :
    T b (.block leave) m fun m' => m'.g .x0 + 4096#64 = b ∧ (∀ r ∈ [Reg.x20, .x26, .x27, .x28], m'.g r = v r) ∧ (∀ r ∉ [Reg.x0, .x20, .x26, .x27, .x28], m'.g r = m.g r) ∧ m'.w = m.w :=
  T.mono (leaveA_ok b 495 (show 495 + 1 < 512 by decide) (by decide) h) fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

/-- `near`'s code starts with the registers that were there, but for `x0`. -/
theorem nearA_okR {V : List VReg} (A : Area) (w : Nat) (hw : w + 1 < A.n) {o : Nat} (ho : o < 6144) {W : Nat → Prop} (hB : ∀ j, W j → j < w ∨ w + 3 ≤ j) {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + BitVec.ofNat 64 o = A.base)
    (h : ∀ m1 : M, m1.g .x0 = A.base → (∀ i < w, m1.w i = m.w i) → m1.e = m.e → (∀ r, r ≠ .x0 → m1.g r = m.g r) → T A c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V W m1 m2) :
    T A (near c w o) m fun m' => (∃ m2, Q m2 ∧ ∀ i < w, m'.w i = m2.w i) ∧ (∀ r ∉ nearR, m'.g r = m.g r) ∧ ∀ r, r ∉ V → r ≠ .v30 → m'.v r = m.v r := by
  refine T.seq (T.mono (enterA_ok A w hw ho h0) fun m3 ⟨v3, w3, g3, e3, u3⟩ => T.seq (T.mono (h m3 v3.x0 w3 e3 g3) fun m4 ⟨q4, l4, k4⟩ =>
    T.mono (leaveA_ok A w hw ho (v3.kvW hB l4 k4)) fun m5 ⟨x5, r5, g5, w5, v5⟩ => ⟨⟨m4, q4, fun _ _ => by rw [w5]⟩, fun r hr => ?_,
      fun r hv h30 => by rw [v5, k4.v r hv]; exact u3 r h30⟩))
  by_cases r0 : r = .x0
  · subst r0
    have := x5.trans h0.symm
    grind
  by_cases r1 : r ∈ [Reg.x20, .x26, .x27, .x28]
  · exact r5 r r1
  · exact (g5 r fun h => (List.mem_cons.mp h).elim r0 r1).trans ((k4.g r fun hm => hr (List.mem_filter.mpr ⟨hm, by simpa using r1⟩)).trans (g3 r r0))

theorem nearA_okW {V : List VReg} (A : Area) (w : Nat) (hw : w + 1 < A.n) {o : Nat} (ho : o < 6144) {W : Nat → Prop} (hB : ∀ j, W j → j < w ∨ w + 3 ≤ j) {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + BitVec.ofNat 64 o = A.base)
    (h : ∀ m1 : M, m1.g .x0 = A.base → (∀ i < w, m1.w i = m.w i) → m1.e = m.e → T A c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V W m1 m2) :
    T A (near c w o) m fun m' => (∃ m2, Q m2 ∧ ∀ i < w, m'.w i = m2.w i) ∧ (∀ r ∉ nearR, m'.g r = m.g r) ∧ ∀ r, r ∉ V → r ≠ .v30 → m'.v r = m.v r :=
  nearA_okR A w hw ho hB h0 fun m1 a b c _ => h m1 a b c

theorem nearA_ok {V : List VReg} (A : Area) (w : Nat) (hw : w + 1 < A.n) {o : Nat} (ho : o < 6144) {B : Nat} (hB : B ≤ w) {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + BitVec.ofNat 64 o = A.base)
    (h : ∀ m1 : M, m1.g .x0 = A.base → (∀ i < w, m1.w i = m.w i) → m1.e = m.e → T A c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V (fun j => j < B) m1 m2) :
    T A (near c w o) m fun m' => (∃ m2, Q m2 ∧ ∀ i < w, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r :=
  T.mono (nearA_okW A w hw ho (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) h0 h) fun _ ⟨a, b, _⟩ => ⟨a, b⟩

theorem near_ok {V : List VReg} {b : Addr} {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = b)
    (h : ∀ m1 : M, m1.g .x0 = b → (∀ i < 495, m1.w i = m.w i) → m1.e = m.e → T b c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V (fun j => j < 450) m1 m2) :
    T b (near c) m fun m' => (∃ m2, Q m2 ∧ ∀ i < 495, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r :=
  nearA_ok b 495 (show 495 + 1 < 512 by decide) (by decide) (Nat.le_of_lt (by decide)) h0 h

/-! ## The state -/

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- What the multiplication writes. -/
def mulW (c : Cfg) : List (Nat × Nat) := (4096, 4096) :: slW c [RX, RY, RZ] ++ chainWc c

/-- What a multiplication on an area of `N` words at byte `o` writes. -/
def mulWN (c : Cfg) (N : Nat) (o : Nat := 4096) : List (Nat × Nat) := (o, 8 * N) :: slW c [RX, RY, RZ] ++ chainWc c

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

theorem Part.scr {W : List (Nat × Nat)} {base : Addr} {s t : State} (h : Part W base s t) {n : Nat} (hs : Scr s base n) : Scr t base n :=
  ⟨(h.gpr _ (by decide)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

theorem off_at (base : Addr) {o : Nat} (d : Nat) : off (base + BitVec.ofNat 64 o) d = off base (o + d) := by
  show base + BitVec.ofNat 64 o + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (o + d)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem look_wA (base : Addr) (s : State) {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) {i : Nat} (hi : i < A.n) : (look A s).w i = word s.mem base (o + 8 * i) :=
  (look_wN hi).trans (by rw [hA, word, off_at])

theorem look_w (base : Addr) (s : State) {i : Nat} (hi : i < 512) : (look (base + 4096#64) s).w i = word s.mem base (4096 + 8 * i) :=
  look_wA base s (A := base + 4096#64) rfl hi

/-- The area is writable. -/
theorem ar_atA {base : Addr} {s : State} {o N : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (hs : Scr s base N) (hz : o + 8 * A.n ≤ N := by exact Nat.le_refl _) : Ar A s := by
  have hn := hs.nowrap
  have := A.le
  have hb : A.base.toNat = base.toNat + o := by
    rw [hA]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨fun d n hd hn' => ⟨_, hs.wr, by rw [hA, off_at]; exact hs.contains (by omega) hn'⟩, by omega⟩

theorem fr_memA {base : Addr} {s t : State} {o : Nat} (ho : o < 6144) {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (f : Fr A s t) : Unch base [(o, 8 * A.n)] s.mem t.mem := by
  refine fun x hx => f.memN x fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  have h1 := hx _ (List.mem_cons_self ..)
  have := A.hi
  simp only [ofs] at h1 ⊢
  rw [hA, sub_sub]
  generalize x - base = y at *
  generalize A.n = N at *
  bv_omega

theorem fr_mem {base : Addr} {s t : State} (f : Fr (base + 4096#64) s t) : Unch base [(4096, 4096)] s.mem t.mem := fr_memA (by decide) (A := base + 4096#64) rfl f

theorem clob9 : ∀ r ∈ nearR, r ∈ tcombClob 9 := by decide +kernel

theorem near_stAW {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} {o N : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (hs : Scr s base N)
    {w : Nat} (hw : w + 1 < A.n) {B : Nat → Prop} (hB : ∀ j, B j → j < w ∨ w + 3 ≤ j) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = A.base → (∀ i < w, m.w i = (look A s).w i) → m.e = (look A s).e → T A q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V B m m') (hW : (o, 8 * A.n) ∈ W) (ho : o < 6144 := by decide)
    (hz : o + 8 * A.n ≤ N := by exact Nat.le_refl _) :
    WP isa (near q w o) s fun t => ((∃ m, Q m ∧ ∀ i < w, (look A t).w i = m.w i) ∧ Part W base s t) ∧ ∀ r, r ∉ V → r ≠ .v30 → t.v r = s.v r := by
  refine WP.mono (nearA_okW (m := look A s) A w hw ho hB ((congrArg (· + BitVec.ofNat 64 o) hs.x0).trans hA.symm) h s (ar_atA hA hs hz) rfl) fun t ⟨⟨q, g, u⟩, f⟩ =>
    ⟨⟨q, ⟨fun r hr => g r fun h => hr (clob9 r h), f.rd, f.wr, f.sp, (fr_memA ho hA f).mono fun _ hw' => List.mem_singleton.mp hw' ▸ hW⟩⟩, u⟩

theorem near_stA {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} {o N : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (hs : Scr s base N)
    {w : Nat} (hw : w + 1 < A.n) {B : Nat} (hB : B ≤ w) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = A.base → (∀ i < w, m.w i = (look A s).w i) → m.e = (look A s).e → T A q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V (fun j => j < B) m m') (hW : (o, 8 * A.n) ∈ W) (ho : o < 6144 := by decide)
    (hz : o + 8 * A.n ≤ N := by exact Nat.le_refl _) :
    WP isa (near q w o) s fun t => (∃ m, Q m ∧ ∀ i < w, (look A t).w i = m.w i) ∧ Part W base s t :=
  WP.mono (near_stAW hA hs hw (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) h hW ho hz) fun _ h => h.1

theorem near_st {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} (hs : Scr s base 8192) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = base + 4096#64 → (∀ i < 495, m.w i = (look (base + 4096#64) s).w i) → m.e = (look (base + 4096#64) s).e → T (base + 4096#64) q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V (fun j => j < 450) m m') (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (near q) s fun t => (∃ m, Q m ∧ ∀ i < 495, (look (base + 4096#64) t).w i = m.w i) ∧ Part W base s t :=
  near_stA (A := base + 4096#64) rfl hs (show 495 + 1 < 512 by decide) (Nat.le_of_lt (by decide)) h hW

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

/-! ## Parts of a multiplication -/

theorem Part.of {W' : List (Nat × Nat)} {base : Addr} {rs : List Reg} {W : List (Nat × Nat)} {s t : State} (g : ∀ r, r ∉ rs → t.gpr r = s.gpr r) (hr : ∀ r ∈ rs, r ∈ tcombClob 9)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.sp = s.sp) (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, ∃ w' ∈ W', w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Part W' base s t :=
  ⟨fun r h => g r fun h' => h (hr r h'), rd, wr, sp, u.cover hW⟩

theorem sl9 {c : Cfg} (h9 : c.n ≤ 9) {i : Nat} (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 8 * c.n ≤ 4024 ∧ c.sl i + 72 ≤ 4024 := by
  have h := Nat.mul_le_mul h9 (Nat.le_of_lt_succ hi)
  rw [sl_eq c i ht, Nat.mul_assoc]
  omega

/-- The slots end before byte `64 + 360 n`. -/
theorem sl_last {c : Cfg} {i : Nat} (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 8 * c.n ≤ 64 + 360 * c.n := by
  have h := Nat.mul_le_mul_left c.n (Nat.le_of_lt_succ hi)
  rw [sl_eq c i ht, Nat.mul_assoc]
  omega

theorem mulW_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    ∀ w ∈ mulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by have := sl9 h9 hi hl.2.2.2.2; show _ ≤ 4096; omega)
  · exact apart_slW (i := i) (l := [RX, RY, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem mulWN_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {N o i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) (ho : 64 + 360 * c.n ≤ o := by omega) :
    ∀ w ∈ mulWN c N o, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by have := sl_last (c := c) hi hl.2.2.2.2; show _ ≤ o; omega)
  · exact apart_slW (i := i) (l := [RX, RY, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem Part.svN {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {N o : Nat} {base : Addr} {s t : State} (h : Part (mulWN c N o) base s t) (hs : Scr s base (size c)) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) (ho : 64 + 360 * c.n ≤ o := by omega) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulWN_apart hc h9 hi hl ho)

theorem Part.sv {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {base : Addr} {s t : State} (h : Part (mulW c) base s t) (hs : Scr s base (size c)) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulW_apart hc h9 hi hl)

/-- The area's words that a part keeps. -/
theorem look_keepA {base : Addr} {o : Nat} {W : List (Nat × Nat)} {s t : State} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (u : Unch base W s.mem t.mem) {i : Nat} (hi : i < A.n)
    (hW : ∀ w ∈ W, o + 8 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o + 8 * i) (ho : o < 6144 := by decide) : (look A t).w i = (look A s).w i := by
  have := A.hi
  rw [look_wA _ _ hA hi, look_wA _ _ hA hi]; exact u.word hW (by omega)

theorem mulWN_fixed {c : Cfg} (hc : CfgOk c) (N : Nat) {o : Nat} (ho : 64 + 360 * c.n ≤ o := by omega) : FixedOk c (mulWN c N o) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (Nat.le_of_add_right_le (Nat.le_trans (sl_last (by decide) (by decide)) ho))
  · exact ((fixedOk_slW (l := [RX, RY, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

theorem mulW_fixed {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) : FixedOk c (mulW c) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (Nat.le_trans (Nat.le_of_add_right_le (sl9 h9 (by decide) (by decide)).2) (by decide))
  · exact ((fixedOk_slW (l := [RX, RY, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

end VG.Proof.Ecdh.AArch64.Area
