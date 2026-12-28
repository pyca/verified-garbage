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

/-- An area at byte `o` of a working space of `N` bytes, past P-521's numbered slots. -/
structure InWork (N o : Nat) (A : Area) : Prop where
  lo : 3304 ≤ o
  al : o % 8 = 0
  hi : o + 8 * A.n ≤ N

instance : Full Impl.Ecdsa.AArch64.p521 := ⟨rfl⟩

theorem inWork_half {c : Cfg} [Full c] (base : Addr) : InWork (size c) 4096 (base + 4096#64 : Addr) :=
  ⟨by decide, by decide, by rw [Full.size]; exact Nat.le_refl 8192⟩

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

/-- A number from byte `a` copied to slot `n`. -/
theorem cp_okL {W : List (Nat × Nat)} {base : Addr} {s : State} {N : Nat} (hs : Scr s base N) {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (hal : o % 8 = 0) (hN : o + 8 * A.n ≤ N)
    (ho : o < 6144) {n a : Nat} (hn : 9 * n + 9 ≤ A.n) (ha : a + 72 ≤ N) (ha8 : a % 8 = 0) (hd : at_ n o ≤ a ∨ a + 72 ≤ at_ n o) (hW : (o, 8 * A.n) ∈ W) :
    WP isa (.block (copy 9 (at_ n o) a)) s fun t => wnum ((look A t).sl n) = wordsVal s.mem base a 9 ∧ Part W base s t ∧
      (∀ j < A.n, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look A t).w j = (look A s).w j) ∧ Unch base [(at_ n o, 72)] s.mem t.mem := by
  have := A.le
  refine WP.mono (Weierstrass.AArch64.copy_ok 9 hs (o := at_ n o) (a := a) (by simp only [at_]; omega) ha (by simp only [at_]; omega) ha8 hd) fun t ⟨v, k, u⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp u.unch fun w hw => ⟨_, hW, ?_⟩, fun j hj h => look_keepA hA u.unch hj (fun w hw => ?_) ho, u.unch⟩
  · rw [look_slA _ _ hA hn, v]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

/-- A number copied to slot `n`. -/
theorem cp_okA {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base (size c)) {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (ho : InWork (size c) o A)
    {n i : Nat} (hn : 9 * n + 9 ≤ A.n) (hi : i < 45) (ht : i ≠ TMP) (hW : (o, 8 * A.n) ∈ W) :
    WP isa (.block (copy 9 (at_ n o) (c.sl i))) s fun t => wnum ((look A t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < A.n, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look A t).w j = (look A s).w j := by
  have h := sl_last (c := c) hi ht
  have h1 := ho.lo
  have h3 := ho.hi
  have h4 := size_le c
  rw [h9] at h
  have := A.le
  rw [sv, h9]
  exact WP.mono (cp_okL (W := W) hs hA ho.al h3 (by omega) hn (a := c.sl i) (by omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega)) hW)
    fun t ⟨v, k, w, _⟩ => ⟨v, k, w⟩

theorem cp_ok {W : List (Nat × Nat)} {c : Cfg} [Full c] (h9 : c.n = 9) {base : Addr} {s : State} (hs : Scr s base (size c)) {n i : Nat} (hn : n < 56) (hi : i < 45) (ht : i ≠ TMP) (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 9 (at_ n) (c.sl i))) s fun t => wnum ((look (base + 4096#64) t).sl n) = sv c base s i ∧ Part W base s t ∧
      ∀ j < 512, (j < 9 * n ∨ 9 * n + 9 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j :=
  cp_okA h9 hs (A := base + 4096#64) rfl (inWork_half base) (by show _ ≤ 512; omega) hi ht hW

theorem sl_w {m m' : M} {n o : Nat} (h : Sm m' n m o) : wnum (m'.sl n) = wnum (m.sl o) := wnum_congr fun i hi => congrArg BitVec.toNat (h i hi)

/-- The sum of two slots' numbers. -/
theorem two_okL {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base (size c))
    {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (h2 : o % 8 = 0) (h3 : o + 8 * A.n ≤ size c) {n i : Nat} (hn : 9 * n + 18 ≤ A.n) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
    (h : Two c.C (look A s) n x) (hW : (c.sl i, 8 * c.n) ∈ W) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n o) (at_ (n + 1) o))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hi' := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
  have hb := sl_last (c := c) hi'.1 hi'.2
  have h4 := size_cases c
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

theorem two_okA {W : List (Nat × Nat)} {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base (size c))
    {o : Nat} {A : Area} (hA : A.base = base + BitVec.ofNat 64 o) (ho : InWork (size c) o A) {n i : Nat} (hn : 9 * n + 18 ≤ A.n) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
    (h : Two c.C (look A s) n x) (hW : (c.sl i, 8 * c.n) ∈ W) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (c.sl i) (at_ n o) (at_ (n + 1) o))) s fun t => (sv c base t i < c.C.p ∧ tmv c.C c.n base t (c.sl i) = x) ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem :=
  two_okL h9 H hp hs hA ho.al ho.hi hn hi h hW

theorem two_ok {W : List (Nat × Nat)} {c : Cfg} [Full c] (h9 : c.n = 9) (H : Crv c.C) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {base : Addr} {s : State} (hs : Scr s base (size c)) {n i : Nat} (hn : n + 1 < 56) (hi : i ∈ [RX, RY, RZ]) {x : Fe c.C}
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

/-- What the table needs of its inversion, on an area at byte `o`: `Z^(p-2)`, with the area's words from slot 20 kept. -/
def InvertOk (c : Cfg) (base : Addr) (g : Reg → BitVec 64) (W : List (Nat × Nat)) (A : Area) (inv : Prog isa) : Prop :=
  ∀ {s : State}, Scr s base (size c) → Fixed c base g s.mem → sv c base s RZ < c.C.p → WP isa inv s fun t =>
    Part W base s t ∧ tmv c.C c.n base t (c.sl ACC) = tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2) ∧ ∀ j < A.n, 180 ≤ j → (look A t).w j = (look A s).w j

/-- The table's `L` sums, from a point, and the inverse of the last one, on an area of `A.n` words whose registers are
kept at word `w`. -/
theorem tableA_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) {o : Nat} {W : List (Nat × Nat)}
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {A : Wide} (hA : A.base = base + BitVec.ofNat 64 o)
    (hal : o % 8 = 0) (ho : o < 6144) (h3 : o + 8 * A.n ≤ size c) (hW : (o, 8 * A.n) ∈ W) (hWF : FixedOk c W)
    (hRZ : ∃ w ∈ W, w.1 ≤ c.sl RZ ∧ c.sl RZ + 72 ≤ w.1 + w.2) (hZ : c.sl RZ + 72 ≤ o + 1440)
    (hsep : ∀ i ∈ [PX, PY, ACC], at_ 18 o ≤ c.sl i ∨ c.sl i + 72 ≤ at_ 16 o)
    {L w : Nat} (hL : 2 ≤ L ∧ L ≤ 16) (hLn : 9 * (35 + 2 * L) ≤ A.n) (hw2 : w + 2 < A.n) (hB : 315 + 18 * L ≤ w)
    {g : Reg → BitVec 64} {inv : Prog isa} (hI : InvertOk c base g W A inv)
    (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (table c L w o inv) s fun t => Part W base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look A t) 16 = w * R55 c.C ∧ Half L P f (look A t) := by
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  have v9 (t : State) (i : Nat) : wordsVal t.mem base (c.sl i) 9 = sv c base t i := by rw [sv, h9]
  have := A.le
  have h4 := size_cases c
  have b (i : Nat) (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 72 ≤ size c := by have h := sl_last (c := c) hi ht; rw [h9] at h; omega
  have sPX := hsep PX (by simp)
  have sPY := hsep PY (by simp)
  have sA := hsep ACC (by simp)
  simp only [at_] at sPX sPY sA
  rw [table]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_okL (W := W) hs hA hal h3 ho (n := 16) (a := c.sl PX) (by omega) (b _ (by decide) (by decide)) (sl_mod8 c _) (by simp only [at_]; omega) hW) fun s1 ⟨v1, k1, w1, u1⟩ =>
    WP.mono (cp_okL (W := W) (k1.scr hs) hA hal h3 ho (n := 17) (a := c.sl PY) (by omega) (b _ (by decide) (by decide)) (sl_mod8 c _) (by simp only [at_]; omega) hW) fun s2 ⟨v2, k2, w2, _⟩ => ?_))
  have v1 := (sl_w (n := 16) (o := 16) fun i hi => w2 _ (by omega) (by omega)).trans v1
  rw [u1.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; simp only [at_]; omega) (by have := b PY (by decide) (by decide); omega)] at v2
  rw [v9] at v1 v2
  have q2 := k1.trans k2
  refine WP.seq (WP.mono (near_stA (W := W) (V := lpV) (Q := fun m => ∃ f, f ≠ 0 ∧ Two c.C m 16 f ∧ Half L P f m) hA (q2.scr hs) (Nat.lt_of_succ_lt hw2) hB (fun m hx hm _ =>
    T.mono (tfwdL_ok H hP hP0 hL hLn hx
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 16) (o := 16) fun i hi => hm _ (by omega)).trans v1)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PX)))
      (((congrArg (Fin.ofNat c.C.p) ((sl_w (n := 17) (o := 17) fun i hi => hm _ (by omega)).trans v2)).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s PY))) hj) fun m' h => ⟨?_, h.ln1, ?_⟩) hW ho h3)
    fun s3 ⟨⟨m, ⟨f, hf, f3, t3⟩, g3⟩, k3⟩ => ?_)
  · obtain ⟨f, h1, h2, h3⟩ := h.f
    exact ⟨f, h1, h2, h3, h.tb, h.e0⟩
  · exact (Kv.refl _ _ _ _).trans h.fr (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega
  have f3 := f3.sm (fun i hi => g3 _ (by omega)) (fun i hi => g3 _ (by omega))
  have t3 := t3.sm (by omega) fun n h1 h2 i hi => g3 _ (by omega)
  have q3 := q2.trans k3
  -- Its inversion.
  refine WP.seq (WP.mono (two_okL (W := [(c.sl RZ, 8 * c.n)]) h9 H hp (q3.scr hs) hA hal h3 (n := 16) (by omega) (by simp) f3 (List.mem_singleton_self _)) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  have q4 := q3.trans (Part.of (W' := W) k4.gpr (fun _ h => h) k4.rd k4.wr k4.sp k4.mem fun w hw => by
    obtain ⟨w', h1, h2, h5⟩ := hRZ
    exact ⟨w', h1, by rw [List.mem_singleton.mp hw]; exact h2, by rw [List.mem_singleton.mp hw, h9]; exact h5⟩)
  refine WP.seq (WP.mono (hI (q4.scr hs) (F.unch hc.n10 hs.nowrap hWF q4.mem) l4) fun s5 ⟨k5, v5, w5⟩ => ?_)
  have q5 := q4.trans k5
  have hi : tmv c.C c.n base s5 (c.sl ACC) * f = 1 := by
    rw [← v4]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s4 (c.sl RZ) ≠ 0 from v4 ▸ hf)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v5).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  refine WP.mono (cp_okL (W := W) (q5.scr hs) hA hal h3 ho (n := 16) (a := c.sl ACC) (by omega) (b _ (by decide) (by decide)) (sl_mod8 c _) (by simp only [at_]; omega) hW) fun s6 ⟨v6, k6, w6, _⟩ => ⟨q5.trans k6, _, f, hi, ?_, t3.sm (by omega) fun n h1 h2 i hi => ?_⟩
  · rw [v9] at v6
    exact ((congrArg (Fin.ofNat c.C.p) v6).trans (wv_toM H _)).trans (congrArg (· * R55 c.C) (t9 s5 ACC))
  · refine (w6 _ (by omega) (by omega)).trans ((w5 _ (by omega) (by omega)).trans (look_keepA hA u4 (by omega) (fun w h => ?_) (by omega)))
    rw [List.mem_singleton.mp h]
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

/-- `tableA_ok`, for a table of eight sums in the second half of the working space. -/
theorem table_ok {c : Cfg} [Full c] (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 + 8 * 180)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (table c) s fun t => Part (mulW c) base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look (base + 4096#64) t) 16 = w * R55 c.C ∧ Half 8 P f (look (base + 4096#64) t) := by
  have hZ := fun (i : Nat) (h : i < 45) (ht : i ≠ TMP) => (sl9 (Nat.le_of_eq h9) (c := c) h ht).2
  exact tableA_ok hc.toBaseCfgOk h9 hp H hs (A := base + 4096#64) rfl (by decide) (by decide) (by rw [Full.size]; exact Nat.le_refl 8192) (by simp [mulW]) (mulW_fixed hc (Nat.le_of_eq h9))
    ⟨(c.sl RZ, 8 * c.n), by simp [mulW], Nat.le_refl _, by rw [h9]⟩ (by have := hZ RZ (by decide) (by decide); omega)
    (fun i hi => .inr (by have := hZ i (by revert i; decide) (by revert i; decide); simp only [at_]; omega))
    (show 2 ≤ 8 ∧ 8 ≤ 16 by decide) (show 9 * (35 + 2 * 8) ≤ 512 by decide)
    (show 495 + 2 < 512 by decide) (show 315 + 18 * 8 ≤ 495 by decide)
    (fun {s} hs F l => WP.mono (pPow_ok hc.toBaseCfgOk hs (modP_of hc.toBaseCfgOk F.mp) l) fun t ⟨K, U, _, v⟩ =>
      ⟨Part.of K.gpr (by rw [h9]; decide) K.rd K.wr K.sp U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩, v,
        fun j hj h => look_keepA (A := base + 4096#64) rfl U hj fun w h' => .inr (by have := hw w h'; omega)⟩)
    F hP hP0 hj

end VG.Proof.Ecdh.AArch64.P521.Window

/-- The curve meets what the limbs' proofs need. -/
theorem VG.Proof.Ecdh.AArch64.P521.crv (hL : VG.Proof.Weierstrass.Law VG.Spec.P521.curve) (hO : VG.Proof.Weierstrass.PrimeOrder VG.Spec.P521.curve)
    (h3 : VG.Proof.Weierstrass.AM3 VG.Spec.P521.curve) : VG.Proof.Fe58.AArch64.Crv VG.Spec.P521.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
