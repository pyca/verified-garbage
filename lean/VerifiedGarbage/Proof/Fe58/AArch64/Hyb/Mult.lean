module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Fun
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore

/-!
# The multiplication

`multH`, from its functions: five doublings and an addition for each digit, whose doublings change the accumulator's sign an
odd number of times and whose addition changes it back.
-/

-- separate module: the loop, apart from the kernel's checks of the straight-line code
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Hyb VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass VG.Proof.Weierstrass Lean.Grind

variable {b : Wide} {C : Curve}

/-! ## The frames -/

theorem Kw.of {rs : List Reg} {vs : List VReg} {W : Nat → Prop} {m m' : M} (k : Kv rs vs W m m') (wr : List (Nat × Nat))
    (h : (rs.all (fun r => inR wr (rk r)) && vs.all fun r => inR wr (vk r)) = true) (hW : ∀ i, W i → i < 4096 ∧ inR wr i = true) : Kw wr m m' := by
  rw [Bool.and_eq_true] at h
  refine ⟨fun r hr => k.g r fun c => ?_, fun r hr => k.v r fun c => ?_, fun i hi => k.w i fun c => ?_⟩
  · exact Bool.false_ne_true (hr.symm.trans (List.all_eq_true.mp h.1 r c))
  · exact Bool.false_ne_true (hr.symm.trans (List.all_eq_true.mp h.2 r c))
  · obtain ⟨h1, h2⟩ := hW i c
    rcases hi with hi | hi
    · omega
    · exact Bool.false_ne_true (hi.symm.trans h2)

theorem in_1 {l h k : Nat} {t : List (Nat × Nat)} (a : l ≤ k ∧ k < h) : inR ((l, h) :: t) k = true :=
  List.any_eq_true.mpr ⟨(l, h), .head _, (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le a.1, Nat.ble_eq_true_of_le a.2⟩⟩

/-- What the loop writes. -/
def lpR : List (Nat × Nat) := [(0, 56), (59, 60), (62, 226), (256, 308), (4096, 4114), (4128, 4150), (4201, 4228), (4230, 4231)]
/-- What the multiplication does. -/
def mlR : List (Nat × Nat) := [(0, 308), (4096, 4116), (4128, 4160), (4201, 4228), (4230, 4231)]

theorem Kw.kv {m m' : M} (k : Kw mlR m m') : Kv tR lpW mlW m m' := by
  refine ⟨fun r hr => k.g r ?_, fun r hr => k.v r ?_, fun i hi => ?_⟩
  · cases r <;> first | rfl | exact absurd (by decide) hr
  · cases r <;> first | rfl | exact absurd (by decide) hr
  · by_cases h4 : 4096 ≤ i
    · exact k.w i (.inl h4)
    · refine k.w i (.inr (Bool.eq_false_iff.mpr fun e => hi ?_))
      have := below_ok (n := 308) (by decide) e (by omega)
      unfold mlW
      omega

theorem setV_v (m : M) (r : VReg) (x : BitVec 128) : (m.setV r x).v r = x := ite_eq_left rfl
theorem kw_setV (m : M) (r : VReg) (x : BitVec 128) : Kw [(vk r, vk r + 2)] m (m.setV r x) :=
  ⟨fun _ _ => rfl, fun q hq => ite_eq_right fun e => by subst e; exact absurd (hq.symm.trans (by simp [inR])) Bool.false_ne_true, fun _ _ => rfl⟩

/-- The high half of `r`. -/
def _root_.VG.Proof.Fe58.AArch64.M.hi (m : M) (r : VReg) : BitVec 64 := (m.v r).extractLsb' (64 * 1) 64

theorem Kw.hi {wr : List (Nat × Nat)} {m m' : M} (k : Kw wr m m') {r : VReg} (h : inR wr (vk r) = false) : m'.hi r = m.hi r :=
  congrArg (BitVec.extractLsb' (64 * 1) 64) (k.v r h)

theorem hi_set (m : M) (d : VReg) (x : BitVec 64) : (m.setV d (setLane (m.v d) 64 1 x)).hi d = x := by
  unfold Fe58.AArch64.M.hi
  rw [setV_v]
  exact (extract_setLane64 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)

/-- The high half of `r` into that of `d`, through `T0`. -/
theorem hi_ok (m : M) (r d : VReg) {l : List Instr} {Q : M → Prop}
    (h : ∀ m', m'.hi d = m.hi r → Kw [(4216, 4217), (vk d, vk d + 2)] m m' → T b (.block l) m' Q) :
    T b (.block (([.umov .x T0 r 1, .vop (.ins .d2 d 1 T0)] : List Instr) ++ l)) m Q := by
  have k1 := kw_set m T0 (m.hi r)
  have g1 := set_g m T0 (m.hi r)
  refine T.cons (m' := m.set T0 (m.hi r)) rfl ?_
  generalize m.set T0 (m.hi r) = m1 at *
  refine T.cons (ins_ex (by decide)) (h _ ((hi_set m1 d _).trans g1) ?_)
  exact k1.trans (kw_setV m1 d _)

/-! ## The next digit -/

/-- The words and registers of the digit's code. -/
def pkw : List (Nat × Nat) := [(117, 144), (4096, 4112), (4128, 4146), (4201, 4218), (4219, 4228), (4230, 4231)]

/-- The next digit's entry in slots 13 and 14. -/
structure PickH (b : Area) (C : Curve) (m m' : M) : Prop where
  bx : ∀ i < 9, m'.sl 13 i < 2 ^ 59
  by' : ∀ i < 9, m'.sl 14 i < 2 ^ 60
  x : ev C.p m' 13 = ev C.p m (35 + 2 * OddWin.ix (m.sl 15 8 / 2 ^ 59))
  y : ev C.p m' 14 = if 16 ≤ m.sl 15 8 / 2 ^ 59 then ev C.p m (36 + 2 * OddWin.ix (m.sl 15 8 / 2 ^ 59)) else - ev C.p m (36 + 2 * OddWin.ix (m.sl 15 8 / 2 ^ 59))
  k : wnum (m'.sl 15) + m.sl 15 8 / 2 ^ 59 * (2 ^ 64) ^ 9 = wnum (m.sl 15) * 32
  fr : Kw pkw m m'

theorem pickH_ok (H : Crv C) {m : M} (c : m.g .x0 = b.base) (hb : 603 ≤ b.n) (ht : Te m 15) : T b Hyb.pickF m (PickH b C m) := by
  refine callH fun m1 k1 _ => ?_
  have he : m.sl 15 8 / 2 ^ 59 < 32 := by
    have : m.sl 15 8 < 2 ^ 64 := (m.w (9 * 15 + 8)).isLt
    omega
  have hi : OddWin.ix (m.sl 15 8 / 2 ^ 59) < 16 := by unfold OddWin.ix; split <;> omega
  simp only [List.append_assoc]
  have s1 (n : Nat) (hn : 15 ≤ n) (h' : n < 74) : m1.sl n = m.sl n := funext fun i => by
    show (m1.w _).toNat = (m.w _).toNat
    rw [k1.w]
    by_cases h4 : 4096 ≤ 9 * n + i
    · exact .inl h4
    · refine .inr (Bool.eq_false_iff.mpr fun e => ?_)
      have := below_ok (n := 0) (by decide) e (by omega)
      omega
  refine T.app (T.mono (digit_ok ((k1.g _ (by decide)).trans c)) fun m2 ⟨b2, d2, q2, k2⟩ => ?_)
  rw [s1 15 (by decide) (by decide)] at b2 d2 q2
  generalize hE : m.sl 15 8 / 2 ^ 59 = e at *
  have x2 : m2.g .x0 = b.base := by rw [k2.g _ (by decide), k1.g _ (by decide), c]
  refine T.app (T.mono (select_ok x2 hb hi d2) fun m3 ⟨a3, c3, k3⟩ => ?_)
  have sm (n : Nat) (hn : 35 ≤ n) : Sm m2 n m n := (k2.sm fun i hi => by simp only [slW]; omega).trans (k1.sm' (by decide) hn)
  have a3 := a3.trans (sm _ (by omega))
  have c3 := c3.trans (sm _ (by omega))
  refine T.mono (neg_ok H ((k3.g _ (by decide)).trans x2) (e := e / 2) (by omega) ((k3.g _ (by decide)).trans b2) (c3.lt (ht _ (by omega) (by omega)))) fun m4 ⟨a4, c4, k4⟩ =>
    ⟨(k4.g _ (by decide)).trans ((k3.g _ (by decide)).trans (k2.g _ (by decide))), ?_⟩
  have t3 : Sm m4 13 m (35 + 2 * OddWin.ix e) := (k4.sm fun i hi => by simp only [slW]; omega).trans a3
  have w2 := Kw.of k2 pkw (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  have w3 := Kw.of k3 pkw (by decide) fun i hi => ⟨by simp only [entW] at hi; omega, in_1 (by simp only [entW] at hi; omega)⟩
  have w4 := Kw.of (k4.kv []) pkw (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  refine ⟨t3.lt (ht _ (by omega) (by omega)), a4, by rw [hE]; exact t3.ev, ?_, ?_, (((k1.trans w2).trans w3).trans w4).mono (by decide)⟩
  · rw [hE, c4, c3.ev]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [hE, ← q2]
    have t : Sm m4 15 m2 15 := (k4.sm fun i hi => by simp only [slW]; omega).trans (k3.sm fun i hi => by simp only [entW]; omega)
    exact congrArg (· + _) (wnum_congr fun i hi => congrArg BitVec.toNat (t i hi))

/-! ## The loop -/

/-- With `j` digits left, after `m₀`. -/
structure LH (b : Area) (P : Point C) (k : Nat) (V : Prop) (m₀ : M) (j : Nat) (m : M) : Prop where
  t : Tbl b 16 P m
  n : m.hi .v8 = BitVec.ofNat 64 j
  K : Cst C m
  le : j ≤ 104
  a : Jv C true m V (mul (OddWin.oS 105 k j) P)
  d : V → wnum (m.sl 15) = k * (2 ^ 55 * 32 ^ (104 - j)) % (2 ^ 64) ^ 9
  fr : Kw lpR m₀ m

theorem Tbl.keep {P : Point C} {m m' : M} (t : Tbl b 16 P m) {wr : List (Nat × Nat)} (k : Kw wr m m') (h : (below 315 wr && !inR wr 4200) = true) : Tbl b 16 P m' := by
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨⟨(k.g .x0 h.2).trans t.cx.x0⟩, fun n h1 h2 => (k.sm' h.1 h1).lt (t.tb n h1 h2), fun i hi => ?_⟩
  unfold Ent
  rw [(k.sm' h.1 (by omega)).ev, (k.sm' h.1 (by omega)).ev]
  exact t.e i hi

theorem five {P : Point C} (H : Crv C) (hP : onCurve C P = true) {m : M} (hp : ∀ x ∈ dptr, m.g x.1 = b.base + BitVec.ofNat 64 x.2) (K : Cst C m) {V : Prop} {k : Nat}
    (J : Jv C true m V (mul k P)) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m', Jv C false m' V (mul (32 * k) P) → Kw (cwr ++ dblR) m m' → Cst C m' → m'.g .x0 = b.base → T b q m' Q) :
    T b (.seq dblF (.seq dblF (.seq dblF (.seq dblF (.seq dblF q))))) m Q := by
  refine T.seq (T.mono (dblF_ok H hP hp K J) fun m1 ⟨J, k1, K, hp⟩ => ?_)
  refine T.seq (T.mono (dblF_ok H hP hp K J) fun m2 ⟨J, k2, K, hp⟩ => ?_)
  refine T.seq (T.mono (dblF_ok H hP hp K J) fun m3 ⟨J, k3, K, hp⟩ => ?_)
  refine T.seq (T.mono (dblF_ok H hP hp K J) fun m4 ⟨J, k4, K, hp⟩ => ?_)
  refine T.seq (T.mono (dblF_ok H hP hp K J) fun m5 ⟨J, k5, K, hp⟩ => ?_)
  rw [show 2 * (2 * (2 * (2 * (2 * k)))) = 32 * k by omega] at J
  exact h m5 J ((((k1.trans k2).trans k3).trans k4).trans k5 |>.mono (by decide)) K ((hp _ (.head _)).trans (BitVec.add_zero _))

theorem lim_le {m : M} {n k : Nat} (h : ∀ i < 9, m.sl n i < k * 2 ^ 50) : ∀ i < 9, m.sl n i ≤ k * 2 ^ 50 := fun i hi => Nat.le_of_lt (h i hi)

/-- The loop's count. -/
theorem count_ok {m : M} {k : Nat} (h : m.hi .v8 = BitVec.ofNat 64 (k + 1)) (hk : k < 2 ^ 16) :
    T b (.block [.umov .x T0 .v8 1, .subImm .x T0 T0 1, .vop (.ins .d2 .v8 1 T0)]) m fun m' =>
      m'.hi .v8 = BitVec.ofNat 64 k ∧ (m'.g T0 = 0 ↔ k = 0) ∧ Kw [(4216, 4217), (4112, 4114)] m m' := by
  have e : m.hi .v8 - 1#64 = BitVec.ofNat 64 k := by
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have k1 := kw_set m T0 (m.hi .v8)
  refine T.cons (m' := m.set T0 (m.hi .v8)) rfl ?_
  have g1 := set_g m T0 (m.hi .v8)
  generalize m.set T0 (m.hi .v8) = m1 at *
  have k2 := kw_set m1 T0 (BitVec.ofNat 64 k)
  have g2 := set_g m1 T0 (BitVec.ofNat 64 k)
  refine T.cons (m' := m1.set T0 (BitVec.ofNat 64 k)) (by simp only [ex, show 1 < 4096 by decide, ite_true]; rw [g1, ← e]) ?_
  generalize m1.set T0 (BitVec.ofNat 64 k) = m2 at *
  refine T.cons (ins_ex (by decide)) (T.nil ⟨(hi_set m2 .v8 _).trans g2, ?_, ?_⟩)
  · refine Iff.trans (show m2.g T0 = 0 ↔ _ from Iff.rfl) ?_
    rw [g2]
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have : k % 2 ^ 64 = 0 := by simpa using congrArg BitVec.toNat h
    omega
  · exact ((k1.trans k2).trans (kw_setV m2 .v8 _)).mono (by decide)

theorem bodyH_ok (H : Crv C) (hp : C.p = Pr) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hb : 603 ≤ b.n) {k : Nat} {V : Prop} (hk : V → k % 2 = 1 ∧ k < C.n)
    {m₀ m : M} {j : Nat} (I : LH b P k V m₀ (j + 1) m) : T b bodyH m fun m' => LH b P k V m₀ j m' ∧ (m'.g T0 = 0 ↔ j = 0) := by
  have hj := I.le
  refine T.seq (T.mono (bases_ok I.t.cx.x0) fun m1 ⟨p1, k1⟩ => ?_)
  have J1 : Jv C true m1 V (mul (OddWin.oS 105 k (j + 1)) P) := by
    obtain ⟨x, y, z, S, h⟩ := I.a
    exact ⟨x, y, z, S.keep k1 (by decide), h⟩
  refine five H hP p1 (I.K.keep k1 (by decide)) J1 fun m2 J2 k2 K2 p2 => ?_
  have w2 := k1.trans k2
  have t2 := Tbl.keep I.t w2 (by decide)
  refine T.seq (T.mono (pickH_ok H p2 hb t2.tb) fun m3 p => ?_)
  have k3 := p.fr
  have p3 := (k3.g .x0 (by decide)).trans p2
  obtain ⟨x, y, z, S, h2⟩ := J2
  refine T.seq (T.mono (maddF_ok p3 (K2.keep k3 (by decide)) (S.keep k3 (by decide)) (slot_to (by decide) (lim_le (k := 512) fun i hi => p.bx i hi))
    (slot_to (by decide) (lim_le (k := 1024) fun i hi => p.by' i hi))) fun m4 ⟨⟨x', y', z', S', q⟩, k4, K4, p4⟩ => ?_)
  have w4 := (w2.trans k3).trans k4
  refine T.mono (count_ok (k := j) ((w4.hi (r := .v8) (by decide)).trans I.n) (by omega)) fun m5 ⟨n5, z5, k5⟩ => ⟨?_, z5⟩
  have w5 := w4.trans k5
  have s15 : Sm m2 15 m 15 := w2.sm (by decide)
  have t15 : Sm m5 15 m3 15 := (k4.trans k5).sm (by decide)
  have hw : wnum (m3.sl 15) < (2 ^ 64) ^ 9 := wnum_lt fun i _ => (m3.w _).isLt
  have e15 : wnum (m2.sl 15) = wnum (m.sl 15) := wnum_congr fun i hi => congrArg BitVec.toNat (s15 i hi)
  have hq : m2.sl 15 8 / 2 ^ 59 = wnum (m.sl 15) * 32 / (2 ^ 64) ^ 9 ∧ wnum (m3.sl 15) = wnum (m.sl 15) * 32 % (2 ^ 64) ^ 9 := by
    rw [← e15, ← p.k]
    generalize (2 ^ 64) ^ 9 = R at hw
    exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]⟩
  refine ⟨Tbl.keep I.t w5 (by decide), n5, K4.keep k5 (by decide), by omega, ⟨x', y', z', S'.keep k5 (by decide), fun hv => ?_⟩, fun hv => ?_, (I.fr.trans w5).mono (by decide)⟩
  · obtain ⟨hk1, hk2⟩ := hk hv
    have w := win_bits (k := k) (j := j + 1) (by omega) hj (R := (2 ^ 64) ^ 9) rfl
    have hd := I.d hv
    have hoe : m2.sl 15 8 / 2 ^ 59 = OddWin.oe 105 k j := by rw [hq.1, hd, w.1, OddWin.oe_bits hk1 (by omega)]; rfl
    have px := p.x
    have py := p.y
    rw [hoe] at px py
    have hix : OddWin.ix (OddWin.oe 105 k j) < 16 := by have := OddWin.oe_lt 105 k j; unfold OddWin.ix; split <;> omega
    have hE := t2.e _ hix
    unfold Ent at hE
    rw [← px] at hE
    have hE := OddWin.ent_pt py hE
    obtain ⟨q0, q1, -⟩ := OddWin.loop_noexc (J := 105) (j := j) H.law H.ord hP hP0 H.n2 H.n5 H.n1 hk1 hk2 (by omega)
    have := Jv.add H hp (H.law.onCurve_mul hP _) (OddWin.onCurve_oddPt H.law hP 105 k j) q0 q1 (h2 hv) hE q
    rw [OddWin.win_add H.law hP hk1 (by omega)] at this
    exact this
  · rw [wnum_congr fun i hi => congrArg BitVec.toNat (t15 i hi), hq.2, I.d hv]
    exact (win_bits (k := k) (j := j + 1) (by omega) hj (R := (2 ^ 64) ^ 9) rfl).2

/-! ## The whole -/

theorem lims_ok {pre s : Sp} {wr : List (Nat × Nat)} {c : List Instr} (h : chk [pre] [(.x0, 0, 0)] [(0, 350)] wr c [⟨s, .w 1 0 id, .c 1024 1 0 .nil⟩] = true)
    (o : (below 350 ((0, 350) :: wr) && wr.all fun x => Nat.ble x.2 4299) = true) {m : M} (h0 : m.g .x0 = b.base) {x : Fe C} (hx : Hf C m pre x) :
    T b (.block c) m fun m' => Hf C m' s x ∧ Kw wr m m' := by
  refine T.mono (chk_T (n := 350) (ptr := [(.x0, 0)]) (Nat.le_trans (by decide) b.wide) h o (fun a ha => ?_) [x] rfl hx) fun m' ⟨h1, k⟩ => ⟨Hf.to h1 ?_, k⟩
  · rw [List.mem_singleton.mp ha]
    exact h0.trans (BitVec.add_zero _).symm
  · show (Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * x * 1 + 0 = x
    grind

abbrev lastS : List Step := [⟨7, .sc 3 6, none, .no⟩, ⟨4, .sc 3 4, some (.sc 1 5), .no⟩]

theorem multH_ok (H : Crv C) (hp : C.p = Pr) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hb : 603 ≤ b.n) {m : M} (t : Tbl b 16 P m) (hn : wnum (m.sl 19) = C.n) :
    T b multH m (Mul P (wnum (m.sl 18)) m) := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (digits_ok t.cx.x0 (k := 18) (n := 19) (by decide) (by decide) (.inr rfl) (by decide)) fun m1 ⟨q1, k1⟩ => ?_)
  rw [hn] at q1
  generalize wnum (m.sl 18) = K at *
  have v1 : m1.hi .v30 = m.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k1.v _)
  have k1 := Kw.of (k1.kv []) mlR (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  have p1 := (k1.g .x0 (by decide)).trans t.cx.x0
  refine hi_ok m1 .v30 .v9 fun m2 h2 k2 => ?_
  have h2 := h2.trans v1
  have p2 := (k2.g .x0 (by decide)).trans p1
  refine T.app (T.mono (consts_ok (C := C) p2) fun m3 ⟨K3, k3⟩ => ?_)
  have p3 := (k3.g .x0 (by decide)).trans p2
  refine T.app (T.mono (cp_ok p3 (n := 35) (o := 13) (by decide) (by decide)) fun m4 ⟨s4, k4⟩ => ?_)
  have k4 := Kw.of (k4.kv []) [(117, 135), (4201, 4228)] (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  have p4 := (k4.g .x0 (by decide)).trans p3
  refine T.app (T.mono (cp_ok p4 (n := 36) (o := 14) (by decide) (by decide)) fun m5 ⟨s5, k5⟩ => ?_)
  have s5' : Sm m5 13 m4 13 := k5.sm fun i hi => by simp only [slW]; omega
  have k5 := Kw.of (k5.kv []) [(117, 135), (4201, 4228)] (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  have p5 := (k5.g .x0 (by decide)).trans p4
  refine T.cons (m' := m5.set T0 104) rfl ?_
  have k6 := kw_set m5 T0 104
  have g6 := set_g m5 T0 104
  generalize m5.set T0 104 = m6 at *
  have p6 := (k6.g .x0 (by decide)).trans p5
  refine T.cons (ins_ex (by decide)) (T.nil ?_)
  have k7 := kw_setV m6 .v8 (setLane (m6.v .v8) 64 1 (m6.g T0))
  have h8 := (hi_set m6 .v8 (m6.g T0)).trans g6
  generalize m6.setV .v8 (setLane (m6.v .v8) 64 1 (m6.g T0)) = m7 at *
  have p7 := (k7.g .x0 (by decide)).trans p6
  have a7 := (((k3.trans k4).trans k5).trans k6).trans k7
  have b7 := (k1.trans k2).trans a7
  have t7 := Tbl.keep t b7 (by decide)
  have e13 : Sm m7 13 m 35 := ((k6.trans k7).sm (by decide)).trans (s5'.trans (s4.trans (((k1.trans k2).trans k3).sm' (by decide) (by decide))))
  have e14 : Sm m7 14 m 36 := ((k6.trans k7).sm (by decide)).trans (s5.trans ((((k1.trans k2).trans k3).trans k4).sm' (by decide) (by decide)))
  have K7 := (((K3.keep k4 (by decide)).keep k5 (by decide)).keep k6 (by decide)).keep k7 (by decide)
  refine T.seq (T.mono (init_ok p7 K7 (slot_to (by decide) (lim_le (k := 512) (e13.lt (t.tb 35 (by decide) (by decide)))))
    (slot_to (by decide) (lim_le (k := 1024) fun i hi => Nat.lt_trans (e14.lt (t.tb 36 (by decide) (by decide)) i hi) (by decide)))) fun m8 ⟨S, k8, K8, p8⟩ => ?_)
  have hK (hv : 1 ≤ K ∧ K < C.n) : OddWin.oddK C.n K % 2 = 1 ∧ OddWin.oddK C.n K < C.n := ⟨OddWin.oddK_odd H.n2 (by omega), (OddWin.oddK_lt hv.1 hv.2).2⟩
  have I0 : LH b P (OddWin.oddK C.n K) (1 ≤ K ∧ K < C.n) m8 (103 + 1) m8 := by
    refine ⟨Tbl.keep t7 k8 (by decide), (k8.hi (r := .v8) (by decide)).trans h8, K8, by decide, ⟨_, _, _, S, fun hv => ?_⟩, fun hv => ?_, Kw.refl _ _⟩
    · obtain ⟨h1, h2⟩ := hK hv
      rw [show (103 + 1 : Nat) = 105 - 1 from rfl, (OddWin.oe_top (J := 105) h1 (by decide) (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans h2 H.n4)) (by decide))).2, e13.ev, e14.ev]
      exact t.e 0 (by decide)
    · have h2 := Nat.lt_trans (hK hv).2 H.n4
      have a15 : Sm m8 15 m1 15 := ((k2.trans k3).trans ((k4.trans k5).trans ((k6.trans k7).trans k8))).sm (by decide)
      refine ((wnum_congr fun i hi => congrArg BitVec.toNat (a15 i hi)).trans (q1 hv.2 H.n4)).trans ?_
      rw [show 2 ^ 55 * 32 ^ (104 - (103 + 1)) = 2 ^ 55 by decide, Nat.mod_eq_of_lt]
      rw [show ((2 : Nat) ^ 64) ^ 9 = (2 ^ 64) ^ 8 * 2 ^ 9 * 2 ^ 55 by decide]
      exact Nat.mul_lt_mul_of_pos_right h2 (by decide)
  refine T.seq (T.mono (T.loop (LH b P (OddWin.oddK C.n K) (1 ≤ K ∧ K < C.n) m8) (fun i m' I => bodyH_ok H hp hP hP0 hb hK I) (fun _ h => h) I0) fun m9 I => ?_)
  obtain ⟨x, y, z, S, hI⟩ := I.a
  have k9 := I.fr
  have p9 := (k9.g .x0 (by decide)).trans p8
  have q9 : m9.hi .v9 = m.ln 1 := ((a7.trans (k8.trans k9)).hi (r := .v9) (by decide)).trans h2
  refine T.seq ?_
  refine hi_ok m9 .v9 .v30 fun m10 h10 k10 => ?_
  have h10 := h10.trans q9
  have p10 := (k10.g .x0 (by decide)).trans p9
  refine T.app (T.mono (lims_ok outX_chk (by decide) p10 (S.hx.keep k10 (by decide))) fun m11 ⟨h4, k11⟩ => ?_)
  have p11 := (k11.g .x0 (by decide)).trans p10
  refine T.app (T.mono (lims_ok outZ_chk (by decide) p11 ((S.hz.keep k10 (by decide)).keep k11 (by decide))) fun m12 ⟨h6, k12⟩ => ?_)
  have p12 := (k12.g .x0 (by decide)).trans p11
  have ⟨l4, e4⟩ := slot_of hp (by decide) (by decide) (h4.keep k12 (by decide))
  have ⟨l6, e6⟩ := slot_of hp (by decide) (by decide) h6
  refine T.mono (one_ok p12 (n := 5) (by decide)) fun m13 ⟨s13, k13⟩ => ?_
  have c4 : Sm m13 4 m12 4 := k13.sm fun i hi => by simp only [slW]; omega
  have c6 : Sm m13 6 m12 6 := k13.sm fun i hi => by simp only [slW]; omega
  have v13 : m13.v .v30 = m10.v .v30 := ((congrFun k13.v _).trans (k12.v _ (by decide))).trans (k11.v _ (by decide))
  have k13 := Kw.of (k13.kv []) [(45, 54), (4201, 4228)] (by decide) fun i hi => ⟨by simp only [slW] at hi; omega, in_1 (by simp only [slW] at hi; omega)⟩
  have p13 := (k13.g .x0 (by decide)).trans p12
  have e5 : ev C.p m13 5 = 1 := (congrArg (Fin.ofNat C.p) (num_congr s13)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl)
  rw [← c4.ev] at e4
  rw [← c6.ev] at e6
  have B : Bd accV m13 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact c4.lt fun i hi => Nat.lt_of_le_of_lt (l4 i hi) (by decide)
    · exact fun i hi => by rw [s13 i hi]; split <;> decide
    · exact c6.lt fun i hi => Nat.lt_of_le_of_lt (l6 i hi) (by decide)
  refine T.seq (T.mono (steps_ev H.z rfl lastS p13 B (by decide)) fun m14 ⟨b14, e14, k14⟩ => ?_)
  have v14 := (congrFun k14.v .v30).trans v13
  have kf := (Kw.trans (Kw.trans b7 k8) (Kw.trans k9 k10)).trans ((k11.trans k12).trans k13) |>.mono (wr' := mlR) (by decide)
  have p14 := (k14.g .x0 (by decide)).trans p13
  refine T.app (T.mono (words_ok p14 (n := 4) (o := 16) (by decide) (by decide)) fun m15 ⟨s15, k15⟩ => ?_)
  have p15 := (k15.g .x0 (by decide)).trans p14
  refine T.mono (words_ok p15 (n := 7) (o := 18) (by decide) (by decide)) fun m16 ⟨s16, k16⟩ => ?_
  have x15 := words_ev H (b14 4 (by decide)) s15
  have t7 : Sm m15 7 m14 7 := k15.sm fun i hi => by omega
  have x16 := words_ev H (t7.lt (b14 7 (by decide))) s16
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  have o3 : Fin.ofNat C.p 3 = 3 := rfl
  rw [t7.ev, e14 7 (by decide)] at x16
  rw [e14 4 (by decide)] at x15
  have z7 : evs (ev C.p m13) lastS 7 = 3 * z * (3 * z) := by
    simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, ite_true, o1, o3, e6]
    grind
  have z4 : evs (ev C.p m13) lastS 4 = 9 * x := by
    simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, ite_true, o1, o3, e4, e5]
    grind
  rw [z7] at x16
  rw [z4] at x15
  refine ⟨?_, ⟨_, 27 * y, _, x15.sm (k16.sm fun i hi => by omega) (k16.sm fun i hi => by omega), x16, fun h1 h2 => ?_⟩, ?_⟩
  · exact congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k16.v _).trans ((congrFun k15.v _).trans v14)) |>.trans h10
  · have := hI ⟨h1, h2⟩
    rw [OddWin.oS_zero (hK ⟨h1, h2⟩).1 (by decide)] at this
    exact this.rescale H.law (l := 3) (m := 1) (ne_3 hp) H.law.one_ne_zero (by grind) (by grind) (by grind)
  · have f1 := ((Kv.refl tR lpW mlW m).trans kf.kv (fun _ h => h) (fun _ h => h) fun _ h => h).trans (k14.kv []) (by decide) (by simp) fun j hj => by simp only [stW] at hj; simp only [mlW]; omega
    exact (f1.trans (k15.kv []) (by decide) (by simp) fun j hj => by simp only [mlW]; omega).trans (k16.kv []) (by decide) (by simp) fun j hj => by simp only [mlW]; omega

end VG.Proof.Fe58.AArch64.Hyb
