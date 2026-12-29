module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Mult
import VerifiedGarbage.Proof.Framework.AArch64.VecLow
import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Proof.Fe58.AArch64.Det
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Contract
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.VecLow
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.GetElem

/-! # P-521's key agreement: the area's parts that the inversion works in, kept elsewhere meanwhile (AArch64) -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- `n` bytes from byte `a` to byte `d`. -/
def Moved (base : Addr) (d a n : Nat) (m m' : Mem) : Prop :=
  (∀ i < n, m' (off base (d + i)) = m (off base (a + i))) ∧ Outside base d n m m'

theorem off_add (base : Addr) (d i : Nat) : off base d + BitVec.ofNat 64 i = off base (d + i) := by
  rw [off, off, Offset.add_add]

theorem moved16 {base : Addr} {d a : Nat} (m m₀ : Mem) (h : d + 16 ≤ 2 ^ 64) :
    (∀ i < 16, m.write (off base d) 16 (m₀.read (off base a) 16) (off base (d + i)) = m₀ (off base (a + i))) ∧
      Outside base d 16 m (m.write (off base d) 16 (m₀.read (off base a) 16)) := by
  refine ⟨fun i hi => ?_, fun x hx => Mem.write_apply ?_⟩
  · have e : (off base (d + i) - off base d).toNat = i := by rw [← off_add, Mem.sub_ofNat_toNat _ (by omega)]
    rw [Mem.write, e, ite_eq_left_of_eq_true _ _ (eq_true hi), Mem.extractLsb'_read _ _ hi, off_add]
  · rw [off, Offset.lt_iff x base (by omega)]
    simp only [ofs] at hx
    omega

/-- One pair. -/
theorem pair_ok {s : State} {base : Addr} {N d a i : Nat} (hs : Scr s base N) (h1 : s.gpr .x1 = off base a) (h2 : s.gpr .x2 = off base d)
    (hi : i < 32) (ha : a + 32 * i + 32 ≤ N) (hd : d + 32 * i + 32 ≤ N) (hx : d + 32 * i + 32 ≤ a + 32 * i ∨ a + 32 * i + 32 ≤ d + 32 * i) :
    WP isa (.block [.ldpq .v0 .v1 .x1 (32 * i), .stpq .v0 .v1 .x2 (32 * i)]) s fun t =>
      Moved base (d + 32 * i) (a + 32 * i) 32 s.mem t.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  have hn := hs.nowrap
  have r (o : Nat) (h : o + 16 ≤ N) : InRegions s.wr (off base o) 16 := ⟨_, hs.wr, hs.contains h (by decide)⟩
  have r' (o : Nat) (h : o + 16 ≤ N) : InRegions (s.rd ++ s.wr) (off base o) 16 :=
    ⟨_, List.mem_append_right _ hs.wr, hs.contains h (by decide)⟩
  have o16 : (16 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have c1 : 32 * i % 16 = 0 := by omega
  have c2 : 32 * i ≤ 1008 := by omega
  apply WP.of_runBlock
  simp only [runBlock_cons, runBlock_nil, runStep_some, reduceExec, State.load, State.store, h1, h2, o16, off_add, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.v_setV, reduceIte, reduceCtorEq, r' _ (by omega : a + 32 * i + 16 ≤ N), r' _ (by omega : a + 32 * i + 16 + 16 ≤ N),
    r _ (by omega : d + 32 * i + 16 ≤ N), r _ (by omega : d + 32 * i + 16 + 16 ≤ N), c1, c2, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  obtain ⟨m1, u1⟩ := moved16 (base := base) (d := d + 32 * i) (a := a + 32 * i) s.mem s.mem (by omega)
  generalize s.mem.write (off base (d + 32 * i)) 16 (s.mem.read (off base (a + 32 * i)) 16) = m at *
  obtain ⟨m2, u2⟩ := moved16 (base := base) (d := d + 32 * i + 16) (a := a + 32 * i + 16) m s.mem (by omega)
  refine ⟨⟨fun j hj => ?_, fun x hx => (u2 x (by omega)).trans (u1 x (by omega))⟩, trivial, trivial, trivial, rfl⟩
  by_cases h : j < 16
  · exact (u2 _ (by rw [ofs_off0 base (by omega)]; omega)).trans (m1 j h)
  · have := m2 (j - 16) (by omega)
    rwa [show d + 32 * i + 16 + (j - 16) = d + 32 * i + j by omega, show a + 32 * i + 16 + (j - 16) = a + 32 * i + j by omega] at this

/-- What a `move` leaves. -/
structure MoveOk (base : Addr) (d a n : Nat) (s t : State) : Prop where
  mem : Moved base d a n s.mem t.mem
  gpr : ∀ r ∉ [Reg.x1, .x2], t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem pairs_ok {base : Addr} {N d a k : Nat} (hk : k ≤ 32) (ha : a + 32 * k ≤ N) (hd : d + 32 * k ≤ N) (hx : d + 32 * k ≤ a ∨ a + 32 * k ≤ d) {s : State} (hs : Scr s base N)
    (h1 : s.gpr .x1 = off base a) (h2 : s.gpr .x2 = off base d) :
    ∀ j ≤ k, WP isa (.block ((List.range j).flatMap fun i => [.ldpq .v0 .v1 .x1 (32 * i), .stpq .v0 .v1 .x2 (32 * i)])) s fun t =>
      Moved base d a (32 * j) s.mem t.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp
  | 0, _ => WP.block_nil ⟨⟨fun i hi => absurd hi (by omega), fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩
  | j + 1, hj => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (pairs_ok hk ha hd hx hs h1 h2 j (by omega)) fun t ⟨⟨m1, u1⟩, g, rd, wr, sp⟩ => ?_
    rw [List.flatMap_singleton]
    refine WP.mono (pair_ok (a := a) (d := d) (i := j) ⟨by rw [g]; exact hs.x0, by rw [wr]; exact hs.wr, hs.nowrap, hs.enc⟩ (by rw [g]; exact h1) (by rw [g]; exact h2) (by omega) (by omega) (by omega) (by omega))
      fun u ⟨⟨m2, u2⟩, g', rd', wr', sp'⟩ => ⟨⟨fun i hi => ?_, fun x hx => (u2 x (by omega)).trans (u1 x (by omega))⟩, g'.trans g, rd'.trans rd, wr'.trans wr, sp'.trans sp⟩
    by_cases h : i < 32 * j
    · exact (u2 _ (by rw [ofs_off0 base (by omega)]; omega)).trans (m1 i h)
    · have := m2 (i - 32 * j) (by omega)
      rw [show d + 32 * j + (i - 32 * j) = d + i by omega, show a + 32 * j + (i - 32 * j) = a + i by omega] at this
      exact this.trans (u1 _ (by rw [ofs_off0 base (by omega)]; omega))

theorem ptr_ok {s : State} {r : Reg} {a : Nat} (ha : a < 6144) : WP isa (.block (ptr r a)) s fun t =>
    t.gpr r = off (s.gpr .x0) a ∧ (∀ q, q ≠ r → t.gpr q = s.gpr q) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  apply WP.of_runBlock
  unfold ptr
  split
  · rename_i h
    refine ⟨_, (by simp only [runBlock_cons, runBlock_nil, runStep_some, exec_addImm_x h]; exact rfl), ?_⟩
    refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
    · simp [RegUpd.gpr_write, State.read, off]
    · simp [RegUpd.gpr_write, hq]
  · rename_i h
    refine ⟨_, (by simp only [runBlock_cons, runBlock_nil, runStep_some, exec_addImm_x (show 2048 < 4096 by decide), exec_addImm_x (show a - 2048 < 4096 by omega)]; exact rfl), ?_⟩
    refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
    · simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, ite_true]
      rw [Offset.add_add, off]
      exact congrArg (fun n => s.gpr .x0 + BitVec.ofNat 64 n) (by omega)
    · simp [RegUpd.gpr_write, hq]

/-- `move`: from bytes that it does not write. -/
theorem move_ok {base : Addr} {N d a k : Nat} {s : State} (hs : Scr s base N) (hk : k ≤ 32) (ha : a + 32 * k ≤ N) (hd : d + 32 * k ≤ N) (hx : d + 32 * k ≤ a ∨ a + 32 * k ≤ d)
    (ha' : a < 6144) (hd' : d < 6144) : WP isa (.block (move d a k)) s (MoveOk base d a (32 * k) s) := by
  rw [move, WP.block_append_iff]
  refine WP.block_append_iff.2 (WP.mono (ptr_ok ha') fun s1 ⟨p1, g1, m1, r1, w1, e1⟩ => WP.mono (ptr_ok hd') fun s2 ⟨p2, g2, m2, r2, w2, e2⟩ => ?_)
  have h0 := (g1 .x0 (by decide)).trans hs.x0
  refine WP.mono (pairs_ok hk ha hd hx ⟨(g2 .x0 (by decide)).trans h0, by rw [w2, w1]; exact hs.wr, hs.nowrap, hs.enc⟩ ((g2 .x1 (by decide)).trans (by rw [p1, hs.x0])) (by rw [p2, h0]) k (Nat.le_refl _))
    fun t ⟨m, g, rd, wr, sp⟩ => ⟨by rw [m2, m1] at m; exact m, fun r hr => ?_, by rw [rd, r2, r1], by rw [wr, w2, w1], by rw [sp, e2, e1]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [g, g2 r hr.2, g1 r hr.1]

theorem Moved.at {base : Addr} {d a n : Nat} {m m' : Mem} (h : Moved base d a n m m') {y : Nat} (h1 : d ≤ y) (h2 : y < d + n) :
    m' (off base y) = m (off base (a + (y - d))) := by
  have := h.1 (y - d) (by omega)
  rwa [show d + (y - d) = y by omega] at this

theorem Moved.keep {base : Addr} {d a n : Nat} {m m' : Mem} (h : Moved base d a n m m') {y : Nat} (hy : y < 2 ^ 64) (h1 : y < d ∨ d + n ≤ y) :
    m' (off base y) = m (off base y) := h.2 _ (by rw [ofs_off0 base hy]; exact h1)

theorem Moved.unch {base : Addr} {d a n : Nat} {m m' : Mem} (h : Moved base d a n m m') : Unch base [(d, n)] m m' :=
  fun x hx => h.2 x (hx _ (List.mem_singleton_self _))

/-- What the table's code writes. -/
def RW : List (Nat × Nat) := [(AT, 4864)]

theorem MoveOk.part {base : Addr} {d a n : Nat} {s t : State} (h : MoveOk base d a n s t) (h1 : AT ≤ d) (h2 : d + n ≤ AT + 4864) : Part RW base s t :=
  Part.of h.gpr (by decide) h.rd h.wr h.sp h.mem.unch fun w hw => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hw]; exact h1, by rw [List.mem_singleton.mp hw]; exact h2⟩

/-- The curve's inversion works in these bytes alone: its result's, and `lent`'s. -/
def ChainAt (c : Cfg) : Prop := ∀ w ∈ chainWc c, (2152 ≤ w.1 ∧ w.1 + w.2 ≤ 2224) ∨ (4024 ≤ w.1 ∧ w.1 + w.2 ≤ 4760) ∨ (3304 ≤ w.1 ∧ w.1 + w.2 ≤ 3592)

theorem sl_nine {c : Cfg} (h9 : c.n = 9) (i : Nat) (h : i ≠ TMP) : c.sl i = 64 + 72 * i := by rw [sl_eq c i h, h9]

theorem rw_fixed {c : Cfg} (h9 : c.n = 9) : FixedOk c RW := fun w hw => .inr (by rw [List.mem_singleton.mp hw, sl_nine h9 12 (by decide)]; decide)

/-- `invert`: the inverse, with the table kept. -/
theorem invertA_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hch : ChainAt c) {base : Addr} {g : Reg → BitVec 64} {A : Area}
    (hA : A.base = base + BitVec.ofNat 64 AT) (hN : AT + 8 * A.n ≤ 5952) {L : Nat} (hL : 9 * (35 + 2 * L) ≤ A.n) (hL1 : 1 ≤ L) : InvertOk c base g RW A L RZ (invert c) := by
  intro s hs F l
  have hz := hc.room
  have eZ : c.sl RZ = 1216 := sl_nine h9 _ (by decide)
  have eA : c.sl ACC = 2152 := sl_nine h9 _ (by decide)
  have hAT : AT = 1088 := rfl
  simp only [invert, lent, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (move_ok (d := 1288) (a := 4024) (k := 23) hs (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s1 o1 => ?_))
  have q1 := o1.part (by decide) (by decide)
  refine WP.mono (move_ok (d := 2224) (a := 3304) (k := 9) (q1.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s3 o3 => ?_
  have q3 := q1.trans (o3.part (by decide) (by decide))
  have z3 : wordsVal s3.mem base (c.sl RZ) c.n = wordsVal s.mem base (c.sl RZ) c.n := by
    refine (o1.mem.unch.trans o3.mem.unch).wordsVal (fun w hw => ?_) (by omega)
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp only [eZ, h9] <;> decide
  refine WP.seq (WP.mono (pPow_ok hc (q3.scr hs) (modP_of hc (F.unch hc.n10 hs.nowrap (rw_fixed h9) q3.mem).mp) (z3 ▸ l)) fun s4 ⟨K, U, _, v⟩ => ?_)
  have q4 := q3.trans (Part.of (W' := RW) K.gpr (by rw [h9]; decide) K.rd K.wr K.sp U fun w hw => ⟨_, List.mem_singleton_self _, by have := hch w hw; dsimp only; omega, by have := hch w hw; dsimp only; omega⟩)
  refine WP.block_append_iff.2 (WP.mono (move_ok (d := 4024) (a := 1288) (k := 23) (q4.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s5 o5 => ?_)
  have q5 := q4.trans (o5.part (by decide) (by decide))
  refine WP.mono (move_ok (d := 3304) (a := 2224) (k := 9) (q5.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s7 o7 => ⟨q5.trans (o7.part (by decide) (by decide)), ?_, fun n h j hj => ?_⟩
  · have a7 : wordsVal s7.mem base (c.sl ACC) c.n = wordsVal s4.mem base (c.sl ACC) c.n := by
      refine (o5.mem.unch.trans o7.mem.unch).wordsVal (fun w hw => ?_) (by omega)
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp only [eA, h9] <;> decide
    rw [z3] at v
    rw [← a7] at v
    exact v
  · obtain ⟨m1, m3, m5, m7⟩ := (⟨o1.mem, o3.mem, o5.mem, o7.mem⟩ : _ ∧ _ ∧ _ ∧ _)
    have k4 {y : Nat} (hy : y < 5952) (h1 : y < 2152 ∨ 2224 ≤ y) (h2 : y < 4024 ∨ 4760 ≤ y) (h3 : y < 3304 ∨ 3592 ≤ y) : s4.mem (off base y) = s3.mem (off base y) :=
      U _ fun w hw => by rw [ofs_off0 base (by omega)]; have := hch w hw; omega
    have key {y : Nat} (h1 : 2512 ≤ y) (hy : y < 5952) : s7.mem (off base y) = s.mem (off base y) := by
      by_cases c1 : 4024 ≤ y ∧ y < 4760
      · rw [m7.keep (by omega) (by omega), m5.at (by omega) (by omega), k4 (by omega) (by omega) (by omega) (by omega),
          m3.keep (by omega) (by omega), m1.at (by omega) (by omega)]
        exact congrArg (fun z => s.mem (off base z)) (by omega)
      by_cases c2 : 3304 ≤ y ∧ y < 3592
      · rw [m7.at (by omega) (by omega), m5.keep (by omega) (by omega), k4 (by omega) (by omega) (by omega) (by omega),
          m3.at (by omega) (by omega), m1.keep (by omega) (by omega)]
        exact congrArg (fun z => s.mem (off base z)) (by omega)
      rw [m7.keep (by omega) (by omega), m5.keep (by omega) (by omega), k4 (by omega) (by omega) (by omega) (by omega),
          m3.keep (by omega) (by omega), m1.keep (by omega) (by omega)]
    show (look A s7).w (9 * n + j) = (look A s).w (9 * n + j)
    rw [look_wA _ _ hA (by omega), look_wA _ _ hA (by omega)]
    refine Mem.readW_congr fun i hi => ?_
    rw [off_add]
    exact key (by omega) (by omega)

/-- `tableA_ok` of sixteen sums, as the function `tableF`. -/
theorem tableF_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hch : ChainAt c)
    (hk : (instrs (table c 16 603 AT (invert c))).all (fun i => !vclobbers i .v25) = true)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {A : Wide} (hA : A.base = base + BitVec.ofNat 64 AT) (hAn : A.n = 608)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (hP0 : P ≠ .infinity)
    (hj : InvJ c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P) :
    WP isa (tableF c) s fun t => Part RW base s t ∧ ∃ w f, w * f = 1 ∧ wv c.C (look A t) 16 = w * R55 c.C ∧ Half 16 P f (look A t) := by
  have lk : ∀ r ∈ linkRegs, r ∈ tcombClob 9 := by decide
  have hz := hc.room
  have hAT : AT = 1088 := rfl
  have eZ : c.sl RZ = 1216 := sl_nine h9 _ (by decide)
  have k0 : Part RW base s (s.callEntry.setV .v25 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) :=
    ⟨fun r hr => State.callEntry_gpr s fun h => hr (lk r h), rfl, rfl, rfl, Unch.refl _ _ _⟩
  refine wp_callVec hk (WP.mono (tableA_ok hc h9 hp H (k0.scr hs) hA (by decide) (by decide) (by omega) (by rw [hAn]; exact List.mem_singleton_self _) (rw_fixed h9)
    (z := RZ) (by decide) ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩ (by omega)
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rw [sl_nine h9 _ (by decide)] <;> decide)
    (show 2 ≤ 16 ∧ 16 ≤ 16 by decide) (by omega) (by omega) (show 315 + 18 * 16 ≤ 603 by decide)
    (invertA_ok hc h9 hch hA (by omega) (by omega) (by decide)) F hP hP0 hj) fun u ⟨q, w, f, hi, v, t⟩ => ?_)
  have k1 : Part RW base u (u.write .x .x30 (s.callEntry.gpr .x30)) :=
    ⟨fun r hr => RegUpd.gpr_write_of_ne u .x _ fun h => hr (h ▸ by decide), rfl, rfl, rfl, Unch.refl _ _ _⟩
  have sm (n : Nat) : Sm (look A (u.write .x .x30 (s.callEntry.gpr .x30))) n (look A u) n := fun _ _ => rfl
  exact ⟨(k0.trans q).trans k1, w, f, hi, (sm 16).wv.trans v, t.sm (by decide) fun n _ => sm n⟩

end VG.Proof.Ecdh.AArch64.P521.Window

end

/-! # `[k]P` in 58-bit limbs -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

private theorem prime_Pr : Impl.Mont.AArch64.P521.prime = Hyb.Pr := by decide +kernel

/-- What the multiplication writes. -/
def LW : List (Nat × Nat) := [(928, 5024)]

theorem lw_fixed {c : Cfg} (h9 : c.n = 9) : FixedOk c LW := fun w hw => .inr (by rw [List.mem_singleton.mp hw, sl_nine h9 12 (by decide)])

theorem lw_of {base : Addr} {W : List (Nat × Nat)} {s t : State} (h : Part W base s t) (hW : ∀ w ∈ W, 928 ≤ w.1 ∧ w.1 + w.2 ≤ 5952) : Part LW base s t :=
  ⟨h.gpr, h.rd, h.wr, h.sp, h.mem.cover fun w hw => ⟨_, List.mem_singleton_self _, hW w hw⟩⟩

/-- A number of `k` words copied. -/
theorem cp_lw {base : Addr} {N : Nat} {s : State} (hs : Scr s base N) (hN : 5952 ≤ N) (k d a : Nat) (h1 : 928 ≤ d) (h2 : d + 8 * k ≤ 5952) (h3 : a + 8 * k ≤ 5952) (h4 : d % 8 = 0) (h5 : a % 8 = 0)
    (h6 : d ≤ a ∨ a + 8 * k ≤ d) : WP isa (.block (copy k d a)) s fun t => wordsVal t.mem base d k = wordsVal s.mem base a k ∧ Part LW base s t ∧ Unch base [(d, 8 * k)] s.mem t.mem :=
  WP.mono (Weierstrass.AArch64.copy_ok k hs (by omega) (by omega) h4 h5 h6) fun _ ⟨v, K, u⟩ =>
    ⟨v, Part.of K.gpr (by decide) K.rd K.wr K.sp u.unch fun w hw => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hw]; exact h1, by rw [List.mem_singleton.mp hw]; exact h2⟩, u.unch⟩

/-- What the multiplication leaves for the inversion of its `Z`. -/
structure Mulled (c : Cfg) (base : Addr) (P : Point c.C) (s t : State) : Prop where
  part : Part LW base s t
  flag : word t.mem base (c.sl FLAG) = word s.mem base (c.sl FLAG)
  d : sv c base t D = sv c base s D
  rz_lt : sv c base t RZ < c.C.p
  q : ∃ X Y Z, tmv c.C c.n base t (c.sl RX) = X ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z ∧
    (1 ≤ sv c base s K → sv c base s K < c.C.n → P ≠ .infinity ∧ InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))

theorem multiply_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hch : ChainAt c)
    (hk : (instrs (table c 16 603 AT (invert c))).all (fun i => !vclobbers i .v25) = true)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c))
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c) s (Mulled c base P s) := by
  obtain ⟨A, hA, hAn⟩ : ∃ A : Tall, A.base = base + BitVec.ofNat 64 AT ∧ A.n = 608 := ⟨⟨⟨⟨base + BitVec.ofNat 64 AT, 608, by decide, by decide⟩, show 328 ≤ 608 by decide⟩, show 464 ≤ 608 by decide⟩, rfl, rfl⟩
  have hz := hc.room
  have hn := hs.nowrap
  have hAT : AT = 1088 := rfl
  have eK : c.sl K = 2296 := sl_nine h9 _ (by decide)
  have eD : c.sl D = 2368 := sl_nine h9 _ (by decide)
  have eF : c.sl FLAG = 3232 := sl_nine h9 _ (by decide)
  have eP : c.sl EXPP = 928 := sl_nine h9 _ (by decide)
  have eN : c.sl EXPN = 1000 := sl_nine h9 _ (by decide)
  have eX : c.sl PX = 2800 := sl_nine h9 _ (by decide)
  have eY : c.sl PY = 3160 := sl_nine h9 _ (by decide)
  have eM : c.sl MN ≤ 856 := by rw [sl_nine h9 _ (by decide)]; decide
  have eRX : c.sl RX = 1072 := sl_nine h9 _ (by decide)
  have eRZ : c.sl RZ = 1216 := sl_nine h9 _ (by decide)
  have eG : FLAG' = 1072 := rfl
  have one (m : Mem) (d : Nat) : wordsVal m base d 1 = (word m base d).toNat := rfl
  have sl9 (m : Mem) (i : Nat) : wordsVal m base (c.sl i) c.n = wordsVal m base (c.sl i) 9 := by rw [h9]
  have tv {t u : State} {i : Nat} (h : wordsVal t.mem base (c.sl i) c.n = wordsVal u.mem base (c.sl i) c.n) : tmv c.C c.n base t (c.sl i) = tmv c.C c.n base u (c.sl i) := by
    show toM _ _ (wordsVal _ _ _ c.n) = toM _ _ (wordsVal _ _ _ c.n); rw [h]
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hj := InvJ.of_rep01 hrep (.inl rfl)
  have hWA : (AT, 8 * A.n) ∈ RW := by rw [hAn]; exact List.mem_singleton_self _
  have rl {t u : State} (h : Part RW base t u) : Part LW base t u := lw_of h fun w hw => by rw [List.mem_singleton.mp hw]; decide
  rw [multiply]
  -- What the table and the loop would overwrite.
  refine WP.seq (WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (cp_lw hs hz 9 (c.sl EXPP) (c.sl K) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s1 ⟨v1, k1, u1⟩ =>
    WP.mono (cp_lw (k1.scr hs) hz 9 (c.sl EXPN) (c.sl D) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s2 ⟨v2, k2, u2⟩ =>
    WP.mono (cp_lw ((k1.trans k2).scr hs) hz 1 FLAG' (c.sl FLAG) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)) fun s3 ⟨v3, k3, u3⟩ => ?_)))
  have q3 := (k1.trans k2).trans k3
  have w3 : Unch base [(928, 152)] s.mem s3.mem := ((u1.trans u2).trans u3).cover fun w hw => ⟨_, List.mem_singleton_self _, by
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega⟩
  have v1 : wordsVal s3.mem base (c.sl EXPP) 9 = sv c base s K := by
    rw [(u2.trans u3).wordsVal (fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) (by omega), v1, sv, h9]
  have v2 : wordsVal s3.mem base (c.sl EXPN) 9 = sv c base s D := by
    rw [u3.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega) (by omega), v2,
      u1.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega) (by omega), sv, h9]
  have v3 : word s3.mem base FLAG' = word s.mem base (c.sl FLAG) := by
    have h := v3.trans ((u1.trans u2).wordsVal (fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) (by omega))
    exact BitVec.eq_of_toNat_eq h
  have p3 {i : Nat} (h : 1080 ≤ c.sl i) (h' : c.sl i + 72 ≤ 5952) : tmv c.C c.n base s3 (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    tv (w3.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inr h) (by omega))
  rw [← p3 (i := PX) (by omega) (by omega), ← p3 (i := PY) (by omega) (by omega)] at hj
  refine WP.seq (WP.mono (tableF_ok hc h9 hp hch hk H (q3.scr hs) hA hAn (F.unch hc.n10 hn (lw_fixed h9) q3.mem) hP hP0 hj) fun s6 ⟨q6, w, f, hi, v6, t3⟩ => ?_)
  -- The scalar and the order.
  have b6 := q3.trans (rl q6)
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_okL (W := RW) (b6.scr hs) hA (by decide) (by omega) (by decide) (n := 18) (a := c.sl EXPP) (by omega) (by omega) (by omega) (.inr (by simp only [at_]; omega)) hWA) fun s7 ⟨v7, k7, w7, _⟩ => ?_))
  refine WP.mono (cp_okL (W := RW) ((b6.trans (rl k7)).scr hs) hA (by decide) (by omega) (by decide) (n := 19) (a := c.sl MN) (by omega) (by omega) (sl_mod8 c _) (.inr (by simp only [at_]; omega)) hWA) fun s8 ⟨v8, k8, w8, _⟩ => ?_
  have v7 := (sl_w (n := 18) (o := 18) fun i hi => w8 _ (by omega) (by omega)).trans v7
  have low {t u : State} (h : Part RW base t u) {d k : Nat} (hd : d + 8 * k ≤ 1088) : wordsVal u.mem base d k = wordsVal t.mem base d k :=
    h.mem.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inl hd) (by omega)
  rw [low q6 (by omega), v1] at v7
  have b7 := b6.trans (rl k7)
  rw [← sl9, show wordsVal s7.mem base (c.sl MN) c.n = c.C.n from (F.unch hc.n10 hn (lw_fixed h9) b7.mem).mn] at v8
  have q8 := (q6.trans k7).trans k8
  have g8 (n : Nat) (h : n < 67) (h1 : n ≠ 18) (h2 : n ≠ 19) : Sm (look A s8) n (look A s6) n := fun i hi => (w8 _ (by omega) (by omega)).trans (w7 _ (by omega) (by omega))
  have v6 := (g8 16 (by decide) (by decide) (by decide)).wv.trans v6
  have t8 := t3.sm (by decide) fun n h => g8 n (by omega) (by omega) (by omega)
  -- The multiplication.
  refine WP.seq (WP.mono (near_stAW (W := RW) (V := lpW) (B := fun j => j < 603 ∨ 606 ≤ j) (Q := fun m => ∃ X Y Z, Two c.C m 16 X ∧ Two c.C m 18 (Z * Z) ∧ (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))) hA ((q3.trans (rl q8)).scr hs) (by omega) (fun j hj => by omega) (fun m hx hm _ => ?_) hWA (hz := by omega))
    fun s9 ⟨⟨⟨m, ⟨X, Y, Z, x9, z9, r9⟩, g9⟩, k9⟩, _⟩ => ?_)
  · have s8 (n : Nat) (h : n < 67) : Sm m n (look A s8) n := fun i hi => hm _ (by omega)
    have t8 := t8.sm (by decide) fun n h => s8 n (by omega)
    refine T.seq (T.mono (tbackL_ok H (show 2 ≤ 16 ∧ 16 ≤ 16 by decide) (by omega) hx (w := w) ((s8 16 (by decide)).wv.trans v6) hi t8.c t8.tb t8.e) fun m1 ⟨t1, l1, k1⟩ => T.mono (Hyb.multH_ok H (hp.symm.trans prime_Pr) hP hP0 (by omega) t1 ?_) fun m2 h2 => ⟨?_, h2.ln1.trans l1, ?_⟩)
    · exact ((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 19 (by decide)))).trans v8
    · have h := h2.r
      rw [((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 18 (by decide)))).trans v7] at h
      exact h
    · exact ((Kv.refl _ _ _ _).trans k1 (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega).trans h2.fr (fun _ h => h) (fun _ h => h) fun j hj => by simp only [mlW] at hj; omega
  have x9 := x9.sm (m' := look A s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have z9 := z9.sm (m' := look A s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have q9 := q8.trans k9
  have b9 := q3.trans (rl q9)
  -- The result, and what was kept elsewhere.
  refine WP.block_append_iff.2 (WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (cp_lw (b9.scr hs) hz 1 (c.sl FLAG) FLAG' (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)) fun s10 ⟨v10, k10, u10⟩ => ?_)))
  have v10 : word s10.mem base (c.sl FLAG) = word s.mem base (c.sl FLAG) := by
    have h : (word s10.mem base (c.sl FLAG)).toNat = _ := v10.trans ((low q9 (by omega)).trans (one _ _))
    exact (BitVec.eq_of_toNat_eq h).trans v3
  have b10 := b9.trans k10
  have g10 (n : Nat) (h : n < 20) : Sm (look A s10) n (look A s9) n := fun i hi => look_keepA hA u10 (by omega) (fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inl (by dsimp only; omega))
  refine WP.mono (two_okL (W := [(c.sl RX, 8 * c.n)]) h9 H hp (b10.scr hs) hA (by decide) (by omega) (n := 16) (by omega) (by decide) (x9.sm (g10 _ (by decide)) (g10 _ (by decide))) (List.mem_singleton_self _)) fun s11 ⟨⟨_, v11⟩, k11, u11⟩ => ?_
  have b11 := b10.trans (lw_of k11 fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega)
  have g11 (n : Nat) (h : 16 ≤ n ∧ n < 20) : Sm (look A s11) n (look A s9) n := fun i hi => (look_keepA hA u11 (by omega) (fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega))).trans (g10 n h.2 i hi)
  refine WP.mono (two_okL (W := [(c.sl RZ, 8 * c.n)]) h9 H hp (b11.scr hs) hA (by decide) (by omega) (n := 18) (by omega) (by decide) (z9.sm (g11 _ (by decide)) (g11 _ (by decide))) (List.mem_singleton_self _)) fun s12 ⟨⟨l12, v12⟩, k12, u12⟩ => ?_
  have b12 := b11.trans (lw_of k12 fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega)
  have d12 : wordsVal s12.mem base (c.sl EXPN) 9 = sv c base s D := by
    rw [((u10.trans u11).trans u12).wordsVal (fun w hw => by
      simp only [Ecdsa.AArch64.slW, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega) (by omega), low q9 (by omega), v2]
  refine WP.mono (cp_lw (b12.scr hs) hz 9 (c.sl D) (c.sl EXPN) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun t ⟨vt, kt, ut⟩ => ?_
  have z (i : Nat) (h : c.sl i + 72 ≤ 2368) : wordsVal t.mem base (c.sl i) c.n = wordsVal s12.mem base (c.sl i) c.n :=
    ut.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega) (by omega)
  refine ⟨b12.trans kt, ?_, ?_, ?_, X, Y, Z, ?_, ?_, fun h1 h2 => ⟨hP0, r9 h1 h2⟩⟩
  · refine (((u11.trans u12).trans ut).word (fun w hw => ?_) (by omega)).trans v10
    simp only [Ecdsa.AArch64.slW, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega
  · rw [sv, sl9, vt, d12]
  · rw [sv, z _ (by omega)]; exact l12
  · refine (tv ((z RX (by omega)).trans (u12.wordsVal (fun w hw => ?_) (by omega)))).trans v11
    simp only [Ecdsa.AArch64.slW, List.map_cons, List.map_nil, List.mem_singleton] at hw
    subst hw; dsimp only; omega
  · exact (tv (z RZ (by omega))).trans v12

/-- The inversion after it. -/
theorem invert_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hch : ChainAt c) (H : Crv c.C) (hK : KilledByN c.C) {base : Addr} {s s1 : State} (hs : Scr s base (size c))
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (h : Mulled c base P s s1) :
    WP isa c.pPow s1 (MulPost c base g P (sv c base s K) s) := by
  obtain ⟨k1, f1, d1, l1, X, Y, Z, x1, z1, r1⟩ := h
  have F1 := F.unch hc.n10 hs.nowrap (lw_fixed h9) k1.mem
  refine WP.mono (pPow_ok hc (k1.scr hs) (modP_of hc F1.mp) l1) fun t ⟨K, U, l, v⟩ => ?_
  have k := k1.trans (Part.of (W' := LW) K.gpr (by rw [h9]; decide) K.rd K.wr K.sp U fun w hw => ⟨_, List.mem_singleton_self _, by have := hch w hw; dsimp only; omega, by have := hch w hw; dsimp only; omega⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (lw_fixed h9) k.mem, fun r hr => k.gpr r ((by decide : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ tcombClob 9) r hr), k.gpr _ (by decide), k.rd, k.wr, ?_,
    (e (by decide) (by decide)).trans d1, ?_, l, ?_, ?_⟩
  · refine (U.word (fun w hw => ?_) (by rw [sl_nine h9 _ (by decide)]; decide)).trans f1
    have := hch w hw
    rw [sl_nine h9 _ (by decide), show FLAG = 44 from rfl]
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

/-! ## The code before the multiplication and after it runs as a function (`part`) -/

section
open VG.Proof.Fe58.AArch64.Joint (Around partIn partIn_around partOut partOut_around partOut_gpr part_ok)
variable {c : Cfg} {s t u : State} {Z : List Nat}

theorem around_pre (a : Around s t) (h : EPreX c Z s) : EPreX c Z t := by
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  have e3 := a.gpr .x3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  constructor <;> simpa only [a.rd, a.wr, e0, e1, e2, e3]

/-- The end, for the function's caller. -/
theorem around_fin (a : Around s t) (h : EFin c t u) : EFin c s u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => (h1 r hr).trans (a.gpr r (by revert r; decide) (by revert r; decide)),
    fun r hr => (h2 r hr).trans (a.gpr r (by revert r; decide) (by revert r; decide)), ?_⟩
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  unfold EPost at h3 ⊢
  simpa only [dk, a.mem, e0, e1, e2] using h3

theorem around_mid (a : Around s t) {g : Reg → BitVec 64} {P : Point c.C} (h : EMid c Z t u g P) : EMid c Z s (partOut u) g P := by
  have e3 := a.gpr .x3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [e3] at h1 h2 h3 h5 h6 h7 h8
  have o := partOut_gpr u
  refine ⟨⟨(o _).trans h1.x0, h1.wr, h1.nowrap, h1.enc⟩, fun z hz => ⟨(o _).trans (h2 z hz).x0, (h2 z hz).wr, (h2 z hz).nowrap, (h2 z hz).enc⟩,
    h3, h4, h5, h6, h7, fun v m => WP.mono (h8 v ?_) fun _ => around_fin a⟩
  exact { m with extra := fun r hr => (m.extra r hr).trans (o r), x20 := m.x20.trans (o _) }

theorem around_mulled (a : Around t u) {base : Addr} {P : Point c.C} (h : Mulled c base P s t) : Mulled c base P s u := by
  obtain ⟨p, f, d, l, q⟩ := h
  have e (i : Nat) : sv c base u i = sv c base t i := by show wordsVal u.mem _ _ _ = _; rw [a.mem]
  have e' (i : Nat) : tmv c.C c.n base u (c.sl i) = tmv c.C c.n base t (c.sl i) := by show toM _ _ (wordsVal u.mem _ _ _) = _; rw [a.mem]
  refine ⟨⟨fun r hr => (a.gpr r ?_ ?_).trans (p.gpr r hr), a.rd.trans p.rd, a.wr.trans p.wr, a.sp.trans p.sp, a.mem ▸ p.mem⟩, by rw [a.mem]; exact f, (e _).trans d, (e _).symm ▸ l, ?_⟩
  · rintro rfl; exact hr (by decide)
  · rintro rfl; exact hr (by decide)
  · rw [e', e']; exact q

end

end VG.Proof.Ecdh.AArch64.P521.Window

/-!
# ECDH over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521Compact_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `exchange_ok`
gives the contract's postcondition and that the callee-saved registers are
restored; no instruction writes `sp`, or a callee-saved SIMD register but the high halves of `v8` and `v9`. Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter,
so not even the peer's key (which the contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521

attribute [local instance high] instPowNat

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P521

theorem pre_of {s : State} (h : ecdhAArch64.pre s) : EPre p521Compact s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem post_of {s s' : State} (h : EPost p521Compact s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange p521Compact.C (dk p521Compact s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * p521Compact.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

materialize_code frontC := Impl.Ecdh.AArch64.Cfg.exchangeFront p521Compact
materialize_code middleC := Impl.Ecdh.AArch64.Cfg.middle p521Compact
materialize_code tableC := P521Window.table p521Compact 16 603 P521Window.AT (P521Window.invert p521Compact)

theorem front_v21 : (instrs (Impl.Ecdh.AArch64.Cfg.exchangeFront p521Compact)).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem last_v21 : (instrs (.seq p521Compact.pPow (Impl.Ecdh.AArch64.Cfg.middle p521Compact))).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem table_v25 : (instrs (P521Window.table p521Compact 16 603 P521Window.AT (P521Window.invert p521Compact))).all (fun i => !vclobbers i .v25) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem chain_at : Window.ChainAt p521Compact := by unfold Window.ChainAt; decide +kernel

/-- The exchange computes the specification. -/
theorem exchange_ok (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve)
    (hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521Compact)) (hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521Compact))
    {s : State} (hs : EPreX p521Compact [] s) : WP isa P521Window.code s (EFin p521Compact s) := by
  have hc := p521Compact_ok hI
  have H := crv hL hO (p521_ok hI).am3
  have a := Fe58.AArch64.Joint.partIn_around s
  refine WP.seq (WP.mono (Fe58.AArch64.Joint.part_ok front_v21 (Q := fun t => ∃ g P, EMid p521Compact [] s t g P)
    (WP.mono (exchangeFront_ok (c := p521Compact) hc hL (by decide +kernel) hmc hmu (Window.around_pre a hs)) fun u ⟨g, P, h⟩ =>
      ⟨g, P, Window.around_mid a h⟩)) fun s1 ⟨g, P, h⟩ => ?_)
  refine WP.seq (WP.mono (Window.multiply_ok hc rfl (by decide +kernel) chain_at table_v25 H h.scr
    h.fixed h.onC h.rep) fun s2 m => ?_)
  refine Fe58.AArch64.Joint.part_ok last_v21 (WP.seq (WP.mono (Window.invert_ok hc rfl chain_at H hK h.scr h.fixed h.onC
    (Window.around_mulled (Fe58.AArch64.Joint.partIn_around s2) m)) fun t p => WP.mono (h.fin t p) fun u ⟨e1, e2, e3⟩ => ?_))
  have o := Fe58.AArch64.Joint.partOut_gpr u
  refine ⟨fun r hr => (o r).trans (e1 r hr), fun r hr => (o r).trans (e2 r hr), ?_⟩
  unfold EPost at e3 ⊢
  rw [o]
  exact e3

theorem ecdh_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    (s : State) (hs : ecdhAArch64.pre s) : ∃ t s', Exec isa exchangeP521 s t s' ∧ abiPreserved s s' ∧ ecdhAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : exchangeP521.allInstrs keepsVLow = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521Compact) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521Compact) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521Compact) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521Compact) (by lit_decide)
  have hnf : exchangeP521.noFrames = true := by lit_decide
  have hp := pre_of hs
  obtain ⟨t, s', he, hsv, hun, hpost⟩ := regionModel.wp_narrow (s := s) (r := s.rd) (w := s.wr) (Q := EFin p521Compact s)
    (exchange_ok hL hI hO hK hmc hmu hp.toX)
    ((Covers.refl _).append (Covers.refl _)) (Covers.refl _) hnf (.inr callsKeepMem) fun _ _ _ _ _ _ hp => hp
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV_low he hv⟩, post_of hpost⟩
  by_cases h : r ∈ untouched
  · exact hun r h
  · exact hsv r (by revert h; revert r; decide)

/-- In constant time, by the analysis where a write of a vector register makes only that one secret: the loop's count and the
output's address stay in the high halves of `v8` and `v9` across the multiplication. -/
theorem ecdh_ct : ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub exchangeP521 :=
  VG.Taint.constantTime (A := taintLS []) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => LaneSymTaint.agree_ofRegs ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩, fun _ hn => absurd hn List.not_mem_nil⟩) (by taint_decide)

theorem ecdh_verified (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified AArch64.target exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (words := Spec.EcKey.P521.compactScratchWords)) :=
  Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct implies

/-- `exchange_scrubbed`, before the function is put in its frame. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521.body
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (words := Spec.EcKey.P521.compactScratchWords)) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdh.P521.exchangeApi Spec.EcKey.P521.compactScratchWords)
    { code := exchangeP521, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _ Spec.EcKey.P521.compactScratchWords) (by dsimp only; lit_decide)

/-- ECDH over P-521 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP521`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (16 * 3 + 16) (words := Spec.EcKey.P521.compactScratchWords)) 32 :=
  AArch64.framed_recorded (d := 3) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi n (words := Spec.EcKey.P521.compactScratchWords))
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P521.inst Spec.EcKey.P521.compactScratchWords AArch64.abi)
    (exchange_scrubbed.body hL hI hO hK) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `exchange_scrubbed`, for the function as Go's. -/
theorem exchange_scrubbed.go (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521.go
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (0 + 16 * 3 + 48) (words := Spec.EcKey.P521.compactScratchWords)) 32 :=
  AArch64.goCalls_verified (d := 3) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi n (words := Spec.EcKey.P521.compactScratchWords))
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P521.inst Spec.EcKey.P521.compactScratchWords AArch64.abi) (ecdh_verified hL hI hO hK)
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOkW _ 48 (by decide) Spec.EcKey.P521.compactScratchWords) (by decide) (by lit_decide) (by decide) (Nat.le_refl _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Ecdh.AArch64.P521
