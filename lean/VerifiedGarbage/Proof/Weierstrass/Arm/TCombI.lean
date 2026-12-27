module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombCorrect
public import VerifiedGarbage.Proof.Weierstrass.Arm.Ladder
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Weierstrass.CombDigitTopW
import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.CombDigitW
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# The comb's `[k]G` with the addition inlined, on 32-bit ARM

`combI` (`Impl/Weierstrass/Arm/TCombI.lean`), for coordinates of more than
6 words, on the ladder's layout (`LayoutI`): what the inlined combs
(`TCombHI.lean`) share of it, its inputs (`InputsI`) and the sign of the
selected entry (`negateI_ok`).
-/

-- separate module: the comb of the curves of more than 6 words, which each one's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TComb

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.Point
open VG.Impl.Weierstrass.Arm.Mont (own)
open Spec.Weierstrass

/-! ## The layout -/

/-- The ladder's layout, the entry selected to its `T`, `-y` in `D`'s `x`,
zero in a slot the ladder does not write, and the addition's slots apart. -/
structure LayoutI (K : TCombCfg) : Prop where
  lad : LadLay K.L 4096 8192
  wk : LadWk K.L 4096 (own K.L.M.n)
  qT : K.Q = K.L.T
  negD : K.neg = K.L.D.x
  zeroLe : K.zero + 8 * K.L.M.n ≤ own K.L.M.n
  zeroW : ∀ w ∈ ladWx K.L (own K.L.M.n), K.zero + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.zero
  apart : RcbApart K.L.S K.L.R K.L.T K.L.D

theorem mem_ladWx {L : LadderCfg} {wk x : Nat} (h : x ∈ ladWs L) : (x, 8 * L.M.n) ∈ ladWx L wk := by
  simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton]
  exact .inl (.inl ⟨x, h, rfl⟩)

theorem own_ladWx (L : LadderCfg) (wk : Nat) : (wk, 64 * L.M.n) ∈ ladWx L wk := by
  simp [ladWx]

/-- The numbers of the slots the entry uses. -/
theorem LayoutI.nums {K : TCombCfg} (h : LayoutI K) :
    (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z, K.neg, K.zero, K.L.S.a, K.L.S.b3],
      x + 8 * K.L.M.n ≤ own K.L.M.n) ∧
    K.Q.y = K.Q.x + 8 * K.L.M.n ∧ K.Q.z = K.Q.x + 16 * K.L.M.n ∧
    (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.zero, K.neg], x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x) ∧
    (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.zero], K.neg + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.neg) ∧
    (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], K.zero + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.zero) := by
  have hL := h.lad
  obtain sl : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.T.x, K.L.T.y, K.L.T.z, K.L.D.x, K.L.S.a,
      K.L.S.b3], x ∈ ladSlots K.L := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ladPts_slots K.L _ ?_; simp; done)
      | (refine ladR_slots K.L _ ?_; simp [ladR, ladRo]; done)
  obtain ap : ∀ {x y}, x ∈ ladSlots K.L → y ∈ ladSlots K.L → x ≠ y →
      x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := fun hx hy hne => hL.lay.apart _ _ hx hy hne
  obtain le : ∀ {x}, x ∈ ladSlots K.L → x + 8 * K.L.M.n ≤ own K.L.M.n := fun hx => h.wk.sl _ hx
  obtain qx : K.Q.x = K.L.T.x := by rw [h.qT]
  obtain qy : K.Q.y = K.L.T.y := by rw [h.qT]
  obtain qz : K.Q.z = K.L.T.z := by rw [h.qT]
  obtain hqy : K.Q.y = K.Q.x + 8 * K.L.M.n := rfl
  obtain hqz : K.Q.z = K.Q.x + 16 * K.L.M.n := by
    simp only [TCombCfg.Q, ptAt, Impl.Weierstrass.Point.elemBytes]
    omega_using []
  have nd := h.negD
  -- what differs from what
  obtain rT : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.L.T.x, K.L.T.y, K.L.T.z, K.L.D.x], x ≠ y :=
    fun x hx y hy e => hL.rdt x hx (by
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with h | h | h | h <;> simp [h])
  obtain zA : ∀ y ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.T.x, K.L.T.y, K.L.T.z, K.L.D.x],
      K.zero + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ K.zero :=
    fun y hy => h.zeroW _ (mem_ladWx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h | h | h | h <;> rw [h] <;> mem_list))
  obtain tD : ∀ y ∈ [K.L.T.x, K.L.T.y, K.L.T.z], y ≠ K.L.D.x := fun y hy e =>
    h.apart.apart y (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h <;> rw [h] <;> mem_list) (by rw [e]; mem_list)
  refine ⟨?_, hqy, hqz, ?_, ?_, ?_⟩
  · intro x hx
    rw [qx, qy, qz, nd] at hx
    by_cases hz : x = K.zero
    · subst hz; exact h.zeroLe
    exact le (sl x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h | h | h | h | h
      all_goals first | exact absurd h hz | simp only [h, true_or, or_true]))
  · have tx := sl K.L.T.x (by simp)
    obtain ty := sl K.L.T.y (by simp)
    obtain tz := sl K.L.T.z (by simp)
    obtain hty : K.L.T.y = K.L.T.x + 8 * K.L.M.n := by rw [← qy, ← qx]; exact hqy
    obtain htz : K.L.T.z = K.L.T.x + 16 * K.L.M.n := by rw [← qz, ← qx]; exact hqz
    obtain apT : ∀ {x}, x ∈ ladSlots K.L → x ≠ K.L.T.x → x ≠ K.L.T.y → x ≠ K.L.T.z →
        x + 8 * K.L.M.n ≤ K.L.T.x ∨ K.L.T.x + 24 * K.L.M.n ≤ x := fun hx a b c => by
      have := ap hx tx a; have := ap hx ty b; have := ap hx tz c; omega_arith
    intro x hx
    rw [qx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact apT (sl _ (by simp)) (rT _ (by simp) _ (by simp)) (rT _ (by simp) _ (by simp))
        (rT _ (by simp) _ (by simp))
    · exact apT (sl _ (by simp)) (rT _ (by simp) _ (by simp)) (rT _ (by simp) _ (by simp))
        (rT _ (by simp) _ (by simp))
    · exact apT (sl _ (by simp)) (rT _ (by simp) _ (by simp)) (rT _ (by simp) _ (by simp))
        (rT _ (by simp) _ (by simp))
    · have := zA K.L.T.x (by simp); have := zA K.L.T.y (by simp); have := zA K.L.T.z (by simp); omega_arith
    · rw [nd]
      exact apT (sl _ (by simp)) (tD _ (by simp)).symm (tD _ (by simp)).symm (tD _ (by simp)).symm
  · intro x hx
    rw [nd]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ap (sl _ (by simp)) (sl _ (by simp)) (rT _ (by simp) _ (by simp)).symm
    · exact ap (sl _ (by simp)) (sl _ (by simp)) (rT _ (by simp) _ (by simp)).symm
    · exact ap (sl _ (by simp)) (sl _ (by simp)) (rT _ (by simp) _ (by simp)).symm
    · exact (zA _ (by simp)).symm
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact zA _ (by simp)

/-- What the ladder writes is in the first 4096 bytes of the working space. -/
theorem LayoutI.bounded {K : TCombCfg} (h : LayoutI K) :
    ∀ w ∈ ladWx K.L (own K.L.M.n), 0 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 := by
  intro w hw
  have := h.wk.le
  have := h.wk.tmp
  simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
  · exact ⟨Nat.zero_le _, h.lad.lay.le y (ladWs_slots K.L y hy)⟩
  · exact ⟨Nat.zero_le _, by dsimp only; omega_arith⟩
  · exact ⟨Nat.zero_le _, by dsimp only; omega_arith⟩

/-! ## What every iteration keeps -/

/-- What every iteration keeps: the working space, the modulus, the table,
zero, the scalar's bits, and the ladder's `a` and `3b` (in Montgomery's
form). -/
structure InputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (k : Nat)
    (s : State) : Prop where
  scr : Scr s base 4096
  far : Far s base 8192
  mod : ModOkW K.L.M 4096 C.p s.mem base
  table : TableMem s T (tableWords K C tbl)
  symbol : State.addr (s.syms K.tsym) = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ i < K.L.nbits, s.mem (off base (K.L.bits + i)) = if k.testBit i then 1 else 0
  coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p
  coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p

theorem InputsI.keep {K : TCombCfg} {C : Curve} {tbl : List (List (Nat × Nat))} {base T : Addr} {k : Nat}
    {s t : State} {rs : List Reg} (i : InputsI K C tbl base T k s) (h : LayoutI K)
    (hb : 4096 ≤ K.L.bits) (hend : K.L.bits + K.L.nbits ≤ 8192)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem)
    (syms : t.syms = s.syms) : InputsI K C tbl base T k t := by
  obtain ⟨lo, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, b⟩ := lo
  have hown := h.wk.le
  have nowrap := i.scr.nowrap
  have bounded := h.bounded
  obtain frame : Frame [⟨base, 4096⟩] s.mem t.mem := outside_frame
    (mem.outside (o := 0) (n := 4096) bounded) (Nat.le_refl _)
  obtain ro : ∀ x ∈ [K.L.S.a, K.L.S.b3], ∀ w ∈ ladWx K.L (own K.L.M.n), x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ladLay_apart_wx h.lad h.wk (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.lad.ro _ (by simp [ladRo]))
    · exact ladLay_apart_wx h.lad h.wk (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.lad.ro _ (by simp [ladRo]))
  obtain hmo : ∀ w ∈ ladWx K.L (own K.L.M.n), K.L.M.mo + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.M.mo := by
    intro w hw
    simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
    · exact (h.lad.lay.mo y (ladWs_slots K.L y hy)).symm
    · exact i.mod.sep
    · exact .inl h.wk.mo
  have hM := i.mod
  have hmo4 := hM.mo
  refine ⟨i.scr.of_rest keep r12, i.far.of_rest keep,
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by rw [mem.wordsVal hmo (by omega_using [hmo4, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩,
    i.table.of_frame (by rw [keep.rd, keep.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.zeroW (by omega_using [z, hown]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => .inr (by have := bounded w hw; omega_using [hb, this])) (by omega_using [hend, hj]),
      i.bits j hj]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [a, hown]), i.coeffA]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [b, hown]), i.coeffB]

/-! ## The signed entry -/

/-- `y = -y` if the digit is negative: `-y` into `D`'s `x` by the field's
subtraction from zero, then the selection by the sign's mask, which `sm`
computes. -/
theorem negateI_ok (K : TCombCfg) {s : State} {base : Addr} {m : Nat} {sm : Prog isa} (positive : Prop)
    [Decidable positive]
    (h : LayoutI K) (hs : Scr s base 4096) (hf : Far s base 8192)
    (hm : K.F.m = m) (hn : K.F.k = K.L.M.n) (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n m)
    (hz : wordsVal s.mem base K.zero K.L.M.n = 0) (hy : wordsVal s.mem base K.Q.y K.L.M.n < m)
    (hmask : ∀ u, Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u →
      Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem u.mem →
      WP isa sm u fun v =>
        v.gpr .r10 = (if positive then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] u v) :
    WP isa (.seq (VG.Impl.Weierstrass.Arm.Mont.subCall K.F K.neg K.zero K.Q.y K.u)
      (.seq sm (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg)))) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧
      Unch base ([(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] ++ [(K.Q.y, 8 * K.L.M.n)]) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      wordsVal t.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.Q.x K.L.M.n ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if positive then wordsVal s.mem base K.Q.y K.L.M.n else (m - wordsVal s.mem base K.Q.y K.L.M.n) % m) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n := by
  obtain ⟨lo, hqy, hqz, qap, nap, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap nap
  obtain ⟨rx, ry, rz, qx, qy, qz, ng, zr, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, -, qng⟩ := qap
  obtain ⟨nrx, nry, nrz, -⟩ := nap
  have hown := h.wk.le
  have nowrap := hs.nowrap
  obtain fm : VG.Proof.Weierstrass.Arm.Mont.ModOk K.F.k K.F.m := by rw [hn, hm]; exact hM
  refine WP.seq (WP.mono (VG.Proof.Weierstrass.Arm.Mont.subCall_ok fm hs hf
    (by rw [hn]; exact ng) (by rw [hn]; exact zr) (by rw [hn]; exact qy)
    (by rw [hn, hm, hz]; omega_using [hy]) (by rw [hn, hm]; exact hy)) fun u ⟨ku, yu⟩ => ?_)
  rw [hn, hm, hz, Nat.zero_add] at yu
  obtain ou := Outs.unch ku.mem
  rw [hn] at ou
  refine WP.seq (WP.mono (hmask u ku.rest ou) fun v ⟨mask, kv⟩ => ?_)
  obtain hsv := (hs.of_rest ku.rest (by decide)).of_rest kv.keep (by decide)
  obtain msk : v.gpr .r10 = if decide (¬positive) then BitVec.allOnes 32 else 0 := by
    rw [mask]
    by_cases hp : positive <;> simp [hp]
  refine WP.mono (selField_ok hsv (decide (¬positive)) msk
    (o := K.Q.y) (a := K.Q.y) (b := K.neg) (n := K.L.M.n)
    (by omega_using [qy, hown]) (by omega_using [qy, hown]) (by omega_using [ng, hown])
    (.inl (Nat.le_refl _)) (by omega_using [hqy, qng])) fun t ⟨yt, kt, ot⟩ => ?_
  obtain qold : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    rw [kv.mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    apply ou.wordsVal _ (by rcases hx with rfl | rfl | rfl <;> omega_using [qx, qy, qz, hown])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega_using [qng], .inl qx⟩
    · exact ⟨by omega_using [hqy, qng], .inl qy⟩
    · exact ⟨by omega_using [hqz, qng], .inl qz⟩
  refine ⟨ku.rest.trans ((kv.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])).trans
    (kt.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))), ?_, ?_, ?_, ?_, ?_⟩
  · have ov : Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem v.mem := by
      rw [kv.mem]; exact ou
    exact ov.trans ot.unch
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain negx : K.neg + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.neg := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ot.wordsVal (by omega_using [hqy, qx']) (by omega_using [lowx, hown]), kv.mem]
    apply ou.wordsVal _ (by omega_using [lowx, hown])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨negx.symm, .inl lowx⟩
  · rw [ot.wordsVal (by omega_using [hqy]) (by omega_using [qx, hown]), qold _ (by simp)]
  · rw [yt, kv.mem, yu]
    obtain qo := qold K.Q.y (by simp)
    rw [kv.mem] at qo
    rw [qo]
    by_cases hp : positive <;> simp [hp]
  · rw [ot.wordsVal (by omega_using [hqy, hqz]) (by omega_using [qz, hown]), qold _ (by simp)]

theorem unch_three {base : Addr} {o n : Nat} {m m' : Mem} (h : Unch base [(o, 24 * n)] m m') :
    Unch base [(o, 8 * n), (o + 8 * n, 8 * n), (o + 16 * n, 8 * n)] m m' := fun x hx => h x (by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
  omega_using [hx])

/-- What the entry writes is the ladder's. -/
theorem LayoutI.entry_cover {K : TCombCfg} (h : LayoutI K) :
    ∀ w ∈ [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] ++ [(K.Q.y, 8 * K.L.M.n)] ++
      [(K.Q.x, 8 * K.L.M.n), (K.Q.x + 8 * K.L.M.n, 8 * K.L.M.n), (K.Q.x + 16 * K.L.M.n, 8 * K.L.M.n)],
      ∃ v ∈ ladWx K.L (own K.L.M.n), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by
  obtain ⟨-, hqy, hqz, -⟩ := h.nums
  obtain qx : K.Q.x = K.L.T.x := by rw [h.qT]
  obtain qy : K.Q.y = K.L.T.y := by rw [h.qT]
  obtain qz : K.Q.z = K.L.T.z := by rw [h.qT]
  obtain mem : ∀ x ∈ [K.L.D.x, K.L.T.x, K.L.T.y, K.L.T.z], (x, 8 * K.L.M.n) ∈ ladWx K.L (own K.L.M.n) := by
    intro x hx
    apply mem_ladWx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> mem_list
  intro w hw
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mem K.L.D.x (by simp), by rw [h.negD], by rw [h.negD]⟩
  · exact ⟨_, own_ladWx K.L _, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, mem K.L.T.y (by simp), by rw [qy], by rw [qy]⟩
  · exact ⟨_, mem K.L.T.x (by simp), by rw [qx], by rw [qx]⟩
  · exact ⟨_, mem K.L.T.y (by simp), by rw [← hqy, qy], by rw [← hqy, qy]⟩
  · exact ⟨_, mem K.L.T.z (by simp), by rw [← hqz, qz], by rw [← hqz, qz]⟩

end VG.Proof.Weierstrass.Arm.TComb
