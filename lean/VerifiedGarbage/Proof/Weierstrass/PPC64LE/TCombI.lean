module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.LadderP
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.CombDigitW
import VerifiedGarbage.Proof.Weierstrass.Layout
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Mont.PPC64LE.Step

/-!
# The comb's `[k]G` with the addition inlined, on PPC64LE

`combI` (`Impl/Weierstrass/PPC64LE/TCombI.lean`), for coordinates of more
than 6 words, on the ladder's layout (`LayoutI`): what the inlined combs
(`TCombHI.lean`) share of it, its inputs (`InputsI`) and the sign of the
selected entry (`negateI_ok`).
-/

-- separate module: the comb of the curves of more than 6 words, which each one's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TComb

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The layout -/

/-- The ladder's layout, the entry selected to its `T` (contiguous), `-y`
in `D`'s `x`, zero in a slot the ladder does not write, and the addition's
slots apart. -/
structure LayoutI (K : TCombCfg) : Prop where
  lad : LadLayI K.L
  bitsE : K.L.bits + K.L.nbits ≤ 8192
  wx : ∀ w ∈ ladWx K.L, w.1 + w.2 ≤ 4096
  qT : K.Q = K.L.T
  qy : K.L.T.y = K.L.T.x + 8 * K.L.M.n
  qz : K.L.T.z = K.L.T.x + 16 * K.L.M.n
  negD : K.neg = K.L.D.x
  zeroLe : K.zero + 8 * K.L.M.n ≤ own K.L.M.n
  zero4 : K.zero % 4 = 0
  zeroW : ∀ w ∈ ladWx K.L, K.zero + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.zero
  apart : RcbApart K.L.S K.L.R K.L.T K.L.D

theorem mem_ladWx {L : LadderCfg} {x : Nat} (h : x ∈ ladWs L) : (x, 8 * L.M.n) ∈ ladWx L := by
  simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton]
  exact .inl (.inl ⟨x, h, rfl⟩)

theorem own_ladWx (L : LadderCfg) : (own L.M.n, 64 * L.M.n) ∈ ladWx L := by
  simp [ladWx]

/-- The numbers of the slots the entry uses. -/
theorem LayoutI.nums {K : TCombCfg} (h : LayoutI K) :
    own K.L.M.n + 64 * K.L.M.n = 4096 ∧
    (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z, K.neg, K.zero, K.L.S.a, K.L.S.b3],
      x + 8 * K.L.M.n ≤ own K.L.M.n ∧ x % 4 = 0) ∧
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
      x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := fun hx hy hne => hL.lay.lay.apart _ _ hx hy hne
  obtain le : ∀ {x}, x ∈ ladSlots K.L → x + 8 * K.L.M.n ≤ own K.L.M.n := fun hx => hL.lay.lay.le _ hx
  obtain hR := le (sl K.L.R.x (by simp))
  obtain hown := own_add K.L.M.n (by omega_using [hR])
  obtain qx : K.Q.x = K.L.T.x := by rw [h.qT]
  obtain qy : K.Q.y = K.L.T.y := by rw [h.qT]
  obtain qz : K.Q.z = K.L.T.z := by rw [h.qT]
  have hqy := h.qy
  have hqz := h.qz
  have nd := h.negD
  -- what differs from what
  obtain rT : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.L.T.x, K.L.T.y, K.L.T.z, K.L.D.x], x ≠ y :=
    fun x hx y hy e => hL.lay.rdt x hx (by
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
  refine ⟨hown, ?_, by rw [qy, qx, hqy], by rw [qz, qx, hqz], ?_, ?_, ?_⟩
  · intro x hx
    rw [qx, qy, qz, nd] at hx
    by_cases hz : x = K.zero
    · subst hz; exact ⟨h.zeroLe, h.zero4⟩
    obtain hx' := sl x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h | h | h | h | h
      all_goals first | exact absurd h hz | simp only [h, true_or, or_true])
    exact ⟨le hx', hL.al x hx'⟩
  · have tx := sl K.L.T.x (by simp)
    obtain ty := sl K.L.T.y (by simp)
    obtain tz := sl K.L.T.z (by simp)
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

/-! ## What every iteration keeps -/

/-- What every iteration keeps: the working space, the table, zero, the
scalar's bits, and the ladder's `a` and `3b` (in Montgomery's form). -/
structure InputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (k : Nat)
    (s : State) : Prop where
  wsr : WsReg s base
  table : TableMem s T (tableWords K C tbl)
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ i < K.L.nbits, s.mem (off base (K.L.bits + i)) = if k.testBit i then 1 else 0
  coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p
  coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p

theorem InputsI.keep {K : TCombCfg} {C : Curve} {tbl : List (List (Nat × Nat))} {base T : Addr} {k : Nat}
    {s t : State} {rs : List Reg} (i : InputsI K C tbl base T k s) (h : LayoutI K)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (ladWx K.L) s.mem t.mem)
    (syms : t.syms = s.syms) : InputsI K C tbl base T k t := by
  obtain ⟨-, lo, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, ⟨b, -⟩⟩ := lo
  obtain ho := own_lt K.L.M.n
  have nowrap := i.wsr.nowrap
  obtain ro : ∀ x ∈ [K.L.S.a, K.L.S.b3], ∀ w ∈ ladWx K.L, x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.lad.lay.ro _ (by simp [ladRo]))
    · exact h.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.lad.lay.ro _ (by simp [ladRo]))
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem
    (fun w hw => by have := h.wx w hw; omega_using [this]) hd, by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.zeroW (by omega_using [z, ho]), i.zero]
  · intro j hj
    rw [mem.byte (h.lad.bits_wx hj) (by have := h.bitsE; omega_using [hj, this]), i.bits j hj]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [a, ho]), i.coeffA]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [b, ho]), i.coeffB]

/-! ## The signed entry -/

/-- `y = -y` if the digit is negative: `-y` into `D`'s `x` by the field's
subtraction from zero, then the selection by the sign's mask, which `sm`
computes. -/
theorem negateI_ok (K : TCombCfg) {s : State} {base : Addr} {m : Nat} {sm : Prog isa} (positive : Prop)
    [Decidable positive]
    (h : LayoutI K) (hw : WsReg s base) (hm : K.F.m = m) (hn : K.F.k = K.L.M.n) (hM : ModOk K.L.M.n m)
    (hz : wordsVal s.mem base K.zero K.L.M.n = 0) (hy : wordsVal s.mem base K.Q.y K.L.M.n < m)
    (hmask : ∀ u, Rk fnClob s u → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem u.mem →
      WP isa sm u fun v =>
        v.gpr .r10 = (if positive then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] u v ∧ v.mem = u.mem) :
    WP isa (.seq (subCall K.F K.neg K.zero K.Q.y) (.seq sm (.block (sel K.L.M.n K.Q.y K.Q.y K.neg)))) s
      fun t =>
      Rk fnClob s t ∧
      Unch base ([(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] ++ [(K.Q.y, 8 * K.L.M.n)]) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      wordsVal t.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.Q.x K.L.M.n ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if positive then wordsVal s.mem base K.Q.y K.L.M.n else (m - wordsVal s.mem base K.Q.y K.L.M.n) % m) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n := by
  obtain ⟨hown, lo, hqy, hqz, qap, nap, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap nap
  obtain ⟨⟨rx, -⟩, ⟨ry, -⟩, ⟨rz, -⟩, ⟨qx, qx4⟩, ⟨qy, qy4⟩, ⟨qz, -⟩, ⟨ng, ng4⟩, ⟨zr, -⟩, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, -, qng⟩ := qap
  obtain ⟨nrx, nry, nrz, -⟩ := nap
  have nowrap := hw.nowrap
  obtain fm : ModOk K.F.k K.F.m := by rw [hn, hm]; exact hM
  refine WP.seq (WP.mono (subCall_ok fm hw (by rw [hn]; omega_using [hown, rx, ry, rz, qx, qy, qz, ng, ng4, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by rw [hn]; omega_using [hown, rx, ry, rz, qx, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by rw [hn]; omega_using [hown, hqy, rx, ry, rz, qx, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz])
    (by rw [hn, hm, hz]; exact hM.m0) (by rw [hn, hm]; exact hy)) fun u ⟨ku, yu⟩ => ?_)
  rw [hn, hm, hz, Nat.zero_add] at yu
  obtain ou : Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem u.mem := by
    have := ku.mem; rw [hn] at this; exact this
  obtain wu := hw.of_rk (ku.rk (rs := fnClob))
  refine WP.seq (WP.mono (hmask u (ku.rk) ou) fun v ⟨mask, kv, mv⟩ => ?_)
  obtain wv := wu.of_kp kv
  obtain msk : v.gpr .r10 = if decide (¬positive) then BitVec.allOnes 64 else 0 := by
    rw [mask]; by_cases hp : positive <;> simp [hp]
  refine WP.mono (sel_ok (decide (¬positive)) K.L.M.n (o := K.Q.y) (a := K.Q.y) (b := K.neg) wv.ws wv.at3 msk
    qy4 qy4 ng4 (by omega_using [hown, hqy, rx, ry, rz, qx, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by omega_using [hown, hqy, rx, ry, rz, qx, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by omega_using [hown, rx, ry, rz, qx, qy, qz, ng, ng4, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (.inl (Nat.le_refl _))
    (by omega_using [hown, hqy, rx, ry, rz, qx, qy, qy4, qz, ng, ng4, zr, qrx, qry, qrz, qng, nrx, nry, nrz])) fun t ⟨yt, kt, ot⟩ => ?_
  obtain qold : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    rw [mv]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    apply ou.wordsVal _ (by rcases hx with rfl | rfl | rfl <;> omega_using [hown, qx, qy, qz])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hx with rfl | rfl | rfl <;> exact ⟨by omega_using [hqy, hqz, qng], .inl (by omega_using [qx, qy, qz])⟩
  refine ⟨(ku.rk).trans ((kv.rk (by decide)).trans (kt.rk (by decide))), ?_, ?_, ?_, ?_, ?_⟩
  · have ov : Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem v.mem := by rw [mv]; exact ou
    exact ov.trans ot.unch
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain negx : K.neg + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.neg := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ot.wordsVal (by omega_using [hown, hqy, rx, ry, rz, qx, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz, hx, lowx, negx, qx']) (by omega_using [hown, rx, ry, rz, qx, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz, hx, lowx, negx, qx']), mv]
    apply ou.wordsVal _ (by omega_using [hown, rx, ry, rz, qx, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz, hx, lowx, negx, qx'])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨negx.symm, .inl (by omega_using [hown, rx, ry, rz, qx, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz, hx, lowx, negx, qx'])⟩
  · rw [ot.wordsVal (by omega_using [hown, hqy, rx, ry, rz, qx, qx4, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by omega_using [hown, rx, ry, rz, qx, qx4, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]), qold _ (by simp)]
  · rw [yt, mv, yu]
    obtain qo := qold K.Q.y (by simp)
    rw [mv] at qo
    rw [qo]
    by_cases hp : positive <;> simp [hp]
  · rw [ot.wordsVal (by omega_using [hown, hqy, hqz, rx, ry, rz, qx, qy, qy4, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]) (by omega_using [hown, hqz, rx, ry, rz, qx, qy, qz, ng, zr, qrx, qry, qrz, qng, nrx, nry, nrz]), qold _ (by simp)]

theorem unch_three {base : Addr} {o n : Nat} {m m' : Mem} (h : Unch base [(o, 24 * n)] m m') :
    Unch base [(o, 8 * n), (o + 8 * n, 8 * n), (o + 16 * n, 8 * n)] m m' := fun x hx => h x (by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
  omega_using [hx])

/-- What the entry writes is the ladder's. -/
theorem LayoutI.entry_cover {K : TCombCfg} (h : LayoutI K) :
    ∀ w ∈ [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] ++ [(K.Q.y, 8 * K.L.M.n)] ++
      [(K.Q.x, 8 * K.L.M.n), (K.Q.x + 8 * K.L.M.n, 8 * K.L.M.n), (K.Q.x + 16 * K.L.M.n, 8 * K.L.M.n)],
      ∃ v ∈ ladWx K.L, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by
  obtain qx : K.Q.x = K.L.T.x := by rw [h.qT]
  obtain qy : K.Q.y = K.L.T.y := by rw [h.qT]
  obtain mem : ∀ x ∈ [K.L.D.x, K.L.T.x, K.L.T.y, K.L.T.z], (x, 8 * K.L.M.n) ∈ ladWx K.L := by
    intro x hx
    apply mem_ladWx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> mem_list
  intro w hw
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mem K.L.D.x (by simp), by rw [h.negD], by rw [h.negD]⟩
  · exact ⟨_, own_ladWx K.L, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, mem K.L.T.y (by simp), by rw [qy], by rw [qy]⟩
  · exact ⟨_, mem K.L.T.x (by simp), by rw [qx], by rw [qx]⟩
  · exact ⟨_, mem K.L.T.y (by simp), by rw [qx, h.qy], by rw [qx, h.qy]⟩
  · exact ⟨_, mem K.L.T.z (by simp), by rw [qx, h.qz], by rw [qx, h.qz]⟩

end VG.Proof.Weierstrass.PPC64LE.TComb
