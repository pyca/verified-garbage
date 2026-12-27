module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.LadderP
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Weierstrass.Comb
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Mont.PPC64LE.Const
import VerifiedGarbage.Proof.Mont.PPC64LE.Csub
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
public import VerifiedGarbage.Proof.Weierstrass.CombDigitW
public import VerifiedGarbage.Proof.Mont.PPC64LE.Words
import VerifiedGarbage.Proof.Weierstrass.CombDigitTopW
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.MontFn
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes

/-!
# The comb's `[k]G`, on PPC64LE

As on 32-bit ARM (`Proof/Weierstrass/Arm/TCombCorrect.lean` and the modules
it imports): the side conditions of a comb (`Config`), what every iteration
keeps (`Inputs`), the signed entry, the addition, an iteration, and
`comb_ok`: `R = [k]G`, reduced, with only the registers of `powClob` and the
memory of `writes` changed. The selection of an entry (`selectTable_ok`)
and the digits (`digit_ok`, `signMask_ok`) are 32-bit ARM's
(`Proof/Weierstrass/Arm/TCombSelect.lean`, `TCombDigit.lean`, `TCombSign.lean`).
-/

-- separate module: the comb of every curve on PPC64LE, which each curve's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TComb

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open VG.PPC64LE.Bytes (exec_mtvsrd exec_vsel)
open Spec.Weierstrass

/-! ## The layout -/

/-- `R`, zero and `-y` lie below the point functions' slots, at multiples of
4, apart from each other (but `R`'s coordinates, which are apart from each
other), on the ladder's layout. -/
structure Layout (K : TCombCfg) : Prop where
  point : LadPtLay K.L
  low : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.zero, K.neg], x + 8 * K.L.M.n ≤ oAt K.L.M.n
  al : K.zero % 4 = 0 ∧ K.neg % 4 = 0
  negApart : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.zero], K.neg + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.neg
  zeroApart : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], K.zero + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.zero
  /-- The entry is selected to the point functions' `Q`. -/
  qAt : K.qBase = qAt K.L.M.n

/-- What the comb writes: `R`, `-y`, and the point functions' slots and own
working space (with the field functions' own working space in it). -/
def writes (K : TCombCfg) : List (Nat × Nat) :=
  [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n), (K.neg, 8 * K.L.M.n),
    (oAt K.L.M.n, 4096 - oAt K.L.M.n)]

/-- What an iteration writes: also, the point functions' `O`, `P` and `Q`
and their own working space, but not their `a` and `3b`. -/
def loopWrites (K : TCombCfg) : List (Nat × Nat) :=
  [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n), (K.neg, 8 * K.L.M.n),
    (oAt K.L.M.n, 72 * K.L.M.n), (ownAt K.L.M.n, 4096 - ownAt K.L.M.n)]

/-- `lay_nums` without the alignment of `ownAt`: a fact about a remainder in the context makes every
`omega` after it several times slower, and no proof here needs this one. -/
private theorem lay_lin {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ownAt k + 64 + 6 * elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ elemBytes k = 8 * k ∧
    b3At k + elemBytes k = ownAt k ∧ aAt k + elemBytes k = b3At k ∧
    qAt k + 3 * elemBytes k = aAt k ∧ pAt k + 3 * elemBytes k = qAt k ∧
    oAt k + 3 * elemBytes k = pAt k ∧ 1000 ≤ oAt k :=
  let ⟨a, b, c, d, e, f, g, h, i, _⟩ := lay_nums hk3 hk6
  ⟨a, b, c, d, e, f, g, h, i⟩

theorem Layout.loop_cover {K : TCombCfg} (h : Layout K) :
    ∀ r ∈ loopWrites K, ∃ t ∈ writes K, t.1 ≤ r.1 ∧ r.1 + r.2 ≤ t.1 + t.2 := by
  obtain ⟨-, -, -, -, ha, hq, hp, ho, -, -⟩ := lay_nums h.point.k3 h.point.k6
  have := lay_lin h.point.k3 h.point.k6
  intro r hr
  simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
  all_goals exact ⟨(oAt K.L.M.n, 4096 - oAt K.L.M.n), by simp [writes], by dsimp only; omega_arith,
    by dsimp only; omega_arith⟩

theorem Layout.bounded {K : TCombCfg} (h : Layout K) : ∀ r ∈ writes K, r.1 + r.2 ≤ 4096 := by
  have := lay_lin h.point.k3 h.point.k6
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  intro r hr
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega_arith)

theorem Layout.loop_bounded {K : TCombCfg} (h : Layout K) : ∀ r ∈ loopWrites K, r.1 + r.2 ≤ 4096 :=
  fun r hr => by
    obtain ⟨t, ht, h1, h2⟩ := h.loop_cover r hr
    exact Nat.le_trans h2 (h.bounded t ht)

/-- The point functions' slots, by layout. -/
theorem Q_eq {K : TCombCfg} (h : Layout K) : K.Q = ⟨qAt K.L.M.n, qAt K.L.M.n + elemBytes K.L.M.n,
    qAt K.L.M.n + 2 * elemBytes K.L.M.n⟩ := by
  simp only [TCombCfg.Q, ptAt, h.qAt]

/-! ## The table -/

/-- The table's words, readable at `T`. -/
structure TableMem (s : State) (T : Addr) (ws : List (BitVec 64)) : Prop where
  fit : T.toNat + 8 * ws.length ≤ 2 ^ 64
  readable : InRegions (s.rd ++ s.wr) T (8 * ws.length)
  words : ∀ i < ws.length, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = ws.getD i 0

/-- A word in a region apart from the working space survives a change in it. -/
theorem _root_.VG.Proof.Weierstrass.Unch.far_word {base X : Addr} {W : List (Nat × Nat)} {m m' : Mem} (h : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) {L d : Nat} (hd : Region.Disjoint ⟨X, L⟩ ⟨base, 8192⟩)
    (hdl : d + 8 ≤ L) (hfit : X.toNat + L ≤ 2 ^ 64) : word m' X d = word m X d := by
  refine (Mem.readW_congr fun i hi => (h.far fun w hw => ?_).symm).symm
  obtain hw' := hW w hw
  obtain hin : ((off X d + BitVec.ofNat 64 i) - X).toNat + 1 ≤ L := by
    rw [VG.Offset.add_add, VG.Offset.add_sub_cancel_left]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hdl, hfit, hi])]
    omega_using [hdl, hi]
  obtain hn : ¬ ((off X d + BitVec.ofNat 64 i) - base).toNat + 1 ≤ 8192 := fun h' => hd _ hin h'
  simp only [ofs]
  omega_using [hw', hn]

theorem TableMem.unch {s t : State} {T base : Addr} {ws : List (BitVec 64)} {W : List (Nat × Nat)}
    (h : TableMem s T ws) (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩) :
    TableMem t T ws :=
  ⟨h.fit, hr ▸ h.readable, fun i hi => by
    rw [← h.words i hi]
    exact hU.far_word hW (d := 8 * i) hd (by omega_using [hi]) h.fit⟩

theorem table_bytes {n R p H J : Nat} {tbl : List (List (Nat × Nat))}
    (hJ : tbl.length = J) (hH : ∀ j < J, (tbl.getD j []).length = H) :
    8 * (tcombWords n R p tbl).length = 16 * n * H * J := by
  rw [tcombWords_length hJ hH]
  calc
    8 * (J * (H * (2 * n))) = 8 * (2 * (n * (H * J))) := by ac_rfl
    _ = (8 * 2) * (n * (H * J)) := (Nat.mul_assoc _ _ _).symm
    _ = 16 * n * H * J := by
      rw [show (8 * 2 : Nat) = 16 by decide]
      simp only [Nat.mul_assoc]

/-! ## The mask of an equality -/

theorem zero_test_bit (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (x - 1) >>> 63 = if x = 0#64 then 1 else 0 := by
  by_cases h : x = 0#64
  · subst h; decide
  · have h0 : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    simp only [h, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
      show (1 : BitVec 64).toNat = 1 from rfl]
    show _ = 0
    omega_using [hx, h0]

theorem equality_mask {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    0#64 - (((a ^^^ b) - 1) >>> 63) = if a = b then BitVec.allOnes 64 else 0 := by
  obtain hx : (a ^^^ b).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow ha hb
  rw [zero_test_bit _ hx]
  by_cases h : a = b
  · subst h; simp only [BitVec.xor_self, ↓reduceIte]; decide
  · have hn : a ^^^ b ≠ 0#64 := fun e => h (BitVec.xor_eq_zero_iff.mp e)
    simp only [hn, h, ↓reduceIte]; decide

theorem ofNat64_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    obtain e := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using e
  · intro h; rw [h]

theorem sub_zero_iff (x y : BitVec 64) : x - y = 0#64 ↔ x = y := by
  constructor
  · intro h
    obtain e := congrArg (fun z : BitVec 64 => z + y) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using e
  · intro h; rw [h, BitVec.sub_self]

theorem sub_ne_zero_dec {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y != 0) = decide (x ≠ y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 64 x - BitVec.ofNat 64 y ≠ 0#64 := fun h0 =>
      h ((ofNat64_eq hx hy).mp ((sub_zero_iff _ _).mp h0))
    simp [hne, h]

/-- The mask of `r9 = idx` into `r10`. -/
theorem eqMask_ok {s : State} {idx : Reg} :
    WP isa (.block (TCombCfg.eqMask idx)) s fun t =>
      t.gpr .r10 = 0#64 - (((s.gpr .r9 ^^^ s.gpr idx) - 1) >>> 63) ∧ Kp [.r5, .r10] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.eqMask
  refine wp_step exec_logic ?_
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step (exec_lsr_d (by decide)) ?_
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_sub (WP.block_nil ?_)
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

/-- The mask of `a = m`, for numbers below `2^63`. -/
theorem eqMask_val {a m : Nat} (ha : a < 2 ^ 63) (hm : m < 2 ^ 63) :
    0#64 - (((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 m) - 1) >>> 63) =
      if decide (a = m) then BitVec.allOnes 64 else 0 := by
  rw [equality_mask (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ha])]; exact ha)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hm])]; exact hm)]
  simp only [ofNat64_eq (by omega_using [ha] : a < 2 ^ 64) (by omega_using [hm] : m < 2 ^ 64), decide_eq_true_eq]

/-- Numbers whose words agree are equal. -/
theorem wordsVal_congr_words {m m' : Mem} {a a' : Addr} {d d' : Nat} :
    ∀ {n : Nat}, (∀ i < n, word m a (d + 8 * i) = word m' a' (d' + 8 * i)) →
      wordsVal m a d n = wordsVal m' a' d' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [wordsVal]
    obtain h0 := h 0 (by omega_using [])
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, wordsVal_congr_words (n := n) (d := d + 8) (d' := d' + 8) fun i hi => by
      have := h (i + 1) (by omega_using [hi])
      rw [show d + 8 + 8 * i = d + 8 * (i + 1) by omega_using [], show d' + 8 + 8 * i = d' + 8 * (i + 1) by omega_using []]
      exact this]

/-- A number whose words are zero is zero. -/
theorem wordsVal_zero_words {m : Mem} {a : Addr} {d : Nat} :
    ∀ {n : Nat}, (∀ i < n, word m a (d + 8 * i) = 0) → wordsVal m a d n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [wordsVal]
    obtain h0 := h 0 (by omega_using [])
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, wordsVal_zero_words (n := n) (d := d + 8) fun i hi => by
      rw [show d + 8 + 8 * i = d + 8 * (i + 1) by omega_using []]; exact h (i + 1) (by omega_using [hi])]
    rfl

/-! ## The scan, in vector registers -/

theorem accV_ne (i : Nat) : TCombCfg.accV i ≠ .v18 ∧ TCombCfg.accV i ≠ .v19 := by
  unfold TCombCfg.accV; split <;> decide

theorem accV_inj : ∀ i < 18, ∀ j < 18, TCombCfg.accV i = TCombCfg.accV j → i = j := by decide

theorem exec_splatW0 {s : State} {d n : VReg} :
    exec (.vop (.splat true d n 0)) s = some (s.writeV d (ofVWords fun _ => vword (s.vpr n) 0)) := rfl

theorem exec_vxorSelf {s : State} {d : VReg} :
    exec (.vop (.logic .xor d d d)) s = some (s.writeV d 0) := by
  show some (s.writeV d (s.vpr d ^^^ s.vpr d)) = _
  rw [BitVec.xor_self]; rfl

theorem vword_mask (b : Bool) (u : BitVec 64) :
    vword ((if b then BitVec.allOnes 64 else 0) ++ u) 0 = if b then BitVec.allOnes 32 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain h1 : ¬ (96 + j < 64) := by omega_using []
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, vword, BitVec.getLsbD_extractLsb', hj, decide_true,
      Bool.true_and, BitVec.getLsbD_append, h1]
    simp
  · simp only [↓reduceIte, vword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
      BitVec.getLsbD_append, h1, BitVec.getLsbD_allOnes]
    simp only [decide_eq_true_eq]; omega_using [hj]

theorem splat_const (b : Bool) :
    ofVWords (fun _ => if b then BitVec.allOnes 32 else 0) = if b then BitVec.allOnes 128 else 0 := by
  cases b <;> decide

theorem swapDwords_zero : swapDwords (0 : BitVec 128) = 0 := by decide

theorem sel_ite (a b : BitVec 128) (c : Bool) :
    (a &&& ~~~(if c then BitVec.allOnes 128 else 0)) ||| (b &&& (if c then BitVec.allOnes 128 else 0)) =
      if c then b else a := by
  cases c
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hj, decide_true, Bool.true_and]
    simp
  · simp only [ite_true, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or, BitVec.and_allOnes]

/-- The mask of `r9 = idx` into `r10`, and `r5 = 0`. -/
theorem eqMask_ok' {s : State} {idx : Reg} :
    WP isa (.block (TCombCfg.eqMask idx)) s fun t =>
      t.gpr .r10 = 0#64 - (((s.gpr .r9 ^^^ s.gpr idx) - 1) >>> 63) ∧ t.gpr .r5 = 0 ∧
      Kp [.r5, .r10] s t ∧ t.mem = s.mem ∧ t.vpr = s.vpr := by
  unfold TCombCfg.eqMask
  refine wp_step exec_logic ?_
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step (exec_lsr_d (by decide)) ?_
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_sub (WP.block_nil ?_)
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true]
    rfl
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

/-- The mask `r10` splat to `v19`. -/
theorem vMask_ok {s : State} (b : Bool) (hc : s.gpr .r10 = if b then BitVec.allOnes 64 else 0) :
    WP isa (.block TCombCfg.vMask) s fun t =>
      t.vpr .v19 = (if b then BitVec.allOnes 128 else 0) ∧
      (∀ v, v ≠ .v19 → t.vpr v = s.vpr v) ∧ Kp [] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.vMask
  refine wp_step exec_mtvsrd ?_
  refine wp_step exec_splatW0 (WP.block_nil ?_)
  refine ⟨?_, fun v hv => ?_, ⟨fun r _ => rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [vpr_writeV, ite_true, hc, vword_mask, splat_const]
  · simp only [vpr_writeV, hv, ite_false]

/-- Chunk `i`: the 16 bytes at `r8 = X` into accumulator `i` under the mask. -/
theorem selectChunk_ok (i : Nat) {s : State} {X : Addr} (hX : s.gpr .r8 = X) (h5 : s.gpr .r5 = 0)
    (hr : InRegions (s.rd ++ s.wr) X 16) (b : Bool) (hm : s.vpr .v19 = if b then BitVec.allOnes 128 else 0) :
    WP isa (.block (TCombCfg.selectChunk i)) s fun t =>
      t.vpr (TCombCfg.accV i) = (if b then swapDwords (s.mem.read X 16) else s.vpr (TCombCfg.accV i)) ∧
      (∀ v, v ≠ TCombCfg.accV i → v ≠ .v18 → t.vpr v = s.vpr v) ∧
      t.gpr .r8 = X + BitVec.ofNat 64 16 ∧ Kp [.r8] s t ∧ t.mem = s.mem := by
  obtain ne := accV_ne i
  unfold TCombCfg.selectChunk
  refine wp_step (exec_lxvd2x .v18 .r8 .r5 s (by decide) (by rw [hX, h5]; simpa using hr)) ?_
  refine wp_step (exec_addi (by decide) (by decide)) ?_
  refine wp_step exec_vsel (WP.block_nil ?_)
  refine ⟨?_, fun v hv h18 => ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [vpr_writeV, vpr_write, ite_true, ne.1, ite_false, show VReg.v19 ≠ .v18 by decide,
      hm, sel_ite, hX, h5]
    simp
  · simp only [vpr_writeV, vpr_write, hv, h18, ite_false]
  · simp only [gpr_writeV, write_gpr, ite_true, hX]
  · simp only [List.mem_singleton] at hr
    simp only [gpr_writeV, write_gpr, hr, ite_false]

/-- The first `k` chunks of the entry at `r8 = X`. -/
theorem selectChunks_ok {s : State} {X : Addr} (hX : s.gpr .r8 = X) (h5 : s.gpr .r5 = 0)
    (b : Bool) (hm : s.vpr .v19 = if b then BitVec.allOnes 128 else 0) :
    ∀ k, k ≤ 18 → InRegions (s.rd ++ s.wr) X (16 * k) →
    WP isa (.block ((List.range k).flatMap TCombCfg.selectChunk)) s fun t =>
      (∀ i < k, t.vpr (TCombCfg.accV i) =
        if b then swapDwords (s.mem.read (X + BitVec.ofNat 64 (16 * i)) 16) else s.vpr (TCombCfg.accV i)) ∧
      (∀ v, (∀ i < k, v ≠ TCombCfg.accV i) → v ≠ .v18 → t.vpr v = s.vpr v) ∧
      t.gpr .r8 = X + BitVec.ofNat 64 (16 * k) ∧ Kp [.r8] s t ∧ t.mem = s.mem
  | 0, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
      by rw [hX]; exact (BitVec.add_zero X).symm, Kp.refl _ _, rfl⟩
  | k + 1, hk, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine wp_append (WP.mono (selectChunks_ok hX h5 b hm k (by omega_using [hk])
      (by simpa using CallLay.inRegions_sub (off := 0) (l := 16 * k) hr (by omega_using []) (by omega_using [hk])))
      fun s₁ ⟨v₁, f₁, p₁, k₁, m₁⟩ => ?_)
    obtain hr₁ : InRegions (s₁.rd ++ s₁.wr) (X + BitVec.ofNat 64 (16 * k)) 16 := by
      rw [k₁.rd, k₁.wr]
      exact CallLay.inRegions_sub (off := 16 * k) (l := 16) hr (by omega_using []) (by omega_using [hk])
    obtain hm₁ : s₁.vpr .v19 = if b then BitVec.allOnes 128 else 0 := by
      rw [f₁ _ (fun i _ => fun e => (accV_ne i).2 e.symm) (by decide)]; exact hm
    refine WP.mono (selectChunk_ok k p₁ (by rw [k₁.g]; exact h5) hr₁ b hm₁)
      fun s₂ ⟨v₂, f₂, p₂, k₂, m₂⟩ => ?_
    refine ⟨fun i hi => ?_, fun v hv h18 => ?_, ?_, k₁.trans k₂, by rw [m₂, m₁]⟩
    · by_cases hik : i < k
      · have hne : TCombCfg.accV i ≠ TCombCfg.accV k := fun e => by
          have := accV_inj i (by omega_using [hk, hi]) k (by omega_using [hk]) e; omega_using [hik, this]
        rw [f₂ _ hne (accV_ne i).1, v₁ i hik]
      · obtain rfl : i = k := by omega_using [hi, hik]
        rw [v₂, m₁, f₁ _ (fun j hj e => by
          have := accV_inj j (by omega_using [hk, hj]) i (by omega_using [hk]) e.symm; omega_using [hj, this]) (accV_ne i).1]
    · rw [f₂ _ (hv k (by omega_using [])) h18, f₁ _ (fun i hi => hv i (by omega_using [hi])) h18]
    · rw [p₂, VG.Offset.add_add, show 16 * k + 16 = 16 * (k + 1) by omega_using []]

/-- Entry `m` (in `r7`, its bytes at `r8 = X`) of the row, for the magnitude
`a` in `r9`: its chunks selected into the accumulators if `a = m`, then the
next entry. -/
theorem selectBody_ok (K : TCombCfg) {s : State} {X : Addr} {a m : Nat}
    (hX : s.gpr .r8 = X) (hn : K.L.M.n ≤ 18) (hr : InRegions (s.rd ++ s.wr) X (16 * K.L.M.n))
    (ha : a < 2 ^ 63) (hm : m < 2 ^ 63) (ga : s.gpr .r9 = BitVec.ofNat 64 a)
    (gm : s.gpr .r7 = BitVec.ofNat 64 m) (hH : K.H + 1 ≤ 2 ^ 15) :
    WP isa (.block K.selectBody) s fun t =>
      (∀ i < K.L.M.n, t.vpr (TCombCfg.accV i) =
        if a = m then swapDwords (s.mem.read (X + BitVec.ofNat 64 (16 * i)) 16)
        else s.vpr (TCombCfg.accV i)) ∧
      Kp [.r4, .r5, .r6, .r7, .r8, .r10] s t ∧ t.mem = s.mem ∧
      t.gpr .r8 = X + BitVec.ofNat 64 (16 * K.L.M.n) ∧
      t.gpr .r7 = BitVec.ofNat 64 (m + 1) ∧
      t.gpr .r6 = BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (K.H + 1) := by
  unfold TCombCfg.selectBody
  rw [List.append_assoc, List.append_assoc]
  refine wp_append (WP.mono (eqMask_ok' (s := s) (idx := .r7)) fun s₁ ⟨v₁, z₁, k₁, mem₁, vp₁⟩ => ?_)
  obtain cm₁ : s₁.gpr .r10 = if decide (a = m) then BitVec.allOnes 64 else 0 := by
    rw [v₁, ga, gm, eqMask_val ha hm]
  refine wp_append (WP.mono (vMask_ok _ cm₁) fun s₂ ⟨M₂, f₂, k₂, mem₂⟩ => ?_)
  refine wp_append (WP.mono (selectChunks_ok (s := s₂) (X := X) (by rw [k₂.g, k₁.g]; exact hX)
    (by rw [k₂.g]; exact z₁) _ M₂ K.L.M.n hn (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]; exact hr))
    fun s₃ ⟨v₃, _, p₃, k₃, mem₃⟩ => ?_)
  obtain g₇ : s₃.gpr .r7 = BitVec.ofNat 64 m := by rw [k₃.g, k₂.g, k₁.g]; exact gm
  refine wp_step (exec_addi (by decide) (by decide)) ?_
  refine wp_step (exec_subi (by decide) hH) (WP.block_nil ?_)
  simp only [write_gpr, write_mem, vpr_write, reduceCtorEq, ite_false, ite_true]
  obtain g₇' : s₃.gpr .r7 + BitVec.ofNat 64 1 = BitVec.ofNat 64 (m + 1) := by
    rw [g₇]; exact (BitVec.ofNat_add _ _).symm
  refine ⟨fun i hi => ?_, ((k₁.mono (by decide)).trans ((k₂.mono (by decide)).trans (k₃.mono (by decide)))).trans
      ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, by rw [mem₃, mem₂, mem₁], by rw [p₃], g₇', by rw [g₇']⟩
  · rw [v₃ i hi, mem₂, mem₁, f₂ _ (accV_ne i).2, vp₁]
    simp only [decide_eq_true_eq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.2.2.1, hr.2.2.2.1, ite_false]

/-- What the scan keeps after the entries before `m`: the accumulators hold
the entry of magnitude `a` if it was among them, zeros if not. -/
structure ScanInv (K : TCombCfg) (X : Addr) (s₀ : State) (a m : Nat) (s : State) : Prop where
  ptr : s.gpr .r8 = X + BitVec.ofNat 64 (16 * K.L.M.n * (m - 1))
  index : s.gpr .r7 = BitVec.ofNat 64 m
  keep : Kp [.r4, .r5, .r6, .r7, .r8, .r10] s₀ s
  mem : s.mem = s₀.mem
  val : ∀ i < K.L.M.n, s.vpr (TCombCfg.accV i) =
    if 1 ≤ a ∧ a < m then swapDwords (s₀.mem.read (X + BitVec.ofNat 64 (16 * K.L.M.n * (a - 1) + 16 * i)) 16)
    else 0

theorem prefix_step {α : Type} [Zero α] {a m : Nat} (hm : 1 ≤ m) (f : Nat → α) :
    (if a = m then f m else if 1 ≤ a ∧ a < m then f a else 0) =
      if 1 ≤ a ∧ a < m + 1 then f a else 0 := by
  by_cases h : a = m
  · subst a; simp only [↓reduceIte, hm, true_and, Nat.lt_succ_self]
  · have he : (1 ≤ a ∧ a < m) ↔ (1 ≤ a ∧ a < m + 1) := by omega_using [h]
    simp only [h, ↓reduceIte, he]

/-- The row of `H` entries at `X`, in the table's region. -/
structure RowOk (K : TCombCfg) (s : State) (base X : Addr) : Prop where
  fit : X.toNat + 16 * K.L.M.n * K.H ≤ 2 ^ 64
  readable : InRegions (s.rd ++ s.wr) X (16 * K.L.M.n * K.H)
  apart : Region.Disjoint ⟨X, 16 * K.L.M.n * K.H⟩ ⟨base, 8192⟩

theorem scan_step (K : TCombCfg) {s₀ s : State} {base X : Addr} {a m : Nat}
    (R : RowOk K s₀ base X) (hn : K.L.M.n ≤ 18)
    (hH : K.H + 1 ≤ 2 ^ 15) (ha : a ≤ K.H) (ga : s₀.gpr .r9 = BitVec.ofNat 64 a)
    (hm : 1 ≤ m) (mh : m ≤ K.H) (I : ScanInv K X s₀ a m s) :
    WP isa (.block K.selectBody) s fun t => ScanInv K X s₀ a (m + 1) t ∧
      t.gpr .r6 = BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (K.H + 1) := by
  obtain hmul : 16 * K.L.M.n * (m - 1) + 16 * K.L.M.n ≤ 16 * K.L.M.n * K.H := by
    calc
      16 * K.L.M.n * (m - 1) + 16 * K.L.M.n = 16 * K.L.M.n * m := by
        rw [← Nat.mul_succ]; congr 1; omega_using [hm]
      _ ≤ 16 * K.L.M.n * K.H := Nat.mul_le_mul_left _ mh
  have fitR := R.fit
  obtain hb : 16 * K.L.M.n * K.H ≤ 16 * K.L.M.n * 2 ^ 15 := Nat.mul_le_mul_left _ (by omega_using [hH])
  obtain er : InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 (16 * K.L.M.n * (m - 1))) (16 * K.L.M.n) := by
    rw [I.keep.rd, I.keep.wr]
    exact CallLay.inRegions_sub R.readable hmul (by omega_using [hn, hb])
  refine WP.mono (selectBody_ok K (a := a) (m := m) I.ptr hn er
    (by omega_using [hH, ha]) (by omega_using [hH, mh]) (by rw [I.keep.g]; exact ga) I.index hH)
    fun t ⟨v, k, mt, p, index, z⟩ => ⟨?_, z⟩
  refine ⟨?_, index, I.keep.trans (k.mono (by decide)), by rw [mt, I.mem], ?_⟩
  · have he : 16 * K.L.M.n * (m - 1) + 16 * K.L.M.n = 16 * K.L.M.n * m := by
      rw [← Nat.mul_succ]; congr 1; omega_using [hm]
    rw [p, VG.Offset.add_add, he, show m + 1 - 1 = m by omega_using []]
  · intro i hii
    rw [v i hii, I.mem, VG.Offset.add_add, I.val i hii]
    exact prefix_step hm (fun q => swapDwords (s₀.mem.read (X + BitVec.ofNat 64 (16 * K.L.M.n * (q - 1) + 16 * i)) 16))

/-- Every entry of the row is visited, in order, whatever the magnitude. -/
theorem scan_loop_ok (K : TCombCfg) {s₀ : State} {base X : Addr} {a : Nat}
    (R : RowOk K s₀ base X) (hX : s₀.gpr .r8 = X) (hn : K.L.M.n ≤ 18) (hH : K.H + 1 ≤ 2 ^ 15) (ha : a ≤ K.H)
    (ga : s₀.gpr .r9 = BitVec.ofNat 64 a)
    (gm : s₀.gpr .r7 = 1) (hz : ∀ i < K.L.M.n, s₀.vpr (TCombCfg.accV i) = 0) :
    WP isa (.loop (.block K.selectBody) (.nonzero .d .r6)) s₀ (ScanInv K X s₀ a (K.H + 1)) := by
  obtain hHp : 1 ≤ K.H := Nat.two_pow_pos _
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ K.H ∧ ScanInv K X s₀ a (K.H + 1 - j) s)
    (fun j s ⟨j1, jH, I⟩ => ?_) K.H s₀ ?_
  · refine WP.mono (scan_step K R hn hH ha ga (by omega_using [jH]) (by omega_using [j1]) I) fun t ⟨I', z⟩ => ?_
    obtain ev : isa.eval (.nonzero .d .r6) t = some (decide (K.H + 1 - j + 1 ≠ K.H + 1)) := by
      rw [eval_nonzero, z, sub_ne_zero_dec (by omega_using [hH]) (by omega_using [hH])]
    by_cases je : j = 1
    · have me : K.H + 1 - j + 1 = K.H + 1 := by omega_using [je]
      refine .inl ⟨by rw [ev, decide_eq_false (Classical.not_not.mpr me)], me ▸ I'⟩
    · have me : ¬K.H + 1 - j + 1 = K.H + 1 := by omega_using [hHp, je]
      refine .inr ⟨by rw [ev, decide_eq_true me], j - 1, by omega_using [j1], by omega_using [j1, je], by omega_using [jH], ?_⟩
      obtain e : K.H + 1 - (j - 1) = K.H + 1 - j + 1 := by omega_using [j1, jH]
      rw [e]; exact I'
  · refine ⟨hHp, Nat.le_refl _, ?_⟩
    obtain e : K.H + 1 - K.H = 1 := by omega_using []
    rw [e]
    refine ⟨?_, ?_, Kp.refl _ _, rfl, ?_⟩
    · rw [hX, show 16 * K.L.M.n * (1 - 1) = 0 by simp]
      exact (BitVec.add_zero X).symm
    · exact gm
    · intro i hi'
      rw [hz i hi']
      obtain h : ¬(1 ≤ a ∧ a < 1) := by omega_using []
      simp only [h, ↓reduceIte]

/-- The first `k` accumulators zero. -/
theorem zeroAcc_ok : ∀ k, k ≤ 18 → ∀ (s : State),
    WP isa (.block ((List.range k).map fun i =>
      Instr.vop (.logic .xor (TCombCfg.accV i) (TCombCfg.accV i) (TCombCfg.accV i)))) s fun t =>
      (∀ i < k, t.vpr (TCombCfg.accV i) = 0) ∧ Kp [] s t ∧ t.mem = s.mem
  | 0, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Kp.refl _ _, rfl⟩
  | k + 1, hk, s => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine wp_append (WP.mono (zeroAcc_ok k (by omega_using [hk]) s) fun s₁ ⟨z₁, k₁, m₁⟩ => ?_)
    refine wp_step exec_vxorSelf (WP.block_nil ?_)
    refine ⟨fun i hi => ?_, k₁.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, m₁⟩
    by_cases hik : i < k
    · have hne : TCombCfg.accV i ≠ TCombCfg.accV k := fun e => by
        have := accV_inj i (by omega_using [hk, hi]) k (by omega_using [hk]) e; omega_using [hik, this]
      simp only [vpr_writeV, hne, ite_false, z₁ i hik]
    · obtain rfl : i = k := by omega_using [hi, hik]
      simp only [vpr_writeV, ite_true]

/-- The row's address (row `j`, in `row`) in `r8`, the accumulators zero,
and `r7 = 1`. -/
theorem selectSetupR_ok (K : TCombCfg) {s : State} {j : Nat} {row : Reg} (hr4 : row ≠ .r4) (hr8 : row ≠ .r8)
    (hn : K.L.M.n ≤ 18) (gj : s.gpr row = BitVec.ofNat 64 j) (hrow : 16 * K.L.M.n * K.H < 2 ^ 15) :
    WP isa (.block (K.selectSetupR row)) s fun t =>
      t.gpr .r8 = s.syms K.tsym + BitVec.ofNat 64 (16 * K.L.M.n * K.H * j) ∧
      t.gpr .r7 = 1 ∧ (∀ i < K.L.M.n, t.vpr (TCombCfg.accV i) = 0) ∧
      Rk [.r4, .r7, .r8, .r11] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.selectSetupR
  simp only [List.cons_append, List.nil_append]
  refine wp_step (exec_adrSym (d := .r8) (by decide)) ?_
  generalize hs₁ : ({ s.write .r8 (s.syms K.tsym) with lr := s.unknowns 0, unknowns := fun i => s.unknowns (i + 1) } : State) = s₁
  obtain k₁ : Rk [.r8] s s₁ := by
    rw [← hs₁]; exact ⟨(Kp.write s (s.syms K.tsym) (by decide : Reg.r8 ∈ [.r8])).gpr, rfl, rfl, rfl⟩
  obtain m₁ : s₁.mem = s.mem := by rw [← hs₁]; rfl
  obtain g₁ : s₁.gpr .r8 = s.syms K.tsym := by rw [← hs₁]; simp only [write_gpr, ite_true]
  refine wp_step (exec_li hrow) ?_
  refine wp_step exec_mul ?_
  refine wp_step exec_add ?_
  generalize hs₄ : ((s₁.write .r4 (BitVec.ofNat 64 (16 * K.L.M.n * K.H))).write .r4
    ((s₁.write .r4 (BitVec.ofNat 64 (16 * K.L.M.n * K.H))).gpr .r4 *
      (s₁.write .r4 (BitVec.ofNat 64 (16 * K.L.M.n * K.H))).gpr row)).write .r8 _ = s₄
  obtain k₄ : Kp [.r4, .r8] s₁ s₄ := by
    rw [← hs₄]
    exact ((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))
  obtain g₄ : s₄.gpr .r8 = s.syms K.tsym + BitVec.ofNat 64 (16 * K.L.M.n * K.H * j) := by
    rw [← hs₄]
    simp only [write_gpr, ite_true, reduceCtorEq, ite_false, hr4]
    rw [g₁, k₁.gpr row (by simp [hr8]), gj, ← BitVec.ofNat_mul]
  obtain m₄ : s₄.mem = s.mem := by rw [← hs₄]; exact m₁
  refine wp_append (WP.mono (zeroAcc_ok K.L.M.n hn s₄) fun s₅ ⟨z₅, k₅, m₅⟩ => ?_)
  refine wp_step (exec_li (by decide)) (WP.block_nil ?_)
  simp only [write_gpr, write_mem, reduceCtorEq, ite_false, ite_true]
  refine ⟨by rw [k₅.g, g₄], rfl, fun i hi => by rw [vpr_write]; exact z₅ i hi, ?_, by rw [m₅, m₄]⟩
  exact (k₁.mono (by decide)).trans ((k₄.rk (rs' := [.r4, .r7, .r8, .r11])).trans
    ((k₅.rk (rs' := [.r4, .r7, .r8, .r11])).trans ((Kp.write s₅ 1 (rs := [.r7]) (by decide)).rk)))

theorem write16_outside (m : Mem) (base : Addr) {d : Nat} (v : BitVec (8 * 16)) (h : d + 16 ≤ 2 ^ 64) :
    Outside base d 16 m (m.write (off base d) 16 v) := by
  intro x hx
  apply Mem.write_apply
  rw [Offset.lt_iff x base h]
  simp only [ofs] at hx
  omega_using [hx]

theorem write16_byte (m : Mem) (A : Addr) (v : BitVec (8 * 16)) {c : Nat} (hc : c < 16) :
    m.write A 16 v (A + BitVec.ofNat 64 c) = v.extractLsb' (8 * c) 8 := by
  simp only [Mem.write, Mem.sub_ofNat_toNat A (show c < 2 ^ 64 by omega_using [hc]), hc, ite_true]

/-- The first `k` accumulators to `Q`'s `x` and `y`, through `r4`. -/
theorem selectStore_ok (K : TCombCfg) {s : State} {base : Addr} (hw : WsReg s base)
    (hq : K.Q.x + 16 * K.L.M.n ≤ 8192) (V : Nat → BitVec 128)
    (hv : ∀ i < K.L.M.n, s.vpr (TCombCfg.accV i) = swapDwords (V i)) :
    ∀ k, k ≤ K.L.M.n →
    WP isa (.block ((List.range k).flatMap fun i =>
      [.li .r4 (K.Q.x + 16 * i), .stxvd2x (TCombCfg.accV i) wb .r4])) s fun t =>
      (∀ i < k, ∀ c < 16, t.mem (off base (K.Q.x + 16 * i) + BitVec.ofNat 64 c) = (V i).extractLsb' (8 * c) 8) ∧
      Outside base K.Q.x (16 * k) s.mem t.mem ∧ Kp [.r4] s t ∧ t.vpr = s.vpr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, Kp.refl _ _, rfl⟩
  | k + 1, hk => by
    have hn' := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine wp_append (WP.mono (selectStore_ok K hw hq V hv k (by omega_using [hk])) fun s₁ ⟨b₁, O₁, k₁, vp₁⟩ => ?_)
    obtain w₁ := hw.of_kp k₁
    obtain hin : InRegions (s₁.write .r4 (BitVec.ofNat 64 (K.Q.x + 16 * k))).wr
        ((s₁.write .r4 (BitVec.ofNat 64 (K.Q.x + 16 * k))).gpr wb +
          (s₁.write .r4 (BitVec.ofNat 64 (K.Q.x + 16 * k))).gpr .r4) 16 := by
      simp only [write_wr, write_gpr, ite_true, reduceCtorEq, ite_false, w₁.r3]
      exact w₁.ws.wrIn (d := K.Q.x + 16 * k) (n := 16) (by omega_using [hq, hk])
    refine wp_step (exec_li (by omega_using [hq, hk])) ?_
    refine wp_step (exec_stxvd2x _ _ _ _ (by decide) hin) (WP.block_nil ?_)
    simp only [write_gpr, ite_true, reduceCtorEq, ite_false, w₁.r3, write_mem, vpr_write]
    rw [vp₁, hv k (by omega_using [hk]), swapDwords_involutive]
    obtain O₂ := write16_outside s₁.mem base (d := K.Q.x + 16 * k) (V k) (by omega_using [hq, hk])
    refine ⟨fun i hi c hc => ?_, ?_, k₁.trans ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
    · by_cases hik : i < k
      · rw [O₂ _ (.inl (by rw [ofs_off base (by omega_using [hq, hk, hi, hc])]; omega_using [hc, hik])), b₁ i hik c hc]
      · obtain rfl : i = k := by omega_using [hi, hik]
        exact write16_byte _ _ _ hc
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))
    · simp only [List.mem_singleton] at hr
      show (s₁.write .r4 _).gpr r = _
      simp only [write_gpr, hr, ite_false]
    · rfl

/-- The words of a number that is zero are zero. -/
theorem words_zero_of_wordsVal {m : Mem} {a : Addr} {d : Nat} :
    ∀ {n : Nat}, wordsVal m a d n = 0 → ∀ i < n, word m a (d + 8 * i) = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [wordsVal] at h
    obtain h1 : (word m a d).toNat = 0 := by omega_using [h]
    obtain h2 : wordsVal m a (d + 8) n = 0 := by
      have := Nat.two_pow_pos 64; rcases Nat.eq_zero_of_add_eq_zero h with ⟨-, h'⟩
      exact (Nat.mul_eq_zero.mp h').resolve_left (by omega_using [])
    cases i with
    | zero => simpa using BitVec.eq_of_toNat_eq (h1.trans rfl)
    | succ i =>
      rw [show d + 8 * (i + 1) = d + 8 + 8 * i by omega_using []]
      exact words_zero_of_wordsVal h2 i (by omega_using [hi])

/-- `[r3 + o] = x`, `n` words, as a number. -/
theorem setConstW_ok {s : State} {base : Addr} (hw : WsReg s base) {n o x : Nat}
    (ho : o + 8 * n ≤ 8192) (hx : x < 2 ^ (64 * n)) :
    WP isa (.block (Impl.Mont.PPC64LE.setConst n o x)) s fun u =>
      Outside base o (8 * n) s.mem u.mem ∧ wordsVal u.mem base o n = x ∧ Kp [.r11] s u :=
  WP.mono (setConst_ok hw.ws hw.at3 ho hx) fun _ ⟨O, V, K⟩ => ⟨O, by rw [wordsVal_eq_val32]; exact V, K⟩

/-- `Z = 1`, and `(0 : 1 : 0)` for a magnitude of zero. -/
theorem selectTail_ok (K : TCombCfg) {s : State} {base : Addr} {a : Nat}
    (hw : WsReg s base) (hq4 : K.Q.x % 4 = 0) (hz4 : K.zero % 4 = 0) (hq : K.Q.x + 24 * K.L.M.n ≤ 8192)
    (hzle : K.zero + 8 * K.L.M.n ≤ 8192)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (ha : a < 2 ^ 63) (ga : s.gpr .r9 = BitVec.ofNat 64 a)
    (hz : wordsVal s.mem base K.zero K.L.M.n = 0) :
    WP isa (.block K.selectTail) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.Q.x K.L.M.n ∧
      wordsVal t.mem base K.Q.y K.L.M.n = (if a = 0 then K.one else wordsVal s.mem base K.Q.y K.L.M.n) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Kp [.r4, .r5, .r7, .r10, .r11] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y = K.Q.x + 8 * K.L.M.n := rfl
  obtain hzz : K.Q.z = K.Q.x + 16 * K.L.M.n := by
    simp only [TCombCfg.Q, ptAt, elemBytes]; omega_using []
  have hn := hw.nowrap
  unfold TCombCfg.selectTail
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append]
  refine wp_append (WP.mono (setConstW_ok hw (o := K.Q.z) (n := K.L.M.n) (by rw [hzz]; omega_using [hq]) hone)
    fun s₁ ⟨O₁, one₁, k₁⟩ => ?_)
  refine wp_step (exec_li (by decide)) ?_
  refine wp_append (WP.mono (eqMask_ok (idx := .r7)) fun s₂ ⟨mask₂, k₂, mem₂⟩ => ?_)
  simp only [write_gpr, ite_true, reduceCtorEq, ite_false] at mask₂
  simp only [write_mem] at mem₂
  obtain k₁₂ : Kp [.r4, .r5, .r7, .r10, .r11] s s₂ :=
    ((k₁.mono (by decide)).trans (Kp.write _ _ (by decide))).trans (k₂.mono (by decide))
  obtain w₂ := hw.of_kp k₁₂
  obtain cm₂ : s₂.gpr .r10 = if decide (a = 0) then BitVec.allOnes 64 else 0 := by
    rw [mask₂, k₁.g, ga]
    exact eqMask_val (m := 0) ha (by decide)
  obtain zm₁ : wordsVal s₁.mem base K.zero K.L.M.n = 0 := by
    rw [O₁.wordsVal (by rw [hzz]; omega_using [hza]) (by omega_using [hzle]), hz]
  refine wp_append (WP.mono (sel_ok (decide (a = 0)) K.L.M.n (o := K.Q.y) (a := K.Q.y) (b := K.Q.z) w₂.ws w₂.at3
    cm₂ (by rw [hy]; omega_using [hq4]) (by rw [hy]; omega_using [hq4]) (by rw [hzz]; omega_using [hq4]) (by rw [hy]; omega_using [hq]) (by rw [hy]; omega_using [hq])
    (by rw [hzz]; omega_using [hq]) (.inl (Nat.le_refl _)) (.inl (by rw [hy, hzz]; omega_using []))) fun s₃ ⟨y₃, k₃, O₃⟩ => ?_)
  obtain w₃ := w₂.of_kp k₃
  refine WP.mono (sel_ok (decide (a = 0)) K.L.M.n (o := K.Q.z) (a := K.Q.z) (b := K.zero) w₃.ws w₃.at3
    (by rw [k₃.g, cm₂]) (by rw [hzz]; omega_using [hq4]) (by rw [hzz]; omega_using [hq4]) hz4 (by rw [hzz]; omega_using [hq]) (by rw [hzz]; omega_using [hq])
    hzle (.inl (Nat.le_refl _)) (by rw [hzz]; omega_using [hza])) fun s₄ ⟨z₄, k₄, O₄⟩ => ?_
  obtain oldx : wordsVal s₄.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.Q.x K.L.M.n := by
    rw [O₄.wordsVal (by rw [hzz]; omega_using []) (by omega_using [hq]), O₃.wordsVal (by rw [hy]; omega_using []) (by omega_using [hq]),
      mem₂, O₁.wordsVal (by rw [hzz]; omega_using []) (by omega_using [hq])]
  obtain oldy : wordsVal s₁.mem base K.Q.y K.L.M.n = wordsVal s.mem base K.Q.y K.L.M.n := by
    rw [O₁.wordsVal (by rw [hy, hzz]; omega_using []) (by omega_using [hq, hy])]
  obtain oz : wordsVal s₃.mem base K.Q.z K.L.M.n = K.one := by
    rw [O₃.wordsVal (by rw [hy, hzz]; omega_using []) (by omega_using [hq, hzz]), mem₂, one₁]
  obtain zero₃ : wordsVal s₃.mem base K.zero K.L.M.n = 0 := by
    rw [O₃.wordsVal (by rw [hy]; omega_using [hza]) (by omega_using [hzle]), mem₂, zm₁]
  refine ⟨oldx, ?_, ?_, k₁₂.trans ((k₃.mono (by decide)).trans (k₄.mono (by decide))), ?_⟩
  · rw [O₄.wordsVal (by rw [hy, hzz]; omega_using []) (by omega_using [hq, hy]), y₃, mem₂, one₁, oldy]
    simp only [decide_eq_true_eq]
  · rw [z₄, oz, zero₃]
    simp only [decide_eq_true_eq]
  · have O₂ : Outside base K.Q.x (24 * K.L.M.n) s₁.mem s₂.mem := by
      rw [mem₂]; exact Outside.refl _ _ _ _
    exact ((O₁.mono (by rw [hzz]; omega_using []) (by rw [hzz]; omega_using [])).trans O₂).trans
      ((O₃.mono (by rw [hy]; omega_using []) (by rw [hy]; omega_using [])).trans (O₄.mono (by rw [hzz]; omega_using []) (by rw [hzz]; omega_using [])))

/-- The whole selection: entry `a - 1` of the row at `X`, affine, or
`(0 : 1 : 0)` for `a = 0`. -/
theorem selectRowR_ok (K : TCombCfg) {s : State} {base X : Addr} {a j : Nat} {row : Reg}
    (hr4 : row ≠ .r4) (hr8 : row ≠ .r8)
    (hw : WsReg s base) (hq4 : K.Q.x % 4 = 0) (hz4 : K.zero % 4 = 0)
    (hq : K.Q.x + 24 * K.L.M.n ≤ 8192) (hzle : K.zero + 8 * K.L.M.n ≤ 8192)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn18 : K.L.M.n ≤ 18) (hH : K.H + 1 ≤ 2 ^ 15) (hrow : 16 * K.L.M.n * K.H < 2 ^ 15) (ha : a ≤ K.H)
    (ga : s.gpr .r9 = BitVec.ofNat 64 a) (gj : s.gpr row = BitVec.ofNat 64 j)
    (hX : s.syms K.tsym + BitVec.ofNat 64 (16 * K.L.M.n * K.H * j) = X) (R : RowOk K s base X) :
    WP isa (K.selectR row) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n =
        (if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n) ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if a = 0 then K.one else wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rk [.r4, .r5, .r6, .r7, .r8, .r10, .r11] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y = K.Q.x + 8 * K.L.M.n := rfl
  have hn := hw.nowrap
  unfold TCombCfg.selectR
  rw [WP.seq_iff]
  refine WP.mono (selectSetupR_ok K hr4 hr8 hn18 gj hrow) fun s₁ ⟨p₁, g₁, z₁, k₁, m₁⟩ => ?_
  obtain R₁ : RowOk K s₁ base X := ⟨R.fit, by rw [k₁.rd, k₁.wr]; exact R.readable, R.apart⟩
  rw [WP.seq_iff]
  refine WP.mono (scan_loop_ok K (a := a) R₁ (by rw [p₁]; exact hX) hn18 hH ha
    (by rw [k₁.g]; exact ga) g₁ z₁) fun s₂ I => ?_
  obtain keep₂ : Rk [.r4, .r5, .r6, .r7, .r8, .r10, .r11] s s₂ := (k₁.mono (by decide)).trans (I.keep.rk (by decide))
  obtain w₂ := hw.of_rk keep₂
  let V : Nat → BitVec 128 := fun i =>
    if a = 0 then 0 else s.mem.read (X + BitVec.ofNat 64 (16 * K.L.M.n * (a - 1) + 16 * i)) 16
  obtain hV : ∀ i < K.L.M.n, s₂.vpr (TCombCfg.accV i) = swapDwords (V i) := by
    intro i hi
    rw [I.val i hi, m₁]
    by_cases zero : a = 0
    · simp only [↓reduceIte, V, zero]
      exact swapDwords_zero.symm
    · have yes : 1 ≤ a ∧ a < K.H + 1 := by omega_using [ha, zero]
      simp only [yes, and_self, ↓reduceIte, V, zero]
  unfold TCombCfg.selectStore
  refine wp_append (WP.mono (selectStore_ok K w₂ (by omega_using [hq]) V hV K.L.M.n (Nat.le_refl _))
    fun s₃ ⟨b₃, O₃, k₃, _⟩ => ?_)
  obtain w₃ := w₂.of_kp k₃
  obtain raw : ∀ i < 2 * K.L.M.n, word s₃.mem base (K.Q.x + 8 * i) =
      if a = 0 then 0 else word s.mem X (16 * K.L.M.n * (a - 1) + 8 * i) := by
    intro i hi
    obtain bytes : ∀ c < 8, s₃.mem (off base (K.Q.x + 8 * i) + BitVec.ofNat 64 c) =
        (if a = 0 then (0 : BitVec 64) else s.mem.readW (off X (16 * K.L.M.n * (a - 1) + 8 * i)) 64).extractLsb'
          (8 * c) 8 := by
      intro c hc
      obtain e₁ : off base (K.Q.x + 8 * i) + BitVec.ofNat 64 c =
          off base (K.Q.x + 16 * (i / 2)) + BitVec.ofNat 64 (8 * (i % 2) + c) := by
        simp only [off, VG.Offset.add_add]; congr 2; omega_using []
      obtain i2 : i / 2 < K.L.M.n := by omega_using [hi]
      obtain c16 : 8 * (i % 2) + c < 16 := by omega_using [hc]
      rw [e₁, b₃ (i / 2) i2 (8 * (i % 2) + c) c16]
      by_cases zero : a = 0
      · simp [V, zero]
      · simp only [V, zero, ↓reduceIte, Mem.readW, BitVec.setWidth_eq]
        obtain j16 : 8 * (i % 2) + c < 16 := by omega_using [hc]
        rw [Mem.extractLsb'_read (n := 16) _ _ j16, Mem.extractLsb'_read (n := 8) _ _ hc]
        simp only [off, VG.Offset.add_add]; congr 2
        exact congrArg (BitVec.ofNat 64) (by generalize 16 * K.L.M.n * (a - 1) = q; omega_using [])
    show s₃.mem.readW _ 64 = _
    simp only [Mem.readW, BitVec.setWidth_eq]
    rw [Mem.read_eq_of_bytes bytes]
    by_cases zero : a = 0 <;> simp only [zero, ↓reduceIte] <;> rfl
  obtain x₂ : wordsVal s₃.mem base K.Q.x K.L.M.n =
      if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n := by
    by_cases zero : a = 0
    · simp only [zero, ↓reduceIte]
      exact wordsVal_zero_words fun i hi => by rw [raw i (by omega_using [hi])]; simp only [zero, ↓reduceIte]
    · simp only [zero, ↓reduceIte]
      exact wordsVal_congr_words fun i hi => by rw [raw i (by omega_using [hi])]; simp only [zero, ↓reduceIte]
  obtain y₂ : wordsVal s₃.mem base K.Q.y K.L.M.n =
      if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n := by
    obtain word' : ∀ i < K.L.M.n, word s₃.mem base (K.Q.y + 8 * i) =
        if a = 0 then 0 else word s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n + 8 * i) := by
      intro i hi
      obtain e := raw (K.L.M.n + i) (by omega_using [hi])
      rw [show K.Q.x + 8 * (K.L.M.n + i) = K.Q.y + 8 * i by rw [hy]; omega_using [],
        show 16 * K.L.M.n * (a - 1) + 8 * (K.L.M.n + i) = 16 * K.L.M.n * (a - 1) + 8 * K.L.M.n + 8 * i by
          omega_using []] at e
      exact e
    by_cases zero : a = 0
    · simp only [zero, ↓reduceIte]
      exact wordsVal_zero_words fun i hi => by rw [word' i hi]; simp only [zero, ↓reduceIte]
    · simp only [zero, ↓reduceIte]
      exact wordsVal_congr_words fun i hi => by rw [word' i hi]; simp only [zero, ↓reduceIte]
  obtain zero₂ : wordsVal s₃.mem base K.zero K.L.M.n = 0 := by
    rw [O₃.wordsVal (by omega_using [hza]) (by omega_using [hzle]), I.mem, m₁, hz]
  refine WP.mono (selectTail_ok K (a := a) w₃ hq4 hz4 hq hzle hza hone (by omega_using [hH, ha])
    (by rw [k₃.g, keep₂.g]; exact ga) zero₂) fun s₄ ⟨x₄, y₄, z₄, k₄, O₄⟩ => ?_
  refine ⟨by rw [x₄, x₂], ?_, z₄, keep₂.trans ((k₃.rk (by decide)).trans (k₄.rk (by decide))), ?_⟩
  · rw [y₄, y₂]
    by_cases zero : a = 0 <;> simp only [zero, ↓reduceIte]
  · have O₂ : Outside base K.Q.x (24 * K.L.M.n) s.mem s₂.mem := by
      rw [I.mem, m₁]; exact Outside.refl _ _ _ _
    exact (O₂.trans (O₃.mono (Nat.le_refl _) (by omega_using []))).trans O₄

/-- The selection from the table's row `j`: its entry `a - 1`, affine, or
`(0 : 1 : 0)` for `a = 0`. -/
theorem selectTableR_ok (K : TCombCfg) {s : State} {base T : Addr} {a j R p J : Nat} {row : Reg}
    (hr4 : row ≠ .r4) (hr8 : row ≠ .r8)
    {tbl : List (List (Nat × Nat))}
    (hw : WsReg s base) (hq4 : K.Q.x % 4 = 0) (hz4 : K.zero % 4 = 0)
    (hq : K.Q.x + 24 * K.L.M.n ≤ 8192) (hzle : K.zero + 8 * K.L.M.n ≤ 8192)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn1 : 1 ≤ K.L.M.n) (hn18 : K.L.M.n ≤ 18) (hH : K.H + 1 ≤ 2 ^ 15) (hrow : 16 * K.L.M.n * K.H < 2 ^ 15)
    (ha : a ≤ K.H) (ga : s.gpr .r9 = BitVec.ofNat 64 a) (gj : s.gpr row = BitVec.ofNat 64 j)
    (hT : TableMem s T (tcombWords K.L.M.n R p tbl)) (sym : s.syms K.tsym = T)
    (hJ : tbl.length = J) (hRows : ∀ j < J, (tbl.getD j []).length = K.H) (hj : j < J)
    (hJ32 : J < 2 ^ 32) (hp : 0 < p) (hpfit : p ≤ 2 ^ (64 * K.L.M.n))
    (hd : Region.Disjoint ⟨T, 8 * (tcombWords K.L.M.n R p tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.selectR row) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n = (if a = 0 then 0 else (combAt tbl j (a - 1)).1 * R % p) ∧
      wordsVal t.mem base K.Q.y K.L.M.n = (if a = 0 then K.one else (combAt tbl j (a - 1)).2 * R % p) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rk [.r4, .r5, .r6, .r7, .r8, .r10, .r11] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  obtain total := table_bytes (n := K.L.M.n) (R := R) (p := p) hJ hRows
  obtain hHp : 1 ≤ K.H := Nat.two_pow_pos _
  obtain span : 16 * K.L.M.n * K.H * j + 16 * K.L.M.n * K.H ≤ 8 * (tcombWords K.L.M.n R p tbl).length := by
    rw [total, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  have fit := hT.fit
  obtain hpos : 16 ≤ 16 * K.L.M.n * K.H := Nat.le_trans (by omega_using [hn1]) (Nat.le_mul_of_pos_right _ hHp)
  obtain hb : 16 * K.L.M.n * K.H * J ≤ 2 ^ 15 * 2 ^ 32 := Nat.mul_le_mul (Nat.le_of_lt hrow) (Nat.le_of_lt hJ32)
  rw [total] at span fit
  let X := T + BitVec.ofNat 64 (16 * K.L.M.n * K.H * j)
  obtain row : RowOk K s base X := by
    have rd := hT.readable
    rw [total] at rd hd
    refine ⟨?_, CallLay.inRegions_sub rd span (by omega_using [hq, hzle, hza, hn1, hn18, hH, hrow, ha, hj, hJ32, total, hHp, span, fit, hpos, hb]), hd.sub_left (Offset.sub_base T span)⟩
    dsimp only [X]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hq, hzle, hza, hn1, hn18, hH, hrow, ha, hj, total, hHp, span, fit, hpos, hb] : 16 * K.L.M.n * K.H * j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega_using [hq, hzle, hza, hn1, hn18, hH, hrow, ha, hj, total, hHp, span, fit, hpos, hb] : T.toNat + 16 * K.L.M.n * K.H * j < 2 ^ 64)]
    omega_using [hq, hzle, hza, hn1, hn18, hH, hrow, ha, hj, total, hHp, span, fit, hpos, hb]
  obtain entry := tcombWords_entry hT.words hJ hRows hj (show a - 1 < K.H by omega_using [ha, hHp])
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit)
  rw [Nat.mul_comm j (16 * K.L.M.n * K.H)] at entry
  refine WP.mono (selectRowR_ok K hr4 hr8 hw hq4 hz4 hq hzle hza hone hz hn18 hH hrow ha ga gj
    (by rw [sym]) row) fun t ⟨x, y, z, keep, unch⟩ => ?_
  exact ⟨by rw [x, entry.1], by rw [y, entry.2], z, keep, unch⟩

/-- `selectTableR_ok` of the row in `r31`. -/
theorem selectTable_ok (K : TCombCfg) {s : State} {base T : Addr} {a j R p : Nat}
    {tbl : List (List (Nat × Nat))}
    (hw : WsReg s base) (hq4 : K.Q.x % 4 = 0) (hz4 : K.zero % 4 = 0)
    (hq : K.Q.x + 24 * K.L.M.n ≤ 8192) (hzle : K.zero + 8 * K.L.M.n ≤ 8192)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn1 : 1 ≤ K.L.M.n) (hn18 : K.L.M.n ≤ 18) (hH : K.H + 1 ≤ 2 ^ 15) (hrow : 16 * K.L.M.n * K.H < 2 ^ 15)
    (ha : a ≤ K.H) (ga : s.gpr .r9 = BitVec.ofNat 64 a) (gj : s.gpr .r31 = BitVec.ofNat 64 j)
    (hT : TableMem s T (tcombWords K.L.M.n R p tbl)) (sym : s.syms K.tsym = T)
    (hJ : tbl.length = K.J) (hRows : ∀ j < K.J, (tbl.getD j []).length = K.H) (hj : j < K.J)
    (hJ32 : K.J < 2 ^ 32) (hp : 0 < p) (hpfit : p ≤ 2 ^ (64 * K.L.M.n))
    (hd : Region.Disjoint ⟨T, 8 * (tcombWords K.L.M.n R p tbl).length⟩ ⟨base, 8192⟩) :
    WP isa K.select s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n = (if a = 0 then 0 else (combAt tbl j (a - 1)).1 * R % p) ∧
      wordsVal t.mem base K.Q.y K.L.M.n = (if a = 0 then K.one else (combAt tbl j (a - 1)).2 * R % p) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rk [.r4, .r5, .r6, .r7, .r8, .r10, .r11] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem :=
  selectTableR_ok K (by decide) (by decide) hw hq4 hz4 hq hzle hza hone hz hn1 hn18 hH hrow ha ga gj hT sym hJ hRows
    hj hJ32 hp hpfit hd

/-- The table's words, for curve `C`. -/
def tableWords (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  tcombWords K.L.M.n (2 ^ (64 * K.L.M.n)) C.p tbl

/-- What every iteration keeps: the working space, the table, zero, the
scalar's bits, and the point functions' `a` and `3b`. -/
structure Inputs (K : TCombCfg) (base T : Addr) (ws : List (BitVec 64)) (k a b : Nat) (s : State) : Prop where
  wsr : WsReg s base
  table : TableMem s T ws
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ i < K.L.nbits, s.mem (off base (K.L.bits + i)) = if k.testBit i then 1 else 0
  coeffA : wordsVal s.mem base (aAt K.L.M.n) K.L.M.n = a
  coeffB : wordsVal s.mem base (b3At K.L.M.n) K.L.M.n = b

theorem Layout.zero_apart {K : TCombCfg} (h : Layout K) :
    ∀ r ∈ loopWrites K, K.zero + 8 * K.L.M.n ≤ r.1 ∨ r.1 + r.2 ≤ K.zero := by
  have := lay_lin h.point.k3 h.point.k6
  obtain low := h.low K.zero (by simp)
  obtain neg := h.negApart K.zero (by simp)
  intro r hr
  simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.zeroApart _ (by simp)
  · exact h.zeroApart _ (by simp)
  · exact h.zeroApart _ (by simp)
  · exact neg.symm
  · exact .inl low
  · exact .inl (by dsimp only; omega_arith)

theorem Layout.params_apart {K : TCombCfg} (h : Layout K) :
    ∀ x ∈ [aAt K.L.M.n, b3At K.L.M.n], ∀ r ∈ loopWrites K, x + 8 * K.L.M.n ≤ r.1 ∨ r.1 + r.2 ≤ x := by
  have := lay_lin h.point.k3 h.point.k6
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  intro x hx r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hx with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega_arith)

theorem Inputs.keep {K : TCombCfg} {base T : Addr} {ws : List (BitVec 64)} {k a b : Nat}
    {s t : State} {rs : List Reg} (i : Inputs K base T ws k a b s) (h : Layout K)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : Inputs K base T ws k a b t := by
  have := lay_lin h.point.k3 h.point.k6
  have bounded := h.loop_bounded
  have nowrap := i.wsr.nowrap
  have hb := h.point.bits
  have hbe := h.point.bitsE
  obtain params : ∀ x ∈ [aAt K.L.M.n, b3At K.L.M.n],
      wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    apply mem.wordsVal (h.params_apart x hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega_arith
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem bounded' hd,
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.zero_apart (by have := h.low K.zero (by simp); omega_arith), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => .inr (by have := bounded w hw; omega_arith)) (by omega_arith), i.bits j hj]
  · rw [params _ (by simp), i.coeffA]
  · rw [params _ (by simp), i.coeffB]
where
  bounded' : ∀ w ∈ loopWrites K, w.1 + w.2 ≤ 8192 := fun w hw => by
    have := h.loop_bounded w hw; omega_using [this]

/-! ## The signed entry -/

theorem q_lay {K : TCombCfg} (h : Layout K) :
    oAt K.L.M.n + 48 * K.L.M.n = K.Q.x ∧ K.Q.y = K.Q.x + 8 * K.L.M.n ∧ K.Q.z = K.Q.x + 16 * K.L.M.n ∧
      K.Q.x + 24 * K.L.M.n = aAt K.L.M.n ∧ aAt K.L.M.n + 16 * K.L.M.n + 64 + 48 * K.L.M.n = own K.L.M.n ∧
      own K.L.M.n + 64 * K.L.M.n = 4096 ∧ b3At K.L.M.n = aAt K.L.M.n + 8 * K.L.M.n ∧
      ownAt K.L.M.n = aAt K.L.M.n + 16 * K.L.M.n ∧ K.Q.x % 4 = 0 := by
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, -, h8⟩ := lay_nums h.point.k3 h.point.k6
  simp only [TCombCfg.Q, ptAt, h.qAt]
  omega_using [h1, h2, he, hb3, ha, hq, hp, ho]

/-- `y = -y` if the digit is negative: `-y` by the field's subtraction from
zero, then the selection by the sign's mask, which `sm` computes. -/
theorem negate_ok (K : TCombCfg) {s : State} {base : Addr} {m : Nat} {sm : Prog isa} (positive : Prop)
    [Decidable positive]
    (h : Layout K) (hw : WsReg s base) (hm : K.F.m = m) (hn : K.F.k = K.L.M.n) (hM : ModOk K.L.M.n m)
    (hz : wordsVal s.mem base K.zero K.L.M.n = 0) (hy : wordsVal s.mem base K.Q.y K.L.M.n < m)
    (hmask : ∀ u, Rk fnClob s u → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem u.mem →
      WP isa sm u fun v =>
        v.gpr .r10 = (if positive then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] u v ∧ v.mem = u.mem) :
    WP isa (.seq (subCall K.F K.neg K.zero K.Q.y) (.seq sm (.block (sel K.L.M.n K.Q.y K.Q.y K.neg)))) s
      fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      wordsVal t.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.Q.x K.L.M.n ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if positive then wordsVal s.mem base K.Q.y K.L.M.n else (m - wordsVal s.mem base K.Q.y K.L.M.n) % m) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', -, -, hq4⟩ := q_lay h
  have := lay_lin h.point.k3 h.point.k6
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, hzero, hneg⟩ := low
  have nowrap := hw.nowrap
  obtain fm : ModOk K.F.k K.F.m := by rw [hn, hm]; exact hM
  refine WP.seq (WP.mono (subCall_ok fm hw (by rw [hn]; omega_using [hqx, hqa, hown, hneg]) (by rw [hn]; omega_using [hqx, hqa, hown, hzero]) (by rw [hn]; omega_using [hqy, hqa, hown])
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
    (by omega_using [hqy, hqa, hown, hown']) (by omega_using [hqy, hqa, hown, hown']) h.al.2 (by omega_using [hqy, hqa, hown, hown']) (by omega_using [hqy, hqa, hown, hown']) (by omega_using [hqx, hqa, hown, hown', hneg]) (.inl (Nat.le_refl _))
    (.inr (by omega_using [hqx, hqy, hneg]))) fun t ⟨yt, kt, ot⟩ => ?_
  obtain qold : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    rw [mv]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    apply ou.wordsVal _ (by rcases hx with rfl | rfl | rfl <;> omega_using [hqx, hqy, hqz, hqa, hown, hown'])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hx with rfl | rfl | rfl <;>
      exact ⟨.inr (by omega_using [hqx, hqy, hqz, hneg]), .inl (by omega_using [hqx, hqy, hqz, hqa, hown])⟩
  refine ⟨(ku.rk).trans ((kv.rk (by decide)).trans (kt.rk (by decide))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ov : Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] s.mem v.mem := by rw [mv]; exact ou
    apply (ov.trans ot.unch).cover
    intro w hw'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with (rfl | rfl) | rfl
    · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(ownAt K.L.M.n, 4096 - ownAt K.L.M.n), by simp [loopWrites], by dsimp only; omega_using [this],
        by dsimp only; omega_using [hown']⟩
    · exact ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], by dsimp only; omega_using [hqx, hqy], by dsimp only; omega_using [hqx, hqy]⟩
  · intro x hx
    obtain lowx : x + 8 * K.L.M.n ≤ oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain negx := h.negApart x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    rw [ot.wordsVal (.inl (by omega_using [hqx, hqy, hqa, hown, hown', this, rx, ry, rz, hzero, hneg, lowx, negx])) (by omega_using [hqx, hqa, hown, hown', lowx]), mv]
    apply ou.wordsVal _ (by omega_using [hqx, hqa, hown, hown', lowx])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨negx.symm, .inl (by omega_using [hqx, hqa, hown, lowx])⟩
  · rw [ot.wordsVal (by omega_using [hqy]) (by omega_using [hqa, hown, hown']), qold _ (by simp)]
  · rw [yt, mv, yu]
    obtain qo := qold K.Q.y (by simp)
    rw [mv] at qo
    rw [qo]
    by_cases hp : positive <;> simp [hp]
  · rw [ot.wordsVal (by omega_using [hqy, hqz]) (by omega_using [hqz, hqa, hown, hown']), qold _ (by simp)]
  · intro x hx
    obtain geom : oAt K.L.M.n ≤ x ∧ x + 8 * K.L.M.n ≤ K.Q.x := by
      obtain ⟨-, -, he, -, -, -, hp, ho, -, -⟩ := lay_nums h.point.k3 h.point.k6
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega_using [he, hp, ho, hqx]
    rw [ot.wordsVal (.inl (by omega_using [geom, hqy])) (by omega_using [hqx, hqa, hown, hown', geom]), mv]
    apply ou.wordsVal _ (by omega_using [hqx, hqa, hown, hown', geom])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (by omega_using [hneg, geom]), .inl (by omega_using [hqx, hqa, hown, geom])⟩

end VG.Proof.Weierstrass.PPC64LE.TComb
