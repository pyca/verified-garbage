module
-- separate module: the selection loop's proof, apart from the window method's, so that each module stays small

public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowEntry
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.AArch64.CombDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.Words

/-!
# The window method on AArch64: the selection by a loop

`WinCfg.selV`: the magnitude of digit `x19` (`nibble`, `magnitude`) broadcast
to `v19`, the accumulators (the `3 n / 2` pairs of words of an entry) from
`(0 : R : 0)`, then a loop over the table's 8 entries in the working space,
each loaded and kept where its index (counted in `v17`) is the magnitude, and
the accumulators stored to `E` (`selV_ok`): what `select` leaves (`SelOkP`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- What the accumulators hold after `m` entries of the table at `X` in
`mem`, for the magnitude `a`: the entry's pairs of words (its stride
`16 c`), else those of `(0 : R : 0)`. -/
def AccV (K : WinCfg) (X : Addr) (a : Nat) (mem : Mem) (m : Nat) (s : State) : Prop :=
  ∀ i < WinCfg.selC K, s.v ((TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) =
    if 1 ≤ a ∧ a ≤ m then mem.read (X + BitVec.ofNat 64 (16 * WinCfg.selC K * (a - 1) + 16 * i)) 16
    else ofVDwords (wordOf (K.one <<< (64 * K.M.n)) (2 * i)) (wordOf (K.one <<< (64 * K.M.n)) (2 * i + 1))

/-- What holds with `j` of the table's 8 entries at `X` left, for the
magnitude `a`, from the state `s₀` before the loop. -/
structure SelInvV (K : WinCfg) (X : Addr) (a : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ 8
  x16 : s.gpr .x16 = X + BitVec.ofNat 64 (16 * WinCfg.selC K * (8 - j))
  x17 : s.gpr .x17 = BitVec.ofNat 64 j
  idx : s.v .v17 = dup2 (BitVec.ofNat 64 (8 - j))
  acc : AccV K X a s₀.mem (8 - j) s
  keep : VKeep [.x16, .x17] (TCombCfg.selL (WinCfg.selC K)).wr s₀ s

/-- An iteration: entry `9 - j` at `x16` kept where its index is the magnitude,
and `x16` at the next. -/
theorem selBodyV_ok (K : WinCfg) {X : Addr} {a : Nat} {s₀ : State} (hc : WinCfg.selC K ≤ 8)
    (hst : 24 * K.M.n = 16 * WinCfg.selC K)
    (ha : a ≤ 8) (h19 : s₀.v .v19 = dup2 (BitVec.ofNat 64 a)) (h28 : s₀.v .v28 = dup2 1)
    (hreg : InRegions (s₀.rd ++ s₀.wr) X (16 * WinCfg.selC K * 8))
    {j : Nat} {s : State} (h1 : 1 ≤ j) (I : SelInvV K X a s₀ j s) :
    WP isa (.block (WinCfg.selBodyV K)) s fun s' => SelInvV K X a s₀ (j - 1) s' ∧
      s'.gpr .x17 = BitVec.ofNat 64 (j - 1) := by
  have hle := I.le
  obtain hG := selL_ok (WinCfg.selC K) hc
  obtain nb := selL_bcast (WinCfg.selC K) hc
  obtain hj : 8 - (j - 1) = 8 - j + 1 := by omega_using [h1, hle]
  obtain ha64 : a < 2 ^ 64 := by omega_using [ha]
  obtain hm : 8 - j + 1 < 2 ^ 64 := by omega_using []
  have m₀ : s.mem = s₀.mem := I.keep.mem
  obtain hr : ∀ i < WinCfg.selC K, InRegions (s.rd ++ s.wr) (s.gpr .x16 + BitVec.ofNat 64 (16 * i)) 16 :=
      fun i hi => by
    have := tbl_region (o := 0) (c := WinCfg.selC K) hreg (by omega_using []) (8 - j) (by omega_using [h1, hle]) i hi
    rw [I.keep.rd, I.keep.wr, I.x16, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rwa [Nat.add_zero] at this
  obtain e28 : s.v .v28 = dup2 1 := by rw [I.keep.v _ (nb _ (by simp)), h28]
  obtain e19 : s.v .v19 = dup2 (BitVec.ofNat 64 a) := by rw [I.keep.v _ (nb _ (by simp)), h19]
  unfold WinCfg.selBodyV
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_vop (d := (TCombCfg.selL (WinCfg.selC K)).idx) (x := dup2 (BitVec.ofNat 64 (8 - j + 1)))
    (by
      simp only [reduceVOpEval, show (TCombCfg.selL (WinCfg.selC K)).idx = .v17 from rfl, I.idx,
        e28, map2_dup2]
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]) ?_
  refine wp_vop (d := (TCombCfg.selL (WinCfg.selC K)).mask) (x := if a = 8 - j + 1 then BitVec.allOnes 128 else 0)
    (by simp only [reduceVOpEval, show (TCombCfg.selL (WinCfg.selC K)).idx = .v17 from rfl, RegUpd.v_setV_self,
      RegUpd.v_setV_of_ne _ _ (show VReg.v19 ≠ .v17 by decide), e19, cmeq_dup2,
      ofNat_eq_iff ha64 hm]) ?_
  rw [show (TCombCfg.selL (WinCfg.selC K)).idx = .v17 from rfl, show (TCombCfg.selL (WinCfg.selC K)).mask = .v16 from rfl]
  generalize hs₁ : (s.setV .v17 (dup2 (BitVec.ofNat 64 (8 - j + 1)))).setV .v16
    (if a = 8 - j + 1 then BitVec.allOnes 128 else 0) = s₁
  obtain k₁ : VKeep [] [.v17, .v16] s s₁ := by
    rw [← hs₁]
    exact (VKeep.setV' _ _ (by simp)).trans (VKeep.setV' _ _ (by simp))
  obtain i₁ : s₁.v .v17 = dup2 (BitVec.ofNat 64 (8 - j + 1)) := by
    rw [← hs₁, RegUpd.v_setV_of_ne _ _ (by decide), RegUpd.v_setV_self]
  obtain m₁ : s₁.v .v16 = if a = 8 - j + 1 then BitVec.allOnes 128 else 0 := by
    rw [← hs₁, RegUpd.v_setV_self]
  rw [WP.block_append_iff]
  have L := ldsV_ok (WinCfg.selC K) hG (s := s₁) (o := 0) (by omega_using [hc]) (by decide) (fun i hi => by
    rw [k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil, Nat.zero_add]; exact hr i hi) (WinCfg.selC K) (Nat.le_refl _)
  simp only [Nat.zero_add] at L
  refine WP.mono L fun s₂ ⟨l₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (bselsV_ok (WinCfg.selC K) hG (s := s₂) (WinCfg.selC K) (Nat.le_refl _)) fun s₃ ⟨b₃, k₃⟩ => ?_
  obtain nld : ∀ r, (∀ i < WinCfg.selC K, (TCombCfg.selL (WinCfg.selC K)).ld.getD i .v20 ≠ r) →
      r ∉ (List.range (WinCfg.selC K)).map fun i => (TCombCfg.selL (WinCfg.selC K)).ld.getD i .v20 :=
    fun _ h => not_mem_map_range h
  obtain nacc : ∀ r, (∀ i < WinCfg.selC K, (TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0 ≠ r) →
      r ∉ (List.range (WinCfg.selC K)).map fun i => (TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0 :=
    fun _ h => not_mem_map_range h
  obtain i₃ : s₃.v .v17 = dup2 (BitVec.ofNat 64 (8 - j + 1)) := by
    rw [k₃.v _ (nacc _ fun i hi e => hG.acc_o i hi (by rw [e]; exact List.mem_cons_self ..)),
      k₂.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; exact List.mem_cons_self ..)), i₁]
  obtain a₃ : ∀ i < WinCfg.selC K, s₃.v ((TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) =
      if a = 8 - j + 1 then s.mem.read (s.gpr .x16 + BitVec.ofNat 64 (16 * i)) 16
      else s.v ((TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) := fun i hi => by
    obtain hm₂ : s₂.v .v16 = if a = 8 - j + 1 then BitVec.allOnes 128 else 0 := by
      rw [k₂.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))), m₁]
    obtain hacc : s₂.v ((TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) =
        s.v ((TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) := by
      rw [k₂.v _ (nld _ fun i' hi' e => hG.acc_ld i hi i' hi' e.symm), k₁.v _ fun h => hG.acc_o i hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with e | e <;> rw [e]
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..))]
    rw [b₃ i hi, hacc, l₂ i hi, show (TCombCfg.selL (WinCfg.selC K)).mask = .v16 from rfl, hm₂, bit_mask, k₁.mem,
      k₁.gpr _ List.not_mem_nil]
  obtain K₃ : VKeep [] (TCombCfg.selL (WinCfg.selC K)).wr s s₃ :=
    ((k₁.mono (fun _ h => h) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [SelGroup.wr, TCombCfg.selL])).trans
      (k₂.mono (fun _ h => h) (map_range_sub hG.ld_wr))).trans (k₃.mono (fun _ h => h) (map_range_sub hG.acc_wr))
  have hx16 : s₃.gpr .x16 = s.gpr .x16 := K₃.gpr _ List.not_mem_nil
  have hx17 : s₃.gpr .x17 = s.gpr .x17 := K₃.gpr _ List.not_mem_nil
  have W : WP isa (.block [.addImm .x .x16 .x16 (24 * K.M.n), .subImm .x .x17 .x17 1]) s₃ fun t =>
      t.gpr .x16 = s₃.gpr .x16 + BitVec.ofNat 64 (24 * K.M.n) ∧ t.gpr .x17 = s₃.gpr .x17 - BitVec.ofNat 64 1 ∧
      VKeep [.x16, .x17] [] s₃ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      show 24 * K.M.n < 4096 from (by omega_using [hc, hst]), show (1 : Nat) < 4096 by decide, ite_true,
      RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]
  refine WP.mono W fun t ⟨t16, t17, kt⟩ => ?_
  have x17' : t.gpr .x17 = BitVec.ofNat 64 (j - 1) := by
    rw [t17, hx17, I.x17, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h1]
  refine ⟨⟨by omega_using [hle], ?_, x17', ?_, fun i hi => ?_, (I.keep.trans (K₃.mono (fun _ h => absurd h List.not_mem_nil)
    fun _ h => h)).trans (kt.mono (fun _ h => h) fun _ h => absurd h List.not_mem_nil)⟩, x17'⟩
  · rw [t16, hx16, I.x16, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hj, Nat.mul_succ, hst]
  · rw [kt.v _ List.not_mem_nil, i₃, hj]
  · rw [kt.v _ List.not_mem_nil, a₃ i hi, hj, I.acc i hi, ← m₀, I.x16, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
    by_cases h : a = 8 - j + 1
    · rw [ite_t h, ite_t (show 1 ≤ a ∧ a ≤ 8 - j + 1 by omega_using [h]), h, Nat.add_sub_cancel]
    · rw [ite_f h]
      by_cases h' : 1 ≤ a ∧ a ≤ 8 - j
      · rw [ite_t h', ite_t (show 1 ≤ a ∧ a ≤ 8 - j + 1 by omega_using [h'])]
      · rw [ite_f h', ite_f (show ¬ (1 ≤ a ∧ a ≤ 8 - j + 1) by omega_using [h, h'])]

/-- `wordsVal` of `n` words at `o` from their words. -/
private theorem wv_eq (m m' : Mem) (base : Addr) {o o' n : Nat}
    (h : ∀ j < n, word m' base (o + 8 * j) = word m base (o' + 8 * j)) :
    wordsVal m' base o n = wordsVal m base o' n := wordsVal_of_words m m' base o o' n h

/-- The entry of digit `x19` into `E`, by the loop over the table (`selV`): what
`select` leaves, for fields of four words with `E`'s coordinates in a row. -/
theorem selV_ok (K : WinCfg) {size : Nat} (hn : K.M.n = 4) (hc : WinCfg.selC K = 6)
    (hxy : K.E.y = K.E.x + 32) (hyz : K.E.z = K.E.x + 64) (hE16 : K.E.x % 16 = 0)
    (hone : K.one < 2 ^ 256) (htb : K.tbl < 65536) : SelOkP K size (WinCfg.selV K) := by
  intro base k i s hL hA hs hi hx hbits
  have hnw := hs.nowrap
  have hJ := hL.J
  obtain hmag := mag_le (nib_lt k i)
  obtain hst : 24 * K.M.n = 16 * WinCfg.selC K := by rw [hn, hc]
  obtain hc8 : WinCfg.selC K ≤ 8 := by rw [hc]; decide
  obtain hG := selL_ok (WinCfg.selC K) hc8
  obtain nb := selL_bcast (WinCfg.selC K) hc8
  -- The table's and `E`'s bounds.
  obtain htbl : K.tbl + 768 ≤ size := by
    have := hL.lay.le _ (show K.tbl + 8 * K.M.n * 23 ∈ winSlots K by
      simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K (by decide)))
    rw [hn] at this; omega_using [this]
  obtain hEz : K.E.z + 8 * K.M.n ≤ size := hL.lay.le _ (winOther_mem (winE_mem _ (by simp)))
  obtain hE96 : K.E.x + 16 * 6 ≤ size := by rw [hyz, hn] at hEz; omega_using [hEz]
  have X := base + BitVec.ofNat 64 K.tbl
  obtain hreg : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 K.tbl) (16 * WinCfg.selC K * 8) :=
    ⟨_, List.mem_append_right _ hs.wr, by rw [hc]; exact hs.contains (d := K.tbl) (n := 768) htbl (by decide)⟩
  rw [WinCfg.selV, WinCfg.selHeadV]
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (nibble_ok hs K.bits (k := k) (j := i) (N := 4 * K.J) (by omega_using [hi]) hL.bits hA.bits4 hx hbits)
    fun s₁ ⟨n₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (magnitude_ok s₁ (nib_lt k i) n₁) fun s₂ ⟨m₂, _, k₂⟩ => ?_
  rw [List.singleton_append, ← List.singleton_append, WP.block_append_iff]
  have W5 : WP isa (.block [.movz .x .x5 1 0]) s₂ fun t =>
      t.gpr .x5 = BitVec.ofNat 64 1 ∧ Keeps [.x5] s₂ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true,
      RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    exact ⟨rfl, fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr), rfl, rfl, rfl, rfl⟩
  refine WP.mono W5 fun s₃ ⟨g₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (bcastV_ok s₃) fun s₄ ⟨b19, b28, _, k₄⟩ => ?_
  obtain h19 : s₄.v .v19 = dup2 (BitVec.ofNat 64 (mag (nib k i))) := by
    rw [b19, k₃.gpr _ (by decide), m₂]
  obtain h28 : s₄.v .v28 = dup2 1 := by rw [b28, g₃]; rfl
  rw [List.cons_append]
  refine wp_vop (d := .v17) (x := 0) (by simp only [reduceVOpEval, TCombCfg.selL]) ?_
  rw [WP.block_append_iff]
  refine WP.mono (selInits_ok (K.one <<< (64 * K.M.n)) hc8 (s := s₄.setV .v17 0) (WinCfg.selC K) (Nat.le_refl _))
    fun s₅ ⟨v₅, k₅⟩ => ?_
  have W16 : WP isa (.block [.movz .x .x16 (BitVec.ofNat 16 K.tbl) 0, .add .x .x16 .x0 .x16, .movz .x .x17 8 0]) s₅
      fun t => t.gpr .x16 = base + BitVec.ofNat 64 K.tbl ∧ t.gpr .x17 = BitVec.ofNat 64 8 ∧ VKeep [.x16, .x17] [] s₅ t := by
    obtain x0₅ : s₅.gpr .x0 = base := by
      rw [k₅.gpr _ (by decide), RegUpd.gpr_setV, k₄.gpr _ List.not_mem_nil, k₃.gpr _ (by decide),
        k₂.gpr _ (by decide), k₁.gpr _ (by decide), hs.x0]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 0 < Size.x.bits from by decide,
      ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left', x0₅]
    refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [Size.bits, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_zero,
        Nat.shiftLeft_zero]
      omega_using [htb]
    · decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]
  refine WP.mono W16 fun s₆ ⟨x16₆, x17₆, k₆⟩ => ?_
  -- The loop's invariant from here.
  obtain K06 : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s s₆ := by
    have a₁ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s s₁ := k₁.mono (by decide)
    have a₂ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s₁ s₂ := k₂.mono (by decide)
    have a₃ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s₂ s₃ := k₃.mono (by decide)
    have a₄ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s₃ s₄ := k₄.keeps.mono fun _ h => absurd h List.not_mem_nil
    have a₄' : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s₄ (s₄.setV .v17 0) :=
      (VKeep.setV' s₄ (ws := [.v17]) 0 (List.mem_singleton_self _)).keeps.mono fun _ h => absurd h List.not_mem_nil
    have a₅ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] (s₄.setV .v17 0) s₅ := k₅.keeps.mono (by decide)
    have a₆ : Keeps [.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17] s₅ s₆ := k₆.keeps.mono (by decide)
    exact (((((a₁.trans a₂).trans a₃).trans a₄).trans a₄').trans a₅).trans a₆
  obtain hX : InRegions (s₆.rd ++ s₆.wr) (base + BitVec.ofNat 64 K.tbl) (16 * WinCfg.selC K * 8) := by
    rw [K06.rd, K06.wr]; exact hreg
  obtain i₆ : s₆.v .v17 = 0 := by
    rw [k₆.v _ List.not_mem_nil, k₅.v _ (not_mem_map_range fun w hw e => hG.acc_o w hw (by rw [e]; exact List.mem_cons_self ..)),
      RegUpd.v_setV_self]
  obtain v19₆ : s₆.v .v19 = dup2 (BitVec.ofNat 64 (mag (nib k i))) := by
    rw [k₆.v _ List.not_mem_nil, k₅.v _ (not_mem_map_range fun w hw e => hG.acc_o w hw (by
      rw [e]; simp only [List.mem_cons, true_or, or_true])), RegUpd.v_setV_of_ne _ _ (by decide), h19]
  obtain v28₆ : s₆.v .v28 = dup2 1 := by
    rw [k₆.v _ List.not_mem_nil, k₅.v _ (not_mem_map_range fun w hw e => hG.acc_o w hw (by
      rw [e]; simp only [List.mem_cons, true_or, or_true])), RegUpd.v_setV_of_ne _ _ (by decide), h28]
  obtain I₆ : SelInvV K (base + BitVec.ofNat 64 K.tbl) (mag (nib k i)) s₆ 8 s₆ :=
    ⟨Nat.le_refl _, by rw [x16₆, Nat.sub_self, Nat.mul_zero, BitVec.add_zero], x17₆,
      by rw [i₆, Nat.sub_self]; exact dup2_zero.symm, fun w hw => by
        rw [k₆.v _ List.not_mem_nil, v₅ w hw, Nat.sub_self, ite_f (show ¬ (1 ≤ mag (nib k i) ∧ mag (nib k i) ≤ 0) by
          omega_using [])], VKeep.refl _ _ _⟩
  refine WP.seq (countLoopR_ok (Inv := SelInvV K (base + BitVec.ofNat 64 K.tbl) (mag (nib k i)) s₆) (n := 8)
    (Q := fun s₇ => WP isa _ s₇ _) (by decide)
    (fun j s' h1 _ I => selBodyV_ok K hc8 hst hmag v19₆ v28₆ hX h1 I) (fun s₇ I => ?_) (by decide) I₆)
  obtain hs₇ : Scr s₇ base size := hs.of_keeps (K06.trans (I.keep.keeps.mono (by decide))) (by decide)
  rw [show List.range (WinCfg.selC K) = List.range 6 by rw [hc]]
  refine WP.mono (qstoresV_ok (fun i => (TCombCfg.selL (WinCfg.selC K)).acc.getD i .v0) hs₇ hE16 6 hE96)
    fun t ⟨wt, kt, _, Ot⟩ => ?_
  have m₇ : s₇.mem = s.mem := I.keep.mem.trans K06.mem
  -- The words of `E`.
  obtain hw : ∀ w < 12, word t.mem base (K.E.x + 8 * w) =
      if 1 ≤ mag (nib k i) then word s.mem base (K.tbl + 96 * (mag (nib k i) - 1) + 8 * w)
      else wordOf (K.one <<< (64 * K.M.n)) w := fun w hw => by
    rw [wt w hw, I.acc _ (by rw [hc]; omega_using [hw]), Nat.sub_zero, hc]
    by_cases h : 1 ≤ mag (nib k i)
    · rw [ite_t (show 1 ≤ mag (nib k i) ∧ mag (nib k i) ≤ 8 from ⟨h, hmag⟩), ite_t h,
        vdword_read16 _ _ (Nat.mod_lt _ (by decide)), K06.mem]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
      congr 3
      omega_using []
    · rw [ite_f (show ¬ (1 ≤ mag (nib k i) ∧ mag (nib k i) ≤ 8) from fun h' => h h'.1), ite_f h]
      rcases Nat.mod_two_eq_zero_or_one w with e | e
      · rw [e, vdword_ofVDwords_0, show 2 * (w / 2) = w by omega_using [e]]
      · rw [e, vdword_ofVDwords_1, show 2 * (w / 2) + 1 = w by omega_using [e]]
  obtain hts : ∀ c < 3, tblSlot K c (mag (nib k i) - 1) = K.tbl + 96 * (mag (nib k i) - 1) + 32 * c := by
    intro c _; rw [tblSlot, hn]; try omega_using []
  obtain hone0 : ∀ j, wordOf (K.one <<< (64 * K.M.n)) (8 + j) = BitVec.ofNat 64 (0 >>> (64 * j)) := fun j => by
    rw [hn, show 8 + j = 4 + (4 + j) by omega_using [], wordOf_shiftLeft_ge, wordOf, Nat.zero_shiftRight]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hone (Nat.pow_le_pow_right (by decide)
      (by omega_using [])))]
  have hn4 : 8 * K.M.n = 32 := by rw [hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have sub : ∀ r ∈ [Reg.x2, .x3, .x4, .x5, .x6, .x9, .x16, .x17], r ∈ combClob K.M.n := by rw [hn]; decide
    exact (((Keeps.regs K06).mono sub).trans ((Keeps.regs (I.keep.keeps)).mono (fun r hr => sub r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)))).trans
      (kt.mono fun _ h => absurd h List.not_mem_nil)
  · rw [kt.gpr _ List.not_mem_nil, I.keep.gpr _ (by decide), K06.gpr _ (by decide)]
  · rw [kt.gpr _ List.not_mem_nil, I.keep.gpr _ (by decide), K06.gpr _ (by decide)]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    rw [Ot x (by rw [hyz, hxy, hn] at hx; omega_using [hx]), m₇]
  · by_cases h : mag (nib k i) = 0
    · rw [ite_t h]
      refine wordsVal_of_shifts _ _ _ _ _ (Nat.two_pow_pos _) fun j hj => ?_
      rw [hw j (by rw [hn] at hj; omega_using [hj]), ite_f (by omega_using [h]), wordOf_shiftLeft_lt _ _ _ hj, Nat.zero_shiftRight]; rfl
    · rw [ite_f h]
      refine wv_eq _ _ _ fun j hj => ?_
      rw [hw j (by rw [hn] at hj; omega_using [hj]), ite_t (by omega_using [h]), hts 0 (by decide)]; rfl
  · by_cases h : mag (nib k i) = 0
    · rw [ite_t h]
      refine wordsVal_of_shifts _ _ _ _ _ (by rw [hn]; exact hone) fun j hj => ?_
      rw [hxy, show K.E.x + 32 + 8 * j = K.E.x + 8 * (4 + j) by omega_using [], hw (4 + j) (by rw [hn] at hj; omega_using [hj]),
        ite_f (by omega_using [h]), hn, wordOf_shiftLeft_ge, wordOf]
    · rw [ite_f h]
      refine wv_eq _ _ _ fun j hj => ?_
      rw [hxy, show K.E.x + 32 + 8 * j = K.E.x + 8 * (4 + j) by omega_using [], hw (4 + j) (by rw [hn] at hj; omega_using [hj]),
        ite_t (by omega_using [h]), hts 1 (by decide)]
      exact congrArg (word s.mem base) (by omega_using [])
  · by_cases h : mag (nib k i) = 0
    · rw [ite_t h]
      refine wordsVal_of_shifts _ _ _ _ _ (Nat.two_pow_pos _) fun j hj => ?_
      rw [hyz, show K.E.x + 64 + 8 * j = K.E.x + 8 * (8 + j) by omega_using [], hw (8 + j) (by rw [hn] at hj; omega_using [hj]),
        ite_f (by omega_using [h]), hone0]
    · rw [ite_f h]
      refine wv_eq _ _ _ fun j hj => ?_
      rw [hyz, show K.E.x + 64 + 8 * j = K.E.x + 8 * (8 + j) by omega_using [], hw (8 + j) (by rw [hn] at hj; omega_using [hj]),
        ite_t (by omega_using [h]), hts 2 (by decide)]
      exact congrArg (word s.mem base) (by omega_using [])

end VG.Proof.Weierstrass.AArch64
