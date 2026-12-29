module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Comb
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.Words
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import Mathlib.Tactic.ClearExcept
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombPublic
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall

/-! # General-curve fixed-base comb: the selection by a loop, and Hamburg's signed comb -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-! ## The selection by a loop -/

theorem selL_ok : ∀ c ≤ 8, GOk (TCombCfg.selL c) c := by
  intro c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert c <;> decide

theorem selL_bcast : ∀ c ≤ 8, ∀ r ∈ [VReg.v19, .v28], r ∉ (TCombCfg.selL c).wr := by decide

/-- The accumulators `0 … k - 1` set to the pairs of words of `v`. -/
theorem selInits_ok (v : Nat) {c : Nat} (hc : c ≤ 8) {s : State} : ∀ k ≤ c,
    WP isa (.block ((List.range k).flatMap (TCombCfg.selInit v c))) s fun t =>
      (∀ i < k, t.v ((TCombCfg.selL c).acc.getD i .v0) = ofVDwords (wordOf v (2 * i)) (wordOf v (2 * i + 1))) ∧
      VKeep [.x6] ((List.range k).map fun i => (TCombCfg.selL c).acc.getD i .v0) s t
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VKeep.refl _ _ _⟩
  | k + 1, hk => by
    obtain hG := selL_ok c hc
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (selInits_ok v hc k (by omega_using [hk])) fun s₁ ⟨v₁, k₁⟩ => ?_
    have fin : ∀ {u : State}, VKeep [.x6] [(TCombCfg.selL c).acc.getD k .v0] s₁ u →
        u.v ((TCombCfg.selL c).acc.getD k .v0) = ofVDwords (wordOf v (2 * k)) (wordOf v (2 * k + 1)) →
        (∀ i < k + 1, u.v ((TCombCfg.selL c).acc.getD i .v0) = ofVDwords (wordOf v (2 * i)) (wordOf v (2 * i + 1))) ∧
        VKeep [.x6] ((List.range k ++ [k]).map fun i => (TCombCfg.selL c).acc.getD i .v0) s u := by
      intro u ku eu
      refine ⟨fun i hi => ?_, (k₁.mono (fun _ h => h) fun _ h => by
        rw [List.map_append]; exact List.mem_append_left _ h).trans (ku.mono (fun _ h => h) fun _ h => by
        rw [List.map_append]; exact List.mem_append_right _ h)⟩
      rcases Nat.lt_or_ge i k with h | h
      · rw [ku.v _ (by
          rw [List.mem_singleton]; exact hG.acc i (by omega_using [hk, h]) k (by omega_using [hk]) (by omega_using [h])), v₁ i h]
      · obtain rfl : i = k := by omega_using [hi, h]
        exact eu
    unfold TCombCfg.selInit
    split
    · rename_i h0
      refine wp_vop (d := (TCombCfg.selL c).acc.getD k .v0) (x := 0) (by simp only [reduceVOpEval]) (WP.block_nil (fin
        ((VKeep.setV' _ _ (List.mem_cons_self ..)).mono (fun _ h => absurd h List.not_mem_nil) fun _ h => h) ?_))
      rw [RegUpd.v_setV_self, h0.1, h0.2]
      exact dup2_zero.symm
    · simp only [List.append_assoc]
      rw [WP.block_append_iff]
      refine WP.mono (const64v_ok s₁ .x6 _) fun s₂ ⟨g₂, kk₂, vv₂⟩ => ?_
      rw [List.singleton_append]
      refine wp_vop (d := (TCombCfg.selL c).acc.getD k .v0)
        (x := setLane (s₁.v ((TCombCfg.selL c).acc.getD k .v0)) 64 0 (wordOf v (2 * k)))
        (by simp only [VOp.eval, vv₂, g₂, Nat.zero_lt_two, ite_true]) ?_
      rw [WP.block_append_iff]
      refine WP.mono (const64v_ok _ .x6 _) fun s₃ ⟨g₃, kk₃, vv₃⟩ => ?_
      refine wp_vop (d := (TCombCfg.selL c).acc.getD k .v0)
        (x := ofVDwords (wordOf v (2 * k)) (wordOf v (2 * k + 1)))
        (by simp only [VOp.eval, vv₃, g₃, RegUpd.v_setV_self, Nat.one_lt_two, ite_true, setLane_two])
        (WP.block_nil (fin ?_ (RegUpd.v_setV_self ..)))
      refine ⟨fun r hr => (kk₃.gpr r hr).trans (kk₂.gpr r hr), kk₃.mem.trans kk₂.mem, kk₃.rd.trans kk₂.rd,
        kk₃.wr.trans kk₂.wr, kk₃.sp.trans kk₂.sp, fun r hr => ?_⟩
      rw [List.mem_singleton] at hr
      rw [RegUpd.v_setV_of_ne _ _ hr, vv₃, RegUpd.v_setV_of_ne _ _ hr, vv₂]

/-- What the accumulators hold after `m` entries of the table at `X` in
`mem`, for the magnitude `a`. -/
def AccL (K : TCombCfg) (X : Addr) (a : Nat) (mem : Mem) (m : Nat) (s : State) : Prop :=
  ∀ i < K.M.n, s.v ((TCombCfg.selL K.M.n).acc.getD i .v0) =
    if 1 ≤ a ∧ a ≤ m then mem.read (X + BitVec.ofNat 64 (16 * K.M.n * (a - 1) + 16 * i)) 16
    else ofVDwords (wordOf (K.one <<< (64 * K.M.n)) (2 * i)) (wordOf (K.one <<< (64 * K.M.n)) (2 * i + 1))

/-- What holds with `j` pairs of entries of the table at `X` left, for the
magnitude `a`, from the state `s₀` before the loop. -/
structure SelInvL (K : TCombCfg) (X : Addr) (a : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : 2 * j ≤ K.H
  x16 : s.gpr .x16 = X + BitVec.ofNat 64 (16 * K.M.n * (K.H - 2 * j))
  x17 : s.gpr .x17 = BitVec.ofNat 64 j
  idx : s.v .v17 = dup2 (BitVec.ofNat 64 (K.H - 2 * j))
  acc : AccL K X a s₀.mem (K.H - 2 * j) s
  keep : VKeep [.x16, .x17] (TCombCfg.selL K.M.n).wr s₀ s

/-- Entry `m + 1`, at `x16 + o`. -/
theorem selEntryL_ok (K : TCombCfg) {X : Addr} {a m o : Nat} {s : State} (hn : K.M.n ≤ 8) (ha : a < 2 ^ 64)
    (hm : m + 1 < 2 ^ 64) (ho : o % 16 = 0 ∧ o ≤ 128) (hidx : s.v .v17 = dup2 (BitVec.ofNat 64 m))
    (e19 : s.v .v19 = dup2 (BitVec.ofNat 64 a)) (e28 : s.v .v28 = dup2 1)
    (x16 : s.gpr .x16 + BitVec.ofNat 64 o = X + BitVec.ofNat 64 (16 * K.M.n * m))
    (hr : ∀ i < K.M.n, InRegions (s.rd ++ s.wr) (s.gpr .x16 + BitVec.ofNat 64 (o + 16 * i)) 16)
    (A : AccL K X a s.mem m s) :
    WP isa (.block (K.selEntryL o)) s fun t => t.v .v17 = dup2 (BitVec.ofNat 64 (m + 1)) ∧
      AccL K X a s.mem (m + 1) t ∧ VKeep [] (TCombCfg.selL K.M.n).wr s t := by
  obtain hG := selL_ok K.M.n hn
  unfold TCombCfg.selEntryL
  simp only [List.cons_append, List.nil_append]
  refine wp_vop (d := (TCombCfg.selL K.M.n).idx) (x := dup2 (BitVec.ofNat 64 (m + 1)))
    (by
      simp only [reduceVOpEval, show (TCombCfg.selL K.M.n).idx = .v17 from rfl, hidx, e28, map2_dup2]
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]) ?_
  refine wp_vop (d := (TCombCfg.selL K.M.n).mask) (x := if a = m + 1 then BitVec.allOnes 128 else 0)
    (by simp only [reduceVOpEval, show (TCombCfg.selL K.M.n).idx = .v17 from rfl, RegUpd.v_setV_self,
      RegUpd.v_setV_of_ne _ _ (show VReg.v19 ≠ .v17 by decide), e19, cmeq_dup2,
      ofNat_eq_iff ha hm]) ?_
  rw [show (TCombCfg.selL K.M.n).idx = .v17 from rfl, show (TCombCfg.selL K.M.n).mask = .v16 from rfl]
  generalize hs₁ : (s.setV .v17 (dup2 (BitVec.ofNat 64 (m + 1)))).setV .v16
    (if a = m + 1 then BitVec.allOnes 128 else 0) = s₁
  obtain k₁ : VKeep [] [.v17, .v16] s s₁ := by
    rw [← hs₁]
    exact (VKeep.setV' _ _ (by simp)).trans (VKeep.setV' _ _ (by simp))
  obtain i₁ : s₁.v .v17 = dup2 (BitVec.ofNat 64 (m + 1)) := by
    rw [← hs₁, RegUpd.v_setV_of_ne _ _ (by decide), RegUpd.v_setV_self]
  obtain m₁ : s₁.v .v16 = if a = m + 1 then BitVec.allOnes 128 else 0 := by
    rw [← hs₁, RegUpd.v_setV_self]
  rw [WP.block_append_iff]
  refine WP.mono (ldsV_ok K.M.n hG (s := s₁) (o := o) (by omega_using [hn, ho]) (by omega_using [ho]) (fun i hi => by
    rw [k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil]; exact hr i hi) K.M.n (Nat.le_refl _)) fun s₂ ⟨l₂, k₂⟩ => ?_
  refine WP.mono (bselsV_ok K.M.n hG (s := s₂) K.M.n (Nat.le_refl _)) fun s₃ ⟨b₃, k₃⟩ => ?_
  obtain nld : ∀ r, (∀ i < K.M.n, (TCombCfg.selL K.M.n).ld.getD i .v20 ≠ r) →
      r ∉ (List.range K.M.n).map fun i => (TCombCfg.selL K.M.n).ld.getD i .v20 := fun _ h => not_mem_map_range h
  obtain nacc : ∀ r, (∀ i < K.M.n, (TCombCfg.selL K.M.n).acc.getD i .v0 ≠ r) →
      r ∉ (List.range K.M.n).map fun i => (TCombCfg.selL K.M.n).acc.getD i .v0 := fun _ h => not_mem_map_range h
  obtain i₃ : s₃.v .v17 = dup2 (BitVec.ofNat 64 (m + 1)) := by
    rw [k₃.v _ (nacc _ fun i hi e => hG.acc_o i hi (by rw [e]; exact List.mem_cons_self ..)),
      k₂.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; exact List.mem_cons_self ..)), i₁]
  obtain a₃ : ∀ i < K.M.n, s₃.v ((TCombCfg.selL K.M.n).acc.getD i .v0) =
      if a = m + 1 then s.mem.read (s.gpr .x16 + BitVec.ofNat 64 (o + 16 * i)) 16
      else s.v ((TCombCfg.selL K.M.n).acc.getD i .v0) := fun i hi => by
    obtain hm₂ : s₂.v .v16 = if a = m + 1 then BitVec.allOnes 128 else 0 := by
      rw [k₂.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))), m₁]
    obtain hacc : s₂.v ((TCombCfg.selL K.M.n).acc.getD i .v0) = s.v ((TCombCfg.selL K.M.n).acc.getD i .v0) := by
      rw [k₂.v _ (nld _ fun i' hi' e => hG.acc_ld i hi i' hi' e.symm), k₁.v _ fun h => hG.acc_o i hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with e | e <;> rw [e]
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..))]
    rw [b₃ i hi, hacc, l₂ i hi, show (TCombCfg.selL K.M.n).mask = .v16 from rfl, hm₂, bit_mask, k₁.mem,
      k₁.gpr _ List.not_mem_nil]
  obtain K₃ : VKeep [] (TCombCfg.selL K.M.n).wr s s₃ :=
    ((k₁.mono (fun _ h => h) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [SelGroup.wr, TCombCfg.selL])).trans
      (k₂.mono (fun _ h => h) (map_range_sub hG.ld_wr))).trans (k₃.mono (fun _ h => h) (map_range_sub hG.acc_wr))
  refine ⟨i₃, fun i hi => ?_, K₃⟩
  rw [a₃ i hi, A i hi, BitVec.ofNat_add, ← BitVec.add_assoc, x16, BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases h : a = m + 1
  · rw [ite_t h, ite_t (show 1 ≤ a ∧ a ≤ m + 1 by omega_using [h]), h, Nat.add_sub_cancel]
  · rw [ite_f h]
    by_cases h' : 1 ≤ a ∧ a ≤ m
    · rw [ite_t h', ite_t (show 1 ≤ a ∧ a ≤ m + 1 by omega_using [h'])]
    · rw [ite_f h', ite_f (show ¬ (1 ≤ a ∧ a ≤ m + 1) by omega_using [h, h'])]

theorem selBodyL_ok (K : TCombCfg) {X : Addr} {a : Nat} {s₀ : State} (hn : K.M.n ≤ 8) (hH : K.H ≤ 128)
    (ha : a ≤ K.H) (h19 : s₀.v .v19 = dup2 (BitVec.ofNat 64 a)) (h28 : s₀.v .v28 = dup2 1)
    (hreg : InRegions (s₀.rd ++ s₀.wr) X (16 * K.M.n * K.H))
    {j : Nat} {s : State} (h1 : 1 ≤ j) (I : SelInvL K X a s₀ j s) :
    WP isa (.block K.selBodyL) s fun s' => SelInvL K X a s₀ (j - 1) s' ∧ s'.gpr .x17 = BitVec.ofNat 64 (j - 1) := by
  have hle := I.le
  obtain nb := selL_bcast K.M.n hn
  obtain hj : K.H - 2 * (j - 1) = K.H - 2 * j + 1 + 1 := by omega_using [h1, hle]
  obtain ha64 : a < 2 ^ 64 := by omega_using [ha, hH]
  have hmul : 16 * K.M.n * (K.H - 2 * j + 1) = 16 * K.M.n * (K.H - 2 * j) + 16 * K.M.n := Nat.mul_succ ..
  obtain hr : ∀ u < 2, ∀ i < K.M.n, InRegions (s₀.rd ++ s₀.wr)
      (s.gpr .x16 + BitVec.ofNat 64 (16 * K.M.n * u + 16 * i)) 16 := fun u hu i hi => by
    have := tbl_region (o := 0) (c := K.M.n) hreg (by omega_using []) (K.H - 2 * j + u) (by omega_using [h1, hle, hu]) i hi
    rw [I.x16, BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.add_assoc, ← Nat.mul_add]
    exact this
  have m₀ : s.mem = s₀.mem := I.keep.mem
  unfold TCombCfg.selBodyL
  rw [WP.block_append_iff]
  refine WP.mono (selEntryL_ok K (X := X) hn ha64 (by omega_using [hH]) (by decide) I.idx
    (by rw [I.keep.v _ (nb _ (by simp)), h19]) (by rw [I.keep.v _ (nb _ (by simp)), h28])
    (by rw [I.x16, BitVec.add_zero]) (fun i hi => by
      have := hr 0 (by decide) i hi
      rw [I.keep.rd, I.keep.wr]; rwa [Nat.mul_zero] at this) (by rw [m₀]; exact I.acc)) fun s₁ ⟨i₁, A₁, k₁⟩ => ?_
  have m₁ : s₁.mem = s.mem := k₁.mem
  have g₁ : s₁.gpr .x16 = s.gpr .x16 := k₁.gpr _ List.not_mem_nil
  rw [WP.block_append_iff]
  refine WP.mono (selEntryL_ok K (X := X) (s := s₁) hn ha64 (by omega_using [hH]) (by omega_using [hn]) i₁
    (by rw [k₁.v _ (nb _ (by simp)), I.keep.v _ (nb _ (by simp)), h19])
    (by rw [k₁.v _ (nb _ (by simp)), I.keep.v _ (nb _ (by simp)), h28])
    (by rw [g₁, I.x16, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hmul]) (fun i hi => by
      have := hr 1 (by decide) i hi
      rw [k₁.rd, k₁.wr, I.keep.rd, I.keep.wr, g₁]; rwa [Nat.mul_one] at this) (by rw [m₁]; exact A₁))
    fun s₃ ⟨i₃, A₃, k₂⟩ => ?_
  have K₃ : VKeep [] (TCombCfg.selL K.M.n).wr s s₃ := k₁.trans k₂
  have hx16 : s₃.gpr .x16 = s.gpr .x16 := K₃.gpr _ List.not_mem_nil
  have hx17 : s₃.gpr .x17 = s.gpr .x17 := K₃.gpr _ List.not_mem_nil
  have W : WP isa (.block [.addImm .x .x16 .x16 (32 * K.M.n), .subImm .x .x17 .x17 1]) s₃ fun t =>
      t.gpr .x16 = s₃.gpr .x16 + BitVec.ofNat 64 (32 * K.M.n) ∧ t.gpr .x17 = s₃.gpr .x17 - BitVec.ofNat 64 1 ∧
      VKeep [.x16, .x17] [] s₃ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      show 32 * K.M.n < 4096 from (by omega_using [hn]), show (1 : Nat) < 4096 by decide, ite_true, RegUpd.gpr_write,
      ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]
  refine WP.mono W fun t ⟨t16, t17, kt⟩ => ?_
  have x17' : t.gpr .x17 = BitVec.ofNat 64 (j - 1) := by
    rw [t17, hx17, I.x17, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h1]
  refine ⟨⟨by omega_using [hle], ?_, x17', ?_, fun i hi => ?_, (I.keep.trans (K₃.mono (fun _ h => absurd h List.not_mem_nil)
    fun _ h => h)).trans (kt.mono (fun _ h => h) fun _ h => absurd h List.not_mem_nil)⟩, x17'⟩
  · rw [t16, hx16, I.x16, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hj, Nat.mul_succ, hmul]
    congr 2; omega_using []
  · rw [kt.v _ List.not_mem_nil, i₃, hj]
  · rw [kt.v _ List.not_mem_nil, hj, ← m₀, ← m₁]; exact A₃ i hi

theorem selHeadL_ok (K : TCombCfg) (hn : K.M.n ≤ 8) (hH : K.H ≤ 128) (hH2 : K.H % 2 = 0) {X : Addr} {a : Nat} {s : State}
    (h16 : s.gpr .x16 = X) :
    WP isa (.block K.selHeadL) s fun t => SelInvL K X a t (K.H / 2) t ∧ VKeep [.x6, .x17] (TCombCfg.selL K.M.n).wr s t := by
  obtain hG := selL_ok K.M.n hn
  rw [TCombCfg.selHeadL, List.cons_append]
  refine wp_vop (d := .v17) (x := 0) (by simp only [reduceVOpEval, TCombCfg.selL]) ?_
  rw [WP.block_append_iff]
  refine WP.mono (selInits_ok _ hn (s := s.setV .v17 0) K.M.n (Nat.le_refl _)) fun s₁ ⟨v₁, k₁⟩ => ?_
  have hi : s₁.v .v17 = 0 := by
    rw [k₁.v _ (not_mem_map_range fun i hi e => hG.acc_o i hi (by rw [e]; exact List.mem_cons_self ..)),
      RegUpd.v_setV_self]
  have k₀ : VKeep [.x6] (TCombCfg.selL K.M.n).wr s s₁ :=
    ((VKeep.setV' s 0 (by simp [SelGroup.wr, TCombCfg.selL])).mono (fun _ h => absurd h List.not_mem_nil)
      fun _ h => h).trans (k₁.mono (fun _ h => h) (map_range_sub hG.acc_wr))
  have W : WP isa (.block [.movz .x .x17 (BitVec.ofNat 16 (K.H / 2)) 0]) s₁ fun t =>
      t.gpr .x17 = BitVec.ofNat 64 (K.H / 2) ∧ VKeep [.x17] [] s₁ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true,
      RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨?_, fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr), rfl, rfl, rfl,
      rfl, fun _ _ => rfl⟩
    apply BitVec.eq_of_toNat_eq
    simp only [Size.bits, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftLeft_zero]
    omega_using [hH]
  have e0 : K.H - 2 * (K.H / 2) = 0 := by omega_using [hH2]
  refine WP.mono W fun t ⟨t17, kt⟩ => ⟨⟨by omega_using [], ?_, t17, ?_, fun i hi' => ?_, VKeep.refl _ _ _⟩,
    (k₀.mono (by simp) fun _ h => h).trans (kt.mono (by simp) fun _ h => absurd h List.not_mem_nil)⟩
  · rw [kt.gpr _ (by decide), k₀.gpr _ (by decide), h16, e0, Nat.mul_zero, BitVec.add_zero]
  · rw [kt.v _ List.not_mem_nil, hi, e0]; exact dup2_zero.symm
  · rw [kt.v _ List.not_mem_nil, v₁ i hi', e0, ite_f (show ¬ (1 ≤ a ∧ a ≤ 0) by omega_using [])]

/-- `selectL` does what `select` does. -/
theorem selectL_ok (K : TCombCfg) (hn : K.M.n ≤ 8) (hxy : K.E.y = K.E.x + 8 * K.M.n) : TSelOk K K.selectL := by
  intro s base size hs j a T hx19 hx2 ha hH2 hH0 hH htb hH7 hT hE hE16 hap hone hreg hout
  have hnw := hs.nowrap
  obtain hEx := hE K.E.x (by simp)
  obtain hEy := hE K.E.y (by simp)
  obtain hEz := hE K.E.z (by simp)
  obtain ⟨-, axz, ayz⟩ := hap
  obtain ha64 : a < 2 ^ 64 := by omega_using [ha, hH7]
  rw [TCombCfg.selectL]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selSetup_ok K hx19 hT htb) fun s₁ ⟨e16, e7, e5, e1, k₁⟩ => ?_
  obtain h2₁ : s₁.gpr .x2 = BitVec.ofNat 64 a := by rw [k₁.gpr _ (by decide), hx2]
  refine WP.mono (bcastV_ok s₁) fun s₂ ⟨b19, b28, _, k₂⟩ => ?_
  refine WP.mono (selHeadL_ok K hn hH7 hH2 (a := a) (X := T + BitVec.ofNat 64 (j * K.tblBytes))
    (by rw [k₂.gpr _ List.not_mem_nil, e16])) fun s₃ ⟨I₃, k₃⟩ => ?_
  obtain nb := selL_bcast K.M.n hn
  obtain h19 : s₃.v .v19 = dup2 (BitVec.ofNat 64 a) := by rw [k₃.v _ (nb _ (by simp)), b19, h2₁]
  obtain h28 : s₃.v .v28 = dup2 1 := by rw [k₃.v _ (nb _ (by simp)), b28, e5]
  obtain hreg₃ : InRegions (s₃.rd ++ s₃.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n * K.H) := by
    rw [k₃.rd, k₃.wr, k₂.rd, k₂.wr, k₁.rd, k₁.wr]; exact hreg
  obtain K03 : Keeps [.x1, .x5, .x6, .x7, .x16, .x17] s s₃ :=
    ((k₁.mono (by decide)).trans (k₂.keeps.mono fun _ h => absurd h List.not_mem_nil)).trans (k₃.keeps.mono (by decide))
  refine WP.seq (countLoopR_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (j * K.tblBytes)) a s₃) (n := K.H / 2)
    (Q := fun s₄ => WP isa _ s₄ _) (by omega_using [hH7])
    (fun i s' h1 _ I => selBodyL_ok K hn hH7 ha h19 h28 hreg₃ h1 I) (fun s₄ I => ?_) (by omega_using [hH0, hH2]) I₃)
  obtain K04 : Keeps [.x1, .x5, .x6, .x7, .x16, .x17] s s₄ := K03.trans (I.keep.keeps.mono (by decide))
  obtain hs₄ : Scr s₄ base size := hs.of_keeps K04 (by decide)
  have hm₄ : s₄.mem = s.mem := K04.mem
  rw [WP.block_append_iff]
  refine WP.mono (qstoresV_ok (fun i => (TCombCfg.selL K.M.n).acc.getD i .v0) hs₄ hE16.1 K.M.n
    (by omega_using [hEy, hxy])) fun s₅ ⟨w₅, kr₅, _, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs kr₅ (by decide)
  obtain w : ∀ w < 2 * K.M.n, word s₅.mem base (K.E.x + 8 * w) =
      selEW K s₄.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) a w := fun w hw => by
    rw [w₅ w hw, I.acc _ (by omega_using [hw]), selEW, hm₄, K03.mem, Nat.mul_zero, Nat.sub_zero]
    by_cases h : 1 ≤ a
    · rw [ite_t (show 1 ≤ a ∧ a ≤ K.H from ⟨h, ha⟩), ite_t h, vdword_read16 _ _ (Nat.mod_lt _ (by decide)), BitVec.add_assoc,
        BitVec.ofNat_add_ofNat, show 16 * K.M.n * (a - 1) + 16 * (w / 2) + 8 * (w % 2) = 16 * K.M.n * (a - 1) + 8 * w by
          omega_using []]
    · rw [ite_f (show ¬ (1 ≤ a ∧ a ≤ K.H) from fun h' => h h'.1), ite_f h]
      rcases Nat.mod_two_eq_zero_or_one w with e | e
      · rw [e, vdword_ofVDwords_0, show 2 * (w / 2) = w by omega_using [e]]
      · rw [e, vdword_ofVDwords_1, show 2 * (w / 2) + 1 = w by omega_using [e]]
  obtain XY := selXY_of_words K hxy (s := { s₅ with mem := s₄.mem }) hone w ⟨fun _ _ => rfl, rfl, rfl, rfl⟩ O₅ hs₅
  have ex : wordsVal s₅.mem base K.E.x K.M.n = _ := XY.x
  have ey : wordsVal s₅.mem base K.E.y K.M.n = _ := XY.y
  have U₅ : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)] s₄.mem s₅.mem := XY.unch
  obtain g₅ : ∀ r ∈ [Reg.x2, .x5, .x7], s₅.gpr r = s₁.gpr r := fun r hr => by
    have h6 : r ∉ [Reg.x6, .x17] ∧ r ∉ [Reg.x16, .x17] := by revert r; decide
    rw [kr₅.gpr _ List.not_mem_nil, I.keep.gpr _ h6.2, k₃.gpr _ h6.1, k₂.gpr _ List.not_mem_nil]
  rw [TCombCfg.selZ, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (selZ_carry s₅ ha64 (by rw [g₅ _ (by simp), h2₁]) (by rw [g₅ _ (by simp), e5]))
    fun s₆ ⟨c₆, k₆⟩ => ?_
  obtain hs₆ := hs₅.of_keeps k₆ (by decide)
  refine WP.mono (zWords_ok K hs₆ (by rw [k₆.gpr _ (by decide), g₅ _ (by simp), e7]) hEz.1 hEz.2
    K.M.n (Nat.le_refl _)) fun t ⟨wt, _, kt, Ot⟩ => ?_
  have hm₆ : s₆.mem = s₅.mem := k₆.mem
  obtain b64 : ∀ d ∈ [K.E.x, K.E.y, K.E.z], d + 8 * K.M.n ≤ 2 ^ 64 := fun d hd => by
    have := (hE d hd).1; omega_using [hnw, this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Ot.wordsVal axz (b64 _ (by simp)), hm₆, ex, ← hm₄]
  · rw [Ot.wordsVal ayz (b64 _ (by simp)), hm₆, ey, ← hm₄]
  · refine wordsVal_of_shifts _ _ _ _ _ (by split <;> [exact hone; exact Nat.two_pow_pos _])
      fun i hi => ?_
    rw [wt i hi, c₆]
    by_cases h : 1 ≤ a <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> [rfl; simp]
  · have sub : ∀ L : List Reg, (∀ r ∈ L, r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x16, .x17]) → ∀ r ∈ L,
        r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x16, .x17] ++ entryRegs K.M.n :=
      fun _ h r hr => List.mem_append_left _ (h r hr)
    exact ((((Keeps.regs K04).mono (sub _ (by decide))).trans (kr₅.mono fun _ h => absurd h List.not_mem_nil)).trans
      ((Keeps.regs k₆).mono (sub _ (by decide)))).trans (kt.mono (sub _ (by decide)))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    obtain hxy' : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)], ofs base x < w.1 ∨ w.1 + w.2 ≤ ofs base x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hx.1, hx.2.1⟩
    rw [Ot x (by omega_using [hx]), hm₆, U₅ x hxy', hm₄]

/-! ## Hamburg's signed comb: the digits -/

/-- `x2 = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `x16 + d + j st`. -/
theorem hornerStride_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) :
    ∀ (k d : Nat) {s : State}, k < 64 →
      (∀ j < k, d + j * st < 4096 ∧
        InRegions (s.rd ++ s.wr) (s.gpr .x16 + BitVec.ofNat 64 (d + j * st)) 1 ∧
        s.mem (s.gpr .x16 + BitVec.ofNat 64 (d + j * st)) = BitVec.ofNat 8 (v (d + j * st))) →
      WP isa (.block (TCombCfg.hornerStride st d k)) s fun t =>
        t.gpr .x2 = BitVec.ofNat 64 (hornerS v st d k) ∧ Keeps [.x2, .x4] s t
  | 0, d, s, _, _ => by
    apply WP.of_runBlock
    simp only [TCombCfg.hornerStride, runBlock_cons, runStep_some, runBlock_nil, exec,
      show 16 * 0 < Size.x.bits from by decide, ite_true, RegUpd.gpr_write_self,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨by rfl, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr.1
  | k + 1, d, s, hk, hb => by
    rw [TCombCfg.hornerStride, WP.block_append_iff]
    refine WP.mono (hornerStride_ok hv st k (d + st) (by omega_arith) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith]
      exact hb (j + 1) (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
    have h16 : s₁.gpr .x16 = s.gpr .x16 := k₁.gpr _ (by decide)
    obtain ⟨hd, hr, hm⟩ := hb 0 (by omega_arith)
    rw [Nat.zero_mul, Nat.add_zero] at hd hr hm
    have hlt := hornerS_lt hv st (d + st) k
    have hk2 : 2 ^ k < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega_arith)
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, State.load, addr,
      Size.bits, Nat.mod_one, show d < 4096 * 1 by omega_arith, and_self, ite_true, h16,
      k₁.rd, k₁.wr, k₁.mem, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
      hr, read1_zext, hm, BitVec.setWidth_eq, ite_false, reduceCtorEq, e₁, Option.map_some,
      Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ⟨fun r hr' => ?_, k₁.mem, k₁.rd, k₁.wr, k₁.sp⟩⟩
    · apply BitVec.eq_of_toNat_eq
      have := hv d
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
      rw [Nat.mod_eq_of_lt (by omega_arith : v d % 2 ^ 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega_arith : v d < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega_arith : hornerS v st (d + st) k < 2 ^ 64)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [RegUpd.gpr_write, hr'.1, hr'.2, ite_false]
      exact k₁.gpr r (by simpa using hr')

private theorem hidx_fact : ∀ w < 9, 2 ≤ w → ∀ l < 2 ^ (w - 1), ∀ b < 2,
    (BitVec.ofNat 64 l ^^^ ((BitVec.ofNat 64 b - BitVec.ofNat 64 1) >>> (65 - w))) + BitVec.ofNat 64 1 =
      BitVec.ofNat 64 ((if b = 1 then l else 2 ^ (w - 1) - 1 - l) + 1) := by
  decide +kernel

/-- `x16 + d` is byte `d + e + w st c` of the frame, where `x16` points `e` bytes past comb `c`'s bits. -/
theorem x16_off {a : State} {base : Addr} {e x : Nat} (h : a.gpr .x16 = off base (e + x)) (d : Nat) :
    a.gpr .x16 + BitVec.ofNat 64 d = off base (d + e + x) := by
  rw [h, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg (base + ·) (congrArg _ (by omega_arith))

/-- The top tooth's bit is among the comb's. -/
theorem topTooth_lt {w st i : Nat} (hw : 1 ≤ w) (hi : i < st) : i + (w - 1) * st < w * st := by
  have := Nat.mul_le_mul_right st (show w - 1 + 1 ≤ w by omega_arith)
  rw [Nat.add_one_mul] at this; omega_arith

/-- `hdigit_ok` once `x16` points `e` bytes past comb `c`'s bits, for round `e + i`. -/
theorem hdigitAt_ok (K : TCombCfg) {a : State} {base : Addr} {size : Nat} (hs : Scr a base size)
    {B st e i r c N : Nat} (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hr : r = e + i) (hi : r < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (a16 : a.gpr .x16 = off base (e + K.w * st * c))
    (hbits : ∀ q < N, a.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitAt st i)) a fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c r + 1) ∧ Keeps [.x2, .x3, .x4] a t := by
  subst hr
  have hn := hs.nowrap
  rw [TCombCfg.hdigitAt, WP.block_append_iff]
  have hea := x16_off a16
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + e + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, e + i + j * st + 1 + st ≤ K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_arith : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_arith
  refine WP.mono (hornerStride_ok hv st (K.w - 1) (K.bits + i) (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · obtain hj' := hjb j hj
    refine ⟨by omega_arith, ?_, ?_⟩
    · rw [hea]
      exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by omega_arith) (by decide)⟩
    · rw [hea, show K.bits + i + j * st + e + K.w * st * c = K.bits + (e + i + j * st + K.w * st * c) by omega_arith,
        hbits _ (by omega_arith), show K.bits + i + j * st - K.bits + e + K.w * st * c =
          e + i + j * st + K.w * st * c by omega_arith, hBitN]
      cases B.testBit (e + i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + e + K.w * st * c)) st (K.bits + i) (K.w - 1) =
        hLow B K.w st c (e + i) := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      congr 1
      rw [mul3 c K.w st]
      omega_arith
    rw [hlow] at b2
    have htt := topTooth_lt (show 1 ≤ K.w by omega_arith) hi
    have htq : e + i + (K.w - 1) * st + K.w * st * c < N := by omega_arith
    have h16 : b.gpr .x16 = a.gpr .x16 := kb.gpr _ (by decide)
    have heb : b.gpr .x16 + BitVec.ofNat 64 (K.bits + i + (K.w - 1) * st) =
        off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c)) := by
      rw [h16, hea]; exact congrArg (off base) (by omega_arith)
    have hrb : InRegions (b.rd ++ b.wr) (off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.wr ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    have hmb : ((b.mem.read (off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c))) 1).setWidth 32).setWidth 64 =
        BitVec.ofNat 64 (if hTop B K.w st c (e + i) then 1 else 0) := by
      rw [read1_zext, kb.mem, hbits _ htq]
      have e' : e + i + (K.w - 1) * st + K.w * st * c = c * K.w * st + (e + i) + (K.w - 1) * st := by
        rw [mul3 c K.w st]
        omega_arith
      rw [e', hTop]; cases B.testBit (c * K.w * st + (e + i) + (K.w - 1) * st) <;> rfl
    have hl := hLow_lt B K.w st c (e + i)
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      State.load, addr, Size.bits, RegUpd.gpr_write, BitVec.setWidth_eq, Nat.mod_one,
      show K.bits + i + (K.w - 1) * st < 4096 * 1 by omega_arith, show (1 : Nat) < 4096 by decide,
      show 65 - K.w < 64 by omega_arith, and_self, heb, hrb, hmb, ite_true, ite_false, reduceCtorEq, b2,
      Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
    have hf := hidx_fact K.w hw hw1 (hLow B K.w st c (e + i)) hl (if hTop B K.w st c (e + i) then 1 else 0)
      (by split <;> decide)
    have hidx : (if (if hTop B K.w st c (e + i) = true then 1 else 0) = 1 then hLow B K.w st c (e + i)
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c (e + i)) = hIdx B K.w st c (e + i) := by
      unfold hIdx; split <;> simp_all
    rw [hidx] at hf
    simp only [hf]
    refine ⟨trivial, fun r hr' => ?_, kb.mem, kb.rd, kb.wr, kb.sp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_write, hr'.1, hr'.2.1, ite_false]
    exact kb.gpr r (by simp [hr'.1, hr'.2.2])

/-- The entry, from 1, of comb `c = x19` in round `i`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st i)) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.x2, .x3, .x4, .x16] s t := by
  rw [TCombCfg.hdigit, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hs hws hx) fun a ⟨a16, ka⟩ => ?_
  refine WP.mono (hdigitAt_ok K (hs.of_keeps ka (by decide)) (e := 0) hw1 hw (Nat.zero_add i).symm hi hc hN hb4
    (by rw [Nat.zero_add]; exact a16) fun q hq => by rw [ka.mem]; exact hbits q hq) fun t ⟨h, k⟩ => ⟨h, ?_⟩
  exact (ka.mono fun r hr => by simp at hr; simp [hr]).trans (k.mono fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; clear * - hr; grind)

/-- `hsignMask_ok` once `x16` points `e` bytes past comb `c`'s bits, for round `e + i`. -/
theorem hsignAt_ok (K : TCombCfg) {a : State} {base : Addr} {size : Nat} (hs : Scr a base size)
    {B st e i r c N : Nat} (hw1 : 1 ≤ K.w) (hr : r = e + i) (hi : r < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (a16 : a.gpr .x16 = off base (e + K.w * st * c))
    (hbits : ∀ q < N, a.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignAt st i)) a fun t =>
      t.gpr .x3 = bmask (!hTop B K.w st c r) ∧ Keeps [.x3] a t := by
  subst hr
  have hn := hs.nowrap
  have htt := topTooth_lt hw1 hi
  have htq : e + i + (K.w - 1) * st + K.w * st * c < N := by omega_arith
  have he : a.gpr .x16 + BitVec.ofNat 64 (K.bits + i + (K.w - 1) * st) =
      off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c)) := by
    rw [x16_off a16]; exact congrArg (off base) (by omega_arith)
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, hs.contains (by omega_arith) (by decide)⟩
  have hv : ((a.mem.read (off base (K.bits + (e + i + (K.w - 1) * st + K.w * st * c))) 1).setWidth 32).setWidth 64 =
      (((if hTop B K.w st c (e + i) then 1 else 0 : BitVec 8)).setWidth 32).setWidth 64 := by
    rw [read1_zext, hbits _ htq]
    have e' : e + i + (K.w - 1) * st + K.w * st * c = c * K.w * st + (e + i) + (K.w - 1) * st := by
      rw [mul3 c K.w st]
      omega_arith
    rw [e']
    rfl
  rw [TCombCfg.hsignAt]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    State.load, addr, Size.bits, RegUpd.gpr_write, BitVec.setWidth_eq, Nat.mod_one,
    show K.bits + i + (K.w - 1) * st < 4096 * 1 by omega_arith, show (1 : Nat) < 4096 by decide,
    and_self, he, hr, hv, ite_true, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨sign_byte _, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- `x3` all ones if the top tooth of comb `c = x19` in round `i` is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask st i)) s fun t =>
      t.gpr .x3 = bmask (!hTop B K.w st c i) ∧ Keeps [.x3, .x16] s t := by
  rw [TCombCfg.hsignMask, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hs hws hx) fun a ⟨a16, ka⟩ => ?_
  refine WP.mono (hsignAt_ok K (hs.of_keeps ka (by decide)) (e := 0) hw1 (Nat.zero_add i).symm hi hc hN hb4
    (by rw [Nat.zero_add]; exact a16) fun q hq => by rw [ka.mem]; exact hbits q hq) fun t ⟨h, k⟩ => ⟨h, ?_⟩
  exact (ka.mono fun r hr => by simp at hr; simp [hr]).trans (k.mono fun r hr => by simp at hr; simp [hr])

/-! ## Hamburg's signed comb: the entry -/

/-- What the signed comb needs of its tables `tbl` (affine points, whose
Montgomery forms `tcombWords` are in memory) and constants: `nc` tables of
`H` entries, those of Hamburg's comb of `w` teeth `st` apart from the point
`P` (`HambOk`), and `R mod p` one. -/
structure HVals (K : TCombCfg) (C : Curve) (P : Point C) (nc st : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  hamb : HambOk C P nc K.w st tbl
  unit : UnitMod C.p (2 ^ (64 * K.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.M.n)) K.one = 1

/-- What the signed comb needs of its configuration: its layout, the curve's
law, `J = st nc` combs of teeth `st` apart, and an entry of `2 n ≤ 16`
words. -/
structure HOk (K : TCombCfg) (C : Curve) (size nc st : Nat) : Prop where
  lay : TCombLay K size
  A : CombA K.toComb
  law : Law C
  pn : C.p < 2 ^ (64 * K.M.n)
  J : K.J = st * nc
  ws : K.w * st < 65536
  n8 : K.M.n ≤ 8
  xy : K.E.y = K.E.x + 8 * K.M.n

/-- After the selection and negation: `E` represents `Q`, and only `E`, `-y`
and the temporary area changed. -/
structure HEntryPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (Q : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  x19 : s'.gpr .x19 = s.gpr .x19
  keep : KeepRegs (tcombClob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z) Q

/-- The bits of comb `c` within the table of bits, and its offsets within an instruction's. -/
theorem HOk.bits {K : TCombCfg} {C : Curve} {size nc st c : Nat} (hO : HOk K C size nc st) (hc : c < nc) :
    K.w * st * c + K.w * st ≤ K.w * K.J ∧ K.bits + K.w * st ≤ 4096 ∧ K.bits + K.w * K.J ≤ size := by
  have hJ := hO.J
  have hbits' := hO.lay.bits
  have hbitsw := hO.lay.bitsw
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hO.lay.kbytes; omega_using []
  refine ⟨?_, ?_, by omega_using [hzw, hbits']⟩
  · have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  · have : K.w * st ≤ K.w * K.J := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right st (by omega_using [hc]))
    omega_using [hbitsw, this]

/-- Whether the entry's selection and negation leave `r` alone: no register of the selection, nor
one that the subtraction for `-y` writes. -/
def Quiet (K : TCombCfg) (r : Reg) : Prop :=
  r ∉ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++ entryRegs K.M.n ∧
    ∀ i ∈ VG.Impl.Mont.AArch64.sub K.M K.neg K.zero K.E.y, clobbers i r = false

/-- The entry of comb `c` (`x19 = c`) in round `i`, selected and negated for
a clear top tooth: `E` represents `[hDig B w st c i]P`; for any code `dg` of the digit and `sg` of
the mask of its sign, which may read what the entry's code keeps. -/
theorem hentryBy_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st) {sel : Prog isa} (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) {dg sg : List Instr}
    (hdg : WP isa (.block dg) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.x2, .x3, .x4, .x16] s t)
    (hsg : ∀ {s'}, Scr s' base size → s'.gpr .x19 = BitVec.ofNat 64 c →
      (∀ r, r ∉ tcombClob K.M.n ∨ Quiet K r → s'.gpr r = s.gpr r) →
      (∀ q < K.w * K.J, s'.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) →
      WP isa (.block sg) s' fun t => t.gpr .x3 = bmask (!hTop B K.w st c i) ∧ Keeps [.x3, .x16] s' t)
    (hc : c < nc) (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hout : ∀ i < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (.block dg) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.negYBy sg)) s₂ fun s' => HEntryPost K C base size (zmul (hDig B K.w st c i) P) s s' ∧
        tmv C K.M.n base s' K.E.z = 1 ∧ ∀ r, Quiet K r → s'.gpr r = s.gpr r := by
  have hn := hs.nowrap
  have hL := hO.lay
  have hA := hO.A
  have hJ := hO.J
  have hw := hL.w
  have hn4 := hL.n8
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  have hbitsw := hL.bitsw
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain ⟨hE, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE hap
  refine WP.mono_syms hdg fun s₁ ⟨m₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain hx₁ : s₁.gpr .x19 = BitVec.ofNat 64 c := by rw [k₁.gpr _ (by decide), hx]
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.hamb.len hV.hamb.lenH
  obtain hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) (16 * K.M.n * K.H) := by
    obtain ⟨r, hr, hcn⟩ := hTM.rd
    refine ⟨r, by rw [k₁.rd, k₁.wr]; exact hr, Region.contains_off hcn ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc from hc)
    rw [Nat.succ_mul] at h2
    obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
      rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [← hHd, Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  obtain hHe : K.H % 2 = 0 := by
    unfold TCombCfg.H; rw [show K.w - 1 = (K.w - 2) + 1 by omega_using [hw], Nat.pow_succ]; omega_using []
  obtain hout' : ∀ e < K.H, ∀ i' < 2 * K.M.n, ∀ b < 8, size ≤ ofs base
      (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 8 * i') + BitVec.ofNat 64 b) :=
    fun e he i' hi' b hb => by
      rw [TCombCfg.tblBytes, tbl_addr]
      refine hout _ ?_ b hb
      rw [hlen, ← hHd]
      obtain h1 : c * (K.H * (2 * K.M.n)) + e * (2 * K.M.n) + i' < c * (K.H * (2 * K.M.n)) + K.H * (2 * K.M.n) := by
        have := Nat.mul_le_mul_right (2 * K.M.n) (show e + 1 ≤ K.H from he)
        rw [Nat.succ_mul] at this; omega_using [hi', this]
      obtain h2 := Nat.mul_le_mul_right (K.H * (2 * K.M.n)) (show c + 1 ≤ nc from hc)
      rw [Nat.succ_mul] at h2
      omega_using [h1, h2]
  refine WP.mono (hsel hs₁ hx₁ m₁ hmag hHe (Nat.two_pow_pos _) hL.tbl.1 hL.tbl.2 hHle
    (by rw [sy₁]; exact hT) hE hL.e16 hap (Nat.lt_trans hV.one_lt hO.pn) hreg hout') fun s₂ h₂ => ?_
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ := h₂
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at ex₂ ey₂ ez₂
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  -- The selected coordinates.
  obtain ⟨hentx, henty⟩ := tbl_entry hTM hV.hamb.len hV.hamb.lenH hc (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn) (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn)
  rw [← hHd, ← TCombCfg.tblBytes, ← k₁.mem] at hentx henty
  rw [hentx] at ex₂
  rw [henty] at ey₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (sel_regs hn4 (Or.inl rfl))
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U₂' : Unch base (combW K.toComb) s.mem s₂.mem := by
    rw [← k₁.mem]
    exact U₂.mono fun w hw => hEW w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h <;> simp [h])
  obtain hmoW := combW_mo hL.comb hM
  obtain hM₂ : ModOkA K.M size C.p s₂.mem base := hM.unch U₂' hmoW hn
  obtain hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
  dsimp only [TCombCfg.toComb] at hzW
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    rw [U₂'.wordsVal hzW (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hz]
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂]; exact Nat.mod_lt _ hp0
  rw [TCombCfg.negYBy, List.append_assoc, WP.block_append_iff]
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  obtain ⟨tr₃, s₃, x₃, k₃, e₃⟩ := sub_ok hs₂ hM₂ hA.mod (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl
    (hE K.E.y (by simp)).1 (hA.sl _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem)) (hE K.E.y (by simp)).2
    (by rw [hz₂]; exact hp0) hEy₂
  obtain q₃ : ∀ r, Quiet K r → s₃.gpr r = s₂.gpr r := fun r hr =>
    Exec.gpr (c := .block (VG.Impl.Mont.AArch64.sub K.M K.neg K.zero K.E.y)) hr.2 x₃ (.inl rfl)
  refine ⟨tr₃, s₃, x₃, ?_⟩
  show WP isa _ _ _
  obtain hs₃ : Scr s₃ base size := ⟨(k₃.gpr _ (x0_not_clob _)).trans hs₂.x0, k₃.wr ▸ hs₂.wr,
    hs₂.nowrap, hs₂.enc⟩
  have U₃ := k₃.unch
  obtain U₂₃ : Unch base (combW K.toComb) s.mem s₃.mem := (U₂'.trans U₃).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact hEW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; clear * - hw; grind)
  obtain hx₃ : s₃.gpr .x19 = BitVec.ofNat 64 c := by
    rw [k₃.gpr _ (x19_not_clob _), k₂.gpr _ (sel_regs hn4 (Or.inr rfl)), hx₁]
  obtain hbits₃ : ∀ q < K.w * K.J, s₃.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by
      rw [U₂₃.byte (fun w hw => by have := hL.bits_w w hw; omega_using [hzw, ht, this]) (by omega_using [hbitsw, ht])]
      exact hbits t ht
  obtain cl : ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++ entryRegs K.M.n,
      r ∈ tcombClob K.M.n := tcombClob_sub _ hn4
  obtain c1 : ∀ r ∈ clob K.M.n, r ∈ tcombClob K.M.n := fun r hr =>
    combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
  rw [WP.block_append_iff]
  obtain qs₃ : ∀ r, Quiet K r → s₃.gpr r = s.gpr r := fun r hr => by
    rw [q₃ r hr, k₂.gpr r fun h => hr.1 (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind),
      k₁.gpr r fun h => hr.1 (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind)]
  refine WP.mono (hsg hs₃ hx₃ (fun r hr => hr.elim (fun hr => by
    rw [k₃.gpr r fun h => hr (c1 r h), k₂.gpr r fun h => hr (cl r (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind)),
      k₁.gpr r fun h => hr (cl r (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind))]) (qs₃ r))
    hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain yneg := hL.comb.apart₂ (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.2.1.2.1
  have xy := hap.1
  have xz := hap.2.1
  have yz := hap.2.2
  obtain xneg := hL.comb.apart₂ (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.1.2.2.1
  obtain zneg := hL.comb.apart₂ (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.2.2.1.1
  obtain hEx := hE K.E.x (by simp)
  obtain hEy := hE K.E.y (by simp)
  obtain hEz := hE K.E.z (by simp)
  obtain tx := htmp K.E.x (by tcomb_mem)
  obtain ty := htmp K.E.y (by tcomb_mem)
  obtain tz := htmp K.E.z (by tcomb_mem)
  dsimp only [TCombCfg.toComb] at yneg xneg zneg
  refine WP.mono (sel_ok (!hTop B K.w st c i) K.M.n hs₄ (by rw [x₄]; rfl) (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy.1 hEy.1 hneg hEy.2 hEy.2 (hA.sl _ (by tcomb_mem))
    (Or.inl (Nat.le_refl _)) (by omega_using [yneg])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.mem
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [xy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [xneg, tx]) (by omega_using [hn, hEx])]
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (by omega_using [yz]) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [zneg, tz]) (by omega_using [hn, hEz])]
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [yneg, ty]) (by omega_using [hn, hEy])
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  obtain hk : KeepRegs (tcombClob K.M.n) s s₅ := by
    refine (((((Keeps.regs k₁).mono fun r hr => cl r ?_).trans (k₂.mono fun r hr => cl r ?_)).trans
      ((⟨k₃.gpr, k₃.rd, k₃.wr, k₃.sp⟩ : KeepRegs (clob K.M.n) s₂ s₃).mono c1)).trans
      ((Keeps.regs k₄).mono fun r hr => cl r ?_)).trans (k₅.mono fun r hr => cl r ?_) <;>
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; clear * - hr; grind
  -- The point the selected entry represents.
  obtain hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hV.unit, toM_mont hV.unit, hV.one]
    exact rep_affine' hO.law _ _
  refine ⟨⟨hs₄.of_keepRegs k₅ (by decide), ?_, hk, ?_, ?_, ?_⟩, ?_, fun r hr => by
    rw [k₅.gpr r fun h => hr.1 (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind),
      k₄.gpr r fun h => hr.1 (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; clear * - h; grind), qs₃ r hr]⟩
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (x19_not_clob _),
      k₂.gpr _ (sel_regs hn4 (Or.inr rfl)), k₁.gpr _ (by decide)]
  · rw [← k₁.mem]
    refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    clear * - hw
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hV.one_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hDig_pt hV.hamb (by omega_using [hw]) hc]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        clear * -
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [vz, ez₂]; exact hV.one

/-- `hentryBy_ok` for the digit and sign of round `i` in the code (`hdigit`, `hsignMask`). -/
theorem hentry_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st) {sel : Prog isa} (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hi : i < st) (hc : c < nc) (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hout : ∀ i < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ fun s' => HEntryPost K C base size (zmul (hDig B K.w st c i) P) s s' ∧
        tmv C K.M.n base s' K.E.z = 1 := by
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  have hw := hO.lay.w
  refine WP.mono (hentryBy_ok hO hsel hV hs hM
    (hdigit_ok K hs (by omega_using [hw]) hw.2 hO.ws hi hwi hNb hst4 hx hbits)
    (fun hs' hx' _ hb' => hsignMask_ok K hs' (by omega_using [hw]) hO.ws hi hwi hNb hst4 hx' hb')
    hc hx hbits hz hT hTM hout) fun _ h => WP.mono h fun _ h => WP.mono h fun _ h => ⟨h.1, h.2.1⟩

/-! ## Hamburg's signed comb: the loop -/

/-- `a ≠ b` (or a conjunction of such, or `a ∉ [b, …]`) from `h`, the conjunction of `¬ x = y`
that a `Nodup` of the slots simplifies to, in either orientation. -/
macro "hnd_ne " h:ident : tactic => `(tactic| plain_simp_names (
                   try simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]
                   repeat' apply And.intro
                   all_goals first
                     | nd_find $h:ident
                     | simp only [ne_eq, $h:ident, not_false_eq_true]
                     | exact Ne.symm (by simp only [ne_eq, $h:ident, not_false_eq_true])))

end VG.Proof.Weierstrass.AArch64
