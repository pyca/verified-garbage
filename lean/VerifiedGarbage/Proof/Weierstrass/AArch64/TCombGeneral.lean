module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Comb
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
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

/-! ### `Weierstrass.AArch64.TCombGeneralSum`, which only this module used -/

section

/-! # General-curve addition followed by accumulator copy for the table comb -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass

structure GeneralSumPost (K : CombCfg) (C : Curve) (b : Fin C.p) (base : Addr) (size : Nat) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (.x30 :: clob K.M.n) s s'
  unch : Unch base (combW K) s.mem s'.mem
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p
  val : (tmv C K.M.n base s' K.A.x, tmv C K.M.n base s' K.A.y, tmv C K.M.n base s' K.A.z) =
    VG.Proof.Weierstrass.rcbAdd (tmv C K.M.n base s K.S.a) b
      (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
      (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z)

/-- `sum` is a complete addition of `E` to `A`, reading `3b` in the negation
scratch. -/
def GeneralSumOk (K : CombCfg) (C : Curve) (size : Nat) (sum : Prog isa) : Prop :=
  ∀ {base : Addr} {s : State}, Scr s base size → ModOkA K.M size C.p s.mem base →
    (∀ x ∈ rcbR { K.S with b3 := K.neg } K.A K.E, wordsVal s.mem base x K.M.n < C.p) →
    WP isa sum s (GeneralSumPost K C (tmv C K.M.n base s K.neg) base size s)

/-- Refresh `3b` in the negation scratch, then add with the general formula. -/
theorem generalSum_ok {K : CombCfg} {C : Curve} {base : Addr} {size b : Nat} {sum : Prog isa}
    (hL : CombLay K size) (hA : CombA K)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hb : b < C.p) (hsum : GeneralSumOk K C size sum)
    {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ rcbR K.S K.A K.E, wordsVal s.mem base x K.M.n < C.p) :
    WP isa (.seq (.block (setConst K.M.n K.neg b)) sum) s
      (GeneralSumPost K C (toM C.p (2 ^ (64 * K.M.n)) b) base size s) := by
  have hn := hs.nowrap
  obtain hnS : K.neg ∈ combSlots K := by comb_mem
  obtain hnW : K.neg ∈ combWs K := by comb_mem
  obtain hne : ∀ x ∈ rcbR K.S K.A K.E, x ≠ K.neg := by
    have hnd := hL.nodup
    have hro := hL.ro
    simp only [combWs, combRo, rcbW, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hro ⊢
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false]
    grind
  obtain ha : ∀ x ∈ rcbR K.S K.A K.E,
      x + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ x := by
    intro x hx
    apply hL.lay.apart x K.neg _ hnS (hne x hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> comb_mem
  refine WP.seq (WP.mono (setConst_ok hs (n := K.M.n) (o := K.neg) (x := b)
    (hL.lay.le _ hnS) (hA.sl _ hnS) (Nat.lt_trans hb hpn)) fun s₁ ⟨e₁,k₁,O₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain hm₁ : ModOkA K.M size C.p s₁.mem base :=
    hM.unch O₁.unch (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact (hL.lay.mo K.neg hnS).symm) hn
  obtain read₁ : ∀ x ∈ rcbR K.S K.A K.E,
      wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    exact O₁.wordsVal (ha x hx) (by
      obtain hxs : x ∈ combSlots K := by
        simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> comb_mem
      have := hL.lay.le x hxs; omega_using [hn, this])
  obtain hl₁ : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.A K.E,
      wordsVal s₁.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [read₁ _ (by simp [rcbR])]; exact hlt _ (by simp [rcbR])
    · rw [e₁]; exact hb
    all_goals (rw [read₁ _ (by simp [rcbR])]; exact hlt _ (by simp [rcbR]))
  refine WP.mono (hsum hs₁ hm₁ hl₁) fun s₂ h₂ => ?_
  refine ⟨h₂.scr, ?_, ?_, h₂.lt, ?_⟩
  · exact (k₁.mono fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; simp [clob]).trans h₂.keep
  · exact (O₁.unch.trans h₂.unch).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain rfl := List.mem_singleton.mp hw
        exact List.mem_append_left _ (List.mem_map_of_mem hnW)
      · exact hw
  · have v := h₂.val
    simp only [tmv] at v ⊢
    rw [e₁] at v
    rw [read₁ K.S.a (by simp [rcbR]), read₁ K.A.x (by simp [rcbR]),
      read₁ K.A.y (by simp [rcbR]), read₁ K.A.z (by simp [rcbR]),
      read₁ K.E.x (by simp [rcbR]), read₁ K.E.y (by simp [rcbR]),
      read₁ K.E.z (by simp [rcbR])] at v
    exact v

end VG.Proof.Weierstrass.AArch64

end

end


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

/-- The entry, from 1, of comb `c = x19` in round `i`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st i)) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.x2, .x3, .x4, .x16] s t := by
  have hn := hs.nowrap
  rw [TCombCfg.hdigit, List.append_assoc, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hs hws hx) fun a ⟨a16, ka⟩ => ?_
  rw [WP.block_append_iff]
  have hea : ∀ d, a.gpr .x16 + BitVec.ofNat 64 d = off base (d + K.w * st * c) := fun d => by
    rw [a16, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (base + ·) (congrArg _ (by omega_arith))
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st + 1 + st ≤ K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_arith : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_arith
  refine WP.mono (hornerStride_ok hv st (K.w - 1) (K.bits + i) (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · obtain hj' := hjb j hj
    refine ⟨by omega_arith, ?_, ?_⟩
    · rw [hea]
      exact ⟨_, List.mem_append_right _ (ka.wr ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    · rw [hea, ka.mem, show K.bits + i + j * st + K.w * st * c = K.bits + (i + j * st + K.w * st * c) by omega_arith,
        hbits _ (by omega_arith), show K.bits + i + j * st - K.bits + K.w * st * c = i + j * st + K.w * st * c by
          omega_arith, hBitN]
      cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + K.w * st * c)) st (K.bits + i) (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      congr 1
      rw [mul3 c K.w st]
      omega_arith
    rw [hlow] at b2
    have htq : i + (K.w - 1) * st + K.w * st * c < N := by
      have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
      rw [Nat.add_one_mul] at this; omega_arith
    have hto : K.bits + i + (K.w - 1) * st < 4096 := by
      have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
      rw [Nat.add_one_mul] at this; omega_arith
    have h16 : b.gpr .x16 = a.gpr .x16 := kb.gpr _ (by decide)
    have heb : b.gpr .x16 + BitVec.ofNat 64 (K.bits + i + (K.w - 1) * st) =
        off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
      rw [h16, hea]; exact congrArg (off base) (by omega_arith)
    have hrb : InRegions (b.rd ++ b.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.wr ▸ ka.wr ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    have hmb : ((b.mem.read (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1).setWidth 32).setWidth 64 =
        BitVec.ofNat 64 (if hTop B K.w st c i then 1 else 0) := by
      rw [read1_zext, kb.mem, ka.mem, hbits _ htq]
      have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
        rw [mul3 c K.w st]
        omega_arith
      rw [e, hTop]; cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    have hl := hLow_lt B K.w st c i
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      State.load, addr, Size.bits, RegUpd.gpr_write, BitVec.setWidth_eq, Nat.mod_one,
      show K.bits + i + (K.w - 1) * st < 4096 * 1 by omega_arith, show (1 : Nat) < 4096 by decide,
      show 65 - K.w < 64 by omega_arith, and_self, heb, hrb, hmb, ite_true, ite_false, reduceCtorEq, b2,
      Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
    have hf := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
      (by split <;> decide)
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hidx] at hf
    simp only [hf]
    refine ⟨trivial, fun r hr' => ?_, kb.mem.trans ka.mem, kb.rd.trans ka.rd, kb.wr.trans ka.wr, kb.sp.trans ka.sp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_write, hr'.1, hr'.2.1, ite_false]
    rw [kb.gpr r (by simp [hr'.1, hr'.2.2.1]), ka.gpr r (by simp [hr'.2.2.2])]

/-- `x3` all ones if the top tooth of comb `c = x19` in round `i` is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask st i)) s fun t =>
      t.gpr .x3 = bmask (!hTop B K.w st c i) ∧ Keeps [.x3, .x16] s t := by
  have hn := hs.nowrap
  rw [TCombCfg.hsignMask, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hs hws hx) fun a ⟨a16, ka⟩ => ?_
  have htq : i + (K.w - 1) * st + K.w * st * c < N := by
    have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
    rw [Nat.add_one_mul] at this; omega_arith
  have hto : K.bits + i + (K.w - 1) * st < 4096 := by
    have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
    rw [Nat.add_one_mul] at this; omega_arith
  have he : a.gpr .x16 + BitVec.ofNat 64 (K.bits + i + (K.w - 1) * st) =
      off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
    rw [a16, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (base + ·) (congrArg _ (by omega_arith))
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ (ka.wr ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
  have hv : ((a.mem.read (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1).setWidth 32).setWidth 64 =
      (((if hTop B K.w st c i then 1 else 0 : BitVec 8)).setWidth 32).setWidth 64 := by
    rw [read1_zext, ka.mem, hbits _ htq]
    have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
      rw [mul3 c K.w st]
      omega_arith
    rw [e]
    rfl
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    State.load, addr, Size.bits, RegUpd.gpr_write, BitVec.setWidth_eq, Nat.mod_one,
    show K.bits + i + (K.w - 1) * st < 4096 * 1 by omega_arith, show (1 : Nat) < 4096 by decide,
    and_self, he, hr, hv, ite_true, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨sign_byte _, ⟨fun r hr => ?_, ka.mem, ka.rd, ka.wr, ka.sp⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, ite_false]
  exact ka.gpr r (by simpa using hr.2)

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

/-- After an addition: `A` represents `R`, and only what the comb writes
(`combW`) changed. -/
structure HAddPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (R : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (.x30 :: clob K.M.n) s s'
  unch : Unch base (combW K.toComb) s.mem s'.mem
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z) R

/-- `add` adds `E` to `A` at the state `s`, for an `E` whose `Z` is one if
`aff` (a mixed addition may then be `add`). -/
def HAddAt (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (aff : Bool) (add : Prog isa)
    (s : State) : Prop :=
  ∀ {P Q : Point C}, Scr s base size → ModOkA K.M size C.p s.mem base →
    (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p) →
    onCurve C P = true → onCurve C Q = true →
    Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) P →
    Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q →
    (aff = true → tmv C K.M.n base s K.E.z = 1) →
    WP isa add s (HAddPost K C base size (Spec.Weierstrass.add P Q) s)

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

/-- The entry of comb `c` (`x19 = c`) in round `i`, selected and negated for
a clear top tooth: `E` represents `[hDig B w st c i]P`. -/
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
  have hn := hs.nowrap
  have hL := hO.lay
  have hA := hO.A
  have hJ := hO.J
  have hws := hO.ws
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
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hst4 : K.bits + K.w * st ≤ 4096 := by
    have : K.w * st ≤ K.w * K.J := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right st (by omega_using [hc]))
    omega_using [hbitsw, this]
  obtain hNb : K.bits + K.w * K.J ≤ size := by omega_using [hzw, hbits']
  refine WP.mono_syms (hdigit_ok K hs (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hw.2 hws hi hwi
    hNb hst4 hx hbits) fun s₁ ⟨m₁, k₁⟩ sy₁ => ?_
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
  rw [TCombCfg.hnegY, List.append_assoc, WP.block_append_iff]
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  refine WP.mono (sub_ok hs₂ hM₂ hA.mod (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl
    (hE K.E.y (by simp)).1 (hA.sl _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem)) (hE K.E.y (by simp)).2
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_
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
  rw [WP.block_append_iff]
  refine WP.mono (hsignMask_ok K hs₃ (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hws hi hwi hNb hst4
    hx₃ hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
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
    obtain cl : ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++ entryRegs K.M.n,
        r ∈ tcombClob K.M.n := tcombClob_sub _ hn4
    obtain c1 : ∀ r ∈ clob K.M.n, r ∈ tcombClob K.M.n := fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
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
  refine ⟨⟨hs₄.of_keepRegs k₅ (by decide), ?_, hk, ?_, ?_, ?_⟩, ?_⟩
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

/-! ## Hamburg's signed comb: the loop -/

/-- The signed comb's invariant: `A` represents `[z]P`, `x19 = j`, and the
table of bits (all `w J` bytes) and the tables are where the digits and the
selection read them. -/
structure HInv (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ s : State) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  keep : KeepRegs (tcombClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul z P)
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  tsym : s.syms K.tsym = T

/-- `A = A + E` by `add`, from the invariant at `s` (but `E`, `-y` and the
temporary area) and `E` representing `Q` at `s₃` (its `Z` one if `aff`): the
invariant with `A = [z]P + Q`. -/
theorem hsum_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st) (hV : HVals K C P nc st tbl)
    {s₀ : State} (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {aff : Bool} {add : Prog isa}
    (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size aff add t)
    {j : Nat} {z z' : Int} {s s₃ : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j)
    (E₃ : HEntryPost K C base size (zmul z' P) s s₃) (hz : aff = true → tmv C K.M.n base s₃ K.E.z = 1)
    (hsy : s₃.syms = s.syms) :
    WP isa add s₃ fun s' => s'.syms = s₃.syms →
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (z + z') j := by
  have hL := hO.lay
  have hC := hO.law
  have hn := hI.scr.nowrap
  obtain hmoW := combW_mo hL.comb hI.mod
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := E₃.unch.mono fun w hw => hEW w hw
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hM₃ : ModOkA K.M size C.p s₃.mem base := hI.mod.unch U₁₃ hmoW hn
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain hxs : x ∈ combWs K.toComb := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tcomb_mem
      rw [E₃.unch.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact hL.comb.apart₂ hxs (by tcomb_mem) (by rcases hx with rfl | rfl | rfl <;> [exact hnd.1.2.2.1; exact hnd.2.1.2.1; exact hnd.2.2.1.1])
        · exact hL.comb.apart₂ hxs (by tcomb_mem) (by rcases hx with rfl | rfl | rfl <;> [exact hnd.1.2.2.2.1; exact hnd.2.1.2.2.1; exact hnd.2.2.1.2.1])
        · exact hL.comb.apart₂ hxs (by tcomb_mem) (by rcases hx with rfl | rfl | rfl <;> [exact hnd.1.2.2.2.2.1; exact hnd.2.1.2.2.2.1; exact hnd.2.2.1.2.2.1])
        · exact hL.comb.apart₂ hxs (by tcomb_mem) (by rcases hx with rfl | rfl | rfl <;> [exact hnd.1.2.2.2.2.2.1; exact hnd.2.1.2.2.2.2.1; exact hnd.2.2.1.2.2.2.1])
        · exact hL.comb.lay.tmp x (combWs_slots _ x hxs))
        (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this])]
  obtain hlt₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain hRA : Rep C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (zmul z P) := by
    obtain ex : tmv C K.M.n base s₃ K.A.x = tmv C K.M.n base s K.A.x := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    obtain ey : tmv C K.M.n base s₃ K.A.y = tmv C K.M.n base s K.A.y := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    obtain ez : tmv C K.M.n base s₃ K.A.z = tmv C K.M.n base s K.A.z := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    rw [ex, ey, ez]; exact hI.rep
  obtain hP := hV.hamb.onP
  refine WP.mono (hadd s₃ U₃ E₃.scr hM₃ hlt₃ (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') hRA E₃.rep hz)
    fun s₄ S₄ => ?_
  obtain hR := S₄.rep
  rw [hC.add_zmul hP] at hR
  obtain hx₄ : s₄.gpr .x19 = BitVec.ofNat 64 j := by
    rw [S₄.keep.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _)), E₃.x19, hI.x19]
  obtain U₄ : Unch base (combW K.toComb) s.mem s₄.mem := (U₁₃.trans S₄.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw <;> exact hw
  intro sy₄
  refine ⟨S₄.scr, hx₄, (hI.keep.trans E₃.keep).trans
      (S₄.keep.mono fun r hr => (List.mem_cons.mp hr).elim (fun h => by subst h; simp [tcombClob]) fun hr =>
        combClob_tcombClob _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))),
    (U₃.trans S₄.unch).mono fun w hw => ?_,
    hM₃.unch S₄.unch (combW_mo hL.comb hM₃) hn, S₄.lt, hR, fun t ht => ?_, ?_,
    by rw [sy₄, hsy]; exact hI.tsym⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  · have hb := hL.bits
    obtain hz : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
    rw [U₄.byte (combW_bits hL ht) (by omega_using [hb, hz, ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [S₄.keep.rd, S₄.keep.wr, E₃.keep.rd, E₃.keep.wr])
      U₄ (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out

/-- Comb `j - 1` of round `i`: its digit added to `A`. -/
theorem stepH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add sel : Prog isa} (hO : HOk K C size nc st) (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl)
    {s₀ : State} (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    (hi : i < st) {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.stepH sel st i add) s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have hn := hI.scr.nowrap
  have hL := hO.lay
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  refine WP.of_syms ?_
  unfold TCombCfg.stepH
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (decCounter_ok s hj (by omega_using [hjn, hnc64]) hI.x19) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  obtain hM₁ : ModOkA K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ t < K.w * K.J, s₁.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hzW := tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb])
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal hzW (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁]; exact hI.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.rd, k₁.wr]) fun _ _ _ _ => by rw [hm₁]
  obtain I₁ : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₁ z (j - 1) :=
    ⟨hs₁, b₁, hI.keep.trans ((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact combClob_tcombClob _ (by simp [combClob])),
      by rw [hm₁]; exact hI.unch, hM₁, fun x hx => by rw [hm₁]; exact hI.lt x hx,
      by have e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
           show toM _ _ _ = toM _ _ _; rw [hm₁]
         rw [e, e, e]; exact hI.rep,
      hbits₁, hTM, hT⟩
  refine WP.mono_syms (hentry_ok hO hsel hV hs₁ hM₁ hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz hT hTM hF.out)
    fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ h₃ sy₃ => WP.seq (WP.mono_syms h₃ fun s₄ ⟨E₄, z₄⟩ sy₄ => ?_))
  refine WP.mono (hsum_ok hO hV hF hadd I₁ E₄ (fun _ => z₄) (by rw [sy₄, sy₃, sy₂])) fun s' h' hsy => ?_
  obtain I' := h' (by rw [hsy, sy₄, sy₃, sy₂, sy₁])
  exact ⟨I', I'.x19⟩

/-- `a ≠ b` (or a conjunction of such, or `a ∉ [b, …]`) from `h`, the conjunction of `¬ x = y`
that a `Nodup` of the slots simplifies to, in either orientation. -/
macro "hnd_ne " h:ident : tactic => `(tactic| plain_simp_names (
                   try simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]
                   repeat' apply And.intro
                   all_goals first
                     | nd_find $h:ident
                     | simp only [ne_eq, $h:ident, not_false_eq_true]
                     | exact Ne.symm (by simp only [ne_eq, $h:ident, not_false_eq_true])))

/-- `x19 = v` keeps the invariant. -/
theorem HInv.setX19 {K : TCombCfg} {C : Curve} {base : Addr} {size B : Nat} {T : Addr}
    {ws : List (BitVec 64)} {P : Point C} {s₀ s : State} {z : Int} {j v : Nat} (hv : v < 2 ^ 16)
    (hI : HInv K C base size B T ws P s₀ s z j) :
    WP isa (.block [.movz .x .x19 (BitVec.ofNat 16 v) 0]) s fun t => HInv K C base size B T ws P s₀ t z v := by
  refine WP.mono_syms (setCounter_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.mem
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  refine ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.rd, k.wr]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.tsym⟩

/-- `A = 2 A`. -/
theorem dblH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {dbl : Prog isa} (hO : HOk K C size nc st) (hV : HVals K C P nc st tbl)
    {s₀ : State} (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hdbl : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size false dbl t)
    {j : Nat} {z : Int} {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s z j) :
    WP isa (K.dblH dbl) s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (2 * z) j := by
  have hn := hI.scr.nowrap
  have hL := hO.lay
  have hA := hO.A
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.of_syms ?_
  unfold TCombCfg.dblH
  refine WP.seq (WP.mono_syms (copyPt_ok hI.scr (n := K.M.n) (o := K.E) (a := K.A) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hA.sl _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> hnd_ne hnd)
    ⟨by hnd_ne hnd, by hnd_ne hnd, by hnd_ne hnd⟩) fun s₁ ⟨ex₁, ey₁, ez₁, k₁, O₁⟩ sy₁ => ?_)
  obtain E₁ : HEntryPost K C base size (zmul z P) s s₁ := by
    refine ⟨hI.scr.of_keepRegs k₁ (by decide), k₁.gpr _ (by decide), k₁.mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact tcombClob_sub _ hL.n8 _ (by simp), O₁.mono fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h <;> simp [h], fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex₁]; exact hI.lt _ (by simp)
      · rw [ey₁]; exact hI.lt _ (by simp)
      · rw [ez₁]; exact hI.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₁.mem base x K.M.n = wordsVal s.mem base y K.M.n →
          tmv C K.M.n base s₁ x = tmv C K.M.n base s y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e ex₁, e ey₁, e ez₁]; exact hI.rep
  refine WP.mono (hsum_ok hO hV hF hdbl hI E₁ (fun h => nomatch h) sy₁) fun s' h' hsy => ?_
  obtain I' := h' (by rw [hsy, sy₁])
  rw [← Int.two_mul] at I'
  exact I'

/-- A round's combs from `n` down: their digits added to `A`. -/
theorem roundLoop_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add sel : Prog isa} (hO : HOk K C size nc st) (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl)
    {s₀ : State} (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    (hi : i < st) {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc) {s : State}
    (hI : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepH sel st i add) (.nonzero .x .x19)) s fun s' =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s'
        (z₀ + hRound B K.w st nc i) 0 := by
  obtain hnc : nc ≤ 4096 := by
    have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  exact countLoop_ok (Inv := fun j s => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s
      (z₀ + hPartT B K.w st nc i j) j) (n := n) (by omega_arith)
    (fun j s h1 h2 I => WP.mono (stepH_ok hO hsel hV hF hadd hi h1 (Nat.le_trans h2 hnn) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHi i]P`,
`A = [hHi 0]P`. -/
theorem roundsH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add dbl sel : Prog isa} (hO : HOk K C size nc st) (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl)
    {s₀ : State} (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadd : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size true add t)
    (hdbl : ∀ t, Unch base (tcombW K) s₀.mem t.mem → HAddAt K C base size false dbl t)
    (hnc1 : 1 ≤ nc) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s (hHi B K.w st nc i) j →
      WP isa (K.roundsH sel st add dbl i) s fun s' => ∃ j',
        HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    obtain hnc : nc ≤ 4096 := by
      have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
      have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
      omega_arith
    rw [TCombCfg.roundsH, hJd]
    refine WP.seq (WP.mono (dblH_ok hO hV hF hdbl hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.setX19 (v := nc) (by omega_arith)) fun s₂ I₂ => ?_)
    obtain I₂' : HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoop_ok hO hsel hV hF hadd (by omega_using [hi]) hnc1 (Nat.le_refl _) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsH_ok hO hsel hV hF hadd hdbl hnc1 i (by omega_using [hi]) I₃

/-- The first entry of the signed comb (`combH`, before its loops): `A` is the
signed entry of comb `nc - 1` of round `st - 1`, `x19 = nc - 1`. -/
theorem hfirst_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {sel : Prog isa} (hO : HOk K C size nc st) (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl)
    {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hkb : K.kbytes = K.w * K.J) (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) :
    WP isa (.block (.movz .x .x19 (BitVec.ofNat 16 (nc - 1)) 0 :: K.hdigit st (st - 1))) s fun s₁ =>
      WP isa sel s₁ fun s₂ => WP isa (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E)) s₂ fun s₅ =>
        HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₅
          (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1) := by
  have hn := hs.nowrap
  have hL := hO.lay
  have hA := hO.A
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  obtain hnc : nc ≤ 4096 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hst])
    omega_arith
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (setCounter_ok s (j := nc - 1) (by omega_arith)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.rd, k₁.wr]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hO hsel hV hs₁ (by rw [hm₁]; exact hM) (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym)
      hTM₁ hF.out)
    fun s₂ h₂ sy₂ => WP.mono_syms h₂ fun s₃ h₃ sy₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₃ fun s₄ ⟨E₄, _⟩ sy₄ => ?_
  refine WP.mono_syms (copyPt_ok E₄.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hA.sl _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> hnd_ne hnd)
    ⟨by hnd_ne hnd, by hnd_ne hnd, by hnd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U : Unch base (combW K.toComb) s.mem s₅.mem := by
    rw [← hm₁]
    exact ((E₄.unch.mono hEW).trans (O₅.mono (combSelW_A_sub (K := K.toComb)))).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h <;> exact h
  obtain hmoW := combW_mo hL.comb hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₅ := E₄.scr.of_keepRegs k₅ (by decide)
  show HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₅
      (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1)
  rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
    hPartT_step (by omega_using [hnc2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
  refine ⟨hs₅, by rw [k₅.gpr _ (by decide), E₄.x19, b₁], ?_,
    (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U hmoW hn,
    fun x hx => ?_, ?_, fun t ht => ?_, ?_, by rw [sy₅, sy₄, sy₃, sy₂, sy₁]; exact hF.tsym⟩
  · exact ((Keeps.regs k₁).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])).trans (E₄.keep.trans (k₅.mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact tcombClob_sub _ hL.n8 _ (by simp)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₅]; exact E₄.lt _ (by simp)
    · rw [ey₅]; exact E₄.lt _ (by simp)
    · rw [ez₅]; exact E₄.lt _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₅, e ey₅, e ez₅]
    exact E₄.rep
  · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hF.bits t (by rw [hkb]; exact ht)
  · exact TblMem.of_unch hF.tbl (by rw [k₅.rd, k₅.wr, E₄.keep.rd, E₄.keep.wr, k₁.rd, k₁.wr]) U
      (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out

/-- `[hHi 0]P` into `A` by the signed comb (`combH`), from the bits of `B`
at `K.bits` (`w J` of them), with `a R mod p` in `S.a`; only `tcombClob` and
`tcombW` change. -/
theorem combH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add dbl sel : Prog isa} (hO : HOk K C size nc st) (hsel : TSelOk K sel)
    (hV : HVals K C P nc st tbl)
    {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadd : ∀ t, Unch base (tcombW K) s.mem t.mem → HAddAt K C base size true add t)
    (hdbl : ∀ t, Unch base (tcombW K) s.mem t.mem → HAddAt K C base size false dbl t)
    (hkb : K.kbytes = K.w * K.J) (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) :
    WP isa (K.combH sel st add dbl) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  have hn := hs.nowrap
  have hL := hO.lay
  have hA := hO.A
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  obtain hnc : nc ≤ 4096 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hst])
    omega_arith
  refine WP.of_syms ?_
  unfold TCombCfg.combH
  rw [hJd]
  refine WP.seq (WP.mono (hfirst_ok hO hsel hV hs hM hF hkb hst hnc2) fun s₁ h₁ =>
    WP.seq (WP.mono h₁ fun s₂ h₂ => WP.seq (WP.mono h₂ fun s₅ I₅ => ?_)))
  refine WP.seq (WP.mono (roundLoop_ok hO hsel hV hF hadd (by omega_using [hst]) (by omega_using [hnc2]) (by omega_using []) I₅)
    fun s₆ I₆ => ?_)
  rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₆
  exact WP.mono (roundsH_ok hO hsel hV hF hadd hdbl (by omega_using [hnc2]) (st - 1) (by omega_using [hst]) I₆)
    fun s' ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.mod, I'.lt, I'.rep⟩

end VG.Proof.Weierstrass.AArch64

/-! # Mixed additions by a call, and the sum copied

`addPM_ok`: a call of a function's mixed addition (`addPM`, Algorithm 5 for
an affine `q`) does what `rcb3mL_ok` says the inline formula does, as
`addP_ok` for Algorithm 4. `combCopyV_ok`: a sum into `D`, then `A = D`. -/

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps)

/-- `AddCallOk`, of the function's mixed addition (`AddFn.codeM`): `b`'s slot `bAt`
aligned, apart from the slots `Sl` (`lay`, the slots with `bAt` laid out)
and from the formula's, at most four words (so that its products are
inline, or calls of a function through registers), and a callee that writes neither `v29` nor a
callee-saved vector register, keeps the callee-saved registers and has no frames. -/
structure AddCallOkM (M : Mod) (size : Nat) (Sl : Nat → Prop) (S : RcbSlots) (p q o : Pt) (f : AddFn) :
    Prop where
  lay : Lay M size fun x => Sl x ∨ x = f.bAt
  al : f.bAt % 8 = 0
  apart : f.bAt ∉ rcbW S o ++ rcbR S p q
  n4 : M.n ≤ 4
  pres : ∀ r ∈ preserved, r ∉ clob M.n
  vec : ∀ i ∈ instrs (f.codeM M S p q o), vclobbers i .v29 = false
  presV : (f.codeM M S p q o).allInstrs keepsV = true
  nf : (f.codeM M S p q o).noFrames = true

/-- Algorithm 5 with `b` read at `b` instead, from the environment with `b`
there: the same values but at `b`. -/
theorem runOps_rcb3m_b3 {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) {b : Nat} (hb : b ∉ rcbW S o ++ rcbR S p q) (E : Nat → F) {x : Nat}
    (hx : x ≠ b) :
    runOps (rcb3m { S with b3 := b } p q o) (Fun.update E b (E S.b3)) x =
      runOps (rcb3m S p q o) E x := by
  obtain hA₂ : RcbApart { S with b3 := b } p q o :=
    ⟨hA.nodup, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hA.apart _ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun h => hb (List.mem_append_left _ (show y ∈ rcbW S o from h))
      · exact hA.apart _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩
  obtain he : (fun y => Fun.update E b (E S.b3) (rcbσ { S with b3 := b } p q o y)) =
      fun y => E (rcbσ S p q o y) := by
    funext y
    by_cases hy : y = 10
    · subst hy
      simp [rcbσ, rcbW, rcbR]
    · rw [rcbσ_b3 S p q o b hy, Fun.update_of_ne fun h => hb (by rw [← h]; exact rcbσ_mem S p q o y)]
  by_cases hw : x ∈ rcbW S o
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain e : (rcbW S o)[i] = rcbσ S p q o i := by
      rw [rcbσ, getD_append_left hi]
    obtain e₂ : (rcbW S o)[i] = rcbσ { S with b3 := b } p q o i :=
      (getD_append_left (W := rcbW S o) (R := rcbR { S with b3 := b } p q) (d := S.a) hi).symm
    rw [rcb3m_eq, rcb3m_eq]
    conv => lhs; rw [e₂]
    rw [e, ofN_run rcb3mN_ok hA₂, ofN_run rcb3mN_ok hA, he]
  · have hout : ∀ (S' : RcbSlots), rcbW S' o = rcbW S o → ∀ op ∈ rcb3m S' p q o, op.out ≠ x :=
      fun S' hS op hop h => hw (hS ▸ h ▸ (rcb3m_eq S' p q o ▸ ofN_out rcb3mN_ok) op hop)
    rw [runOps_of_not_out _ _ (hout { S with b3 := b } rfl), runOps_of_not_out _ _ (hout S rfl),
      Fun.update_of_ne hx]

/-- Algorithm 5 (`rcb3m`), its products calls where the function is given. -/
theorem rcb3mL_ok {f : Option String} {v : VReg} {l : Nat} (hl : l < 2) {M : Mod} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) (hLow : Low M (rcbW S o ++ rcbR S p q))
    {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogL f M (rcb3m S p q o) v l) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb3m S p q o) E) s' ∧
      (runOps (rcb3m S p q o) E o.x, runOps (rcb3m S p q o) E o.y, runOps (rcb3m S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd3m (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  rw [rcb3m_eq]
  exact WP.mono (ofN_progs_ok (fun ops {_ _ _} hI hS hLo hR => fprogL_ok hl hL hAl hm ops hI hS hLo hR)
    rcb3mN_ok hA hSl hLow hI hV) fun s' ⟨k, I, v⟩ => ⟨k, I, v.trans (rcb3mN_run _)⟩

/-- The callee's contract at a call of a mixed addition: `rcb3mL_ok`'s, for `b` at `bAt`, and
`v29` kept. -/
def addKM (M : Mod) (base : Addr) (size m : Nat) [NeZero m] (Sl : Nat → Prop) (S : RcbSlots) (p q o : Pt)
    (V : List Nat) (E : Nat → Fin m) : Contract isa where
  pre t := Inv M base size m Sl V E t
  post t t' := ProgKeep M base (rcbW S o) t t' ∧
    Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb3m S p q o) E) t' ∧
    (runOps (rcb3m S p q o) E o.x, runOps (rcb3m S p q o) E o.y, runOps (rcb3m S p q o) E o.z) =
      VG.Proof.Weierstrass.rcbAdd3m (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) ∧
    t'.v .v29 = t.v .v29
  pub _ _ := True

/-- `o = p + q` for an affine `q` by a call of `f`'s mixed addition (`addPM`): what
`rcb3mL_ok` says of the inline formula. -/
theorem addPM_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x)
    {f : AddFn} (hc : AddCallOkM M size Sl S p q o f) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V)
    (hr : AddReady base M s.mem S (some f)) :
    WP isa (addPM M S p q o f) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb3m S p q o) E) s' ∧
      (runOps (rcb3m S p q o) E o.x, runOps (rcb3m S p q o) E o.y, runOps (rcb3m S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd3m (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  obtain ⟨name, bAt, mulf⟩ := f
  let Sl' := fun x => Sl x ∨ x = bAt
  have hL' : Lay M size Sl' := hc.lay
  obtain hAl' : Aligned M Sl' := ⟨fun x hx => hx.elim (hAl.sl x) (fun h => h ▸ hc.al), hAl.mod, hAl.call⟩
  obtain hbS : Sl' bAt := Or.inr rfl
  have hs := hI.scr
  have hn := hs.nowrap
  obtain hb3V : S.b3 ∈ V := hV _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain outW : ∀ x ∈ rcbW S o, x ≠ bAt := fun x hx h => hc.apart (List.mem_append_left _ (h ▸ hx))
  obtain outR : ∀ x ∈ rcbR S p q, x ≠ bAt := fun x hx h => hc.apart (List.mem_append_right _ (h ▸ hx))
  let E₂ := Fun.update E bAt (E S.b3)
  obtain hr3 : rcb3m { S with a := bAt, b3 := bAt } p q o = rcb3m { S with b3 := bAt } p q o := rfl
  rw [addPM]
  refine WP.seq (WP.mono (insLr_ok s) fun s₁ e₁ => ?_)
  obtain hs₁ : Scr s₁ base size := by
    rw [e₁]; exact ⟨by rw [RegUpd.gpr_setV]; exact hs.x0, hs.wr, hs.nowrap, hs.enc⟩
  obtain m₁ : s₁.mem = s.mem := by rw [e₁, RegUpd.mem_setV]
  -- `b` at `bAt`
  obtain hI₁ : Inv M base size m Sl' (bAt :: V) E₂ s₁ := by
    refine ⟨hs₁, by rw [m₁]; exact hI.mod, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hbS
      · exact Or.inl (hI.sl x hx)
    · rw [m₁]
      by_cases hxb : x = bAt
      · rw [hxb, hr]; exact hI.lt _ hb3V
      · exact hI.lt x ((List.mem_cons.mp hx).resolve_left hxb)
    · rw [m₁]
      by_cases hxb : x = bAt
      · rw [hxb, hr, hI.val _ hb3V]; exact (Fun.update_self bAt (E S.b3) E).symm
      · rw [hI.val x ((List.mem_cons.mp hx).resolve_left hxb)]; exact (Fun.update_of_ne hxb ..).symm
  -- the call
  obtain hcov : Covers [⟨base, size⟩] s₁.wr := Covers.one ⟨_, hs₁.wr, by
    have := hs.contains (d := 0) (n := size) (by have := hL'.le bAt hbS; omega_using []) (by
      have := hL'.le bAt hbS; have := hI.mod.n0; omega_arith)
    simpa [off] using this⟩
  obtain hp₂ : RcbApart { S with a := bAt, b3 := bAt } p q o :=
    ⟨hA.nodup, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun h => hc.apart (List.mem_append_left _ (show y ∈ rcbW S o from h))
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun h => hc.apart (List.mem_append_left _ (show y ∈ rcbW S o from h))
      · exact hA.apart _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩
  obtain hSl₂ : ∀ x ∈ rcbW { S with a := bAt, b3 := bAt } o ++ rcbR { S with a := bAt, b3 := bAt } p q,
      Sl' x := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hSl x (List.mem_append_left _ hx))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbS
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbS
    · exact Or.inl (hSl x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
  obtain hV₂ : ∀ x ∈ rcbR { S with a := bAt, b3 := bAt } p q, x ∈ bAt :: V := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hV x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  refine WP.seq (WP.callV (k := addKM M base size m Sl' { S with a := bAt, b3 := bAt } p q o (bAt :: V) E₂)
    (fun t ht => by
      obtain ⟨tr, t', he, K, I', v'⟩ := rcb3mL_ok (f := mulf) (v := .v31) (l := 0) (by decide) hL' hAl' hm hp₂ hSl₂ (Low.small hc.n4 _) ht hV₂
      exact ⟨tr, t', he, ⟨fun r hr => K.gpr r (hc.pres r hr), K.sp, Exec.preservedV he hc.presV⟩, K, I', v',
        Exec.vec hc.vec he⟩)
    (rd := []) (wr := [⟨base, size⟩])
    (hI₁.of_mem ⟨by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hs₁.x0], by simp,
      hs.nowrap, hs.enc⟩ (by rw [State.withRegions_mem, State.callEntry_mem]))
    (Covers.right hcov) hcov ?_ hc.nf)
  intro s₄ r₄ w₄ p₄ _ _ _ _ ⟨K, I₄, vals₄, V₄⟩
  have V₄' : s₄.v .v29 = s₁.v .v29 := V₄
  obtain g₄ : ∀ r, r ∉ clob M.n → r ∉ linkRegs → s₄.gpr r = s₁.gpr r := fun r hr hl => by
    have := K.gpr r hr
    simp only [State.withRegions_gpr] at this
    rw [this, State.callEntry_gpr _ hl]
  obtain x0c : Reg.x0 ∉ clob M.n := x0_not_clob' _
  obtain hs₄ : Scr s₄ base size :=
    ⟨by rw [g₄ _ x0c (by decide), hs₁.x0], by rw [w₄]; exact hs₁.wr, hs.nowrap, hs.enc⟩
  obtain I₄' := I₄.of_mem (t := s₄) hs₄ rfl
  have mK : ∀ x, (∀ w ∈ rcbW S o, ofs base x < w ∨ w + 8 * M.n ≤ ofs base x) →
      (ofs base x < M.tmp ∨ M.tmp + 8 * M.n ≤ ofs base x) → s₄.mem x = s₁.mem x := K.mem
  refine WP.mono (Mont.lr_ok s₄) fun s₅ ⟨l₅, k₅⟩ => ?_
  obtain hx16 : Reg.x16 ∈ clob M.n := by simp [clob]
  obtain hx17 : Reg.x17 ∈ clob M.n := by simp [clob]
  obtain hK : ProgKeep M base (rcbW S o) s s₅ := by
    refine ⟨fun r hr => ?_, by rw [k₅.rd, r₄, e₁, RegUpd.rd_setV],
      by rw [k₅.wr, w₄, e₁, RegUpd.wr_setV], by rw [k₅.sp, p₄, e₁, RegUpd.sp_setV],
      fun x hx ht => by rw [k₅.mem, mK x hx ht, m₁]⟩
    by_cases h30 : r = .x30
    · subst h30
      have := Mont.extract_setLane (s.v .v29) (s.gpr .x30) (i := 0) (j := 0) (by decide) (by decide)
      simp only [Nat.mul_zero, ite_true] at this
      rw [l₅, V₄', e₁, RegUpd.v_setV_self, this]
    · rw [k₅.gpr r (by simpa using h30), g₄ r hr (by
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hr (h ▸ hx16), fun h => hr (h ▸ hx17), h30⟩), e₁, RegUpd.gpr_setV]
  -- the values
  have m₅ : s₅.mem = s₄.mem := k₅.mem
  obtain hrun : ∀ x, x ≠ bAt → runOps (rcb3m { S with a := bAt, b3 := bAt } p q o) E₂ x =
      runOps (rcb3m S p q o) E x := fun x hx => by rw [hr3]; exact runOps_rcb3m_b3 hA hc.apart E hx
  obtain hmem : ∀ x ∈ [o.x, o.y, o.z] ++ V, x ∈ [o.x, o.y, o.z] ++ bAt :: V := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  obtain hoW : ∀ x ∈ [o.x, o.y, o.z], x ∈ rcbW S o := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [rcbW, List.mem_cons]
    rcases hx with rfl | rfl | rfl <;> simp
  obtain hbV : ∀ x ∈ [o.x, o.y, o.z] ++ V, x = bAt → x ∈ V := fun x hx hb => by
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd hb (outW x (hoW x hx))
    · exact hx
  obtain outs : ∀ (S' : RcbSlots), rcbW S' o = rcbW S o → ∀ op ∈ rcb3m S' p q o, op.out ≠ bAt :=
    fun S' hS op hop h => outW _ (hS ▸ (rcb3m_eq S' p q o ▸ ofN_out rcb3mN_ok) op hop) h
  obtain Eb : runOps (rcb3m S p q o) E bAt = E bAt := runOps_of_not_out _ _ (outs S rfl)
  obtain Eb₂ : bAt ∈ V → runOps (rcb3m { S with a := bAt, b3 := bAt } p q o) E₂ bAt = E bAt := fun hbV' => by
    rw [runOps_of_not_out _ _ (outs { S with a := bAt, b3 := bAt } rfl)]
    show Fun.update E bAt (E S.b3) bAt = _
    rw [Fun.update_self, ← hI.val _ hb3V, ← hr, hI.val _ hbV']
  refine ⟨hK, ⟨hK.scr hs, by rw [m₅]; exact I₄'.mod, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hSl x (List.mem_append_left _ (hoW x hx))
    · exact hI.sl x hx
  · rw [m₅]; exact I₄'.lt x (hmem x hx)
  · rw [m₅, I₄'.val x (hmem x hx)]
    by_cases hxb : x = bAt
    · subst hxb; rw [Eb₂ (hbV _ hx rfl), Eb]
    · exact hrun x hxb
  · have hp : ∀ x ∈ [p.x, p.y, p.z, q.x, q.y, q.z], E₂ x = E x := fun x hx =>
      Fun.update_of_ne (outR x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) ..
    rw [← hrun _ (outW _ (hoW _ (by simp))), ← hrun _ (outW _ (hoW _ (by simp))),
      ← hrun _ (outW _ (hoW _ (by simp))), vals₄]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    change VG.Proof.Weierstrass.rcbAdd3m (Fun.update E bAt (E S.b3) bAt) _ _ _ _ _ = _
    rw [Fun.update_self]

/-- What `A = D`, after a sum `v` into `D`, gives. -/
structure CopyPost (K : CombCfg) (C : Curve) (base : Addr) (size : Nat) (v : Fe C × Fe C × Fe C)
    (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base (combW K) s.mem s'.mem
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p
  val : (tmv C K.M.n base s' K.A.x, tmv C K.M.n base s' K.A.y, tmv C K.M.n base s' K.A.z) = v

/-- A sum `v` into `D` by `add` (writing `rcbW K.S K.D`), then `A = D`. -/
theorem combCopyV_ok {K : CombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : CombLay K size)
    (hA : CombA K) {s : State} (hs : Scr s base size) {Sl : Nat → Prop} {V : List Nat} {E' : Nat → Fe C}
    {v : Fe C × Fe C × Fe C} {add : Prog isa}
    (W : WP isa add s fun s' => ProgKeep K.M base (rcbW K.S K.D) s s' ∧
      Inv K.M base size C.p Sl ([K.D.x, K.D.y, K.D.z] ++ V) E' s' ∧ (E' K.D.x, E' K.D.y, E' K.D.z) = v) :
    WP isa (.seq add (.block (copyPt K.M.n K.A K.D))) s (CopyPost K C base size v s) := by
  have hn := hs.nowrap
  refine WP.seq (WP.mono W fun s₁ h₁ => ?_)
  obtain ⟨k₁, I₁, v₁⟩ := h₁
  have hnd := hL.nodup
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain le : ∀ x ∈ combWs K, x + 8 * K.M.n ≤ size := fun x hx => hL.lay.le x (combWs_slots K x hx)
  obtain al : ∀ x ∈ combWs K, x % 8 = 0 := fun x hx => hA.sl x (combWs_slots K x hx)
  obtain axd := hL.apart₂ (x := K.A.x) (y := K.D.x) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain ayd := hL.apart₂ (x := K.A.y) (y := K.D.y) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain azd := hL.apart₂ (x := K.A.z) (y := K.D.z) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain axy := hL.apart₂ (x := K.A.x) (y := K.A.y) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain axz := hL.apart₂ (x := K.A.x) (y := K.A.z) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain ayz := hL.apart₂ (x := K.A.y) (y := K.A.z) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain dxay := hL.apart₂ (x := K.D.x) (y := K.A.y) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain dxaz := hL.apart₂ (x := K.D.x) (y := K.A.z) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain dyaz := hL.apart₂ (x := K.D.y) (y := K.A.z) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain hs₁ := k₁.scr hs
  rw [copyPt, List.append_assoc, WP.block_append_iff]
  obtain b64 : ∀ x ∈ combWs K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := le x hx; omega_using [this, hn]
  obtain W2 := copy_ok K.M.n hs₁ (le _ (by comb_mem)) (le _ (by comb_mem)) (al _ (by comb_mem))
    (al _ (by comb_mem)) (o := K.A.x) (a := K.D.x) (axd.imp (fun h => by omega_using [h]) id)
  refine WP.mono W2 fun s₂ h₂ => ?_
  obtain ⟨e₂, k₂, O₂⟩ := h₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  obtain W3 := copy_ok K.M.n hs₂ (le _ (by comb_mem)) (le _ (by comb_mem)) (al _ (by comb_mem))
    (al _ (by comb_mem)) (o := K.A.y) (a := K.D.y) (ayd.imp (fun h => by omega_using [h]) id)
  refine WP.mono W3 fun s₃ h₃ => ?_
  obtain ⟨e₃, k₃, O₃⟩ := h₃
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain W4 := copy_ok K.M.n hs₃ (le _ (by comb_mem)) (le _ (by comb_mem)) (al _ (by comb_mem))
    (al _ (by comb_mem)) (o := K.A.z) (a := K.D.z) (azd.imp (fun h => by omega_using [h]) id)
  refine WP.mono W4 fun s₄ h₄ => ?_
  obtain ⟨e₄, k₄, O₄⟩ := h₄
  obtain dyax := hL.apart₂ (x := K.D.y) (y := K.A.x) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain dzax := hL.apart₂ (x := K.D.z) (y := K.A.x) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain dzay := hL.apart₂ (x := K.D.z) (y := K.A.y) (by comb_mem) (by comb_mem) (by nd_find hnd)
  obtain hDx : K.D.x ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  obtain hDy : K.D.y ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  obtain hDz : K.D.z ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  obtain bAx := b64 K.A.x (by comb_mem)
  obtain bAy := b64 K.A.y (by comb_mem)
  obtain bAz := b64 K.A.z (by comb_mem)
  obtain bDx := b64 K.D.x (by comb_mem)
  obtain bDy := b64 K.D.y (by comb_mem)
  obtain bDz := b64 K.D.z (by comb_mem)
  obtain wx : wordsVal s₄.mem base K.A.x K.M.n = wordsVal s₁.mem base K.D.x K.M.n := by
    rw [O₄.wordsVal axz bAx, O₃.wordsVal axy bAx, e₂]
  obtain wy : wordsVal s₄.mem base K.A.y K.M.n = wordsVal s₁.mem base K.D.y K.M.n := by
    rw [O₄.wordsVal ayz bAy, e₃, O₂.wordsVal dyax bDy]
  obtain wz : wordsVal s₄.mem base K.A.z K.M.n = wordsVal s₁.mem base K.D.z K.M.n := by
    rw [e₄, O₃.wordsVal dzay bDz, O₂.wordsVal dzax bDz]
  refine ⟨hs₃.of_keepRegs k₄ (by decide), ?_, ?_, ?_, ?_⟩
  · have c1 : ∀ r ∈ [Reg.x1], r ∈ clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
    exact ((⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : KeepRegs (clob K.M.n) s s₁).trans
      ((k₂.mono c1).trans ((k₃.mono c1).trans (k₄.mono c1))))
  · refine (k₁.unch.trans (O₂.unch.trans (O₃.unch.trans O₄.unch))).mono ?_
    intro w hw
    simp only [combW, combWs, rcbW, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [wx]; exact I₁.lt _ hDx
    · rw [wy]; exact I₁.lt _ hDy
    · rw [wz]; exact I₁.lt _ hDz
  · rw [← v₁]
    show (toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [wx, wy, wz, I₁.val _ hDx, I₁.val _ hDy, I₁.val _ hDz]

end VG.Proof.Weierstrass.AArch64

/-! # The signed comb with direct loads takes as long for the same scalar

`combH` with the selection `selectPublic` (`TCombCfg.combH (.block K.selectPublic)`)
loads each entry at an address formed from the scalar's bits. From two
states that hold the bits of the same `B`, the tables at the same `T`, and
`x0` the same, it takes as long (`hcombPub_ct`): each part of the code but
the loads is constant time by the taint analysis (`HPubChecks`), and the
loads' address is the same in both, by what the code computes
(`hpubAddr_ok`). -/

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono)

/-- The entry's words, after its address (`selectPublic` past `selSetup` and
`directAddress`). -/
def hLoads (K : TCombCfg) : List Instr :=
  TCombCfg.directWords 0 K.E.x 0 K.M.n ++ TCombCfg.directWords (8 * K.M.n) K.E.y K.one K.M.n ++ K.selZ

theorem selectPublic_split (K : TCombCfg) : K.selectPublic = (K.selSetup ++ K.directAddress) ++ hLoads K := by
  simp only [TCombCfg.selectPublic, hLoads, List.append_assoc]

/-- The taint checks of the signed comb with direct loads, split where the
entry's address is formed. -/
structure HPubChecks (K : TCombCfg) (st : Nat) (add dbl : Prog isa) : Prop where
  first : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block (.movz .x .x19 (BitVec.ofNat 16 (K.J / st - 1)) 0 :: K.hdigit st (st - 1)))
  digit : ∀ i < st, ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0, .x19]))
    (.block (decCounter :: K.hdigit st i))
  addr : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0, .x19]))
    (.block (K.selSetup ++ K.directAddress))
  rest : ∀ i < st, ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0, .x19, .x16]))
    (.seq (.block (hLoads K)) (.seq (.block (K.hnegY st i)) add))
  restFirst : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0, .x19, .x16]))
    (.block (hLoads K ++ (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E)))
  dbl : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) (K.dblH dbl)
  set : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
    (.block [.movz .x .x19 (BitVec.ofNat 16 (K.J / st)) 0])

/-- A taint check as a relation of two runs, from states that agree on its
public registers. -/
theorem ct_rel {c : Prog isa} {rs : List Reg} {P : State → State → Prop}
    (h : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs rs)) c)
    (hp : ∀ a b, P a b → a.sp = b.sp ∧ ∀ r ∈ rs, a.gpr r = b.gpr r) : RelCT isa P c fun _ _ => True :=
  fun _ _ _ _ _ _ hab e₁ e₂ =>
    ⟨h _ _ _ _ _ _ trivial trivial ⟨(hp _ _ hab).1, fun r hr => (hp _ _ hab).2 r (Taint.mem_ofRegs.mp hr)⟩
      e₁ e₂, trivial⟩

/-- Two blocks, related as one. -/
theorem relCT_block_append {P Q : State → State → Prop} {a b : List Instr} {rest : Prog isa}
    (h : RelCT isa P (.seq (.block a) (.seq (.block b) rest)) Q) :
    RelCT isa P (.seq (.block (a ++ b)) rest) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq ab₁ c₁ =>
    cases e₂ with
    | seq ab₂ c₂ =>
      rw [Exec.block_iff, execBlock_append] at ab₁ ab₂
      obtain ⟨⟨u₁, v₁⟩, ea₁, eb₁⟩ := Option.bind_eq_some_iff.mp ab₁
      obtain ⟨⟨w₁, z₁⟩, load₁, ee₁⟩ := Option.map_eq_some_iff.mp eb₁
      obtain ⟨⟨u₂, v₂⟩, ea₂, eb₂⟩ := Option.bind_eq_some_iff.mp ab₂
      obtain ⟨⟨w₂, z₂⟩, load₂, ee₂⟩ := Option.map_eq_some_iff.mp eb₂
      simp only [Prod.mk.injEq] at ee₁ ee₂
      obtain ⟨rfl, rfl⟩ := ee₁
      obtain ⟨rfl, rfl⟩ := ee₂
      obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp
        (.seq (.block ea₁) (.seq (.block load₁) c₁))
        (.seq (.block ea₂) (.seq (.block load₂) c₂))
      exact ⟨by simpa only [List.append_assoc] using ht, hq⟩

/-- What the timing of an entry reads: `x0 = base`, `x19 = j`, the tables'
symbol and the bits of `B`. -/
def HPubPre (K : TCombCfg) (base T : Addr) (size B j : Nat) (s : State) : Prop :=
  Scr s base size ∧ s.gpr .x19 = BitVec.ofNat 64 j ∧ s.syms K.tsym = T ∧
    ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0

/-- The digit of comb `c` of round `i`, from `x19 = c` (`hdigit_ok`, with what
the signed comb's configuration gives). -/
theorem hdigitH_ok {K : TCombCfg} {C : Curve} {size nc st : Nat} (hO : HOk K C size nc st) {s : State}
    {base : Addr} (hs : Scr s base size) {B i c : Nat} (hi : i < st) (hc : c < nc)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st i)) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.x2, .x3, .x4, .x16] s t := by
  have hL := hO.lay
  have hJ := hO.J
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  have hbitsw := hL.bitsw
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hst4 : K.bits + K.w * st ≤ 4096 := by
    have : K.w * st ≤ K.w * K.J := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right st (by omega_using [hc]))
    omega_using [hbitsw, this]
  obtain hNb : K.bits + K.w * K.J ≤ size := by omega_using [hzw, hbits']
  exact hdigit_ok K hs (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hw.2 hO.ws hi hwi hNb hst4 hx hbits

/-- The entry's address, from its index plus one in `x2` (`x19 = c`): `T`, the
table of comb `c`, and the entry. -/
theorem hpubAddr_ok {K : TCombCfg} {C : Curve} {size nc st : Nat} (hO : HOk K C size nc st) {s : State}
    {c a : Nat} {T : Addr} (ha : a < K.H) (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hT : s.syms K.tsym = T)
    (h2 : s.gpr .x2 = BitVec.ofNat 64 (a + 1)) :
    WP isa (.block (K.selSetup ++ K.directAddress)) s fun t =>
      t.gpr .x16 = T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * a) ∧
      Keeps [.x1, .x3, .x5, .x7, .x16, .x17] s t := by
  have hL := hO.lay
  obtain hH : K.H ≤ 128 := by
    have hw := hL.w
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selSetup_ok K hx hT hL.tbl.2) fun s₁ ⟨e16, e7, e5, _, k₁⟩ => ?_
  refine WP.mono (directAddress_ok K (a := a + 1) (by omega_using [ha, hH]) (by have := hL.n8; omega_using [this])
    e16 (by rw [k₁.gpr _ (by decide), h2]) e5 e7) fun t ⟨t16, _, kt⟩ => ⟨?_, ?_⟩
  · rw [t16, Nat.add_sub_cancel]
  · exact (k₁.mono fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; grind).trans
      (kt.mono fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; grind)

/-- An iteration, comb `j - 1` of round `i`, takes as long from two states that
read the same (`HPubPre`). -/
theorem hstepPub_ct {K : TCombCfg} {C : Curve} {size nc st : Nat} (hO : HOk K C size nc st)
    {add dbl : Prog isa} (hc : HPubChecks K st add dbl) {base T : Addr} {B i j : Nat} (hi : i < st)
    (hj : 1 ≤ j) (hjn : j ≤ nc) :
    RelCT isa (fun a b => HPubPre K base T size B j a ∧ HPubPre K base T size B j b ∧ a.sp = b.sp)
      (K.stepH (.block K.selectPublic) st i add) fun _ _ => True := by
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  -- What the digit leaves.
  let F : State → State → Prop := fun σ t => t.gpr .x0 = base ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
    t.sp = σ.sp ∧ t.syms K.tsym = T ∧ t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st (j - 1) i + 1)
  have hd : ∀ σ, HPubPre K base T size B j σ → WP isa (.block (decCounter :: K.hdigit st i)) σ (F σ) := by
    intro σ ⟨hs, hx, hT, hb⟩
    rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono_syms (decCounter_ok σ hj (by omega_using [hjn, hnc64]) hx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
    refine WP.mono_syms (hdigitH_ok hO (hs.of_keeps k₁ (by decide)) hi (by omega_using [hj, hjn]) b₁
      (fun q hq => by rw [k₁.mem]; exact hb q hq)) fun t ⟨e2, kt⟩ syt => ⟨?_, ?_, ?_, ?_, e2⟩
    · rw [kt.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0
    · rw [kt.gpr _ (by decide)]; exact b₁
    · rw [kt.sp, k₁.sp]
    · rw [syt, sy₁]; exact hT
  -- What the address leaves.
  let G : State → State → Prop := fun σ t => t.gpr .x0 = base ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
    t.sp = σ.sp ∧ t.gpr .x16 = T + BitVec.ofNat 64 ((j - 1) * K.tblBytes) +
      BitVec.ofNat 64 (16 * K.M.n * hIdx B K.w st (j - 1) i)
  have ha : ∀ σ t, F σ t → WP isa (.block (K.selSetup ++ K.directAddress)) t (G t) :=
    fun σ t ⟨x0, x19, _, syms, x2⟩ =>
      WP.mono (hpubAddr_ok hO (hIdx_lt B K.w st (j - 1) i) x19 syms x2) fun u ⟨u16, ku⟩ =>
        ⟨by rw [ku.gpr _ (by decide)]; exact x0, by rw [ku.gpr _ (by decide)]; exact x19, ku.sp, u16⟩
  unfold TCombCfg.stepH
  refine RelCT.seq ((ct_rel (hc.digit i hi) fun a b ⟨pa, pb, hsp⟩ => ⟨hsp, fun r hr => ?_⟩).wpDep (F := F)
    fun a b ⟨pa, pb, _⟩ => ⟨hd a pa, hd b pb⟩) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pa.1.x0.trans pb.1.x0.symm
    · exact pa.2.1.trans pb.2.1.symm
  rw [selectPublic_split]
  apply relCT_block_append
  refine RelCT.seq ((ct_rel hc.addr fun a b ⟨_, σa, σb, ⟨_, _, hsp⟩, Fa, Fb⟩ =>
      ⟨Fa.2.2.1.trans (hsp.trans Fb.2.2.1.symm), fun r hr => ?_⟩).wpDep (F := G)
    fun a b ⟨_, σa, σb, _, Fa, Fb⟩ => ⟨ha _ _ Fa, ha _ _ Fb⟩) ?_
  · obtain ⟨_, σa, σb, _, Fa, Fb⟩ := ‹_ ∧ ∃ σ₁ σ₂, _›
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Fa.1.trans Fb.1.symm
    · exact Fa.2.1.trans Fb.2.1.symm
  refine ct_rel (hc.rest i hi) fun a b ⟨_, ρa, ρb, ⟨_, σa, σb, ⟨_, _, hsp⟩, Fa, Fb⟩, Ga, Gb⟩ =>
    ⟨Ga.2.2.1.trans (Fa.2.2.1.trans (hsp.trans (Fb.2.2.1.symm.trans Gb.2.2.1.symm))), fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Ga.1.trans Gb.1.symm
  · exact Ga.2.1.trans Gb.2.1.symm
  · exact Ga.2.2.2.trans Gb.2.2.2.symm

/-- What two runs of the comb's loops keep: their invariants (`HInv`, from
`s₀a` and `s₀b`), at the same comb and multiple. -/
abbrev HInv2 (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr) (ws : List (BitVec 64))
    (P : Point C) (s₀a s₀b : State) (z : Int) (j : Nat) (a b : State) : Prop :=
  HInv K C base size B T ws P s₀a a z j ∧ HInv K C base size B T ws P s₀b b z j

/-- A round's combs from `n` down take as long in two runs. -/
theorem hloopPub_ct {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add dbl : Prog isa} (hO : HOk K C size nc st)
    (hsel : TSelOk K (.block K.selectPublic)) (hc : HPubChecks K st add dbl) (hV : HVals K C P nc st tbl)
    {s₀a s₀b : State} (hsp : s₀a.sp = s₀b.sp)
    (hFa : TCombFixed K C base size s₀a B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFb : TCombFixed K C base size s₀b B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadda : ∀ t, Unch base (tcombW K) s₀a.mem t.mem → HAddAt K C base size true add t)
    (haddb : ∀ t, Unch base (tcombW K) s₀b.mem t.mem → HAddAt K C base size true add t)
    (hi : i < st) {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc) :
    RelCT isa (HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a s₀b
        (z₀ + hPartT B K.w st nc i n) n)
      (.loop (K.stepH (.block K.selectPublic) st i add) (.nonzero .x .x19))
      (HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a s₀b
        (z₀ + hRound B K.w st nc i) 0) := by
  let I := fun j a b => 1 ≤ j ∧ j ≤ n ∧ HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
    P s₀a s₀b (z₀ + hPartT B K.w st nc i j) j a b
  have hstep : ∀ j, RelCT isa (I j) (K.stepH (.block K.selectPublic) st i add) fun a b =>
      eval (.nonzero .x .x19) a = eval (.nonzero .x .x19) b ∧
      (eval (.nonzero .x .x19) a = some false →
        HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a s₀b
          (z₀ + hRound B K.w st nc i) 0 a b) ∧
      (eval (.nonzero .x .x19) a = some true → ∃ m < j, I m a b) := by
    intro j
    by_cases hj : 1 ≤ j
    · by_cases hjn : j ≤ n
      · have h := (hstepPub_ct hO hc (base := base) (T := T) (B := B) hi hj (Nat.le_trans hjn hnn)).mono
          (P' := I j) (fun a b ⟨_, _, ia, ib⟩ =>
            ⟨⟨ia.scr, ia.x19, ia.tsym, ia.bits⟩, ⟨ib.scr, ib.x19, ib.tsym, ib.bits⟩,
              ia.keep.sp.trans (hsp.trans ib.keep.sp.symm)⟩) (fun _ _ h => h)
        have hw := h.wp (fun a b ⟨_, _, ia, ib⟩ =>
          ⟨stepH_ok hO hsel hV hFa hadda hi hj (Nat.le_trans hjn hnn) ia,
           stepH_ok hO hsel hV hFb haddb hi hj (Nat.le_trans hjn hnn) ib⟩)
        refine hw.mono (fun _ _ h => h) fun a b ⟨_, ⟨ia, xa⟩, ⟨ib, xb⟩⟩ => ?_
        have e : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step hj (Nat.le_trans hjn hnn)]; omega_using []
        rw [e] at ia ib
        refine ⟨by simp only [eval, State.read, xa, xb], fun hf => ?_, fun ht => ?_⟩
        · have hz : j - 1 = 0 := by
            by_contra hz
            have hlt : j - 1 < 2 ^ 64 := by
              have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
              have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
              omega_arith
            have hne : BitVec.ofNat 64 (j - 1) ≠ 0 := fun h0 => hz (by
              have := congrArg BitVec.toNat h0
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this)
            simp [eval, State.read, xa] at hf
            exact hne hf
          rw [hz, hPartT_zero] at ia ib
          exact ⟨ia, ib⟩
        · have hz : j - 1 ≠ 0 := by
            intro hz
            simp only [eval, State.read, xa, hz] at ht
            cases ht
          exact ⟨j - 1, by omega_using [hj], by omega_using [hz], by omega_using [hjn], ia, ib⟩
      · exact RelCT.of_false fun _ _ h => hjn h.2.1
    · exact RelCT.of_false fun _ _ h => hj h.1
  exact (RelCT.loop I hstep n).mono (fun a b h => ⟨hn1, Nat.le_refl _, h⟩) (fun _ _ h => h)

/-- Two blocks, related as one: the other direction of `relCT_block_append`. -/
theorem relCT_block_split {P Q : State → State → Prop} {a b : List Instr} {rest : Prog isa}
    (h : RelCT isa P (.seq (.block (a ++ b)) rest) Q) :
    RelCT isa P (.seq (.block a) (.seq (.block b) rest)) Q := by
  have join : ∀ {s u v : State} {ta tb : List Leak}, Exec isa (.block a) s ta u → Exec isa (.block b) u tb v →
      Exec isa (.block (a ++ b)) s (ta ++ tb) v := fun ea eb => by
    rw [Exec.block_iff] at ea eb ⊢
    rw [execBlock_append, ea]
    simp only [Option.bind_some, eb, Option.map_some]
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq ea₁ h₁ =>
    cases h₁ with
    | seq eb₁ c₁ =>
      cases e₂ with
      | seq ea₂ h₂ =>
        cases h₂ with
        | seq eb₂ c₂ =>
          obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq (join ea₁ eb₁) c₁) (.seq (join ea₂ eb₂) c₂)
          exact ⟨by simpa only [List.append_assoc] using ht, hq⟩

theorem relCT_nil {P Q : State → State → Prop} (h : ∀ a b, P a b → Q a b) :
    RelCT isa P (.block []) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨rfl, rfl⟩ := Exec.det e₁ (.block rfl : Exec isa (.block []) s₁ [] s₁)
  obtain ⟨rfl, rfl⟩ := Exec.det e₂ (.block rfl : Exec isa (.block []) s₂ [] s₂)
  exact ⟨rfl, h _ _ hp⟩

/-- The rounds `i - 1` down to `0` take as long in two runs. -/
theorem hroundsPub_ct {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add dbl : Prog isa} (hO : HOk K C size nc st)
    (hsel : TSelOk K (.block K.selectPublic)) (hc : HPubChecks K st add dbl) (hV : HVals K C P nc st tbl)
    {s₀a s₀b : State} (hsp : s₀a.sp = s₀b.sp)
    (hFa : TCombFixed K C base size s₀a B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFb : TCombFixed K C base size s₀b B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hadda : ∀ t, Unch base (tcombW K) s₀a.mem t.mem → HAddAt K C base size true add t)
    (haddb : ∀ t, Unch base (tcombW K) s₀b.mem t.mem → HAddAt K C base size true add t)
    (hdbla : ∀ t, Unch base (tcombW K) s₀a.mem t.mem → HAddAt K C base size false dbl t)
    (hdblb : ∀ t, Unch base (tcombW K) s₀b.mem t.mem → HAddAt K C base size false dbl t)
    (hnc1 : 1 ≤ nc) :
    ∀ i, i < st → ∀ {j : Nat},
      RelCT isa (HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a s₀b
        (hHi B K.w st nc i) j) (K.roundsH (.block K.selectPublic) st add dbl i) fun _ _ => True
  | 0, _, _ => relCT_nil fun _ _ _ => trivial
  | i + 1, hi, j => by
    obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    obtain hnc : nc ≤ 4096 := by
      have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
      have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
      omega_arith
    have ag : ∀ {z : Int} {j : Nat} a b, HInv2 K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
        P s₀a s₀b z j a b → a.sp = b.sp ∧ ∀ r ∈ [Reg.x0], a.gpr r = b.gpr r := fun a b ⟨ia, ib⟩ =>
      ⟨ia.keep.sp.trans (hsp.trans ib.keep.sp.symm), fun r hr => by
        rw [List.mem_singleton.mp hr, ia.scr.x0, ib.scr.x0]⟩
    rw [TCombCfg.roundsH]
    refine RelCT.seq (((ct_rel hc.dbl ag).wp (F₁ := fun t => HInv K C base size B T
        (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a t (2 * hHi B K.w st nc (i + 1)) j)
      (F₂ := fun t => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀b t
        (2 * hHi B K.w st nc (i + 1)) j) fun a b ⟨ia, ib⟩ =>
      ⟨dblH_ok hO hV hFa hdbla ia, dblH_ok hO hV hFb hdblb ib⟩).mono (fun _ _ h => h)
        fun _ _ ⟨_, ia, ib⟩ => (⟨ia, ib⟩ : HInv2 _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    refine RelCT.seq (((ct_rel hc.set ag).wp (F₁ := fun t => HInv K C base size B T
        (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a t (2 * hHi B K.w st nc (i + 1)) (K.J / st))
      (F₂ := fun t => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀b t
        (2 * hHi B K.w st nc (i + 1)) (K.J / st)) fun a b ⟨ia, ib⟩ =>
      ⟨ia.setX19 (by omega_arith), ib.setX19 (by omega_arith)⟩).mono (fun _ _ h => h)
        fun _ _ ⟨_, ia, ib⟩ => (⟨ia, ib⟩ : HInv2 _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [hJd]
    refine RelCT.seq ((hloopPub_ct hO hsel hc hV hsp hFa hFb hadda haddb (by omega_using [hi])
      (z₀ := 2 * hHi B K.w st nc (i + 1)) hnc1 (Nat.le_refl _)).mono
        (fun a b h => by rw [hPartT_top, Int.add_zero]; exact h) (fun _ _ h => h)) ?_
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []]
    exact hroundsPub_ct hO hsel hc hV hsp hFa hFb hadda haddb hdbla hdblb hnc1 i (by omega_using [hi])

/-- The signed comb with direct loads (`combH (.block selectPublic)`) takes as
long from two states that hold the bits of the same `B`, the tables at the
same `T` and the same `x0` and `sp` (`TCombFixed`, `Scr`). -/
theorem hcombPub_ct {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {add dbl : Prog isa} (hO : HOk K C size nc st)
    (hsel : TSelOk K (.block K.selectPublic)) (hc : HPubChecks K st add dbl) (hV : HVals K C P nc st tbl)
    {s₀a s₀b : State} (hsa : Scr s₀a base size) (hsb : Scr s₀b base size)
    (hMa : ModOkA K.M size C.p s₀a.mem base) (hMb : ModOkA K.M size C.p s₀b.mem base)
    (hFa : TCombFixed K C base size s₀a B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFb : TCombFixed K C base size s₀b B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : s₀a.sp = s₀b.sp)
    (hadda : ∀ t, Unch base (tcombW K) s₀a.mem t.mem → HAddAt K C base size true add t)
    (haddb : ∀ t, Unch base (tcombW K) s₀b.mem t.mem → HAddAt K C base size true add t)
    (hdbla : ∀ t, Unch base (tcombW K) s₀a.mem t.mem → HAddAt K C base size false dbl t)
    (hdblb : ∀ t, Unch base (tcombW K) s₀b.mem t.mem → HAddAt K C base size false dbl t)
    (hkb : K.kbytes = K.w * K.J) (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) :
    RelCT isa (fun a b => a = s₀a ∧ b = s₀b) (K.combH (.block K.selectPublic) st add dbl) fun _ _ => True := by
  obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  obtain hnc : nc ≤ 4096 := by
    have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hst])
    omega_arith
  have hfirst := hc.first
  rw [hJd] at hfirst
  unfold TCombCfg.combH
  rw [hJd]
  -- What the first block leaves, and what the rest of the first entry gives.
  let F₀ : State → State → Prop := fun σ t => t.gpr .x0 = base ∧ t.gpr .x19 = BitVec.ofNat 64 (nc - 1) ∧
    t.sp = σ.sp ∧ t.syms K.tsym = T ∧ t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st (nc - 1) (st - 1) + 1)
  have hf₀ : ∀ σ, Scr σ base size →
      TCombFixed K C base size σ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) →
      WP isa (.block (.movz .x .x19 (BitVec.ofNat 16 (nc - 1)) 0 :: K.hdigit st (st - 1))) σ (F₀ σ) := by
    intro σ hs hF
    rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono_syms (setCounter_ok σ (j := nc - 1) (by omega_arith)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
    refine WP.mono_syms (hdigitH_ok hO (hs.of_keeps k₁ (by decide)) (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ (fun q hq => by rw [k₁.mem]; exact hF.bits q (by rw [hkb]; exact hq)))
      fun t ⟨e2, kt⟩ syt => ⟨?_, ?_, ?_, ?_, e2⟩
    · rw [kt.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0
    · rw [kt.gpr _ (by decide)]; exact b₁
    · rw [kt.sp, k₁.sp]
    · rw [syt, sy₁]; exact hF.tsym
  let z₅ := 2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)
  let Kont : State → State → Prop := fun σ t => WP isa (.block K.selectPublic) t fun s₂ =>
    WP isa (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E)) s₂ fun s₅ =>
      HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P σ s₅ z₅ (nc - 1)
  refine RelCT.seq ((ct_rel hfirst fun a b ⟨ea, eb⟩ => ⟨by rw [ea, eb]; exact hsp, fun r hr => by
      rw [List.mem_singleton.mp hr, ea, eb, hsa.x0, hsb.x0]⟩).wp
    (F₁ := fun t => F₀ s₀a t ∧ Kont s₀a t) (F₂ := fun t => F₀ s₀b t ∧ Kont s₀b t)
    fun a b ⟨ea, eb⟩ => by
      subst ea eb
      exact ⟨WP.and (hf₀ _ hsa hFa) (hfirst_ok hO hsel hV hsa hMa hFa hkb hst hnc2),
        WP.and (hf₀ _ hsb hFb) (hfirst_ok hO hsel hV hsb hMb hFb hkb hst hnc2)⟩) ?_
  -- The entry's address.
  let G : State → State → Prop := fun σ u => u.gpr .x0 = base ∧ u.gpr .x19 = BitVec.ofNat 64 (nc - 1) ∧
    u.sp = σ.sp ∧ u.gpr .x16 = T + BitVec.ofNat 64 ((nc - 1) * K.tblBytes) +
      BitVec.ofNat 64 (16 * K.M.n * hIdx B K.w st (nc - 1) (st - 1)) ∧
    WP isa (.block (hLoads K)) u fun s₂ =>
      WP isa (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E)) s₂ fun s₅ =>
        HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P σ s₅ z₅ (nc - 1)
  have hg : ∀ σ t, F₀ σ t ∧ Kont σ t → WP isa (.block (K.selSetup ++ K.directAddress)) t (G σ) := by
    intro σ t ⟨⟨x0, x19, sp, syms, x2⟩, kt⟩
    have kt' := kt
    simp only [Kont] at kt'
    rw [selectPublic_split, WP.block_append_iff] at kt'
    exact WP.mono (WP.and (hpubAddr_ok hO (hIdx_lt B K.w st (nc - 1) (st - 1)) x19 syms x2) kt')
      fun u ⟨⟨u16, ku⟩, w⟩ => ⟨by rw [ku.gpr _ (by decide)]; exact x0, by rw [ku.gpr _ (by decide)]; exact x19,
        ku.sp.trans sp, u16, w⟩
  rw [selectPublic_split]
  apply relCT_block_append
  refine RelCT.seq ((ct_rel hc.addr fun a b ⟨_, ⟨fa, _⟩, ⟨fb, _⟩⟩ =>
      ⟨fa.2.2.1.trans (hsp.trans fb.2.2.1.symm), fun r hr => ?_⟩).wp
    (F₁ := G s₀a) (F₂ := G s₀b) fun a b ⟨_, ha, hb⟩ => ⟨hg _ _ ha, hg _ _ hb⟩) ?_
  · obtain ⟨_, ⟨fa, _⟩, ⟨fb, _⟩⟩ := ‹_ ∧ (F₀ s₀a _ ∧ Kont s₀a _) ∧ (F₀ s₀b _ ∧ Kont s₀b _)›
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fa.1.trans fb.1.symm
    · exact fa.2.1.trans fb.2.1.symm
  apply relCT_block_split
  refine RelCT.seq ((ct_rel hc.restFirst fun a b ⟨_, ga, gb⟩ =>
      ⟨ga.2.2.1.trans (hsp.trans gb.2.2.1.symm), fun r hr => ?_⟩).wp
    (F₁ := fun s₅ => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀a s₅ z₅ (nc - 1))
    (F₂ := fun s₅ => HInv K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀b s₅ z₅ (nc - 1))
    fun a b ⟨_, ga, gb⟩ => ⟨WP.block_append_iff.mpr ga.2.2.2.2, WP.block_append_iff.mpr gb.2.2.2.2⟩) ?_
  · obtain ⟨_, ga, gb⟩ := ‹_ ∧ G s₀a _ ∧ G s₀b _›
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ga.1.trans gb.1.symm
    · exact ga.2.1.trans gb.2.1.symm
    · exact ga.2.2.2.1.trans gb.2.2.2.1.symm
  refine RelCT.seq ((hloopPub_ct hO hsel hc hV hsp hFa hFb hadda haddb (by omega_using [hst])
    (z₀ := 2 * hHi B K.w st nc (st - 1 + 1)) (by omega_using [hnc2]) (by omega_using [])).mono
      (fun a b ⟨_, ia, ib⟩ => ⟨ia, ib⟩) (fun _ _ h => h)) ?_
  rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []]
  exact hroundsPub_ct hO hsel hc hV hsp hFa hFb hadda haddb hdbla hdblb (by omega_using [hnc2]) (st - 1)
    (by omega_using [hst])

end VG.Proof.Weierstrass.AArch64
