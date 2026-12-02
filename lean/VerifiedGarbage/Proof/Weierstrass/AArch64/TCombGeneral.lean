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

/-- `A = A + E` by the complete addition into `D`, then copied. -/
theorem generalSumCore_ok {K : CombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : CombLay K size)
    (hA : CombA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.A K.E, wordsVal s.mem base x K.M.n < C.p)
    (hApart : RcbApart { K.S with b3 := K.neg } K.A K.E K.D) :
    WP isa (.seq (fprogB K.M (rcb { K.S with b3 := K.neg } K.A K.E K.D) true) (.block (copyPt K.M.n K.A K.D))) s
      fun s' => s'.gpr .x30 = s.gpr .x30 ∧ GeneralSumPost K C (tmv C K.M.n base s K.neg) base size s s' := by
  have hn := hs.nowrap
  obtain hR : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.A K.E, x ∈ combSlots K := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> comb_mem
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K) (rcbR { K.S with b3 := K.neg } K.A K.E) (tmv C K.M.n base s) s :=
    ⟨hs, hM, hR, hlt, fun _ _ => rfl⟩
  obtain hSl : ∀ x ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.A K.E, x ∈ combSlots K := by
    intro x hx
    simp only [rcbW, rcbR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> comb_mem
  obtain W := rcb_ok (share := true) hL.lay hA.al hp hApart hSl (hA.low hSl) hI (fun x hx => hx)
  refine WP.seq (WP.mono W fun s₁ h₁ => ?_)
  obtain ⟨k₁, I₁, v₁, _⟩ := h₁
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
  obtain hDx : K.D.x ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.A K.E := by simp [rcbW]
  obtain hDy : K.D.y ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.A K.E := by simp [rcbW]
  obtain hDz : K.D.z ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.A K.E := by simp [rcbW]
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
  have c1 : ∀ r ∈ [Reg.x1], r ∈ clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
  obtain kA : KeepRegs (clob K.M.n) s s₄ := (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : KeepRegs (clob K.M.n) s s₁).trans
    ((k₂.mono c1).trans ((k₃.mono c1).trans (k₄.mono c1)))
  refine ⟨kA.gpr _ (fun h => absurd (mem_clobAll h) (by decide)), hs₃.of_keepRegs k₄ (by decide),
    kA.mono fun _ h => List.mem_cons_of_mem _ h, ?_, ?_, ?_⟩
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


/-- The addition's slots are apart, with `3b` in the negation scratch. -/
theorem generalApart {K : CombCfg} {size : Nat} (hL : CombLay K size) :
    RcbApart { K.S with b3 := K.neg } K.A K.E K.D := by
  refine ⟨hL.add.nodup, ?_⟩
  intro x hx
  simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hL.add.apart _ (by simp [rcbR])
  · have hnd := hL.nodup
    simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    grind
  all_goals exact hL.add.apart _ (by simp [rcbR])

/-- Code that adds `E` to `A` as `generalSumCore_ok` says, with the numbers it
reads in slots. -/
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


/-! # General-curve fixed-base comb: loop correctness and frame -/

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

/-! ## The loop -/

/-- An iteration. -/
theorem generalStep_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hA : CombA K.toComb) (hC : Law C)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {j : Nat} {s : State} (hj : 1 ≤ j) (hjn : j ≤ K.J)
    (hI : TCombInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s j)
    (hn8 : K.M.n ≤ 8) (hxy : K.E.y = K.E.x + 8 * K.M.n)
    {sum : Prog isa} (hsum : GeneralSumOk K.toComb C size sum) :
    WP isa (K.generalStep b3 sum) s fun s' =>
      TCombInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s' (j - 1) ∧
        s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have hn := hI.scr.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hn4 := hL.n8
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hmoW := combW_mo hL.comb hI.mod
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  refine WP.of_syms ?_
  unfold TCombCfg.generalStep
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (decCounter_ok s hj (by omega_using [hjn, hJ]) hI.x19) fun s₁ h₁ sy₁ => ?_
  obtain ⟨b₁, k₁⟩ := h₁
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  obtain hM₁ : ModOkA K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ t < K.w * K.J, s₁.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hzW := tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb])
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal hzW (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁]; exact hI.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.rd, k₁.wr]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono (tentrySel_ok hL hA hC hV hpn hs₁ hM₁ (i := j - 1) (by omega_using [hjn, hJ]) b₁ hbits₁ hz hT hTM hF.out
    (selectL_ok K hn8 hxy) fun s₃ E₃ => ?_) fun _ h => WP.seq h
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]
    exact E₃.unch.mono fun w hw => hEW w hw
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hM₃ : ModOkA K.M size C.p s₃.mem base := hI.mod.unch U₁₃ hmoW hn
  -- What `A` and the read-only slots hold at `s₃`.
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
        (by have := hle x (combWs_slots _ x hxs); omega_using [hn, this]), hm₁]
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by
      have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hlt₃ : ∀ x ∈ rcbR K.toComb.S K.toComb.A K.toComb.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false, TCombCfg.toComb] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  unfold TCombCfg.generalSum
  refine WP.mono (generalSum_ok hL.comb hA hpn hb hsum E₃.scr hM₃ hlt₃) fun s₄ S₄ => ?_
  dsimp only [TCombCfg.toComb] at S₄
  obtain ta : tmv C K.M.n base s₃ K.S.a = Fin.ofNat C.p C.a := by
    show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
  obtain hRA : Rep C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (mul (combEW K.w k K.J j) (G C)) := by
    obtain ex : tmv C K.M.n base s₃ K.A.x = tmv C K.M.n base s K.A.x := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    obtain ey : tmv C K.M.n base s₃ K.A.y = tmv C K.M.n base s K.A.y := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    obtain ez : tmv C K.M.n base s₃ K.A.z = tmv C K.M.n base s K.A.z := by
      show toM _ _ _ = toM _ _ _; rw [hAx _ (by simp)]
    rw [ex, ey, ez]; exact hI.rep
  have hS := S₄.val
  rw [ta, hbm] at hS
  obtain hP := hC.onCurve_mul hG (combEW K.w k K.J j)
  obtain hQ : onCurve C (signedPtW C K.w k (j - 1)) = true := by
    unfold signedPtW combPtW
    split
    · exact hC.onCurve_mul hG _
    · exact onCurve_negPt (hC.onCurve_mul hG _)
  obtain hR := hC.add hP hQ hRA E₃.rep hS.symm
  obtain hadd := combW_add hC hG (w := K.w) (k := k) (J := K.J) (j := j - 1) (by omega_using [hjn, hJ])
  rw [Nat.sub_add_cancel hj] at hadd
  have hsp : signedPtW C K.w k (j - 1) = (if 2 ^ (K.w - 1) ≤ combWin K.w k (j - 1) then
      combPtW C K.w (j - 1) (combWin K.w k (j - 1) - 2 ^ (K.w - 1))
      else negPt (combPtW C K.w (j - 1) (2 ^ (K.w - 1) - combWin K.w k (j - 1)))) := rfl
  rw [hsp, hadd] at hR
  obtain hx₄ : s₄.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
    rw [S₄.keep.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _)), E₃.x19, b₁]
  obtain U₄ : Unch base (combW K.toComb) s.mem s₄.mem := (U₁₃.trans S₄.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw <;> exact hw
  intro sy₄
  refine ⟨⟨S₄.scr, hx₄, ?_, (U₃.trans S₄.unch).mono fun w hw => ?_,
    hM₃.unch S₄.unch (combW_mo hL.comb hM₃) hn, S₄.lt, hR, fun t ht => ?_, ?_,
    by rw [sy₄]; exact hI.tsym⟩, hx₄⟩
  · refine (((hI.keep.trans ((Keeps.regs k₁).mono ?_)).trans E₃.keep).trans
      (S₄.keep.mono fun r hr => (List.mem_cons.mp hr).elim (fun h => by subst h; simp [tcombClob]) fun hr => ?_))
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])
    · exact combClob_tcombClob _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ hr)))
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  · have hb := hL.bits
    obtain hz : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
    rw [U₄.byte (combW_bits hL ht) (by omega_using [hb, hz, ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [S₄.keep.rd, S₄.keep.wr, E₃.keep.rd, E₃.keep.wr, k₁.rd, k₁.wr])
      U₄ (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out


/-- `[k]G` into `A`, for `k < 2^kbytes` whose bits are the table at `K.bits`;
only `tcombClob` and `tcombW` change. -/
theorem generalComb_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hA : CombA K.toComb) (hC : Law C)
    (b3 : Nat) (hb : b3 < C.p) (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hn8 : K.M.n ≤ 8) (hxy : K.E.y = K.E.x + 8 * K.M.n)
    {sum : Prog isa} (hsum : GeneralSumOk K.toComb C size sum) :
    WP isa (K.generalComb b3 sum) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
      ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (mul k (G C)) := by
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  obtain hk : k < 2 ^ (K.w * K.J) :=
    Nat.lt_of_lt_of_le hF.k_lt (Nat.pow_le_pow_right (by decide) hL.kbytes)
  unfold TCombCfg.generalComb
  refine WP.seq (WP.mono (tcomb_init_ok hL hA hV hpn hs hM hF) fun s₆ I₆ => ?_)

  exact countLoop_ok (Inv := fun j s' =>
      TCombInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s s' j) (n := K.J)
    (by omega_using [hJ]) (fun j s' h1 h2 hi => generalStep_ok hL hA hC b3 hb hbm hG hV hpn hF h1 h2 hi hn8 hxy hsum)
    (fun s' hi => ⟨hi.keep, hi.unch, hi.mod, hi.lt, by rw [← combEW_zero hk]; exact hi.rep⟩)
    hJ.1 I₆

end VG.Proof.Weierstrass.AArch64
