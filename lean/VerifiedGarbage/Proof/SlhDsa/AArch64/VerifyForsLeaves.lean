module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsLane
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64, `forsPk`: a group's leaves

The state of a group at a height (`GS`), and the group's leaves
(`forsLeaves_ok`): each lane's message the `F` of its tree's private key
value, its fields those of its leaf.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.ForsPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt shake256)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.SlhDsa.AArch64.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame)
open VG.Proof.MlKem.AArch64 (Only Keep)

variable {p : Params}

/-- A group from `t₀` at height `z`, from the group's start `u₀`: each lane's
node `X k`, its index `⌊L / 2^z⌋`. -/
structure GS (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ z : Nat)
    (X : Nat → List Byte) (u₀ t : State) : Prop where
  fk : FK p σ S sig pk a I t
  x22 : t.gpr .x22 = BitVec.ofNat 64 t₀
  lanes : ∀ k' < 4, Lane p S (σ.gpr .x2).toNat z (lOf p I t₀ k' / 2 ^ z) (X k') t k'
  frame : Frame (gwL p S σ.sp) u₀.mem t.mem

/-- The fields of the lanes `A` past a call of `thash4` on them. -/
theorem fld_acall (hF : FP p) {m m' : Mem} {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hf : Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA sp) m m') {j : Nat} (hj : j < 4) :
    bytesAt m' (at' S (Layout.laneA j + p.n + 16)) 16 = bytesAt m (at' S (Layout.laneA j + p.n + 16)) 16 := by
  have hn := hF.n32
  refine bytesAt_frame hf (fun r hr => ?_) (by decide)
  simp only [Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨i, hi, rfl⟩ | rfl | rfl
  · simp only [laneA_eq, Layout.oA, Layout.strideA]
    exact disj_scr S (by omega) (by omega) (by omega)
  rotate_right
  · exact (hstk.sub_right (TreeBase.sub_scr S (by rw [laneA_eq]; omega))).symm
  · have := disj_scr (o := Layout.laneA j + p.n + 16) (l := 16) (o' := 0) (l' := workUsed) S
      (by rw [laneA_eq]; simp only [workUsed]; omega) (by rw [laneA_eq]; omega) (by simp only [workUsed]; omega)
    simpa using this

/-- The registers a loop over the lanes may change. -/
abbrev allR : List Reg := [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x24, .x25]

/-- `FK` past the steps of a loop over the lanes. -/
theorem FK.stable (hF : FP p) {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {u u' : State}
    (h : FK p σ S sig pk a I u) (o : Only [.x9, .x24, .x25] u u') : FK p σ S sig pk a I u' :=
  h.keep hF o.keep (by decide) (by decide) (by decide) (by decide) (by rw [o.mem]; exact Frame.refl _ _)

/-- After the leaves of the lanes below `j`. -/
structure LV (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ : Nat) (t : State)
    (j : Nat) (u : State) : Prop where
  fk : FK p σ S sig pk a I u
  keep : Keep allR t u
  frame : Frame (gwL p S σ.sp) t.mem u.mem
  lanes : ∀ k' < j, Lane p S (σ.gpr .x2).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') u k'

theorem LV.stable (hF : FP p) {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t₀ : Nat} {t : State} :
    Stable (LV p σ S sig pk a I t₀ t) := fun _ _ _ o h =>
  ⟨h.fk.stable hF o, (h.keep.trans o.keep).mono (by decide), by rw [o.mem]; exact h.frame, fun k' hk' =>
    ⟨by rw [o.mem]; exact (h.lanes k' hk').fld, by rw [o.mem]; exact (h.lanes k' hk').msg⟩⟩

theorem leafStep (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) {t : State} (j : Nat) (hj : j < 4)
    (u : State) (h : LV p σ S sig pk a I t₀ t j u) (hr : LaneRegs S t₀ j u) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.leafLane p)) u fun u' =>
      LV p σ S sig pk a I t₀ t (j + 1) u' ∧ LaneRegs S t₀ j u' ∧ u'.gpr .x22 = u.gpr .x22 := by
  have hn32 := hF.n32
  refine leafLane_ok hF c hIa hj ht₀ h.fk hr fun u' k₁ f₁ l₁ =>
    ⟨⟨?_, (h.keep.trans k₁).mono (by decide), ?_, fun i hi => ?_⟩, ⟨by rw [k₁.get .x24, hr.x24],
      by rw [k₁.get .x25, hr.x25]⟩, k₁.get .x22⟩
  · exact h.fk.keep hF k₁ (by decide) (by decide) (by decide) (by decide)
      (f₁.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact tailA_gw S _ hj)
  · exact h.frame.trans (f₁.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  · by_cases e : i = j
    · subst e; exact l₁
    · exact (h.lanes i (by omega)).keep hn32 (by omega) hj e f₁

theorem leavesBlock_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) {t : State}
    (hK : FK p σ S sig pk a I t) (h22 : t.gpr .x22 = BitVec.ofNat 64 t₀) :
    WP isa (Impl.SlhDsa.AArch64.Verify.overLanes (.block (Impl.SlhDsa.AArch64.Verify.leafLane p))) t
      (LV p σ S sig pk a I t₀ t 4) :=
  overLanes_ok (by have := hF.k; omega) (LV.stable hF) (leafStep hF c hIa ht₀) hK.x19 h22
    ⟨hK, Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega)⟩

theorem forsLeaves_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (ht : f.t4 = T.code) {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) {t : State} (hK : FK p σ S sig pk a I t)
    (h22 : t.gpr .x22 = BitVec.ofNat 64 t₀) :
    WP isa (Impl.SlhDsa.AArch64.Verify.forsLeaves p f) t fun t' =>
      GS p σ S sig pk a I t₀ 0 (fun k' => F p pk (adrsOf a 3 (σ.gpr .x2).toNat 0 (lOf p I t₀ k'))
        (skOf p σ.mem sig t₀ k')) t t' ∧ t'.gpr .x23 = t.gpr .x23 := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  unfold Impl.SlhDsa.AArch64.Verify.forsLeaves
  refine WP.seq (WP.mono (leavesBlock_ok hF c hIa ht₀ hK h22) fun u ⟨hu, ku, fu, lu⟩ => ?_)
  rw [ht]
  refine acall_ok hF.sz T f.t4name (len := 2 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenF hu.x19
    (by rw [hu.wr]; exact c.scr) c.fit hu.spLe hu.stkS fun u' hc => ⟨⟨hu.acall hF hc, by rw [hc.cs _ (by decide) (by decide),
      ku.get .x22, h22], fun k' hk' => ⟨?_, ?_⟩, fu.trans (by rw [← hu.sp]; exact hc.frame.sub (t4ch_gw hF S _))⟩, ?_⟩
  · rw [fld_acall hF hu.stkS hc.frame hk', (lu k' hk').fld, Nat.pow_zero, Nat.div_one]
  · rw [hc.out (hu.env.tabAt (o := Layout.oA) (.inl rfl)) k' hk', hu.env.seedA 0 (by decide), show 2 * p.n + 32 = p.n + 32 + p.n by omega,
      lane_msg hu.env hk' (lu k' hk').fld (lu k' hk').msg]
    rw [← hF.sz.fok.tw.F _ _ _ hu.env.pk_len (VG.Proof.SlhDsa.adrsOf_length hu.env.a16_len _ _ _ _)]
    simp only [adrsOf, ufld, List.append_assoc]
  · rw [hc.cs _ (by decide) (by decide), ku.get .x23]

end VG.Proof.SlhDsa.AArch64.ForsPk
