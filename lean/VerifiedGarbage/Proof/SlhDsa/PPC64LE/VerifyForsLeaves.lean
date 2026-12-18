module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsLane
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: a group's leaves

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsLeaves.lean`). The state of a
group at a height (`GS`), and the group's leaves (`forsLeaves_ok`): each
lane's message the `F` of its tree's private key value, its fields those of
its leaf.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame)

variable {p : Params}

/-- A group from `t₀` at height `z`, from the group's start `u₀`: each lane's
node `X k`, its index `⌊L / 2^z⌋`. -/
structure GS (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ z : Nat)
    (X : Nat → List Byte) (u₀ t : State) : Prop where
  fk : FK p σ S sig pk a I t
  r22 : t.gpr .r22 = BitVec.ofNat 64 t₀
  lanes : ∀ k' < 4, Lane p S (σ.gpr .r5).toNat z (lOf p I t₀ k' / 2 ^ z) (X k') t k'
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

/-- The registers the leaves' block may change. -/
abbrev allR : List Reg := [.r6, .r7, .r8, .r9, .r10, .r11, .r12, .r24, .r25, .r26, .r27]

theorem laneRegs_allR : ∀ j < 4, ∀ r ∈ laneRegs j, r ∈ allR := by decide

theorem idx_notin : ∀ k' < 4, ∀ j < 4, k' ≠ j → idxReg k' ∉ laneRegs j := by decide

theorem fBR_lane : ∀ j < 4, ∀ r ∈ fBR, r ∉ laneRegs j := by decide

theorem leavesBlock_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {t : State}
    (hK : FK p σ S sig pk a I t) (h22 : t.gpr .r22 = BitVec.ofNat 64 t₀) :
    WP isa (.block ((List.range 4).flatMap (leafL p))) t fun u => FK p σ S sig pk a I u ∧ Keep allR t u ∧
      Frame (gwL p S σ.sp) t.mem u.mem ∧
      ∀ k' < 4, Lane p S (σ.gpr .r5).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') u k' := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  let P : Nat → State → Prop := fun j u => FK p σ S sig pk a I u ∧ Keep allR t u ∧ Frame (gwL p S σ.sp) t.mem u.mem ∧
    ∀ k' < j, Lane p S (σ.gpr .r5).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') u k'
  rw [← List.append_nil (List.flatMap _ _)]
  refine wp_flatRange (f := leafL p) (P := P) 4 ⟨hK, Rest.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega)⟩
    (fun j hj u is' ⟨hu, ku, fu, lu⟩ k' => ?_) fun u h => WP.block_nil h
  · refine leafLane_ok hF c hIa hj ht₀ hu (by rw [ku.vg .r22, h22]) fun u' k₁ f₁ l₁ => k' u' ⟨?_, ?_, ?_, ?_⟩
    · exact hu.keep hF k₁ (fBR_lane j hj)
        (f₁.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact tailA_gw S _ hj)
    · exact (ku.trans (k₁.mono (laneRegs_allR j hj)))
    · exact fu.trans (f₁.mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
    · intro i hi
      by_cases e : i = j
      · subst e; exact l₁
      · exact (lu i (by omega)).keep hn32 (by omega) hj e (k₁.gpr _ (idx_notin i (by omega) j hj e)) f₁

theorem forsLeaves_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (ht : f.t4 = T.code) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {t : State} (hK : FK p σ S sig pk a I t)
    (h22 : t.gpr .r22 = BitVec.ofNat 64 t₀) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsLeaves p f) t fun t' =>
      GS p σ S sig pk a I t₀ 0 (fun k' => F p pk (adrsOf a 3 (σ.gpr .r5).toNat 0 (lOf p I t₀ k'))
        (skOf p σ.mem sig t₀ k')) t t' ∧ t'.gpr .r23 = t.gpr .r23 := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  unfold Impl.SlhDsa.PPC64LE.Verify.forsLeaves
  refine WP.seq (WP.mono (leavesBlock_ok hF c hIa ht₀ hK h22) fun u ⟨hu, ku, fu, lu⟩ => ?_)
  rw [ht]
  refine acall_ok hF.sz T f.t4name (len := 2 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenF hu.r19
    (by rw [hu.wr]; exact c.scr) c.fit hu.spLe hu.stkS fun u' hc => ⟨⟨hu.acall hF hc, by rw [hc.cs _ (by decide),
      ku.vg .r22, h22], fun k' hk' => ⟨?_, ?_, ?_⟩, fu.trans (by rw [← hu.sp]; exact hc.frame.sub (t4ch_gw hF S _))⟩, ?_⟩
  · rw [hc.cs _ (idxReg_cs k' hk').1, (lu k' hk').idx, Nat.pow_zero, Nat.div_one]
  · rw [fld_acall hF hu.stkS hc.frame hk', (lu k' hk').fld, Nat.pow_zero, Nat.div_one]
  · rw [hc.outA (hu.env.tabAt (o := Layout.oA) (.inl rfl)) hk', hu.env.seedA 0 (by decide), show 2 * p.n + 32 = p.n + 32 + p.n by omega,
      lane_msg hu.env hk' (lu k' hk').fld (lu k' hk').msg]
    rw [← hF.sz.fok.tw.F _ _ _ hu.env.pk_len (VG.Proof.SlhDsa.adrsOf_length hu.env.a16_len _ _ _ _)]
    simp only [adrsOf, ufld, List.append_assoc]
  · rw [hc.cs _ (by decide), ku.vg .r23]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
