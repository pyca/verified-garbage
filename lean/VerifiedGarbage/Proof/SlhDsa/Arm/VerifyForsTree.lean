module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsBase
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `forsPk`: a tree

A tree `t` of `forsPk` (`Impl.SlhDsa.Arm.Verify.forsTree`): its leaf, the
`F` of its private key value (`forsLeaf_ok`), then its heights, each an `H`
of the node and the authentication path's node in the order the index's bit
says (`forsUp_ok`), then its root to lane 0 of `B` (`tail_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout setField setFieldR copyWords)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase

variable {p : Params}

/-- At height `z` of tree `t`: the node in lane 0 of `A`'s message, its
address's type and key pair, the node's index in `r9`. -/
structure HI (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (t z : Nat) (u : State) : Prop where
  ti : TI p σ pk a I t u
  lt : t < p.k
  za : z ≤ p.a
  r9 : u.gpr .r9 = BitVec.ofNat 32 (leafNum p I t / 2 ^ z)
  f16 : bytesAt u.mem (at' (σ.gpr .r0) (fA p 16)) 4 = toByte 3 4
  f20 : bytesAt u.mem (at' (σ.gpr .r0) (fA p 20)) 4 = toByte (σ.gpr .r2).toNat 4
  nd : bytesAt u.mem (at' (σ.gpr .r0) (mA p)) p.n = node p σ pk a I t z

theorem leafNum_lt (hP : VP p) {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t : Nat} (ht : t < p.k) :
    leafNum p I t < 2 ^ 32 := by
  have := hIa t ht
  have h1 : (t + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at h1
  have := hP.ka
  simp only [leafNum]; omega

/-- The leaf of tree `t`. -/
theorem forsLeaf_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) {t : Nat} (ht : t < p.k) {u : State} (hu : TI p σ pk a I t u) :
    WP isa (Impl.SlhDsa.Arm.Verify.forsLeaf p f) u (HI p σ pk a I t 0) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hk := hP.k
  have hfit := c.fit
  have hL := leafNum_lt hP hIa ht
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hr4 := hu.fb.r4
  have hwr : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.fb.wr]; exact c.scr
  unfold Impl.SlhDsa.Arm.Verify.forsLeaf
  refine WP.seq ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append, adrsA_eq, msgA_eq]
  refine wp_dp (op := .add) (eval_lsl (by decide)) fun u₁ v₁ => ?_
  have e1 : u₁.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 (4 * t) := by
    rw [v₁.gpr]; simp only [dpAp]
    rw [hr4, hu.r7, shl_val, toNat32 (by omega), Nat.mul_comm]
  have hS1 : (σ.gpr .r0).toNat + 4 * t < 2 ^ 32 := by omega
  refine wp_ldr' (by decide) (by rw [e1, toNat_add32 hS1]; lay)
    (by rw [e1, at'_shift hS1, v₁.rd, v₁.wr]; exact in_scr' hwr (by lay))
    fun u₂ v₂ => ?_
  have e2 : u₂.gpr .r9 = BitVec.ofNat 32 (I t) := by
    rw [v₂.gpr, e1, at'_shift hS1, v₁.mem, Nat.add_comm]; exact hu.fb.fidx t ht
  refine wp_dp (op := .add) (eval_reg _ _) fun u₃ v₃ => ?_
  have e3 : u₃.gpr .r9 = BitVec.ofNat 32 (leafNum p I t) := by
    rw [v₃.gpr]; simp only [dpAp]
    rw [e2, v₂.other _ (by decide), v₁.other _ (by decide), hu.r10, ← BitVec.ofNat_add, leafNum, Nat.add_comm]
  have g3 : ∀ r, r ≠ .r0 → r ≠ .r9 → u₃.gpr r = u.gpr r := fun r h0 h9 => by
    rw [v₃.other _ h9, v₂.other _ h9, v₁.other _ h0]
  have k3 : Keep u u₃ := (upd_keep v₁).trans ((upd_keep v₂).trans (upd_keep v₃))
  have m3 : u₃.mem = u.mem := by rw [v₃.mem, v₂.mem, v₁.mem]
  have r4₃ : u₃.gpr .r4 = σ.gpr .r0 := by rw [g3 _ (by decide) (by decide), hr4]
  have hw3 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₃.wr := by rw [k3.wr]; exact hwr
  refine setField_ok (by decide) (by lay) (by decide)
    (by rw [r4₃]; lay)
    (by rw [r4₃]; exact in_scr hw3 (by lay)) fun u₄ v₄ => ?_
  rw [r4₃] at v₄
  have r4₄ : u₄.gpr .r4 = σ.gpr .r0 := by rw [v₄.gpr _ (by decide), r4₃]
  refine setFieldR_ok (by decide) (by lay)
    (by rw [r4₄]; lay)
    (by rw [r4₄, v₄.keep.wr]; exact in_scr hw3 (by lay)) fun u₅ v₅ => ?_
  rw [r4₄, v₄.gpr _ (by decide), g3 _ (by decide) (by decide), hu.fb.r5] at v₅
  have r4₅ : u₅.gpr .r4 = σ.gpr .r0 := by rw [v₅.gpr _ (by decide), r4₄]
  refine setField_ok (by decide) (by lay) (by decide)
    (by rw [r4₅]; lay)
    (by rw [r4₅, v₅.keep.wr, v₄.keep.wr]; exact in_scr hw3 (by lay))
    fun u₆ v₆ => ?_
  rw [r4₅] at v₆
  have r4₆ : u₆.gpr .r4 = σ.gpr .r0 := by rw [v₆.gpr _ (by decide), r4₅]
  refine setFieldR_ok (by decide) (by lay)
    (by rw [r4₆]; lay)
    (by rw [r4₆, v₆.keep.wr, v₅.keep.wr, v₄.keep.wr]; exact in_scr hw3 (by lay))
    fun u₇ v₇ => ?_
  rw [r4₆, v₆.gpr _ (by decide), v₅.gpr _ (by decide), v₄.gpr _ (by decide), e3, toNat32 hL] at v₇
  have r4₇ : u₇.gpr .r4 = σ.gpr .r0 := by rw [v₇.gpr _ (by decide), r4₆]
  have k7 : Keep u u₇ := k3.trans (v₄.keep.trans (v₅.keep.trans (v₆.keep.trans v₇.keep)))
  have g7 : ∀ r, r ≠ .r0 → r ≠ .r9 → r ≠ .r12 → u₇.gpr r = u.gpr r := fun r h0 h9 h12 => by
    rw [v₇.gpr _ h12, v₆.gpr _ h12, v₅.gpr _ h12, v₄.gpr _ h12, g3 _ h0 h9]
  have r6₇ : u₇.gpr .r6 = σ.gpr .r1 + BitVec.ofNat 32 (t * (p.a + 1) * p.n) := by
    rw [g7 _ (by decide) (by decide) (by decide), hu.r6]
  have hsl := c.sig_fit
  have hts : t * (p.a + 1) * p.n + p.n ≤ p.forsSigLen := by
    have : (t * (p.a + 1) + 1) * p.n ≤ p.k * (1 + p.a) * p.n := Nat.mul_le_mul_right _ (by
      rw [Nat.add_comm 1 p.a]; have := Nat.mul_le_mul_right (p.a + 1) (show t + 1 ≤ p.k by omega)
      rw [Nat.succ_mul] at this; omega)
    simp only [Params.forsSigLen]; rw [Nat.succ_mul] at this; exact this
  have hG : (σ.gpr .r1).toNat + t * (p.a + 1) * p.n < 2 ^ 32 := by omega
  have esrc : at' (u₇.gpr .r6) 0 = sigAt p σ t 0 := by
    rw [r6₇, at'_shift hG]; simp only [sigAt, Nat.add_zero]
  refine WP.mono (copyWords_ok (t := .r4) (sr := .r6) (d₁ := 0) (d₂ := mA p) (w := p.n / 4) (by decide) (by decide)
    (by omega) (by lay)
    (by rw [r6₇, toNat_add32 hG]; omega) (by rw [r4₇]; lay)
    (by rw [esrc, k7.rd, k7.wr, hu.fb.rd]
        exact ⟨_, List.mem_append_left _ c.sig_rd, Offset.contains_base _ (by rw [Nat.add_zero]; omega) (by rw [Nat.add_zero]; omega)⟩)
    (by rw [r4₇, k7.wr]; exact in_scr hwr (by lay))
    (by
      rw [r4₇, esrc]
      have hd := c.reg.rd_scr _ List.mem_cons_self
      exact (hd.symm.sub_left (by rw [← at0]; exact sub_scr _ (Nat.zero_le _) (by lay))).sub_right
        (Offset.sub_base _ (by rw [Nat.add_zero]; omega)))) fun u₈ v₈ => ?_
  have r4₈ : u₈.gpr .r4 = σ.gpr .r0 := by rw [v₈.gpr _ (by decide) (by decide), r4₇]
  rw [r4₇, esrc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn4)] at v₈
  have hw8 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₈.wr := by rw [v₈.keep.wr, k7.wr]; exact hwr
  -- what the block wrote
  have fW7 : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16 + p.n⟩] u.mem u₇.mem := by
    have f4 := frame_widen (y := fA p 16) (L := 16 + p.n) v₄.frame (by lay) (by lay)
    have f5 := frame_widen (y := fA p 16) (L := 16 + p.n) v₅.frame (by lay) (by lay)
    have f6 := frame_widen (y := fA p 16) (L := 16 + p.n) v₆.frame (by lay) (by lay)
    have f7 := frame_widen (y := fA p 16) (L := 16 + p.n) v₇.frame (by lay) (by lay)
    rw [m3] at f4
    exact f4.trans (f5.trans (f6.trans f7))
  have fW : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16 + p.n⟩] u.mem u₈.mem :=
    fW7.trans (frame_widen (y := fA p 16) (L := 16 + p.n) v₈.frame (by lay) (by lay))
  have b16 : bytesAt u₈.mem (at' (σ.gpr .r0) (fA p 16)) 4 = toByte 3 4 := by
    rw [keepB v₈.frame (by lay) (by lay) (by lay), keepB v₇.frame (by lay) (by lay) (by lay),
      keepB v₆.frame (by lay) (by lay) (by lay), keepB v₅.frame (by lay) (by lay) (by lay), v₄.bytes]
  have b20 : bytesAt u₈.mem (at' (σ.gpr .r0) (fA p 20)) 4 = toByte (σ.gpr .r2).toNat 4 := by
    rw [keepB v₈.frame (by lay) (by lay) (by lay), keepB v₇.frame (by lay) (by lay) (by lay),
      keepB v₆.frame (by lay) (by lay) (by lay), v₅.bytes]
  have b24 : bytesAt u₈.mem (at' (σ.gpr .r0) (fA p 24)) 4 = toByte 0 4 := by
    rw [keepB v₈.frame (by lay) (by lay) (by lay), keepB v₇.frame (by lay) (by lay) (by lay), v₆.bytes]
  have b28 : bytesAt u₈.mem (at' (σ.gpr .r0) (fA p 28)) 4 = toByte (leafNum p I t) 4 := by
    rw [keepB v₈.frame (by lay) (by lay) (by lay), v₇.bytes]
  have hsd : Region.Disjoint ⟨sigAt p σ t 0, p.n⟩ ⟨at' (σ.gpr .r0) (fA p 16), 16 + p.n⟩ := by
    have hd := c.reg.rd_scr _ List.mem_cons_self
    exact (hd.sub_left (Offset.sub_base _ (by rw [Nat.add_zero]; omega))).sub_right
      (by rw [← at0]; exact sub_scr _ (Nat.zero_le _) (by lay))
  have bm : bytesAt u₈.mem (at' (σ.gpr .r0) (mA p)) p.n = bytesAt σ.mem (sigAt p σ t 0) p.n := by
    rw [bytesAt_ext v₈.bytes, bytesAt_keep fW7 (fun r hr => by rw [List.mem_singleton.mp hr]; exact hsd) (by omega),
      sigAt, Nat.add_zero, sig_keep hP c hu.fb.frame hts]
  have g8 : ∀ r, r ≠ .r0 → r ≠ .r9 → r ≠ .r12 → u₈.gpr r = u.gpr r := fun r h0 h9 h12 => by
    rw [v₈.gpr _ h12 h12, g7 _ h0 h9 h12]
  have inW : ∀ r ∈ [(⟨at' (σ.gpr .r0) (fA p 16), 16 + p.n⟩ : Region)], InCh p (σ.gpr .r0) r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by lay) (by lay)
  have ti8 : TI p σ pk a I t u₈ := hu.mono hP (by rw [v₈.keep.sp, k7.sp]) (by rw [v₈.keep.rd, k7.rd])
    (by rw [v₈.keep.wr, k7.wr]) (fun r hr => g8 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) fW inW
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by lay)) (by lay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by lay)) (by lay) (by lay))
  have r9₈ : u₈.gpr .r9 = BitVec.ofNat 32 (leafNum p I t) := by
    rw [v₈.gpr _ (by decide) (by decide), v₇.gpr _ (by decide), v₆.gpr _ (by decide), v₅.gpr _ (by decide),
      v₄.gpr _ (by decide), e3]
  have hlen : (2 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  rw [ht4]
  refine tcall_wp (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32) (by lay) (by lay) (by omega) hlen
    (by lay) (by lay) hP.fam.lenF hfit T f.t4name r4₈ hw8 fun w hrd hwr hsp hpres hfr hout => ?_
  have hLA : Layout.oA = Layout.laneA 0 := rfl
  rw [hLA] at hout hfr
  have tdisj : ∀ x l, Layout.laneA 0 + p.n + 16 ≤ x → x + l ≤ Layout.laneA 0 + p.n + 32 →
      ∀ r ∈ tch p.n (σ.gpr .r0) (Layout.laneA 0) Layout.strideA, Region.Disjoint ⟨at' (σ.gpr .r0) x, l⟩ r :=
    fun x l h₁ h₂ => tch_disj _ (by lay) (by lay) (by lay) (by lay) fun k hk => .inl (by lay)
  refine ⟨ti8.mono hP hsp hrd hwr (fun r hr => hpres r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) hfr (inCh_tchA hP _)
      (tch_low _ (by lay) (by lay) (by lay))
      (tch_disj _ (by lay) (by lay) (by lay) (by lay) fun k hk => .inr (by lay)),
    ht, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · rw [hpres _ (by decide) (by decide), r9₈, Nat.pow_zero, Nat.div_one]
  · rw [bytesAt_keep hfr (tdisj _ _ (by lay) (by lay)) (by omega), b16]
  · rw [bytesAt_keep hfr (tdisj _ _ (by lay) (by lay)) (by omega), b20]
  · have e₁ := ti8.fb.env.seedA 0 (by decide)
    have e₂ := ti8.fb.env.adrsA 0 (by decide)
    rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega, lane_msg e₁ e₂ b16 b20 b24 b28, bm,
      e₁, hP.fam.tw.F _ _ _ (env_pk_len ti8.fb.env) (Proof.SlhDsa.adrsOf_length (env_a_len ti8.fb.env) _ _ _ _)]
      at hout
    exact hout

end VG.Proof.SlhDsa.Arm.VerifyFors
