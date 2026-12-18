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
    (by lay) (by lay) hP.fam.lenF hfit T f.t4name r4₈ hw8 (ti8.fb.env.midAt (ti8.fb.env.seedA 0 (by decide))) fun w hrd hwr hsp hpres hfr hout => ?_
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


/-! ## A height -/

theorem zf_bit {x : Nat} (hx : x < 2 ^ 32) : ((BitVec.ofNat 32 x &&& 1) - 0 == 0) = decide (x % 2 = 0) := by
  have e : (BitVec.ofNat 32 x &&& 1).toNat = x % 2 := by
    rw [BitVec.toNat_and, toNat32 hx]; exact Nat.and_one_is_mod x
  rw [show (BitVec.ofNat 32 x &&& 1) - 0 = BitVec.ofNat 32 x &&& 1 from BitVec.sub_zero _]
  by_cases h : x % 2 = 0
  · simp only [h, decide_true, beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [e] at this; exact h this

theorem zf_eq {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 y == 0) = decide (x = y) := by
  rw [sub_beq_zero]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [toNat32 hx, toNat32 hy] at this; exact h this

/-- The message of height `z`: the node and the authentication path's node
`z`, in the order bit `z` of the leaf number says. -/
def upMsg (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (t z : Nat) : List Byte :=
  if leafNum p I t / 2 ^ z % 2 = 0 then node p σ pk a I t z ++ bytesAt σ.mem (sigAt p σ t (1 + z)) p.n
  else bytesAt σ.mem (sigAt p σ t (1 + z)) p.n ++ node p σ pk a I t z

/-- The first block of a height: the authentication path's node's address
to `r2`, and Z the index's bit's complement. -/
theorem up1_ok (hP : VP p) {σ : State} {pk a : List Byte} {I : Nat → Nat}
    (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t z : Nat} (hz : z < p.a) {u : State} (hu : HI p σ pk a I t z u)
    (h8 : u.gpr .r8 = BitVec.ofNat 32 z) :
    WP isa (.block (([Impl.SlhDsa.Arm.mov .r2 .r8] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r2 ++
      ([.dp .add .r2 .r2 (.reg .r6), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 p.n)),
        .dp .and .r0 .r9 (.imm 1), .cmp .r0 (.imm 0)] : List Instr))) u fun v =>
      (∀ r, r ≠ .r0 → r ≠ .r2 → v.gpr r = u.gpr r) ∧ v.mem = u.mem ∧ v.sp = u.sp ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
      v.gpr .r2 = σ.gpr .r1 + BitVec.ofNat 32 ((t * (p.a + 1) + (1 + z)) * p.n) ∧
      v.z = decide (leafNum p I t / 2 ^ z % 2 = 0) := by
  have hn := hP.n32
  have ha := hP.a
  have hk := hP.k
  have hL := leafNum_lt hP hIa hu.lt
  simp only [List.singleton_append]
  refine wp_movr fun u₁ v₁ => mulN_ok hP.nn fun u₂ v₂ => wp_addr fun u₃ v₃ => ?_
  refine wp_dp (op := .add) (eval_imm (by rcases hP.n with e | e <;> rw [e] <;> decide)) fun u₄ v₄ => ?_
  refine wp_dp (op := .and) (eval_imm (by decide)) fun u₅ v₅ => wp_cmp (eval_imm (by decide)) fun u₆ e₆ f₆ => ?_
  refine WP.block_nil ⟨fun r h0 h2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₆, v₅.other _ h0, v₄.other _ h2, v₃.other _ h2, v₂.other _ h2, v₁.other _ h2]
  · rw [f₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  · rw [f₆.sp, v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp]
  · rw [f₆.rd, v₅.rd, v₄.rd, v₃.rd, v₂.rd, v₁.rd]
  · rw [f₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]
  · have hsl : (t * (p.a + 1) + (1 + z)) * p.n < 2 ^ 32 := by
      have : t * (p.a + 1) + (1 + z) ≤ 33 * 15 := by
        have := Nat.mul_le_mul (show t ≤ 32 by have := hu.lt; omega) (show p.a + 1 ≤ 15 by omega); omega
      have := Nat.mul_le_mul this hn; omega
    rw [e₆, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₂.gpr, v₁.gpr, v₂.other _ (by decide), v₁.other _ (by decide),
      h8, hu.ti.r6, toNat32 (by omega)]
    simp only [dpAp]
    rw [BitVec.add_comm (BitVec.ofNat 32 (z * p.n)), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    congr 2
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  · rw [f₆.z, v₅.gpr]
    simp only [dpAp]
    rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), hu.r9]
    exact zf_bit (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)


/-- The bytes of piece `j < a + 1` of tree `t < k` are in the signature. -/
theorem sig_piece {t j : Nat} (ht : t < p.k) (hj : j ≤ p.a) :
    (t * (p.a + 1) + j) * p.n + p.n ≤ p.forsSigLen := by
  have h1 : t * (p.a + 1) + j + 1 ≤ p.k * (1 + p.a) := by
    have := Nat.mul_le_mul_right (p.a + 1) (show t + 1 ≤ p.k by omega)
    rw [Nat.succ_mul, Nat.add_comm 1 p.a] at *; omega
  have := Nat.mul_le_mul_right p.n h1
  simp only [Params.forsSigLen]; rw [Nat.succ_mul] at this; exact this

/-- The node and the authentication path's node to the message, in the order
the bit says (Z set if it is 0). -/
theorem up2_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat} {t z : Nat}
    (hz : z < p.a) (ht : t < p.k) {v : State} (h4 : v.gpr .r4 = σ.gpr .r0)
    (h2 : v.gpr .r2 = σ.gpr .r1 + BitVec.ofNat 32 ((t * (p.a + 1) + (1 + z)) * p.n))
    (hw : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ v.wr) (hrd : v.rd = σ.rd)
    (hnd : bytesAt v.mem (at' (σ.gpr .r0) (mA p)) p.n = node p σ pk a I t z)
    (hf : Frame (changes p (σ.gpr .r0)) σ.mem v.mem) (hzf : v.z = decide (leafNum p I t / 2 ^ z % 2 = 0)) :
    WP isa (.ite .eq (.block (copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p + p.n) .r2 0 (p.n / 4)))
      (.block (copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p + p.n) .r4 (Impl.SlhDsa.Arm.Verify.msgA p) (p.n / 4) ++
        copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p) .r2 0 (p.n / 4)))) v fun w =>
      (∀ r, r ≠ .r12 → w.gpr r = v.gpr r) ∧ Keep v w ∧
      Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem ∧
      bytesAt w.mem (at' (σ.gpr .r0) (mA p)) (2 * p.n) = upMsg p σ pk a I t z := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hfit := c.fit
  have hsl := c.sig_fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hpc := sig_piece ht (show 1 + z ≤ p.a by omega)
  have hG : (σ.gpr .r1).toNat + (t * (p.a + 1) + (1 + z)) * p.n < 2 ^ 32 := by omega
  have esrc : at' (v.gpr .r2) 0 = sigAt p σ t (1 + z) := by rw [h2, at'_shift hG, Nat.add_zero]; rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hsrc : InRegions (v.rd ++ v.wr) (at' (v.gpr .r2) 0) (4 * (p.n / 4)) := by
    rw [esrc, hrd, hw4]
    exact ⟨_, List.mem_append_left _ c.sig_rd, Offset.contains_base _ (by omega) (by omega)⟩
  have hsd : Region.Disjoint ⟨sigAt p σ t (1 + z), p.n⟩ ⟨State.addr (σ.gpr .r0), 65536⟩ :=
    (c.reg.rd_scr _ List.mem_cons_self).sub_left (Offset.sub_base _ (by omega))
  have auth : ∀ (m : Mem), Frame (changes p (σ.gpr .r0)) σ.mem m → ∀ (m' : Mem) (y l : Nat), y + l ≤ 65536 →
      Frame [⟨at' (σ.gpr .r0) y, l⟩] m m' →
      bytesAt m' (sigAt p σ t (1 + z)) p.n = bytesAt σ.mem (sigAt p σ t (1 + z)) p.n := fun m hm m' y l hyl hm' => by
    rw [bytesAt_keep hm' (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_of_scr hsd hyl) (by omega),
      sigAt, sig_keep hP c hm hpc]
  have dS : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p + p.n), p.n⟩ ⟨sigAt p σ t (1 + z), p.n⟩ :=
    (disj_of_scr hsd (by lay)).symm
  have dS' : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p), p.n⟩ ⟨sigAt p σ t (1 + z), p.n⟩ :=
    (disj_of_scr hsd (by lay)).symm
  have dM : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p + p.n), p.n⟩ ⟨at' (σ.gpr .r0) (mA p), p.n⟩ :=
    disj_scr _ (.inr (by lay)) (by lay) (by lay)
  have hr2 : (v.gpr .r2).toNat + 0 + 4 * (p.n / 4) ≤ 2 ^ 32 := by rw [h2, toNat_add32 hG]; omega
  simp only [msgA_eq]
  refine WP.ite v.z (eval_eq v) (fun hb => ?_) (fun hb => ?_)
  · rw [hb] at hzf
    have hbit : leafNum p I t / 2 ^ z % 2 = 0 := of_decide_eq_true hzf.symm
    have c1 := copyWords_ok (s := v) (t := .r4) (sr := .r2) (d₁ := 0) (d₂ := mA p + p.n) (w := p.n / 4)
      (by decide) (by decide) (by omega) (by lay) hr2 (by rw [h4]; lay) hsrc
      (by rw [h4, hw4]; exact in_scr hw (by lay)) (by rw [h4, esrc, hw4]; exact dS)
    refine WP.mono c1 fun w hc => ?_
    rw [h4, esrc, hw4] at hc
    have fw : Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem := frame_widen hc.frame (by lay) (by lay)
    refine ⟨fun r h => hc.gpr r h h, hc.keep, fw, ?_⟩
    rw [Nat.two_mul, bytesAt_add, ← at'_add, keepB hc.frame (by lay) (by lay) (by lay), hnd, bytesAt_ext hc.bytes,
      auth v.mem hf v.mem 0 0 (by omega) (Frame.refl _ _)]
    simp only [upMsg, hbit, ↓reduceIte]
  · rw [hb] at hzf
    have hbit : ¬ leafNum p I t / 2 ^ z % 2 = 0 := of_decide_eq_false hzf.symm
    have c1 := copyWords_ok (s := v) (t := .r4) (sr := .r4) (d₁ := mA p) (d₂ := mA p + p.n) (w := p.n / 4)
      (by decide) (by decide) (by lay) (by lay) (by rw [h4]; lay) (by rw [h4]; lay)
      (by rw [h4, hw4]; exact in_scr' hw (by lay)) (by rw [h4, hw4]; exact in_scr hw (by lay))
      (by rw [h4, hw4]; exact dM)
    refine WP.block_append (WP.mono c1 fun w₁ c₁ => ?_)
    rw [h4, hw4] at c₁
    have g₁ : w₁.gpr .r2 = v.gpr .r2 := c₁.gpr _ (by decide) (by decide)
    have g₄ : w₁.gpr .r4 = v.gpr .r4 := c₁.gpr _ (by decide) (by decide)
    have c2 := copyWords_ok (s := w₁) (t := .r4) (sr := .r2) (d₁ := 0) (d₂ := mA p) (w := p.n / 4)
      (by decide) (by decide) (by omega) (by lay) (by rw [g₁]; exact hr2) (by rw [g₄, h4]; lay)
      (by rw [g₁, c₁.keep.rd, c₁.keep.wr]; exact hsrc)
      (by rw [g₄, h4, hw4, c₁.keep.wr]; exact in_scr hw (by lay))
      (by rw [g₄, g₁, h4, esrc, hw4]; exact dS')
    refine WP.mono c2 fun w hc => ?_
    rw [g₄, g₁, h4, esrc, hw4] at hc
    have fw : Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem :=
      (frame_widen c₁.frame (by lay) (by lay)).trans (frame_widen hc.frame (by lay) (by lay))
    refine ⟨fun r h => by rw [hc.gpr r h h, c₁.gpr r h h], c₁.keep.trans hc.keep, fw, ?_⟩
    rw [Nat.two_mul, bytesAt_add, ← at'_add, bytesAt_ext hc.bytes, keepB hc.frame (by lay) (by lay) (by lay),
      bytesAt_ext c₁.bytes, hnd, auth v.mem hf w₁.mem (mA p + p.n) p.n (by lay) (frame_widen c₁.frame (by lay) (by lay))]
    simp only [upMsg, hbit, ↓reduceIte]


theorem ushr1 {x : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 x >>> 1 = BitVec.ofNat 32 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat32 hx, toNat32 (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- The address's height and index for height `z + 1`. -/
theorem up3_ok {S : BitVec 32} {v : State} {z L : Nat} (hL : L < 2 ^ 32) (hz : z < 15) (hn : p.n ≤ 32)
    (hfit : S.toNat + 65536 ≤ 2 ^ 32) (h4 : v.gpr .r4 = S) (h8 : v.gpr .r8 = BitVec.ofNat 32 z)
    (h9 : v.gpr .r9 = BitVec.ofNat 32 (L / 2 ^ z)) (hw : (⟨State.addr S, 65536⟩ : Region) ∈ v.wr) :
    WP isa (.block (([.mov .r9 (.shifted .r9 .lsr 1), .dp .add .r0 .r8 (.imm 1)] : List Instr) ++
      setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 24) .r0 ++ setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 28) .r9))
      v fun w => (∀ r, r ≠ .r0 → r ≠ .r9 → r ≠ .r12 → w.gpr r = v.gpr r) ∧
        w.gpr .r9 = BitVec.ofNat 32 (L / 2 ^ (z + 1)) ∧ Keep v w ∧ Frame [⟨at' S (fA p 24), 8⟩] v.mem w.mem ∧
        bytesAt w.mem (at' S (fA p 24)) 4 = toByte (z + 1) 4 ∧
        bytesAt w.mem (at' S (fA p 28)) 4 = toByte (L / 2 ^ (z + 1)) 4 := by
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hq : L / 2 ^ z < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  simp only [List.cons_append, List.append_assoc, adrsA_eq]
  refine wp_mov (eval_lsr (by decide)) fun v₁ u₁ => wp_dp (op := .add) (eval_imm (by decide)) fun v₂ u₂ => ?_
  have r4₂ : v₂.gpr .r4 = S := by rw [u₂.other _ (by decide), u₁.other _ (by decide), h4]
  have w₂ : (⟨State.addr S, 65536⟩ : Region) ∈ v₂.wr := by rw [u₂.wr, u₁.wr]; exact hw
  have e9 : v₂.gpr .r9 = BitVec.ofNat 32 (L / 2 ^ (z + 1)) := by
    rw [u₂.other _ (by decide), u₁.gpr, h9, ushr1 hq, Proof.SlhDsa.div_two_pow_succ]
  have e0 : v₂.gpr .r0 = BitVec.ofNat 32 (z + 1) := by
    rw [u₂.gpr, u₁.other _ (by decide), h8]; simp only [dpAp]; exact (BitVec.ofNat_add z 1).symm
  refine setFieldR_ok (by decide) (by lay) (by rw [r4₂]; lay) (by rw [r4₂]; exact in_scr w₂ (by lay))
    fun v₃ u₃ => ?_
  rw [r4₂, e0, toNat32 (by omega)] at u₃
  have r4₃ : v₃.gpr .r4 = S := by rw [u₃.gpr _ (by decide), r4₂]
  refine setFieldR_ok (by decide) (by lay) (by rw [r4₃]; lay) (by rw [r4₃, u₃.keep.wr]; exact in_scr w₂ (by lay))
    fun v₄ u₄ => WP.block_nil ?_
  rw [r4₃, u₃.gpr _ (by decide), e9, toNat32 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)] at u₄
  refine ⟨fun r h0 h9 h12 => by rw [u₄.gpr _ h12, u₃.gpr _ h12, u₂.other _ h0, u₁.other _ h9], ?_,
    (upd_keep u₁).trans ((upd_keep u₂).trans (u₃.keep.trans u₄.keep)), ?_, ?_, u₄.bytes⟩
  · rw [u₄.gpr _ (by decide), u₃.gpr _ (by decide), e9]
  · rw [← u₁.mem, ← u₂.mem]
    exact (frame_widen u₃.frame (by lay) (by lay)).trans (frame_widen u₄.frame (by lay) (by lay))
  · rw [keepB u₄.frame (by lay) (by lay) (by lay), u₃.bytes]

/-- Node `z + 1` of a tree's path, from node `z`. -/
theorem node_succ (hP : VP p) {σ : State} {pk a : List Byte} {I : Nat → Nat} {t z : Nat} (hz : z < p.a) :
    node p σ pk a I t (z + 1) =
      H p pk (adrsOf a 3 (σ.gpr .r2).toNat (z + 1) (leafNum p I t / 2 ^ (z + 1))) (upMsg p σ pk a I t z) := by
  have hn := hP.n32
  have hc : chunk (bytesAt σ.mem (sigAt p σ t 1) (p.a * p.n)) p.n z = bytesAt σ.mem (sigAt p σ t (1 + z)) p.n := by
    rw [chunk_bytesAt _ _ (by
      have := Nat.mul_le_mul_right p.n (show z + 1 ≤ p.a by omega); rw [Nat.succ_mul, Nat.mul_comm z] at this
      exact this), sigAt, sigAt, ofNat_add']
    have e : (t * (p.a + 1) + 1) * p.n + p.n * z = (t * (p.a + 1) + (1 + z)) * p.n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm p.n z, Nat.add_assoc]
    rw [e]
  simp only [node, path, upMsg, hc]


/-- The heights' loop at measure `m`: height `a - m`, in `r8`. -/
def HL (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (t m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.a ∧ HI p σ pk a I t (p.a - m) u ∧ u.gpr .r8 = BitVec.ofNat 32 (p.a - m)

/-- Height `z` of tree `t`: node `z + 1`. -/
theorem up_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) {t z : Nat} (hz : z < p.a) {u : State} (hu : HI p σ pk a I t z u)
    (h8 : u.gpr .r8 = BitVec.ofNat 32 z) :
    WP isa (Impl.SlhDsa.Arm.Verify.forsUp p f) u fun y => HI p σ pk a I t (z + 1) y ∧
      y.gpr .r8 = BitVec.ofNat 32 (z + 1) ∧ y.z = decide (z + 1 = p.a) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have ha := hP.a
  have hk := hP.k
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hfit := c.fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have ht := hu.lt
  have hL := leafNum_lt hP hIa ht
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.ti.fb.wr]; exact c.scr
  unfold Impl.SlhDsa.Arm.Verify.forsUp
  refine WP.seq (WP.mono (up1_ok hP hIa hz hu h8) fun v ⟨g1, m1, sp1, rd1, wr1, r21, zf1⟩ => ?_)
  have h4v : v.gpr .r4 = σ.gpr .r0 := by rw [g1 _ (by decide) (by decide), hu.ti.fb.r4]
  have hfv : Frame (changes p (σ.gpr .r0)) σ.mem v.mem := by rw [m1]; exact hu.ti.fb.frame
  refine WP.seq (WP.mono (up2_ok (pk := pk) (a := a) hP c hz ht h4v r21 (by rw [wr1]; exact hwu) (by rw [rd1, hu.ti.fb.rd])
    (by rw [m1]; exact hu.nd) hfv zf1) fun w ⟨g2, k2, f2, b2⟩ => ?_)
  have gw : ∀ r, r ≠ .r0 → r ≠ .r2 → r ≠ .r12 → w.gpr r = u.gpr r := fun r h0 h2 h12 => by
    rw [g2 r h12, g1 r h0 h2]
  refine WP.seq (WP.mono (up3_ok (p := p) (z := z) hL (by omega) hn hfit (by rw [gw _ (by decide) (by decide) (by decide),
      hu.ti.fb.r4]) (by rw [gw _ (by decide) (by decide) (by decide), h8])
      (by rw [gw _ (by decide) (by decide) (by decide), hu.r9])
      (by rw [k2.wr, wr1]; exact hwu)) fun x ⟨g3, r93, k3, f3, b24, b28⟩ => ?_)
  have gx : ∀ r, r ≠ .r0 → r ≠ .r2 → r ≠ .r9 → r ≠ .r12 → x.gpr r = u.gpr r := fun r h0 h2 h9 h12 => by
    rw [g3 r h0 h9 h12, gw r h0 h2 h12]
  have h4x : x.gpr .r4 = σ.gpr .r0 := by rw [gx _ (by decide) (by decide) (by decide) (by decide), hu.ti.fb.r4]
  have hwx : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ x.wr := by rw [k3.wr, k2.wr, wr1]; exact hwu
  -- the memory so far
  have fx : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16 + 2 * p.n⟩] u.mem x.mem := by
    rw [← m1]
    exact (frame_widen f2 (by lay) (by lay)).trans (frame_widen f3 (by lay) (by lay))
  have b16 : bytesAt x.mem (at' (σ.gpr .r0) (fA p 16)) 4 = toByte 3 4 := by
    rw [keepB f3 (by lay) (by lay) (by lay), keepB f2 (by lay) (by lay) (by lay), m1, hu.f16]
  have b20 : bytesAt x.mem (at' (σ.gpr .r0) (fA p 20)) 4 = toByte (σ.gpr .r2).toNat 4 := by
    rw [keepB f3 (by lay) (by lay) (by lay), keepB f2 (by lay) (by lay) (by lay), m1, hu.f20]
  have bm : bytesAt x.mem (at' (σ.gpr .r0) (mA p)) (2 * p.n) = upMsg p σ pk a I t z := by
    rw [keepB f3 (by lay) (by lay) (by lay), b2]
  have inW : ∀ r ∈ [(⟨at' (σ.gpr .r0) (fA p 16), 16 + 2 * p.n⟩ : Region)], InCh p (σ.gpr .r0) r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by lay) (by lay)
  have tix : TI p σ pk a I t x := hu.ti.mono hP (by rw [k3.sp, k2.sp, sp1]) (by rw [k3.rd, k2.rd, rd1])
    (by rw [k3.wr, k2.wr, wr1]) (fun r hr => gx r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) fx inW
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by lay)) (by lay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by lay)) (by lay) (by lay))
  have hlen : (3 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  refine WP.seq ?_
  rw [ht4]
  refine tcall_wp (o := Layout.oA) (st := Layout.strideA) (len := 3 * p.n + 32) (by lay) (by lay) (by omega) hlen
    (by lay) (by lay) hP.fam.lenH hfit T f.t4name h4x hwx (tix.fb.env.midAt (tix.fb.env.seedA 0 (by decide))) fun y hrd hwr hsp hpres hfr hout => ?_
  have hLA : Layout.oA = Layout.laneA 0 := rfl
  rw [hLA] at hout hfr
  have tdisj : ∀ x l, Layout.laneA 0 + p.n + 16 ≤ x → x + l ≤ Layout.laneA 0 + p.n + 32 →
      ∀ r ∈ tch p.n (σ.gpr .r0) (Layout.laneA 0) Layout.strideA, Region.Disjoint ⟨at' (σ.gpr .r0) x, l⟩ r :=
    fun x l h₁ h₂ => tch_disj _ (by lay) (by lay) (by lay) (by lay) fun k hk => .inl (by lay)
  have e₁ := tix.fb.env.seedA 0 (by decide)
  have e₂ := tix.fb.env.adrsA 0 (by decide)
  rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega, lane_msg e₁ e₂ b16 b20 b24 b28, bm,
    e₁, hP.fam.tw.H _ _ _ (env_pk_len tix.fb.env) (Proof.SlhDsa.adrsOf_length (env_a_len tix.fb.env) _ _ _ _),
    ← node_succ hP hz] at hout
  have r8y : y.gpr .r8 = BitVec.ofNat 32 z := by
    rw [hpres _ (by decide) (by decide), gx _ (by decide) (by decide) (by decide) (by decide), h8]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun y₁ v₁ => wp_cmp (eval_imm ?_) fun y₂ e₂' f₂ => ?_
  · rcases hP.ah with e | e | e <;> rw [e] <;> decide
  refine WP.block_nil ⟨⟨tix.mono hP (by rw [f₂.sp, v₁.sp, hsp]) (by rw [f₂.rd, v₁.rd, hrd])
      (by rw [f₂.wr, v₁.wr, hwr])
      (fun r hr => by
        rw [e₂', v₁.other _ (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide),
          hpres r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
            (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)])
      (by rw [f₂.mem, v₁.mem]; exact hfr) (inCh_tchA hP _) (tch_low _ (by lay) (by lay) (by lay))
      (tch_disj _ (by lay) (by lay) (by lay) (by lay) fun k hk => .inr (by lay)),
    ht, by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [e₂', v₁.other _ (by decide), hpres _ (by decide) (by decide), r93]
  · rw [f₂.mem, v₁.mem, bytesAt_keep hfr (tdisj _ _ (by lay) (by lay)) (by omega), b16]
  · rw [f₂.mem, v₁.mem, bytesAt_keep hfr (tdisj _ _ (by lay) (by lay)) (by omega), b20]
  · rw [f₂.mem, v₁.mem]; exact hout
  · rw [e₂', v₁.gpr]; simp only [dpAp]; rw [r8y]; exact (BitVec.ofNat_add z 1).symm
  · rw [f₂.z, v₁.gpr]; simp only [dpAp]
    rw [r8y, show BitVec.ofNat 32 z + 1 = BitVec.ofNat 32 (z + 1) from (BitVec.ofNat_add z 1).symm]
    exact zf_eq (by omega) (by omega)


theorem eval_ne_dec {y : State} {P : Prop} [Decidable P] (h : y.z = decide P) : isa.eval .ne y = some (decide ¬P) := by
  rw [eval_ne, h]; by_cases hp : P <;> simp [hp]

/-- A pass of the heights' loop. -/
theorem up_step (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) {t : Nat} (m : Nat) (u : State) (hu : HL p σ pk a I t m u) :
    WP isa (Impl.SlhDsa.Arm.Verify.forsUp p f) u fun u' => isa.eval .ne u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → HI p σ pk a I t p.a u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ HL p σ pk a I t (m - 1) u') := by
  obtain ⟨hm1, hma, hi, h8⟩ := hu
  refine WP.mono (up_ok hP c hIa T ht4 (by omega) hi h8) fun y ⟨hy, r8, zf⟩ => ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · rw [eval_ne_dec zf]; congr 1; exact decide_eq_decide.mpr (by omega)
  · have : m = 1 := by simpa using hd
    subst this
    rwa [show p.a - 1 + 1 = p.a by omega] at hy
  · have : m ≠ 1 := by simpa using hd
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rwa [show p.a - (m - 1) = p.a - m + 1 by omega]
    · rw [r8, show p.a - (m - 1) = p.a - m + 1 by omega]

/-! ## The root to lane 0 of `B` -/

theorem tail_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat} {t : Nat}
    {u : State} (hu : HI p σ pk a I t p.a u) :
    WP isa (.block (([Impl.SlhDsa.Arm.mov .r0 .r7] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++
      ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
      Impl.SlhDsa.Arm.addI .r0 (Layout.laneB 0 + (Impl.SlhDsa.Arm.Shake.layout p).msgOff) .r1 ++
      copyWords .r0 0 .r4 (Impl.SlhDsa.Arm.Verify.msgA p) (p.n / 4) ++
      Impl.SlhDsa.Arm.addI .r6 ((p.a + 1) * p.n) .r0 ++ Impl.SlhDsa.Arm.addI .r10 (2 ^ p.a) .r0 ++
      ([.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 p.k))] : List Instr))) u fun y =>
      TI p σ pk a I (t + 1) y ∧ y.z = decide (t + 1 = p.k) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have ha := hP.a
  have hk := hP.k
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hfit := c.fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hLB0 : Layout.laneB 0 = 3264 := rfl
  have ht := hu.lt
  have hti := hu.ti
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hti.fb.wr]; exact c.scr
  have htn : t * p.n ≤ 32 * 32 := Nat.mul_le_mul (by omega) hn
  have hmo : (Impl.SlhDsa.Arm.Shake.layout p).msgOff = p.n + 32 := rfl
  simp only [List.append_assoc, List.singleton_append, msgA_eq, hmo]
  refine wp_movr fun u₁ v₁ => mulN_ok hP.nn fun u₂ v₂ => wp_addr fun u₃ v₃ => addI_ok (by decide) fun u₄ v₄ => ?_
  have e0 : u₄.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 (rB p t) := by
    rw [v₄.gpr, v₃.gpr, v₂.gpr, v₂.other .r4 (by decide), v₁.other .r4 (by decide), v₁.gpr,
      hti.r7, hti.fb.r4, toNat32 (by omega)]
    rw [BitVec.add_comm (BitVec.ofNat 32 (t * p.n)), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; simp only [rB]; omega
  have g4 : ∀ r, r ≠ .r0 → r ≠ .r1 → u₄.gpr r = u.gpr r := fun r h0 h1 => by
    rw [v₄.other _ h0 h1, v₃.other _ h0, v₂.other _ h0, v₁.other _ h0]
  have k4 : Keep u u₄ := (upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans v₄.keep))
  have m4 : u₄.mem = u.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have r4₄ : u₄.gpr .r4 = σ.gpr .r0 := by rw [g4 _ (by decide) (by decide), hti.fb.r4]
  have hR : (σ.gpr .r0).toNat + rB p t < 2 ^ 32 := by simp only [rB]; omega
  have ed : at' (u₄.gpr .r0) 0 = at' (σ.gpr .r0) (rB p t) := by rw [e0, at'_shift hR, Nat.add_zero]
  have hw4' : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₄.wr := by rw [k4.wr]; exact hwu
  refine WP.block_append (WP.mono (copyWords_ok (t := .r0) (sr := .r4) (d₁ := mA p) (d₂ := 0) (w := p.n / 4)
    (by decide) (by decide) (by lay) (by omega) (by rw [r4₄]; lay) (by rw [e0, toNat_add32 hR]; simp only [rB]; omega)
    (by rw [r4₄, hw4]; exact in_scr' hw4' (by lay)) (by rw [ed, hw4]; exact in_scr hw4' (by simp only [rB]; omega))
    (by rw [ed, r4₄, hw4]; exact disj_scr _ (.inr (by lay)) (by lay) (by lay)))
    fun u₅ v₅ => ?_)
  rw [ed, r4₄, hw4] at v₅
  refine addI_ok (by decide) fun u₆ v₆ => addI_ok (by decide) fun u₇ v₇ => ?_
  refine wp_dp (op := .add) (eval_imm (by decide)) fun u₈ v₈ =>
    wp_cmp (eval_imm (enc_small (by omega))) fun u₉ e₉ f₉ => WP.block_nil ⟨?_, ?_⟩
  · have g9 : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r6 → r ≠ .r7 → r ≠ .r10 → r ≠ .r12 → u₉.gpr r = u.gpr r :=
      fun r h0 h1 h6 h7 h10 h12 => by
        rw [e₉, v₈.other _ h7, v₇.other _ h10 h0, v₆.other _ h6 h0, v₅.gpr _ h12 h12, g4 _ h0 h1]
    have m9 : u₉.mem = u₅.mem := by rw [f₉.mem, v₈.mem, v₇.mem, v₆.mem]
    have k9 : Keep u u₈ := k4.trans (v₅.keep.trans (v₆.keep.trans (v₇.keep.trans (upd_keep v₈))))
    have fr : Frame [⟨at' (σ.gpr .r0) (rB p t), p.n⟩] u.mem u₉.mem := by rw [m9, ← m4]; exact v₅.frame
    have hrt : rB p t + p.n ≤ rB p 0 + p.k * p.n := by
      have := Nat.mul_le_mul_right p.n (show t + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
      simp only [rB, Nat.zero_mul]; omega
    refine ⟨hti.fb.mono hP (by rw [f₉.sp, k9.sp]) (by rw [f₉.rd, k9.rd]) (by rw [f₉.wr, k9.wr])
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fr
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneB0 hP _ (by lay) (by lay))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by lay)) (by lay)),
      by omega, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [e₉, v₈.gpr]; simp only [dpAp]
      rw [v₇.other _ (by decide) (by decide), v₆.other _ (by decide) (by decide), v₅.gpr _ (by decide) (by decide),
        g4 _ (by decide) (by decide), hti.r7]
      exact (BitVec.ofNat_add t 1).symm
    · rw [e₉, v₈.other _ (by decide), v₇.other _ (by decide) (by decide), v₆.gpr, v₅.gpr _ (by decide) (by decide),
        g4 _ (by decide) (by decide), hti.r6, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      rw [show (t + 1) * (p.a + 1) * p.n = t * (p.a + 1) * p.n + (p.a + 1) * p.n by rw [Nat.succ_mul, Nat.add_mul]]
    · rw [e₉, v₈.other _ (by decide), v₇.gpr, v₆.other _ (by decide) (by decide), v₅.gpr _ (by decide) (by decide),
        g4 _ (by decide) (by decide), hti.r10, ← BitVec.ofNat_add, Nat.succ_mul]
    · rw [m9]
      by_cases hit : i = t
      · subst hit
        rw [bytesAt_ext v₅.bytes, m4]; exact hu.nd
      · have := Nat.mul_le_mul_right p.n (show i + 1 ≤ t by omega)
        rw [Nat.succ_mul] at this
        rw [keepB v₅.frame (by lay) (by lay) (by lay), m4]
        exact hti.roots i (by omega)
  · rw [f₉.z, v₈.gpr]; simp only [dpAp]
    rw [v₇.other _ (by decide) (by decide), v₆.other _ (by decide) (by decide), v₅.gpr _ (by decide) (by decide),
      g4 _ (by decide) (by decide), hti.r7, show BitVec.ofNat 32 t + 1 = BitVec.ofNat 32 (t + 1) from
        (BitVec.ofNat_add t 1).symm]
    exact zf_eq (by omega) (by omega)


/-! ## The trees -/

/-- The trees' loop at measure `m`: tree `k - m`. -/
def TL (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.k ∧ TI p σ pk a I (p.k - m) u

/-- A pass of the trees' loop: tree `t`. -/
theorem tree_step (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) (m : Nat) (u : State) (hu : TL p σ pk a I m u) :
    WP isa (Impl.SlhDsa.Arm.Verify.forsTree p f) u fun u' => isa.eval .ne u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → TI p σ pk a I p.k u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ TL p σ pk a I (m - 1) u') := by
  obtain ⟨hm1, hmk, hti⟩ := hu
  have ht : p.k - m < p.k := by omega
  unfold Impl.SlhDsa.Arm.Verify.forsTree
  refine WP.seq (WP.mono (forsLeaf_ok hP c hIa T ht4 ht hti) fun v hv => ?_)
  refine WP.seq (wp_mov (eval_imm (by decide)) fun v₁ u₁ => WP.block_nil ?_)
  have hl : HL p σ pk a I (p.k - m) p.a v₁ := by
    refine ⟨hP.a1, Nat.le_refl _, ?_, by rw [u₁.gpr, Nat.sub_self]; rfl⟩
    rw [Nat.sub_self]
    have fr : Frame ([] : List Region) v.mem v₁.mem := by rw [u₁.mem]; exact Frame.refl _ _
    exact ⟨hv.ti.mono hP u₁.sp u₁.rd u₁.wr (fun r hr => u₁.other r (by
        rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) fr (fun _ h => absurd h List.not_mem_nil)
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), hv.lt, hv.za,
      by rw [u₁.other _ (by decide), hv.r9], by rw [u₁.mem, hv.f16], by rw [u₁.mem, hv.f20], by rw [u₁.mem, hv.nd]⟩
  refine WP.seq (WP.mono (wpLoop (fun m => decide (m ≠ 1)) (· - 1) (up_step hP c hIa T ht4) p.a hl) fun w hw => ?_)
  refine WP.mono (tail_ok hP c hw) fun y ⟨hy, zy⟩ => ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · rw [eval_ne_dec zy]; congr 1; exact decide_eq_decide.mpr (by omega)
  · have : m = 1 := by simpa using hd
    subst this
    rwa [show p.k - 1 + 1 = p.k by omega] at hy
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by omega, by rwa [show p.k - (m - 1) = p.k - m + 1 by omega]⟩

end VG.Proof.SlhDsa.Arm.VerifyFors
