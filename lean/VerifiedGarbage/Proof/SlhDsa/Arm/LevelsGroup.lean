module

public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsBase
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: the groups, built in parallel with the scan (`LevelsScan`).

/-!
# SLH-DSA on ARMv7: `levels`, the groups of four nodes

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsGroup.lean`): lane `k` of the
lanes `A` set up for node `j + k` of height `z + 1` (`lane_ok`): its
address's type, key pair, height and index, and its message, the two nodes
below it; the four lanes (`lanes_ok`), the call of `thash4` on them
(`lcall_ok`, by `WP.callCalls`) and the copy of its outputs to the nodes
(`out_ok`), and a group (`group_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm

variable {p : Params} {σ : State} {S AU : BitVec 32} {c h z₀ : Nat} {pkSeed a16 : List Byte}

/-! ## A lane -/

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : BitVec 32) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

/-- The fields and message of lane `k` of `A`. -/
abbrev lR (p : Params) (S : BitVec 32) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩

theorem lR_mem (S AU : BitVec 32) (c h : Nat) {k : Nat} (hk : k < 4) : lR p S k ∈ lch p S AU c h := by
  simp only [lch, levelsChanges, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, height `z`, index `x`, message `M`. -/
structure LaneL (p : Params) (m : Mem) (S : BitVec 32) (k ty κ z x : Nat) (M : List Byte) : Prop where
  f16 : la p m S k 16 4 = toByte ty 4
  f20 : la p m S k 20 4 = toByte κ 4
  f24 : la p m S k 24 4 = toByte z 4
  f28 : la p m S k 28 4 = toByte x 4
  msg : la p m S k 32 (2 * p.n) = M

theorem lR_sub {S : BitVec 32} {k o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) :
    Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ (lR p S k) := by
  have e : at' S (Layout.laneA k + p.n + o) = at' S (Layout.laneA k + p.n + 16) + BitVec.ofNat 64 (o - 16) := by
    rw [ofNat_add', show Layout.laneA k + p.n + 16 + (o - 16) = Layout.laneA k + p.n + o by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

theorem lR_frame (S : BitVec 32) {k : Nat} (hk : k < 4) (hz : NFam p) : Region.Disjoint (frameR S) (lR p S k) := by
  have hn := hz.n32
  exact dscr (Or.inl (by rw [laneA_eq]; omega_using [])) (by decide) (by rw [laneA_eq]; omega_using [hk, hn])

/-- A range of lane `k₂` that a change of a range of lane `k₁` leaves. -/
theorem ll_keep (hz : NFam p) {m m' : Mem} {S : BitVec 32} {k₁ o₁ l₁ k₂ o₂ l₂ : Nat}
    (hf : Frame [⟨at' S (Layout.laneA k₁ + p.n + o₁), l₁⟩] m m') (hk₁ : k₁ < 4) (hk₂ : k₂ < 4)
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ 2 * p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ 2 * p.n + 32)
    (h : k₁ ≠ k₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : la p m' S k₂ o₂ l₂ = la p m S k₂ o₂ l₂ := by
  have hn := hz.n32
  exact keepScr hf (by rw [laneA_eq, laneA_eq]; omega_using [h, hk₁, hk₂, h₁, h₁', h₂, h₂', hn])
    (by rw [laneA_eq]; omega_using [hk₁, h₁', hn]) (by rw [laneA_eq]; omega_using [hk₂, h₂', hn])

theorem nodeLane_eq (L : Layout) (k : Nat) : Tree.nodeLane L k =
    ([.ldr .r3 .r4 1264] : List Instr) ++ setFieldR .r4 (Layout.laneA k + L.n + 16) .r3 ++
    ([.ldr .r3 .r4 1268] : List Instr) ++ setFieldR .r4 (Layout.laneA k + L.n + 20) .r3 ++
    setFieldR .r4 (Layout.laneA k + L.n + 24) .r0 ++
    ([.dp .add .r3 .r1 (.imm (BitVec.ofNat 32 k))] : List Instr) ++ setFieldR .r4 (Layout.laneA k + L.n + 28) .r3 ++
    copyWords .r4 (Layout.laneA k + L.n + 32) .r2 (2 * L.n * k) (2 * L.n / 4) := by
  simp only [Tree.nodeLane, Tree.var, Layout.oVar, Layout.oFrame, Layout.oVars, Layout.frameLen, Layout.adrsOff,
    Layout.msgOff, Nat.add_assoc]

/-- A field of lane `k` set from a register, with `Base`. -/
theorem fieldL_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {t : State} (hb : Base hE t)
    {k o : Nat} (hk : k < 4) (ho : 16 ≤ o ∧ o ≤ 28) {r : Reg} {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base hE t' → (∀ g, g ≠ .r12 → t'.gpr g = t.gpr g) → Keep t t' →
      la p t'.mem S k o 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR .r4 (Layout.laneA k + p.n + o) r ++ is)) t Q := by
  have hn := hz.n32
  have hfit := hE.scr_fit
  have hlt : Layout.laneA k + p.n + o + 4 ≤ 3296 := by rw [laneA_eq]; omega_using [hk, hn, ho]
  refine setFieldR_ok (by decide) (by omega_using [hlt]) (by rw [hb.r4]; omega_using [hlt, hfit])
    (by rw [hb.r4]; exact hE.inScr hb.wr (by omega_using [hlt])) fun t' f => ?_
  rw [hb.r4] at f
  exact kk t' (hb.ofFrame f.keep.rd f.keep.wr f.keep.sp (fun g hg => f.gpr g (by rcases lr_mem hg with rfl | rfl <;> decide))
      f.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, lR_mem S AU c h hk, lR_sub ho.1 (by omega_using [ho, hz.n16])⟩)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (lR_frame S hk hz).sub_right (lR_sub ho.1 (by omega_using [ho, hz.n16]))))
    f.gpr f.keep f.bytes f.frame

theorem readW_vars (hE : Entry p σ S AU c h z₀ pkSeed a16) {t : State} (hb : Base hE t) {i : Nat} (hi : i < 5) :
    (t.mem.readW (at' S (Layout.oVar 3 i)) 32).toNat = (varAt σ.mem S 3 i).toNat := by
  rw [hb.vars i hi]; rfl

/-- Lane `k` for the node `x + k` of height `z` (`r0`; `x` in `r1`), its
message the `2n` bytes at `r2 + 2nk`, `r2 = S + b` among the nodes. -/
theorem lane_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {k z x b : Nat} {t : State}
    (hk : k < 4) (hb : Base hE t) (h0 : t.gpr .r0 = BitVec.ofNat 32 z) (hz32 : z < 2 ^ 32)
    (h1 : t.gpr .r1 = BitVec.ofNat 32 x) (hx : x + k < 2 ^ 32) (h2 : t.gpr .r2 = S + BitVec.ofNat 32 b)
    (hb₁ : Layout.oN ≤ b) (hb₂ : b + 2 * p.n * k + 2 * p.n ≤ 65536) :
    WP isa (.block (Tree.nodeLane ⟨p.n, p.len⟩ k)) t fun t' => Base hE t' ∧
      (∀ g, g ≠ .r3 → g ≠ .r12 → t'.gpr g = t.gpr g) ∧ Keep t t' ∧
      LaneL p t'.mem S k (tyA σ S) (kpA σ S) z (x + k) (bytesAt t.mem (at' S (b + 2 * p.n * k)) (2 * p.n)) ∧
      Frame [lR p S k] t.mem t'.mem := by
  have hn := hz.n32
  have hn16 := hz.n16
  have h8 := hz.n8
  have hfit := hE.scr_fit
  rw [nodeLane_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_ldrS hb.r4 (by decide) hfit (by rw [hb.rd, hb.wr]; exact hE.inScr' rfl (by decide)) fun t₁ u₁ => ?_
  have hb₁' : Base hE t₁ := hb.upd u₁ ⟨by decide, by decide⟩
  have hty : (t₁.gpr .r3).toNat = tyA σ S := by rw [u₁.gpr]; exact readW_vars hE hb (i := 2) (by decide)
  refine fieldL_ok hE hz hb₁' hk (o := 16) ⟨by decide, by decide⟩ fun t₂ b₂ g₂ k₂ y₂ f₂ => ?_
  rw [hty] at y₂
  refine wp_ldrS b₂.r4 (by decide) hfit (by rw [b₂.rd, b₂.wr]; exact hE.inScr' rfl (by decide)) fun t₃ u₃ => ?_
  have hb₃ : Base hE t₃ := b₂.upd u₃ ⟨by decide, by decide⟩
  have hkp : (t₃.gpr .r3).toNat = kpA σ S := by rw [u₃.gpr]; exact readW_vars hE b₂ (i := 3) (by decide)
  refine fieldL_ok hE hz hb₃ hk (o := 20) ⟨by decide, by decide⟩ fun t₄ b₄ g₄ k₄ y₄ f₄ => ?_
  rw [hkp] at y₄
  have h0₄ : t₄.gpr .r0 = BitVec.ofNat 32 z := by
    rw [g₄ _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide), h0]
  have hzv : (t₄.gpr .r0).toNat = z := by rw [h0₄, BitVec.toNat_ofNat]; omega_using [hz32]
  refine fieldL_ok hE hz b₄ hk (o := 24) ⟨by decide, by decide⟩ fun t₅ b₅ g₅ k₅ y₅ f₅ => ?_
  rw [hzv] at y₅
  refine wp_dp (eval_imm (encodable_small hk)) fun t₆ u₆ => ?_
  have hb₆ : Base hE t₆ := b₅.upd u₆ ⟨by decide, by decide⟩
  have hxv : (t₆.gpr .r3).toNat = x + k := by
    rw [u₆.gpr]; simp only [dpAp]
    rw [g₅ _ (by decide), g₄ _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), u₁.other _ (by decide),
      h1, ofNat_add32, BitVec.toNat_ofNat]; omega_using [hx]
  refine fieldL_ok hE hz hb₆ hk (o := 28) ⟨by decide, by decide⟩ fun t₇ b₇ g₇ k₇ y₇ f₇ => ?_
  rw [hxv] at y₇
  have h2₇ : t₇.gpr .r2 = S + BitVec.ofNat 32 b := by
    rw [g₇ _ (by decide), u₆.other _ (by decide), g₅ _ (by decide), g₄ _ (by decide), u₃.other _ (by decide),
      g₂ _ (by decide), u₁.other _ (by decide), h2]
  have hw4 : 4 * (2 * p.n / 4) = 2 * p.n := by omega_using [h8]
  have hnk : 2 * p.n * k ≤ 2 * 32 * 3 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (by omega_using [hk])
  have hsrc : at' (t₇.gpr .r2) (2 * p.n * k) = at' S (b + 2 * p.n * k) := by
    rw [h2₇]; show State.addr (S + BitVec.ofNat 32 b) + _ = _
    rw [hE.addrS (by omega_using [hb₂, hn16]), ofNat_add']
  have hdst : at' (t₇.gpr .r4) (Layout.laneA k + p.n + 32) = at' S (Layout.laneA k + p.n + 32) := by rw [b₇.r4]
  have hb2 : (S + BitVec.ofNat 32 b).toNat = S.toNat + b := hE.toNatS (by omega_using [hb₂, hn16])
  refine WP.mono (copyWords_ok (s := t₇) (by decide) (by decide) (by omega_using [hnk, hw4, hn])
    (by rw [laneA_eq, hw4]; omega_using [hk, hn]) (by rw [h2₇, hb2, hw4]; omega_using [hfit, hb₂])
    (by rw [b₇.r4, hw4, laneA_eq]; omega_using [hfit, hk, hn]) (by rw [hsrc, hw4, b₇.rd, b₇.wr]; exact hE.inScr' rfl (by omega_using [hb₂]))
    (by rw [hdst, hw4, b₇.wr]; exact hE.inScr rfl (by rw [laneA_eq]; omega_using [hk, hn]))
    (by rw [hdst, hsrc, hw4]; exact dscr (Or.inl (by rw [laneA_eq]; rw [oN_eq] at hb₁; omega_using [hk, hn, hb₁]))
          (by rw [laneA_eq]; omega_using [hk, hn]) (by omega_using [hb₂])))
    fun t' cp => ?_
  rw [hdst, hsrc, hw4] at cp
  have fm : Frame [⟨at' S (Layout.laneA k + p.n + 32), 2 * p.n⟩] t₇.mem t'.mem := cp.frame
  have hb' : Base hE t' := b₇.ofFrame cp.keep.rd cp.keep.wr cp.keep.sp
    (fun g hg => cp.gpr g (by rcases lr_mem hg with rfl | rfl <;> decide) (by rcases lr_mem hg with rfl | rfl <;> decide))
    fm (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, lR_mem S AU c h hk, lR_sub (by decide) (by omega_using [])⟩)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (lR_frame S hk hz).sub_right (lR_sub (by decide) (by omega_using [])))
  -- the source bytes, as at `t`
  have hsrcb : bytesAt t₇.mem (at' S (b + 2 * p.n * k)) (2 * p.n) = bytesAt t.mem (at' S (b + 2 * p.n * k)) (2 * p.n) := by
    have far : ∀ {m m' : Mem} {o : Nat}, 16 ≤ o → o ≤ 28 → Frame [⟨at' S (Layout.laneA k + p.n + o), 4⟩] m m' →
        bytesAt m' (at' S (b + 2 * p.n * k)) (2 * p.n) = bytesAt m (at' S (b + 2 * p.n * k)) (2 * p.n) :=
      fun h₁ h₂ hf => keepScr hf (Or.inl (by rw [laneA_eq]; rw [oN_eq] at hb₁; omega_using [hk, hn, hb₁, h₂]))
        (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by omega_using [hb₂])
    rw [far (by decide) (by decide) f₇, u₆.mem, far (by decide) (by decide) f₅, far (by decide) (by decide) f₄, u₃.mem,
      far (by decide) (by decide) f₂, u₁.mem]
  -- the fields, through the later writes
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ 2 * p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ 2 * p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => ll_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  refine ⟨hb', fun g h₁ h₂ => ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [cp.gpr _ h₂ h₂, g₇ _ h₂, u₆.other _ h₁, g₅ _ h₂, g₄ _ h₂, u₃.other _ h₁, g₂ _ h₂, u₁.other _ h₁]
  · exact (upd_keep u₁).trans (k₂.trans ((upd_keep u₃).trans (k₄.trans (k₅.trans ((upd_keep u₆).trans
      (k₇.trans cp.keep))))))
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), u₆.mem,
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₄ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), u₃.mem]
    exact y₂
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), u₆.mem,
      K f₅ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₄
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using []),
      K f₇ (by decide) (by omega_using [hn]) (by decide) (by omega_using [hn]) (by omega_using []), u₆.mem]
    exact y₅
  · rw [K fm (by decide) (by omega_using []) (by decide) (by omega_using [hn]) (by omega_using [])]
    exact y₇
  · rw [← hsrcb]; exact bytesAt_ext fun q hq => cp.bytes q hq
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ 2 * p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [lR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, lR_sub h₁ h₂⟩
    rw [u₁.mem] at f₂
    rw [u₃.mem] at f₄
    rw [u₆.mem] at f₇
    exact ((((f₂.sub (s (by decide) (by omega_using [hn]))).trans (f₄.sub (s (by decide) (by omega_using [hn])))).trans
      (f₅.sub (s (by decide) (by omega_using [hn])))).trans (f₇.sub (s (by decide) (by omega_using [hn])))).trans
      (fm.sub (s (by decide) (by omega_using [])))

/-! ## What `levels` never changes -/

/-- The `PK.seed` and `a16` of the lanes, and the regions of a change. -/
theorem head_disj (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {a l : Nat}
    (h₁ : 2752 ≤ a) (h₂ : a + l ≤ Layout.oN) (h₃ : ∀ k < 4, a + l ≤ Layout.laneA k + p.n + 16 ∨
      Layout.laneA k + p.n + 16 + (16 + 2 * p.n) ≤ a) :
    ∀ R ∈ lch p S AU c h, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have hfit := hE.nodes_fit
  intro R hR
  simp only [lch, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hR
  have ha' : a + l ≤ 12096 := h₂
  rcases hR with (⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl
  · exact dscr (h₃ k hk) (by omega_using [ha']) (by rw [laneA_eq]; omega_using [hk, hn])
  · exact Offset.disjoint_base _ (by simp only [workUsed]; omega_using [h₁]) (by omega_using [ha'])
  · exact dscr (Or.inr (by rw [oFrame3_eq, frameLen_eq]; omega_using [h₁])) (by omega_using [ha']) (by decide)
  · exact dscr (Or.inl (by rw [oN_eq]; omega_using [ha'])) (by omega_using [ha']) (by omega_using [hfit])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base _ (by rw [oSigTmp_eq]; omega_using [ha']))).symm

/-- `oMid` and the regions of a change. -/
theorem mid_disj (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) :
    ∀ R ∈ lch p S AU c h, Region.Disjoint ⟨at' S Layout.oMid, 32⟩ R := by
  have hn := hz.n32
  have hfit := hE.nodes_fit
  have o : Layout.oMid = 928 := rfl
  intro R hR
  simp only [lch, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hR
  rcases hR with (⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl
  · exact dscr (Or.inl (by rw [laneA_eq, o]; omega_using [hk, hn])) (by rw [o]; decide)
      (by rw [laneA_eq]; omega_using [hk, hn])
  · exact Offset.disjoint_base _ (by simp only [workUsed, o]; decide) (by rw [o]; decide)
  · exact dscr (Or.inl (by rw [oFrame3_eq, o]; decide)) (by rw [o]; decide) (by decide)
  · exact dscr (Or.inl (by rw [oN_eq, o]; decide)) (by rw [o]; decide) (by omega_using [hfit])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base _ (by rw [oSigTmp_eq, o]; decide))).symm

theorem Base.env {hE : Entry p σ S AU c h z₀ pkSeed a16} (hz : NFam p) {t : State} (hb : Base hE t) :
    Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  have hA : ∀ {k o l : Nat}, k < 4 → o + l ≤ p.n + 16 → bytesAt t.mem (at' S (Layout.laneA k + o)) l =
      bytesAt σ.mem (at' S (Layout.laneA k + o)) l := @fun k o l hk ho =>
    bytesAt_frame hb.frame (head_disj hE hz (by rw [laneA_eq]; omega_using [])
      (by rw [laneA_eq, oN_eq]; omega_using [hk, ho, hn]) fun k' hk' => by
        rw [laneA_eq, laneA_eq]
        rcases Nat.lt_or_ge k' k with h' | h'
        · exact Or.inr (by omega_using [h', ho, hn, hk, hk'])
        · exact Or.inl (by omega_using [h', ho, hn, hk, hk']))
      (by omega_using [ho, hn])
  have hB : ∀ {k o l : Nat}, k < 4 → o + l ≤ p.n + 16 → bytesAt t.mem (at' S (Layout.laneB k + o)) l =
      bytesAt σ.mem (at' S (Layout.laneB k + o)) l := fun hk ho =>
    bytesAt_frame hb.frame (head_disj hE hz (by rw [laneB_eq]; omega_using [])
      (by rw [laneB_eq, oN_eq]; omega_using [hk, ho, hn]) fun k' hk' => by
        rw [laneA_eq, laneB_eq]; exact Or.inr (by omega_using [hk', hn]))
      (by omega_using [ho, hn])
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    mid_frame hE.env.mid hb.frame (mid_disj hE hz)⟩
  · have := hA (o := 0) (l := p.n) hk (by omega_using [])
    rw [Nat.add_zero] at this; rw [this]; exact hE.env.seedA k hk
  · have := hB (o := 0) (l := p.n) hk (by omega_using [])
    rw [Nat.add_zero] at this; rw [this]; exact hE.env.seedB k hk
  · rw [hA hk (by omega_using [])]; exact hE.env.adrsA k hk
  · rw [hB hk (by omega_using [])]; exact hE.env.adrsB k hk

/-! ## The four lanes -/

theorem levelLanes_eq (L : Layout) : Tree.levelLanes L =
    ([.dp .add .r0 .r7 (.imm 1), .ldr .r1 .r4 1276, .dp .add .r1 .r1 (.reg .r9), .mov .r2 (.reg .r9)] : List Instr) ++
      mulN L.n .r2 ++ ([.dp .add .r2 .r5 (.shifted .r2 .lsl 1)] : List Instr) ++
      (List.range 4).flatMap (Tree.nodeLane L) := rfl

/-- The temporaries of the lanes. -/
abbrev GT : List Reg := [.r0, .r1, .r2, .r3, .r12]

theorem gt_ne {g : Reg} (hg : g ∉ GT) (r : Reg) (hr : r ∈ GT := by decide) : g ≠ r := fun e => hg (e ▸ hr)

theorem add_one32 (z : Nat) : BitVec.ofNat 32 z + 1 = BitVec.ofNat 32 (z + 1) := ofNat_add32 z 1

theorem toNat_ofNat32 {x : Nat} (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx

/-- The lanes of nodes `j` to `j + 3` of height `z + 1`. -/
theorem lanes_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {z B j : Nat} {t : State}
    (hb : Base hE t) (h7 : t.gpr .r7 = BitVec.ofNat 32 z) (hz14 : z < 14)
    (h5v : V5 S t.mem B) (h9 : t.gpr .r9 = BitVec.ofNat 32 j) (hB : B + j + 3 < 2 ^ 32)
    (hj : Layout.oN + 2 * j * p.n + 8 * p.n ≤ 65536) :
    WP isa (.block (Tree.levelLanes ⟨p.n, p.len⟩)) t fun t' => Base hE t' ∧ (∀ g ∉ GT, t'.gpr g = t.gpr g) ∧
      Keep t t' ∧
      (∀ k < 4, LaneL p t'.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
        (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n))) ∧
      Frame ((List.range 4).map (lR p S)) t.mem t'.mem := by
  have hn := hz.n32
  have hn16 := hz.n16
  have hfit := hE.scr_fit
  rw [levelLanes_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_dp (eval_imm (by decide)) fun t₁ u₁ => ?_
  refine wp_ldrS (by rw [u₁.other _ (by decide), hb.r4]) (by decide) hfit
    (by rw [u₁.rd, u₁.wr, hb.rd, hb.wr]; exact hE.inScr' rfl (by decide)) fun t₂ u₂ => ?_
  refine wp_dp (eval_reg _ _) fun t₃ u₃ => wp_movr fun t₄ u₄ => mulN_ok hz.nv fun t₅ u₅ =>
    wp_dp (eval_lsl (by decide)) fun t₆ u₆ => ?_
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hk₆ : Keep t t₆ := (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans ((upd_keep u₄).trans
    ((upd_keep u₅).trans (upd_keep u₆)))))
  have hg₆ : ∀ g ∉ GT, t₆.gpr g = t.gpr g := fun g hg => by
    rw [u₆.other _ (gt_ne hg .r2), u₅.other _ (gt_ne hg .r2), u₄.other _ (gt_ne hg .r2), u₃.other _ (gt_ne hg .r1),
      u₂.other _ (gt_ne hg .r1), u₁.other _ (gt_ne hg .r0)]
  have hb₆ : Base hE t₆ := hb.regs hm₆ hk₆.rd hk₆.wr hk₆.sp
    fun g hg => hg₆ g (by rcases lr_mem hg with rfl | rfl <;> decide)
  have h0 : t₆.gpr .r0 = BitVec.ofNat 32 (z + 1) := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr]; simp only [dpAp]; rw [h7, add_one32]
  have h1 : t₆.gpr .r1 = BitVec.ofNat 32 (B + j) := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr]; simp only [dpAp]
    rw [u₂.gpr, u₂.other _ (by decide), u₁.other _ (by decide), u₁.mem, h9]
    rw [V5] at h5v
    rw [show (1276 : Nat) = Layout.oVar 3 5 from rfl, h5v, ofNat_add32]
  have e2j : 2 * j * p.n = 2 * (j * p.n) := Nat.mul_assoc _ _ _
  have hjn : j * p.n < 2 ^ 32 := by omega_using [hj, e2j]
  have e9 : t₃.gpr .r9 = BitVec.ofNat 32 j := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h9]
  have e5 : t₅.gpr .r5 = S + BitVec.ofNat 32 Layout.oN := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hb.r5]
  have hj32 : j < 2 ^ 32 := by
    have : j ≤ j * p.n := Nat.le_mul_of_pos_right _ (by omega_using [hn16])
    omega_using [this, hjn]
  have h2 : t₆.gpr .r2 = S + BitVec.ofNat 32 (Layout.oN + 2 * j * p.n) := by
    rw [u₆.gpr]; simp only [dpAp]
    rw [u₅.gpr, u₄.gpr, e9, e5, toNat_ofNat32 hj32, shl_val,
      toNat_ofNat32 hjn, BitVec.add_assoc, ofNat_add32, Nat.pow_one,
      show j * p.n * 2 = 2 * j * p.n by rw [Nat.mul_comm (j * p.n) 2, Nat.mul_assoc]]
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE u ∧ (∀ g, g ≠ .r3 → g ≠ .r12 → u.gpr g = t₆.gpr g) ∧
      Keep t₆ u ∧
      (∀ k < K, LaneL p u.mem S k (tyA σ S) (kpA σ S) (z + 1) (B + j + k)
        (bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n))) ∧
      Frame ((List.range K).map (lR p S)) t₆.mem u.mem)
    ⟨hb₆, fun _ _ _ => rfl, Keep.refl _, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₆.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_
  · obtain ⟨hbu, hgu, hku, hlu, hfu⟩ := hu
    have hnK : 2 * p.n * K ≤ 2 * p.n * 3 := Nat.mul_le_mul_left _ (by omega_using [hK])
    refine WP.mono (lane_ok hE hz (k := K) (z := z + 1) (x := B + j) (b := Layout.oN + 2 * j * p.n) hK hbu
      (by rw [hgu _ (by decide) (by decide), h0]) (by omega_using [hz14])
      (by rw [hgu _ (by decide) (by decide), h1]) (by omega_using [hB, hK])
      (by rw [hgu _ (by decide) (by decide), h2]) (by omega_using [])
      (by omega_using [hj, hnK]))
      fun u' ⟨hb', hg', hk', hl', hf'⟩ => ?_
    have hsrc : bytesAt u.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * K)) (2 * p.n) =
        bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * K)) (2 * p.n) := by
      rw [← hm₆]
      exact bytesAt_frame hfu (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have := List.mem_range.mp hk'
        exact dscr (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [this, hK, hn]))
          (by omega_using [hj, hnK]) (by rw [laneA_eq]; omega_using [this, hK, hn])) (by omega_using [hn])
    rw [hsrc] at hl'
    refine ⟨hb', fun g h₁ h₂ => by rw [hg' g h₁ h₂, hgu g h₁ h₂], hku.trans hk', fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · have l := hlu k hk'
        have K' := fun {o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) =>
          ll_keep hz (o₁ := 16) (l₁ := 16 + 2 * p.n) (k₁ := K) (k₂ := k) (o₂ := o) (l₂ := l) hf' hK
            (by omega_using [hk', hK]) (by decide) (by omega_using []) h₁ h₂ (Or.inl (by omega_using [hk']))
        exact ⟨by rw [K' (by decide) (by omega_using [hn16])]; exact l.f16,
          by rw [K' (by decide) (by omega_using [hn16])]; exact l.f20,
          by rw [K' (by decide) (by omega_using [hn16])]; exact l.f24,
          by rw [K' (by decide) (by omega_using [hn16])]; exact l.f28,
          by rw [K' (by decide) (by omega_using [])]; exact l.msg⟩
      · exact hl'
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hfu hf'
  · obtain ⟨hbu, hgu, hku, hlu, hfu⟩ := hu
    refine ⟨hbu, fun g hg => by rw [hgu g (gt_ne hg .r3) (gt_ne hg .r12), hg₆ g hg], hk₆.trans hku, hlu, ?_⟩
    rw [← hm₆]; exact hfu

/-! ## The outputs to the nodes -/

theorem levelOut_eq (L : Layout) : Tree.levelOut L =
    ([.mov .r0 (.reg .r9)] : List Instr) ++ mulN L.n .r0 ++ ([.dp .add .r0 .r0 (.reg .r5)] : List Instr) ++
      (List.range 4).flatMap (fun k => copyWords .r0 (L.n * k) .r4 (Layout.laneA k + L.n + 32) (L.n / 4)) ++
      ([.dp .add .r9 .r9 (.imm 4), .dp .sub .r0 .r9 (.reg .r8), .mov .r0 (.shifted .r0 .lsr 31), .cmp .r0 (.imm 0)] :
        List Instr) := by
  simp only [Tree.levelOut, mov, Layout.msgOff, Nat.add_assoc]

/-- Node `j + k`'s place. -/
abbrev oR (p : Params) (S : BitVec 32) (j k : Nat) : Region := ⟨at' S (Layout.oN + j * p.n + p.n * k), p.n⟩

theorem oR_off (n j k : Nat) : Layout.oN + j * n + n * k = Layout.oN + (j + k) * n := by
  rw [Nat.add_mul, Nat.mul_comm n k]; omega_using []

theorem node_fit (hE : Entry p σ S AU c h z₀ pkSeed a16) {i : Nat} (hi : i + 1 ≤ c + 8) :
    Layout.oN + i * p.n + p.n ≤ 28736 := by
  have hcap := hE.nodes_fit
  have := Nat.mul_le_mul_right p.n hi
  rw [Nat.succ_mul] at this
  omega_using [this, hcap]

/-- The flag of the groups' loop: `j + 4` against the height's number of nodes. -/
theorem sign_z {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b) >>> 31 - 0 == 0) = decide (b ≤ a) := by
  have e : ((BitVec.ofNat 32 a - BitVec.ofNat 32 b) >>> 31).toNat = if a < b then 1 else 0 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega_using [ha]), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega_using [hb]),
      Nat.shiftRight_eq_div_pow]
    split <;> rename_i hab <;> omega_using [hab, ha, hb]
  have hz0 : ∀ x : BitVec 32, x - 0 = x := fun x => BitVec.sub_zero x
  rw [hz0]
  by_cases hab : a < b
  · rw [decide_eq_false (by omega_using [hab])]
    refine beq_eq_false_iff_ne.mpr fun h' => ?_
    have := congrArg BitVec.toNat h'
    rw [e, ite_eq_left hab] at this
    exact absurd this (by decide)
  · rw [decide_eq_true (by omega_using [hab])]
    exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [e, ite_eq_right hab]; rfl))

/-- The outputs of the four lanes to nodes `j` to `j + 3`, and `j + 4`. -/
theorem out_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {j P : Nat} {t : State}
    (hb : Base hE t) (h9 : t.gpr .r9 = BitVec.ofNat 32 j) (h8 : t.gpr .r8 = BitVec.ofNat 32 P)
    (hj : j + 4 ≤ c + 8) (hP : P ≤ 2 ^ 13) :
    WP isa (.block (Tree.levelOut ⟨p.n, p.len⟩)) t fun t' => Base hE t' ∧
      (∀ g, g ≠ .r0 → g ≠ .r9 → g ≠ .r12 → t'.gpr g = t.gpr g) ∧
      t'.gpr .r9 = BitVec.ofNat 32 (j + 4) ∧ t'.z = decide (P ≤ j + 4) ∧
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range 4).map (oR p S j)) t.mem t'.mem := by
  have hn := hz.n32
  have hn16 := hz.n16
  have h8n := hz.n8
  have hcap := hE.nodes_fit
  have hfit := hE.scr_fit
  have hc13 := hE.c_le hz
  have hjn : j * p.n + 4 * p.n ≤ (c + 8) * p.n := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hj
  have hj32 : j < 2 ^ 32 := by omega_using [hj, hc13]
  rw [levelOut_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_movr fun t₁ u₁ => mulN_ok hz.nv fun t₂ u₂ => wp_dp (eval_reg _ _) fun t₃ u₃ => ?_
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hk₃ : Keep t t₃ := (upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))
  have hg₃ : ∀ g, g ≠ .r0 → t₃.gpr g = t.gpr g := fun g h₁ => by
    rw [u₃.other _ h₁, u₂.other _ h₁, u₁.other _ h₁]
  have hb₃ : Base hE t₃ := hb.regs hm₃ hk₃.rd hk₃.wr hk₃.sp fun g hg => hg₃ g (by
    rcases lr_mem hg with rfl | rfl <;> decide)
  have e5 : t₂.gpr .r5 = S + BitVec.ofNat 32 Layout.oN := by
    rw [u₂.other _ (by decide), u₁.other _ (by decide), hb.r5]
  have h0 : t₃.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + j * p.n) := by
    rw [u₃.gpr]; simp only [dpAp]
    rw [e5, u₂.gpr, u₁.gpr, h9, toNat_ofNat32 hj32, BitVec.add_comm, BitVec.add_assoc, ofNat_add32]
  have hS0 : (S + BitVec.ofNat 32 (Layout.oN + j * p.n)).toNat = S.toNat + (Layout.oN + j * p.n) :=
    hE.toNatS (by rw [oN_eq] at hcap ⊢; omega_using [hcap, hjn])
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE u ∧
      (∀ g, g ≠ .r12 → u.gpr g = t₃.gpr g) ∧ Keep t₃ u ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range K).map (oR p S j)) t₃.mem u.mem)
    ⟨hb₃, fun _ _ => rfl, Keep.refl _, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₃.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_)
  · obtain ⟨hbu, hgu, hku, hnu, hfu⟩ := hu
    have hw4 : 4 * (p.n / 4) = p.n := by omega_using [h8n]
    have hnK : p.n * K ≤ p.n * 3 := Nat.mul_le_mul_left _ (by omega_using [hK])
    have h0u : u.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + j * p.n) := by rw [hgu _ (by decide), h0]
    have hdst : at' (u.gpr .r0) (p.n * K) = at' S (Layout.oN + (j + K) * p.n) := by
      rw [h0u]; show State.addr (S + BitVec.ofNat 32 (Layout.oN + j * p.n)) + _ = _
      rw [hE.addrS (by rw [oN_eq] at hcap ⊢; omega_using [hcap, hjn]), ofNat_add', oR_off]
    have hsrc : at' (u.gpr .r4) (Layout.laneA K + p.n + 32) = at' S (Layout.laneA K + p.n + 32) := by rw [hbu.r4]
    have hfitK : Layout.oN + (j + K) * p.n + p.n ≤ 28736 := by
      have : (j + K) * p.n + p.n ≤ j * p.n + 4 * p.n := by
        rw [Nat.add_mul]; have := Nat.mul_le_mul_right p.n (show K + 1 ≤ 4 by omega_using [hK])
        rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
      omega_using [this, hjn, hcap]
    have eK : Layout.oN + j * p.n + p.n * K = Layout.oN + (j + K) * p.n := oR_off _ _ _
    have hdis : Region.Disjoint ⟨at' S (Layout.oN + (j + K) * p.n), p.n⟩ ⟨at' S (Layout.laneA K + p.n + 32), p.n⟩ :=
      dscr (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by omega_using [hfitK])
        (by rw [laneA_eq]; omega_using [hK, hn])
    have hlA : Layout.laneA K + p.n + 32 + p.n ≤ 4096 := by rw [laneA_eq]; omega_using [hK, hn]
    have hlA' : Layout.laneA K + p.n + 32 + p.n ≤ 65536 := by omega_using [hlA]
    refine WP.mono (copyWords_ok (s := u) (t := .r0) (sr := .r4) (d₁ := Layout.laneA K + p.n + 32) (d₂ := p.n * K)
      (w := p.n / 4) (by decide) (by decide)
      (by rw [hw4]; exact hlA) (by rw [hw4]; omega_using [hnK, hn])
      (by rw [hbu.r4, hw4]; omega_using [hfit, hlA])
      (by rw [h0u, hS0, hw4]; omega_using [hfit, hfitK, eK])
      (by rw [hsrc, hw4, hbu.rd, hbu.wr]; exact hE.inScr' rfl hlA')
      (by rw [hdst, hw4, hbu.wr]; exact hE.inScr rfl (by omega_using [hfitK]))
      (by rw [hdst, hsrc, hw4]; exact hdis)) fun u' cp => ?_
    rw [hdst, hsrc, hw4] at cp
    have hf' : Frame [oR p S j K] u.mem u'.mem := by
      have := cp.frame
      rwa [← oR_off] at this
    refine ⟨hbu.ofFrame cp.keep.rd cp.keep.wr cp.keep.sp
        (fun g hg => cp.gpr g (by rcases lr_mem hg with rfl | rfl <;> decide) (by rcases lr_mem hg with rfl | rfl <;> decide))
        hf' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          refine ⟨⟨at' S Layout.oN, (c + 8) * p.n⟩, by simp [lch, levelsChanges], Offset.sub _ (by omega_using []) ?_⟩
          rw [oR_off]
          have : (j + K) * p.n + p.n ≤ (c + 8) * p.n := by
            have := Nat.mul_le_mul_right p.n (show j + K + 1 ≤ c + 8 by omega_using [hK, hj])
            rwa [Nat.add_mul, Nat.one_mul] at this
          omega_using [this])
        (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact dscr (Or.inl (by rw [oN_eq]; omega_using [])) (by decide) (by rw [oR_off]; omega_using [hfitK])),
      fun g hg => by rw [cp.gpr g hg hg, hgu g hg], hku.trans cp.keep, fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [bytesAt_frame hf' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            dsimp only [oR]; rw [oR_off]
            have hf₁ := node_fit hE (i := j + k) (by omega_using [hk', hK, hj])
            refine dscr (Or.inl ?_) (by omega_using [hf₁]) (by omega_using [hfitK])
            have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + K by omega_using [hk'])
            rw [Nat.succ_mul] at this; omega_using [this]) (by omega_using [hn]),
          hnu k hk']
      · have e₁ : bytesAt u'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n =
            bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n := bytesAt_ext fun q hq => cp.bytes q hq
        rw [e₁, ← hm₃]
        exact bytesAt_frame hfu (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          have := List.mem_range.mp hk'
          dsimp only [oR]; rw [oR_off]
          have hf₁ := node_fit hE (i := j + k') (by omega_using [this, hK, hj])
          exact dscr (Or.inl (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by rw [laneA_eq]; omega_using [hK, hn])
            (by omega_using [hf₁])) (by omega_using [hn])
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hfu hf'
  · obtain ⟨hbu, hgu, hku, hnu, hfu⟩ := hu
    refine wp_dp (eval_imm (by decide)) fun v₁ w₁ => wp_dp (eval_reg _ _) fun v₂ w₂ =>
      wp_mov (eval_lsr (by decide)) fun v₃ w₃ => wp_cmp (eval_imm (by decide)) fun v₄ g₄ f₄ => WP.block_nil ?_
    have h9' : v₁.gpr .r9 = BitVec.ofNat 32 (j + 4) := by
      rw [w₁.gpr]; simp only [dpAp]; rw [hgu _ (by decide), hg₃ _ (by decide), h9]; exact ofNat_add32 j 4
    have h8' : v₁.gpr .r8 = BitVec.ofNat 32 P := by
      rw [w₁.other _ (by decide), hgu _ (by decide), hg₃ _ (by decide), h8]
    have hm₄ : v₄.mem = u.mem := by rw [f₄.mem, w₃.mem, w₂.mem, w₁.mem]
    refine ⟨hbu.regs hm₄ (by rw [f₄.rd, w₃.rd, w₂.rd, w₁.rd]) (by rw [f₄.wr, w₃.wr, w₂.wr, w₁.wr])
        (by rw [f₄.sp, w₃.sp, w₂.sp, w₁.sp]) (fun g hg => by
          rcases lr_mem hg with rfl | rfl <;>
            rw [g₄, w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide)]),
      fun g h0' h9n h12 => ?_, by rw [g₄, w₃.other _ (by decide), w₂.other _ (by decide), h9'], ?_,
      fun k hk => by rw [hm₄]; exact hnu k hk, by rw [hm₄, ← hm₃]; exact hfu⟩
    · rw [g₄, w₃.other _ h0', w₂.other _ h0', w₁.other _ h9n, hgu _ h12, hg₃ _ h0']
    · rw [f₄.z, w₃.gpr, w₂.gpr, h9', h8']
      exact sign_z (by omega_using [hj, hc13]) (by omega_using [hP])

/-! ## The call of `thash4` on the lanes `A` -/

/-- What a call of `thash4` on `A` changes. -/
abbrev t4ch (p : Params) (S : BitVec 32) : List Region :=
  (List.range 4).map (fun k => (⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ : Region)) ++ [⟨State.addr S, workUsed⟩]

/-- The regions a call of `thash4` on `A` is given: the lanes and `work`. -/
abbrev t4wr (S : BitVec 32) : List Region := [⟨at' S 2752, 512⟩, ⟨State.addr S, workLen⟩]

/-- What the arguments of a call of `thash4` on `A` leave. -/
structure LArgs (hE : Entry p σ S AU c h z₀ pkSeed a16) (u : State) : Prop where
  base : Base hE u
  r0 : u.gpr .r0 = S + BitVec.ofNat 32 2752
  r1 : u.gpr .r1 = BitVec.ofNat 32 128
  r2 : u.gpr .r2 = BitVec.ofNat 32 (3 * p.n + 32)
  r3 : u.gpr .r3 = BitVec.ofNat 32 4

theorem thashArgs_eq (len : Nat) : thashArgs Layout.oA Layout.strideA len 4 =
    lea .r0 .r4 2752 ++ (movI .r1 128 ++ (movI .r2 len ++ ([.mov .r3 (.imm (BitVec.ofNat 32 4))] : List Instr))) := by
  simp only [thashArgs, List.append_assoc]; rfl

theorem largs_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) {t : State} (hb : Base hE t) :
    WP isa (.block (thashArgs Layout.oA Layout.strideA (3 * p.n + 32) 4)) t fun u =>
      LArgs hE u ∧ u.mem = t.mem ∧ (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → u.gpr g = t.gpr g) := by
  rw [thashArgs_eq]
  refine lea_ok (.inl (by decide)) fun t₁ u₁ => movI_ok fun t₂ u₂ => movI_ok fun t₃ u₃ =>
    wp_mov (eval_imm (by decide)) fun t₄ u₄ => WP.block_nil ?_
  have hm : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hk : Keep t t₄ := (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))
  have hg : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → t₄.gpr g = t.gpr g := fun g a b c d => by
    rw [u₄.other _ d, u₃.other _ c, u₂.other _ b, u₁.other _ a]
  refine ⟨⟨hb.regs hm hk.rd hk.wr hk.sp fun g hg' => hg g (by rcases lr_mem hg' with rfl | rfl <;> decide)
      (by rcases lr_mem hg' with rfl | rfl <;> decide) (by rcases lr_mem hg' with rfl | rfl <;> decide)
      (by rcases lr_mem hg' with rfl | rfl <;> decide), ?_, ?_, ?_, u₄.gpr⟩, hm, hg⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hb.r4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₄.other _ (by decide), u₃.gpr]

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

theorem t4pre (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {u : State} (ha : LArgs hE u) :
    (thash4Contract (famOf p) p.n).pre (u.callEntry.withRegions [] (t4wr S)) := by
  have hn := hz.n32
  have h8 := hz.n8
  have hfit := hE.scr_fit
  have g0 : (u.callEntry.withRegions [] (t4wr S)).gpr .r0 = S + BitVec.ofNat 32 2752 := by
    rw [ce_gpr _ _ (by decide), ha.r0]
  have g1 : (u.callEntry.withRegions [] (t4wr S)).gpr .r1 = BitVec.ofNat 32 128 := by
    rw [ce_gpr _ _ (by decide), ha.r1]
  have g2 : (u.callEntry.withRegions [] (t4wr S)).gpr .r2 = BitVec.ofNat 32 (3 * p.n + 32) := by
    rw [ce_gpr _ _ (by decide), ha.r2]
  have g3 : (u.callEntry.withRegions [] (t4wr S)).gpr .r3 = BitVec.ofNat 32 4 := by
    rw [ce_gpr _ _ (by decide), ha.r3]
  have g4 : (u.callEntry.withRegions [] (t4wr S)).gpr .r4 = S := by
    rw [ce_gpr _ _ (by decide), ha.base.r4]
  have hl : (BitVec.ofNat 32 (3 * p.n + 32)).toNat = 3 * p.n + 32 := toNat_ofNat32 (by omega_using [hn])
  have h1 : (BitVec.ofNat 32 128).toNat = 128 := rfl
  have h4 : (BitVec.ofNat 32 4).toNat = 4 := rfl
  have ha0 : State.addr (S + BitVec.ofNat 32 2752) = at' S 2752 := hE.addrS (by decide)
  have ht0 : (S + BitVec.ofNat 32 2752).toNat = S.toNat + 2752 := hE.toNatS (by decide)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [State.withRegions_wr, g0, g1, g4, ha0]; rfl
  · rw [g0, g1, g4, ha0, h1]; exact Offset.disjoint_base _ (by decide) (by decide)
  · rw [g0, g1, ht0, h1]; omega_using [hfit]
  · rw [g4]; show S.toNat + 1024 ≤ _; omega_using [hfit]
  · rw [g2, hl]; omega_using []
  · rw [g2, hl]; omega_using [h8]
  · rw [g2, g1, hl, h1]; omega_using [hn]
  · rw [g1, h1]; omega_using [hn]
  · rw [g3, h4]; decide
  · rw [g3, h4]
  · rw [g2, hl]; exact hz.fok.lenH

theorem t4cov (hE : Entry p σ S AU c h z₀ pkSeed a16) {u : State} (hw : u.wr = σ.wr) :
    Covers ([] ++ t4wr S) (u.rd ++ u.wr) ∧ Covers (t4wr S) u.wr := by
  have hscr := hE.scr_mem hw
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · simp only [t4wr, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_append_right _ hscr, 2752, rfl, by show 2752 + 512 ≤ 65536; decide⟩
    · exact ⟨_, List.mem_append_right _ hscr, 0, (add0 _).symm, by simp [workLen]⟩
  · simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, 2752, rfl, by show 2752 + 512 ≤ 65536; decide⟩
    · exact ⟨_, hscr, 0, (add0 _).symm, by simp [workLen]⟩

/-- A call of `thash4` on the lanes `A`, messages of `3n + 32` bytes, from a state with `Base`. -/
theorem lcall_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Base hE t' → (∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
        (famOf p).th (bytesAt t.mem (at' S 2752) p.n) (bytesAt t.mem (at' S (Layout.laneA j)) (3 * p.n + 32)) p.n) →
      Frame (t4ch p S) t.mem t'.mem → Q t') :
    WP isa (thashCall name T.code Layout.oA Layout.strideA (3 * p.n + 32)) t Q := by
  have hn := hz.n32
  have hn16 := hz.n16
  refine WP.seq (WP.mono (largs_ok hE hb) fun u ⟨ha, hm, hg⟩ => ?_)
  have hcov := t4cov hE ha.base.wr
  have hpre := t4pre hE hz ha
  have ha0 : State.addr (S + BitVec.ofNat 32 2752) = at' S 2752 := hE.addrS (by decide)
  have hl : (BitVec.ofNat 32 (3 * p.n + 32)).toNat = 3 * p.n + 32 := toNat_ofNat32 (by omega_using [hn])
  refine WP.callCalls T.verified.1 hpre hcov.1 hcov.2 (fun t' hrd hwr hsp _ hcs _ hpost => ?_) T.noFrames
  obtain ⟨hout, hfr⟩ := hpost
  simp only [State.withRegions_mem, State.callEntry_mem] at hout hfr
  have e0 : (u.callEntry.withRegions [] (t4wr S)).gpr .r0 = S + BitVec.ofNat 32 2752 := by
    rw [ce_gpr _ _ (by decide), ha.r0]
  have e1 : (u.callEntry.withRegions [] (t4wr S)).gpr .r1 = BitVec.ofNat 32 128 := by
    rw [ce_gpr _ _ (by decide), ha.r1]
  have e2 : (u.callEntry.withRegions [] (t4wr S)).gpr .r2 = BitVec.ofNat 32 (3 * p.n + 32) := by
    rw [ce_gpr _ _ (by decide), ha.r2]
  have e3 : (u.callEntry.withRegions [] (t4wr S)).gpr .r3 = BitVec.ofNat 32 4 := by
    rw [ce_gpr _ _ (by decide), ha.r3]
  have e4 : (u.callEntry.withRegions [] (t4wr S)).gpr .r4 = S := by
    rw [ce_gpr _ _ (by decide), ha.base.r4]
  have lane : ∀ j, laneAt (u.callEntry.withRegions [] (t4wr S)) j = at' S (Layout.laneA j) := fun j => by
    rw [laneAt, e0, e1]
    show State.addr (S + BitVec.ofNat 32 2752) + BitVec.ofNat 64 (j * (BitVec.ofNat 32 128).toNat) = _
    rw [ha0, ofNat_add', laneA_eq, show (BitVec.ofNat 32 128).toNat = 128 from rfl, Nat.mul_comm j 128]
  have out : ∀ j, outAt (u.callEntry.withRegions [] (t4wr S)) p.n j = at' S (Layout.laneA j + p.n + 32) := fun j => by
    simp only [outAt, lane, ofNat_add', Nat.add_assoc]
  have hch : thash4Changes p.n (u.callEntry.withRegions [] (t4wr S)) = t4ch p S := by
    simp only [thash4Changes, out, e4]
  rw [hch] at hfr
  have hb' : Base hE t' := ha.base.ofFrame hrd hwr hsp (fun g hg => by
      rcases lr_mem hg with rfl | rfl
      · exact hcs _ (by decide) (by decide)
      · exact hcs _ (by decide) (by decide)) hfr
    (fun r hr => by
      simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨j, hj, rfl⟩ | rfl
      · exact ⟨_, lR_mem S AU c h hj, lR_sub (by decide) (by omega_using [])⟩
      · exact ⟨_, by simp [lch, levelsChanges], fun _ h => h⟩)
    (fun r hr => by
      simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨j, hj, rfl⟩ | rfl
      · exact (lR_frame S hj hz).sub_right (lR_sub (by decide) (by omega_using []))
      · exact (Offset.disjoint_base _ (by simp only [workUsed]; omega_using []) (by omega_using [])))
  refine k t' hb' (fun r hr hlr => by
      rw [hcs r hr hlr]
      refine hg r ?_ ?_ ?_ ?_ <;> (intro e; subst e; simp [preserved] at hr)) (fun j hj => ?_) (by rw [← hm]; exact hfr)
  have e := hout (by
    simp only [midAt, key, State.withRegions_mem, State.callEntry_mem]; rw [e4, e0, ha0, hm]
    exact (hb.env hz).midAt ((hb.env hz).seedA 0 (by decide))) j (by rw [e3]; show j < 4; exact hj)
  simp only [key, msg] at e
  rw [out, lane, e2, hl, e0, ha0, State.withRegions_mem, State.callEntry_mem, hm] at e
  exact e

/-! ## A group of four nodes -/

/-- A lane's `PK.seed`, address and message. -/
theorem lane_split (m : Mem) (S : BitVec 32) (b n L : Nat) :
    bytesAt m (at' S b) (n + 32 + L) = bytesAt m (at' S b) n ++ (bytesAt m (at' S (b + n)) 16 ++
      (bytesAt m (at' S (b + n + 16)) 4 ++ (bytesAt m (at' S (b + n + 20)) 4 ++ (bytesAt m (at' S (b + n + 24)) 4 ++
        (bytesAt m (at' S (b + n + 28)) 4 ++ bytesAt m (at' S (b + n + 32)) L))))) := by
  rw [show n + 32 + L = n + (16 + (4 + (4 + (4 + (4 + L))))) by omega_using [], bytesAt_split, bytesAt_split,
    bytesAt_split, bytesAt_split, bytesAt_split, bytesAt_split]

/-- The message of lane `k` of `A` to `thash4`. -/
theorem laneL_msg {m : Mem} (henv : Env p m S pkSeed a16) {k ty κ z x : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneL p m S k ty κ z x M) :
    bytesAt m (at' S (Layout.laneA k)) (3 * p.n + 32) = pkSeed ++ VG.Proof.SlhDsa.fld a16 ty κ z x ++ M := by
  rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega_using [], lane_split, henv.seedA k hk, henv.adrsA k hk]
  obtain ⟨f16, f20, f24, f28, fm⟩ := hl
  simp only [la] at f16 f20 f24 f28 fm
  rw [f16, f20, f24, f28, fm]
  simp only [VG.Proof.SlhDsa.fld, List.append_assoc]

/-- What a group does. -/
structure GroupPost (p : Params) (S : BitVec 32) (pkSeed a16 : List Byte) (t t' : State) (z B j P ty κ : Nat) :
    Prop where
  keep : ∀ g ∈ [Reg.r6, .r7, .r8, .r10, .r11], t'.gpr g = t.gpr g
  r9 : t'.gpr .r9 = BitVec.ofNat 32 (j + 4)
  zf : t'.z = decide (P ≤ j + 4)
  v5 : V5 S t'.mem B
  nodes : ∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n =
    (famOf p).th pkSeed (pkSeed ++ VG.Proof.SlhDsa.fld a16 ty κ (z + 1) (B + j + k) ++
      bytesAt t.mem (at' S (Layout.oN + 2 * j * p.n + 2 * p.n * k)) (2 * p.n)) p.n
  frame : Frame ((List.range 4).map (lR p S) ++ t4ch p S ++ (List.range 4).map (oR p S j)) t.mem t'.mem

theorem group_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {z B j P : Nat} {t : State} (hb : Base hE t) (h7 : t.gpr .r7 = BitVec.ofNat 32 z) (hz14 : z < 14)
    (h5v : V5 S t.mem B) (h9 : t.gpr .r9 = BitVec.ofNat 32 j) (h8 : t.gpr .r8 = BitVec.ofNat 32 P)
    (hB : B + j + 3 < 2 ^ 32) (hj : 2 * j + 8 ≤ c + 8) (hP : P ≤ 2 ^ 13) :
    WP isa (Tree.levelBody ⟨p.n, p.len⟩ name T.code) t fun t' => Base hE t' ∧
      GroupPost p S pkSeed a16 t t' z B j P (tyA σ S) (kpA σ S) := by
  have hn := hz.n32
  have hcap := hE.nodes_fit
  have hroom : Layout.oN + 2 * j * p.n + 8 * p.n ≤ 65536 := by
    have := node_fit hE (i := 2 * j + 7) (by omega_using [hj])
    rw [show (2 * j + 7) * p.n = 2 * j * p.n + 7 * p.n by rw [Nat.add_mul]] at this; omega_using [this]
  refine WP.seq (WP.mono (lanes_ok hE hz hb h7 hz14 h5v h9 hB hroom) fun t₁ ⟨hb₁, hg₁, _, hl₁, hf₁⟩ => ?_)
  refine WP.seq (lcall_ok hE hz T name hb₁ fun t₂ hb₂ hg₂ hout₂ hf₂ => ?_)
  have g2 : ∀ g ∈ [Reg.r6, .r7, .r8, .r9, .r10, .r11], t₂.gpr g = t.gpr g := fun g hg => by
    have hg' : g ∈ preserved ∧ g ≠ .lr ∧ g ∉ GT := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hg₂ g hg'.1 hg'.2.1, hg₁ g hg'.2.2]
  refine WP.mono (out_ok hE hz hb₂ (j := j) (P := P) (by rw [g2 _ (by decide), h9]) (by rw [g2 _ (by decide), h8])
    (by omega_using [hj]) hP) fun t₃ ⟨hb₃, hg₃, h9₃, hz₃, hn₃, hf₃⟩ => ⟨hb₃, ?_⟩
  have fr₁ : ∀ r ∈ (List.range 4).map (lR p S), Region.Disjoint (frameR S) r := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact lR_frame S (List.mem_range.mp hk) hz
  have fr₂ : ∀ r ∈ t4ch p S, Region.Disjoint (frameR S) r := fun r hr => by
    simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl
    · exact (lR_frame S hk hz).sub_right (lR_sub (by decide) (by omega_using []))
    · exact (Offset.disjoint_base _ (by simp only [workUsed]; omega_using []) (by omega_using []))
  have fr₃ : ∀ r ∈ (List.range 4).map (oR p S j), Region.Disjoint (frameR S) r := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hk
    have hf₁ := node_fit hE (i := j + k) (by omega_using [this, hj])
    dsimp only [oR]; rw [oR_off]
    exact dscr (Or.inl (by rw [oN_eq]; omega_using [])) (by decide) (by omega_using [hf₁])
  refine ⟨fun g hg => ?_, h9₃, hz₃, ((h5v.frame hf₁ fr₁).frame hf₂ fr₂).frame hf₃ fr₃, fun k hk => ?_,
    frame_cat (frame_cat hf₁ hf₂) hf₃⟩
  · have hg' : g ≠ .r0 ∧ g ≠ .r9 ∧ g ≠ .r12 ∧ g ∈ [Reg.r6, .r7, .r8, .r9, .r10, .r11] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hg₃ g hg'.1 hg'.2.1 hg'.2.2.1, g2 g hg'.2.2.2]
  · rw [hn₃ k hk]
    have e := hout₂ k hk
    rw [show (2752 : Nat) = Layout.laneA 0 from rfl, (hb₁.env hz).seedA 0 (by decide),
      laneL_msg (hb₁.env hz) hk (hl₁ k hk)] at e
    exact e

end VG.Proof.SlhDsa.Arm.Levels
